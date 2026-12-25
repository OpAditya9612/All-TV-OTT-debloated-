package com.lightweight.tvbrowser

import android.annotation.SuppressLint
import android.app.Activity
import android.app.ActivityManager
import android.app.AlertDialog
import android.content.ComponentCallbacks2
import android.content.Context
import android.content.SharedPreferences
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Path
import android.graphics.Rect
import android.net.ConnectivityManager
import android.net.Network
import android.net.NetworkCapabilities
import android.net.Uri
import android.net.wifi.WifiManager
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.Process
import android.os.SystemClock
import android.text.InputType
import android.view.Choreographer
import android.view.InputDevice
import android.view.KeyEvent
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.view.WindowInsets
import android.view.WindowInsetsController
import android.view.WindowManager
import android.view.inputmethod.InputMethodManager
import android.webkit.CookieManager
import android.webkit.GeolocationPermissions
import android.webkit.JsResult
import android.webkit.PermissionRequest
import android.webkit.RenderProcessGoneDetail
import android.webkit.WebChromeClient
import android.webkit.WebResourceError
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.Toast
import org.json.JSONArray
import org.json.JSONObject
import java.io.ByteArrayInputStream
import java.net.InetAddress
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executors
import java.util.concurrent.RejectedExecutionException
import java.util.concurrent.atomic.AtomicInteger
import kotlin.math.abs
import kotlin.math.roundToInt

class MainActivity : Activity() {

    private lateinit var rootLayout: FrameLayout
    private lateinit var focusSink: View
    private lateinit var webContainer: FrameLayout
    private lateinit var webView: TvWebView
    private lateinit var dimmerView: View
    private lateinit var progressBarView: View
    private lateinit var cursorView: CursorView
    private lateinit var prefs: SharedPreferences
    private lateinit var choreographer: Choreographer

    // Low-priority background worker so disk/DNS work never steals CPU from UI or video
    private val bgExecutor = Executors.newSingleThreadExecutor { runnable ->
        Thread({
            Process.setThreadPriority(Process.THREAD_PRIORITY_BACKGROUND)
            runnable.run()
        }, "tv-bg").apply { isDaemon = true }
    }
    private val handler = Handler(Looper.getMainLooper())
    private val blockedCount = AtomicInteger(0)

    private var connectivityManager: ConnectivityManager? = null
    private var networkCallback: ConnectivityManager.NetworkCallback? = null
    private var wifiLock: WifiManager.WifiLock? = null
    private var fullscreenVideoView: View? = null
    private var fullscreenCallback: WebChromeClient.CustomViewCallback? = null

    private val defaultHomeUrl = "https://theogpiratebot.online/"
    private val emptyBytes = ByteArray(0)
    private val blockedHeaders = mapOf("Cache-Control" to "public, max-age=86400")
    private val privacyHeaders = mapOf("DNT" to "1", "Sec-GPC" to "1")

    private var homeUrl = defaultHomeUrl
    @Volatile
    private var activeHost = "theogpiratebot.online"
    private var activeRootDomain = "theogpiratebot.online"
    private var lastKnownUrl = defaultHomeUrl
    private var lastPersistedUrl = ""
    private var lastSavedHistoryUrl = ""
    private var lastSavedHistoryTitle = ""
    private var lastCookieFlushMs = 0L
    private var isLowRam = true
    private var isTypingMode = false
    private var cursorInitialized = false

    // Cached lists and O(1) network lookup caches
    private val historyList = ArrayList<Pair<String, String>>(32)
    private val favoritesList = ArrayList<Pair<String, String>>(42)
    private val customSitesList = ArrayList<Pair<String, String>>(16)
    private val allowedRootDomains = ConcurrentHashMap.newKeySet<String>()
    private val hostVerdictCache = ConcurrentHashMap<String, Boolean>(256)

    // User preferences
    @Volatile
    private var adBlockEnabled = true
    private var blockThirdPartyCookies = false // Enabled by default so Live TV embeds work
    @Volatile
    private var liveTvBoostMode = false
    private var ultraSmoothCss = true
    private var pointerSpeedMode = 1 // 0 = Slow, 1 = Normal, 2 = Fast
    private var dimmerLevel = 0      // 0 = Off, 1 = 20%, 2 = 40%, 3 = 60%
    private var warmFilter = false
    private var uaMode = 0           // 0 = Desktop, 1 = Android TV, 2 = Mobile
    private var videoFitMode = 0     // 0 = contain, 1 = cover, 2 = fill
    private var playbackSpeed = 1.0f

    // VSYNC-locked pointer and smooth compositor scroll state
    private var cursorX = 640f
    private var cursorY = 360f
    private var activeDirKey = 0
    private var holdTimeMs = 0f
    private var confirmedHoldMs = 0f
    private var edgeHoldMs = 0f
    private var edgeScrollAccY = 0f
    private var smoothScrollPx = 0f
    private var lastFrameNanos = 0L
    private var isLoopRunning = false
    private var isCursorVisible = true
    private var isHoverActive = false
    private var lastHoverTime = 0L
    private var lastInnerScrollTime = 0L
    private var sawDpadRepeat = false
    private var lastDpadEventMs = 0L
    private var backLongPressHandled = false
    private var lastBackExitPress = 0L
    private var sleepEndTimeMs = 0L
    private var pendingClickUp: Runnable? = null

    // Reused MotionEvent arrays (zero per-frame GC)
    private val hoverProps = arrayOf(
        MotionEvent.PointerProperties().apply {
            id = 0
            toolType = MotionEvent.TOOL_TYPE_MOUSE
        }
    )
    private val hoverCoords = arrayOf(
        MotionEvent.PointerCoords().apply {
            pressure = 0f
            size = 0f
        }
    )
    private val touchProps = arrayOf(
        MotionEvent.PointerProperties().apply {
            id = 0
            toolType = MotionEvent.TOOL_TYPE_FINGER
        }
    )
    private val touchCoords = arrayOf(
        MotionEvent.PointerCoords().apply {
            pressure = 1f
            size = 0f
            touchMajor = 0f
            touchMinor = 0f
            toolMajor = 0f
            toolMinor = 0f
        }
    )

    private val trackingParams = hashSetOf(
        "utm_source", "utm_medium", "utm_campaign", "utm_term", "utm_content", "utm_id",
        "fbclid", "gclid", "dclid", "msclkid", "yclid", "twclid",
        "mc_cid", "mc_eid", "_ga", "_gl", "igshid", "si", "ref_src", "spm"
    )

    // Targeted ad/tracker paths (safe for Live TV chunk URLs)
    private val blockedPathTokens = arrayOf(
        "/popunder", "/pagead/", "/ads.js", "popads", "/prebid", "/doubleclick",
        "/gtag/js", "/gtm.js", "/fbevents.js", "/analytics.js", "/ga.js",
        "/matomo.js", "/piwik.js", "/pixel.gif", "/1x1.gif", "/adserver"
    )

    private val blockedHosts = hashSetOf(
        // Google, Meta, Social & Search trackers
        "doubleclick.net", "googlesyndication.com", "google-analytics.com",
        "googletagmanager.com", "googleadservices.com", "adservice.google.com",
        "pagead2.googlesyndication.com", "app-measurement.com", "firebaseinstallations.googleapis.com",
        "firebaselogging-pa.googleapis.com", "facebook.net", "connect.facebook.net",
        "pixel.facebook.com", "analytics.tiktok.com", "ads-twitter.com", "analytics.twitter.com",
        "ct.pinterest.com", "snap.licdn.com", "px.ads.linkedin.com", "sc-static.net",
        "tr.snapchat.com", "bat.bing.com", "events.reddit.com", "alb.reddit.com",
        // Analytics, telemetry, session replay, chat widgets & fingerprinting
        "mc.yandex.ru", "hotjar.com", "hotjar.io", "clarity.ms", "mixpanel.com",
        "amplitude.com", "segment.io", "segment.com", "heapanalytics.com", "posthog.com",
        "fullstory.com", "logrocket.com", "lr-ingest.io", "mouseflow.com", "crazyegg.com",
        "luckyorange.com", "sentry.io", "bugsnag.com", "datadoghq.com", "browser-intake-datadoghq.com",
        "nr-data.net", "bam.nr-data.net", "newrelic.com", "rollbar.com", "raygun.io",
        "cloudflareinsights.com", "scorecardresearch.com", "comscore.com", "quantserve.com",
        "chartbeat.com", "chartbeat.net", "parsely.com", "histats.com", "statcounter.com",
        "liveinternet.ru", "fpjs.io", "fingerprintjs.com", "permutive.com", "lotame.com",
        "bluekai.com", "krxd.net", "tapad.com", "rlcdn.com", "branch.io", "adjust.com",
        "appsflyer.com", "kochava.com", "onesignal.com", "pushwoosh.com", "clevertap.com",
        "braze.com", "intercom.io", "intercomcdn.com", "disqus.com", "addthis.com",
        "sharethis.com", "tawk.to", "crisp.chat", "livechatinc.com", "chatbro.com",
        // Programmatic ad exchanges & native widgets
        "outbrain.com", "taboola.com", "mgid.com", "revcontent.com", "zemanta.com",
        "adnxs.com", "rubiconproject.com", "pubmatic.com", "openx.net", "criteo.com",
        "criteo.net", "adroll.com", "rtbhouse.com", "amazon-adsystem.com", "adsrvr.org",
        "casalemedia.com", "smartadserver.com", "yieldmo.com", "spotxchange.com", "teads.tv",
        "3lift.com", "sharethrough.com", "media.net", "lijit.com", "indexww.com",
        "advertising.com", "bidswitch.net", "pub.network", "adform.net", "serving-sys.com",
        // Popunders, push-ads, streaming spam & cryptominers
        "popads.net", "popcash.net", "propellerads.com", "propellerclick.com",
        "adsterra.com", "exoclick.com", "juicyads.com", "juicyads.in", "clickadu.com",
        "hilltopads.net", "acscdn.com", "usrpubtrk.com", "trafficjunky.net",
        "trafficstars.com", "tsyndicate.com", "bidgear.com", "galaksion.com",
        "evadav.com", "pushground.com", "richpush.co", "pushame.com", "notifpush.com",
        "monetag.com", "a-ads.com", "onclickalgo.com", "onclkds.com", "alwingulla.com",
        "plugrush.com", "admaven.com", "adcash.com", "bidvertiser.com",
        "ero-advertising.com", "adspyglass.com", "coinhive.com", "coin-hive.com",
        "authedmine.com", "cryptoloot.pro", "jsecoin.com"
    )

    private val hideCursorRunnable = Runnable {
        isCursorVisible = false
        cursorView.visibility = View.GONE
        clearHover()
    }

    private val resetCursorPulseRunnable = Runnable {
        cursorView.scaleX = 1f
        cursorView.scaleY = 1f
    }

    private val delayedCleanupRunnable = Runnable {
        if (fullscreenVideoView == null) {
            runJs("if(window._tvSweep)window._tvSweep();")
        }
    }

    private val historySaveRunnable = Runnable {
        savePairListAsync("watch_history", "title", "url", ArrayList(historyList))
    }

    private val sleepRunnable = Runnable {
        sleepEndTimeMs = 0L
        runJs("(function(){var v=document.querySelector('video');if(v&&!v.paused)v.pause();})();")
        window.clearFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        savePageVisit(webView.url, webView.title)
        flushCookiesAsync(force = true)
        Toast.makeText(this, "Sleep timer ended", Toast.LENGTH_LONG).show()
        finish()
    }

    private val frameCallback = object : Choreographer.FrameCallback {
        override fun doFrame(frameTimeNanos: Long) {
            // Strict 1-frame cap prevents lag spikes from launching the cursor across the screen
            val dtMs = if (lastFrameNanos == 0L) {
                16.67f
            } else {
                ((frameTimeNanos - lastFrameNanos) / 1_000_000f).coerceIn(4f, 16.67f)
            }
            lastFrameNanos = frameTimeNanos
            val dtScale = dtMs / 16.67f

            var keepRunning = false

            if (activeDirKey != 0) {
                val nowMs = SystemClock.uptimeMillis()
                val stalled = (sawDpadRepeat && nowMs - lastDpadEventMs > 150L) ||
                    (!sawDpadRepeat && nowMs - lastDpadEventMs > 460L)

                if (stalled) {
                    activeDirKey = 0
                    holdTimeMs = 0f
                    confirmedHoldMs = 0f
                    edgeHoldMs = 0f
                    edgeScrollAccY = 0f
                    sawDpadRepeat = false
                    onPointerSettled()
                } else {
                    keepRunning = true
                    holdTimeMs += dtMs

                    // 170ms tap buffer so quick taps move 1 crisp step and never overshoot
                    if (holdTimeMs >= 170f) {
                        val maxW = (rootLayout.width.takeIf { it > 0 } ?: 1280).toFloat()
                        val maxH = (rootLayout.height.takeIf { it > 0 } ?: 720).toFloat()
                        val screenScale = (maxW / 1280f).coerceIn(0.75f, 2.0f)
                        val speedMult = getPointerSpeedMultiplier()

                        val baseSpeed = if (sawDpadRepeat) {
                            confirmedHoldMs += dtMs
                            val t = (confirmedHoldMs / 400f).coerceIn(0f, 1f)
                            val eased = t * t * (3f - 2f * t)
                            4.0f + 10.5f * eased
                        } else {
                            4.0f
                        }
                        val step = baseSpeed * speedMult * screenScale * dtScale

                        var atEdgeDir = 0
                        when (activeDirKey) {
                            KeyEvent.KEYCODE_DPAD_UP -> {
                                cursorY = (cursorY - step).coerceAtLeast(0f)
                                if (fullscreenVideoView == null && cursorY <= 3f) atEdgeDir = -1
                            }
                            KeyEvent.KEYCODE_DPAD_DOWN -> {
                                cursorY = (cursorY + step).coerceAtMost(maxH)
                                if (fullscreenVideoView == null && cursorY >= maxH - 3f) atEdgeDir = 1
                            }
                            KeyEvent.KEYCODE_DPAD_LEFT -> {
                                cursorX = (cursorX - step).coerceAtLeast(0f)
                            }
                            KeyEvent.KEYCODE_DPAD_RIGHT -> {
                                cursorX = (cursorX + step).coerceAtMost(maxW)
                            }
                        }

                        positionCursor()

                        // Direct native compositor scroll at top/bottom edge (zero MotionEvent lag)
                        if (atEdgeDir != 0) {
                            edgeHoldMs += dtMs
                            if (edgeHoldMs >= 140f) {
                                edgeScrollAccY += (atEdgeDir * 18f * speedMult * screenScale) * dtScale
                                val dy = edgeScrollAccY.toInt()
                                if (dy != 0) {
                                    edgeScrollAccY -= dy
                                    scrollPage(dy)
                                }
                            }
                        } else {
                            edgeHoldMs = 0f
                            edgeScrollAccY = 0f
                            if (fullscreenVideoView != null && nowMs - lastHoverTime >= 50L) {
                                lastHoverTime = nowMs
                                sendHoverMove(cursorX, cursorY)
                            }
                        }
                    }
                }
            } else {
                holdTimeMs = 0f
                confirmedHoldMs = 0f
                edgeHoldMs = 0f
                edgeScrollAccY = 0f
            }

            // Smooth native momentum scroll for Channel Up/Down & Page Up/Down
            if (abs(smoothScrollPx) > 1.5f) {
                keepRunning = true
                val slice = smoothScrollPx * (0.28f * dtScale).coerceAtMost(0.55f)
                val stepInt = slice.roundToInt().let {
                    if (it == 0) if (smoothScrollPx > 0f) 1 else -1 else it
                }
                smoothScrollPx -= stepInt
                scrollPage(stepInt)
            } else {
                smoothScrollPx = 0f
            }

            if (keepRunning) {
                choreographer.postFrameCallback(this)
            } else {
                isLoopRunning = false
                lastFrameNanos = 0L
            }
        }
    }

    @SuppressLint("SetJavaScriptEnabled")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.setBackgroundDrawable(null)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        WebView.setWebContentsDebuggingEnabled(false)

        choreographer = Choreographer.getInstance()
        prefs = getSharedPreferences("tv_prefs", Context.MODE_PRIVATE)
        detectDeviceTier()
        loadSavedSettings()
        initWifiLock()

        val initialTarget = prefs.getString("last_url", null)
            ?.takeIf { isValidWebUrl(it) && !isHomeUrl(it) }
            ?: homeUrl
        preResolveDnsAsync(initialTarget)
        if (initialTarget != homeUrl) preResolveDnsAsync(homeUrl)

        rootLayout = FrameLayout(this)

        // Inert focus trap so Android TV never puts D-pad focus inside WebView
        focusSink = View(this).apply {
            isFocusable = true
            isFocusableInTouchMode = true
            isClickable = false
        }

        webContainer = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
        }
        dimmerView = object : View(this) {
            override fun hasOverlappingRendering(): Boolean = false
        }.apply {
            isClickable = false
            isFocusable = false
            visibility = View.GONE
        }

        val barHeight = (resources.displayMetrics.density * 3f).toInt().coerceAtLeast(3)
        progressBarView = object : View(this) {
            override fun hasOverlappingRendering(): Boolean = false
        }.apply {
            setBackgroundColor(Color.parseColor("#00E5FF"))
            pivotX = 0f
            scaleX = 0f
            visibility = View.GONE
            isClickable = false
            isFocusable = false
        }

        cursorView = CursorView(this).apply {
            isClickable = false
            isFocusable = false
            setLayerType(View.LAYER_TYPE_HARDWARE, null)
        }

        val match = FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT,
            ViewGroup.LayoutParams.MATCH_PARENT
        )
        rootLayout.addView(focusSink, FrameLayout.LayoutParams(1, 1))
        rootLayout.addView(webContainer, match)
        rootLayout.addView(dimmerView, match)
        rootLayout.addView(
            progressBarView,
            FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, barHeight)
        )
        rootLayout.addView(
            cursorView,
            FrameLayout.LayoutParams(cursorView.viewW, cursorView.viewH)
        )
        setContentView(rootLayout)

        applyImmersiveMode()
        applyDimmer()
        initWebView()
        registerNetworkMonitor()

        rootLayout.post {
            if (!cursorInitialized && rootLayout.width > 0 && rootLayout.height > 0) {
                cursorInitialized = true
                cursorX = rootLayout.width / 2f
                cursorY = rootLayout.height / 2f
            }
            positionCursor()
            showCursor()
            focusSink.requestFocus()
        }

        if (initialTarget != homeUrl) {
            Toast.makeText(
                this,
                "Resuming where you left off (Hold BACK for TV Menu)",
                Toast.LENGTH_LONG
            ).show()
        }
        loadTargetUrl(initialTarget)
    }

    private fun getPointerSpeedMultiplier(): Float = when (pointerSpeedMode) {
        0 -> 0.65f
        2 -> 1.35f
        else -> 1.0f
    }

    private fun nudgeCursor(keyCode: Int) {
        val maxW = (rootLayout.width.takeIf { it > 0 } ?: 1280).toFloat()
        val maxH = (rootLayout.height.takeIf { it > 0 } ?: 720).toFloat()
        val screenScale = (maxW / 1280f).coerceIn(0.75f, 2.0f)
        val nudge = 12f * getPointerSpeedMultiplier() * screenScale

        when (keyCode) {
            KeyEvent.KEYCODE_DPAD_UP -> cursorY = (cursorY - nudge).coerceAtLeast(0f)
            KeyEvent.KEYCODE_DPAD_DOWN -> cursorY = (cursorY + nudge).coerceAtMost(maxH)
            KeyEvent.KEYCODE_DPAD_LEFT -> cursorX = (cursorX - nudge).coerceAtLeast(0f)
            KeyEvent.KEYCODE_DPAD_RIGHT -> cursorX = (cursorX + nudge).coerceAtMost(maxW)
        }
        positionCursor()
    }

    private fun initWifiLock() {
        try {
            val wm = applicationContext.getSystemService(Context.WIFI_SERVICE) as? WifiManager ?: return
            val mode = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                WifiManager.WIFI_MODE_FULL_LOW_LATENCY
            } else {
                @Suppress("DEPRECATION")
                WifiManager.WIFI_MODE_FULL_HIGH_PERF
            }
            wifiLock = wm.createWifiLock(mode, "PirateBotTV:WifiLock")?.apply {
                setReferenceCounted(false)
            }
        } catch (_: Exception) {
            wifiLock = null
        }
    }

    private fun setWifiLockActive(active: Boolean) {
        val lock = wifiLock ?: return
        try {
            if (active && !lock.isHeld) {
                lock.acquire()
            } else if (!active && lock.isHeld) {
                lock.release()
            }
        } catch (_: Exception) {
        }
    }

    private fun runBg(task: () -> Unit) {
        if (bgExecutor.isShutdown) return
        try {
            bgExecutor.execute(task)
        } catch (_: RejectedExecutionException) {
        }
    }

    private fun isOnlineNow(): Boolean {
        val cm = connectivityManager
            ?: (getSystemService(Context.CONNECTIVITY_SERVICE) as? ConnectivityManager)
            ?: return true
        val net = cm.activeNetwork ?: return false
        val caps = cm.getNetworkCapabilities(net) ?: return false
        return caps.hasCapability(NetworkCapabilities.NET_CAPABILITY_INTERNET)
    }

    private fun updateCacheMode(online: Boolean) {
        if (isFinishing || isDestroyed || !::webView.isInitialized) return
        webView.settings.cacheMode = if (online) {
            WebSettings.LOAD_DEFAULT
        } else {
            WebSettings.LOAD_CACHE_ELSE_NETWORK
        }
    }

    private fun registerNetworkMonitor() {
        val cm = getSystemService(Context.CONNECTIVITY_SERVICE) as? ConnectivityManager ?: return
        connectivityManager = cm
        val cb = object : ConnectivityManager.NetworkCallback() {
            override fun onAvailable(network: Network) {
                handler.post { updateCacheMode(true) }
            }

            override fun onLost(network: Network) {
                handler.post { updateCacheMode(isOnlineNow()) }
            }
        }
        networkCallback = cb
        try {
            cm.registerDefaultNetworkCallback(cb)
        } catch (_: Exception) {
            networkCallback = null
        }
    }

    private fun lockWebViewFocus() {
        isTypingMode = false
        val imm = getSystemService(Context.INPUT_METHOD_SERVICE) as? InputMethodManager
        imm?.hideSoftInputFromWindow(webView.windowToken, 0)
        webView.descendantFocusability = ViewGroup.FOCUS_BLOCK_DESCENDANTS
        webView.isFocusable = false
        webView.isFocusableInTouchMode = false
        webView.clearFocus()
        focusSink.requestFocus()
        runJs("(function(){var a=document.activeElement;if(a&&a.blur)a.blur();})();")
    }

    private fun enableWebViewTypingFocus() {
        isTypingMode = true
        webView.descendantFocusability = ViewGroup.FOCUS_AFTER_DESCENDANTS
        webView.isFocusable = true
        webView.isFocusableInTouchMode = true
        webView.requestFocus()
        val imm = getSystemService(Context.INPUT_METHOD_SERVICE) as? InputMethodManager
        imm?.showSoftInput(webView, InputMethodManager.SHOW_IMPLICIT)
    }

    private fun preResolveDnsAsync(url: String) {
        val host = Uri.parse(url).host ?: return
        runBg {
            try {
                InetAddress.getAllByName(host)
            } catch (_: Exception) {
            }
        }
    }

    private fun loadSavedSettings() {
        homeUrl = prefs.getString("home_url", defaultHomeUrl) ?: defaultHomeUrl
        val parsedHost = Uri.parse(homeUrl).host.orEmpty().lowercase()
        if (parsedHost.isNotEmpty()) activeHost = parsedHost
        activeRootDomain = extractRootDomain(parsedHost)
        adBlockEnabled = prefs.getBoolean("adblock", true)
        // Fresh key defaults to false so Live TV embedded players get required 3rd-party cookies
        blockThirdPartyCookies = prefs.getBoolean("block_3p_cookies_v2", false)
        liveTvBoostMode = prefs.getBoolean("live_tv_boost", false)
        ultraSmoothCss = prefs.getBoolean("ultra_smooth_css", isLowRam)
        pointerSpeedMode = prefs.getInt("pointer_speed", 1).coerceIn(0, 2)
        dimmerLevel = prefs.getInt("dimmer_level", 0).coerceIn(0, 3)
        warmFilter = prefs.getBoolean("warm_filter", false)
        uaMode = prefs.getInt("ua_mode", 0).coerceIn(0, 2)
        videoFitMode = prefs.getInt("video_fit", 0).coerceIn(0, 2)

        loadPairList("watch_history", "title", "url", historyList)
        loadPairList("favorites", "title", "url", favoritesList)
        loadPairList("custom_sites", "name", "url", customSitesList)
        rebuildAllowedDomains()
    }

    private fun loadPairList(
        prefKey: String,
        k1: String,
        k2: String,
        target: ArrayList<Pair<String, String>>
    ) {
        target.clear()
        val arr = try {
            JSONArray(prefs.getString(prefKey, "[]"))
        } catch (_: Exception) {
            return
        }
        for (i in 0 until arr.length()) {
            val obj = arr.optJSONObject(i) ?: continue
            val v1 = obj.optString(k1).orEmpty()
            val v2 = obj.optString(k2).orEmpty()
            if (v2.isNotEmpty()) target.add(v1 to v2)
        }
    }

    private fun savePairListAsync(
        prefKey: String,
        k1: String,
        k2: String,
        snapshot: List<Pair<String, String>>
    ) {
        runBg {
            val arr = JSONArray()
            for (pair in snapshot) {
                arr.put(JSONObject().apply {
                    put(k1, pair.first)
                    put(k2, pair.second)
                })
            }
            prefs.edit().putString(prefKey, arr.toString()).apply()
        }
    }

    private fun rebuildAllowedDomains() {
        allowedRootDomains.clear()
        allowedRootDomains.add("theogpiratebot.online")
        extractRootDomain(Uri.parse(homeUrl).host).takeIf { it.isNotEmpty() }?.let {
            allowedRootDomains.add(it)
        }
        if (activeRootDomain.isNotEmpty()) allowedRootDomains.add(activeRootDomain)
        for (site in customSitesList) {
            extractRootDomain(Uri.parse(site.second).host).takeIf { it.isNotEmpty() }?.let {
                allowedRootDomains.add(it)
            }
        }
    }

    private fun detectDeviceTier() {
        val am = getSystemService(Context.ACTIVITY_SERVICE) as? ActivityManager
        val info = ActivityManager.MemoryInfo()
        am?.getMemoryInfo(info)
        isLowRam = am?.isLowRamDevice == true ||
            (info.totalMem in 1L..(1600L * 1024L * 1024L))
    }

    @Suppress("DEPRECATION")
    private fun applyImmersiveMode() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            window.setDecorFitsSystemWindows(false)
            window.insetsController?.let {
                it.hide(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
                it.systemBarsBehavior =
                    WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
            }
        } else {
            window.decorView.systemUiVisibility = (
                View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                    or View.SYSTEM_UI_FLAG_FULLSCREEN
                    or View.SYSTEM_UI_FLAG_HIDE_NAVIGATION
                    or View.SYSTEM_UI_FLAG_LAYOUT_STABLE
                    or View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION
                    or View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
                )
        }
    }

    private fun applyDimmer() {
        if (dimmerLevel == 0 && !warmFilter) {
            dimmerView.visibility = View.GONE
            return
        }
        val dimAlpha = when (dimmerLevel) {
            1 -> 52
            2 -> 104
            3 -> 156
            else -> 0
        }
        val color = if (warmFilter) {
            val alpha = (dimAlpha + 36).coerceAtMost(185)
            val red = if (dimmerLevel >= 2) 70 else 160
            val green = if (dimmerLevel >= 2) 32 else 78
            Color.argb(alpha, red, green, 0)
        } else {
            Color.argb(dimAlpha, 0, 0, 0)
        }
        dimmerView.setBackgroundColor(color)
        dimmerView.visibility = View.VISIBLE
    }

    private fun updateProgressBar(value: Int) {
        if (fullscreenVideoView != null) {
            progressBarView.visibility = View.GONE
            return
        }
        val p = value.coerceIn(0, 100)
        if (p in 1..99) {
            if (progressBarView.visibility != View.VISIBLE) {
                progressBarView.visibility = View.VISIBLE
            }
            progressBarView.scaleX = p / 100f
        } else {
            progressBarView.visibility = View.GONE
            progressBarView.scaleX = 0f
        }
    }

    private fun blockedResponse(): WebResourceResponse {
        blockedCount.incrementAndGet()
        return WebResourceResponse(
            "text/plain",
            "utf-8",
            204,
            "No Content",
            blockedHeaders,
            ByteArrayInputStream(emptyBytes)
        )
    }

    // Zero-allocation extension classifier: 1 = fast allow, -1 = block bloat, 0 = inspect path
    private fun classifyPathExtension(path: String): Int {
        val dot = path.lastIndexOf('.')
        if (dot < 0 || dot < path.lastIndexOf('/')) return 0
        val extLen = path.length - dot - 1
        if (extLen !in 2..5) return 0
        val start = dot + 1
        return when (extLen) {
            2 -> if (path.regionMatches(start, "ts", 0, 2, true)) 1 else 0
            3 -> when {
                path.regionMatches(start, "m4s", 0, 3, true) -> 1
                path.regionMatches(start, "mp4", 0, 3, true) -> 1
                path.regionMatches(start, "mpd", 0, 3, true) -> 1
                path.regionMatches(start, "vtt", 0, 3, true) -> 1
                path.regionMatches(start, "srt", 0, 3, true) -> 1
                path.regionMatches(start, "aac", 0, 3, true) -> 1
                path.regionMatches(start, "key", 0, 3, true) -> 1
                path.regionMatches(start, "jpg", 0, 3, true) -> 1
                path.regionMatches(start, "png", 0, 3, true) -> 1
                path.regionMatches(start, "svg", 0, 3, true) -> 1
                path.regionMatches(start, "ico", 0, 3, true) -> 1
                path.regionMatches(start, "css", 0, 3, true) -> 1
                path.regionMatches(start, "ttf", 0, 3, true) -> 1
                path.regionMatches(start, "otf", 0, 3, true) -> 1
                path.regionMatches(start, "map", 0, 3, true) -> -1
                else -> 0
            }
            4 -> when {
                path.regionMatches(start, "m3u8", 0, 4, true) -> 1
                path.regionMatches(start, "webm", 0, 4, true) -> 1
                path.regionMatches(start, "webp", 0, 4, true) -> 1
                path.regionMatches(start, "jpeg", 0, 4, true) -> 1
                path.regionMatches(start, "avif", 0, 4, true) -> 1
                path.regionMatches(start, "woff", 0, 4, true) -> 1
                else -> 0
            }
            5 -> if (path.regionMatches(start, "woff2", 0, 5, true)) 1 else 0
            else -> 0
        }
    }

    private fun isBlockedPath(path: String): Boolean {
        for (token in blockedPathTokens) {
            if (path.contains(token, ignoreCase = true)) return true
        }
        return false
    }

    private fun stripTrackingParams(url: String): String {
        if (url.indexOf('?') < 0) return url
        return try {
            val uri = Uri.parse(url)
            val names = uri.queryParameterNames
            if (names.isEmpty()) return url
            var hasTracker = false
            for (n in names) {
                if (trackingParams.contains(n.lowercase())) {
                    hasTracker = true
                    break
                }
            }
            if (!hasTracker) return url
            val builder = uri.buildUpon().clearQuery()
            for (n in names) {
                if (!trackingParams.contains(n.lowercase())) {
                    for (v in uri.getQueryParameters(n)) {
                        builder.appendQueryParameter(n, v)
                    }
                }
            }
            builder.build().toString()
        } catch (_: Exception) {
            url
        }
    }

    @SuppressLint("SetJavaScriptEnabled")
    private fun initWebView() {
        fullscreenVideoView = null
        fullscreenCallback = null
        isTypingMode = false
        webContainer.removeAllViews()

        webView = TvWebView(this).apply {
            setBackgroundColor(Color.BLACK)
            isFocusable = false
            isFocusableInTouchMode = false
            descendantFocusability = ViewGroup.FOCUS_BLOCK_DESCENDANTS
            isVerticalScrollBarEnabled = false
            isHorizontalScrollBarEnabled = false
            overScrollMode = View.OVER_SCROLL_NEVER
            setOnKeyListener { _, _, _ -> !isTypingMode }
        }

        webContainer.addView(
            webView,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        focusSink.requestFocus()

        val settings = webView.settings
        settings.javaScriptEnabled = true
        settings.domStorageEnabled = true
        @Suppress("DEPRECATION")
        settings.databaseEnabled = true
        settings.mediaPlaybackRequiresUserGesture = false
        settings.mixedContentMode = WebSettings.MIXED_CONTENT_ALWAYS_ALLOW
        settings.userAgentString = getEffectiveUserAgent()
        settings.cacheMode = if (isOnlineNow()) {
            WebSettings.LOAD_DEFAULT
        } else {
            WebSettings.LOAD_CACHE_ELSE_NETWORK
        }
        settings.setSupportMultipleWindows(false)
        settings.javaScriptCanOpenWindowsAutomatically = false
        settings.loadsImagesAutomatically = true
        settings.builtInZoomControls = false
        settings.displayZoomControls = false
        settings.allowFileAccess = false
        settings.allowContentAccess = false
        settings.setGeolocationEnabled(false)
        settings.useWideViewPort = true
        settings.loadWithOverviewMode = true
        settings.offscreenPreRaster = false
        settings.setNeedInitialFocus(false)
        settings.safeBrowsingEnabled = false

        webView.setRendererPriorityPolicy(WebView.RENDERER_PRIORITY_IMPORTANT, true)

        val cookieManager = CookieManager.getInstance()
        cookieManager.setAcceptCookie(true)
        cookieManager.setAcceptThirdPartyCookies(webView, liveTvBoostMode || !blockThirdPartyCookies)

        webView.webViewClient = object : WebViewClient() {

            override fun shouldInterceptRequest(
                view: WebView?,
                request: WebResourceRequest?
            ): WebResourceResponse? {
                if (!adBlockEnabled) return null
                val uri = request?.url ?: return null
                val host = uri.host ?: return null

                // Fast-path all 1st-party requests without HashMap lookups
                if (host.equals(activeHost, ignoreCase = true)) return null

                if (isBlockedHostCached(host)) {
                    return blockedResponse()
                }

                // In Live TV Boost mode, only block known ad hosts, never touch stream paths
                if (liveTvBoostMode) return null

                val path = uri.path ?: return null
                if (path.length <= 5) return null

                when (classifyPathExtension(path)) {
                    1 -> return null
                    -1 -> return blockedResponse()
                }

                if (isBlockedPath(path)) {
                    return blockedResponse()
                }
                return null
            }

            override fun shouldOverrideUrlLoading(
                view: WebView?,
                request: WebResourceRequest?
            ): Boolean {
                val req = request ?: return false
                val uri = req.url ?: return false
                val scheme = uri.scheme?.lowercase().orEmpty()
                if (scheme != "http" && scheme != "https") return true

                val host = uri.host?.lowercase().orEmpty()
                if (adBlockEnabled && isBlockedHostCached(host)) {
                    blockedCount.incrementAndGet()
                    return true
                }
                // Always allow iframes (Live TV & movie embed players)
                if (!req.isForMainFrame) return false
                if (!isAllowedMainHost(host)) return true

                val rawUrl = uri.toString()
                val cleaned = stripTrackingParams(rawUrl)
                if (cleaned != rawUrl) {
                    view?.loadUrl(cleaned, privacyHeaders)
                    return true
                }
                return false
            }

            override fun onPageStarted(view: WebView?, url: String?, favicon: Bitmap?) {
                super.onPageStarted(view, url, favicon)
                stopMotionLoop(sendFinalHover = false)
                handler.removeCallbacks(delayedCleanupRunnable)
                if (isValidWebUrl(url)) preResolveDnsAsync(url!!)
            }

            override fun onPageCommitVisible(view: WebView?, url: String?) {
                super.onPageCommitVisible(view, url)
                // Inject focus shield and style tweaks before first paint
                injectPageHelpers()
            }

            override fun doUpdateVisitedHistory(view: WebView?, url: String?, isReload: Boolean) {
                super.doUpdateVisitedHistory(view, url, isReload)
                if (isValidWebUrl(url)) {
                    lastKnownUrl = url!!
                    savePageVisit(url, view?.title)
                }
            }

            override fun onPageFinished(view: WebView?, url: String?) {
                super.onPageFinished(view, url)
                updateProgressBar(100)
                if (isValidWebUrl(url)) {
                    lastKnownUrl = url!!
                    savePageVisit(url, view?.title)
                }
                if (isTypingMode) lockWebViewFocus()
                flushCookiesAsync(force = false)
                injectPageHelpers()
                handler.removeCallbacks(delayedCleanupRunnable)
                handler.postDelayed(delayedCleanupRunnable, 2200L)
            }

            override fun onReceivedError(
                view: WebView?,
                request: WebResourceRequest?,
                error: WebResourceError?
            ) {
                if (request?.isForMainFrame != true || error == null) return
                val code = error.errorCode
                if (code == ERROR_HOST_LOOKUP ||
                    code == ERROR_CONNECT ||
                    code == ERROR_TIMEOUT ||
                    code == ERROR_IO ||
                    code == ERROR_FAILED_SSL_HANDSHAKE
                ) {
                    val failedUrl = request.url?.toString() ?: lastKnownUrl
                    showOfflinePage(failedUrl, error.description?.toString().orEmpty())
                }
            }

            override fun onRenderProcessGone(
                view: WebView?,
                detail: RenderProcessGoneDetail?
            ): Boolean {
                if (view !== webView) return false
                val recoverUrl = lastKnownUrl.ifBlank { homeUrl }
                try {
                    webContainer.removeAllViews()
                    webView.destroy()
                } catch (_: Exception) {
                }
                initWebView()
                Toast.makeText(
                    this@MainActivity,
                    "Recovered from low memory, reloading...",
                    Toast.LENGTH_SHORT
                ).show()
                loadTargetUrl(recoverUrl)
                return true
            }
        }

        webView.webChromeClient = object : WebChromeClient() {
            override fun onProgressChanged(view: WebView?, newProgress: Int) {
                updateProgressBar(newProgress)
            }

            override fun onReceivedTitle(view: WebView?, title: String?) {
                super.onReceivedTitle(view, title)
                savePageVisit(view?.url, title)
            }

            // Suppress spam alert/confirm dialogs from shady stream embeds so focus never breaks
            override fun onJsAlert(
                view: WebView?,
                url: String?,
                message: String?,
                result: JsResult?
            ): Boolean {
                result?.cancel()
                return true
            }

            override fun onJsConfirm(
                view: WebView?,
                url: String?,
                message: String?,
                result: JsResult?
            ): Boolean {
                result?.cancel()
                return true
            }

            override fun onJsBeforeUnload(
                view: WebView?,
                url: String?,
                message: String?,
                result: JsResult?
            ): Boolean {
                result?.confirm()
                return true
            }

            override fun onGeolocationPermissionsShowPrompt(
                origin: String?,
                callback: GeolocationPermissions.Callback?
            ) {
                callback?.invoke(origin, false, false)
            }

            override fun onPermissionRequest(request: PermissionRequest?) {
                if (request == null) return
                val drmOnly = request.resources
                    .filter { it == PermissionRequest.RESOURCE_PROTECTED_MEDIA_ID }
                    .toTypedArray()
                if (drmOnly.isNotEmpty()) {
                    request.grant(drmOnly)
                } else {
                    request.deny()
                }
            }

            override fun onShowCustomView(view: View?, callback: CustomViewCallback?) {
                if (fullscreenVideoView != null) {
                    callback?.onCustomViewHidden()
                    return
                }
                stopMotionLoop(sendFinalHover = false)
                if (isTypingMode) lockWebViewFocus()
                clearHover()
                progressBarView.visibility = View.GONE
                view?.apply {
                    isFocusable = false
                    isFocusableInTouchMode = false
                    if (this is ViewGroup) {
                        descendantFocusability = ViewGroup.FOCUS_BLOCK_DESCENDANTS
                    }
                }
                fullscreenVideoView = view
                fullscreenCallback = callback
                webView.visibility = View.GONE
                webContainer.addView(
                    fullscreenVideoView,
                    FrameLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT,
                        ViewGroup.LayoutParams.MATCH_PARENT
                    )
                )
                focusSink.requestFocus()
                applyImmersiveMode()
                handler.removeCallbacks(hideCursorRunnable)
                handler.postDelayed(hideCursorRunnable, 3000L)
            }

            override fun onHideCustomView() {
                exitFullscreen()
            }
        }
    }

    private fun getEffectiveUserAgent(): String {
        if (liveTvBoostMode) {
            return "Mozilla/5.0 (Linux; Android 12; Android TV) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        }
        return when (uaMode) {
            1 -> "Mozilla/5.0 (Linux; Android 12; Android TV) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
            2 -> "Mozilla/5.0 (Linux; Android 13; Mobile) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Mobile Safari/537.36"
            else -> "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        }
    }

    private fun loadTargetUrl(rawUrl: String) {
        val url = stripTrackingParams(normalizeUrl(rawUrl))
        val host = Uri.parse(url).host.orEmpty().lowercase()
        if (host.isNotEmpty()) activeHost = host
        val root = extractRootDomain(host)
        if (root.isNotEmpty()) {
            activeRootDomain = root
            allowedRootDomains.add(root)
        }
        lastKnownUrl = url
        webView.loadUrl(url, privacyHeaders)
    }

    private fun normalizeUrl(raw: String): String {
        val trimmed = raw.trim()
        if (trimmed.isEmpty()) return homeUrl
        return if (trimmed.startsWith("http://", true) || trimmed.startsWith("https://", true)) {
            trimmed
        } else {
            "https://$trimmed"
        }
    }

    private fun isValidWebUrl(url: String?): Boolean {
        if (url.isNullOrBlank()) return false
        return url.startsWith("http://", true) || url.startsWith("https://", true)
    }

    private fun extractRootDomain(host: String?): String {
        if (host.isNullOrBlank()) return ""
        val parts = host.lowercase().split('.').filter { it.isNotEmpty() }
        if (parts.size < 2) return host.lowercase()
        val last = parts[parts.size - 1]
        val secondLast = parts[parts.size - 2]
        return if (parts.size >= 3 && last.length == 2 && secondLast.length <= 3) {
            "${parts[parts.size - 3]}.$secondLast.$last"
        } else {
            "$secondLast.$last"
        }
    }

    private fun isAllowedMainHost(host: String): Boolean {
        if (host.isEmpty()) return false
        val root = extractRootDomain(host)
        return allowedRootDomains.contains(root)
    }

    private fun isHomeUrl(url: String?): Boolean {
        if (url.isNullOrBlank()) return true
        val u1 = Uri.parse(url)
        val u2 = Uri.parse(homeUrl)
        val sameHost = extractRootDomain(u1.host) == extractRootDomain(u2.host)
        val p1 = u1.path.orEmpty().trimEnd('/')
        val p2 = u2.path.orEmpty().trimEnd('/')
        return sameHost && p1 == p2 && u1.query.isNullOrEmpty() && u1.fragment.isNullOrEmpty()
    }

    private fun showOfflinePage(failedUrl: String, reason: String) {
        val safeUrl = failedUrl
            .replace("&", "&amp;")
            .replace("\"", "&quot;")
            .replace("<", "&lt;")
            .replace(">", "&gt;")
        val safeReason = reason
            .replace("&", "&amp;")
            .replace("<", "&lt;")
            .replace(">", "&gt;")
            .ifBlank { "Check your Wi-Fi connection or try switching sites in the TV Menu." }
        val html = """
            <!DOCTYPE html><html><head><meta charset="utf-8"><style>
            body{margin:0;background:#0d1117;color:#e6edf3;font-family:sans-serif;display:flex;align-items:center;justify-content:center;height:100vh;text-align:center}
            .box{max-width:560px;padding:32px;background:#161b22;border:1px solid #30363d;border-radius:14px}
            h2{margin:0 0 10px;font-size:26px}p{color:#8b949e;margin:0 0 22px;font-size:15px}
            a{display:inline-block;padding:12px 28px;background:#238636;color:#fff;text-decoration:none;border-radius:8px;font-weight:bold;font-size:16px}
            </style></head><body><div class="box">
            <h2>Could Not Load Page</h2>
            <p>$safeReason</p>
            <a href="$safeUrl">Retry Now</a>
            <p style="margin-top:18px;font-size:13px">Tip: Hold BACK or press MENU to open TV Menu</p>
            </div></body></html>
        """.trimIndent()
        webView.loadDataWithBaseURL(failedUrl, html, "text/html", "utf-8", failedUrl)
    }

    private fun formatTitle(rawTitle: String?, uri: Uri): String {
        val t = rawTitle?.trim().orEmpty()
        val host = uri.host.orEmpty()
        if (t.isNotEmpty() && !t.startsWith("http", true) && !t.equals(host, true)) {
            return t.take(65)
        }
        val seg = uri.lastPathSegment?.replace('-', ' ')?.replace('_', ' ')?.trim().orEmpty()
        return if (seg.isNotEmpty()) seg.take(65) else host.ifEmpty { "Saved Page" }
    }

    private fun savePageVisit(url: String?, rawTitle: String?) {
        if (!isValidWebUrl(url)) return
        val safeUrl = url ?: return
        if (safeUrl != lastPersistedUrl) {
            lastPersistedUrl = safeUrl
            prefs.edit().putString("last_url", safeUrl).apply()
        }

        if (isHomeUrl(safeUrl)) return

        val cleanTitle = formatTitle(rawTitle, Uri.parse(safeUrl))
        if (safeUrl == lastSavedHistoryUrl && cleanTitle == lastSavedHistoryTitle) return
        lastSavedHistoryUrl = safeUrl
        lastSavedHistoryTitle = cleanTitle

        historyList.removeAll { it.second == safeUrl }
        historyList.add(0, cleanTitle to safeUrl)
        if (historyList.size > 30) {
            historyList.subList(30, historyList.size).clear()
        }
        // Debounce JSON serialization to avoid hammering eMMC flash during browsing
        handler.removeCallbacks(historySaveRunnable)
        handler.postDelayed(historySaveRunnable, 1500L)
    }

    private fun addCurrentToFavorites() {
        val url = webView.url
        if (!isValidWebUrl(url)) {
            Toast.makeText(this, "Nothing to bookmark here", Toast.LENGTH_SHORT).show()
            return
        }
        val safeUrl = url!!
        val title = formatTitle(webView.title, Uri.parse(safeUrl))
        favoritesList.removeAll { it.second == safeUrl }
        favoritesList.add(0, title to safeUrl)
        if (favoritesList.size > 40) {
            favoritesList.subList(40, favoritesList.size).clear()
        }
        savePairListAsync("favorites", "title", "url", ArrayList(favoritesList))
        Toast.makeText(this, "Added to Favorites: $title", Toast.LENGTH_SHORT).show()
    }

    private fun isBlockedHostCached(host: String): Boolean {
        hostVerdictCache[host]?.let { return it }
        val lower = host.lowercase()
        var blocked = false
        var start = 0
        while (true) {
            val candidate = if (start == 0) lower else lower.substring(start)
            if (blockedHosts.contains(candidate)) {
                blocked = true
                break
            }
            val dot = lower.indexOf('.', start)
            if (dot < 0) break
            start = dot + 1
        }
        if (hostVerdictCache.size > 512) hostVerdictCache.clear()
        hostVerdictCache[host] = blocked
        return blocked
    }

    private fun exitFullscreen() {
        val videoView = fullscreenVideoView ?: return
        stopMotionLoop(sendFinalHover = false)
        clearHover()
        webContainer.removeView(videoView)
        fullscreenVideoView = null
        fullscreenCallback?.onCustomViewHidden()
        fullscreenCallback = null
        webView.visibility = View.VISIBLE
        focusSink.requestFocus()
        applyImmersiveMode()
    }

    private fun runJs(script: String) {
        if (isFinishing || isDestroyed) return
        try {
            webView.evaluateJavascript(script, null)
        } catch (_: Exception) {
        }
    }

    private fun injectPageHelpers() {
        val fitCss = when (videoFitMode) {
            1 -> "cover"
            2 -> "fill"
            else -> "contain"
        }
        // Targeted CSS (avoids heavy universal * selectors on low-RAM GPUs)
        val baseCss = "html,body{touch-action:manipulation!important;scroll-behavior:auto!important}" +
            "a,button{touch-action:manipulation!important}" +
            "a:focus,button:focus,div:focus,span:focus,img:focus{outline:none!important;box-shadow:none!important}"
        val gpuCss = if (ultraSmoothCss) {
            "header,nav,section,article,aside,footer,div,a,button{backdrop-filter:none!important;-webkit-backdrop-filter:none!important;text-shadow:none!important}"
        } else {
            "header,nav{backdrop-filter:none!important;-webkit-backdrop-filter:none!important}"
        }
        val adCss = if (adBlockEnabled && !liveTvBoostMode) {
            """iframe[src*="ads"],div[id*="ad-"],div[class*="ad-"],.adsbox{display:none!important}"""
        } else {
            ""
        }
        val js = """
            (function() {
                var head = document.head || document.documentElement;
                if (head) {
                    var s = document.getElementById('tv-opt-style');
                    if (!s) {
                        s = document.createElement('style');
                        s.id = 'tv-opt-style';
                        head.appendChild(s);
                    }
                    s.textContent = '$baseCss$gpuCss$adCss video{object-fit:$fitCss!important}';
                }

                var isEditable = function(t) {
                    return t && (t.tagName === 'INPUT' || t.tagName === 'TEXTAREA' || t.tagName === 'SELECT' || t.isContentEditable);
                };
                if (document.activeElement && !isEditable(document.activeElement) && document.activeElement.blur) {
                    document.activeElement.blur();
                }

                if (window._tvInitDone) {
                    if (window._tvSweep) window._tvSweep();
                    return;
                }
                window._tvInitDone = true;

                // Block non-editable elements (like the top OGPIRATEBOT Home logo) from grabbing focus
                try {
                    var origFocus = HTMLElement.prototype.focus;
                    HTMLElement.prototype.focus = function(opts) {
                        if (!isEditable(this)) return;
                        return origFocus.apply(this, arguments);
                    };
                } catch (e) {}

                window.open = function() { return null; };
                try {
                    navigator.sendBeacon = function() { return true; };
                    if (navigator.serviceWorker && navigator.serviceWorker.register) {
                        navigator.serviceWorker.register = function() { return Promise.reject(); };
                    }
                    if (navigator.getBattery) {
                        Object.defineProperty(navigator, 'getBattery', { value: undefined });
                    }
                    if (window.Notification && window.Notification.requestPermission) {
                        window.Notification.requestPermission = function() { return Promise.resolve('denied'); };
                    }
                } catch (e) {}

                document.addEventListener('focusin', function(e) {
                    if (e.target && !isEditable(e.target) && e.target.blur) {
                        e.target.blur();
                    }
                }, true);

                var blockNavKey = function(e) {
                    if (isEditable(e.target) || isEditable(document.activeElement)) return;
                    var k = e.key;
                    if (k === 'Enter' || k === ' ' || k === 'Tab' ||
                        k === 'ArrowUp' || k === 'ArrowDown' || k === 'ArrowLeft' || k === 'ArrowRight') {
                        e.preventDefault();
                        e.stopImmediatePropagation();
                    }
                };
                window.addEventListener('keydown', blockNavKey, true);
                window.addEventListener('keypress', blockNavKey, true);
                window.addEventListener('keyup', blockNavKey, true);

                // Kill ghost keyboard/D-pad focus clicks (detail===0 at 0,0) on links like the Home logo
                document.addEventListener('click', function(e) {
                    if (!isEditable(e.target) && e.detail === 0 && e.clientX === 0 && e.clientY === 0) {
                        if (Date.now() - (window._tvAllowClick || 0) > 400) {
                            e.preventDefault();
                            e.stopImmediatePropagation();
                        }
                    }
                }, true);

                var preMap = {};
                var preconnectOrigin = function(u) {
                    if (!u || !head) return;
                    try {
                        var o = new URL(u, location.href).origin;
                        if (!o || o === 'null' || o === location.origin || preMap[o]) return;
                        preMap[o] = 1;
                        var l = document.createElement('link');
                        l.rel = 'preconnect';
                        l.href = o;
                        head.appendChild(l);
                    } catch (e) {}
                };

                // Lightweight one-shot sweep (no nonstop MutationObserver burning CPU during scroll/Live TV)
                window._tvSweep = function() {
                    if (!document.body || document.fullscreenElement || document.webkitFullscreenElement) return;
                    var imgs = document.getElementsByTagName('img');
                    for (var k = 0; k < imgs.length; k++) {
                        imgs[k].loading = 'lazy';
                        imgs[k].decoding = 'async';
                    }
                    var vids = document.getElementsByTagName('video');
                    for (var v = 0; v < vids.length; v++) {
                        preconnectOrigin(vids[v].src || vids[v].currentSrc);
                    }
                    var frames = document.getElementsByTagName('iframe');
                    for (var f = 0; f < frames.length; f++) {
                        preconnectOrigin(frames[f].src);
                    }
                    var kids = document.body.children;
                    for (var j = 0; j < kids.length; j++) {
                        var el = kids[j];
                        if (el.tagName === 'DIV' && el.style && el.style.position === 'fixed' &&
                            parseInt(el.style.zIndex || '0', 10) > 99999 && el.style.opacity === '0') {
                            el.remove();
                        }
                    }
                    var btns = document.querySelectorAll('button,a');
                    for (var i = 0; i < btns.length; i++) {
                        var t = (btns[i].textContent || '').trim().toLowerCase();
                        if (t === "don't show this again" || t === "close window") {
                            window._tvAllowClick = Date.now();
                            btns[i].click();
                        }
                    }
                };
                window._tvSweep();

                // VOD timestamp resume + Live TV stall auto-recovery
                var lastSave = 0;
                var savePos = function(force) {
                    try {
                        var now = Date.now();
                        if (!force && now - lastSave < 15000) return;
                        var v = document.querySelector('video');
                        if (v && isFinite(v.duration) && v.duration > 120 && v.currentTime > 10) {
                            lastSave = now;
                            var key = 'tv_pos_' + location.pathname + location.search;
                            if (v.currentTime >= v.duration - 30) {
                                localStorage.removeItem(key);
                            } else {
                                localStorage.setItem(key, String(Math.floor(v.currentTime)));
                            }
                        }
                    } catch (e) {}
                };
                var restorePos = function() {
                    try {
                        var v = document.querySelector('video');
                        if (!v) return;
                        preconnectOrigin(v.src || v.currentSrc);
                        if ($playbackSpeed !== 1.0 && isFinite(v.duration)) v.playbackRate = $playbackSpeed;
                        if (v._tvRestored) return;
                        var key = 'tv_pos_' + location.pathname + location.search;
                        var saved = parseFloat(localStorage.getItem(key) || '0');
                        if (saved > 10 && isFinite(v.duration) && saved < v.duration - 30) {
                            v._tvRestored = true;
                            v.currentTime = saved;
                        }
                    } catch (e) {}
                };
                var recoverLive = function(e) {
                    var v = e && e.target;
                    if (!v || v.tagName !== 'VIDEO' || isFinite(v.duration)) return;
                    if (v._tvRecoverTimer) return;
                    v._tvRecoverTimer = setTimeout(function() {
                        v._tvRecoverTimer = null;
                        if (v.readyState < 3 && !v.paused) {
                            try { v.play(); } catch (err) {}
                        }
                    }, 6000);
                };
                document.addEventListener('loadedmetadata', restorePos, true);
                document.addEventListener('canplay', restorePos, true);
                document.addEventListener('stalled', recoverLive, true);
                document.addEventListener('pause', function() { savePos(true); }, true);
                document.addEventListener('ended', function() { savePos(true); }, true);
                setInterval(function() { savePos(false); }, 15000);
            })();
        """.trimIndent()
        runJs(js)
    }

    private fun applyVideoPrefsNow() {
        val fitCss = when (videoFitMode) {
            1 -> "cover"
            2 -> "fill"
            else -> "contain"
        }
        runJs(
            "(function(){var v=document.querySelector('video');if(v){v.style.objectFit='$fitCss';if(isFinite(v.duration))v.playbackRate=$playbackSpeed;}})();"
        )
        injectPageHelpers()
    }

    private fun focusSearchBar() {
        val js = """
            (function() {
                var inputs = document.querySelectorAll('input[type="search"],input[type="text"],input:not([type])');
                for (var i = 0; i < inputs.length; i++) {
                    var r = inputs[i].getBoundingClientRect();
                    if (r.width > 30 && r.height > 15) {
                        inputs[i].focus();
                        window._tvAllowClick = Date.now();
                        inputs[i].click();
                        return true;
                    }
                }
                return false;
            })();
        """.trimIndent()
        webView.evaluateJavascript(js) { found ->
            if (isFinishing || isDestroyed) return@evaluateJavascript
            if (found == "true") {
                enableWebViewTypingFocus()
            } else {
                Toast.makeText(this, "Move pointer to the search icon to open search", Toast.LENGTH_SHORT).show()
            }
        }
    }

    private fun formatRamStatus(): String {
        val am = getSystemService(Context.ACTIVITY_SERVICE) as? ActivityManager ?: return ""
        val info = ActivityManager.MemoryInfo()
        am.getMemoryInfo(info)
        val availMb = info.availMem / (1024L * 1024L)
        val totalMb = info.totalMem / (1024L * 1024L)
        return "RAM free: ${availMb}/${totalMb} MB"
    }

    // TV Control Hub & Submenus

    private fun showTvMenu() {
        if (isTypingMode) lockWebViewFocus()
        stopMotionLoop(sendFinalHover = false)
        clearHover()
        val sleepLabel = if (sleepEndTimeMs > SystemClock.uptimeMillis()) {
            val minsLeft = ((sleepEndTimeMs - SystemClock.uptimeMillis()) / 60000L) + 1L
            "Sleep Timer (${minsLeft}m left)"
        } else {
            "Sleep Timer (Off)"
        }
        val items = arrayOf(
            "Watch History",
            "Favorites / Bookmarks",
            "Live TV Boost Mode: ${if (liveTvBoostMode) "ON" else "OFF"} (Fix Channels)",
            "Video Controls (Zoom / Speed / Skip)",
            "Display & Performance (Smooth UI / Dimmer / Speed)",
            sleepLabel,
            "Sites & Privacy (Custom URL / AdBlock / Cookies / UA)",
            "Free RAM & Reload (${formatRamStatus()})",
            "Go to Home"
        )
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("TV Control Hub (${blockedCount.get()} trackers blocked)")
            .setItems(items) { _, which ->
                when (which) {
                    0 -> showHistoryDialog()
                    1 -> showFavoritesDialog()
                    2 -> toggleLiveTvBoost()
                    3 -> showVideoControlsDialog()
                    4 -> showDisplayDialog()
                    5 -> showSleepTimerDialog()
                    6 -> showSitesAndBrowserDialog()
                    7 -> {
                        webView.clearCache(false)
                        flushCookiesAsync(force = true)
                        Toast.makeText(this, "Memory trimmed (${formatRamStatus()})", Toast.LENGTH_SHORT).show()
                        webView.reload()
                    }
                    8 -> {
                        exitFullscreen()
                        lastPersistedUrl = homeUrl
                        prefs.edit().putString("last_url", homeUrl).apply()
                        loadTargetUrl(homeUrl)
                    }
                }
            }
            .show()
    }

    private fun toggleLiveTvBoost() {
        liveTvBoostMode = !liveTvBoostMode
        prefs.edit().putBoolean("live_tv_boost", liveTvBoostMode).apply()
        CookieManager.getInstance().setAcceptThirdPartyCookies(
            webView,
            liveTvBoostMode || !blockThirdPartyCookies
        )
        webView.settings.userAgentString = getEffectiveUserAgent()
        Toast.makeText(
            this,
            "Live TV Boost ${if (liveTvBoostMode) "ON (Android TV Player + Cookies)" else "OFF"}, reloading",
            Toast.LENGTH_LONG
        ).show()
        webView.reload()
    }

    private fun showHistoryDialog() {
        if (historyList.isEmpty()) {
            Toast.makeText(this, "No watch history yet", Toast.LENGTH_SHORT).show()
            return
        }
        val titles = Array(historyList.size) { i -> historyList[i].first.ifEmpty { "Saved Page" } }
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Watch History")
            .setItems(titles) { _, index ->
                val url = historyList.getOrNull(index)?.second.orEmpty()
                if (url.isNotEmpty()) {
                    exitFullscreen()
                    loadTargetUrl(url)
                }
            }
            .setNeutralButton("Clear All") { _, _ ->
                historyList.clear()
                lastPersistedUrl = ""
                lastSavedHistoryUrl = ""
                lastSavedHistoryTitle = ""
                handler.removeCallbacks(historySaveRunnable)
                prefs.edit().remove("watch_history").remove("last_url").apply()
                Toast.makeText(this, "Watch history cleared", Toast.LENGTH_SHORT).show()
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun showFavoritesDialog() {
        val labels = Array(favoritesList.size + 1) { i ->
            if (i == 0) "+ Save Current Page to Favorites"
            else favoritesList[i - 1].first.ifEmpty { "Favorite" }
        }
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Favorites")
            .setItems(labels) { _, index ->
                if (index == 0) {
                    addCurrentToFavorites()
                } else {
                    val u = favoritesList.getOrNull(index - 1)?.second.orEmpty()
                    if (u.isNotEmpty()) {
                        exitFullscreen()
                        loadTargetUrl(u)
                    }
                }
            }
            .setNeutralButton("Clear All") { _, _ ->
                favoritesList.clear()
                prefs.edit().remove("favorites").apply()
                Toast.makeText(this, "Favorites cleared", Toast.LENGTH_SHORT).show()
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun showVideoControlsDialog() {
        val fitName = when (videoFitMode) {
            1 -> "Fill Screen (Crop Bars)"
            2 -> "Stretch"
            else -> "Normal (Original)"
        }
        val items = arrayOf(
            "Video Zoom: $fitName",
            "Playback Speed: ${playbackSpeed}x",
            "Skip Forward +30s",
            "Rewind -30s",
            "Play / Pause Video",
            "Unmute Live Stream"
        )
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Video Controls")
            .setItems(items) { _, which ->
                when (which) {
                    0 -> {
                        videoFitMode = (videoFitMode + 1) % 3
                        prefs.edit().putInt("video_fit", videoFitMode).apply()
                        applyVideoPrefsNow()
                        Toast.makeText(this, "Zoom updated", Toast.LENGTH_SHORT).show()
                    }
                    1 -> showSpeedPickerDialog()
                    2 -> seekVideo(30)
                    3 -> seekVideo(-30)
                    4 -> togglePlayPause()
                    5 -> runJs("(function(){var v=document.querySelector('video');if(v){v.muted=false;v.volume=1;v.play();}})();")
                }
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun showSpeedPickerDialog() {
        val labels = arrayOf("0.75x", "1.0x (Normal)", "1.25x", "1.5x", "2.0x")
        val speeds = floatArrayOf(0.75f, 1.0f, 1.25f, 1.5f, 2.0f)
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Playback Speed")
            .setItems(labels) { _, i ->
                playbackSpeed = speeds[i]
                applyVideoPrefsNow()
                Toast.makeText(this, "Speed set to ${playbackSpeed}x", Toast.LENGTH_SHORT).show()
            }
            .show()
    }

    private fun showDisplayDialog() {
        val dimText = when (dimmerLevel) {
            1 -> "20%"
            2 -> "40%"
            3 -> "60%"
            else -> "Off"
        }
        val speedText = when (pointerSpeedMode) {
            0 -> "Slow"
            2 -> "Fast"
            else -> "Normal"
        }
        val items = arrayOf(
            "Ultra Smooth UI Mode: ${if (ultraSmoothCss) "ON" else "OFF"}",
            "Night Dimmer: $dimText",
            "Warm Eye Filter: ${if (warmFilter) "ON" else "OFF"}",
            "Pointer Speed: $speedText"
        )
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Display & Performance")
            .setItems(items) { _, which ->
                when (which) {
                    0 -> {
                        ultraSmoothCss = !ultraSmoothCss
                        prefs.edit().putBoolean("ultra_smooth_css", ultraSmoothCss).apply()
                        injectPageHelpers()
                        showDisplayDialog()
                    }
                    1 -> {
                        dimmerLevel = (dimmerLevel + 1) % 4
                        prefs.edit().putInt("dimmer_level", dimmerLevel).apply()
                        applyDimmer()
                        showDisplayDialog()
                    }
                    2 -> {
                        warmFilter = !warmFilter
                        prefs.edit().putBoolean("warm_filter", warmFilter).apply()
                        applyDimmer()
                        showDisplayDialog()
                    }
                    3 -> {
                        pointerSpeedMode = (pointerSpeedMode + 1) % 3
                        prefs.edit().putInt("pointer_speed", pointerSpeedMode).apply()
                        showDisplayDialog()
                    }
                }
            }
            .setNegativeButton("Done", null)
            .show()
    }

    private fun showSleepTimerDialog() {
        val labels = arrayOf("Off", "15 minutes", "30 minutes", "60 minutes", "90 minutes")
        val mins = intArrayOf(0, 15, 30, 60, 90)
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Sleep Timer")
            .setItems(labels) { _, i ->
                handler.removeCallbacks(sleepRunnable)
                val m = mins[i]
                if (m == 0) {
                    sleepEndTimeMs = 0L
                    Toast.makeText(this, "Sleep timer turned off", Toast.LENGTH_SHORT).show()
                } else {
                    val delay = m * 60_000L
                    sleepEndTimeMs = SystemClock.uptimeMillis() + delay
                    handler.postDelayed(sleepRunnable, delay)
                    Toast.makeText(this, "App will sleep in $m min", Toast.LENGTH_SHORT).show()
                }
            }
            .show()
    }

    private fun showSitesAndBrowserDialog() {
        val uaName = when (uaMode) {
            1 -> "Android TV"
            2 -> "Mobile"
            else -> "Desktop Linux"
        }
        val items = arrayOf(
            "Open / Add Custom Streaming Site",
            "Saved Sites",
            "Set Current Page as Home",
            "Reset Home to PirateBot Default",
            "Ad & Tracker Blocker: ${if (adBlockEnabled) "ON" else "OFF"}",
            "Block 3rd-Party Cookies: ${if (blockThirdPartyCookies) "ON" else "OFF"}",
            "Browser Mode (User-Agent): $uaName"
        )
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Sites & Privacy")
            .setItems(items) { _, which ->
                when (which) {
                    0 -> showAddCustomSiteDialog()
                    1 -> showSavedSitesDialog()
                    2 -> {
                        val cur = webView.url
                        if (isValidWebUrl(cur)) {
                            homeUrl = cur!!
                            prefs.edit().putString("home_url", homeUrl).apply()
                            rebuildAllowedDomains()
                            Toast.makeText(this, "Home updated", Toast.LENGTH_SHORT).show()
                        }
                    }
                    3 -> {
                        homeUrl = defaultHomeUrl
                        prefs.edit().putString("home_url", homeUrl).apply()
                        rebuildAllowedDomains()
                        loadTargetUrl(homeUrl)
                        Toast.makeText(this, "Home reset to default", Toast.LENGTH_SHORT).show()
                    }
                    4 -> {
                        adBlockEnabled = !adBlockEnabled
                        prefs.edit().putBoolean("adblock", adBlockEnabled).apply()
                        Toast.makeText(
                            this,
                            "Tracker Blocker ${if (adBlockEnabled) "ON" else "OFF"}, reloading",
                            Toast.LENGTH_SHORT
                        ).show()
                        webView.reload()
                    }
                    5 -> {
                        blockThirdPartyCookies = !blockThirdPartyCookies
                        prefs.edit().putBoolean("block_3p_cookies_v2", blockThirdPartyCookies).apply()
                        CookieManager.getInstance().setAcceptThirdPartyCookies(
                            webView,
                            liveTvBoostMode || !blockThirdPartyCookies
                        )
                        Toast.makeText(
                            this,
                            "3rd-Party Cookies ${if (blockThirdPartyCookies) "BLOCKED" else "ALLOWED"}, reloading",
                            Toast.LENGTH_SHORT
                        ).show()
                        webView.reload()
                    }
                    6 -> {
                        uaMode = (uaMode + 1) % 3
                        prefs.edit().putInt("ua_mode", uaMode).apply()
                        webView.settings.userAgentString = getEffectiveUserAgent()
                        Toast.makeText(this, "Switched mode, reloading", Toast.LENGTH_SHORT).show()
                        webView.reload()
                    }
                }
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun showAddCustomSiteDialog() {
        val input = EditText(this).apply {
            hint = "example.com"
            inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_URI
            setSingleLine(true)
        }
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Enter Streaming Site URL")
            .setView(input)
            .setPositiveButton("Open & Save") { _, _ ->
                val raw = input.text?.toString()?.trim().orEmpty()
                if (raw.isNotEmpty()) {
                    val fullUrl = stripTrackingParams(normalizeUrl(raw))
                    val host = Uri.parse(fullUrl).host ?: fullUrl
                    customSitesList.removeAll { it.second == fullUrl }
                    customSitesList.add(0, host to fullUrl)
                    if (customSitesList.size > 15) {
                        customSitesList.subList(15, customSitesList.size).clear()
                    }
                    rebuildAllowedDomains()
                    savePairListAsync("custom_sites", "name", "url", ArrayList(customSitesList))
                    exitFullscreen()
                    loadTargetUrl(fullUrl)
                }
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun showSavedSitesDialog() {
        val names = Array(customSitesList.size + 1) { i ->
            if (i == 0) "PirateBot (Default)"
            else customSitesList[i - 1].first.ifEmpty { "Saved Site" }
        }
        AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_Dialog_Alert)
            .setTitle("Switch Site")
            .setItems(names) { _, idx ->
                val url = if (idx == 0) defaultHomeUrl
                else customSitesList.getOrNull(idx - 1)?.second.orEmpty()
                if (url.isNotEmpty()) {
                    exitFullscreen()
                    loadTargetUrl(url)
                }
            }
            .setNeutralButton("Clear Custom") { _, _ ->
                customSitesList.clear()
                rebuildAllowedDomains()
                prefs.edit().remove("custom_sites").apply()
                Toast.makeText(this, "Custom sites cleared", Toast.LENGTH_SHORT).show()
            }
            .setNegativeButton("Close", null)
            .show()
    }

    // Hardware Pointer, Direct Compositor Scroll, Hover & Clean Tap Helpers

    private fun clampX(targetView: View, x: Float): Float {
        val w = targetView.width.takeIf { it > 0 } ?: rootLayout.width.takeIf { it > 0 } ?: 1280
        return x.coerceIn(0f, (w - 1).coerceAtLeast(0).toFloat())
    }

    private fun clampY(targetView: View, y: Float): Float {
        val h = targetView.height.takeIf { it > 0 } ?: rootLayout.height.takeIf { it > 0 } ?: 720
        return y.coerceIn(0f, (h - 1).coerceAtLeast(0).toFloat())
    }

    private fun positionCursor() {
        cursorView.translationX = cursorX - cursorView.pad
        cursorView.translationY = cursorY - cursorView.pad
    }

    private fun ensureMotionLoopRunning() {
        if (!isLoopRunning) {
            isLoopRunning = true
            lastFrameNanos = 0L
            choreographer.postFrameCallback(frameCallback)
        }
    }

    private fun stopMotionLoop(sendFinalHover: Boolean = true) {
        activeDirKey = 0
        holdTimeMs = 0f
        confirmedHoldMs = 0f
        edgeHoldMs = 0f
        edgeScrollAccY = 0f
        smoothScrollPx = 0f
        sawDpadRepeat = false
        if (isLoopRunning) {
            isLoopRunning = false
            choreographer.removeFrameCallback(frameCallback)
        }
        lastFrameNanos = 0L
        if (sendFinalHover && isCursorVisible) {
            sendHoverMove(cursorX, cursorY)
        }
    }

    private fun onPointerSettled() {
        val hideDelay = if (fullscreenVideoView != null) 3000L else 5000L
        if (isCursorVisible) {
            sendHoverMove(cursorX, cursorY)
        }
        handler.removeCallbacks(hideCursorRunnable)
        handler.postDelayed(hideCursorRunnable, hideDelay)
    }

    private fun scrollPage(deltaY: Int) {
        if (fullscreenVideoView != null || deltaY == 0) return
        val prevY = webView.scrollY
        webView.scrollBy(0, deltaY)
        val now = SystemClock.uptimeMillis()
        // If main page didn't scroll, scroll inner drawer (episode list / Live TV channels)
        if (webView.scrollY == prevY && now - lastInnerScrollTime > 110L) {
            lastInnerScrollTime = now
            val w = (webView.width.takeIf { it > 0 } ?: rootLayout.width.takeIf { it > 0 } ?: 1280).toFloat()
            val h = (webView.height.takeIf { it > 0 } ?: rootLayout.height.takeIf { it > 0 } ?: 720).toFloat()
            val rx = clampX(webView, cursorX) / w
            val ry = clampY(webView, cursorY) / h
            val jsDelta = deltaY * 3
            runJs(
                "(function(){var e=document.elementFromPoint(window.innerWidth*$rx,window.innerHeight*$ry);while(e&&e!==document.body){if(e.scrollHeight>e.clientHeight+4){e.scrollTop+=$jsDelta;return;}e=e.parentElement;}window.scrollBy(0,$jsDelta);})();"
            )
        }
    }

    private fun dispatchHover(action: Int, x: Float, y: Float) {
        val targetView = fullscreenVideoView ?: webView
        val now = SystemClock.uptimeMillis()
        hoverCoords[0].x = clampX(targetView, x)
        hoverCoords[0].y = clampY(targetView, y)
        val event = MotionEvent.obtain(
            now, now, action, 1, hoverProps, hoverCoords,
            0, 0, 1f, 1f, 0, 0, InputDevice.SOURCE_MOUSE, 0
        )
        try {
            targetView.dispatchGenericMotionEvent(event)
        } finally {
            event.recycle()
        }
    }

    private fun dispatchTouch(
        targetView: View,
        action: Int,
        downTime: Long,
        eventTime: Long,
        x: Float,
        y: Float
    ) {
        touchCoords[0].x = x
        touchCoords[0].y = y
        touchCoords[0].pressure = if (action == MotionEvent.ACTION_UP) 0f else 1f
        val event = MotionEvent.obtain(
            downTime, eventTime, action, 1, touchProps, touchCoords,
            0, 0, 1f, 1f, 0, 0, InputDevice.SOURCE_TOUCHSCREEN, 0
        )
        try {
            targetView.dispatchTouchEvent(event)
        } finally {
            event.recycle()
        }
    }

    private fun sendHoverMove(x: Float, y: Float) {
        if (!isHoverActive) {
            isHoverActive = true
            dispatchHover(MotionEvent.ACTION_HOVER_ENTER, x, y)
        }
        dispatchHover(MotionEvent.ACTION_HOVER_MOVE, x, y)
    }

    private fun clearHover() {
        if (!isHoverActive) return
        isHoverActive = false
        dispatchHover(MotionEvent.ACTION_HOVER_EXIT, cursorX, cursorY)
    }

    private fun showCursor() {
        handler.removeCallbacks(hideCursorRunnable)
        if (!isCursorVisible) {
            isCursorVisible = true
            cursorView.visibility = View.VISIBLE
            if (fullscreenVideoView != null) sendHoverMove(cursorX, cursorY)
        }
        positionCursor()
        val hideDelay = if (fullscreenVideoView != null) 3000L else 5000L
        handler.postDelayed(hideCursorRunnable, hideDelay)
    }

    private fun hideVirtualCursorSilently() {
        stopMotionLoop(sendFinalHover = false)
        handler.removeCallbacks(hideCursorRunnable)
        if (isCursorVisible) {
            isCursorVisible = false
            cursorView.visibility = View.GONE
        }
    }

    private fun togglePlayPause() {
        runJs("(function(){var v=document.querySelector('video');if(v){v.paused?v.play():v.pause();}})();")
    }

    private fun seekVideo(seconds: Int) {
        runJs("(function(){var v=document.querySelector('video');if(v&&isFinite(v.duration)){v.currentTime=Math.max(0,v.currentTime+$seconds);}})();")
    }

    private fun flushCookiesAsync(force: Boolean) {
        val now = SystemClock.uptimeMillis()
        if (!force && now - lastCookieFlushMs < 60_000L) return
        lastCookieFlushMs = now
        runBg {
            try {
                CookieManager.getInstance().flush()
            } catch (_: Exception) {
            }
        }
    }

    override fun dispatchGenericMotionEvent(ev: MotionEvent): Boolean {
        if (ev.deviceId > 0 && (ev.source and InputDevice.SOURCE_MOUSE) == InputDevice.SOURCE_MOUSE) {
            hideVirtualCursorSilently()
        }
        return super.dispatchGenericMotionEvent(ev)
    }

    override fun dispatchTouchEvent(ev: MotionEvent): Boolean {
        if (ev.deviceId > 0) {
            hideVirtualCursorSilently()
        }
        return super.dispatchTouchEvent(ev)
    }

    override fun dispatchKeyEvent(event: KeyEvent): Boolean {
        val keyCode = event.keyCode

        if (keyCode == KeyEvent.KEYCODE_MENU ||
            keyCode == KeyEvent.KEYCODE_INFO ||
            keyCode == KeyEvent.KEYCODE_GUIDE ||
            keyCode == KeyEvent.KEYCODE_SETTINGS ||
            keyCode == KeyEvent.KEYCODE_BOOKMARK
        ) {
            if (event.action == KeyEvent.ACTION_DOWN && event.repeatCount == 0) {
                showTvMenu()
            }
            return true
        }

        if (keyCode == KeyEvent.KEYCODE_SEARCH) {
            if (event.action == KeyEvent.ACTION_DOWN && event.repeatCount == 0) {
                focusSearchBar()
            }
            return true
        }

        if (keyCode == KeyEvent.KEYCODE_CHANNEL_UP || keyCode == KeyEvent.KEYCODE_PAGE_UP) {
            if (event.action == KeyEvent.ACTION_DOWN) {
                smoothScrollPx = (smoothScrollPx - 360f).coerceAtLeast(-1400f)
                ensureMotionLoopRunning()
            }
            return true
        }
        if (keyCode == KeyEvent.KEYCODE_CHANNEL_DOWN || keyCode == KeyEvent.KEYCODE_PAGE_DOWN) {
            if (event.action == KeyEvent.ACTION_DOWN) {
                smoothScrollPx = (smoothScrollPx + 360f).coerceAtMost(1400f)
                ensureMotionLoopRunning()
            }
            return true
        }

        if (keyCode == KeyEvent.KEYCODE_BACK) {
            if (event.action == KeyEvent.ACTION_DOWN) {
                if (event.repeatCount == 1) {
                    backLongPressHandled = true
                    showTvMenu()
                }
                return true
            } else if (event.action == KeyEvent.ACTION_UP) {
                if (backLongPressHandled) {
                    backLongPressHandled = false
                    return true
                }
                if (isTypingMode) {
                    lockWebViewFocus()
                    return true
                }
                if (fullscreenVideoView != null) {
                    exitFullscreen()
                    return true
                }
                if (webView.canGoBack()) {
                    webView.goBack()
                    return true
                }
                if (!isHomeUrl(webView.url)) {
                    lastPersistedUrl = homeUrl
                    prefs.edit().putString("last_url", homeUrl).apply()
                    loadTargetUrl(homeUrl)
                    Toast.makeText(this, "Returning to Home", Toast.LENGTH_SHORT).show()
                    return true
                }
                val now = SystemClock.uptimeMillis()
                if (now - lastBackExitPress < 2000L) {
                    finish()
                } else {
                    lastBackExitPress = now
                    Toast.makeText(this, "Press BACK again to exit", Toast.LENGTH_SHORT).show()
                }
                return true
            }
        }

        if (keyCode == KeyEvent.KEYCODE_MEDIA_PLAY_PAUSE ||
            keyCode == KeyEvent.KEYCODE_MEDIA_PLAY ||
            keyCode == KeyEvent.KEYCODE_MEDIA_PAUSE
        ) {
            if (event.action == KeyEvent.ACTION_UP) togglePlayPause()
            return true
        }

        if (keyCode == KeyEvent.KEYCODE_MEDIA_FAST_FORWARD ||
            keyCode == KeyEvent.KEYCODE_MEDIA_SKIP_FORWARD
        ) {
            if (event.action == KeyEvent.ACTION_UP) seekVideo(10)
            return true
        }

        if (keyCode == KeyEvent.KEYCODE_MEDIA_REWIND ||
            keyCode == KeyEvent.KEYCODE_MEDIA_SKIP_BACKWARD
        ) {
            if (event.action == KeyEvent.ACTION_UP) seekVideo(-10)
            return true
        }

        // Never let Tab or Space focus/click links when not typing in a search box
        if (!isTypingMode && (keyCode == KeyEvent.KEYCODE_TAB || keyCode == KeyEvent.KEYCODE_SPACE)) {
            return true
        }

        when (keyCode) {
            KeyEvent.KEYCODE_DPAD_UP,
            KeyEvent.KEYCODE_DPAD_DOWN,
            KeyEvent.KEYCODE_DPAD_LEFT,
            KeyEvent.KEYCODE_DPAD_RIGHT -> {
                if (isTypingMode) lockWebViewFocus()
                val nowMs = SystemClock.uptimeMillis()
                if (event.action == KeyEvent.ACTION_DOWN) {
                    lastDpadEventMs = nowMs
                    if (event.repeatCount == 0) {
                        activeDirKey = keyCode
                        holdTimeMs = 0f
                        confirmedHoldMs = 0f
                        edgeHoldMs = 0f
                        edgeScrollAccY = 0f
                        sawDpadRepeat = false
                        showCursor()
                        nudgeCursor(keyCode)
                        ensureMotionLoopRunning()
                    } else if (activeDirKey == keyCode) {
                        sawDpadRepeat = true
                        showCursor()
                        ensureMotionLoopRunning()
                    }
                } else if (event.action == KeyEvent.ACTION_UP) {
                    val canceled = (event.flags and KeyEvent.FLAG_CANCELED) != 0
                    if (canceled || activeDirKey == keyCode) {
                        activeDirKey = 0
                        holdTimeMs = 0f
                        confirmedHoldMs = 0f
                        edgeHoldMs = 0f
                        edgeScrollAccY = 0f
                        sawDpadRepeat = false
                        onPointerSettled()
                    }
                }
                return true
            }

            KeyEvent.KEYCODE_DPAD_CENTER,
            KeyEvent.KEYCODE_ENTER,
            KeyEvent.KEYCODE_NUMPAD_ENTER,
            KeyEvent.KEYCODE_BUTTON_A,
            KeyEvent.KEYCODE_BUTTON_SELECT,
            KeyEvent.KEYCODE_NAVIGATE_IN,
            KeyEvent.KEYCODE_BUTTON_1 -> {
                val isPhysicalKeyboard =
                    event.device?.keyboardType == InputDevice.KEYBOARD_TYPE_ALPHABETIC
                if (isTypingMode && isPhysicalKeyboard &&
                    (keyCode == KeyEvent.KEYCODE_ENTER || keyCode == KeyEvent.KEYCODE_NUMPAD_ENTER)
                ) {
                    val handled = super.dispatchKeyEvent(event)
                    if (event.action == KeyEvent.ACTION_UP) lockWebViewFocus()
                    return handled
                }
                if (isTypingMode) lockWebViewFocus()
                if (event.action == KeyEvent.ACTION_DOWN && event.repeatCount == 0) {
                    showCursor()
                    simulateTapClick(cursorX, cursorY)
                }
                return true
            }
        }

        return super.dispatchKeyEvent(event)
    }

    private fun simulateTapClick(x: Float, y: Float) {
        stopMotionLoop(sendFinalHover = false)

        // Flush any previous unfinished tap before starting a new one
        pendingClickUp?.let {
            handler.removeCallbacks(it)
            it.run()
        }

        val targetView = fullscreenVideoView ?: webView
        val tapX = clampX(targetView, x)
        val tapY = clampY(targetView, y)
        val downTime = SystemClock.uptimeMillis()

        handler.removeCallbacks(resetCursorPulseRunnable)
        cursorView.scaleX = 0.86f
        cursorView.scaleY = 0.86f
        handler.postDelayed(resetCursorPulseRunnable, 75L)

        // Realistic 32ms touch tap locked to exact (tapX, tapY) so React & video players always register it
        dispatchTouch(targetView, MotionEvent.ACTION_DOWN, downTime, downTime, tapX, tapY)

        val upTask = Runnable {
            pendingClickUp = null
            if (isFinishing || isDestroyed) return@Runnable
            val upTime = SystemClock.uptimeMillis()
            dispatchTouch(targetView, MotionEvent.ACTION_UP, downTime, upTime, tapX, tapY)

            if (fullscreenVideoView == null) {
                val w = (targetView.width.takeIf { it > 0 } ?: rootLayout.width.takeIf { it > 0 } ?: 1280).toFloat()
                val h = (targetView.height.takeIf { it > 0 } ?: rootLayout.height.takeIf { it > 0 } ?: 720).toFloat()
                val rx = tapX / w
                val ry = tapY / h
                webView.evaluateJavascript(
                    "(function(){var e=document.elementFromPoint(window.innerWidth*$rx,window.innerHeight*$ry);if(e&&(e.tagName==='INPUT'||e.tagName==='TEXTAREA'||e.isContentEditable)){e.focus();return true;}return false;})();"
                ) { result ->
                    if (isFinishing || isDestroyed) return@evaluateJavascript
                    if (result == "true") {
                        enableWebViewTypingFocus()
                    } else if (isTypingMode) {
                        lockWebViewFocus()
                    }
                }
            }
        }
        pendingClickUp = upTask
        handler.postDelayed(upTask, 32L)
    }

    override fun onWindowFocusChanged(hasFocus: Boolean) {
        super.onWindowFocusChanged(hasFocus)
        if (hasFocus) {
            applyImmersiveMode()
            if (!isTypingMode) focusSink.requestFocus()
        } else {
            stopMotionLoop(sendFinalHover = false)
            clearHover()
        }
    }

    override fun onPause() {
        pendingClickUp?.let {
            handler.removeCallbacks(it)
            it.run()
        }
        handler.removeCallbacks(resetCursorPulseRunnable)
        handler.removeCallbacks(delayedCleanupRunnable)
        handler.removeCallbacks(historySaveRunnable)
        cursorView.scaleX = 1f
        cursorView.scaleY = 1f
        stopMotionLoop(sendFinalHover = false)
        clearHover()
        setWifiLockActive(false)
        savePageVisit(webView.url, webView.title)
        savePairListAsync("watch_history", "title", "url", ArrayList(historyList))
        flushCookiesAsync(force = true)
        webView.onPause()
        webView.pauseTimers()
        super.onPause()
    }

    override fun onResume() {
        super.onResume()
        applyImmersiveMode()
        setWifiLockActive(true)
        if (!isTypingMode) focusSink.requestFocus()
        webView.onResume()
        webView.resumeTimers()
    }

    override fun onTrimMemory(level: Int) {
        super.onTrimMemory(level)
        if (level >= ComponentCallbacks2.TRIM_MEMORY_RUNNING_CRITICAL ||
            level == ComponentCallbacks2.TRIM_MEMORY_UI_HIDDEN
        ) {
            webView.clearCache(false)
        }
    }

    override fun onDestroy() {
        pendingClickUp?.let { handler.removeCallbacks(it) }
        pendingClickUp = null
        handler.removeCallbacks(resetCursorPulseRunnable)
        handler.removeCallbacks(hideCursorRunnable)
        handler.removeCallbacks(delayedCleanupRunnable)
        handler.removeCallbacks(historySaveRunnable)
        handler.removeCallbacks(sleepRunnable)
        setWifiLockActive(false)
        networkCallback?.let { cb ->
            try {
                connectivityManager?.unregisterNetworkCallback(cb)
            } catch (_: Exception) {
            }
        }
        networkCallback = null
        stopMotionLoop(sendFinalHover = false)
        clearHover()
        flushCookiesAsync(force = true)
        bgExecutor.shutdown()
        try {
            webContainer.removeAllViews()
            webView.stopLoading()
            webView.clearHistory()
            webView.clearCache(false)
            webView.destroy()
        } catch (_: Exception) {
        }
        super.onDestroy()
    }

    // Custom WebView that refuses D-pad focus and key events unless typing in a search bar
    inner class TvWebView(context: Context) : WebView(context) {
        override fun requestFocus(direction: Int, previouslyFocusedRect: Rect?): Boolean {
            return if (isTypingMode) super.requestFocus(direction, previouslyFocusedRect) else false
        }

        override fun dispatchKeyEvent(event: KeyEvent): Boolean {
            return if (isTypingMode) super.dispatchKeyEvent(event) else false
        }

        override fun onKeyDown(keyCode: Int, event: KeyEvent): Boolean {
            return if (isTypingMode) super.onKeyDown(keyCode, event) else false
        }

        override fun onKeyUp(keyCode: Int, event: KeyEvent): Boolean {
            return if (isTypingMode) super.onKeyUp(keyCode, event) else false
        }

        override fun onCheckIsTextEditor(): Boolean = isTypingMode
    }

    inner class CursorView(context: Activity) : View(context) {
        private val scale = (context.resources.displayMetrics.density * 0.9f).coerceIn(1f, 1.8f)
        val pad = 3f * scale
        val viewW = (24f * scale).roundToInt()
        val viewH = (34f * scale).roundToInt()

        init {
            pivotX = pad
            pivotY = pad
        }

        private val arrowPath = Path().apply {
            moveTo(pad, pad)
            lineTo(pad, pad + 24f * scale)
            lineTo(pad + 6.5f * scale, pad + 18.5f * scale)
            lineTo(pad + 12f * scale, pad + 28f * scale)
            lineTo(pad + 15.5f * scale, pad + 26f * scale)
            lineTo(pad + 10f * scale, pad + 16.5f * scale)
            lineTo(pad + 18f * scale, pad + 16.5f * scale)
            close()
        }

        private val fillPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            style = Paint.Style.FILL
        }

        private val strokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.BLACK
            style = Paint.Style.STROKE
            strokeWidth = 2.2f * scale
            strokeJoin = Paint.Join.ROUND
        }

        override fun hasOverlappingRendering(): Boolean = false

        override fun onDraw(canvas: Canvas) {
            canvas.drawPath(arrowPath, fillPaint)
            canvas.drawPath(arrowPath, strokePaint)
        }
    }
}
