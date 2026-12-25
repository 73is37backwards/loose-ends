// The engine of Safari, driven line by line. Each line in is a JSON object with "do": go, js, back, wait, shot, size or quit; each line out is its answer.
import WebKit
class Loaded: NSObject, WKNavigationDelegate {
  var then: ((String?) -> Void)?
  func webView(_ w: WKWebView, didFinish n: WKNavigation!) { let f = then; then = nil; f?(nil) }
  func webView(_ w: WKWebView, didFail n: WKNavigation!, withError e: Error) { let f = then; then = nil; f?(e.localizedDescription) }
  func webView(_ w: WKWebView, didFailProvisionalNavigation n: WKNavigation!, withError e: Error) { let f = then; then = nil; f?(e.localizedDescription) }
}
let app = NSApplication.shared; app.setActivationPolicy(.prohibited)
let win = NSWindow(contentRect: NSRect(x: 40, y: 40, width: 1440, height: 900), styleMask: [.borderless], backing: .buffered, defer: false), set = WKWebViewConfiguration(), loaded = Loaded()
set.websiteDataStore = .nonPersistent()      // nothing is left behind, and nothing of the user's is read
set.userContentController.addUserScript(WKUserScript(source: "window.__bad=[];addEventListener('error',e=>__bad.push(e.message||('did not load: '+(e.target.src||e.target.href))),true);addEventListener('unhandledrejection',e=>__bad.push(String(e.reason)))", injectionTime: .atDocumentStart, forMainFrameOnly: true))
let v = WKWebView(frame: win.contentView!.bounds, configuration: set); v.navigationDelegate = loaded; v.autoresizingMask = [.width, .height]; win.contentView = v
// a window that nobody notices, but that is on screen: without that Safari stops drawing
win.alphaValue = 0.02; win.ignoresMouseEvents = true; win.level = .floating; win.collectionBehavior = [.canJoinAllSpaces, .fullScreenAuxiliary, .stationary]; win.orderFrontRegardless()
func say(_ x: Any) { let d = try! JSONSerialization.data(withJSONObject: ["v": x], options: [.fragmentsAllowed]); FileHandle.standardOutput.write(d + "\n".data(using: .utf8)!); next() }
func next() { DispatchQueue.global().async { guard let l = readLine(), let m = try? JSONSerialization.jsonObject(with: l.data(using: .utf8)!) as? [String: Any], let k = m["do"] as? String else { exit(0) }; DispatchQueue.main.async { act(k, m) } } }
func act(_ k: String, _ m: [String: Any]) {
  let after = { (e: String?) in DispatchQueue.main.asyncAfter(deadline: .now() + (m["wait"] as? Double ?? 0.5)) { say(e ?? "ok") } }
  switch k {
  case "go": loaded.then = after; v.load(URLRequest(url: URL(string: m["url"] as! String)!))
  case "back": loaded.then = nil; v.goBack(); after(nil)
  case "wait": after(nil)      // while a page changes, a script that waits would never answer
  case "size": win.appearance = NSAppearance(named: m["dark"] as? Bool == true ? .darkAqua : .aqua); win.setContentSize(NSSize(width: m["w"] as! Double, height: m["h"] as! Double)); after(nil)
  case "js": v.callAsyncJavaScript(m["code"] as! String, arguments: [:], in: nil, in: .page) { r in switch r { case .success(let x): say(x ?? NSNull()); case .failure(let e): say(["error": "\((e as NSError).userInfo["WKJavaScriptExceptionMessage"] ?? e as Any)"]) } }
  case "shot": v.takeSnapshot(with: nil) { i, e in if let t = i?.tiffRepresentation, let b = NSBitmapImageRep(data: t), let p = b.representation(using: .png, properties: [:]) { try? p.write(to: URL(fileURLWithPath: m["file"] as! String)); say("ok") } else { say(["error": "no picture"]) } }
  default: exit(0)
  }
}
next(); app.run()
