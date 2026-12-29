#!/usr/bin/env python3
"""A local server for the site. python3 site/serve.py [port], then open http://localhost:8765/site/. The tests start their own, on a free port.
Like GitHub, it also has the site at /loose-ends/, and shows 404.html for every address of the site that does not exist."""
import errno, functools, os, re, sys, threading
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from data import HOME

ROOT = Path(__file__).resolve().parent.parent; PUBLIC = re.sub(r"https?://[^/]+", "", HOME)
class Quiet(SimpleHTTPRequestHandler):
    log = None
    def translate_path(self, path):
        f = super().translate_path("/site/" + path[len(PUBLIC):] if path.startswith(PUBLIC) else path)
        if self.log is not None: self.log.add(f); os.path.isdir(f) and self.log.add(os.path.join(f, "index.html"))
        return f
    def send_error(self, code, message=None, explain=None):
        lost = Path(self.directory) / "site/404.html"
        if code != 404 or not self.path.startswith(("/site/", PUBLIC)) or not self.path.split("?")[0].endswith(("/", ".html")) or not lost.is_file(): return super().send_error(code, message, explain)
        page = lost.read_bytes(); self.send_response(404); self.send_header("Content-Type", "text/html; charset=utf-8"); self.send_header("Content-Length", str(len(page))); self.end_headers()
        if self.command != "HEAD": self.wfile.write(page)
    def log_message(self, *a): pass
    def handle(self):
        try: super().handle()
        except (BrokenPipeError, ConnectionResetError): pass      # a page that closes halfway
class Server(ThreadingHTTPServer): daemon_threads = True; request_queue_size = 128
def start(root=ROOT, port=0, log=None):
    """a server in the background. Returns the address of the site in it. log: a set that gets every file that is asked for"""
    s = Server(("127.0.0.1", port), functools.partial(type("Noting", (Quiet,), {"log": log}), directory=str(root))); threading.Thread(target=s.serve_forever, daemon=True).start()
    return f"http://localhost:{s.server_port}/site/"
if __name__ == "__main__":
    try:
        port = int(sys.argv[1]) if len(sys.argv) > 1 else 8765
        if not 0 <= port <= 65535:
            raise ValueError
        url = start(port=port)
    except ValueError:
        sys.exit("Use a port from 0 to 65535; 0 chooses a free port.")
    except OSError as exc:
        if exc.errno != errno.EADDRINUSE:
            raise
        sys.exit(f"Port {port} is already in use. Run python3 site/serve.py 0 to choose a free port.")
    print(url, "(Ctrl+C stops it)", flush=True)
    try: threading.Event().wait()
    except KeyboardInterrupt: pass
