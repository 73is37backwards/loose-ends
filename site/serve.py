#!/usr/bin/env python3
"""A local server for the site. python3 site/serve.py [port], then open http://localhost:8765/site/. The tests start their own, on a free port."""
import functools, os, sys, threading
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
class Quiet(SimpleHTTPRequestHandler):
    log = None
    def translate_path(self, path):
        f = super().translate_path(path)
        if self.log is not None: self.log.add(f); os.path.isdir(f) and self.log.add(os.path.join(f, "index.html"))
        return f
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
    print(start(port=int(sys.argv[1]) if len(sys.argv) > 1 else 8765), "(Ctrl+C stops it)")
    try: threading.Event().wait()
    except KeyboardInterrupt: pass
