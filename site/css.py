"""A conservative CSS formatter for the site.

Whitespace at rule and declaration boundaries is dispensable. Everything
inside strings, selectors, functions and values is preserved, including
escapes, token-separating comments and spaces in calc().
"""
import re

TOKEN = re.compile(
    r'''/\*[\s\S]*?\*/|"(?:\\[\s\S]|[^"\\])*"|'(?:\\[\s\S]|[^'\\])*'|\\[\s\S]|[()\[\]{};]'''
)


def segments(source):
    """Split only at CSS structural punctuation and comments at that level."""
    depth = 0
    start = 0
    for match in TOKEN.finditer(source):
        value = match[0]
        if value in ("(", "["):
            depth += 1
        elif value in (")", "]"):
            depth -= 1
        elif not depth and (value in ("{", "}", ";") or value.startswith("/*")):
            yield "text", source[start:match.start()]
            yield ("comment" if value.startswith("/*") else value), value
            start = match.end()
    yield "text", source[start:]


def compact(source):
    """Remove only formatting around structural boundaries and rule comments."""
    out = []
    at_boundary = True
    for kind, value in segments(source):
        if kind == "text":
            if not at_boundary:
                out.append(value)
            elif value.strip():
                out.append(value.lstrip())
                at_boundary = False
        elif kind == "comment":
            if not at_boundary:
                # A comment within a selector or declaration may separate tokens.
                out.append(value)
        else:
            if out and not at_boundary:
                out[-1] = out[-1].rstrip()
            out.append(value)
            at_boundary = True
    return "".join(out) + "\n"


def readable(source):
    """Lay out existing rules for review without changing their declarations."""
    lines = []
    level = 0
    chunk = ""

    def emit(text):
        if text.strip():
            lines.append("  " * level + text.strip())

    for kind, value in segments(source):
        if kind == "text":
            chunk += value
        elif kind == "comment":
            if chunk.strip():
                chunk += value
            else:
                emit(value)
                chunk = ""
        elif kind == "{":
            emit(chunk.rstrip() + " {")
            chunk = ""
            level += 1
        elif kind == ";":
            emit(chunk.rstrip() + ";")
            chunk = ""
        else:
            emit(chunk)
            chunk = ""
            level -= 1
            emit("}")
    emit(chunk)
    return "\n".join(lines) + "\n"
