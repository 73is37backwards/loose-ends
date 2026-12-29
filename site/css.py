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


def bundles(source):
    """One stylesheet per page, in the original cascade order.

    Only entire top-level ranges dedicated exclusively to experiences or to
    reference pages may use a bundle marker. The remainder is shared.
    """
    sheets = {"site": [], "experiences": []}
    target = None
    for line in source.splitlines(keepends=True):
        if line.startswith("/* @bundle "):
            name = line.strip().removeprefix("/* @bundle ").removesuffix(" */")
            if target or name not in sheets:
                raise ValueError(f"unexpected CSS bundle: {line.strip()}")
            target = name
        elif line.strip() == "/* @endbundle */":
            if target is None:
                raise ValueError("unmatched CSS end marker")
            target = None
        else:
            for name in (sheets if target is None else (target,)):
                sheets[name].append(line)
    if target:
        raise ValueError(f"unterminated CSS bundle: {target}")
    return {name: "".join(lines) for name, lines in sheets.items()}
