"""TeX to MathML for the small part of TeX used in the READMEs. Unknown commands stop the build."""
import re, html
GREEK = dict(alpha="α", beta="β", gamma="γ", delta="δ", varepsilon="ε", epsilon="ϵ", eta="η", theta="θ", lambda_="λ", mu="μ", nu="ν", xi="ξ", pi="π", rho="ρ", sigma="σ", tau="τ", phi="ϕ", varphi="φ", chi="χ", psi="ψ", omega="ω", kappa="κ", zeta="ζ", Gamma="Γ", Delta="Δ", Theta="Θ", Lambda="Λ", Sigma="Σ", Phi="Φ", Psi="Ψ", Omega="Ω", Pi="Π", ell="ℓ", infty="∞", emptyset="∅", partial="∂", hbar="ℏ")
GREEK["lambda"] = GREEK.pop("lambda_")
OPS = dict(ge="≥", geq="≥", le="≤", leq="≤", ne="≠", neq="≠", to="→", rightarrow="→", mapsto="↦", subseteq="⊆", subset="⊂", supseteq="⊇", notin="∉", times="×", cdot="·", pm="±", mp="∓", mid="∣", nmid="∤", sim="∼", asymp="≍", approx="≈", equiv="≡", gtrsim="≳", lesssim="≲", cap="∩", cup="∪", setminus="∖", circ="∘", ldots="…", dots="…", cdots="⋯", lbrace="{", rbrace="}", langle="⟨", rangle="⟩", lfloor="⌊", rfloor="⌋", lceil="⌈", rceil="⌉", lvert="|", rvert="|", lVert="‖", rVert="‖", oplus="⊕", land="∧", lor="∨", ast="∗", prime="′", iff="⇔", implies="⇒", Rightarrow="⇒", forall="∀", exists="∃", ll="≪", gg="≫", cong="≅", quad=" ", colon=":")
OPS["in"] = "∈"; OPS["|"] = "‖"; OPS["{"] = "{"; OPS["}"] = "}"
FUN = "log ln cos sin tan cosh sinh tanh arctan exp gcd max min sup inf det limsup liminf lim Var mod dim deg".split()
BIG = dict(sum="∑", int="∫", prod="∏", bigcup="⋃", bigcap="⋂")
FENCE = set("()[]|‖⟨⟩⌊⌋⌈⌉{}")
BB = dict(R="ℝ", Z="ℤ", N="ℕ", Q="ℚ", C="ℂ", F="𝔽", P="ℙ", E="𝔼", T="𝕋")
SCR = {c: chr(0x1D49C + ord(c) - 65) for c in "ACDGJKNOPQSTUVWXYZ"}; SCR.update(B="ℬ", E="ℰ", F="ℱ", H="ℋ", I="ℐ", L="ℒ", M="ℳ", R="ℛ")
STRUT = '<mspace width="0" height=".74em" depth=".2em"/>'      # roots side by side are equally high, whatever letter is in them
esc = html.escape

PAIRS = {"(": ")", "[": "]", r"\{": r"\}", r"\lbrace": r"\rbrace", r"\lfloor": r"\rfloor", r"\lceil": r"\rceil", r"\langle": r"\rangle", r"\lvert": r"\rvert", r"\lVert": r"\rVert"}; SHUT = set(PAIRS.values())
SIZE = re.compile(r"\\([bB]ig+[lrm]?|left|right)$"); FRACS = {r"\frac", r"\dfrac", r"\tfrac"}; RAW = {r"\operatorname", r"\mathrm", r"\text", r"\begin", r"\end"}; FACES = {r"\mathbb", r"\mathcal"}
SIGNS = set("+-=<>,;:|&") | {r"\\", r"\quad", r"\qquad", r"\pm", r"\mp"} | {"\\" + c for c in "ge geq le leq ne neq to rightarrow mapsto subseteq subset supseteq in notin mid nmid sim asymp approx equiv gtrsim lesssim cap cup setminus ldots dots cdots land lor iff implies Rightarrow ll gg cong colon oplus ast circ".split()}
WALLS = {"|", r"\|"}; CALLED = {r"\mathbb", r"\mathcal", r"\operatorname", r"\mathrm"}; DRESSED = {r"\sqrt", r"\hat", r"\widehat", r"\bar", r"\overline"}

def tokens(t):
    out = []
    for x in re.findall(r"\\[A-Za-z]+|\\.|\d+(?:\.\d+)?|\s+|.", t, re.S):
        if not x.isspace(): out.append(x)
        elif len(out) > 1 and "{" in out and out[len(out) - 1 - out[::-1].index("{") - 1] in RAW and "}" not in out[len(out) - out[::-1].index("{"):]: out.append(x)      # a space counts only in words
    return out
def unit(T, i):
    """where the sign, the group or the pair of brackets that begins at i ends"""
    i += i < len(T) and bool(SIZE.match(T[i])); d = 0
    if T[i:i + 1] and T[i] in WALLS: return wall(T, i) or i + 1
    while i < len(T):
        d += (T[i] == "{" or T[i] in PAIRS) - (T[i] == "}" or T[i] in SHUT); i += 1
        if d <= 0: break
    return i
def wall(T, i):
    """an upright bar opens and closes with the same sign: where the pair that begins at i ends, or 0 if it is not one"""
    d = 0
    for j in range(i + 1, len(T)):
        if not d and T[j] == T[i] and j > i + 1: return j + 1
        d += (T[j] == "{" or T[j] in PAIRS) - (T[j] == "}" or T[j] in SHUT)
        if d < 0: break
    return 0
def scripts(T, i):
    while i < len(T) and T[i] in ("_", "^", "'", "!"): i = unit(T, i + 1) if T[i] in "_^" else i + 1
    return i
def factor(T, i):
    """where the factor that begins at i ends: log log n, π, f(x), a pair of brackets, each with its exponent. Brackets belong to the name of a function or to one letter around one letter; after anything else they may be another factor"""
    named = False
    while i < len(T) and T[i][1:] in FUN: i = scripts(T, i + 1); named = True
    first = T[i] if i < len(T) else ""; named |= first in CALLED
    if first in CALLED | DRESSED: i += 1
    if first == r"\sqrt" and T[i:i + 1] == ["["]: i = unit(T, i)
    i = scripts(T, unit(T, i))
    return scripts(T, unit(T, i)) if T[i:i + 1] == ["("] and first not in PAIRS and (named or first.isalpha() and unit(T, i) == i + 3) else i
def bare(T):
    """the part of a fraction leaves the brackets that it needed beside a slash, but a pair (x, y) keeps its own"""
    a = bool(T) and bool(SIZE.match(T[0])); inner = T[a + 1:len(T) - 1 - a]
    if len(T) < 3 or T[a] != "(" or unit(T, 0) != len(T): return T
    i = 0
    while i < len(inner):
        if inner[i] in (",", ";"): return T
        i = unit(inner, i)
    return inner
def bars(T, block):
    """A quotient written with a slash gets its bar. The slash stays in exponents and indices, inside another fraction, between two sets as in R/Z and, in a line of text, inside brackets, which would have to grow. What is divided goes back to the last sign or sum; the divisor is one factor, so a/bc has to be written with \\frac."""
    out = []; at = i = 0
    while i < len(T):
        x = T[i]; j = i + 1
        if x in "_^": j = unit(T, j)
        elif x in RAW or x in FACES: j = unit(T, j)
        elif x in FRACS or x == r"\binom": j = j + 1 if T[j][0].isdigit() and len(T[j]) > 1 else unit(T, unit(T, j))
        elif x[1:] in BIG and x[0] == "\\": j = scripts(T, j)
        elif x == r"\sqrt" and T[j:j + 1] == ["["]: j = unit(T, j)
        elif x == "{": j = unit(T, i); assert T[j - 1] == "}", f"a group that never closes: {''.join(T)}"; out += [x, *bars(T[i + 1:j - 1], block), "}"]; i = j; continue
        elif x in PAIRS or x in WALLS and wall(T, i): j = unit(T, i); inner = T[i + 1:j - 1]; out += [x, *(bars(inner, block) if block else inner), T[j - 1]]; i = j; continue
        elif x == "/":
            j = factor(T, j); num, den, rest = out[at:], T[i + 1:j], T[j:j + 1]
            if not num[:1] == den[:1] == [r"\mathbb"]:
                assert num and den and (not rest or rest[0] in SIGNS | SHUT | {r"\,", r"\;", ".", r"\end"} or SIZE.match(rest[0])), f"what does the slash divide? Write \\frac in {''.join(T)}"
                out[at:] = [r"\frac", "{", *bare(num), "}", "{", *bare(den), "}"]; i = j; continue
            j = i + 1
        out += T[i:j]; i = j
        if x in SIGNS or x == r"\begin" or x[0] == "\\" and x[1:] in BIG: at = len(out)
    return out

class P:
    def __init__(s, t, block=False): s.t = bars(tokens(t), block); s.i = 0; s.src = t; s.block = block; s.deep = 0      # deep: inside an index or an exponent, where TeX leaves no space around the signs
    def peek(s):
        while s.i < len(s.t) and s.t[s.i].isspace(): s.i += 1
        return s.t[s.i] if s.i < len(s.t) else None
    def next(s): x = s.peek(); s.i += 1; return x
    def raw(s):
        assert s.next() == "{", s.src; d, o = 1, ""
        while True:
            x = s.t[s.i]; s.i += 1; d += (x == "{") - (x == "}")
            if not d: return o
            o += x
    def row(s, stop=()):
        out = []; after = False      # just after the name of a function
        while (x := s.peek()) is not None and x not in stop:
            sign = x in ("-", "+", r"\pm", r"\mp") and (not out or after or re.search(r"<mo[^>]*>[^<)\]|‖⌋⌉⟩}′…∞]*</mo>$", out[-1]))
            fun = x[0] == "\\" and (x[1:] in FUN or x[1:] in BIG); a, big = s.atom(); sub = sup = None
            if sign: a = a.replace("<mo", '<mo form="prefix"')
            n = 0
            while s.peek() == "'": s.next(); n += 1      # primes sit in the row: fonts already raise the glyph
            if n: a = f'<mrow>{a}<mo lspace="0" rspace="0">{"′" * n}</mo></mrow>'
            while s.peek() in ("_", "^", "'"):
                k = s.next()
                if k == "'": sup = (sup or "") + "<mo>′</mo>"
                elif k == "_": sub = s.small()
                else: sup = (sup or "") + s.small()
            if sup and sup.count("<m") > 1: sup = f"<mrow>{sup}</mrow>"
            t = ("munderover", "munder", "mover") if big else ("msubsup", "msub", "msup")
            if sub and sup: a = f"<{t[0]}>{a}{sub}{sup}</{t[0]}>"
            elif sub: a = f"<{t[1]}>{a}{sub}</{t[1]}>"
            elif sup: a = f"<{t[2]}>{a}{sup}</{t[2]}>"
            thin = '<mspace width=".17em"/>'      # as TeX does around the name of a function and a sum
            if fun and out and not after and not re.search(r"<mo[^>]*>[^<)\]|‖⌋⌉⟩}]*</mo>$", out[-1]): out.append(thin)
            if out and out[-1].endswith('</mfrac>') and not a.startswith('<mo') and not a.startswith('<mspace'): out.append('<mspace width=".12em"/>')      # a root does not touch the bar beside it
            out.append(a)
            after = fun
            if fun and (y := s.peek()) and y not in stop and y not in ("(", "[", ",", ";", ")", "]", "\\lvert", "\\lVert", "\\lfloor", "\\lceil", "\\{", "\\langle") and not re.fullmatch(r"\\[bB]igg?l", y): out.append(thin)
        return "".join(out)
    def group(s):
        """what a command or an exponent takes: a group, or one sign. As in TeX, x^10 is x¹0 and \\frac12 is a half"""
        x = s.peek()
        if x and x[0].isdigit() and len(x) > 1: s.t[s.i:s.i + 1] = [x[0], x[1:]]
        return s.atom()[0]
    def small(s): s.deep += 1; r = s.group(); s.deep -= 1; return r
    def op(s, c, st=False):
        c = {"-": "−", "*": "∗"}.get(c, c); a = ' stretchy="false"' if c in FENCE and not st else ""
        if c in "|‖" and not st: a += ' lspace="0" rspace="0"'
        if c == "/": a = ' lspace="0" rspace="0"'
        if c in ".…": a = ' lspace="0" rspace="0"'
        if c in ",;" : a = ' separator="true"'
        if s.deep and "lspace" not in a and c not in FENCE: a += ' lspace="0" rspace="0"'
        return f"<mo{a}>{esc(c)}</mo>"
    def atom(s):
        x = s.next(); assert x is not None, s.src
        assert x not in "}&", s.src      # one that nobody opened
        if x == "{": r = s.row(("}",)); assert s.next() == "}", s.src; return f"<mrow>{r}</mrow>", False
        if x[0].isdigit(): return f"<mn>{x}</mn>", False
        if x.isalpha() and len(x) == 1: return f"<mi>{x}</mi>", False
        if x in PAIRS and FRACS & set(s.t[s.i:unit(s.t, s.i - 1)]):      # brackets grow with the fraction between them
            j = unit(s.t, s.i - 1); rest = s.t[j - 1:]; s.t = s.t[:j - 1]; r = s.row(); s.i = len(s.t); s.t += rest; y = s.next(); g = "<mfrac" in r
            return f"<mrow>{s.op(OPS.get(x[1:], x), g)}{r}{s.op(OPS.get(y[1:], y), g)}</mrow>", False
        if x[0] != "\\": return s.op(x), False
        c = x[1:]
        if c in GREEK: return f'<mi{" mathvariant=normal".replace("normal", chr(34) + "normal" + chr(34)) if c[0].isupper() else ""}>{GREEK[c]}</mi>', False
        if c in BIG: return f'<mo lspace="0" rspace="0">{BIG[c]}</mo>', c != "int"
        if c in FUN: return f"<mi>{dict(limsup='lim sup', liminf='lim inf').get(c, c)}</mi>", c in ("max", "min", "sup", "inf", "lim", "limsup", "liminf")
        if c in ("frac", "dfrac", "tfrac"): part = s.small if s.deep else s.group; return f"<mfrac>{part()}{part()}</mfrac>", False
        if c == "binom": return f'<mrow><mo>(</mo><mfrac linethickness="0">{s.group()}{s.group()}</mfrac><mo>)</mo></mrow>', False
        if c == "sqrt":
            if s.peek() == "[": s.next(); r = s.row(("]",)); s.next(); return f"<mroot>{s.group()}{r}</mroot>", False
            r = s.group(); low = not re.search("<m(frac|under|over|underover|table)[ >]", r); return f'<msqrt{" displaystyle=" + chr(34) + "false" + chr(34) if low and s.block else ""}>{r}{STRUT if low else ""}</msqrt>', False
        if c in ("widehat", "hat"):
            a = s.group()
            return f'<mover accent="true"{" class=" + chr(34) + "f" + chr(34) if ">f<" in a else ""}>{a}<mo>ˆ</mo></mover>', False      # Safari makes the hat of an f too wide
        if c in ("overline", "bar"): return f'<mover accent="true">{s.group()}<mo>¯</mo></mover>', False
        if c == "mathbb":
            t = s.raw() if s.peek() == "{" else s.next(); return f"<mi>{''.join(BB[k] for k in t)}</mi>", False
        if c == "mathcal":
            t = s.raw() if s.peek() == "{" else s.next(); return f"<mi>{''.join(SCR[k] for k in t)}</mi>", False
        if c in ("operatorname", "mathrm", "text"): return f'<mi mathvariant="normal">{esc(s.raw())}</mi>', False
        if c == "pmod": return f'<mspace width=".5em"/><mo>(</mo><mi>mod</mi><mspace width=".3em"/>{s.group()}<mo>)</mo>', False
        if c == "left":
            a = s.fence(); r = s.row(("\\right",)); s.next(); b = s.fence(); return s.pair(a, r, b), False
        if re.fullmatch(r"[bB]ig+l", c):      # a pair of large brackets is one group, so an exponent does not shrink the last one
            a = s.fence(); r = s.row(("\\bigr", "\\Bigr", "\\biggr", "\\Biggr")); assert s.next(), s.src; b = s.fence(); return s.pair(a, r, b), False
        if re.fullmatch(r"[bB]ig+[rm]?", c): return s.fence(), False
        if c == "begin":
            env = s.raw(); rows = [[""]]
            while True:
                rows[-1][-1] += s.row(("&", "\\\\", "\\end")); k = s.next()
                if k == "&": rows[-1].append("")
                elif k == "\\\\": rows.append([""])
                else: assert s.raw() == env; break
            T = "<mtable>" + "".join("<mtr>" + "".join(f"<mtd>{c_}</mtd>" for c_ in r) + "</mtr>" for r in rows if any(r)) + "</mtable>"
            return (f"<mrow><mo>{{</mo>{T}</mrow>" if env == "cases" else T), False
        if c in (",", ";", ":", " ", "quad", "qquad", "!"): return f'<mspace width="{ {",": ".17em", ":": ".22em", ";": ".28em", " ": ".3em", "quad": "1em", "qquad": "2em", "!": "0em"}[c]}"/>', False
        if c in OPS: return s.op(OPS[c]), False
        raise ValueError(f"unknown TeX command \\{c} in {s.src!r}")
    def pair(s, a, r, b):
        """in a line of text and around nothing tall, a large bracket is a larger letter: Safari leaves an empty space after one that stretches"""
        if not s.block and not re.search("<m(frac|root|sqrt|table|under|over|underover)[ >]", r): a, b = (x.replace("<mo", '<mo class="big" stretchy="false"') for x in (a, b))
        return f"<mrow>{a}{r}{b}</mrow>"
    def fence(s):
        x = s.next()
        if x == ".": return ""
        return s.op(OPS[x[1:]] if x[0] == "\\" else x, True)

def mathml(t, block=False):
    p = P(t.strip(), block); r = p.row(); assert p.peek() is None, t
    lead = not block and re.match(r"(<m(row|sub|sup|subsup)>)*<mi>p<", r)      # the p of the font stands off to the right: at the start of a formula it would look like a double space
    m = f'<math{' class="p"' if lead else ""}{" displaystyle=" + chr(34) + "true" + chr(34) if block else ""}><mrow translate="no">{r}</mrow></math>'      # Chrome translates n as a word. The inside is marked and not the formula: Edge takes a marked formula out of its sentence
    return f'<span class="eq">{m}</span>' if block else m      # a formula on its own line starts where the text does, a little further in
