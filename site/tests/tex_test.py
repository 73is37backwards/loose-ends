"""python3 site/tests/tex_test.py : what site/tex.py makes of a formula: where a quotient gets a bar and where it keeps its slash, how high roots are, and which brackets grow."""
import re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent)); import metadata, tex
bad = []
def eq(name, got, want):
    if got != want: bad.append(name); print("  PROBLEM", name, "\n    is ", got, "\n    not", want)
def bars(t, block=False): return "".join(tex.bars(tex.tokens(t), block))
STAYS = [r"O(n\log n/\log\log n)", r"(1/3,1/2)", r"\log(b/a)", r"\mathbb R/\mathbb Z", r"t^{-1/p}", r"a_{k/2}", r"((n-2)/p)^p", r"q^p\bigl(1-\ln^{-2}(b/a)\bigr)", r"\sum_{i<n}(d_i/d_{i+1})^r", r"\frac{a/b}2", r"|a/b|"]
for t in STAYS: eq(t, bars(t), "".join(t.split()))
for t, want in [(r"1/2", r"\frac{1}{2}"), (r"-1/4<t<1/4", r"-\frac{1}{4}<t<\frac{1}{4}"), (r"q=p/(p-1)", r"q=\frac{p}{p-1}"), (r"(1+\sqrt5)/2", r"\frac{1+\sqrt5}{2}"), (r"(1+x)^g/2", r"\frac{(1+x)^g}{2}"), (r"(a)(b)/2", r"\frac{(a)(b)}{2}"),
                (r"\sqrt{n\log n/\log\log n}", r"\sqrt{\frac{n\logn}{\log\logn}}"), (r"\big(n-\tau(G)\big)/\sqrt n", r"\frac{n-\tau(G)}{\sqrtn}"), (r"M/(n-1)!", r"\frac{M}{(n-1)!}"), (r"\sum_{j=0}^w g_j/g_w\to 1", r"\sum_{j=0}^w\frac{g_j}{g_w}\to1"),
                (r"1/\mathbb P(X\ge z)=1", r"\frac{1}{\mathbbP(X\gez)}=1"), (r"1/\max(i,j)", r"\frac{1}{\max(i,j)}"), (r"T_k(X)/T(X)\to0", r"\frac{T_k(X)}{T(X)}\to0"), (r"\|a+b\|/2", r"\frac{\|a+b\|}{2}"), (r"1/|-x|", r"\frac{1}{|-x|}"), (r"(x,y)/2", r"\frac{(x,y)}{2}"), (r"\overline{a/b}", r"\overline{\frac{a}{b}}"), (r"{a+b}/2", r"\frac{{a+b}}{2}"), (r"1/\hat f", r"\frac{1}{\hatf}"), (r"1/\mathrm{vol}(K)", r"\frac{1}{\mathrm{vol}(K)}"), (r"a\oplus b/2", r"a\oplus\frac{b}{2}"), (r"\begin{cases}x/2\end{cases}", r"\begin{cases}\frac{x}{2}\end{cases}"), (r"\left|g\right|/2", r"\frac{\left|g\right|}{2}"),
                (r"x^2/10000", r"\frac{x^2}{10000}"), (r"z/\sqrt{\log(2/z)}", r"\frac{z}{\sqrt{\log(2/z)}}")]: eq(t, bars(t), want)
eq("on a line of its own, inside brackets too", bars(r"V\lfloor(n+1)/3\rfloor(50/21)^w", True), r"V\lfloor\frac{n+1}{3}\rfloor(\frac{50}{21})^w")
for t in (r"a/bc", r"1/2n", r"/2", r"a/", r"n/2\log n", r"C/\sqrt n(1+o(1))", r"1/\pi(1+x)", r"x/n(n+1)"):
    try: tex.mathml(t); eq("nobody knows what is divided in " + t, "a formula", "an error")
    except AssertionError: pass
roots = {t: tex.mathml(t) for t in (r"\sqrt n", r"\sqrt{n\log n}", r"\sqrt2")}
for t, m in roots.items(): eq("the strut of " + t, m.count(tex.STRUT + "</msqrt>"), 1)
eq("a root over a fraction needs none", tex.STRUT in tex.mathml(r"\sqrt{a/b}"), False)
grown = tex.mathml(r"f(\frac x2)+g(y)"); eq("only brackets round a fraction grow", (grown.count('<mo>(</mo>'), grown.count('<mo stretchy="false">(</mo>')), (1, 1))
eq("half-open brackets", re.sub("<[^>]*>", "", tex.mathml(r"[\frac12,1)")), "[12,1)"); eq("words keep their spaces", "is odd" in tex.mathml(r"n\text{ is odd}"), True)
# A raw word keeps its interior spaces, but the following math does not.
eq("raw word ends at its closing brace", tex.tokens(r"\text{is odd} x"), [r"\text", "{", "i", "s", " ", "o", "d", "d", "}", "x"])
grouped = tex.mathml(r"(\frac12)^2")
eq("power of a bracketed fraction is a superscript", ("<msup>" in grouped, "<mover>" in grouped), (True, False))
eq("a root index keeps its slash in display math", bars(r"\sqrt[1/2]{x}/3", True), r"\frac{\sqrt[1/2]{x}}{3}")
eq("nested parentheses do not close an outer bar", bars(r"a/|(|x|)|"), r"\frac{a}{|(|x|)|}")
eq("an absolute value after a bracket", bars(r"(x)|a+b|/2"), r"\frac{(x)|a+b|}{2}")
eq("a root with an index is a divisor", bars(r"1/\sqrt[3]{x}"), r"\frac{1}{\sqrt[3]{x}}")
eq("an absolute value with one term is a divisor", bars(r"a/|x|"), r"\frac{a}{|x|}")
eq("a fraction of two digits ends with them", bars(r"\frac12{a/b}"), r"\frac12{\frac{a}{b}}")
eq("strip an outer grouping but keep the nested ordered pair", bars(r"((a,b))/c"), r"\frac{(a,b)}{c}")
for t in (r"\alpha/", r"{a", r"a}", r"\nothing"):
    try: tex.mathml(t); eq("a broken formula: " + t, "a formula", "an error")
    except (AssertionError, ValueError): pass

for t, want in ((r"\frac ab", "a/b"), (r"\frac1{2n}", "1/(2n)"), (r"\frac12n", "(1/2)n"), (r"\frac{x^2}2", "(x^(2))/2"), (r"(1-\frac sk)^2", "(1−s/k)^(2)"), (r"\frac ab(x)", "(a/b)(x)"), (r"\frac12+\frac13", "1/2+1/3")): eq("in plain text " + t, metadata.math_text(tex.mathml(t)).replace(" ", ""), want)
print(f"{len(bad)} problems with the formulas" if bad else "The formulas are as they should be"); sys.exit(bool(bad))
