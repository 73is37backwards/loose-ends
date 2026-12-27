"""python3 site/tests/small.py [accept] : a repository of nine invented problems, made so that every line of data.py, tex.py, build.py and add.py has work to do.
What comes out must be, letter by letter, what small.txt says. After a change that is meant, run it with `accept` and read what changed in small.txt with
git diff: that is the review. The end of small.txt are wrong data, each with what the person who wrote it is told."""
import difflib, hashlib, json, re, shutil, subprocess, sys, tempfile
from pathlib import Path
SITE = Path(__file__).resolve().parent.parent; WANT = SITE / "tests" / "small.txt"; PY = sys.executable

def page(title, source, status, author, st, ver, prior=None): return f"# {title}\n\n**Source:** {source}\n\n**Status:** {status}\n\n" + (f"**Author:** {author}\n\n" if author else "") + f"## Statement and result\n\n{st}\n\n" + (f"## Prior work\n\n{prior}\n\n" if prior else "") + f"## Verification and files\n\n{ver}\n"
NONE = ""      # most pages carry no Author line
README = {
 "alpha": page("Sums $a_n^2$ of a_b & more", "Erdős, [Problem 1](https://example.org/a_(b)), https://arxiv.org/abs/1234.56789 and <https://doi.org/10.1000/xyz_1>.\\", "proved, *fully*", "Zoë O’Neill", """
Let $n \\ge 1$. Then $a|b$, and ($x$) or $y$; the bound $\\sum_{k=1}^{n} a_k \\le \\int_0^1 f(x)+1234567$ holds, and also $\\sum_{k=1}^{n} a_k \\le \\int_0^1 f(x)+12345678$, at once. The last that stays in its line and the first that scrolls: $f(x)+123456789012345$, $f(x)+1234567890123456$.
A "second" line, it's with `code < $5` and a \\* star,\\
broken here,  
and there.

$$\\frac{a}{b} = c$$

### A *small* heading

| Left $a|b$ | Right \\| side |
| :--- | :--- |
| 1 | **two** |
| 3 | [four](../beta) |
| 5 | six |
- one, _slanted_, a_b_c, _x_y, __x and \\_so\\_
  goes on
- two

- three

1. first
2. second

1. third
- another
  1. inside

After the list, see https://example.org/a?b=1&c=(2), or (http://example.org/x_y_).
```lean
## not a section
theorem x : 1 < 2
```
Straight after the code.
```
one
```
```
```
#### Deep
End, with 2*3*4 and [a [nested] name](lean/main.lean#L3), [the paper](paper.pdf), [itself](#statement), [the folder](lean), [all](../../RESULTS.md).
""".strip(), "- **Lean** checks it.\n\n![a picture](paper.pdf)\n", "Known to [Gauss](http://example.org/?a=1&b=2), see arXiv https://arxiv.org/pdf/math/0123456 and https://arxiv.org/abs/1234.56789."),
 "beta": page("Beta of $\\binom{n}{2}$", "Turán, 1952", "refuted", NONE, "No.\n\n- one\n\n- two", "A program."),
 "gamma": page("Gamma, an earlier step", "nobody knows", "partial", NONE, "Half of it.", "By hand."),
 "delta": page("Delta", "Erdős 1900", "Partial", "A. Person (the first half)", "For $n=2$ only.", "Mixed."),
 "epsilon": page("Epsilon", "a talk, 2020", "proved", NONE, "Yes.", "Paper."),
 "zeta": page("Zeta", "Erdős and Turán, 1961", "Already known; proved again here", NONE, "Yes, triangles.", "Lean."),
 "eta_0007": page("Eta of k-term sums $a-b$", "a book, 2001", "proved", NONE, "| a | b |\n| - | - |\n| c | d |", "- a paper, which was read from its first line to its last one, and one step in Lean"),
 "theta": page("Theta", "Zelinsky, 1976", "proved", NONE, "Yes.", "Lean checks the whole result, from the definitions to the last line of the proof."),
 "iota": page("Iota", "Moser, 1948", "refuted", NONE, "No triangles.", "Lean."),
}
RESULTS = """# Results

## Proofs

| Problem | Result | Check | Notes | Origin |
| :--- | :--- | :--- | :--- | :--- |
| [Alpha](problems/alpha/) | The sum $a|b$ is at most $n^2$. | Lean | extends [gamma](problems/gamma) | part |
| [Epsilon](problems/epsilon/) | $x$ is small | Paper + checks | - | new |
| [Zeta](problems/zeta) | Yes. | Lean | - | again |
| [Eta](problems/eta_0007/) | With \\| a bar | Paper; Lean checks one step | - | new |
| [Theta](problems/theta/) | Always | Lean for the main part, [a file](RESULTS.md) for the rest | - | new |

## Refutations

| Problem | Result | Check | Notes | Origin |
| :--- | :--- | :--- | :--- | :--- |
| [Beta](problems/beta/) | False at $n = 5$ | Paper + checks | - | new |
| [Iota](problems/iota/) | False | Lean | - | new |

## Partial results and specific cases

| Problem | Result | Check | Notes | Origin |
| :--- | :--- | :--- | :--- | :--- |
| [Delta](problems/delta/) | Only $n=2$ | Lean | - | new |
"""
PROBLEMS = """# slug | field | year | who | question
alpha | Number theory | 1950 | Erdős, Turán; after Gauss | Is the sum of a-b & c < d always small?
beta | Number theory | 1952 | Turán | Is beta true?
# draft, to be written in plain words:
gamma | Number theory | - | - | Gamma, an earlier step
delta | Number theory | 1900 | Erdős | Is delta true?

epsilon | Number theory | 2020 | A, B, C | Is epsilon true?
zeta | Number theory | 1961 | Erdős, Turán; after Gauss | Is zeta true?
eta_0007 | Probability | - | Kolmogorov | Is eta true?
theta | Analysis | 1976 | Zelinsky, Kim, Sós; after Ito | Is theta true?
iota | Geometry | 1948 | Moser, Moser | Is iota true?
"""
ANSWERS = """alpha | Yes. The sum is at most $n^2$, *always*.
beta | No: it fails at 5.
# draft, to be written in plain words:
gamma | This is an earlier step of $m$
delta | Only for $n=2$.
epsilon | Yes!
zeta | Yes.
eta_0007 | Yes, $x$.
theta | Yes, for every number.
iota | Is it not?
"""
ROOMS = [dict(page="play", problem="theta", room="one", kind="A race", tint="analysis", name="Gold & blue", text="Press a number.", title="Theta <1>", desc="A \"game\".", script="play", needs=["race-core"], room_needs=["seeds"]),
         dict(page="tour", problem="iota", room="two", kind="A question", tint="geometry", name="Points", text="Turn it.", title="Iota", desc="A tour.", script="tour", needs=["stage"], room_needs=["circle-core", "stage"]),
         dict(page="third", problem="beta", room="one", kind="A fall", tint="number", name="Down", text="Drop it.", title="Beta", desc="A fall.", script="third", needs=["seeds"], room_needs=["race-core"])]
SRC = {"play": '<main id="main"><h1>Theta</h1>{{tag}}<p>So $x^2 \\le 3$, by {{lean problems/theta/lean/main.lean main_result}}.</p>{{pair 0 1 3 2 4 7}}{{divs 12 gold}}{{divs 7 blue}}{{next}}\n', "tour": '<main id="main"><h1>Iota</h1>{{tag}}{{part 2 The rule}}<p>By $y$ and $z$.</p><p>$$\\frac{a}{b}$$</p>{{next}}\n', "third": '<main id="main"><h1>Beta</h1>{{next}}\n'}
OBJECTS = """  def('loose_end', 'A knot.', () => 1);
  def('alpha', 'It\\'s 1 : 2 : 4.', () => {
    return 2;
  }, TOP);
  def('beta', 'Two "boxes" & more', () => 3);
"""
FILES = {"RESULTS.md": "# Results\n", "site/results.txt": RESULTS, "problems/alpha/paper.pdf": "", "problems/alpha/lean/main.lean": "import X\n\ntheorem a : 1", "problems/beta/my_paper.pdf": "", "problems/beta/a_paper_2.pdf": "", "problems/theta/lean/main.lean": "import X\nprivate theorem main_result2 : 0\n@[simp] theorem no\nprotected theorem main_result : 1\n",
         **{f"problems/{s}/README.md": t for s, t in README.items()}, "site/problems.txt": PROBLEMS, "site/answers.txt": ANSWERS, "site/experiences.json": json.dumps(ROOMS), **{f"site/src/{k}.html": t for k, t in SRC.items()}, "site/assets/objects.js": OBJECTS, "site/assets/solid.js": "solid",
         "site/assets/rooms.js": "  const R = {\n    one(el) { },\n    two(el) { }\n  };", **{f"site/assets/{x}": x for x in ("site.css", "icon.svg", "icon.png", *(f"{y}.js" for y in "shell flat find catalogue s3-core s3-minima circle-core race-core stage seeds play tour third".split()))}, **{f"site/assets/o/{s}-{t}.avif": s + t for s in ("loose_end", "alpha", "beta") for t in ("light", "dark", "light-big", "dark-big")},
         "site/draw.mjs": "console.log('it draws', ...process.argv.slice(2), /^http:.*site.$/.test(process.env.SITE_URL));process.exit(process.argv.includes('zeta')?1:0)", "site/test.py": "import sys; print('then the tests:', *sys.argv[1:]); sys.exit(3)", "site/p/gone.html": '<meta name="generator" content="site/build.py">', "site/p/mine.html": "written by hand"}
def heroes(js):
    """the stamp of an object is the start of the SHA-1 of solid.js, of objects.js without its objects, and of the object. An object goes on until the next one"""
    L = re.split(r"\n(?=  def)", js); names = [re.search(r"'(\w+)'", x)[1] for x in L]; rest = "solid\n"
    return "".join(f"{s} | --x:{i} | width=\"9{i}\" | {hashlib.sha1((rest + b).encode()).hexdigest()[:10]}\n" for i, (s, b) in enumerate(zip(names, L)))
def make(top, change=()):
    F = {**FILES, "site/heroes.txt": heroes(OBJECTS + (OWN[0][2] if change is OWN else ""))}
    for f, a, b in change:
        if b is None: F.pop(f); continue
        assert a == "" or F.get(f, "").count(a) >= 1, (f, a); F[f] = F[f].replace(a, b, 1) if a else F.get(f, "") + b
    for f, t in F.items(): p = top / f; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(t)
    for f in ("build.py", "data.py", "tex.py", "add.py", "serve.py"): shutil.copy(SITE / f, top / "site" / f)
def run(top, what): p = subprocess.run([PY, "-B", what], cwd=top / "site", capture_output=True, text=True); e = p.stderr.strip().split("\n")[-1] if "Traceback" in p.stderr else p.stderr[-300:]; return f"({p.returncode}) " + (p.stdout + e).replace(str(top), "").strip()      # of a traceback only the message: the rest changes with the version of Python

TEX = r"""a+b ¦ -a+b ¦ (-1) ¦ a=-1 ¦ a - -b ¦ x^{-1} ¦ n! ¦ 3.14x ¦ a_1^2 ¦ a_{ij} ¦ x'^2 ¦ f' ¦ f'' ¦ f'(x) ¦ x^{a}{}^{b} ¦ \alpha\Gamma\lambda ¦ \infty -1 ¦ x\in A ¦ \{x\mid y\} ¦ \|x\| ¦ |x| ¦ a/b ¦ a,b;c ¦ a*b
\sum_{i=1}^n i ¦ \sum_i ¦ \prod^n ¦ \int_0^1 f ¦ \bigcup_{i} A_i ¦ \max_{x} f ¦ \limsup_n a_n ¦ \log x ¦ 2\log x ¦ \log(x) ¦ a\log\log n ¦ (\log n) ¦ \gcd(a,b) ¦ \sin^2 x ¦ n \mod 2 ¦ -\log x
\frac12 ¦ \frac{a+b}{c} ¦ \dfrac{1}{\sqrt{2}} ¦ \binom{n}{k} ¦ \sqrt[3]{x} ¦ \sqrt x ¦ \widehat{f} ¦ \hat f ¦ \overline{ab} ¦ \bar z ¦ \mathbb R ¦ \mathbb{NZ} ¦ \mathcal{AB} ¦ \mathcal H ¦ \operatorname{ord} ¦ \text{if } x ¦ \mathrm{d}x ¦ a\pmod{n}
\left(\frac ab\right) ¦ \left. x \right| ¦ \left\{ x \right\} ¦ \bigl(a+b\bigr)^2 ¦ \Bigl[ x \Bigr] ¦ \big| x \big| ¦ \bigl\lfloor x \bigr\rfloor ¦ \begin{cases} a & b \\ c & d \end{cases} ¦ \begin{matrix} 1 & 2 \\ 3 & 4 \\ \end{matrix} ¦ a\,b\;c\:d\ e\quad f\qquad g\!h
a \le b \ne c ¦ \lfloor x \rfloor - 1 ¦ \lvert x \rvert ¦ \ldots, n ¦ \prime ¦ x_{\max} ¦ {a}{b} ¦ a < b > c ¦ \langle x, y\rangle + 1 ¦ n^{\log n} ¦ \sum_{n \le x} \tau(n) \sim x\log x ¦ 10^{6} ¦ - ¦ \lim_{x \to 0} -x ¦ \exp x, y ¦ |\log x| ¦ a \cdot \log x
=_a^b ¦ \hat f_1^2 ¦ \widehat{f}_1^2 ¦ \bar z_1^2 ¦ \pmod{n}_1^2 ¦ \big|_1^2 ¦ \,_1^2 ¦ 2_1^2 ¦ {x}_1^2 ¦ \pi_1^2 ¦ \frac12_1^2 ¦ \binom12_1^2 ¦ \sqrt x_1^2 ¦ \sqrt[3]x_1^2 ¦ \mathbb R_1^2 ¦ \mathcal A_1^2 ¦ \text{a}_1^2 ¦ \left(x\right)_1^2 ¦ \bigl(x\bigr)_1^2 ¦ \begin{cases}a\end{cases}_1^2 ¦ \le_1^2 ¦ \int_1^2 ¦ \min_1^2 ¦ \inf_1 ¦ \sup_1 ¦ \lim_1 ¦ \liminf_1 ¦ \log_1^2 ¦ a_n' ¦ a_n'' ¦ x^2' ¦ x'_n^2 ¦ x^10 ¦ x_12^34 ¦ \frac345"""
def formulas():
    sys.path.insert(0, str(SITE)); from tex import mathml; out = []
    for t in re.split(r" ¦ |\n", TEX): out.append(f"{t}\n    {mathml(t)}")
    out.append(f"in a line of its own\n    {mathml(' x ', True)}")
    for t in (r"\frac{a+b}{c}^{\frac{c-d}{e}}", "p + q", "p_1"): out.append(f"{t}, in a line of its own\n    {mathml(t, True)}")
    for t in (r"\foo", "{a", r"\frac{a}", "a}", r"\mathbb{q}", "x^", r"\begin{cases} a"):
        try: out.append(f"{t}\n    WRONG {mathml(t)}")
        except Exception as x: out.append(f"{t}\n    stops: {type(x).__name__} {x}")
    return "\n".join(out)

NEW = page("Kappa and the constant $c_1$ of a graph with many edges in every one of its very long and winding cycles of odd length, once more", "Someone, arXiv https://arxiv.org/abs/1904.01234 (posted late)", "proved", NONE, "A sum of primes and of divisors of a number.", "Lean."); LAMBDA = page("Lambda", "old [notes](https://example.org/1812/x)", "partial", NONE, "The measure of a function of two variables.", "Paper.")
MU = page("M" + "any words " * 10 + "sixteen o six, seven", "[A](https://a.org/1812) and [B](https://arxiv.org/abs/2106.00001v2) of 1650 or 1920", "proved", NONE, "A graph with triangles.", "Lean.")
MORE = [("problems/beta_two/README.md", "", MU), ("problems/kappa/README.md", "", NEW), ("problems/lambda/README.md", "", LAMBDA), ("site/results.txt", "| [Epsilon]", "| [Kappa](problems/kappa/) | It is $a | b$ and [this](problems/lambda) | Lean | - | new |\n| [Mu](problems/beta_two) | So | Lean | - | new |\n| [Epsilon]")]
OWN = [("site/assets/objects.js", "", "".join(f"  def('{s}', 'Own.', () => 1);\n" for s in README if s not in ("alpha", "beta"))), *((f"site/assets/o/{s}-{t}.avif", "", s + t) for s in README if s not in ("alpha", "beta") for t in ("light", "dark", "light-big", "dark-big"))]
T, W = "site/problems.txt", "site/answers.txt"; E = "site/experiences.json"
KAPPA = ("problems/kappa/README.md", "", NEW); LINE = ("site/results.txt", "| [Epsilon]", "| [Kappa](problems/kappa/) | So | Lean | - | new |\n| [Epsilon]")
WRONG = {
 "one that waits, without a line": [KAPPA], "one that waits, with an author like none": [("problems/kappa/README.md", "", NEW.replace("## Statement", "**Author:** none (AI)\n\n## Statement")), LINE], "one that waits, with a broken link": [("problems/kappa/README.md", "", NEW + "\n[A](x.py)\n"), LINE], "one that waits, with a broken formula": [("problems/kappa/README.md", "", NEW + "\n$\\foo$\n"), LINE], "one that waits, with a broken line": [KAPPA, (LINE[0], LINE[1], LINE[2].replace("So", "[So](gone.md)"))],
 "a problem that loses its lines": [("site/problems.txt", "beta | Number theory | 1952 | Turán | Is beta true?\n", ""), ("site/answers.txt", "beta | No: it fails at 5.\n", "")],
 "a folder with a new name": [("problems/beta/README.md", "", None)], "four parts": [(T, " | Turán | Is beta", " | Is beta")], "a strange name": [(T, "beta |", "Beta-1 |")], "a line twice": [(T, "beta |", "alpha |")], "an empty part": [(T, " | Turán | Is", " |  | Is")],
 "no answer": [(W, "beta | No: it fails at 5.\n", "")], "no question": [(T, "beta | Number theory | 1952 | Turán | Is beta true?\n", "")], "a field": [(T, "| Probability |", "| Chance |")], "a year": [(T, "| 1952 |", "| 1499 |")], "a year to come": [(T, "| 1952 |", "| 2100 |")], "no question mark": [(T, "Is beta true?", "Beta is true.")], "no full stop": [(W, "fails at 5.", "fails at 5")],
 "a long question": [(T, "Is beta true?", "x" * 110 + "?")], "a question that just fits": [(T, "Is beta true?", "x" * 109 + "?")], "a long answer": [(W, "No: it fails at 5.", "x" * 300 + ".")], "an answer that just fits": [(W, "No: it fails at 5.", "x" * 299 + ".")], "a long draft": [(W, "This is an earlier step", "x" * 400)], "a long draft of a question": [(T, "Gamma, an", "x" * 111)],
 "a formula in a question": [(T, "Is beta true?", "Is $b$ true?")], "a name in bold": [(T, "| Turán |", "| **Turán** |")], "nobody posed it": [(T, "| Turán |", "| - |")],
 "a heading": [("site/results.txt", "## Refutations", "## Disproofs")], "no link in a line": [("site/results.txt", "[Beta](problems/beta/)", "Beta, problems/beta")], "an origin": [("site/results.txt", "| part |", "| old |")], "an origin that its README denies": [("site/results.txt", "| part |", "| again |")], "an origin that its README does not know": [("site/results.txt", "| again |", "| new |")], "six columns": [("site/results.txt", "| Only $n=2$ |", "| Only | $n=2$ |")], "two lines": [("site/results.txt", "[Iota](problems/iota/)", "[Iota](problems/beta/)")], "a line of nothing": [("site/results.txt", "problems/gamma)", "problems/gone)")],
 "no title": [("problems/beta/README.md", "# Beta", "Beta")], "no source": [("problems/beta/README.md", "**Source:** Turán, 1952\n\n", "")], "a section": [("problems/beta/README.md", "## Verification and files", "## Checks")], "two sections": [("problems/beta/README.md", "## Verification and files", "## Statement and result\n\nx\n\n## Verification")], "open code": [("problems/beta/README.md", "A program.", "```\nA program.")], "an author who is nobody": [("problems/beta/README.md", "## Statement", "**Author:** None\n\n## Statement")], "an author without a name": [("problems/beta/README.md", "## Statement", "**Author:** (AI)\n\n## Statement")], "an empty author": [("problems/beta/README.md", "## Statement", "**Author:**\n\n## Statement")],
 "two objects": [("site/assets/objects.js", "def('beta'", "def('alpha'")], "an object of nothing": [("site/assets/objects.js", "def('beta'", "def('nothing'")], "no common object": [("site/assets/objects.js", "  def('loose_end', 'A knot.', () => 1);\n", "")], "an old picture": [("site/assets/objects.js", "=> 3", "=> 4")], "every picture is old": [("site/assets/solid.js", "solid", "solid2")], "a lost picture": [("site/assets/o/beta-dark.avif", "", None), ("site/assets/o/beta-light-big.avif", "", None)], "no picture": [("site/heroes.txt", "beta |", "zeta |")],
 "an experience without a name": [(E, '"name": "Points"', '"name": ""')], "of nothing": [(E, '"problem": "iota"', '"problem": "nothing"')], "of a problem without a year": [(T, "iota | Geometry | 1948", "iota | Geometry | -")], "two of one problem": [(E, '"problem": "iota"', '"problem": "theta"')], "a taken name": [(E, '"page": "tour"', '"page": "play"')], "the name of the list": [(E, '"page": "tour"', '"page": "problems"')], "a colour": [(E, '"tint": "geometry"', '"tint": "green"')], "a drawing": [(E, '"room": "two"', '"room": "three"')], "a script": [(E, '["stage"]', '["stages"]')], "a script of the next": [(E, '["seeds"]', '["race"]')], "no script": [("site/assets/tour.js", "", None)], "no page": [("site/src/tour.html", "", None)], "two are enough": [(E, json.dumps(ROOMS), json.dumps(ROOMS[:2]))], "a single one": [(E, json.dumps(ROOMS), json.dumps(ROOMS[:1]))],
 "two mistakes": [(T, "| 1952 |", "| 52 |"), (W, "fails at 5.", "fails at 5")],
 "a broken link": [("problems/beta/README.md", "A program.", "[A](x.py) and [B](../../../out.txt)")], "a formula": [("problems/beta/README.md", "No.", "$\\foo$")], "a theorem that is not there": [("site/src/play.html", "main_result}}", "other}}")], "a file that is not there": [("site/src/play.html", "lean/main.lean", "lean/other.lean")], "a sign that is not understood": [("site/src/play.html", "{{pair 0 1 3 2 4 7}}", "{{pair 0 one 3 2 4 7}}{{thing}}{{divs gold}}")]}
def everything():
    out = {"formulas": formulas()}
    with tempfile.TemporaryDirectory(prefix="loose-ends-small-") as d:
        top = (Path(d) / "a").resolve(); make(top); out["build.py says"] = run(top, "build.py"); assert (top / "site/assets/texts.json").exists(), out["build.py says"]; S = top / "site"; out["again"] = run(top, "build.py"); out["files"] = "\n".join(sorted(str(f.relative_to(S)) + (" %o" % (f.stat().st_mode & 0o777)) for f in S.rglob("*") if f.suffix in (".html", ".json", ".part") or f.name[0] == "."))
        for f in [*sorted(S.glob("*.html")), *sorted((S / "p").glob("*.html"))]: out[str(f.relative_to(S))] = f.read_text().replace("><", ">\n<")
        out["texts.json"] = json.dumps(json.loads((S / "assets/texts.json").read_text()), ensure_ascii=False, indent=1)
        b = (Path(d) / "b").resolve(); make(b, MORE); out["add.py says"] = run(b, "add.py"); L = lambda f, t: "\n".join(x for x in difflib.unified_diff(FILES[f].splitlines(), t.splitlines(), lineterm="", n=1)); out["what add.py writes"] = L(T, (b / T).read_text()) + "\n" + L(W, (b / W).read_text()); out["build.py after add.py"] = run(b, "build.py"); out["add.py again"] = run(b, "add.py")
        DEF = "  def('{}', 'New.', () => 1);\n"; O = "site/assets/objects.js"
        for i, (k, change) in enumerate({"add.py draws what is new, old or lost": [(O, "", DEF.format("delta")), (O, "=> 3", "=> 4"), ("site/assets/o/alpha-dark.avif", "", None)], "add.py draws nothing": [], "add.py stops when the drawing fails": [(O, "", DEF.format("zeta"))]}.items()): x = (Path(d) / f"d{i}").resolve(); make(x, change); out[k] = run(x, "add.py")
        w = (Path(d) / "wait").resolve(); make(w, [("problems/kappa/README.md", "", NEW), ("problems/beta/README.md", "A program.", "[Kappa](../kappa/)"), ("site/results.txt", "extends [gamma](problems/gamma) | part |\n", "- | part |\n| [Kappa](problems/kappa/) | So | Lean | extends [gamma](problems/gamma) | new |\n")]); out["a new problem waits"] = "\n".join([run(w, "build.py"), *(m[0] for s in ("beta", "gamma") for m in re.finditer(r"[^<>]*<a href=\"[^\"]*kappa[^\"]*\">[^<]*</a>", (w / f"site/p/{s}.html").read_text())), f"in the list: {'kappa' in (w / 'site/problems.html').read_text()}, a page: {(w / 'site/p/kappa.html').exists()}"])
        o = (Path(d) / "o").resolve(); make(o, OWN); out["every problem has its object"] = run(o, "build.py") + "\n" + re.search(r"<h1>.*", (o / "site/problems.html").read_text())[0]
        c = (Path(d) / "c").resolve(); make(c, [("problems/kappa/README.md", "", NEW), ("problems/beta/README.md", "", None)]); out["add.py with mistakes"] = run(c, "add.py") + ("" if (c / T).read_text() == PROBLEMS else "\nIT WROTE")
        for i, (k, change) in enumerate(WRONG.items()): x = (Path(d) / f"w{i}").resolve(); make(x, change); r = run(x, "build.py"); out["wrong: " + k] = r + ("\nIT WROTE" if r[1] != "0" and (x / "site/index.html").exists() else "")
    return "".join(f"=== {k}\n{v.rstrip()}\n\n" for k, v in out.items())
if __name__ == "__main__":
    got = everything()
    if sys.argv[1:] == ["accept"]: WANT.write_text(got); print("written:", WANT); sys.exit()
    L = [x[:260] for x in difflib.unified_diff((WANT.read_text() if WANT.exists() else "").splitlines(), got.splitlines(), "small.txt", "now", lineterm="", n=0)]
    print(*L[:30], sep="\n"); print(f"PROBLEM: {len(L)} lines differ from small.txt" if L else "the small repository comes out as it should"); sys.exit(bool(L))
