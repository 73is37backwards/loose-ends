"""Check the small, stable problem README contract, not the mathematical claims."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SECTIONS = ("Statement and result", "Prior work", "Verification and files")
STATUS = re.compile(r"^(Proved|Refuted|Partial|Already known)(?=$|[\s;:.,])")


def check_readme(text):
    errors = []
    lines = text.splitlines()
    if not lines or not re.fullmatch(r"# \S.*", lines[0]):
        errors.append("first line must be a single problem title")
    if len(lines) < 3 or lines[1] != "":
        errors.append("leave one empty line after the title")
    headings = []
    fence = None
    for i, line in enumerate(lines):
        match = re.match(r"^\s*(`{3,}|~{3,})", line)
        if match:
            token = match[1]
            if fence is None:
                fence = token
            elif token[0] == fence[0] and len(token) >= len(fence):
                fence = None
            continue
        if fence is None and line.startswith("## "):
            headings.append((i, line[3:]))
    if tuple(name for _, name in headings) != SECTIONS:
        errors.append("require exactly these sections in order: " + ", ".join(SECTIONS))
    if fence is not None:
        errors.append("unclosed code fence")
    first = headings[0][0] if headings else len(lines)
    preamble = lines[2:first]
    if not preamble or preamble[-1] != "":
        errors.append("leave one empty line before the first section")
    else:
        preamble = preamble[:-1]
    expected = ["Source", "Status"] + (["Author"] if len(preamble) == 3 else [])
    if len(preamble) not in (2, 3):
        errors.append("exactly Source, Status, and optional Author metadata lines")
    status = None
    for i, (line, key) in enumerate(zip(preamble, expected)):
        match = re.fullmatch(r"\*\*" + key + r":\*\* (\S.*)", line)
        if not match:
            errors.append(f"metadata line {i+1} must be {key}")
            continue
        value = match[1]
        if value.endswith("\\\\") or (i < len(preamble)-1) != value.endswith("\\"):
            errors.append(f"{key}: use a Markdown hard break (backslash) only between metadata lines")
        value = value.removesuffix("\\").strip()
        if not value:
            errors.append(f"{key} must not be empty")
        if key == "Status":
            st = STATUS.match(value)
            if not st:
                errors.append("Status must begin Proved, Refuted, Partial or Already known")
            else:
                status = st[1]
    for j, (i, section) in enumerate(headings):
        end = headings[j+1][0] if j+1 < len(headings) else len(lines)
        if i+1 >= end or lines[i+1] != "" or not any(x.strip() for x in lines[i+1:end]):
            errors.append(f"{section}: require a nonempty section after a blank line")
    return status, errors


def main():
    sys.path.insert(0, str(ROOT / "site"))
    import data
    index_errors = []
    own, later = data.results(index_errors)
    problems = sorted(p for p in (ROOT / "problems").iterdir() if p.is_dir())
    failures = list(index_errors)
    for problem in problems:
        path = problem / "README.md"
        if not path.is_file():
            failures.append(f"{path.relative_to(ROOT)}: missing README")
            continue
        status, errors = check_readme(path.read_text(encoding="utf-8"))
        if problem.name in own:
            row = own[problem.name]
            label = "Already known" if row["origin"] in ("again", "check") else row["outcome"]
        elif problem.name in later:
            label = later[problem.name][1]
        else:
            label = None  # The website may not be updated yet while a new problem is drafted.
        if label and status and status != label:
            errors.append(f"Status {status!r} does not match index classification {label!r}")
        failures.extend(f"{path.relative_to(ROOT)}: {error}" for error in errors)
    for error in failures:
        print(error, file=sys.stderr)
    print(f"Checked the README contract for {len(problems)} problem folders; {len(failures)} errors.")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
