"""Check the `sorry` warnings of `lake build`: all in the statement files, 220 in all.

Usage: lake build 2>&1 | tee build.log; python3 scripts/check_sorry.py build.log

The statements are proved by `sorry` on purpose (README.md, *Check it yourself*); every other
declaration of the repository must be proved. This script fails if `lake build` reports a `sorry`
anywhere else, or a different number of them in a group of statement files. Lean prints no warning
for a `sorry` under `set_option warn.sorry false`, and `#guard_msgs` can capture the warning: the
script also fails if a Lean file of the repository (outside `scripts/` and `.lake/`) uses either.
"""
from __future__ import annotations

import os
import re
import sys

# the statement files, by group: the paper's statements, the statement beyond the paper, and the
# Palomar challenges; with the number of `sorry` warnings of each group
EXPECTED = [
    ("UlmerBialgebras/Sec*/Statements*.lean, UlmerBialgebras/AppendixA/Statements*.lean",
     r"UlmerBialgebras/(?:Sec\d|AppendixA)/Statements\w*\.lean", 124),
    ("UlmerBialgebras/Extras/Statements.lean", r"UlmerBialgebras/Extras/Statements\.lean", 1),
    ("Palomar/*/Challenge.lean", r"Palomar/\w+/Challenge\.lean", 95),
]
WARNING = re.compile(r"([^\s:]+\.lean):(\d+):(\d+): declaration uses `sorry`")
# what can keep a `sorry` warning out of the log
HIDING = re.compile(r"\bwarn\.sorry\b|#guard_msgs\b")
# the repository: the folder above `scripts/`
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def group(path: str) -> str | None:
    """The group of statement files that `path` belongs to, if any."""
    for label, pattern, _ in EXPECTED:
        if re.search(r"(?:^|/)" + pattern + "$", path):
            return label
    return None


def hiding() -> list[str]:
    """The lines of the repository's Lean files that could keep a `sorry` warning out of the log
    (not in `scripts/`, nor in a folder whose name starts with a dot, such as `.lake/`)."""
    if not os.path.exists(os.path.join(ROOT, "lakefile.toml")):
        raise SystemExit(f"{ROOT}: no lakefile.toml; keep this script in the repository's scripts/")
    out = []
    for folder, subs, files in os.walk(ROOT):
        subs[:] = sorted(s for s in subs if not s.startswith(".")
                         and not (folder == ROOT and s == "scripts"))
        for name in sorted(files):
            if not name.endswith(".lean"):
                continue
            path = os.path.join(folder, name)
            with open(path, encoding="utf-8", errors="replace") as f:
                for i, line in enumerate(f, 1):
                    if HIDING.search(line):
                        rel = os.path.relpath(path, ROOT).replace(os.sep, "/")
                        out.append(f"{rel}:{i}: {line.strip()}")
    return out


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__.strip().splitlines()[2])
        return 2
    with open(sys.argv[1], encoding="utf-8", errors="replace") as f:
        # one warning per declaration, however the path is spelled (`./`, `\`)
        hits = sorted({(re.sub(r"^(?:\./)+", "", p.replace("\\", "/")), line, col)
                       for p, line, col in WARNING.findall(f.read())})
    found = {label: 0 for label, _, _ in EXPECTED}
    outside = []
    for path, line, col in hits:
        g = group(path)
        if g is None:
            outside.append(f"{path}:{line}:{col}")
        else:
            found[g] += 1
    for w in outside:
        print(f"sorry outside the statement files: {w}")
    hidden = hiding()
    for h in hidden:
        print(f"could keep a `sorry` warning out of the log: {h}")
    ok = not outside and not hidden
    for label, _, n in EXPECTED:
        if found[label] != n:
            ok = False
            print(f"{label}: {found[label]} `sorry` warnings, expected {n}")
    print(f"{len(hits)} `sorry` warnings, " + ("all in the statement files, as expected"
                                               if ok else "not as expected"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
