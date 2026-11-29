"""Check the `sorry` warnings of `lake build`: all in the statement layer, 220 in all.

Usage: lake build 2>&1 | tee build.log; python3 scripts/check_sorry.py build.log

The statements of the paper are proved by `sorry` on purpose (README.md, *Check it yourself*);
every other declaration of the repository must be proved. This script fails if `lake build`
reports a `sorry` anywhere else, or a different number of them in the statement layer.
"""

import re
import sys

EXPECTED = {'UlmerBialgebras/Paper/': 124, 'Companion/Statements/': 1, 'Palomar/': 95}
WARNING = re.compile(r"([^\s:]+\.lean):(\d+):(\d+): declaration uses `sorry`")


def layer(path: str) -> str | None:
    path = path.replace("\\", "/")
    for k in EXPECTED:
        if path.startswith(k) or "/" + k in path:
            if k == "Palomar/" and not path.endswith("/Challenge.lean"):
                return None
            return k
    return None


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__.strip().splitlines()[2])
        return 2
    with open(sys.argv[1], encoding="utf-8", errors="replace") as f:
        # one warning per declaration, however the path is spelled (`./`, `\\`)
        hits = sorted({(re.sub(r"^(?:\./)+", "", p.replace("\\", "/")), line, col)
                       for p, line, col in WARNING.findall(f.read())})
    found = dict.fromkeys(EXPECTED, 0)
    outside = []
    for path, line, col in hits:
        k = layer(path)
        if k is None:
            outside.append(f"{path}:{line}:{col}")
        else:
            found[k] += 1
    for w in outside:
        print(f"sorry outside the statement layer: {w}")
    for k, n in EXPECTED.items():
        if found[k] != n:
            print(f"{k}: {found[k]} `sorry` warnings, expected {n}")
    ok = not outside and found == EXPECTED
    print(f"{len(hits)} `sorry` warnings, " + ("all in the statement layer, as expected"
                                               if ok else "not as expected"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
