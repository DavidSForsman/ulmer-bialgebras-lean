"""Print the axioms used by every theorem of the checker configs (`comparator.json`, the paper,
and `UlmerBialgebras/Extras/comparator.json`, the result beyond it), verify that each
`permitted_axioms` is the fixed standard set, and print a summary.

The configs themselves are checked too: no name may be listed twice (a statement dropped from a
config could hide behind a repeated name, since the count would stay the same), and a config of
the release at its usual path must name its usual modules (`PINNED_MODULES`), so that the
Comparator compares the statements with the proofs and not with something else.

Usage: python3 scripts/check_axioms.py [--config PATH] [--check-config-only]
  (from the repository root, after `lake build`)
"""
import argparse, json, os, re, subprocess, sys, tempfile

EXPECTED_PERMITTED_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
CONFIGS = ["comparator.json", "UlmerBialgebras/Extras/comparator.json"]
# the challenge and solution modules of the release's checker configs, by path
PINNED_MODULES = {
    "comparator.json": ("UlmerBialgebras.Statements", "UlmerBialgebras.Proofs"),
    os.path.join("UlmerBialgebras", "Extras", "comparator.json"):
        ("UlmerBialgebras.Extras.Statements", "UlmerBialgebras.Extras.Proofs"),
}


def validate_permitted_axioms(cfg):
    """Return an error string if `permitted_axioms` is not the fixed standard set, else None."""
    raw = cfg.get("permitted_axioms")
    if not isinstance(raw, list) or not all(isinstance(a, str) for a in raw):
        return f"INVALID permitted_axioms: expected list of strings, got {raw!r}"
    got = set(raw)
    if got != EXPECTED_PERMITTED_AXIOMS or len(raw) != len(got):
        return (
            f"INVALID permitted_axioms: got {sorted(raw)}, "
            f"expected exactly {sorted(EXPECTED_PERMITTED_AXIOMS)}"
        )
    return None


def validate_modules(path, cfg):
    """Return an error string if the config at `path`, one of the release's (`PINNED_MODULES`),
    names other modules than its usual ones, else None."""
    want = PINNED_MODULES.get(os.path.normpath(os.path.relpath(path)))
    got = (cfg.get("challenge_module"), cfg.get("solution_module"))
    if want is None or got == want:
        return None
    return (f"INVALID modules: challenge_module {got[0]!r} and solution_module {got[1]!r}, "
            f"expected {want[0]!r} and {want[1]!r}")


def duplicates(names):
    """The names listed more than once."""
    seen, dupes = set(), []
    for n in names:
        if n in seen and n not in dupes:
            dupes.append(n)
        seen.add(n)
    return dupes


def config_names(paths):
    """The solution modules and the checked names of the comparator configs at `paths`, or None
    after printing why a config's `permitted_axioms` or modules are invalid."""
    modules, names = [], []
    for path in paths:
        cfg = json.load(open(path, encoding="utf-8"))
        err = validate_permitted_axioms(cfg) or validate_modules(path, cfg)
        if err:
            print(f"{path}: {err}", file=sys.stderr)
            return None
        if cfg["solution_module"] not in modules:
            modules.append(cfg["solution_module"])
        names += cfg["theorem_names"]
    return modules, names


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--config", action="append",
                    help="path to a comparator config (repeatable; default: all of them)")
    ap.add_argument("--check-config-only", action="store_true",
                    help="validate permitted_axioms without invoking Lean")
    args = ap.parse_args(argv)

    found = config_names(args.config or CONFIGS)
    if found is None:
        return 1
    modules, names = found

    dupes = duplicates(names)
    for n in dupes:
        print(f"DUPLICATE CHECKED NAME: {n} (listed more than once)", file=sys.stderr)
    if dupes:
        return 1
    if args.check_config_only:
        print(f"permitted_axioms OK: {sorted(EXPECTED_PERMITTED_AXIOMS)}")
        return 0

    allowed = set(EXPECTED_PERMITTED_AXIOMS)
    src = ("".join(f"import {m}\n" for m in modules) + "\n"
           + "".join(f"#print axioms {n}\n" for n in names))
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=".", delete=False) as f:
        f.write(src)
        path = f.name
    try:
        result = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True)
        out = result.stdout
    finally:
        os.remove(path)
    if result.returncode:
        print(out, end="")
        print(result.stderr, end="", file=sys.stderr)
        return result.returncode
    proved, open_, bad = [], [], []
    # Lean wraps long messages, so a report may span several lines: match across whitespace.
    for m in re.finditer(r"'([^']+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]", out):
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        (open_ if "sorryAx" in axs else proved if axs <= allowed else bad).append(m.group(1))
    for m in re.finditer(r"'([^']+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms", out):
        proved.append(m.group(1))
    print(f"{len(proved)} proved, {len(open_)} open (sorry), {len(bad)} with other axioms, of {len(names)}")
    for n in open_:
        print("  open:", n)
    for n in bad:
        print("  NON-STANDARD AXIOMS:", n)
    reported = proved + open_ + bad
    missing = sorted(set(names) - set(reported))
    for n in missing:
        print("  MISSING AXIOM REPORT:", n)
    if len(reported) != len(set(reported)):
        print("  DUPLICATE AXIOM REPORTS")
    return 1 if bad or open_ or missing or len(reported) != len(names) else 0


if __name__ == "__main__":
    sys.exit(main())
