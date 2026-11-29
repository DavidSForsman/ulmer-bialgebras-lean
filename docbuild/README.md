# Build the Lean documentation

This separate Lake package uses doc-gen4, pinned to the project's Lean release. The documentation is also online, at
<https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/>: this folder is only needed to
build a copy on your own computer.

Run `lake exe cache get` from the repository root to download Mathlib. Then run these commands
from this folder:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4
lake build +UlmerBialgebras.Paper:docs +UlmerBialgebras.Proofs:docs
python3 -m http.server --directory .lake/build/doc
```

Pages are written to `.lake/build/doc`. The build takes time and disk space because it documents
all imports, including Mathlib.
