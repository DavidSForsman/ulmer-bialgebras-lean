# AI usage disclosure

AI use in the Lean 4 formalization of *A Syntactic Approach to Ulmer's
Bialgebras*. See `automation` and `review` in [formalization.yaml](../formalization.yaml).

## Authorship

The human author supplied all mathematical content, chose the scope, architecture and statements,
and takes sole responsibility. No AI system is an author or maintainer. For upstream submissions,
the author reviews and justifies each line under the receiving project's disclosure policy, including Mathlib's.

## Systems and roles

- **Claude (Anthropic)** led coordination, specified tasks, reviewed diffs, ran local verification
  and integration checks, and worked on release tooling. It drafted statements with the author
  and worked on proofs, Mathlib alignment, universe generalizations, code quality, read-backs
  and check scripts.
- **Codex (OpenAI)** worked on proofs and constructions, bicategories and universe generalization,
  alignment with the paper's proofs, verification and release scripts, and statement audits.
- **Antigravity (Google)** finished proofs, compared formulations, wrote non-vacuity and definition
  tests, updated docs and the paper map, improved code quality, and reviewed other changes.
- **DeepSeek** contributed early proofs on internal-group exactness and the Newman correspondence,
  and audited statements and definitions.
- **Aristotle (Harmonic)** helped the author formalize internal groups in a sibling project.
  Three modules came from that work. This release leaves them out.

The cost was about 160 USD (about 145 EUR). Wall-clock time, hardware and services were not disclosed.

## Review and verification

The author reviewed every definition and every statement against the paper: all 125 checked statements (the 37 statements of the 15 main results, and 88 more) and the definitions they are stated with, the paper's numbered definitions among them. `docs/STATE.yml` records the review entry by entry: an entry is `approved: true` when the author approved all its statements, and an entry formalized as definitions only is approved with the paper's definitions (its `approval_basis`).

Many statements used both read-backs and blind re-formalizations for review. The development
repository ran three kinds of checks for faithfulness to the paper:

- **Non-vacuity** gives, for selected statements and hypotheses, examples meeting a statement's
  hypotheses and counterexamples violating one (38 Lean files,
  524 declarations).
- **Specializations** recover the paper's original statements from the generalizations
  (42 files, 443 declarations).
- **Blind re-formalizations** use [plain-language read-backs](../README.md#what-the-author-reviewed).
  Each is proved equivalent to its Lean original, except where the original is stronger: the
  parts of Theorems 4.7 and 7.4 hold in any bicategory and imply their re-formalizations, which ask
  for strict ones. Where a re-formalization fixed fewer universes, the equivalence holds at its
  universes: Theorem 7.7 when its two sizes agree, and Theorem A.5 at the re-formalization's
  carrier universe (13 files, 206 declarations).

A declaration here is a `theorem`, `lemma` or `example`. These checks stay in the development
repository. Proof correctness rests on mechanical verification with `leanprover/lean4:v4.36.0` and
Mathlib `v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)`.

- The [axiom check](../scripts/check_axioms.py) checks all 125 statements in
  `comparator.json` and `UlmerBialgebras/Extras/comparator.json` for `sorry` and for axioms beyond `propext`, `Quot.sound` and
  `Classical.choice`. It finds no `sorry` and no axiom beyond these three.
- The [compiled type check](../scripts/check_compiled_types.lean) confirms that the compiled type
  of each theorem in `UlmerBialgebras.Proofs` is definitionally equal to that of its statement in
  `UlmerBialgebras.Statements`, with the same binder kinds. That the two are the same is the
  Comparator's check.
- Lean's Comparator checks each result in `comparator.json` against its statement, building
  `UlmerBialgebras.Statements` and `UlmerBialgebras.Proofs` in a `bubblewrap` sandbox. CI runs it on
  `comparator.json`, `UlmerBialgebras/Extras/comparator.json` and each Palomar entry in
  `Palomar/`, with Lean's kernel and the independent `nanoda` kernel (`"enable_nanoda": true`).
  In the CI job `check`, the Comparator's build reuses the modules of the job's own build, made
  outside the sandbox; the other configs are checked on fresh runners. Before release, the
  Palomar entries were also checked by hand with the independent `con-ron` kernel.

This release was exported from commit `1e8df3487b2f157355fc99ec74340dd63645f93e` of the development repository.
