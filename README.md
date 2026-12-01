# A Syntactic Approach to Ulmer's Bialgebras, in Lean 4

[![CI](https://github.com/DavidSForsman/ulmer-bialgebras-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/DavidSForsman/ulmer-bialgebras-lean/actions/workflows/ci.yml)
[![Documentation](https://img.shields.io/badge/documentation-online-blue)](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24483240.svg)](https://doi.org/10.5281/zenodo.24483240)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org)
[![Licence: Apache 2.0](https://img.shields.io/badge/licence-Apache%202.0-green)](LICENSE)

A computer-checked version of the paper *A Syntactic Approach to Ulmer's Bialgebras* by D. Forsman
([arXiv:2607.19587](https://arxiv.org/abs/2607.19587)), in [Lean 4](https://lean-lang.org), where
the computer checks every step of a proof, with [Mathlib](https://leanprover-community.github.io),
Lean's library of mathematics.

- **Everything is proved.** 124 Lean statements cover the paper's results, proved
  with only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **The files follow the paper.** One folder per section of the paper; in each, the statements,
  their proofs and the section's library. Every link from these pages to a result leads to its
  proof.
- **The check is independent.** Lean's Comparator confirms, on every change (the CI badge), that
  each proof proves exactly its statement.
- **The statements were reviewed.** The author reviewed every definition and every statement against the paper (see [What the author reviewed](#what-the-author-reviewed)).
- **The paper is included.** [`paper/paper.pdf`](paper/paper.pdf) ([online](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/paper.pdf))
  is its GitHub version, linking each formalized result to its Lean statement (the arXiv
  version: [arXiv:2607.19587v2](https://arxiv.org/abs/2607.19587v2)).

## The main results

| Result | About | Compared with the paper | Lean |
|---|---|---|---|
| [Example&nbsp;2.3&nbsp;(2)](docs/PAPER_LINKS.md#item-2-3) | The accessible categories are closed under products, inserters and equifiers | *stronger*, *scope* | [proof](UlmerBialgebras/Sec2/Proofs.lean#L87) · [statement](UlmerBialgebras/Sec2/Statements.lean#L141) · [stand&#8209;alone](Palomar/Ex2_3_2/) |
| [Theorem&nbsp;3.22](docs/PAPER_LINKS.md#item-3-22) | *Induced Functor of Algebras Theorem* | the same | [proof](UlmerBialgebras/Sec3/Proofs.lean#L201) · [statement](UlmerBialgebras/Sec3/Statements.lean#L367) · [stand&#8209;alone](Palomar/Thm3_22/) |
| [Theorem&nbsp;4.7](docs/PAPER_LINKS.md#item-4-7) | *Lifting Kan Extensions Along PIE Limits* | *stronger* | [proof](UlmerBialgebras/Sec4/Proofs.lean#L119) · [statement](UlmerBialgebras/Sec4/Statements.lean#L192) · [stand&#8209;alone](Palomar/Thm4_7/) |
| [Theorem&nbsp;4.19](docs/PAPER_LINKS.md#item-4-19) | Lifting wide pushouts of regular epimorphisms to models of a theory | the same | [proof](UlmerBialgebras/Sec4/Proofs.lean#L473) · [statement](UlmerBialgebras/Sec4/Statements.lean#L756) · [stand&#8209;alone](Palomar/Thm4_19/) |
| [Theorem&nbsp;5.5](docs/PAPER_LINKS.md#item-5-5) | Monadicity of the forgetful functors of inserters and equifiers | the same | [proof](UlmerBialgebras/Sec5/Proofs.lean#L213) · [statement](UlmerBialgebras/Sec5/Statements.lean#L163) · [stand&#8209;alone](Palomar/Thm5_5/) |
| [Theorem&nbsp;5.7](docs/PAPER_LINKS.md#item-5-7) | Monadicity and left Kan extensions for bialgebraic data | the same | [proof](UlmerBialgebras/Sec5/ProofsViaSec7.lean#L36) · [statement](UlmerBialgebras/Sec5/Statements.lean#L327) · [stand&#8209;alone](Palomar/Thm5_7/) |
| [Theorem&nbsp;5.10](docs/PAPER_LINKS.md#item-5-10) | *Accessible Adjoint Functor Theorem* | *stronger* | [proof](UlmerBialgebras/Sec5/Proofs.lean#L345) · [statement](UlmerBialgebras/Sec5/Statements.lean#L470) · [stand&#8209;alone](Palomar/Thm5_10/) |
| [Theorem&nbsp;5.11](docs/PAPER_LINKS.md#item-5-11) | Local presentability and (co)monadicity of bialgebras | *stronger*, *different* | [proof](UlmerBialgebras/Sec5/ProofsViaSec7.lean#L63) · [statement](UlmerBialgebras/Sec5/Statements.lean#L518) · [stand&#8209;alone](Palomar/Thm5_11/) |
| [Theorem&nbsp;6.3](docs/PAPER_LINKS.md#item-6-3) | *Lifting OFS Along PIE Limits* | the same | [proof](UlmerBialgebras/Sec6/Proofs.lean#L58) · [statement](UlmerBialgebras/Sec6/Statements.lean#L83) · [stand&#8209;alone](Palomar/Thm6_3/) |
| [Theorem&nbsp;6.6](docs/PAPER_LINKS.md#item-6-6) | Factorization systems, regularity and Barr-exactness of bialgebras | *stronger* | [proof](UlmerBialgebras/Sec6/ProofsThm6_6.lean#L35) · [statement](UlmerBialgebras/Sec6/Statements.lean#L266) · [stand&#8209;alone](Palomar/Thm6_6/) |
| [Corollary&nbsp;6.11](docs/PAPER_LINKS.md#item-6-11) | Barr-exactness of the models of universal algebra in cocommutative comonoids | the same | [proof](UlmerBialgebras/Sec6/ProofsHopf.lean#L65) · [statement](UlmerBialgebras/Sec6/StatementsHopf.lean#L51) · [stand&#8209;alone](Palomar/Cor6_11/) |
| [Theorem&nbsp;7.4](docs/PAPER_LINKS.md#item-7-4) | An A-right adjoint that preserves the right Kan extensions along 𝒜 is a right adjoint | *stronger* | [proof](UlmerBialgebras/Sec7/Proofs.lean#L59) · [statement](UlmerBialgebras/Sec7/Statements.lean#L68) · [stand&#8209;alone](Palomar/Thm7_4/) |
| [Theorem&nbsp;7.6](docs/PAPER_LINKS.md#item-7-6) | Representable cocompleteness and monadicity | *stronger* | [proof](UlmerBialgebras/Sec7/Proofs.lean#L111) · [statement](UlmerBialgebras/Sec7/Statements.lean#L124) · [stand&#8209;alone](Palomar/Thm7_6/) |
| [Theorem&nbsp;7.7](docs/PAPER_LINKS.md#item-7-7) | Representable local presentability and (co)monadicity | *stronger* | [proof](UlmerBialgebras/Sec7/Proofs.lean#L147) · [statement](UlmerBialgebras/Sec7/Statements.lean#L212) · [stand&#8209;alone](Palomar/Thm7_7/) |
| [Theorem&nbsp;A.5](docs/PAPER_LINKS.md#item-A-5) | *Bi-Density of 𝒜 in V-CAT* | the same | [proof](UlmerBialgebras/AppendixA/Proofs.lean#L46) · [statement](UlmerBialgebras/AppendixA/Statements.lean#L42) · [stand&#8209;alone](Palomar/ThmA_5/) |
| [Beyond the paper](UlmerBialgebras/Extras/) | Commutative cocommutative Hopf algebras over a von Neumann regular ring form a locally presentable abelian symmetric monoidal closed category. | not in the paper | [proof](UlmerBialgebras/Extras/Proofs.lean#L44) · [statement](UlmerBialgebras/Extras/Statements.lean#L36) |

*About* is the paper's name (in italics) or a description. In the comparison column, *the same* is
the fidelity `exact` of `docs/STATE.yml`; the other words are *stronger* (it implies the paper's
statement), *weaker* (the paper's implies it), *different* (neither stronger nor weaker: a related
statement) and *scope* (part of the result is left out).
[`docs/CHALLENGE.md`](docs/CHALLENGE.md#how-the-statements-compare-with-the-paper) explains each
difference. *proof* leads to the proof of the result (of its first part, when it has several),
*statement* to the statement that the proof is checked against, and *stand-alone* to a version in
`Palomar/` stated with Mathlib alone. A result's name leads to all its parts, in
[`docs/PAPER_LINKS.md`](docs/PAPER_LINKS.md), which also covers every other numbered item.

The stand-alone versions state the paper's results, without the refinements that only
`comparator.json` checks: Theorem 5.10 leaves out `thm_5_10_2_cardinal`; Theorem 5.11 leaves out
`thm_5_11_1_cardinal` and `thm_5_11_acc_cardinal`; and Theorem A.5 leaves out
`appendix_linear_biDense`. Example 2.3 (2) is formalized for the 2-category `ACC` of accessible
categories; its enriched case `V-ACC` is not formalized.

## Where to start

| To… | read |
|---|---|
| read the mathematics, with links to the Lean | [paper/paper.pdf](paper/paper.pdf) ([online](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/paper.pdf)) |
| find the proof of any numbered item | [docs/PAPER_LINKS.md](docs/PAPER_LINKS.md), or the README of its section's folder: [Section 2](UlmerBialgebras/Sec2/), [3](UlmerBialgebras/Sec3/), [4](UlmerBialgebras/Sec4/), [5](UlmerBialgebras/Sec5/), [6](UlmerBialgebras/Sec6/), [7](UlmerBialgebras/Sec7/), [Appendix A](UlmerBialgebras/AppendixA/) |
| compare each statement with the paper | [docs/PAPER_MAP.md](docs/PAPER_MAP.md) |
| read the statements without knowing Lean | [docs/READING_THE_CHALLENGE.md](docs/READING_THE_CHALLENGE.md) |
| know what is checked, and every difference from the paper | [docs/CHALLENGE.md](docs/CHALLENGE.md) |
| browse the code, names linked to definitions | [the documentation site](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/): all statements in [`UlmerBialgebras.Statements`](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/UlmerBialgebras/Statements.html), all proofs in [`UlmerBialgebras.Proofs`](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/UlmerBialgebras/Proofs.html) |
| see the framework applied, to Mathlib's `AlgCat k` | [UlmerBialgebras/Extras/WorkedExample.lean](UlmerBialgebras/Extras/WorkedExample.lean) |
| know how the formalization was made | [docs/AI_USAGE.md](docs/AI_USAGE.md) |

## How the formalization is organized

The files follow the paper: `UlmerBialgebras/` has one folder for each section, and two folders for
what the paper does not number.

| Folder | Contents |
|---|---|
| [`UlmerBialgebras/Sec2/`](UlmerBialgebras/Sec2/) … [`Sec7/`](UlmerBialgebras/Sec7/), [`AppendixA/`](UlmerBialgebras/AppendixA/) | One section of the paper each: its results, their proofs, and the library the section builds. |
| [`UlmerBialgebras/Implicit/`](UlmerBialgebras/Implicit/) | Results the paper uses, states in passing or cites without numbering them, and comparisons of its notions with independent definitions; for example, the models of the theories of monoids, commutative monoids and groups in a cartesian monoidal category `C` are Mathlib's `Mon C`, `CommMon C` and `Grp C`. |
| [`UlmerBialgebras/Extras/`](UlmerBialgebras/Extras/) | Results beyond the paper. No proof of the paper's results imports them. |

In a section's folder, each result appears twice, under the same name:

| File | Contents |
|---|---|
| `Statements*.lean` | The section's results, stated, with `sorry` (Lean's placeholder for an omitted proof) in place of the proof. **Read these against the paper.** |
| `Defs*.lean` | The paper's definitions that the library lacks or has in another form. The statements use most of them; a few serve only the proofs and the results of `UlmerBialgebras/Implicit/`. |
| `Proofs*.lean` | The same results, with their proofs, under the same names: the statements of `StatementsHopf.lean` are proved in `ProofsHopf.lean`, and so on. A few results of a section's `Statements.lean` are proved in files of their own: `UlmerBialgebras/Sec5/ProofsViaSec7.lean`, `UlmerBialgebras/Sec6/ProofsCor6_7to6_9.lean` and `UlmerBialgebras/Sec6/ProofsThm6_6.lean`. |
| `Lemmas/` | The lemmas the proofs use. |
| other folders | The section's library, for example [`UlmerBialgebras/Sec3/Syntax/`](UlmerBialgebras/Sec3/Syntax/) and [`UlmerBialgebras/Sec3/Models/`](UlmerBialgebras/Sec3/Models/). |

The README of each folder lists its results, each linked to its proof and to its statement. Since
the Comparator checks each proof against its statement, a reader who trusts Lean reads only the
statements and their definitions. The statements of the paper have 8,089 source lines; the
library files they import have 22,620 more, excluding Mathlib.

Of the 125 checked statements, 124 state the paper's results ([`comparator.json`](comparator.json));
1 is the result beyond the paper ([`UlmerBialgebras/Extras/comparator.json`](UlmerBialgebras/Extras/comparator.json)).

In the paper, a box such as [Lean 1 2] after a result's number links to its Lean statements in
release `v1.2.0` of this repository, one link for each. A box holds at most four links,
and "+n" leads to the others, in the
[`PAPER_LINKS.md`](https://github.com/DavidSForsman/ulmer-bialgebras-lean/blob/v1.2.0/docs/PAPER_LINKS.md) of that release. A word after
the box (*stronger*, *weaker*, *different*, or *partial*: part of the result is left out) marks a
difference from the paper. The boxes of `paper/paper.pdf` (from `paper/lean-links.tex`) date from
release `v1.2.0`; where they differ from the tables of this release, the tables are current.

The whole repository:

| Path | Contents |
|---|---|
| `UlmerBialgebras/` | The paper: the folders above, and the roots `Statements.lean` (all the statements) and `Proofs.lean` (all the proofs). |
| `Foundations/` | General category theory and algebra the library uses. |
| `Hopf/` | Hopf algebras, comodules and coalgebras (Section 6), and Takeuchi's and Newman's correspondences. |
| `InternalGroups/` | Internal groups in a cartesian monoidal category: subgroups, stabilizers, cosets, exactness of `Grp C` (Section 6, announced results). |
| `AffineGroupSchemes/` | Affine group schemes and flatness (Section 6). |
| `Palomar/` | 15 self-contained entries for the Palomar Registry, one folder per result (`Ex2_3_2`, `Thm3_22`, …, `ThmA_5`): `Palomar/<entry>/Challenge.lean` restates the result with Mathlib only, `Palomar/<entry>/Solution.lean` imports its proof, `comparator.json` configures its check, and `README.md` links the proof. |
| `paper/` | The paper (GitHub version): `paper/paper.pdf`, and its LaTeX sources with their list of references, `paper/references.bib`. |
| `docs/` | The guides above; `STATE.yml`: each result's statements, review and comparison with the paper; and `v1.2.0-names.tsv`: the declarations that release v1.2.0 renamed or removed. |
| `comparator.json` | The checked statements of the paper, read by the Comparator. |
| `scripts/`, `docbuild/` | The checks below; the documentation site's build (`docbuild/README.md`). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The Lean and exact Mathlib versions. |

## Check it yourself

You need [elan](https://github.com/leanprover/elan) (Lean's installer, which picks the Lean
version), `git`, Python 3.10 or later (`python3`), and about 10 GB of disk: 8.7 GB in `.lake`, 1 GB
of Mathlib's cache in your home folder.

`scripts/verify.sh` runs steps 2 to 4 at once and ends with one line per check (`--all` adds
the further checks). It exits 1 if a check failed, and 3 if the Comparator could not run, as
without `bubblewrap` (`--no-comparator` skips it).

1. **Get the repository:** `git clone https://github.com/DavidSForsman/ulmer-bialgebras-lean.git`, or **Code** → **Download ZIP** on GitHub
   (the next step fetches Mathlib with `git`).
2. **Build it** in the repository's folder:

   ```sh
   lake exe cache get    # download Mathlib's compiled files
   lake build            # build every library: 7 to 15 minutes on four cores
   ```

3. **Check the axioms** (a few seconds):

   ```sh
   python3 scripts/check_axioms.py
   ```

   It should end with `125 proved, 0 open (sorry), 0 with other axioms, of
   125`.
4. **Run Lean's Comparator** (about five minutes). It needs the Linux sandbox `bubblewrap`: on
   Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also
   `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`, as the CI does. Then:

   ```sh
   export PATH="$(lean --print-prefix)/bin:$PATH"    # the toolchain's own tools
   lake comparator --config comparator.json
   ```

   It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.

   **On macOS or Windows,** read the CI's result on GitHub (**Actions**: the jobs `check` and
   `configs`), or use WSL 2 with Ubuntu or a Linux container that can run `bubblewrap` (Docker
   usually needs `--privileged`).

<details>
<summary><b>More checks, and what each check does</b></summary>

```sh
lake env lean scripts/check_compiled_types.lean   # each proof has its statement's type, up to definitional equality
lake env lean scripts/check_announced.lean        # check the axioms of the announced theorems
lake comparator --config UlmerBialgebras/Extras/comparator.json   # the result beyond the paper
lake comparator --config Palomar/Ex2_3_2/comparator.json   # one Palomar entry; any folder of Palomar/
```

`lake build` prints
220 warnings ``declaration uses `sorry` ``, on purpose: 124 in the statement files
`UlmerBialgebras/Sec*/Statements*.lean` and `UlmerBialgebras/AppendixA/Statements*.lean`, 1 in
`UlmerBialgebras/Extras/Statements.lean` and 95 in the Palomar challenge files
`Palomar/*/Challenge.lean`.
`python3 scripts/check_sorry.py build.log` checks a log of `lake build 2>&1 | tee build.log`:
it fails on any other `sorry`, and on a Lean file that could keep a `sorry` warning out of the log
(`set_option warn.sorry false`, `#guard_msgs`).

`lake comparator`, Lean's Comparator, is a subcommand of Lake in this toolchain. In the sandbox,
it matches each theorem of `comparator.json` in `UlmerBialgebras.Proofs` with the statement of
the same name in `UlmerBialgebras.Statements`; Lean's kernel checks each proof, which may use only the
permitted axioms listed above. The independent kernel `nanoda` (`"enable_nanoda": true`) checks again.
The sandbox needs unprivileged user namespaces or a setuid `bubblewrap`;
`--inadvisably-no-sandbox` runs are only advisory. The CI runs the sandboxed check on
`comparator.json`, `UlmerBialgebras/Extras/comparator.json` and each `Palomar/<entry>/comparator.json`.

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)`.

</details>

## Hopf algebras and affine group schemes

Corollary 6.11 cites the exactness of cocommutative Hopf algebras and of affine group schemes over
a field: both are proved here, with Takeuchi's faithful flatness theorem and Newman's correspondence
([`docs/CHALLENGE.md`](docs/CHALLENGE.md#corollary-611)).

## Announced results

Some results here are unpublished. The author announced them in the talk *On the exactness of
categories of internal groups from the perspective of cosets and stabilizers* (XVI Portuguese
Category Seminar, Coimbra, 13 November 2026;
[slides](https://flnlucatelli.github.io/2026/pcs/slides/david-forsman.pdf)). Until the preprint
appears, please cite this repository for them.

<details>
<summary><b>The announced theorems in Lean</b></summary>

The route to the exactness of `Grp C`, due to D. Forsman:

- [`UlmerBialgebras.KernelPairComparison.isPullback_comparison`](Foundations/CategoryTheory/Limits/KernelPairComparison.lean#L168),
  [`UlmerBialgebras.KernelPairComparison.isExtremalEpi_comparison_of_isExtremalEpi`](Foundations/CategoryTheory/Limits/KernelPairComparison.lean#L321): pullback
  comparison;
- [`UlmerBialgebras.SectionEpi.mono_of_stablySEpi_of_comp_of_isPullback`](Foundations/CategoryTheory/Factorization/RegularSectionExtremal.lean#L308),
  [`UlmerBialgebras.SectionEpi.isRegularEpi_of_isExtremalEpi`](Foundations/CategoryTheory/Factorization/RegularSectionExtremal.lean#L262): the mono lemma, and extremal
  epimorphisms are regular when regular epimorphisms are stably section-extremal;
- [`UlmerBialgebras.regular_iff_classEpi`](Foundations/CategoryTheory/Factorization/RegularCharacterization.lean#L394): a characterization of regular categories through stably
  extremal epimorphisms;
- [`InternalGroups.regularEpiStablySEpi_stabilizers`](InternalGroups/GrpRegularStabilizer.lean#L211),
  [`InternalGroups.regular_grp_of_monos_are_stabilizers`](InternalGroups/GrpRegularStabilizer.lean#L238): under a condition (S′) on `C`, `Grp C` is
  regular when every monomorphism is a stabilizer, since its regular epimorphisms are stably
  stabilizer-extremal;
- [`InternalGroups.isBarrExact_grp_of_regularEpiCosetCompHom_of_monos`](InternalGroups/GrpObjSubgroupCorrespondenceStabilizer.lean#L85),
  [`InternalGroups.subgroupCorrespondence_iff_monos_are_stabilizers`](InternalGroups/GrpObjSubgroupCorrespondenceStabilizer.lean#L75),
  [`InternalGroups.isBarrExact_grp_of_subgroupCorrespondence`](InternalGroups/GrpObjSubgroupCorrespondenceStabilizer.lean#L92): `Grp C` is then Barr-exact, and
  Newman's correspondence says exactly that monomorphisms are stabilizers and that epimorphic coset
  quotients are regular, which gives (S′);
- [`InternalGroups.subgroupCorrespondence_commComon_iff_monos_are_stabilizers`](InternalGroups/GrpObjSubgroupCorrespondenceExactCocomm.lean#L75),
  [`InternalGroups.forall_biIdealMap_bijective_iff_monos_are_stabilizers`](InternalGroups/GrpObjSubgroupCorrespondenceExactCocomm.lean#L104),
  [`InternalGroups.isBarrExact_grp_commComon`](InternalGroups/GrpObjSubgroupCorrespondenceExactCocomm.lean#L67), [`InternalGroups.isBarrExact_grp_commComon_of_biIdeal`](InternalGroups/GrpObjSubgroupCorrespondenceExactCocomm.lean#L96):
  cocommutative comonoids;
- [`InternalGroups.isBarrExact_cocommHopf_of_field`](UlmerBialgebras/Sec6/Lemmas/CocommHopfExactField.lean#L46): the cocommutative Hopf algebras over a
  field form a Barr-exact category, a result first proved by Gran, Sterck and Vercruysse.

Results of the talk used by the route:

- [`InternalGroups.galoisConnection_quot_stab`](InternalGroups/GrpObjSubgroupCorrespondence.lean#L388): the Galois connection between an internal group's
  subgroups and quotients;
- [`InternalGroups.isEffectiveCoset_of_stab_quot_le`](InternalGroups/GrpObjSubgroupCorrespondence.lean#L439): effective coset relations.

</details>

## Beyond the numbered results

These are proved and built with the rest:

- [`UlmerBialgebras/Implicit/`](UlmerBialgebras/Implicit/): the results the paper uses without
  numbering them, and comparisons of its notions with independent definitions: the classical
  theories of monoids, commutative monoids and groups against Mathlib's internal monoids and
  groups; the morphisms of `Σ_SMon`-models as symmetric monoidal functors; `Σ_Cart`-theories
  against universal algebra and Mathlib's first-order logic; representables in any bicategory
  (Section 2.2); and more.
- [`UlmerBialgebras/Extras/`](UlmerBialgebras/Extras/): results beyond the paper: Hopf algebras
  over a von Neumann regular ring (checked, see above); Takeuchi's and Newman's correspondences,
  stated as order isomorphisms (proved, not checked); abelian group objects in a locally
  presentable category; and a worked example: algebras over a field form a locally presentable
  category, through the framework.
- [`Foundations/CategoryTheory/Enriched/`](Foundations/CategoryTheory/Enriched/) and
  [`UlmerBialgebras/Implicit/CatPIEComparison.lean`](UlmerBialgebras/Implicit/CatPIEComparison.lean):
  the enriched construction of PIE limits, compared with the ordinary one in `CAT`.
- [`Foundations/CategoryTheory/Bicategory/BiDensity.lean`](Foundations/CategoryTheory/Bicategory/BiDensity.lean),
  [`BiYoneda.lean`](Foundations/CategoryTheory/Bicategory/BiYoneda.lean) and
  [`StrictYoneda.lean`](Foundations/CategoryTheory/Bicategory/StrictYoneda.lean): bi-density and
  the bicategorical Yoneda lemmas;
  [`BiDensityComp.lean`](Foundations/CategoryTheory/Bicategory/BiDensityComp.lean), with
  [`RestrictedYonedaComponents.lean`](Foundations/CategoryTheory/Bicategory/RestrictedYonedaComponents.lean):
  bi-density along a local equivalence (no proof of the paper uses it).
- [`Foundations/CategoryTheory/Monoidal/Closed/Enrichment.lean`](Foundations/CategoryTheory/Monoidal/Closed/Enrichment.lean):
  lemmas on the self-enrichment of a monoidal closed category (no proof of the paper uses them).
- [`Foundations/RingTheory/NonRegularMono.lean`](Foundations/RingTheory/NonRegularMono.lean): an
  injection of finite-dimensional commutative algebras that is not a regular monomorphism.

## What changed in v1.2.1

- **The paper links into release v1.2.0.** The boxes of `paper/paper.pdf` link each result to its
  Lean statements in release `v1.2.0`, whose Lean files this release shares, no longer in release
  `v1.0.0`. The paper's text is unchanged; its PDF is compiled against this release's list of
  references.
- **Nothing else changed:** the Lean files, and so the statements, the definitions and the proofs,
  are those of v1.2.0.

## What changed in v1.2.0

- **The files follow the paper.** Every Lean file moved: one folder for each section of the paper,
  `UlmerBialgebras/Implicit/` for the results the paper uses without numbering them, and
  `UlmerBialgebras/Extras/` for those beyond it.
- **Renamed:** the root of the statements, `UlmerBialgebras.Paper`, is now
  `UlmerBialgebras.Statements`, and the proofs' root is `UlmerBialgebras.Proofs`; the library
  `Companion` is gone, its modules now in the other libraries; the checker config
  `comparator.all.json` is now `comparator.json` (the paper's results) and
  `UlmerBialgebras/Extras/comparator.json` (the one beyond the paper); the Palomar entries moved
  from `palomar/<id>/` to `Palomar/<Entry>/`; and three guides moved from the top folder into
  `docs/`: `docs/CHALLENGE.md`, `docs/AI_USAGE.md` and `docs/PAPER_LINKS.md`.
- **Four checked statements were renamed,** since they check the unnumbered paragraph after
  Corollary 4.11: `rem_4_11` is now `after_4_11_creates`, and `def_4_9_algebraic_datum`,
  `def_4_9_coalgebraic_datum` and `def_4_9_theories` are now `after_4_11_algebraic_datum`,
  `after_4_11_coalgebraic_datum` and `after_4_11_theories`.
- **4 other declarations were renamed.**
- **253 declarations were removed:** lemmas, definitions and instances that no proof of the release
  used, some of them moved to the tests, which are not released.

[`docs/v1.2.0-names.tsv`](docs/v1.2.0-names.tsv) lists each renamed or removed declaration. From
v1.2.0 on, the names of checked statements do not change; other declaration names and file paths
may.

## What the author reviewed

The author reviewed every definition and every statement against the paper: all 125 checked statements (the 37 statements of the 15 main results, and 88 more) and the definitions they are stated with, the paper's numbered definitions among them. `docs/STATE.yml` records the review entry by entry: an entry is `approved: true` when the author approved all its statements, and an entry formalized as definitions only is approved with the paper's definitions (its `approval_basis`). Many statements had two aids:

- a *read-back*: the statement retold in plain mathematics by a reader new to the paper and the
  project;
- a *blind re-formalization*: new Lean written from that text alone, proved equivalent to the
  original, or implied by it where the original is stronger (Theorems 4.7 and 7.4 hold in any
  bicategory, their re-formalizations in strict ones), at the re-formalization's universes where
  it fixed fewer (Theorems 7.7 and A.5).

## Citation and licence

Cite it with GitHub's **Cite this repository** button ([`CITATION.cff`](CITATION.cff)). The DOI
[10.5281/zenodo.24483240](https://doi.org/10.5281/zenodo.24483240) always leads to the latest version on Zenodo.

The code is released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The paper (`paper/`,
`paper/paper.pdf`) is released under CC BY 4.0 ([`paper/LICENSE`](paper/LICENSE)).
[`references.bib`](references.bib) lists every work cited here.
