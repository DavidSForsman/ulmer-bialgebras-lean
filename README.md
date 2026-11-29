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

- **Everything is proved.** 125 Lean statements cover the paper's results, proved with
  only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **The check is independent.** Lean's Comparator confirms, on every change (the CI badge), that
  each proof proves exactly its statement.
- **The statements were reviewed.** The author reviewed every definition and every statement against the paper (see [What the author reviewed](#what-the-author-reviewed)).
- **The paper is included.** [`paper/paper.pdf`](paper/paper.pdf) ([online](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/paper.pdf))
  is its GitHub version, linking each formalized result to its Lean statement (the arXiv
  version: [arXiv:2607.19587v2](https://arxiv.org/abs/2607.19587v2)).

## The main results

| Result | About | Compared with the paper | Lean |
|---|---|---|---|
| Example&nbsp;2.3&nbsp;(2) | The accessible categories are closed under products, inserters and equifiers | *stronger*, *scope* | [statements](PAPER_LINKS.md#item-2-3) · [stand&#8209;alone](Palomar/Ex2_3_2/Challenge.lean) |
| Theorem&nbsp;3.22 | *Induced Functor of Algebras Theorem* | the same | [statements](PAPER_LINKS.md#item-3-22) · [stand&#8209;alone](Palomar/Thm3_22/Challenge.lean) |
| Theorem&nbsp;4.7 | *Lifting Kan Extensions Along PIE Limits* | *stronger* | [statements](PAPER_LINKS.md#item-4-7) · [stand&#8209;alone](Palomar/Thm4_7/Challenge.lean) |
| Theorem&nbsp;4.19 | Lifting wide pushouts of regular epimorphisms to models of a theory | the same | [statements](PAPER_LINKS.md#item-4-19) · [stand&#8209;alone](Palomar/Thm4_19/Challenge.lean) |
| Theorem&nbsp;5.5 | Monadicity of the forgetful functors of inserters and equifiers | the same | [statements](PAPER_LINKS.md#item-5-5) · [stand&#8209;alone](Palomar/Thm5_5/Challenge.lean) |
| Theorem&nbsp;5.7 | Monadicity and left Kan extensions for bialgebraic data | the same | [statements](PAPER_LINKS.md#item-5-7) · [stand&#8209;alone](Palomar/Thm5_7/Challenge.lean) |
| Theorem&nbsp;5.10 | *Accessible Adjoint Functor Theorem* | *stronger* | [statements](PAPER_LINKS.md#item-5-10) · [stand&#8209;alone](Palomar/Thm5_10/Challenge.lean) |
| Theorem&nbsp;5.11 | Local presentability and (co)monadicity of bialgebras | *stronger*, *different* | [statements](PAPER_LINKS.md#item-5-11) · [stand&#8209;alone](Palomar/Thm5_11/Challenge.lean) |
| Theorem&nbsp;6.3 | *Lifting OFS Along PIE Limits* | the same | [statements](PAPER_LINKS.md#item-6-3) · [stand&#8209;alone](Palomar/Thm6_3/Challenge.lean) |
| Theorem&nbsp;6.6 | Factorization systems, regularity and Barr-exactness of bialgebras | *stronger* | [statements](PAPER_LINKS.md#item-6-6) · [stand&#8209;alone](Palomar/Thm6_6/Challenge.lean) |
| Corollary&nbsp;6.11 | Barr-exactness of the models of universal algebra in cocommutative comonoids | *stronger* | [statements](PAPER_LINKS.md#item-6-11) · [stand&#8209;alone](Palomar/Cor6_11/Challenge.lean) |
| Theorem&nbsp;7.4 | An 𝒜-right adjoint that preserves the right Kan extensions along 𝒜 is a right adjoint | *stronger* | [statements](PAPER_LINKS.md#item-7-4) · [stand&#8209;alone](Palomar/Thm7_4/Challenge.lean) |
| Theorem&nbsp;7.6 | Representable cocompleteness and monadicity | *stronger* | [statements](PAPER_LINKS.md#item-7-6) · [stand&#8209;alone](Palomar/Thm7_6/Challenge.lean) |
| Theorem&nbsp;7.7 | Representable local presentability and (co)monadicity | *stronger* | [statements](PAPER_LINKS.md#item-7-7) · [stand&#8209;alone](Palomar/Thm7_7/Challenge.lean) |
| Theorem&nbsp;A.5 | *Bi-Density of 𝒜 in V-CAT* | the same | [statements](PAPER_LINKS.md#item-A-5) · [stand&#8209;alone](Palomar/ThmA_5/Challenge.lean) |
| Additional result | Commutative cocommutative Hopf algebras over a von Neumann regular ring form a locally presentable abelian symmetric monoidal closed category. | not in the paper | [statement](Companion/Statements/ExtrasHopfVNR.lean) |

*About* is the paper's name (in italics) or a description. In the comparison column, *the same* is
the fidelity `exact` of `docs/STATE.yml`; the other words are *stronger* (it implies the paper's
statement), *weaker* (the paper's implies it), *different* (another form) and *scope* (part of the
result is left out). [`CHALLENGE.md`](CHALLENGE.md#how-the-statements-compare-with-the-paper)
explains each difference.
*statements* leads to [`PAPER_LINKS.md`](PAPER_LINKS.md), which also covers every other numbered
result, and *stand-alone* to a version in `Palomar/` stated with Mathlib alone.

## Where to start

| To… | read |
|---|---|
| read the mathematics, with links to the Lean | [paper/paper.pdf](paper/paper.pdf) ([online](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/paper.pdf)) |
| find the Lean version of any numbered item | [PAPER_LINKS.md](PAPER_LINKS.md) |
| compare each statement with the paper, and find its proof | [docs/PAPER_MAP.md](docs/PAPER_MAP.md) |
| read the statements without knowing Lean | [docs/READING_THE_CHALLENGE.md](docs/READING_THE_CHALLENGE.md) |
| know what is checked, and every difference from the paper | [CHALLENGE.md](CHALLENGE.md) |
| browse the code, names linked to definitions | [the documentation site](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/): all 125 checked statements in [`UlmerBialgebras.Paper`](https://davidsforsman.github.io/ulmer-bialgebras-lean/docs/UlmerBialgebras/Paper.html) |
| see the framework applied, to Mathlib's `AlgCat k` | [Companion/Proofs/WorkedExample.lean](Companion/Proofs/WorkedExample.lean) |
| know how the formalization was made | [AI_USAGE.md](AI_USAGE.md) |

## How the formalization is organized

Each result appears twice. Its statement file, one per section, states it and ends with `sorry`,
Lean's placeholder for an omitted proof; files named `Defs…` hold the definitions. Its proof file
repeats it with a proof. Since the Comparator checks each proof, a reader who trusts Lean reads only
the statements and their definitions.

The statement layer has 7,919 source lines. Its transitive project-library imports
contain 26,344 source lines, excluding Mathlib.

Of the 125 checked statements (comparator.all.json), 124 state the paper's
numbered results; 1 is a result it uses without a number, or an addition.

In the paper, a box such as [Lean 1 2] after a result's number links to its Lean statements in
release `v1.0.0` of this repository, one link for each. A box holds at most four links,
and "+n" leads to the others, in the
[`PAPER_LINKS.md`](https://github.com/DavidSForsman/ulmer-bialgebras-lean/blob/v1.0.0/PAPER_LINKS.md) of that release. A word after
the box (*stronger*, *weaker*, *different*, *scope*) marks a difference from the paper, as in the
table above.

<details>
<summary><b>A map of the repository</b></summary>

| Path | Contents |
|---|---|
| `UlmerBialgebras/Paper/` | The paper's statements, with `sorry` in place of the proofs, and their definitions, section by section. **Read these against the paper.** |
| `UlmerBialgebras/Proofs/` | The same statements, with proofs, section by section. |
| `Foundations/` | General category theory and algebra the library uses. |
| `UlmerBialgebras/` | The library of the paper: syntax, models, the constructions. |
| `Hopf/` | Hopf algebras, comodules and coalgebras (Section 6). |
| `InternalGroups/` | Internal groups in a cartesian monoidal category: subgroups, stabilizers, cosets, exactness of `Grp C` (Section 6, announced results). |
| `AffineGroupSchemes/` | Affine group schemes and flatness (Section 6). |
| `Companion/` | Additional statement, proof, and supporting modules. |
| `Palomar/` | 15 self-contained entries for the Palomar Registry (`2.3.2`, `3.22`, `4.7`, `4.19`, `5.5`, `5.7`, `5.10`, `5.11`, `6.3`, `6.6`, `6.11`, `7.4`, `7.6`, `7.7`, `A.5`). `Palomar/<entry>/Challenge.lean` restates its result with Mathlib only, `Palomar/<entry>/Solution.lean` imports the proof from `UlmerBialgebras.Proofs`, and `palomar/<id>/comparator.json` configures its check. |
| `paper/` | The paper (GitHub version): `paper/paper.pdf` and its LaTeX sources. |
| `docs/` | The two guides above, and `STATE.yml`: each result's statements, review and comparison with the paper. |
| `comparator.all.json` | The checked statements, read by the Comparator. Each Palomar entry has its own list. |
| `scripts/`, `docbuild/` | The checks below; the documentation site's build (`docbuild/README.md`). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The Lean and exact Mathlib versions. |

</details>

## Check it yourself

You need [elan](https://github.com/leanprover/elan) (Lean's installer, which picks the Lean
version), `git`, `python3`, and about 10 GB of disk: 8.7 GB in `.lake`, 1 GB of Mathlib's cache in
your home folder.

`scripts/verify.sh` runs steps 2 to 4 at once and ends with one line per check (`--all` adds
the further checks).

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
   lake comparator --config comparator.all.json
   ```

   It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.

   **On macOS or Windows,** read the CI's result on GitHub (**Actions**: the jobs `check` and
   `palomar`), or use WSL 2 with Ubuntu or a Linux container that can run `bubblewrap` (Docker
   usually needs `--privileged`).

<details>
<summary><b>More checks, and what each check does</b></summary>

```sh
lake env lean scripts/check_compiled_types.lean   # each proof has exactly its statement's type
lake env lean scripts/check_announced.lean        # check the axioms of the announced theorems
lake comparator --config palomar/2.3.2/comparator.json   # one Palomar entry; any <id> under palomar/
```

`lake build` prints
220 warnings ``declaration uses `sorry` ``: 124 in `UlmerBialgebras/Paper/`, 1 in `Companion/Statements/` and 95 in the Palomar challenge files `Palomar/*/Challenge.lean`, on purpose.
`python3 scripts/check_sorry.py build.log` checks a log of `lake build 2>&1 | tee build.log`:
it fails on any other `sorry`.

`lake comparator`, Lean's Comparator, is a subcommand of Lake in this toolchain. In the sandbox,
it matches each theorem of `comparator.all.json` in `UlmerBialgebras.Proofs` with the statement of
the same name in `UlmerBialgebras.Paper`; Lean's kernel checks each proof, which may use only the
permitted axioms listed above. The independent kernel `nanoda` (`"enable_nanoda": true`) checks again.
The sandbox needs unprivileged user namespaces or a setuid `bubblewrap`;
`--inadvisably-no-sandbox` runs are only advisory. The CI runs the sandboxed check on
`comparator.all.json` and each `palomar/<id>/comparator.json`.

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)`.

</details>

## Hopf algebras and affine group schemes

Corollary 6.11 cites the exactness of cocommutative Hopf algebras and of affine group schemes over
a field: both are proved here, with Takeuchi's and Newman's correspondences
([`CHALLENGE.md`](CHALLENGE.md#corollary-611)).

## Announced results

Some results here are unpublished. The author announced them in the talk *On the exactness of
categories of internal groups from the perspective of cosets and stabilizers* (XVI Portuguese
Category Seminar, Coimbra, 13 November 2026;
[slides](https://flnlucatelli.github.io/2026/pcs/slides/david-forsman.pdf)). Until the preprint
appears, please cite this repository for them.

<details>
<summary><b>The announced theorems in Lean</b></summary>

The route to the exactness of `Grp C`, due to D. Forsman:

- [`UlmerBialgebras.KernelPairComparison.isPullback_comparison`](Foundations/CategoryTheory/Limits/KernelPairComparison.lean#L174),
  [`UlmerBialgebras.KernelPairComparison.isExtremalEpi_comparison_of_isExtremalEpi`](Foundations/CategoryTheory/Limits/KernelPairComparison.lean#L327): pullback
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
- [`UlmerBialgebras.CocommComon.isBarrExact_grp_of_field`](UlmerBialgebras/Proofs/Sec6/HopfCocExactness.lean#L65): the cocommutative Hopf algebras over a
  field form a Barr-exact category, a result first proved by Gran, Sterck and Vercruysse.

Results of the talk used by the route:

- [`InternalGroups.galoisConnection_quot_stab`](InternalGroups/GrpObjSubgroupCorrespondence.lean#L388): the Galois connection between an internal group's
  subgroups and quotients;
- [`InternalGroups.isEffectiveCoset_of_stab_quot_le`](InternalGroups/GrpObjSubgroupCorrespondence.lean#L439): effective coset relations.

</details>

## Also in the library

These modules are proved and built with the rest, but no checked list contains them:

- [`Companion/Proofs/ExtrasClassical.lean`](Companion/Proofs/ExtrasClassical.lean): the classical
  theories of monoids, commutative monoids and groups against Mathlib's internal monoids and groups.
- [`Companion/Proofs/SMonMorphisms.lean`](Companion/Proofs/SMonMorphisms.lean),
  [`SMonInverses.lean`](Companion/Proofs/SMonInverses.lean) and
  [`SMonCells.lean`](Companion/Proofs/SMonCells.lean): the morphisms of `Σ_SMon`-models are the
  symmetric monoidal functors, and their transformations the monoidal natural transformations.
- [`Companion/Proofs/ExtrasAlgTranslations.lean`](Companion/Proofs/ExtrasAlgTranslations.lean) and
  [`ExtrasAlgTheoryFO.lean`](Companion/Proofs/ExtrasAlgTheoryFO.lean): `Σ_Cart`-theories against
  universal algebra and Mathlib's first-order logic.
- [`Foundations/CategoryTheory/Enriched/`](Foundations/CategoryTheory/Enriched/) and
  [`UlmerBialgebras/Models/CatPIEComparison.lean`](UlmerBialgebras/Models/CatPIEComparison.lean):
  the enriched construction of PIE limits, compared with the ordinary one in `CAT`.
- [`Foundations/CategoryTheory/Bicategory/BiDensity.lean`](Foundations/CategoryTheory/Bicategory/BiDensity.lean),
  [`BiYoneda.lean`](Foundations/CategoryTheory/Bicategory/BiYoneda.lean) and
  [`StrictYoneda.lean`](Foundations/CategoryTheory/Bicategory/StrictYoneda.lean): bi-density and
  the bicategorical Yoneda lemmas.
- [`Companion/Proofs/Extras.lean`](Companion/Proofs/Extras.lean): representables in any bicategory
  (Section 2.2), and the appendix probes.
- [`Companion/Proofs/ExtrasHopfCorrespondences.lean`](Companion/Proofs/ExtrasHopfCorrespondences.lean)
  and [`Companion/Hopf/`](Companion/Hopf/): Hopf algebras beyond the paper, among them Takeuchi's
  and Newman's correspondences.
- [`Companion/Proofs/WorkedExample.lean`](Companion/Proofs/WorkedExample.lean): algebras over a
  field form a locally presentable category, through the framework.
- [`Foundations/RingTheory/NonRegularMono.lean`](Foundations/RingTheory/NonRegularMono.lean): an
  injection of finite-dimensional commutative algebras that is not a regular monomorphism.

## What the author reviewed

The author reviewed every definition and every statement against the paper: all 125 checked statements (the 37 statements of the 15 main results, and 88 more) and the definitions they are stated with, the paper's numbered definitions among them. `docs/STATE.yml` records the approval statement by statement: an entry with checked statements is `approved: true` when the author approved all of them; an entry for one of the paper's definitions has no checked statement of its own. Many statements had two aids:

- a *read-back*: the statement retold in plain mathematics by a reader new to the paper and the
  project;
- a *blind re-formalization*: new Lean written from that text alone, proved equivalent to the
  original.

## Citation and licence

Cite it with GitHub's **Cite this repository** button ([`CITATION.cff`](CITATION.cff)). The DOI
[10.5281/zenodo.24483240](https://doi.org/10.5281/zenodo.24483240) always leads to the latest version on Zenodo.

The code is released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The paper (`paper/`,
`paper/paper.pdf`) is released under CC BY 4.0 ([`paper/LICENSE`](paper/LICENSE)).
[`references.bib`](references.bib) lists every work cited here.
