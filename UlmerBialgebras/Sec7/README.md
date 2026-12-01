# Section 7: Monadicity and Local Presentability in 2-Categories

The Lean version of Section 7 of the paper. Each result is stated in a `Statements*.lean` file, with `sorry` in place of the proof, and proved under the same name in the `Proofs*.lean` file with the same ending (`StatementsVariant.lean` in `ProofsVariant.lean`). Lean's Comparator checks that each proof proves exactly its statement. Below, a result links to its **proof**, and *statement* to its statement.

| Paper | Lean | Compared with the paper |
|---|---|---|
| Definition 7.1 | [`IsBiDense`](Defs.lean#L78) **P**<br>[`CategoryTheory.Pseudofunctor.IsBiDense`](../../Foundations/CategoryTheory/Bicategory/BiDense.lean#L152) **P**<br>[`PsFamily`](Defs.lean#L65) **P**<br>[`yoneda_biDense`](Proofs.lean#L51) · [statement](Statements.lean#L52)<br>[`isBiDense_iff_isBiDense_fullSubBicatι`](ProofsVariant.lean#L48) · [statement](StatementsVariant.lean#L39) | stronger<br>formal (with checked consequences) |
| Definition 7.2: *A Properties* | [`IsAComplete`](Defs.lean#L104) **P**<br>[`IsACocomplete`](Defs.lean#L110) **P**<br>[`IsAAccessibleObj`](Defs.lean#L117) **P**<br>[`IsAAccessibleMor'`](Defs.lean#L125) **P**<br>[`IsAContinuous`](Defs.lean#L133) **P**<br>[`IsACocontinuous`](Defs.lean#L139) **P**<br>[`IsARightAdjoint`](Defs.lean#L146) **P** | exact |
| Definition 7.3: *𝒜-local presentability* | [`IsCalAComplete`](Defs.lean#L155) **P**<br>[`IsCalACocomplete`](Defs.lean#L163) **P**<br>[`IsRightALocPres`](Defs.lean#L171) **P**<br>[`IsLeftALocPres`](Defs.lean#L177) **P**<br>[`IsCalAContinuous`](Defs.lean#L183) **P**<br>[`IsCalACocontinuous`](Defs.lean#L191) **P** | exact |
| Theorem 7.4 | [`thm_7_4`](Proofs.lean#L59) · [statement](Statements.lean#L68) | stronger<br>formal; fills in: naturality of the hom-set bijections and doctrinal assembly of pointwise left adjoints into a 2-functor (`exists_leftAdjoint_of_isARightAdjoint` in `UlmerBialgebras/Sec5/Lemmas/BiDense.lean`, `UlmerBialgebras/Sec7/Density/ACotensorAdjoint.lean`) |
| Corollary 7.5 | [`cor_7_5`](Proofs.lean#L73) · [statement](Statements.lean#L95) | stronger |
| Theorem 7.6 | [`thm_7_6`](Proofs.lean#L111) · [statement](Statements.lean#L124)<br>[`thm_7_6_monadic`](Proofs.lean#L130) · [statement](Statements.lean#L170) | stronger<br>formal; fills in: probe-wise transfer of $A$-joint epimorphy and 2-categorical monadicity assembly (`thm_7_6` in `UlmerBialgebras/Sec7/Proofs.lean`) |
| Theorem 7.7 | [`thm_7_7`](Proofs.lean#L147) · [statement](Statements.lean#L212)<br>[`thm_7_7_monadic`](Proofs.lean#L170) · [statement](Statements.lean#L255) | stronger<br>formal; fills in: term induction for $A$-accessibility/continuity of $M(t)$ and PIE-limit closure (`uB_isAAccessibleMor'`, `uB_isAComplete_and_continuous` in `UlmerBialgebras/Sec5/Lemmas/BiDense.lean`) |

## The files

| File | Contents |
|---|---|
| [`Statements.lean`](Statements.lean) | Section 7: bi-density and 2-categorical monadicity (statements) |
| [`StatementsVariant.lean`](StatementsVariant.lean) | Definition 7.1 as a variant of Hofstra–Karvonen bi-density (statements) |
| [`Defs.lean`](Defs.lean) | Section 7: bi-dense classes and `A`-relative notions |
| [`DefsVariant.lean`](DefsVariant.lean) | Definitions for the comparison of Definition 7.1 with Hofstra–Karvonen |
| [`Proofs.lean`](Proofs.lean) | Section 7: bi-density and 2-categorical monadicity (proofs) |
| [`ProofsVariant.lean`](ProofsVariant.lean) | Definition 7.1 as a variant of Hofstra–Karvonen bi-density (proofs) |

## The folders

- [`Density/`](Density/): Density, `A`-completeness and the `A`-accessible adjoint functor theorems.
- [`Lemmas/`](Lemmas/): Lemmas for the proofs of Section 7 (some of them are used in `UlmerBialgebras/Implicit/` and `UlmerBialgebras/Sec5/` too).

<details><summary><code>Density/</code>: the files</summary>

| File | Contents |
|---|---|
| [`AAdjoint.lean`](Density/AAdjoint.lean) | The `A`-accessible adjoint functor theorems |
| [`AAdjointRep.lean`](Density/AAdjointRep.lean) | Representable adjunctions induced by an adjunction in `K` |
| [`AComplete.lean`](Density/AComplete.lean) | Relative continuity |
| [`ACotensor.lean`](Density/ACotensor.lean) | `A`-cotensors in a 2-category |
| [`ACotensorAdjoint.lean`](Density/ACotensorAdjoint.lean) | The synthetic adjoint functor theorem: cotensors produce a left adjoint in `K` |
| [`ADense.lean`](Density/ADense.lean) | Density of a class of objects in a 2-category |
| [`ALeftAdjoint.lean`](Density/ALeftAdjoint.lean) | The `A`-accessible adjoint functor theorem for left adjoints |
| [`ALocPres.lean`](Density/ALocPres.lean) | Relative cocontinuity |
| [`ATensor.lean`](Density/ATensor.lean) | `A`-tensors in a 2-category |
| [`ATensorAdjoint.lean`](Density/ATensorAdjoint.lean) | The synthetic adjoint functor theorem: tensors produce a right adjoint in `K` |
| [`CellCompatDense.lean`](Density/CellCompatDense.lean) | The 1-cell half of density: 2-cells have to be representable by 1-cells |
| [`CotensorHomEquiv.lean`](Density/CotensorHomEquiv.lean) | The hom-set equivalence of a right Kan extension |
| [`RetractDense.lean`](Density/RetractDense.lean) | Constructing non-trivial dense classes: retracts |

</details>

<details><summary><code>Lemmas/</code>: the files</summary>

| File | Contents |
|---|---|
| [`InserterKanExtension.lean`](Lemmas/InserterKanExtension.lean) | Helper lemmas for Theorem 7.6 (`thm_7_6`, `thm_7_6_monadic`) |

</details>
