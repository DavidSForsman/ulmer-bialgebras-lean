# Section 2: 2-Categorical Preliminaries and PIE Limits

The Lean version of Section 2 of the paper. Each result is stated in a `Statements*.lean` file, with `sorry` in place of the proof, and proved under the same name in the `Proofs*.lean` file with the same ending (`Statements.lean` in `Proofs.lean`). Lean's Comparator checks that each proof proves exactly its statement. Below, a result links to its **proof**, and *statement* to its statement.

| Paper | Lean | Compared with the paper |
|---|---|---|
| Definition 2.1: *PIE Limits in a 2-Category* | [`Product`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L51) **P**<br>[`Inserter`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L231) **P**<br>[`Equifier`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L465) **P**<br>[`HasChosenProductsOfSize`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L506) **P**<br>[`HasChosenFinProducts`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L487) **P**<br>[`HasChosenInserters`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L492) **P**<br>[`HasChosenEquifiers`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L497) **P**<br>[`PIEComplete`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L516) **P**<br>[`CategoryTheory.Bicategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Basic.lean#L52) **M**<br>[`CategoryTheory.Bicategory.Strict`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37) **M** | exact |
| Remark 2.2: *PIE Limits in CAT* | [`rem_2_2_prod`](Proofs.lean#L58) · [statement](Statements.lean#L61)<br>[`rem_2_2_ins`](Proofs.lean#L69) · [statement](Statements.lean#L80)<br>[`rem_2_2_equif`](Proofs.lean#L78) · [statement](Statements.lean#L113) | exact |
| Example 2.3 | [`ex_2_3_1`](Proofs.lean#L48) · [statement](Statements.lean#L38)<br>[`ex_2_3_2_prod`](Proofs.lean#L87) · [statement](Statements.lean#L141)<br>[`ex_2_3_2_prod_lift`](Proofs.lean#L95) · [statement](Statements.lean#L167)<br>[`ex_2_3_2_ins`](Proofs.lean#L108) · [statement](Statements.lean#L195)<br>[`ex_2_3_2_equif`](Proofs.lean#L121) · [statement](Statements.lean#L225) | stronger, scope<br>formal (partial: ordinary ACC only; Lack–Tendas V-ACC omitted) |

## The files

| File | Contents |
|---|---|
| [`Statements.lean`](Statements.lean) | Section 2: 2-categorical preliminaries and PIE limits (statements) |
| [`Proofs.lean`](Proofs.lean) | Section 2: 2-categorical preliminaries and PIE limits (proofs) |

## The folders

- [`Basic/`](Basic/): 2-categorical basics: `CAT` as a strict 2-category, hom-categories, PIE limits, inserter and equifier categories, presentable objects.

<details><summary><code>Basic/</code>: the files</summary>

| File | Contents |
|---|---|
| [`AccExplicit.lean`](Basic/AccExplicit.lean) | Presentable objects of an inserter at a sharply larger cardinal |
| [`AccPresFunctor.lean`](Basic/AccPresFunctor.lean) | Accessible functors preserve presentable objects at sharply larger cardinals |
| [`CatTwoCat.lean`](Basic/CatTwoCat.lean) | `CAT` as a strict 2-category |
| [`ConjEq.lean`](Basic/ConjEq.lean) | Morphisms equal up to `eqToHom` |
| [`HomCat.lean`](Basic/HomCat.lean) | Hom-categories of a 2-category and the representable comparison equivalences |
| [`InsEqCat.lean`](Basic/InsEqCat.lean) | Inserter and equifier categories |
| [`PIE.lean`](Basic/PIE.lean) | PIE limits |
| [`PresentablePi.lean`](Basic/PresentablePi.lean) | Products of locally `κ`-presentable categories |

</details>
