# Section 5: Detection of Colimits and Monadicity

The Lean version of Section 5 of the paper. Each result is stated in a `Statements*.lean` file, with `sorry` in place of the proof, and proved under the same name in the `Proofs*.lean` file with the same ending (`StatementsUniversalAlgebra.lean` in `ProofsUniversalAlgebra.lean`); a few results of `Statements.lean` are proved in files of their own: `thm_5_7`, `thm_5_11`, `thm_5_11_1_cardinal` and `thm_5_11_acc_cardinal` in `ProofsViaSec7.lean`. Lean's Comparator checks that each proof proves exactly its statement. Below, a result links to its **proof**, and *statement* to its statement.

| Paper | Lean | Compared with the paper |
|---|---|---|
| Definition 5.1 | [`IsMonadic2`](Defs.lean#L70) **P**<br>[`IsComonadic2`](Defs.lean#L77) **P**<br>[`CategoryTheory.Bicategory.Adjunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L87) **M**<br>[`CategoryTheory.Monad.comparison`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L151) **M** | exact |
| Lemma 5.2 | [`lem_5_2`](Proofs.lean#L106) · [statement](Statements.lean#L59) | stronger |
| Corollary 5.3 | [`cor_5_3`](Proofs.lean#L123) · [statement](Statements.lean#L83)<br>[`cor_5_3_bialg`](Proofs.lean#L186) · [statement](Statements.lean#L120) | stronger |
| Definition 5.4 | [`HasChainColimitsUpTo`](Defs.lean#L38) **P** | exact |
| Theorem 5.5 | [`thm_5_5_1`](Proofs.lean#L213) · [statement](Statements.lean#L163)<br>[`thm_5_5_2`](Proofs.lean#L222) · [statement](Statements.lean#L191) | exact<br>formal; fills in: transfinite free-algebra iteration and Beck reflexive-coequalizer verification (`monadicRightAdjointForget` in `UlmerBialgebras/Sec5/Monadicity/BigMonadicity.lean`, `monadicRightAdjointForgetOfJointEpi` in `UlmerBialgebras/Sec5/Lemmas/EquifJointEpi.lean`) |
| Lemma 5.6 | [`lem_5_6`](Proofs.lean#L237) · [statement](Statements.lean#L228)<br>[`lem_5_6_iso`](Proofs.lean#L254) · [statement](Statements.lean#L273) | stronger<br>formal; fills in: lifting of the pushout 2-cell to the inserter and fiber initiality (`isRightAdjoint_push_and_exists_initial_leftExt` in `UlmerBialgebras/Sec5/Lemmas/InsKanAbstract.lean`) |
| Theorem 5.7 | [`thm_5_7`](ProofsViaSec7.lean#L36) · [statement](Statements.lean#L327) | exact |
| Corollary 5.8 | [`cor_5_8`](Proofs.lean#L282) · [statement](Statements.lean#L377) | exact<br>formal; fills in: structural induction on terms showing $M(t)$ preserves $\gamma$-chain colimits and admits relative left adjoints (`hasLeftKanExtension_of_thyForget` in `UlmerBialgebras/Sec5/Lemmas/ModelDatumMonadicity.lean`) |
| Corollary 5.9 | [`UniversalAlgebra.modelCat_monadic`](ProofsUniversalAlgebra.lean#L47) · [statement](StatementsUniversalAlgebra.lean#L35)<br>[`UniversalAlgebra.modelCat_strictlyCreates`](ProofsUniversalAlgebra.lean#L69) · [statement](StatementsUniversalAlgebra.lean#L73)<br>[`cor_5_9_small`](Proofs.lean#L317) · [statement](Statements.lean#L427) | stronger, different |
| Theorem 5.10: *Accessible Adjoint Functor Theorem* | [`thm_5_10_1`](Proofs.lean#L345) · [statement](Statements.lean#L470)<br>[`thm_5_10_2`](Proofs.lean#L356) · [statement](Statements.lean#L492)<br>[`thm_5_10_2_cardinal`](Proofs.lean#L364) · [statement](Statements.lean#L571) | stronger |
| Theorem 5.11 | [`thm_5_11`](ProofsViaSec7.lean#L63) · [statement](Statements.lean#L518)<br>[`thm_5_11_1_cardinal`](ProofsViaSec7.lean#L96) · [statement](Statements.lean#L600)<br>[`thm_5_11_acc_cardinal`](ProofsViaSec7.lean#L117) · [statement](Statements.lean#L640) | stronger, different<br>formal; fills in: closure of accessible categories under inserters and equifiers cited from [LPC] 2.72/2.76 (`Foundations/CategoryTheory/Presentable/Inserter.lean`, `Foundations/CategoryTheory/Presentable/Equifier.lean`, `Foundations/CategoryTheory/Presentable/PIE.lean`) |

## The files

| File | Contents |
|---|---|
| [`Statements.lean`](Statements.lean) | Section 5: monadicity and accessibility (statements) |
| [`StatementsUniversalAlgebra.lean`](StatementsUniversalAlgebra.lean) | Corollary 5.9 for theories of universal algebra (statements) |
| [`Defs.lean`](Defs.lean) | Section 5: supplementary definitions |
| [`DefsCart.lean`](DefsCart.lean) | The cartesian 2-signature and cartesian categorical models |
| [`DefsKanIns.lean`](DefsKanIns.lean) | The pushout endofunctor of Lemma 5.6 |
| [`Proofs.lean`](Proofs.lean) | Section 5: monadicity and accessibility (proofs) |
| [`ProofsUniversalAlgebra.lean`](ProofsUniversalAlgebra.lean) | Corollary 5.9 for theories of universal algebra (proofs) |
| [`ProofsViaSec7.lean`](ProofsViaSec7.lean) | Theorems 5.7 and 5.11 (proofs) |

## The folders

- [`Lemmas/`](Lemmas/): Lemmas for the proofs of Section 5 (some of them are used in `UlmerBialgebras/Implicit/`, `UlmerBialgebras/Sec6/` and `UlmerBialgebras/Sec7/` too).
- [`Monadicity/`](Monadicity/): Free bialgebras, the transfinite constructions, and monadicity.

<details><summary><code>Lemmas/</code>: the files</summary>

| File | Contents |
|---|---|
| [`AlgTheoryCart.lean`](Lemmas/AlgTheoryCart.lean) | Models of an equational theory as `Σ_Cart`-models |
| [`AlgTheoryTransport.lean`](Lemmas/AlgTheoryTransport.lean) | Transporting models along a functor that preserves finite products |
| [`BiDense.lean`](Lemmas/BiDense.lean) | Helper lemmas for Section 7: Bi-density, Adjoint Lifting, and Bialgebraic Data |
| [`BiDenseBridge.lean`](Lemmas/BiDenseBridge.lean) | Bridge between Definition 7.1 and Hofstra–Karvonen bi-density |
| [`BialgDatumCo.lean`](Lemmas/BialgDatumCo.lean) | Corollary 4.8, right half, by duality |
| [`CardinalMonadicity.lean`](Lemmas/CardinalMonadicity.lean) | Monadicity and local `κ_a`-presentability at fixed regular cardinals, in a 2-category |
| [`CartSigCalc.lean`](Lemmas/CartSigCalc.lean) | Evaluating the term graph of a `Σ_Cart`-signature |
| [`CastHomConservative.lean`](Lemmas/CastHomConservative.lean) | Conservativity along an equality of base objects |
| [`CatAccessibleMonadicity.lean`](Lemmas/CatAccessibleMonadicity.lean) | Theorem 5.11 as the case `K = CAT`, `A = {1}` of the sharpened Theorem 7.7 |
| [`CatBoundedMonadicity.lean`](Lemmas/CatBoundedMonadicity.lean) | Relative left adjoints of functors as relative adjoints in CAT |
| [`CatBridge.lean`](Lemmas/CatBridge.lean) | Abstract inserters and equifiers in `CAT` and the concrete ones |
| [`CatCardinalMonadicity.lean`](Lemmas/CatCardinalMonadicity.lean) | Monadicity and local `κ`-presentability at a fixed regular cardinal, in `CAT` |
| [`CatOneDense.lean`](Lemmas/CatOneDense.lean) | The terminal category is bi-dense in `CAT` |
| [`CatTwoBridge.lean`](Lemmas/CatTwoBridge.lean) | Monadicity in the strict 2-category `CAT` versus Mathlib's monadicity |
| [`ChainCofinality.lean`](Lemmas/ChainCofinality.lean) | From `κ_≤`-cocompleteness to colimits of all short well-ordered chains |
| [`CoMonadic.lean`](Lemmas/CoMonadic.lean) | Monadicity and comonadicity under reversal of 2-cells |
| [`ColimitsOfAlgebras.lean`](Lemmas/ColimitsOfAlgebras.lean) | Theorem 5.7 |
| [`ConcreteBialg.lean`](Lemmas/ConcreteBialg.lean) | Theorem 5.7 for a concrete bialgebraic datum |
| [`Cor5_9Steps.lean`](Lemmas/Cor5_9Steps.lean) | Section 5: lemmas for the proofs of Corollaries 5.3 and 5.9 |
| [`Doctrinal.lean`](Lemmas/Doctrinal.lean) | Doctrinal adjunction for Σ-models (proofs) |
| [`DoctrinalHEq.lean`](Lemmas/DoctrinalHEq.lean) | Heterogeneous equality of 2-cells |
| [`DoctrinalStrictForm.lean`](Lemmas/DoctrinalStrictForm.lean) | The doctrinal definitions in a strict bicategory |
| [`EquifJointEpi.lean`](Lemmas/EquifJointEpi.lean) | Free equifier algebras from joint epicness (Theorem 5.5 (2)) |
| [`ExplicitCardinalAccessibility.lean`](Lemmas/ExplicitCardinalAccessibility.lean) | Accessibility of bialgebras with explicit cardinals |
| [`InsKanAbstract.lean`](Lemmas/InsKanAbstract.lean) | Left Kan extensions into an abstract inserter `Ins(f, id)` (Lemma 5.6) |
| [`InsKanIso.lean`](Lemmas/InsKanIso.lean) | Lemma 5.6: extensions into `Ins(f, id)` as algebras of the pushout endofunctor |
| [`KanPiAdj.lean`](Lemmas/KanPiAdj.lean) | Two facts about left Kan extensions |
| [`LeftExtColim.lean`](Lemmas/LeftExtColim.lean) | Colimits in categories of left extensions, and the pushout step as a relative left adjoint |
| [`MateNat.lean`](Lemmas/MateNat.lean) | Naturality of mates in the edge 2-cells |
| [`ModelDatumMonadicity.lean`](Lemmas/ModelDatumMonadicity.lean) | Corollary 5.8 |
| [`ReflectiveKan.lean`](Lemmas/ReflectiveKan.lean) | Left Kan extensions into a reflective subcategory, and relative adjoints along an adjunction |
| [`Sec57General.lean`](Lemmas/Sec57General.lean) | General support for Sections 5–7 |
| [`SizeLE.lean`](Lemmas/SizeLE.lean) | Consequences of `HasColimitsOfSizeLE κ` |
| [`StarKan.lean`](Lemmas/StarKan.lean) | Colimits as left Kan extensions along `J ⥤ 1` |
| [`Thm7_7Sharp.lean`](Lemmas/Thm7_7Sharp.lean) | A sharpened Theorem 7.7: joint monicness instead of continuity of `g'` |
| [`ThmSevenFourRoute.lean`](Lemmas/ThmSevenFourRoute.lean) | The compatible family of left adjoints, through `laxTrans_adjunction` |
| [`UniversalAlgebraSteps.lean`](Lemmas/UniversalAlgebraSteps.lean) | Corollary 5.9 for universal algebra: lemmas for the proofs |

</details>

<details><summary><code>Monadicity/</code>: the files</summary>

| File | Contents |
|---|---|
| [`AlgebraicFree.lean`](Monadicity/AlgebraicFree.lean) | Free bialgebras and monadicity of the forgetful functor |
| [`BigMonadicity.lean`](Monadicity/BigMonadicity.lean) | The big monadicity theorem for inserters and equifiers |
| [`CoAdj.lean`](Monadicity/CoAdj.lean) | Adjunctions in `K^co` |
| [`CoLimits.lean`](Monadicity/CoLimits.lean) | Creation of equalizers and coequalizers in `K^co` |
| [`CoPairs.lean`](Monadicity/CoPairs.lean) | Split pairs in `K^co` |
| [`CoalgChainIteration.lean`](Monadicity/CoalgChainIteration.lean) | Existence of the transfinite chain of an endofunctor |
| [`FreeEquif.lean`](Monadicity/FreeEquif.lean) | Reflection into an equifier |
| [`FreeEquifTransfinite.lean`](Monadicity/FreeEquifTransfinite.lean) | Reflection into an equifier, by a transfinite chain |
| [`FreeIns.lean`](Monadicity/FreeIns.lean) | Transposing an inserter structure cell |
| [`FreeInsTransfinite.lean`](Monadicity/FreeInsTransfinite.lean) | Free objects for the forgetful functor of an inserter, by a transfinite chain |
| [`HomCatComp.lean`](Monadicity/HomCatComp.lean) | Functoriality of the hom-categories of a strict 2-category |
| [`InducedFreeKappa.lean`](Monadicity/InducedFreeKappa.lean) | Bounds for diagram shapes |
| [`InitialAlgebraChain.lean`](Monadicity/InitialAlgebraChain.lean) | The transfinite chain of an endofunctor and its initial algebra |
| [`KanChainAlg.lean`](Monadicity/KanChainAlg.lean) | Algebras of `step` are extensions into the inserter |
| [`KanChainColim.lean`](Monadicity/KanChainColim.lean) | The endofunctor `step` preserves connected colimits |
| [`KanChainMain.lean`](Monadicity/KanChainMain.lean) | Left Kan extensions into an inserter, via the transfinite chain |
| [`KanChainSetup.lean`](Monadicity/KanChainSetup.lean) | The transfinite construction of left Kan extensions into an inserter: the endofunctor |
| [`KappaShapes.lean`](Monadicity/KappaShapes.lean) | `κ`-small shapes and `κ`-colimits |
| [`RelAdjoint.lean`](Monadicity/RelAdjoint.lean) | Relative left adjoints |
| [`RepresentableMonadicity.lean`](Monadicity/RepresentableMonadicity.lean) | Creation of limits and colimits by equivalences |
| [`SplitCreate.lean`](Monadicity/SplitCreate.lean) | Creation of absolute coequalizers by the forgetful functors of PIE limits |
| [`SubTheoryColimits.lean`](Monadicity/SubTheoryColimits.lean) | Sifted colimits in the categories of bialgebras of two theories |

</details>
