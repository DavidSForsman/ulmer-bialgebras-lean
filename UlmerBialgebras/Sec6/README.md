# Section 6: Factorization Systems, Regularity, and Exactness

The Lean version of Section 6 of the paper. Each result is stated in a `Statements*.lean` file, with `sorry` in place of the proof, and proved under the same name in the `Proofs*.lean` file with the same ending (`StatementsHopf.lean` in `ProofsHopf.lean`); a few results of `Statements.lean` are proved in files of their own: `cor_6_7`, `cor_6_8` and `cor_6_9` in `ProofsCor6_7to6_9.lean`; `thm_6_6_1`, `thm_6_6_2`, `thm_6_6_3` and `thm_6_6_3_coeq` in `ProofsThm6_6.lean`. Lean's Comparator checks that each proof proves exactly its statement. Below, a result links to its **proof**, and *statement* to its statement.

| Paper | Lean | Compared with the paper |
|---|---|---|
| Definition 6.1: *Orthogonal Factorization System* | [`Orthogonal`](../../Foundations/CategoryTheory/Factorization/OFS.lean#L48) **B**: [`CategoryTheory.HasLiftingProperty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LiftingProperties/Basic.lean#L40) with unique lifts, by [`UlmerBialgebras.orthogonal_iff_hasLiftingProperty`](../../Foundations/CategoryTheory/Factorization/OrthogonalLifting.lean#L41)<br>[`rightOrth`](../../Foundations/CategoryTheory/Factorization/OFS.lean#L52) **P**<br>[`leftOrth`](../../Foundations/CategoryTheory/Factorization/OFS.lean#L56) **P**<br>[`OFS`](../../Foundations/CategoryTheory/Factorization/OFS.lean#L60) **P**<br>[`OrthogonalLE1`](Defs.lean#L45) **P**<br>[`CategoryTheory.MorphismProperty.IsStableUnderBaseChange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L104) **M** | exact |
| Remark 6.2 | [`rem_6_2`](Proofs.lean#L46) · [statement](Statements.lean#L58) | exact |
| Theorem 6.3: *Lifting OFS Along PIE Limits* | [`thm_6_3_1`](Proofs.lean#L58) · [statement](Statements.lean#L83)<br>[`thm_6_3_2`](Proofs.lean#L72) · [statement](Statements.lean#L114)<br>[`thm_6_3_3`](Proofs.lean#L86) · [statement](Statements.lean#L144) | exact |
| Definition 6.4 | [`CategoryTheory.BarrExact`](../../Foundations/CategoryTheory/Factorization/ExactCategory.lean#L55) **P**<br>[`IsEquivRel`](../../Foundations/CategoryTheory/Factorization/RegularExact.lean#L76) **B** ≃ [`CategoryTheory.IsEquivalenceRelation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EquivalenceRelation.lean#L95) (with pullbacks) by [`UlmerBialgebras.isEquivRel_iff_isEquivalenceRelation`](../../Foundations/CategoryTheory/Factorization/RegularMathlib.lean#L72)<br>[`CategoryTheory.Regular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/RegularCategory/Basic.lean#L48) **M**<br>[`def_6_4_regular`](Proofs.lean#L100) · [statement](Statements.lean#L175)<br>[`def_6_4_exact`](Proofs.lean#L115) · [statement](Statements.lean#L194) | exact |
| Lemma 6.5 | [`lem_6_5`](Proofs.lean#L130) · [statement](Statements.lean#L221) | exact |
| Theorem 6.6 | [`thm_6_6_1`](ProofsThm6_6.lean#L35) · [statement](Statements.lean#L266)<br>[`thm_6_6_2`](ProofsThm6_6.lean#L59) · [statement](Statements.lean#L305)<br>[`thm_6_6_3`](ProofsThm6_6.lean#L119) · [statement](Statements.lean#L350)<br>[`thm_6_6_3_coeq`](ProofsThm6_6.lean#L178) · [statement](Statements.lean#L383) | stronger |
| Corollary 6.7 | [`cor_6_7`](ProofsCor6_7to6_9.lean#L39) · [statement](Statements.lean#L421) | exact |
| Corollary 6.8 | [`cor_6_8`](ProofsCor6_7to6_9.lean#L76) · [statement](Statements.lean#L456) | exact |
| Corollary 6.9 | [`cor_6_9`](ProofsCor6_7to6_9.lean#L139) · [statement](Statements.lean#L516) | stronger |
| Lemma 6.10 | [`lem_6_10`](ProofsLoc.lean#L54) · [statement](StatementsLoc.lean#L36) | stronger |
| Corollary 6.11 | [`UniversalAlgebra.modelCat_barrExact_moduleCat`](ProofsHopf.lean#L65) · [statement](StatementsHopf.lean#L51) | exact |

## The files

| File | Contents |
|---|---|
| [`Statements.lean`](Statements.lean) | Section 6: factorization systems, regularity and exactness (statements) |
| [`StatementsHopf.lean`](StatementsHopf.lean) | Corollary 6.11 (statements) |
| [`StatementsLoc.lean`](StatementsLoc.lean) | Lemma 6.10: localizations (statements) |
| [`Defs.lean`](Defs.lean) | Section 6: supplementary definitions |
| [`DefsAlgTheory.lean`](DefsAlgTheory.lean) | The translation of many-sorted equational theories to `Σ_Cart`, and the theory of groups |
| [`DefsGrp.lean`](DefsGrp.lean) | The symbols of groups, and the theory of groups over the cartesian 2-signature |
| [`DefsHopf.lean`](DefsHopf.lean) | Corollary 6.11: definitions |
| [`DefsLoc.lean`](DefsLoc.lean) | Section 6: localization of `Mod_R`-models |
| [`DefsTheoryMorphism.lean`](DefsTheoryMorphism.lean) | The language of groups with further function symbols |
| [`Proofs.lean`](Proofs.lean) | Section 6: Remark 6.2 to Lemma 6.5 (proofs) |
| [`ProofsCor6_7to6_9.lean`](ProofsCor6_7to6_9.lean) | Corollaries 6.7 to 6.9: factorization and exactness of theories (proofs) |
| [`ProofsHopf.lean`](ProofsHopf.lean) | Corollary 6.11 (proofs) |
| [`ProofsLoc.lean`](ProofsLoc.lean) | Lemma 6.10: localizations (proofs) |
| [`ProofsThm6_6.lean`](ProofsThm6_6.lean) | Theorem 6.6: factorization and exactness of bialgebras (proofs) |

## The folders

- [`Factorization/`](Factorization/): Orthogonal factorization systems, regularity and exactness, lifted along PIE limits.
- [`Lemmas/`](Lemmas/): Lemmas for the proofs of Section 6 (some of them are used in `UlmerBialgebras/Implicit/` and `UlmerBialgebras/Sec5/` too).
- [`UniversalAlgebra/`](UniversalAlgebra/): Many-sorted equational theories and their morphisms.

<details><summary><code>Factorization/</code>: the files</summary>

| File | Contents |
|---|---|
| [`LPMonoFactorization.lean`](Factorization/LPMonoFactorization.lean) | Epimorphisms and orthogonality |
| [`LiftOFS.lean`](Factorization/LiftOFS.lean) | Theorem 6.3: lifting orthogonal factorization systems along PIE limits |
| [`RepCat.lean`](Factorization/RepCat.lean) | Representable structure in `CAT` is ordinary structure |
| [`RepGlue.lean`](Factorization/RepGlue.lean) | Glue for the representable lifting results of `RepModel.lean` |
| [`RepModel.lean`](Factorization/RepModel.lean) | Representable lifting of factorization systems, regularity and exactness to `M^T` |
| [`RepRegular.lean`](Factorization/RepRegular.lean) | Representable regularity and exactness lift along PIE limits |
| [`RepTerm.lean`](Factorization/RepTerm.lean) | Term supports and representable factorization systems |
| [`Representable.lean`](Factorization/Representable.lean) | Representable orthogonal factorization systems, regularity and exactness |
| [`SubTheory.lean`](Factorization/SubTheory.lean) | Whiskering a theory's left-hand-side cell |
| [`SubTheoryExact.lean`](Factorization/SubTheoryExact.lean) | Corollary 6.9: exactness of `M^{T₂}` for a sub-theory `T₁ ⊂ T₂` |
| [`SubTheoryLimits.lean`](Factorization/SubTheoryLimits.lean) | Finite completeness of the hom-categories of `M^σ` and `M^T` |

</details>

<details><summary><code>Lemmas/</code>: the files</summary>

| File | Contents |
|---|---|
| [`AlgTheoryGrp.lean`](Lemmas/AlgTheoryGrp.lean) | The translated theory of groups is the `Σ_Cart`-theory of groups |
| [`CartSmall.lean`](Lemmas/CartSmall.lean) | A cartesian category with lifted objects and hom-sets |
| [`CocommHopfExactField.lean`](Lemmas/CocommHopfExactField.lean) | The cocommutative Hopf algebras over a field form a Barr-exact category |
| [`CocommStructure.lean`](Lemmas/CocommStructure.lean) | Structural input for Corollary 6.11 with minimal ambient limits |
| [`CommComonOp.lean`](Lemmas/CommComonOp.lean) | Cocommutative comonoids in `Vᵒᵖ` are commutative monoids in `V` |
| [`CommMonModule.lean`](Lemmas/CommMonModule.lean) | Commutative monoids in `R`-modules are commutative `R`-algebras |
| [`Cor6_11Steps.lean`](Lemmas/Cor6_11Steps.lean) | Corollary 6.11: lemmas for the proof |
| [`Cor6_7to6_9Steps.lean`](Lemmas/Cor6_7to6_9Steps.lean) | Corollaries 6.7 to 6.9: lemmas for the proofs |
| [`ExactnessFamilyTransfer.lean`](Lemmas/ExactnessFamilyTransfer.lean) | Exactness transfer to a jointly conservative family |
| [`ExtScalarsMonoidal.lean`](Lemmas/ExtScalarsMonoidal.lean) | Extension of scalars is a braided monoidal functor |
| [`GrpModels.lean`](Lemmas/GrpModels.lean) | Models of the theory of groups in a cartesian category |
| [`GrpTheoryExactness.lean`](Lemmas/GrpTheoryExactness.lean) | Exactness of the models of the theory of groups (for Corollary 6.11) |
| [`HopfExactness.lean`](Lemmas/HopfExactness.lean) | The two instances of Corollary 6.11: `A = Mod_R` and `A = Mod_R^op` |
| [`HopfLocModuleCat.lean`](Lemmas/HopfLocModuleCat.lean) | The localizations of `Mod_R^T` for theories of Hopf type, and Lemma 6.10 |
| [`HopfOpLoc.lean`](Lemmas/HopfOpLoc.lean) | Corollary 6.11 for `A = Mod_Rᵒᵖ` by the paper's route |
| [`HopfThyProducts.lean`](Lemmas/HopfThyProducts.lean) | Products of cocommutative Hopf monoids as `Σ_SMon`-bialgebras |
| [`KernelPairs.lean`](Lemmas/KernelPairs.lean) | Bridges for the kernel-pair clause of Theorem 6.6 (3) |
| [`LocModel.lean`](Lemmas/LocModel.lean) | Lemma 6.10: the model `Mod_R` and its localizations |
| [`LocModuleCat.lean`](Lemmas/LocModuleCat.lean) | Direct `ModuleCat` proof of Lemma 6.10 for arbitrary chosen products |
| [`ModelOFS.lean`](Lemmas/ModelOFS.lean) | Factorization systems on the theory object of a model (Corollary 6.7) |
| [`OFSTransfer.lean`](Lemmas/OFSTransfer.lean) | Section 6: lemmas for the proofs of Theorem 6.3 and Lemma 6.5 |
| [`Paths.lean`](Lemmas/Paths.lean) | Theories of universal algebra extending the theory of groups, and their paths |
| [`RegularTransfer.lean`](Lemmas/RegularTransfer.lean) | Transfer of regularity and exactness along pullback-preserving functors |
| [`SMonHopfDual.lean`](Lemmas/SMonHopfDual.lean) | The duality of Hopf algebras over `Σ_SMon` |
| [`SMonHopfInduced.lean`](Lemmas/SMonHopfInduced.lean) | Induced functors of Hopf algebras over `Σ_SMon` |
| [`SMonHopfModelEquiv.lean`](Lemmas/SMonHopfModelEquiv.lean) | `M^T` for the theories of Hopf algebras over `Σ_SMon` |
| [`SMonInduced.lean`](Lemmas/SMonInduced.lean) | Induced functors of `Σ_SMon`-bialgebras from braided monoidal functors |
| [`SMonLax.lean`](Lemmas/SMonLax.lean) | A lax braided monoidal functor is a lax morphism of `Σ_SMon`-models |
| [`SMonSigCalc.lean`](Lemmas/SMonSigCalc.lean) | Evaluating the term graph of a `Σ_SMon`-signature |
| [`SMonSigObj.lean`](Lemmas/SMonSigObj.lean) | The objects and morphisms of `M^σ` for a one-sorted signature over `Σ_SMon` |
| [`SubSigExact.lean`](Lemmas/SubSigExact.lean) | Extensions of 1-signatures, translations of theories, and Corollary 6.9 |
| [`SubgroupCorrespondenceBiIdeal.lean`](Lemmas/SubgroupCorrespondenceBiIdeal.lean) | Newman's bi-ideal correspondence for `Comon_k^coc` |
| [`SubgroupCorrespondenceCategorical.lean`](Lemmas/SubgroupCorrespondenceCategorical.lean) | Newman's correspondence for `Comon_k^coc`, unconditionally |
| [`Thm6_6Steps.lean`](Lemmas/Thm6_6Steps.lean) | Theorem 6.6: lemmas for the proofs |

</details>

<details><summary><code>UniversalAlgebra/</code>: the files</summary>

| File | Contents |
|---|---|
| [`Basic.lean`](UniversalAlgebra/Basic.lean) | Many-sorted equational theories (re-export) |
| [`TheoryMorphism.lean`](UniversalAlgebra/TheoryMorphism.lean) | Morphisms of equational theories and the induced functors on models |

</details>
