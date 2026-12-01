# Section 3: Bialgebras

The Lean version of Section 3 of the paper. Each result is stated in a `Statements*.lean` file, with `sorry` in place of the proof, and proved under the same name in the `Proofs*.lean` file with the same ending (`StatementsExBicat.lean` in `ProofsExBicat.lean`). Lean's Comparator checks that each proof proves exactly its statement. Below, a result links to its **proof**, and *statement* to its statement.

| Paper | Lean | Compared with the paper |
|---|---|---|
| Definition 3.1: *Bialgebraic Data and Their Bialgebras* | [`BialgDatum`](Defs.lean#L114) **P**<br>[`BialgDatum.uB`](Defs.lean#L138) **P** | exact |
| Remark 3.2 | [`rem_3_2_adj`](Proofs.lean#L59) · [statement](Statements.lean#L53)<br>[`rem_3_2_rel`](Proofs.lean#L82) · [statement](Statements.lean#L95) | exact |
| Definition 3.3: *The 2-Signature Sigma* | [`TwoSig`](Syntax/Syntax.lean#L80) **P**<br>[`FunSig`](Syntax/Syntax.lean#L42) **P**<br>[`Trm`](Syntax/Syntax.lean#L56) **P** | exact |
| Example 3.4 | [`TwoFun.sigOf`](Lemmas/TwoFun.lean#L115) **P**<br>[`PsFun.sigOf`](DefsPsFun.lean#L111) **P** | stronger |
| Definition 3.5: *The 1-Signature sigma* | [`OneSig`](Syntax/Syntax.lean#L96) **P** | exact |
| Definition 3.6: *The Term Graph* | [`OneSig.Arr`](Syntax/Syntax.lean#L118) **P**<br>[`OneSig.CTrm`](Syntax/Syntax.lean#L115) **P** | exact |
| Definition 3.7: *Arity, Coarity, and Bialgebraic Theories* | [`Theory`](Syntax/Syntax.lean#L143) **P**<br>[`Theory.IsAlgebraic`](Syntax/Syntax.lean#L162) **P**<br>[`Theory.IsCoalgebraic`](Syntax/Syntax.lean#L166) **P**<br>[`OneSig.Path`](Syntax/Syntax.lean#L131) **P** | exact |
| Definition 3.8: *Sigma-Models* | [`Model`](Models/Semantics.lean#L342) **P**<br>[`PreModel`](Models/Semantics.lean#L46) **P**<br>[`HasChosenFinProducts`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L487) **P**<br>[`PreModel.interp`](Models/Semantics.lean#L66) **P** | exact |
| Example 3.9 | [`TwoFun.StrictTwoFunctor.model`](Lemmas/TwoFun.lean#L184) **P**<br>[`PsFun.model`](DefsPsFun.lean#L170) **P**<br>[`CategoryTheory.Pseudofunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Functor/Pseudofunctor.lean#L45) **M** | stronger |
| Definition 3.10: *Lax, Oplax, and Strong Morphisms* | [`LaxMor`](Models/Lax.lean#L281) **P**<br>[`OplaxMor`](Models/Oplax.lean#L180) **P**<br>[`LaxData`](Models/Lax.lean#L45) **P**<br>[`OplaxData`](Models/Oplax.lean#L53) **P**<br>[`LaxData.eta`](Models/Lax.lean#L77) **P** | exact |
| Proposition 3.11 | [`prop_3_11_lax`](Proofs.lean#L103) · [statement](Statements.lean#L124)<br>[`prop_3_11_strong`](Proofs.lean#L132) · [statement](Statements.lean#L196)<br>[`prop_3_11_oplax`](Proofs.lean#L108) · [statement](Statements.lean#L143) | exact |
| Example 3.12 | [`ex_3_12_lax_bicat`](ProofsExBicat.lean#L52) · [statement](StatementsExBicat.lean#L51)<br>[`ex_3_12_oplax_bicat`](ProofsExBicat.lean#L71) · [statement](StatementsExBicat.lean#L102) | stronger<br>formal; fills in: explicit modification 2-cell coherence and round-trip equivalences (`PsFun.laxEquiv`, `PsFun.laxModifEquiv` in `UlmerBialgebras/Sec3/Lemmas/PsFunModel.lean`) |
| Definition 3.13: *The Object of Operations M^sigma* | [`Model.sigIns`](Models/Bialgebra.lean#L289) **P**<br>[`Model.sigObj`](Models/Bialgebra.lean#L292) **P**<br>[`Model.u`](Models/Bialgebra.lean#L295) **P**<br>[`Model.sigTm`](Models/Bialgebra.lean#L302) **P**<br>[`Model.P0`](Models/Bialgebra.lean#L264) **P** | exact |
| Definition 3.14: *Path Evaluation and the Object of Bialgebras M^T* | [`Model.arrCell`](Models/Bialgebra.lean#L331) **P**<br>[`Model.pathCell`](Models/Bialgebra.lean#L375) **P**<br>[`Model.thyEquif`](Models/Bialgebra.lean#L484) **P**<br>[`Model.thyObj`](Models/Bialgebra.lean#L487) **P**<br>[`Model.e`](Models/Bialgebra.lean#L490) **P** | exact |
| Proposition 3.15 | [`prop_3_15`](Proofs.lean#L113) · [statement](Statements.lean#L161) | exact |
| Definition 3.16 | [`Model.funArity`](../Sec4/Kan/KanModel.lean#L67) **P**<br>[`Model.funCoarity`](../Sec4/Kan/KanModel.lean#L70) **P**<br>[`Model.eqnArity`](../Sec4/Kan/KanModel.lean#L73) **P**<br>[`Model.eqnCoarity`](../Sec4/Kan/KanModel.lean#L78) **P** | exact |
| Remark 3.17 | [`rem_3_17_unique`](ProofsMonadAlgObject.lean#L44) · [statement](StatementsMonadAlgObject.lean#L52)<br>[`rem_3_17_exists`](ProofsMonadAlgObject.lean#L81) · [statement](StatementsMonadAlgObject.lean#L81)<br>[`rem_3_17_em`](ProofsMonadAlgObject.lean#L103) · [statement](StatementsMonadAlgObject.lean#L116) | stronger<br>formal; isomorphism of categories as bijective on objects, full and faithful; uniqueness on objects; fills in: strict 2-Yoneda uniqueness and Eilenberg–Moore iff (`rem_3_17_unique`, `rem_3_17_em` in `UlmerBialgebras/Sec3/ProofsMonadAlgObject.lean`) |
| Lemma 3.18 | [`lem_3_18_1`](Proofs.lean#L143) · [statement](Statements.lean#L217)<br>[`lem_3_18_2`](Proofs.lean#L155) · [statement](Statements.lean#L252) | stronger |
| Examples 3.19: *Examples of 2-Signatures* | [`Cart.sigCart`](../Sec5/DefsCart.lean#L70) **P**<br>[`SigEx.monSig`](Examples/SignatureEx.lean#L80) **P**<br>[`SigEx.smonSig`](Examples/SignatureEx.lean#L104) **P**<br>[`SigEx.adjSig`](Examples/SignatureEx.lean#L205) **P**<br>[`SigEx.mndSig`](Examples/SignatureEx.lean#L153) **P**<br>[`SigEx.distrSig`](Examples/SignatureEx.lean#L252) **P** | exact<br>definition (`Σ_Cart`, `Σ_Mon`, `Σ_SMon`, `Σ_Adj`, `Σ_Mnd`, `Σ_Distr`) |
| Examples 3.20 | [`ex_3_20_1`](Proofs.lean#L279) · [statement](Statements.lean#L526)<br>[`ex_3_20_1_magma`](Proofs.lean#L299) · [statement](Statements.lean#L563)<br>[`ex_3_20_1_iff`](Proofs.lean#L316) · [statement](Statements.lean#L595)<br>[`ex_3_20_3`](Proofs.lean#L337) · [statement](Statements.lean#L629)<br>[`ex_3_20_2`](ProofsTheories.lean#L50) · [statement](StatementsTheories.lean#L49)<br>[`ex_3_20_4_algebraic`](ProofsTheories.lean#L69) · [statement](StatementsTheories.lean#L84)<br>[`ex_3_20_4_mnd`](ProofsTheories.lean#L78) · [statement](StatementsTheories.lean#L116)<br>[`ex_3_20_4_mon`](ProofsTheories.lean#L98) · [statement](StatementsTheories.lean#L151)<br>[`ex_3_20_4_smon`](ProofsTheories.lean#L118) · [statement](StatementsTheories.lean#L187) | stronger, scope<br>formal (partial: the lax-limit remark of (4) is left out); fills in: explicit round-trip functor calculations for monoids and the lax-limit theories, and the equivalence for fields (`mem_thy_iff`, `comparison_comp_inverseFunctor` in `UlmerBialgebras/Sec3/Lemmas/MonModelCalc.lean` and `UlmerBialgebras/Sec3/Lemmas/LaxLimitEquiv.lean`; `FieldEx.mem_thy_iff` in `UlmerBialgebras/Sec3/Examples/FieldCalc.lean`, `FieldEx.nonempty_thyObj_equiv_fieldCat` in `UlmerBialgebras/Sec3/Examples/FieldEquiv.lean`) |
| Lemma 3.21 | [`lem_3_21_1`](Proofs.lean#L173) · [statement](Statements.lean#L296)<br>[`lem_3_21_2`](Proofs.lean#L186) · [statement](Statements.lean#L331) | exact |
| Theorem 3.22: *Induced Functor of Algebras Theorem* | [`thm_3_22`](Proofs.lean#L201) · [statement](Statements.lean#L367) | exact |
| Corollary 3.23 | [`cor_3_23_1`](Proofs.lean#L215) · [statement](Statements.lean#L408)<br>[`cor_3_23_2`](Proofs.lean#L229) · [statement](Statements.lean#L437)<br>[`cor_3_23_3`](Proofs.lean#L246) · [statement](Statements.lean#L466) | exact |
| Corollary 3.24 | [`cor_3_24`](Proofs.lean#L262) · [statement](Statements.lean#L495) | exact |

## The files

| File | Contents |
|---|---|
| [`Statements.lean`](Statements.lean) | Section 3: bialgebras (statements) |
| [`StatementsExBicat.lean`](StatementsExBicat.lean) | Example 3.12 for pseudofunctors out of a bicategory (statements) |
| [`StatementsMonadAlgObject.lean`](StatementsMonadAlgObject.lean) | Remark 3.17: the universal property of `M^T` (statements) |
| [`StatementsTheories.lean`](StatementsTheories.lean) | Examples 3.20 (2) and (4) (statements) |
| [`Defs.lean`](Defs.lean) | Section 3: bialgebraic data and relative left adjoints |
| [`DefsHopfModel.lean`](DefsHopfModel.lean) | The Hopf model of a braided monoidal category |
| [`DefsLaxLimit.lean`](DefsLaxLimit.lean) | Lax-limit theories and the monoidal model |
| [`DefsLoc.lean`](DefsLoc.lean) | Section 3: symmetric monoidal categories as `Σ_SMon`-models |
| [`DefsMonModel.lean`](DefsMonModel.lean) | The operations of an arbitrary `Σ_Mon`-model in `CAT` |
| [`DefsMonadAlgObject.lean`](DefsMonadAlgObject.lean) | The universal property of `M^T` (Remark 3.17) |
| [`DefsPsFun.lean`](DefsPsFun.lean) | The 2-signature of a bicategory and the model of a pseudofunctor |
| [`DefsTransposedDatum.lean`](DefsTransposedDatum.lean) | Remark 3.2: the transposed bialgebraic datum |
| [`Proofs.lean`](Proofs.lean) | Section 3: bialgebras (proofs) |
| [`ProofsExBicat.lean`](ProofsExBicat.lean) | Example 3.12 for pseudofunctors out of a bicategory (proofs) |
| [`ProofsMonadAlgObject.lean`](ProofsMonadAlgObject.lean) | Remark 3.17: the universal property of `M^T` (proofs) |
| [`ProofsTheories.lean`](ProofsTheories.lean) | Examples 3.20 (2) and (4) (proofs) |

## The folders

- [`Examples/`](Examples/): The examples of Section 3 worked out: monoids, fields, Hopf algebras, monads, the standard 2-signatures.
- [`Lemmas/`](Lemmas/): Lemmas for the proofs of Section 3 (some of them are used in `UlmerBialgebras/Implicit/`, `UlmerBialgebras/Sec2/`, `UlmerBialgebras/Sec5/` and `UlmerBialgebras/Sec6/` too).
- [`Models/`](Models/): The semantics of Section 3: Σ-models, lax and oplax morphisms, the objects `M^σ` and `M^T`, the 2-cell dual `K^co`.
- [`Syntax/`](Syntax/): The syntax of Section 3: signatures, terms, the term graph, theories.

<details><summary><code>Examples/</code>: the files</summary>

| File | Contents |
|---|---|
| [`FieldCalc.lean`](Examples/FieldCalc.lean) | Computing `M^σ` and `M^T` for the theory of fields |
| [`FieldEquiv.lean`](Examples/FieldEquiv.lean) | `M^T` is the category of fields |
| [`FieldEx.lean`](Examples/FieldEx.lean) | Examples 3.20 (3): the signature pair and theory of fields |
| [`FieldLimits.lean`](Examples/FieldLimits.lean) | Corollary 4.21 for the category of fields |
| [`FieldModel.lean`](Examples/FieldModel.lean) | The set-theoretic model of the field signature, towards Corollary 4.21 |
| [`FieldRing.lean`](Examples/FieldRing.lean) | A `T_Field`-bialgebra in sets is a field |
| [`HopfEx.lean`](Examples/HopfEx.lean) | Examples 3.20 (2): the signature pair and theory of Hopf algebras |
| [`LaxPathCalc.lean`](Examples/LaxPathCalc.lean) | Path evaluation at an environment: calculations |
| [`LaxTheoryEx.lean`](Examples/LaxTheoryEx.lean) | Examples 3.20 (4): generalizing lax limits |
| [`MonCalc.lean`](Examples/MonCalc.lean) | Computing `M^σ` and `M^T` for the theory of monoids |
| [`MonEquiv.lean`](Examples/MonEquiv.lean) | Comparing the monoid-model theory with internal monoids |
| [`MonModel.lean`](Examples/MonModel.lean) | A monoidal category as a model of the monoidal 2-signature |
| [`MonModelUpdate.lean`](Examples/MonModelUpdate.lean) | The tensor product with one argument fixed |
| [`MonSignature.lean`](Examples/MonSignature.lean) | The signature pair and theory of monoids |
| [`MonadEx.lean`](Examples/MonadEx.lean) | The theory of monad algebras, and Corollary 4.13 |
| [`MonadModelK.lean`](Examples/MonadModelK.lean) | A monad in a 2-category as a `Σ_Mnd`-model, and its `T_Lax`-algebras |
| [`SMonComonEx.lean`](Examples/SMonComonEx.lean) | The theories of comonoids over `Σ_SMon` |
| [`SMonHopfEx.lean`](Examples/SMonHopfEx.lean) | The theories of Hopf algebras over `Σ_SMon` |
| [`SMonPaths.lean`](Examples/SMonPaths.lean) | Arrows and paths of the term graph over `Σ_SMon` |
| [`SetFunctors.lean`](Examples/SetFunctors.lean) | The functors interpreting `Σ` in `(Set, ×, 1, (−) + 1)` |
| [`SignatureEx.lean`](Examples/SignatureEx.lean) | Examples 3.19: the standard 2-signatures |

</details>

<details><summary><code>Lemmas/</code>: the files</summary>

| File | Contents |
|---|---|
| [`CategoryIso.lean`](Lemmas/CategoryIso.lean) | Isomorphisms of categories from a faithful functor with a strict section |
| [`HopfModelEquiv.lean`](Lemmas/HopfModelEquiv.lean) | `M^{T_Hopf}` is the category of Hopf monoids |
| [`LaxLimitCalc.lean`](Lemmas/LaxLimitCalc.lean) | Evaluating the canonical paths of the lax-limit theories |
| [`LaxLimitEquiv.lean`](Lemmas/LaxLimitEquiv.lean) | Comparisons for the lax-limit theories |
| [`LaxLimitEquivSMon.lean`](Lemmas/LaxLimitEquivSMon.lean) | Comparisons for the lax-limit theories: symmetric monoidal categories |
| [`ModelEval.lean`](Lemmas/ModelEval.lean) | Evaluation lemmas for `semAt` and the concrete `CAT` models |
| [`MonModelCalc.lean`](Lemmas/MonModelCalc.lean) | Examples 3.20 (1): monoids in an arbitrary `Σ_Mon`-model in `CAT` |
| [`MonadAlgObject.lean`](Lemmas/MonadAlgObject.lean) | Remark 3.17: lemmas for the proofs |
| [`MonoidalLaxInduced.lean`](Lemmas/MonoidalLaxInduced.lean) | Lax monoidal functors and the syntactic theory of monoids |
| [`PsFunModel.lean`](Lemmas/PsFunModel.lean) | Transformations between pseudofunctors as morphisms of models |
| [`RelLeftAdj2.lean`](Lemmas/RelLeftAdj2.lean) | Relative left adjoints in a strict bicategory |
| [`TransposedDatum.lean`](Lemmas/TransposedDatum.lean) | Remark 3.2: the proof |
| [`TwoFun.lean`](Lemmas/TwoFun.lean) | The 2-signature of a 2-category, the model of a 2-functor, and natural transformations |
| [`TwoFunctorModel.lean`](Lemmas/TwoFunctorModel.lean) | Natural transformations between strict 2-functors as morphisms of models |
| [`TwoFunctorOplaxModel.lean`](Lemmas/TwoFunctorOplaxModel.lean) | Oplax morphisms between the models of strict 2-functors |

</details>

<details><summary><code>Models/</code>: the files</summary>

| File | Contents |
|---|---|
| [`Bialgebra.lean`](Models/Bialgebra.lean) | The objects `M^σ` of operations and `M^T` of bialgebras |
| [`BicatTwoCat.lean`](Models/BicatTwoCat.lean) | A strict 2-category as a bicategory: adjunctions and mates |
| [`CatCells.lean`](Models/CatCells.lean) | Components of 2-cells in `CAT` |
| [`CatPIE.lean`](Models/CatPIE.lean) | `CAT` is PIE-complete |
| [`CatProductPi.lean`](Models/CatProductPi.lean) | Strict products in `CAT` are product categories |
| [`CatSigObj.lean`](Models/CatSigObj.lean) | Objects of operations of a model in `CAT` |
| [`CatTwoAdj.lean`](Models/CatTwoAdj.lean) | Adjunctions in the strict 2-category `CAT` |
| [`Co.lean`](Models/Co.lean) | The 2-category `K^co` |
| [`CoBialgebra.lean`](Models/CoBialgebra.lean) | The object of bialgebras in `K^co` |
| [`CoHom.lean`](Models/CoHom.lean) | Hom-categories of `K^co` |
| [`CoInduced.lean`](Models/CoInduced.lean) | The oplax `F^σ` is the lax `F^σ` in `K^co` |
| [`CoModel.lean`](Models/CoModel.lean) | Models in `K^co` |
| [`CoMor.lean`](Models/CoMor.lean) | Oplax morphisms are lax morphisms in `K^co` |
| [`DeduplicateTheory.lean`](Models/DeduplicateTheory.lean) | Deduplication preserves bialgebra objects |
| [`HomModel.lean`](Models/HomModel.lean) | The representable model `K(x, M)` |
| [`Induced.lean`](Models/Induced.lean) | The Induced Functor of Algebras Theorem |
| [`Lax.lean`](Models/Lax.lean) | Lax morphisms of Σ-models |
| [`LaxCell.lean`](Models/LaxCell.lean) | 2-cells between lax morphisms of Σ-models |
| [`LaxComp.lean`](Models/LaxComp.lean) | Composites of lax morphisms (Proposition 3.11), and identities |
| [`Oplax.lean`](Models/Oplax.lean) | Oplax morphisms of Σ-models |
| [`OplaxCell.lean`](Models/OplaxCell.lean) | 2-cells between oplax morphisms of Σ-models |
| [`OplaxComp.lean`](Models/OplaxComp.lean) | Identities and composites of oplax data |
| [`OplaxInduced.lean`](Models/OplaxInduced.lean) | The 1-cell `F^σ` induced by an oplax morphism |
| [`Semantics.lean`](Models/Semantics.lean) | Semantics: Σ-models and the interpretation of terms |
| [`ThyRep.lean`](Models/ThyRep.lean) | `T`-algebras over an object, and the universal property of `M^T` |
| [`ThyRepCat.lean`](Models/ThyRepCat.lean) | Reindexing of `T`-algebras in `K(x, M)` and naturality in `x` |
| [`ThyRepCatEval.lean`](Models/ThyRepCatEval.lean) | The model `K(x, M)` in `CAT`, componentwise |

</details>

<details><summary><code>Syntax/</code>: the files</summary>

| File | Contents |
|---|---|
| [`ArrowCardinality.lean`](Syntax/ArrowCardinality.lean) | Finite-tree encoding of arrows in the term graph |
| [`CoTheory.lean`](Syntax/CoTheory.lean) | Dual 1-signatures and theories |
| [`DeduplicateTheory.lean`](Syntax/DeduplicateTheory.lean) | Deduplicating indexed bialgebraic theories |
| [`PathCardinality.lean`](Syntax/PathCardinality.lean) | Finite-tree encoding of paths in the term graph |
| [`PathOps.lean`](Syntax/PathOps.lean) | Operations on paths of the term graph |
| [`Syntax.lean`](Syntax/Syntax.lean) | Syntax: signature pairs, terms and the term graph |
| [`TermCardinality.lean`](Syntax/TermCardinality.lean) | Finite-tree encoding of typed terms |

</details>
