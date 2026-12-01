# Section 4: Lifting Limits and Colimits

The Lean version of Section 4 of the paper. Each result is stated in a `Statements*.lean` file, with `sorry` in place of the proof, and proved under the same name in the `Proofs*.lean` file with the same ending (`StatementsEx420.lean` in `ProofsEx420.lean`). Lean's Comparator checks that each proof proves exactly its statement. Below, a result links to its **proof**, and *statement* to its statement.

| Paper | Lean | Compared with the paper |
|---|---|---|
| Definition 4.1 | [`QuotientInitial`](Kan/Kan.lean#L66) **B** ≃ [`CategoryTheory.IsSubterminal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subterminal.lean#L41) (of the opposite object) by [`UlmerBialgebras.quotientInitial_iff`](../Implicit/SubterminalMathlib.lean#L40)<br>[`Subterminal`](Kan/Kan.lean#L70) **B** ≃ [`CategoryTheory.IsSubterminal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subterminal.lean#L41) by [`UlmerBialgebras.subterminal_iff_isSubterminal`](../Implicit/SubterminalMathlib.lean#L35) | exact |
| Definition 4.2: *Kan Extensions* | [`LeftExt`](Kan/Kan.lean#L350) **B** ≃ [`CategoryTheory.Bicategory.LeftExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Extension.lean#L41) by [`UlmerBialgebras.LeftExt.bicatEquiv`](../Implicit/LeftExtensionBicat.lean#L72)<br>[`RightExt`](Kan/Kan.lean#L354) **B** ≃ [`CategoryTheory.Bicategory.RightExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Extension.lean#L437) by [`UlmerBialgebras.RightExt.bicatEquiv`](../Implicit/RightExtensionBicat.lean#L73)<br>[`CategoryTheory.Limits.IsInitial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L48) **M**<br>[`CategoryTheory.Limits.IsTerminal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L47) **M** | exact |
| Definition 4.3 | [`CategoryTheory.Limits.PreservesColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L59) **M**<br>[`CategoryTheory.Limits.PreservesLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L53) **M**<br>[`CategoryTheory.Limits.ReflectsColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L286) **M**<br>[`CategoryTheory.Limits.ReflectsLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L278) **M**<br>[`CreatesInitial`](Kan/Kan.lean#L207) **P**<br>[`CreatesTerminal`](Kan/Kan.lean#L214) **P**<br>[`StrictlyCreatesInitial`](Kan/Kan.lean#L155) **P**<br>[`StrictlyCreatesTerminal`](Kan/Kan.lean#L160) **P**<br>[`JointlyPreservesInitial`](Kan/Kan.lean#L228) **P**<br>[`JointlyPreservesTerminal`](Kan/Kan.lean#L232) **P**<br>[`JointlyReflectsInitial`](Kan/Kan.lean#L236) **P**<br>[`JointlyReflectsTerminal`](Kan/Kan.lean#L240) **P**<br>[`JointlyCreatesInitial`](Kan/Kan.lean#L244) **P**<br>[`JointlyCreatesTerminal`](Kan/Kan.lean#L247) **P**<br>[`JointlyStrictlyCreatesInitial`](Kan/Kan.lean#L176) **P**<br>[`JointlyStrictlyCreatesTerminal`](Kan/Kan.lean#L183) **P** | exact<br>definition ((1)–(4), for a functor and jointly, with the duals) |
| Definition 4.4: *Preservation and Strict Creation of Kan Extensions* | [`PreservesLeftKan`](Kan/Kan.lean#L516) **P**<br>[`PreservesRightKan`](Kan/Kan.lean#L521) **P**<br>[`ReflectsLeftKan`](Kan/Kan.lean#L535) **P**<br>[`ReflectsRightKan`](Kan/Kan.lean#L540) **P**<br>[`CreatesLeftKan`](Kan/Kan.lean#L546) **P**<br>[`CreatesRightKan`](Kan/Kan.lean#L550) **P**<br>[`StrictlyCreatesLeftKan`](Kan/Kan.lean#L526) **P**<br>[`StrictlyCreatesRightKan`](Kan/Kan.lean#L530) **P**<br>[`CategoryTheory.Bicategory.LeftExtension.whiskering`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Extension.lean#L120) **M**<br>[`CategoryTheory.Bicategory.RightExtension.whiskering`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Extension.lean#L516) **M** | exact<br>definition (preserves, reflects, strictly creates, creates; left and right) |
| Remark 4.5 | [`rem_4_5`](Proofs.lean#L70) · [statement](Statements.lean#L63) | stronger |
| Lemma 4.6 | [`lem_4_6_1`](Proofs.lean#L83) · [statement](Statements.lean#L92)<br>[`lem_4_6_2`](Proofs.lean#L95) · [statement](Statements.lean#L122)<br>[`lem_4_6_3`](Proofs.lean#L107) · [statement](Statements.lean#L161) | stronger<br>formal; fills in: product Kan extension construction and morphism-level extension category equivalences (`existsUnique_leftExt` in `UlmerBialgebras/Sec4/Kan/KanProduct.lean`, `leftExtToIns`, `leftExtToEquif` in `UlmerBialgebras/Sec4/DefsExt.lean`, their inverses in `UlmerBialgebras/Sec4/Lemmas/ExtensionCategories.lean`) |
| Theorem 4.7: *Lifting Kan Extensions Along PIE Limits* | [`thm_4_7_1_preserves`](Proofs.lean#L119) · [statement](Statements.lean#L192)<br>[`thm_4_7_1_creates`](Proofs.lean#L126) · [statement](Statements.lean#L217)<br>[`thm_4_7_1_quotient`](Proofs.lean#L138) · [statement](Statements.lean#L245)<br>[`thm_4_7_2_left`](Proofs.lean#L160) · [statement](Statements.lean#L277)<br>[`thm_4_7_2_right`](Proofs.lean#L169) · [statement](Statements.lean#L306)<br>[`thm_4_7_3_left`](Proofs.lean#L180) · [statement](Statements.lean#L335)<br>[`thm_4_7_3_right`](Proofs.lean#L190) · [statement](Statements.lean#L360) | stronger |
| Corollary 4.8 | [`cor_4_8_left`](Proofs.lean#L206) · [statement](Statements.lean#L386)<br>[`cor_4_8_right`](Proofs.lean#L218) · [statement](Statements.lean#L408) | exact |
| Definition 4.9: *relatively algebraic and coalgebraic data* | [`BialgDatum.IsRelativelyAlgebraic`](DefsRelativelyAlgebraic.lean#L36) **P**<br>[`BialgDatum.IsRelativelyCoalgebraic`](DefsRelativelyAlgebraic.lean#L43) **P**<br>[`Model.IsRelativelyAlgebraic`](DefsRelativelyAlgebraic.lean#L51) **P**<br>[`Model.IsRelativelyCoalgebraic`](DefsRelativelyAlgebraic.lean#L60) **P** | exact |
| Corollary 4.10 | [`cor_4_10`](Proofs.lean#L231) · [statement](Statements.lean#L430) | exact |
| Corollary 4.11 | [`cor_4_11_left`](Proofs.lean#L258) · [statement](Statements.lean#L466)<br>[`cor_4_11_right`](Proofs.lean#L271) · [statement](Statements.lean#L490)<br>[`after_4_11_creates`](Proofs.lean#L284) · [statement](Statements.lean#L514)<br>[`after_4_11_theories`](ProofsRelativelyAlgebraic.lean#L63) · [statement](StatementsRelativelyAlgebraic.lean#L95)<br>[`after_4_11_algebraic_datum`](ProofsRelativelyAlgebraic.lean#L37) · [statement](StatementsRelativelyAlgebraic.lean#L38)<br>[`after_4_11_coalgebraic_datum`](ProofsRelativelyAlgebraic.lean#L45) · [statement](StatementsRelativelyAlgebraic.lean#L61) | exact<br>formal (with the unnumbered paragraph after it: `after_4_11_*`); fills in: explicit coalgebraic dual and isomorphism-transport proofs (`right_of_bialgebraic`, `transport_hom_property` in `UlmerBialgebras/Sec4/Lemmas/ModelKanRoute.lean`) |
| Corollary 4.12 | [`cor_4_12`](Proofs.lean#L292) · [statement](Statements.lean#L539)<br>[`cor_4_12_right`](Proofs.lean#L301) · [statement](Statements.lean#L561) | stronger<br>formal; fills in: variable/constant base cases in the term induction and explicit coalgebraic dual (`tm_preserves_leftKan`, `thy_strictlyCreates_rightKan_of_fn` in `UlmerBialgebras/Sec4/Kan/KanModel.lean`) |
| Corollary 4.13 | [`cor_4_13`](Proofs.lean#L317) · [statement](Statements.lean#L589) | exact<br>formal; fills in: componentwise-to-product preservation step for algebraic theory terms (`cor_4_13` in `UlmerBialgebras/Sec4/Proofs.lean`) |
| Corollary 4.14 | [`cor_4_14`](Proofs.lean#L375) · [statement](Statements.lean#L620) | exact |
| Corollary 4.15 | [`cor_4_15`](Proofs.lean#L405) · [statement](Statements.lean#L648) | exact |
| Lemma 4.16 | [`lem_4_16`](Proofs.lean#L433) · [statement](Statements.lean#L679) | exact<br>formal; fills in: general finite-arity induction from binary products to `Fin n`-indexed products (`preservesColimit_pi_of_componentwise` in `UlmerBialgebras/Sec4/Lemmas/SiftedSingle.lean`) |
| Corollary 4.17 | [`cor_4_17`](Proofs.lean#L444) · [statement](Statements.lean#L705) | exact |
| Corollary 4.18 | [`cor_4_18`](Proofs.lean#L458) · [statement](Statements.lean#L729) | exact<br>formal; fills in: explicit sifted replacement category $\bar{I}$, proof of siftedness, and colimit comparison (`preservesWidePushouts_and_regularEpis_pi` in `UlmerBialgebras/Sec4/Lemmas/RegEpiWidePushoutPi.lean`) |
| Theorem 4.19 | [`thm_4_19`](Proofs.lean#L473) · [statement](Statements.lean#L756) | exact |
| Example 4.20 | [`ex_4_20_1_coeq`](ProofsHopf.lean#L48) · [statement](StatementsHopf.lean#L42)<br>[`ex_4_20_1_eq`](ProofsHopf.lean#L59) · [statement](StatementsHopf.lean#L77)<br>[`ex_4_20_2_pushout`](ProofsHopf.lean#L72) · [statement](StatementsHopf.lean#L110)<br>[`ex_4_20_2_pullback`](ProofsHopf.lean#L101) · [statement](StatementsHopf.lean#L150)<br>[`ex_4_20_3`](ProofsHopf.lean#L132) · [statement](StatementsHopf.lean#L193)<br>[`ex_4_20_3_small`](ProofsHopf.lean#L143) · [statement](StatementsHopf.lean#L223)<br>[`ex_4_20_2_vect`](ProofsEx420.lean#L41) · [statement](StatementsEx420.lean#L43)<br>[`ex_4_20_general`](ProofsEx420.lean#L70) · [statement](StatementsEx420.lean#L77)<br>[`ex_4_20_general_2`](ProofsEx420.lean#L121) · [statement](StatementsEx420.lean#L136) | stronger, different |
| Corollary 4.21 | [`cor_4_21`](Proofs.lean#L498) · [statement](Statements.lean#L794) | exact |

## The files

| File | Contents |
|---|---|
| [`Statements.lean`](Statements.lean) | Section 4: lifting limits and colimits (statements) |
| [`StatementsEx420.lean`](StatementsEx420.lean) | Example 4.20: the case of `Vect_k`, and the closing remark (statements) |
| [`StatementsHopf.lean`](StatementsHopf.lean) | Example 4.20: limits and colimits of Hopf monoids (statements) |
| [`StatementsRelativelyAlgebraic.lean`](StatementsRelativelyAlgebraic.lean) | The paragraph after Corollary 4.11: relatively (co)algebraic data and theories (statements) |
| [`Defs.lean`](Defs.lean) | Section 4: supplementary definitions |
| [`DefsEx420.lean`](DefsEx420.lean) | The forgetful functor `Hopf_k ⥤ Vect_k`, and the hypotheses of the closing remark of Example 4.20 |
| [`DefsExt.lean`](DefsExt.lean) | Categories of extensions: definitions for Remark 4.5 and Lemma 4.6 |
| [`DefsRelativelyAlgebraic.lean`](DefsRelativelyAlgebraic.lean) | Relatively algebraic bialgebraic data |
| [`Proofs.lean`](Proofs.lean) | Section 4: lifting limits and colimits (proofs) |
| [`ProofsEx420.lean`](ProofsEx420.lean) | Example 4.20: the case of `Vect_k`, and the closing remark (proofs) |
| [`ProofsHopf.lean`](ProofsHopf.lean) | Example 4.20: limits and colimits of Hopf monoids (proofs) |
| [`ProofsRelativelyAlgebraic.lean`](ProofsRelativelyAlgebraic.lean) | The paragraph after Corollary 4.11: relatively (co)algebraic data and theories (proofs) |

## The folders

- [`Kan/`](Kan/): Kan extensions and their lifting along PIE limits (Theorem 4.7), sifted colimits (Lemma 4.16, Corollary 4.17).
- [`Lemmas/`](Lemmas/): Lemmas for the proofs of Section 4 (some of them are used in `UlmerBialgebras/Implicit/`, `UlmerBialgebras/Sec5/`, `UlmerBialgebras/Sec6/` and `UlmerBialgebras/Sec7/` too).

<details><summary><code>Kan/</code>: the files</summary>

| File | Contents |
|---|---|
| [`CatModelLimits.lean`](Kan/CatModelLimits.lean) | Limits and colimits in the category of bialgebras of a model in `CAT` |
| [`CoKan.lean`](Kan/CoKan.lean) | Kan extensions in `K^co` |
| [`CoKanBicat.lean`](Kan/CoKanBicat.lean) | Kan extensions and PIE limits in the 2-cell dual of any bicategory |
| [`ColimKan.lean`](Kan/ColimKan.lean) | Colimits as left Kan extensions along `I → 1` |
| [`ColimKanCreates.lean`](Kan/ColimKanCreates.lean) | Strict creation of left Kan extensions along `I → 1` and Mathlib's creation of colimits |
| [`CosiftedModel.lean`](Kan/CosiftedModel.lean) | The dual of Corollary 4.17 |
| [`CosiftedPi.lean`](Kan/CosiftedPi.lean) | The dual of Lemma 4.16: cosifted limits are preserved componentwise |
| [`Kan.lean`](Kan/Kan.lean) | Internal limits: Kan extensions and their lifting along PIE limits |
| [`KanBialgebra.lean`](Kan/KanBialgebra.lean) | Creation of Kan extensions by bialgebraic objects |
| [`KanComp.lean`](Kan/KanComp.lean) | Transport, composition and products of Kan-extension conditions |
| [`KanEquifier.lean`](Kan/KanEquifier.lean) | Theorem 4.7 (3): lifting Kan extensions along an equifier |
| [`KanId.lean`](Kan/KanId.lean) | Kan extensions along an identity in `CAT` |
| [`KanInserter.lean`](Kan/KanInserter.lean) | Theorem 4.7 (2): lifting Kan extensions along an inserter |
| [`KanInverse.lean`](Kan/KanInverse.lean) | Strict creation along a 1-cell with a strict inverse |
| [`KanModel.lean`](Kan/KanModel.lean) | Supports and Kan creation for theory objects |
| [`KanProduct.lean`](Kan/KanProduct.lean) | Theorem 4.7 (1): Kan extensions and products |
| [`LiftLimits.lean`](Kan/LiftLimits.lean) | Creation of limits along the 1-categorical PIE limits |
| [`LimKan.lean`](Kan/LimKan.lean) | Limits as right Kan extensions along `I → 1` |
| [`RegMonoWidePullback.lean`](Kan/RegMonoWidePullback.lean) | Regular-mono wide-pullback interfaces |
| [`Sifted.lean`](Kan/Sifted.lean) | Lemma 4.16: sifted colimits are preserved componentwise |
| [`SiftedModel.lean`](Kan/SiftedModel.lean) | Corollary 4.17 |
| [`SiftedPi.lean`](Kan/SiftedPi.lean) | Lemma 4.16: the `n`-ary case |

</details>

<details><summary><code>Lemmas/</code>: the files</summary>

| File | Contents |
|---|---|
| [`ConcreteInserters.lean`](Lemmas/ConcreteInserters.lean) | Slices, commas and Eilenberg–Moore categories as PIE limits in `CAT` |
| [`Ex420WidePullback.lean`](Lemmas/Ex420WidePullback.lean) | Example 4.20 (2): joint pullbacks from the conditions of the closing remark |
| [`Ex420WidePushout.lean`](Lemmas/Ex420WidePushout.lean) | Example 4.20 (2): wide pushouts from the conditions of the closing remark |
| [`ExtensionCategories.lean`](Lemmas/ExtensionCategories.lean) | Categories of extensions over products, inserters and equifiers |
| [`FieldAccessibility.lean`](Lemmas/FieldAccessibility.lean) | Accessibility of the field category |
| [`FieldUnitsCreation.lean`](Lemmas/FieldUnitsCreation.lean) | The creation clauses of Corollary 4.21 |
| [`HopfModelLimits.lean`](Lemmas/HopfModelLimits.lean) | Preservation properties of the Hopf model |
| [`ModelKanRoute.lean`](Lemmas/ModelKanRoute.lean) | Transporting bialgebraic Kan creation to theory objects |
| [`MonadEquifier.lean`](Lemmas/MonadEquifier.lean) | Algebras over a monad as an equifier over an inserter (for Corollary 4.13) |
| [`OpTranslateWide.lean`](Lemmas/OpTranslateWide.lean) | Opposite translations for regular wide diagrams |
| [`ProductQuotient.lean`](Lemmas/ProductQuotient.lean) | Quotient initiality in products (Theorem 4.7 (1)) |
| [`RegEpiWidePushout.lean`](Lemmas/RegEpiWidePushout.lean) | Wide pushouts of regular epimorphisms |
| [`RegEpiWidePushoutModel.lean`](Lemmas/RegEpiWidePushoutModel.lean) | Theorem 4.19: lifting wide pushouts to categorical models |
| [`RegEpiWidePushoutPi.lean`](Lemmas/RegEpiWidePushoutPi.lean) | Componentwise preservation of wide pushouts in a finite product |
| [`RegMonoCoreflexive.lean`](Lemmas/RegMonoCoreflexive.lean) | Coreflexive presentations from cokernel pairs |
| [`RegMonoWidePullbackModel.lean`](Lemmas/RegMonoWidePullbackModel.lean) | The dual of Theorem 4.19: lifting wide pullbacks to categorical models |
| [`RegMonoWidePullbackPi.lean`](Lemmas/RegMonoWidePullbackPi.lean) | Regular-mono preservation in finite products, by opposite-category duality |
| [`SiftedSingle.lean`](Lemmas/SiftedSingle.lean) | Preservation of one sifted colimit |
| [`Thm4_7Steps.lean`](Lemmas/Thm4_7Steps.lean) | Theorem 4.7: a lemma for the proof |
| [`WidePushoutSifted.lean`](Lemmas/WidePushoutSifted.lean) | Wide pushouts of regular epimorphisms from sifted colimits |

</details>
