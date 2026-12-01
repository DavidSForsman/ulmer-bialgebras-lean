# Paper ↔ Lean map

One row for each numbered result of D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*,
section by section, with its place in Lean. The numbering is that of `paper/`.
[`docs/PAPER_LINKS.md`](PAPER_LINKS.md) links every Lean declaration.

## How to read a row

- **Lean:** the result's Lean theorems, each linked to its proof in
  `UlmerBialgebras/SecN/Proofs*.lean`; *statement* links to the statement that the proof is
  checked against, in `UlmerBialgebras/SecN/Statements*.lean`, which ends with `sorry` (Lean's
  placeholder for an omitted proof). A dash: the result is a definition, with nothing to prove.
- **Main declarations:** where to start reading: library declarations of the proof, and related
  ones; not a complete list. For a definition, where it is defined.
- **Fidelity:** the Lean statement against the paper's.
  - *exact:* the same, possibly in another form.
  - *stronger:* it implies the paper's, for example by assuming less.
  - *weaker:* the paper's implies it.
  - *different:* neither stronger nor weaker: a related statement, for example creation up to
    isomorphism where the paper has strict creation.
  - *scope:* part of the result is left out.

  Size is not a fidelity word. The paper does not handle sizes, so a statement whose only
  difference from the paper is size (independent universes, signatures or products of any size,
  comparisons after `Cardinal.lift`) is *exact*.

  [`docs/CHALLENGE.md`](CHALLENGE.md#how-the-statements-compare-with-the-paper) explains each
  difference, and [`docs/STATE.yml`](STATE.yml) records it; there, a `size:` line among the
  deviations is a note on sizes, not a difference.
- **Status:**
  - *formal:* every checked theorem of the row is proved with Lean's three standard axioms only.
  - *definition:* formalized as definitions, with no statement to check.

  A remark in parentheses or after a semicolon adds context. *partial*: part of the result is not
  formalized. *fills in*: a step the paper leaves to the reader, written out in Lean; the section
  [*Steps left implicit in the paper*](#steps-left-implicit-in-the-paper) lists these steps, each
  with its declarations.

## How the rows are checked

- Lean's Comparator: each proof proves exactly its statement, and uses only the axioms `propext`,
  `Quot.sound` and `Classical.choice`.
- `scripts/check_compiled_types.lean`: the type of each proof is definitionally equal to that of
  its statement, with the same binders (the Comparator checks that the two are the same).
- `scripts/check_axioms.py`: each proof uses only `propext`, `Quot.sound` and `Classical.choice`.
- `comparator.json` lists the 124 checked statements of the paper; each appears below.
  `UlmerBialgebras/Extras/comparator.json` lists the one beyond the paper (the section
  [*The result beyond the paper*](#the-result-beyond-the-paper)).

From v1.2.0 on, the names of checked statements do not change; other declaration names and file
paths may. [`v1.2.0-names.tsv`](v1.2.0-names.tsv) lists the declarations of v1.1.0 that v1.2.0
renames or removes.

## Known issues in the statements

`issue: true` in [`docs/STATE.yml`](STATE.yml) marks an entry whose deviation from the paper is a
known issue, not a remark. These entries have it, each with its deviations (a size note is left
out: size is no difference from the paper):

- 3.4 — Σ_A is defined for any bicategory A (the paper: a small 2-category); it needs no chosen products
- 3.17 — stronger: rem_3_17_em takes the monad data (t, m, e) without the monad laws, which it does not need; the paper's case, a monad in Mathlib's sense ([MonObj t]), is rem_3_17_em applied to the multiplication and unit of `[MonObj t]`
- 3.20:
  - (2): assumes only a braided monoidal category (the paper: symmetric); (1), (3): exact, as the paper
  - scope: the remark of (4) that T_Lax generalizes lax limits of strict 2-functors to the cartesian setting is not formalized; ex_3_20_4_algebraic states that T_Lax is algebraic, which holds by construction, as in the paper
- 4.20:
  - stronger: each statement assumes only the part of the paper's hypotheses it needs (braided, not symmetric; no completeness or cocompleteness; closedness only where ⊗ must preserve colimits) (docs/CHALLENGE.md, *Stronger than the paper*)
  - different: ex_4_20_3_small gives creation in Mathlib's sense, up to isomorphism, for filtered shapes of other sizes (the author)
- 5.9:
  - stronger: the creation clause of modelCat_strictlyCreates bounds only the objects of the sifted shape I, with hom-sets of any size; the paper's countable shapes also bound the morphisms
  - different: creation in Mathlib's sense, up to isomorphism (the author) (cor_5_9_small)
- 6.11 — reading: "commutative regular ring" as von Neumann regular (`IsVonNeumannRegularRing`); the author: a regular ring is a von Neumann regular ring

## 2. 2-Categorical Preliminaries and PIE Limits

| Result | Title | Lean | Main declarations | Fidelity | Status |
| --- | --- | --- | --- | --- | --- |
| Definition 2.1 | PIE Limits in a 2-Category | — | [`Foundations/CategoryTheory/Bicategory/PIE.lean`](../Foundations/CategoryTheory/Bicategory/PIE.lean) | exact | definition |
| Remark 2.2 | PIE Limits in CAT | [`rem_2_2_prod`](../UlmerBialgebras/Sec2/Proofs.lean#L58) ([statement](../UlmerBialgebras/Sec2/Statements.lean#L61)), [`rem_2_2_ins`](../UlmerBialgebras/Sec2/Proofs.lean#L69) ([statement](../UlmerBialgebras/Sec2/Statements.lean#L80)), [`rem_2_2_equif`](../UlmerBialgebras/Sec2/Proofs.lean#L78) ([statement](../UlmerBialgebras/Sec2/Statements.lean#L113)) | [`exists_product_cat_eq_pi`](../UlmerBialgebras/Sec3/Models/CatPIE.lean#L88) | exact | formal |
| Example 2.3 |  | [`ex_2_3_1`](../UlmerBialgebras/Sec2/Proofs.lean#L48) ([statement](../UlmerBialgebras/Sec2/Statements.lean#L38)), [`ex_2_3_2_prod`](../UlmerBialgebras/Sec2/Proofs.lean#L87) ([statement](../UlmerBialgebras/Sec2/Statements.lean#L141)), [`ex_2_3_2_prod_lift`](../UlmerBialgebras/Sec2/Proofs.lean#L95) ([statement](../UlmerBialgebras/Sec2/Statements.lean#L167)), [`ex_2_3_2_ins`](../UlmerBialgebras/Sec2/Proofs.lean#L108) ([statement](../UlmerBialgebras/Sec2/Statements.lean#L195)), [`ex_2_3_2_equif`](../UlmerBialgebras/Sec2/Proofs.lean#L121) ([statement](../UlmerBialgebras/Sec2/Statements.lean#L225)) | `isAccessibleCategory`, `Pi.isAccessible_eval`, `Pi.isAccessible_pi'`, `Inserter.isAccessible_proj`, `Equifier.isAccessible_proj` | stronger, scope | formal (partial: ordinary ACC only; Lack–Tendas V-ACC omitted) |

## 3. Bialgebras

| Result | Title | Lean | Main declarations | Fidelity | Status |
| --- | --- | --- | --- | --- | --- |
| Definition 3.1 | Bialgebraic Data and Their Bialgebras | — | `BialgDatum`, `BialgDatum.uB` ([`UlmerBialgebras/Sec3/Defs.lean`](../UlmerBialgebras/Sec3/Defs.lean)) | exact | definition |
| Remark 3.2 |  | [`rem_3_2_adj`](../UlmerBialgebras/Sec3/Proofs.lean#L59) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L53)), [`rem_3_2_rel`](../UlmerBialgebras/Sec3/Proofs.lean#L82) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L95)) | `Rem32.comparison_iso_and_isoOver_transposed`, [`comparisonInv`](../UlmerBialgebras/Sec3/Lemmas/TransposedDatum.lean#L221), [`equifOfTransposed`](../UlmerBialgebras/Sec3/Lemmas/TransposedDatum.lean#L296), [`isoOver_transposed`](../UlmerBialgebras/Sec3/Lemmas/TransposedDatum.lean#L330) | exact | formal |
| Definition 3.3 | The 2-Signature Sigma | — | [`UlmerBialgebras/Sec3/Examples/SignatureEx.lean`](../UlmerBialgebras/Sec3/Examples/SignatureEx.lean), [`UlmerBialgebras/Sec3/Syntax/Syntax.lean`](../UlmerBialgebras/Sec3/Syntax/Syntax.lean) | exact | definition |
| Example 3.4 |  | — | [`UlmerBialgebras/Sec3/DefsPsFun.lean`](../UlmerBialgebras/Sec3/DefsPsFun.lean) | stronger | definition |
| Definition 3.5 | The 1-Signature sigma | — | [`UlmerBialgebras/Sec3/Syntax/Syntax.lean`](../UlmerBialgebras/Sec3/Syntax/Syntax.lean) | exact | definition |
| Definition 3.6 | The Term Graph | — | [`UlmerBialgebras/Sec3/Syntax/Syntax.lean`](../UlmerBialgebras/Sec3/Syntax/Syntax.lean) | exact | definition |
| Definition 3.7 | Arity, Coarity, and Bialgebraic Theories | — | [`UlmerBialgebras/Sec3/Syntax/Syntax.lean`](../UlmerBialgebras/Sec3/Syntax/Syntax.lean) | exact | definition |
| Definition 3.8 | Sigma-Models | — | [`UlmerBialgebras/Sec3/Models/CoModel.lean`](../UlmerBialgebras/Sec3/Models/CoModel.lean), [`UlmerBialgebras/Sec3/Models/Semantics.lean`](../UlmerBialgebras/Sec3/Models/Semantics.lean) | exact | definition |
| Example 3.9 |  | — | [`UlmerBialgebras/Sec3/DefsPsFun.lean`](../UlmerBialgebras/Sec3/DefsPsFun.lean) | stronger | definition |
| Definition 3.10 | Lax, Oplax, and Strong Morphisms | — | [`UlmerBialgebras/Sec3/Models/Lax.lean`](../UlmerBialgebras/Sec3/Models/Lax.lean), [`UlmerBialgebras/Sec3/Models/Oplax.lean`](../UlmerBialgebras/Sec3/Models/Oplax.lean) | exact | definition |
| Proposition 3.11 |  | [`prop_3_11_lax`](../UlmerBialgebras/Sec3/Proofs.lean#L103) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L124)), [`prop_3_11_strong`](../UlmerBialgebras/Sec3/Proofs.lean#L132) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L196)), [`prop_3_11_oplax`](../UlmerBialgebras/Sec3/Proofs.lean#L108) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L143)) | [`comp_str_isIso`](../UlmerBialgebras/Sec3/Models/LaxComp.lean#L103) | exact | formal |
| Example 3.12 |  | [`ex_3_12_lax_bicat`](../UlmerBialgebras/Sec3/ProofsExBicat.lean#L52) ([statement](../UlmerBialgebras/Sec3/StatementsExBicat.lean#L51)), [`ex_3_12_oplax_bicat`](../UlmerBialgebras/Sec3/ProofsExBicat.lean#L71) ([statement](../UlmerBialgebras/Sec3/StatementsExBicat.lean#L102)) | `PsFun.laxEquiv`, `PsFun.laxModifEquiv`, `PsFun.laxIsIso_iff`, `PsFun.laxIsStrict_iff`, `PsFun.oplaxEquiv` | stronger | formal; fills in: explicit modification 2-cell coherence and round-trip equivalences (`PsFun.laxEquiv`, `PsFun.laxModifEquiv` in `UlmerBialgebras/Sec3/Lemmas/PsFunModel.lean`) |
| Definition 3.13 | The Object of Operations M^sigma | — | [`UlmerBialgebras/Sec3/Models/Bialgebra.lean`](../UlmerBialgebras/Sec3/Models/Bialgebra.lean), [`UlmerBialgebras/Sec3/Examples/FieldCalc.lean`](../UlmerBialgebras/Sec3/Examples/FieldCalc.lean) | exact | definition |
| Definition 3.14 | Path Evaluation and the Object of Bialgebras M^T | — | [`UlmerBialgebras/Sec3/Models/Bialgebra.lean`](../UlmerBialgebras/Sec3/Models/Bialgebra.lean), [`UlmerBialgebras/Sec3/Models/CoBialgebra.lean`](../UlmerBialgebras/Sec3/Models/CoBialgebra.lean) | exact | definition |
| Proposition 3.15 |  | [`prop_3_15`](../UlmerBialgebras/Sec3/Proofs.lean#L113) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L161)) | [`thyEquif`](../UlmerBialgebras/Sec3/Models/Bialgebra.lean#L483) | exact | formal |
| Definition 3.16 |  | — | [`UlmerBialgebras/Sec4/Kan/KanModel.lean`](../UlmerBialgebras/Sec4/Kan/KanModel.lean) (also [`UlmerBialgebras/Sec6/Factorization/RepModel.lean`](../UlmerBialgebras/Sec6/Factorization/RepModel.lean), [`UlmerBialgebras/Sec6/Factorization/RepTerm.lean`](../UlmerBialgebras/Sec6/Factorization/RepTerm.lean)) | exact | definition |
| Remark 3.17 |  | [`rem_3_17_unique`](../UlmerBialgebras/Sec3/ProofsMonadAlgObject.lean#L44) ([statement](../UlmerBialgebras/Sec3/StatementsMonadAlgObject.lean#L52)) (uniqueness, Yoneda), [`rem_3_17_exists`](../UlmerBialgebras/Sec3/ProofsMonadAlgObject.lean#L81) ([statement](../UlmerBialgebras/Sec3/StatementsMonadAlgObject.lean#L81)) (`M^T` from given limits represents `K(-, M)^T`), [`rem_3_17_em`](../UlmerBialgebras/Sec3/ProofsMonadAlgObject.lean#L103) ([statement](../UlmerBialgebras/Sec3/StatementsMonadAlgObject.lean#L116)) (the Eilenberg–Moore example, as an iff) | `IsThyRep`, `Model.thyObjOf`, `Model.canonAlg`, `Model.algComparison`, `Model.homThyMap`, `MndK.model`, `MndK.IsAlg`, `MndK.emAlg` | stronger | formal; isomorphism of categories as bijective on objects, full and faithful; uniqueness on objects; fills in: strict 2-Yoneda uniqueness and Eilenberg–Moore iff (`rem_3_17_unique`, `rem_3_17_em` in `UlmerBialgebras/Sec3/ProofsMonadAlgObject.lean`) |
| Lemma 3.18 |  | [`lem_3_18_1`](../UlmerBialgebras/Sec3/Proofs.lean#L143) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L217)), [`lem_3_18_2`](../UlmerBialgebras/Sec3/Proofs.lean#L155) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L252)) | [`interp_subst`](../UlmerBialgebras/Sec3/Models/Semantics.lean#L101), [`eta_subst`](../UlmerBialgebras/Sec3/Models/Lax.lean#L112) | stronger | formal |
| Examples 3.19 | Examples of 2-Signatures | — | [`UlmerBialgebras/Sec5/DefsCart.lean`](../UlmerBialgebras/Sec5/DefsCart.lean), [`UlmerBialgebras/Sec3/Examples/SignatureEx.lean`](../UlmerBialgebras/Sec3/Examples/SignatureEx.lean) | exact | definition (`Σ_Cart`, `Σ_Mon`, `Σ_SMon`, `Σ_Adj`, `Σ_Mnd`, `Σ_Distr`) |
| Examples 3.20 |  | [`ex_3_20_1`](../UlmerBialgebras/Sec3/Proofs.lean#L279) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L526)), [`ex_3_20_1_magma`](../UlmerBialgebras/Sec3/Proofs.lean#L299) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L563)), [`ex_3_20_1_iff`](../UlmerBialgebras/Sec3/Proofs.lean#L316) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L595)), [`ex_3_20_3`](../UlmerBialgebras/Sec3/Proofs.lean#L337) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L629)), [`ex_3_20_2`](../UlmerBialgebras/Sec3/ProofsTheories.lean#L50) ([statement](../UlmerBialgebras/Sec3/StatementsTheories.lean#L49)), [`ex_3_20_4_algebraic`](../UlmerBialgebras/Sec3/ProofsTheories.lean#L69) ([statement](../UlmerBialgebras/Sec3/StatementsTheories.lean#L84)), [`ex_3_20_4_mnd`](../UlmerBialgebras/Sec3/ProofsTheories.lean#L78) ([statement](../UlmerBialgebras/Sec3/StatementsTheories.lean#L116)), [`ex_3_20_4_mon`](../UlmerBialgebras/Sec3/ProofsTheories.lean#L98) ([statement](../UlmerBialgebras/Sec3/StatementsTheories.lean#L151)), [`ex_3_20_4_smon`](../UlmerBialgebras/Sec3/ProofsTheories.lean#L118) ([statement](../UlmerBialgebras/Sec3/StatementsTheories.lean#L187)) | `comparison_comp_inverseFunctor`, `inverseFunctor_comp_comparison`, [`sigObj_bijective`](../UlmerBialgebras/Sec3/Lemmas/MonModelCalc.lean#L190), [`hom_base_injective`](../UlmerBialgebras/Sec3/Lemmas/MonModelCalc.lean#L228) | stronger, scope | formal (partial: the lax-limit remark of (4) is left out); fills in: explicit round-trip functor calculations for monoids and the lax-limit theories, and the equivalence for fields (`mem_thy_iff`, `comparison_comp_inverseFunctor` in `UlmerBialgebras/Sec3/Lemmas/MonModelCalc.lean` and `UlmerBialgebras/Sec3/Lemmas/LaxLimitEquiv.lean`; `FieldEx.mem_thy_iff` in `UlmerBialgebras/Sec3/Examples/FieldCalc.lean`, `FieldEx.nonempty_thyObj_equiv_fieldCat` in `UlmerBialgebras/Sec3/Examples/FieldEquiv.lean`) |
| Lemma 3.21 |  | [`lem_3_21_1`](../UlmerBialgebras/Sec3/Proofs.lean#L173) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L296)), [`lem_3_21_2`](../UlmerBialgebras/Sec3/Proofs.lean#L186) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L331)) | `sigMor`, [`sigMor_u`](../UlmerBialgebras/Sec3/Models/Induced.lean#L138), [`sigIns`](../UlmerBialgebras/Sec3/Models/Bialgebra.lean#L287), [`theta_path`](../UlmerBialgebras/Sec3/Models/Induced.lean#L260) | exact | formal |
| Theorem 3.22 | Induced Functor of Algebras Theorem | [`thm_3_22`](../UlmerBialgebras/Sec3/Proofs.lean#L201) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L367)) | [`exists_unique_thyMor`](../UlmerBialgebras/Sec3/Models/Induced.lean#L273) | exact | formal |
| Corollary 3.23 |  | [`cor_3_23_1`](../UlmerBialgebras/Sec3/Proofs.lean#L215) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L408)), [`cor_3_23_2`](../UlmerBialgebras/Sec3/Proofs.lean#L229) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L437)), [`cor_3_23_3`](../UlmerBialgebras/Sec3/Proofs.lean#L246) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L466)) | [`exists_unique_thyMor_of_algebraic`](../UlmerBialgebras/Sec3/Models/Induced.lean#L317), [`exists_thyMor_of_co`](../UlmerBialgebras/Sec3/Models/CoInduced.lean#L227), [`exists_unique_thyMor_of_strong`](../UlmerBialgebras/Sec3/Models/Induced.lean#L328) | exact | formal |
| Corollary 3.24 |  | [`cor_3_24`](../UlmerBialgebras/Sec3/Proofs.lean#L262) ([statement](../UlmerBialgebras/Sec3/Statements.lean#L495)) |  | exact | formal |

## 4. Lifting Limits and Colimits

| Result | Title | Lean | Main declarations | Fidelity | Status |
| --- | --- | --- | --- | --- | --- |
| Definition 4.1 |  | — | [`UlmerBialgebras/Sec4/Kan/Kan.lean`](../UlmerBialgebras/Sec4/Kan/Kan.lean) | exact | definition |
| Definition 4.2 | Kan Extensions | — | [`UlmerBialgebras/Sec4/Kan/Kan.lean`](../UlmerBialgebras/Sec4/Kan/Kan.lean), [`UlmerBialgebras/Sec4/DefsExt.lean`](../UlmerBialgebras/Sec4/DefsExt.lean) | exact | definition |
| Definition 4.3 |  | — | [`UlmerBialgebras/Sec4/Kan/Kan.lean`](../UlmerBialgebras/Sec4/Kan/Kan.lean) | exact | definition ((1)–(4), for a functor and jointly, with the duals) |
| Definition 4.4 | Preservation and Strict Creation of Kan Extensions | — | [`UlmerBialgebras/Sec4/Kan/Kan.lean`](../UlmerBialgebras/Sec4/Kan/Kan.lean) | exact | definition (preserves, reflects, strictly creates, creates; left and right) |
| Remark 4.5 |  | [`rem_4_5`](../UlmerBialgebras/Sec4/Proofs.lean#L70) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L63)) | [`toUnder`](../UlmerBialgebras/Sec4/Lemmas/ExtensionCategories.lean#L81), [`toUnder_obj_bijective`](../UlmerBialgebras/Sec4/Lemmas/ExtensionCategories.lean#L109), [`exists_isInitial_of_equivalence_under`](../UlmerBialgebras/Sec4/Lemmas/ExtensionCategories.lean#L137) | stronger | formal |
| Lemma 4.6 |  | [`lem_4_6_1`](../UlmerBialgebras/Sec4/Proofs.lean#L83) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L92)), [`lem_4_6_2`](../UlmerBialgebras/Sec4/Proofs.lean#L95) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L122)), [`lem_4_6_3`](../UlmerBialgebras/Sec4/Proofs.lean#L107) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L161)) | [`existsUnique_leftExt`](../UlmerBialgebras/Sec4/Kan/KanProduct.lean#L89), [`kanFunctorLeft`](../UlmerBialgebras/Sec4/Kan/KanProduct.lean#L57), [`leftExtToIns_obj_bijective`](../UlmerBialgebras/Sec4/Lemmas/ExtensionCategories.lean#L248), [`leftExtToEquif_obj_bijective`](../UlmerBialgebras/Sec4/Lemmas/ExtensionCategories.lean#L328) | stronger | formal; fills in: product Kan extension construction and morphism-level extension category equivalences (`existsUnique_leftExt` in `UlmerBialgebras/Sec4/Kan/KanProduct.lean`, `leftExtToIns`, `leftExtToEquif` in `UlmerBialgebras/Sec4/DefsExt.lean`, their inverses in `UlmerBialgebras/Sec4/Lemmas/ExtensionCategories.lean`) |
| Theorem 4.7 | Lifting Kan Extensions Along PIE Limits | [`thm_4_7_1_preserves`](../UlmerBialgebras/Sec4/Proofs.lean#L119) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L192)), [`thm_4_7_1_creates`](../UlmerBialgebras/Sec4/Proofs.lean#L126) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L217)), [`thm_4_7_1_quotient`](../UlmerBialgebras/Sec4/Proofs.lean#L138) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L245)), [`thm_4_7_2_left`](../UlmerBialgebras/Sec4/Proofs.lean#L160) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L277)), [`thm_4_7_2_right`](../UlmerBialgebras/Sec4/Proofs.lean#L169) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L306)), [`thm_4_7_3_left`](../UlmerBialgebras/Sec4/Proofs.lean#L180) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L335)), [`thm_4_7_3_right`](../UlmerBialgebras/Sec4/Proofs.lean#L190) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L360)) | [`preserves_leftKan`](../UlmerBialgebras/Sec4/Kan/KanProduct.lean#L118), `preservesLeftKan_iff`, `product`, [`jointlyStrictlyCreates_leftKan`](../UlmerBialgebras/Sec4/Kan/KanProduct.lean#L208) | stronger | formal |
| Corollary 4.8 |  | [`cor_4_8_left`](../UlmerBialgebras/Sec4/Proofs.lean#L206) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L386)), [`cor_4_8_right`](../UlmerBialgebras/Sec4/Proofs.lean#L218) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L408)) | `Equifier`, [`PreservesLeftKan`](../UlmerBialgebras/Sec4/Kan/Kan.lean#L515), [`LeftExt`](../UlmerBialgebras/Sec4/Kan/Kan.lean#L348), [`QuotientInitial`](../UlmerBialgebras/Sec4/Kan/Kan.lean#L65) | exact | formal |
| Definition 4.9 | relatively algebraic and coalgebraic data | — | [`UlmerBialgebras/Sec4/DefsRelativelyAlgebraic.lean`](../UlmerBialgebras/Sec4/DefsRelativelyAlgebraic.lean) | exact | definition |
| Corollary 4.10 |  | [`cor_4_10`](../UlmerBialgebras/Sec4/Proofs.lean#L231) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L430)) | `Equifier`, [`LeftExt`](../UlmerBialgebras/Sec4/Kan/Kan.lean#L348), [`StrictlyCreatesLeftKan`](../UlmerBialgebras/Sec4/Kan/Kan.lean#L525), [`RightExt`](../UlmerBialgebras/Sec4/Kan/Kan.lean#L352) | exact | formal |
| Corollary 4.11 |  | [`cor_4_11_left`](../UlmerBialgebras/Sec4/Proofs.lean#L258) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L466)), [`cor_4_11_right`](../UlmerBialgebras/Sec4/Proofs.lean#L271) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L490)), [`after_4_11_creates`](../UlmerBialgebras/Sec4/Proofs.lean#L284) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L514)), [`after_4_11_theories`](../UlmerBialgebras/Sec4/ProofsRelativelyAlgebraic.lean#L63) ([statement](../UlmerBialgebras/Sec4/StatementsRelativelyAlgebraic.lean#L95)), [`after_4_11_algebraic_datum`](../UlmerBialgebras/Sec4/ProofsRelativelyAlgebraic.lean#L37) ([statement](../UlmerBialgebras/Sec4/StatementsRelativelyAlgebraic.lean#L38)), [`after_4_11_coalgebraic_datum`](../UlmerBialgebras/Sec4/ProofsRelativelyAlgebraic.lean#L45) ([statement](../UlmerBialgebras/Sec4/StatementsRelativelyAlgebraic.lean#L61)) | [`left_of_bialgebraic`](../UlmerBialgebras/Sec4/Lemmas/ModelKanRoute.lean#L70), [`transport_hom_property`](../UlmerBialgebras/Sec4/Lemmas/ModelKanRoute.lean#L39), [`LeftCreation`](../UlmerBialgebras/Sec4/Lemmas/ModelKanRoute.lean#L54), [`right_of_bialgebraic`](../UlmerBialgebras/Sec4/Lemmas/ModelKanRoute.lean#L85) | exact | formal (with the unnumbered paragraph after it: `after_4_11_*`); fills in: explicit coalgebraic dual and isomorphism-transport proofs (`right_of_bialgebraic`, `transport_hom_property` in `UlmerBialgebras/Sec4/Lemmas/ModelKanRoute.lean`) |
| Corollary 4.12 |  | [`cor_4_12`](../UlmerBialgebras/Sec4/Proofs.lean#L292) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L539)), [`cor_4_12_right`](../UlmerBialgebras/Sec4/Proofs.lean#L301) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L561)) | [`tm_preserves_leftKan`](../UlmerBialgebras/Sec4/Kan/KanModel.lean#L111), [`thy_strictlyCreates_leftKan_of_fn`](../UlmerBialgebras/Sec4/Kan/KanModel.lean#L214) | stronger | formal; fills in: variable/constant base cases in the term induction and explicit coalgebraic dual (`tm_preserves_leftKan`, `thy_strictlyCreates_rightKan_of_fn` in `UlmerBialgebras/Sec4/Kan/KanModel.lean`) |
| Corollary 4.13 |  | [`cor_4_13`](../UlmerBialgebras/Sec4/Proofs.lean#L317) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L589)) | [`monadDatum`](../UlmerBialgebras/Sec4/Lemmas/MonadEquifier.lean#L112), [`monadEquif`](../UlmerBialgebras/Sec4/Lemmas/MonadEquifier.lean#L125), [`toOne`](../UlmerBialgebras/Sec4/Kan/ColimKan.lean#L52), [`preservesRightKan_of_preservesLimitsOfShape`](../UlmerBialgebras/Sec4/Kan/LimKan.lean#L126) | exact | formal; fills in: componentwise-to-product preservation step for algebraic theory terms (`cor_4_13` in `UlmerBialgebras/Sec4/Proofs.lean`) |
| Corollary 4.14 |  | [`cor_4_14`](../UlmerBialgebras/Sec4/Proofs.lean#L375) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L620)) | `strictlyCreates_leftKan`, [`commaIns`](../UlmerBialgebras/Sec4/Lemmas/ConcreteInserters.lean#L175), [`toOne`](../UlmerBialgebras/Sec4/Kan/ColimKan.lean#L52), [`preservesLeftKan_comp`](../UlmerBialgebras/Sec4/Kan/KanComp.lean#L243) | exact | formal |
| Corollary 4.15 |  | [`cor_4_15`](../UlmerBialgebras/Sec4/Proofs.lean#L405) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L648)) | `strictlyCreates_leftKan`, [`overIns`](../UlmerBialgebras/Sec4/Lemmas/ConcreteInserters.lean#L46), [`toOne`](../UlmerBialgebras/Sec4/Kan/ColimKan.lean#L52), [`preservesLeftKan_of_preservesColimitsOfShape`](../UlmerBialgebras/Sec4/Kan/ColimKan.lean#L147) | exact | formal |
| Lemma 4.16 |  | [`lem_4_16`](../UlmerBialgebras/Sec4/Proofs.lean#L433) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L679)) | [`preservesColimit_pi_of_componentwise`](../UlmerBialgebras/Sec4/Lemmas/SiftedSingle.lean#L103) | exact | formal; fills in: general finite-arity induction from binary products to `Fin n`-indexed products (`preservesColimit_pi_of_componentwise` in `UlmerBialgebras/Sec4/Lemmas/SiftedSingle.lean`) |
| Corollary 4.17 |  | [`cor_4_17`](../UlmerBialgebras/Sec4/Proofs.lean#L444) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L705)) | [`thy_strictlyCreates_colimits`](../UlmerBialgebras/Sec4/Kan/SiftedModel.lean#L76) | exact | formal |
| Corollary 4.18 |  | [`cor_4_18`](../UlmerBialgebras/Sec4/Proofs.lean#L458) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L729)) | [`preservesWidePushouts_and_regularEpis_pi`](../UlmerBialgebras/Sec4/Lemmas/RegEpiWidePushoutPi.lean#L199) | exact | formal; fills in: explicit sifted replacement category $\bar{I}$, proof of siftedness, and colimit comparison (`preservesWidePushouts_and_regularEpis_pi` in `UlmerBialgebras/Sec4/Lemmas/RegEpiWidePushoutPi.lean`) |
| Theorem 4.19 |  | [`thm_4_19`](../UlmerBialgebras/Sec4/Proofs.lean#L473) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L756)) | [`thy_strictlyCreates_widePushouts`](../UlmerBialgebras/Sec4/Lemmas/RegEpiWidePushoutModel.lean#L119) | exact | formal |
| Example 4.20 |  | [`ex_4_20_1_coeq`](../UlmerBialgebras/Sec4/ProofsHopf.lean#L48) ([statement](../UlmerBialgebras/Sec4/StatementsHopf.lean#L42)), [`ex_4_20_1_eq`](../UlmerBialgebras/Sec4/ProofsHopf.lean#L59) ([statement](../UlmerBialgebras/Sec4/StatementsHopf.lean#L77)), [`ex_4_20_2_pushout`](../UlmerBialgebras/Sec4/ProofsHopf.lean#L72) ([statement](../UlmerBialgebras/Sec4/StatementsHopf.lean#L110)), [`ex_4_20_2_pullback`](../UlmerBialgebras/Sec4/ProofsHopf.lean#L101) ([statement](../UlmerBialgebras/Sec4/StatementsHopf.lean#L150)), [`ex_4_20_3`](../UlmerBialgebras/Sec4/ProofsHopf.lean#L132) ([statement](../UlmerBialgebras/Sec4/StatementsHopf.lean#L193)), [`ex_4_20_3_small`](../UlmerBialgebras/Sec4/ProofsHopf.lean#L143) ([statement](../UlmerBialgebras/Sec4/StatementsHopf.lean#L223)), [`ex_4_20_2_vect`](../UlmerBialgebras/Sec4/ProofsEx420.lean#L41) ([statement](../UlmerBialgebras/Sec4/StatementsEx420.lean#L43)), [`ex_4_20_general`](../UlmerBialgebras/Sec4/ProofsEx420.lean#L70) ([statement](../UlmerBialgebras/Sec4/StatementsEx420.lean#L77)), [`ex_4_20_general_2`](../UlmerBialgebras/Sec4/ProofsEx420.lean#L121) ([statement](../UlmerBialgebras/Sec4/StatementsEx420.lean#L136)) | [`colimitsComponentwise`](../UlmerBialgebras/Sec4/Lemmas/HopfModelLimits.lean#L53), [`limitsComponentwise`](../UlmerBialgebras/Sec4/Lemmas/HopfModelLimits.lean#L77), [`nonempty_createsColimitsOfShape_of_strictlyCreatesLeftKan`](../UlmerBialgebras/Sec4/Kan/ColimKanCreates.lean#L90), [`thy_strictlyCreates_widePushouts_of_regularEpi`](../UlmerBialgebras/Sec4/Lemmas/Ex420WidePushout.lean#L102), [`thy_strictlyCreates_widePullbacks_of_regularMono`](../UlmerBialgebras/Sec4/Lemmas/Ex420WidePullback.lean#L77), [`preservesWidePushoutsOfRegEpis_of_kernelPairs`](../UlmerBialgebras/Sec4/Lemmas/WidePushoutSifted.lean#L33) | stronger, different | formal |
| Corollary 4.21 |  | [`cor_4_21`](../UlmerBialgebras/Sec4/Proofs.lean#L498) ([statement](../UlmerBialgebras/Sec4/Statements.lean#L794)) | [`fieldCat_isAccessibleCategory`](../UlmerBialgebras/Sec4/Lemmas/FieldAccessibility.lean#L154), [`fieldUnits_createsConnectedLimits_and_siftedColimits`](../UlmerBialgebras/Sec4/Lemmas/FieldUnitsCreation.lean#L157) | exact | formal |

## 5. Detection of Colimits and Monadicity

| Result | Title | Lean | Main declarations | Fidelity | Status |
| --- | --- | --- | --- | --- | --- |
| Definition 5.1 |  | — | `IsMonadic2`, `IsComonadic2` ([`UlmerBialgebras/Sec5/Defs.lean`](../UlmerBialgebras/Sec5/Defs.lean)) | exact | definition |
| Lemma 5.2 |  | [`lem_5_2`](../UlmerBialgebras/Sec5/Proofs.lean#L106) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L59)) | [`postcomp`](../UlmerBialgebras/Sec2/Basic/HomCat.lean#L66), [`postcompAdj`](../UlmerBialgebras/Sec7/Density/AAdjointRep.lean#L114) | stronger | formal |
| Corollary 5.3 |  | [`cor_5_3`](../UlmerBialgebras/Sec5/Proofs.lean#L123) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L83)), [`cor_5_3_bialg`](../UlmerBialgebras/Sec5/Proofs.lean#L186) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L120)) | `subst`, [`postcomp`](../UlmerBialgebras/Sec2/Basic/HomCat.lean#L66), [`postcompCompIso`](../UlmerBialgebras/Sec6/Factorization/RepGlue.lean#L73), `Equifier` | stronger | formal |
| Definition 5.4 |  | — | `HasChainColimitsUpTo` ([`UlmerBialgebras/Sec5/Defs.lean`](../UlmerBialgebras/Sec5/Defs.lean)) | exact | definition |
| Theorem 5.5 |  | [`thm_5_5_1`](../UlmerBialgebras/Sec5/Proofs.lean#L213) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L163)), [`thm_5_5_2`](../UlmerBialgebras/Sec5/Proofs.lean#L222) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L191)) | [`monadicRightAdjointForget`](../UlmerBialgebras/Sec5/Monadicity/BigMonadicity.lean#L154), [`hasChainColimitsLE_of_upTo`](../UlmerBialgebras/Sec5/Lemmas/ChainCofinality.lean#L40), [`monadicRightAdjointForgetOfJointEpi`](../UlmerBialgebras/Sec5/Lemmas/EquifJointEpi.lean#L166) | exact | formal; fills in: transfinite free-algebra iteration and Beck reflexive-coequalizer verification (`monadicRightAdjointForget` in `UlmerBialgebras/Sec5/Monadicity/BigMonadicity.lean`, `monadicRightAdjointForgetOfJointEpi` in `UlmerBialgebras/Sec5/Lemmas/EquifJointEpi.lean`) |
| Lemma 5.6 |  | [`lem_5_6`](../UlmerBialgebras/Sec5/Proofs.lean#L237) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L228)), [`lem_5_6_iso`](../UlmerBialgebras/Sec5/Proofs.lean#L254) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L273)) | [`isRightAdjoint_push_and_exists_initial_leftExt`](../UlmerBialgebras/Sec5/Lemmas/InsKanAbstract.lean#L255), [`exists_leftExt_iso_algebra_pushoutStep`](../UlmerBialgebras/Sec5/Lemmas/InsKanIso.lean#L91) | stronger | formal; fills in: lifting of the pushout 2-cell to the inserter and fiber initiality (`isRightAdjoint_push_and_exists_initial_leftExt` in `UlmerBialgebras/Sec5/Lemmas/InsKanAbstract.lean`) |
| Theorem 5.7 |  | [`thm_5_7`](../UlmerBialgebras/Sec5/ProofsViaSec7.lean#L36) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L327)) | `ColimitsOfAlgebras.hasColimitsOfSizeLE_and_leftKan_of_relLeftAdjoint`, `ConcreteBialg.concreteMonadic` | exact | formal |
| Corollary 5.8 |  | [`cor_5_8`](../UlmerBialgebras/Sec5/Proofs.lean#L282) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L377)) | [`hasLeftKanExtension_of_thyForget`](../UlmerBialgebras/Sec5/Lemmas/ModelDatumMonadicity.lean#L185) | exact | formal; fills in: structural induction on terms showing $M(t)$ preserves $\gamma$-chain colimits and admits relative left adjoints (`hasLeftKanExtension_of_thyForget` in `UlmerBialgebras/Sec5/Lemmas/ModelDatumMonadicity.lean`) |
| Corollary 5.9 |  | [`modelCat_monadic`](../UlmerBialgebras/Sec5/ProofsUniversalAlgebra.lean#L47) ([statement](../UlmerBialgebras/Sec5/StatementsUniversalAlgebra.lean#L35)), [`modelCat_strictlyCreates`](../UlmerBialgebras/Sec5/ProofsUniversalAlgebra.lean#L69) ([statement](../UlmerBialgebras/Sec5/StatementsUniversalAlgebra.lean#L73)), [`cor_5_9_small`](../UlmerBialgebras/Sec5/Proofs.lean#L317) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L427)) | [`cartThy_monadic`](../UlmerBialgebras/Sec5/Lemmas/Cor5_9Steps.lean#L109) (Σ_Cart form), [`modelCat_iso_cartThy_univ`](../UlmerBialgebras/Implicit/AlgTheory.lean#L45), [`strictlyCreatesLeftKan_of_inv`](../UlmerBialgebras/Sec4/Kan/KanInverse.lean#L126), [`hasLeftKanExtension_of_thyForget`](../UlmerBialgebras/Sec5/Lemmas/ModelDatumMonadicity.lean#L185), [`thy_strictlyCreates_colimits`](../UlmerBialgebras/Sec4/Kan/SiftedModel.lean#L76), [`nonempty_createsColimitsOfShape_of_strictlyCreatesLeftKan`](../UlmerBialgebras/Sec4/Kan/ColimKanCreates.lean#L90) | stronger, different | formal |
| Theorem 5.10 | Accessible Adjoint Functor Theorem | [`thm_5_10_1`](../UlmerBialgebras/Sec5/Proofs.lean#L345) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L470)), [`thm_5_10_2`](../UlmerBialgebras/Sec5/Proofs.lean#L356) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L492)), [`thm_5_10_2_cardinal`](../UlmerBialgebras/Sec5/Proofs.lean#L364) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L571)) | `Functor.isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable`, `IsLocallyPresentable.hasLimitsOfSize`, `Functor.isRightAdjoint_of_isAccessible_of_preservesLimits` | stronger | formal |
| Theorem 5.11 |  | [`thm_5_11`](../UlmerBialgebras/Sec5/ProofsViaSec7.lean#L63) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L518)), [`thm_5_11_1_cardinal`](../UlmerBialgebras/Sec5/ProofsViaSec7.lean#L96) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L600)), [`thm_5_11_acc_cardinal`](../UlmerBialgebras/Sec5/ProofsViaSec7.lean#L117) ([statement](../UlmerBialgebras/Sec5/Statements.lean#L640)) | [`uB_comonadic_monadic_of_jointMono_cat`](../UlmerBialgebras/Sec5/Lemmas/CatAccessibleMonadicity.lean#L193), [`isMonadic2_uB_of_jointMono`](../UlmerBialgebras/Sec5/Lemmas/Thm7_7Sharp.lean#L326) | stronger, different | formal; fills in: closure of accessible categories under inserters and equifiers cited from [LPC] 2.72/2.76 (`Foundations/CategoryTheory/Presentable/Inserter.lean`, `Foundations/CategoryTheory/Presentable/Equifier.lean`, `Foundations/CategoryTheory/Presentable/PIE.lean`) |

## 6. Factorization Systems, Regularity, and Exactness

| Result | Title | Lean | Main declarations | Fidelity | Status |
| --- | --- | --- | --- | --- | --- |
| Definition 6.1 | Orthogonal Factorization System | — | [`Foundations/CategoryTheory/Factorization/OFS.lean`](../Foundations/CategoryTheory/Factorization/OFS.lean) | exact | definition |
| Remark 6.2 |  | [`rem_6_2`](../UlmerBialgebras/Sec6/Proofs.lean#L46) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L58)) | [`orth`](../Foundations/CategoryTheory/Factorization/OFS.lean#L80), [`e_isStableUnderRetracts`](../Foundations/CategoryTheory/Factorization/OFS.lean#L129), [`m_isStableUnderRetracts`](../Foundations/CategoryTheory/Factorization/OFS.lean#L133) | exact | formal |
| Theorem 6.3 | Lifting OFS Along PIE Limits | [`thm_6_3_1`](../UlmerBialgebras/Sec6/Proofs.lean#L58) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L83)), [`thm_6_3_2`](../UlmerBialgebras/Sec6/Proofs.lean#L72) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L114)), [`thm_6_3_3`](../UlmerBialgebras/Sec6/Proofs.lean#L86) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L144)) | [`prodOFS`](../UlmerBialgebras/Sec6/Factorization/LiftOFS.lean#L51), [`prodOFS_unique`](../UlmerBialgebras/Sec6/Factorization/LiftOFS.lean#L86), [`ext_of_le`](../Foundations/CategoryTheory/Factorization/OFS.lean#L264) | exact | formal |
| Definition 6.4 |  | [`def_6_4_regular`](../UlmerBialgebras/Sec6/Proofs.lean#L100) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L175)), [`def_6_4_exact`](../UlmerBialgebras/Sec6/Proofs.lean#L115) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L194)) | `Regular.of_ofs`, [`e_eq_extremalEpi`](../Foundations/CategoryTheory/Factorization/RegularExact.lean#L68), `BarrExact.mk'`, [`isEquivRel_iff_isEquivalenceRelation`](../Foundations/CategoryTheory/Factorization/RegularMathlib.lean#L70) | exact | formal |
| Lemma 6.5 |  | [`lem_6_5`](../UlmerBialgebras/Sec6/Proofs.lean#L130) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L221)) | [`regular_exact_transfer_of_preservesPullbacks`](../UlmerBialgebras/Sec6/Lemmas/OFSTransfer.lean#L250), `Regular.of_ofs`, `BarrExact.of_effective`, [`e_eq_extremalEpi`](../Foundations/CategoryTheory/Factorization/RegularExact.lean#L68) | exact | formal |
| Theorem 6.6 |  | [`thm_6_6_1`](../UlmerBialgebras/Sec6/ProofsThm6_6.lean#L35) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L266)), [`thm_6_6_2`](../UlmerBialgebras/Sec6/ProofsThm6_6.lean#L59) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L305)), [`thm_6_6_3`](../UlmerBialgebras/Sec6/ProofsThm6_6.lean#L119) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L350)), [`thm_6_6_3_coeq`](../UlmerBialgebras/Sec6/ProofsThm6_6.lean#L178) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L383)) | `Equifier`, [`Orthogonal`](../Foundations/CategoryTheory/Factorization/OFS.lean#L46), [`ext_of_le`](../Foundations/CategoryTheory/Factorization/OFS.lean#L264), `Regular.of_ofs`, `BarrExact.of_effective` | stronger | formal |
| Corollary 6.7 |  | [`cor_6_7`](../UlmerBialgebras/Sec6/ProofsCor6_7to6_9.lean#L39) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L421)) | [`fn_repPreservesLeft`](../UlmerBialgebras/Sec6/Lemmas/ModelOFS.lean#L125), [`hasUniqueLiftedOFS_of_rep`](../UlmerBialgebras/Sec6/Lemmas/ModelOFS.lean#L209), [`tm_repPreservesLeft`](../UlmerBialgebras/Sec6/Factorization/RepTerm.lean#L85), [`tm_repPreservesRight_of_isVar`](../UlmerBialgebras/Sec6/Lemmas/ModelOFS.lean#L158) | exact | formal |
| Corollary 6.8 |  | [`cor_6_8`](../UlmerBialgebras/Sec6/ProofsCor6_7to6_9.lean#L76) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L456)) | `Equifier`, `BarrExact.of_effective`, `down` | exact | formal |
| Corollary 6.9 |  | [`cor_6_9`](../UlmerBialgebras/Sec6/ProofsCor6_7to6_9.lean#L139) ([statement](../UlmerBialgebras/Sec6/Statements.lean#L516)) | [`thyObj`](../UlmerBialgebras/Sec3/Models/Bialgebra.lean#L486), [`thySubSigForget`](../UlmerBialgebras/Sec6/Lemmas/SubSigExact.lean#L259), [`hasFiniteLimits_hom_thyObj`](../UlmerBialgebras/Sec6/Factorization/SubTheoryLimits.lean#L194) | stronger | formal |
| Lemma 6.10 |  | [`lem_6_10`](../UlmerBialgebras/Sec6/ProofsLoc.lean#L54) ([statement](../UlmerBialgebras/Sec6/StatementsLoc.lean#L36)) | [`UlmerBialgebras.IsVonNeumannRegular.isField_localizationAtPrime`](../Foundations/RingTheory/VonNeumannRegular.lean#L102), [`isVonNeumannRegular_iff_isReduced_and_krullDimLE_zero`](../UlmerBialgebras/Extras/VonNeumannRegular.lean#L30) | stronger | formal |
| Corollary 6.11 |  | [`modelCat_barrExact_moduleCat`](../UlmerBialgebras/Sec6/ProofsHopf.lean#L65) ([statement](../UlmerBialgebras/Sec6/StatementsHopf.lean#L51)) | [`barrExact_modelCat`](../UlmerBialgebras/Sec6/Lemmas/Cor6_11Steps.lean#L98), `Loc.isBarrExact_grp_commComon_moduleCat_op`, `Loc.isBarrExact_grp_commComon_moduleCat`, [`cor_6_9`](../UlmerBialgebras/Sec6/ProofsCor6_7to6_9.lean#L139), [`pushGrp_toPath`](../UlmerBialgebras/Sec6/Lemmas/Paths.lean#L229), [`grp_modelCat_iso`](../UlmerBialgebras/Implicit/AlgTheory.lean#L70), [`cocomm_hasFiniteLimits`](../UlmerBialgebras/Sec6/Lemmas/CocommStructure.lean#L40), `CommComon.hasReflexiveCoequalizers`, [`cocomm_standing`](../UlmerBialgebras/Sec6/Lemmas/CocommStructure.lean#L77), `BarrExact.of_effective`, [`isVonNeumannRegular_iff_isReduced_and_krullDimLE_zero`](../UlmerBialgebras/Extras/VonNeumannRegular.lean#L30) | exact | formal |

## 7. Monadicity and Local Presentability in 2-Categories

| Result | Title | Lean | Main declarations | Fidelity | Status |
| --- | --- | --- | --- | --- | --- |
| Definition 7.1 |  | [`yoneda_biDense`](../UlmerBialgebras/Sec7/Proofs.lean#L51) ([statement](../UlmerBialgebras/Sec7/Statements.lean#L52)) (Yoneda remark), [`isBiDense_iff_isBiDense_fullSubBicatι`](../UlmerBialgebras/Sec7/ProofsVariant.lean#L48) ([statement](../UlmerBialgebras/Sec7/StatementsVariant.lean#L39)) (Hofstra–Karvonen comparison) | `Paper.IsBiDense` ([`UlmerBialgebras/Sec7/Defs.lean`](../UlmerBialgebras/Sec7/Defs.lean)), [`CategoryTheory.Pseudofunctor.IsBiDense`](../Foundations/CategoryTheory/Bicategory/BiDense.lean#L147) ([`Foundations/CategoryTheory/Bicategory/BiDense.lean`](../Foundations/CategoryTheory/Bicategory/BiDense.lean)), `BiDenseBridge.Φ`, `fullSubBicatι` | stronger | formal (with checked consequences) |
| Definition 7.2 | A Properties | — | `IsAComplete`, `IsACocomplete`, `IsAAccessibleObj`, `IsAAccessibleMor'`, `IsAContinuous`, `IsACocontinuous`, `IsARightAdjoint` ([`UlmerBialgebras/Sec7/Defs.lean`](../UlmerBialgebras/Sec7/Defs.lean)) | exact | definition |
| Definition 7.3 | 𝒜-local presentability | — | `IsCalAComplete`, `IsCalACocomplete`, `IsRightALocPres`, `IsLeftALocPres`, `IsCalAContinuous`, `IsCalACocontinuous` ([`UlmerBialgebras/Sec7/Defs.lean`](../UlmerBialgebras/Sec7/Defs.lean)) | exact | definition |
| Theorem 7.4 |  | [`thm_7_4`](../UlmerBialgebras/Sec7/Proofs.lean#L59) ([statement](../UlmerBialgebras/Sec7/Statements.lean#L68)) | [`exists_leftAdjoint_of_isARightAdjoint`](../UlmerBialgebras/Sec5/Lemmas/BiDense.lean#L293) | stronger | formal; fills in: naturality of the hom-set bijections and doctrinal assembly of pointwise left adjoints into a 2-functor (`exists_leftAdjoint_of_isARightAdjoint` in `UlmerBialgebras/Sec5/Lemmas/BiDense.lean`, `UlmerBialgebras/Sec7/Density/ACotensorAdjoint.lean`) |
| Corollary 7.5 |  | [`cor_7_5`](../UlmerBialgebras/Sec7/Proofs.lean#L73) ([statement](../UlmerBialgebras/Sec7/Statements.lean#L95)) | [`postcomp`](../UlmerBialgebras/Sec2/Basic/HomCat.lean#L66), [`exists_rightAdjoint_of_isALeftAdjoint`](../UlmerBialgebras/Sec5/Lemmas/BiDense.lean#L308) | stronger | formal |
| Theorem 7.6 |  | [`thm_7_6`](../UlmerBialgebras/Sec7/Proofs.lean#L111) ([statement](../UlmerBialgebras/Sec7/Statements.lean#L124)), [`thm_7_6_monadic`](../UlmerBialgebras/Sec7/Proofs.lean#L130) ([statement](../UlmerBialgebras/Sec7/Statements.lean#L170)) | `Equifier`, `Bicategory.Adjunction`, [`postcomp`](../UlmerBialgebras/Sec2/Basic/HomCat.lean#L66), [`LeftExt`](../UlmerBialgebras/Sec4/Kan/Kan.lean#L348) | stronger | formal; fills in: probe-wise transfer of $A$-joint epimorphy and 2-categorical monadicity assembly (`thm_7_6` in `UlmerBialgebras/Sec7/Proofs.lean`) |
| Theorem 7.7 |  | [`thm_7_7`](../UlmerBialgebras/Sec7/Proofs.lean#L147) ([statement](../UlmerBialgebras/Sec7/Statements.lean#L212)), [`thm_7_7_monadic`](../UlmerBialgebras/Sec7/Proofs.lean#L170) ([statement](../UlmerBialgebras/Sec7/Statements.lean#L255)) | `Equifier`, [`uB_isAAccessibleMor'`](../UlmerBialgebras/Sec5/Lemmas/BiDense.lean#L401), [`uB_isAComplete_and_continuous`](../UlmerBialgebras/Sec5/Lemmas/BiDense.lean#L445), [`uB_hasAndPreservesARightKan`](../UlmerBialgebras/Sec5/Lemmas/BiDense.lean#L349) | stronger | formal; fills in: term induction for $A$-accessibility/continuity of $M(t)$ and PIE-limit closure (`uB_isAAccessibleMor'`, `uB_isAComplete_and_continuous` in `UlmerBialgebras/Sec5/Lemmas/BiDense.lean`) |

## Appendix A: Bi-Density of Small V-Categories in V-CAT

| Result | Title | Lean | Main declarations | Fidelity | Status |
| --- | --- | --- | --- | --- | --- |
| Definition A.1 |  | — | [`UlmerBialgebras/AppendixA/Defs.lean`](../UlmerBialgebras/AppendixA/Defs.lean) | exact | definition |
| Definition A.2 |  | — | [`UlmerBialgebras/AppendixA/Defs.lean`](../UlmerBialgebras/AppendixA/Defs.lean), [`UlmerBialgebras/AppendixA/DefsForest.lean`](../UlmerBialgebras/AppendixA/DefsForest.lean) | exact | definition |
| Lemma A.3 |  | [`lem_A_3`](../UlmerBialgebras/AppendixA/Proofs.lean#L58) ([statement](../UlmerBialgebras/AppendixA/Statements.lean#L74)); the one- and two-edge cases [`appendix_arrow_classification`](../UlmerBialgebras/AppendixA/ProofsA3A5.lean#L41) ([statement](../UlmerBialgebras/AppendixA/StatementsA3A5.lean#L38)), [`appendix_three_classification`](../UlmerBialgebras/AppendixA/ProofsA3A5.lean#L60) ([statement](../UlmerBialgebras/AppendixA/StatementsA3A5.lean#L86)) | [`arrowFunctorDataEquiv`](../UlmerBialgebras/AppendixA/Lemmas/Probes.lean#L95), [`paperThreeFunctorDataEquiv`](../UlmerBialgebras/AppendixA/Lemmas/Reverse.lean#L35), [`exists_paperVCat_free_of_isForest`](../UlmerBialgebras/AppendixA/Lemmas/Forest.lean#L565) | exact | formal; fills in: existence of a degree-1 leaf vertex in any finite nonempty forest and enriched colimit gluing (`exists_paperVCat_free_of_isForest` in `UlmerBialgebras/AppendixA/Lemmas/Forest.lean`) |
| Definition A.4 |  | [`def_A_4_isForest`](../UlmerBialgebras/AppendixA/Proofs.lean#L92) ([statement](../UlmerBialgebras/AppendixA/Statements.lean#L131)) | [`linearGraph_isForest`](../UlmerBialgebras/AppendixA/Lemmas/Linear.lean#L37) | stronger | formal |
| Theorem A.5 | Bi-Density of 𝒜 in V-CAT | [`appendix_biDense`](../UlmerBialgebras/AppendixA/Proofs.lean#L46) ([statement](../UlmerBialgebras/AppendixA/Statements.lean#L42)); for carriers in any universe [`appendix_linear_biDense`](../UlmerBialgebras/AppendixA/ProofsA3A5.lean#L50) ([statement](../UlmerBialgebras/AppendixA/StatementsA3A5.lean#L58)) | [`isACellDense_of_probes`](../UlmerBialgebras/AppendixA/VCat/VCatCellDense.lean#L96), [`isBiDense_paperLinear`](../UlmerBialgebras/AppendixA/Lemmas/LinearDensity.lean#L478) | exact | formal; fills in: Yoneda factorization reconstructing $F(c, c')$ from probe evaluations and pseudonaturality coherence (`isACellDense_of_probes` in `UlmerBialgebras/AppendixA/VCat/VCatCellDense.lean`, `isBiDense_paperLinear` in `UlmerBialgebras/AppendixA/Lemmas/LinearDensity.lean`) |

<a id="further-checked-statements"></a>

## The result beyond the paper

| Lean | About | Main declarations |
| --- | --- | --- |
| [`comm_cocomm_hopf_vnr_abelian_symmetric_monoidal_closed`](../UlmerBialgebras/Extras/Proofs.lean#L44) ([statement](../UlmerBialgebras/Extras/Statements.lean#L36)) | Commutative cocommutative Hopf algebras over a von Neumann regular ring form a locally presentable abelian symmetric monoidal closed category | `UlmerBialgebras.Paper.UniversalAlgebra.commCocommHopf_free_symmetricMonoidalClosed`, `HopfPresentable.nonempty_abelian_commCocommHopf` |

## Notes on the paper's text

`paper/` is the GitHub version of the paper. Two points where the Lean definitions meet it:
- **Accessible categories (before Theorem 5.10):** the paper uses a small set of `κ`-presentable
  objects and `κ`-directed colimits; Mathlib's `IsCardinalAccessibleCategory` uses `κ`-filtered
  colimits. They agree by a standard result ([LPC], Ch. 1).
- **Theorem 5.10 (2):** the paper's accessible continuous functor has accessible domain and
  codomain, so `thm_5_10_2` matches part (2). The row is `stronger` because
  `thm_5_10_2_cardinal` also proves that the left adjoint preserves presentability at the
  functor's accessibility rank.

## Steps left implicit in the paper

Steps the paper leaves to the reader, written out in Lean, each with where:

- **Example 3.12 (`3.12`):** "similarly one recovers 2-natural transformations and modifications":
  the proofs that the modifications between lax (and between oplax) morphisms over `Σ_TwoFun` and
  `Σ_PsFun` are exactly the 2-categorical modifications, by equivalences in both directions. In
  `UlmerBialgebras/Sec3/Lemmas/PsFunModel.lean` (`PsFun.laxEquiv`, `PsFun.oplaxEquiv`,
  `PsFun.laxModifEquiv`, `PsFun.oplaxModifEquiv`), for pseudofunctors, and
  `UlmerBialgebras/Sec3/Lemmas/TwoFunctorModel.lean` (`TwoFun.laxEquiv`), for strict 2-functors.
- **Remark 3.17 (`3.17`):** the strict 2-Yoneda isomorphism behind the uniqueness of $M^T$, and the
  bijection between the universal properties of $M^{T_{\mathrm{Lax}}}$ and the Eilenberg–Moore
  object. In `UlmerBialgebras/Sec3/ProofsMonadAlgObject.lean`
  (`rem_3_17_unique`, `rem_3_17_exists`, `rem_3_17_em`), `UlmerBialgebras/Sec3/Models/ThyRepCatEval.lean`
  (`Model.algComparison`) and `UlmerBialgebras/Sec3/Examples/MonadModelK.lean` (`MndK.emAlg`).
- **Examples 3.20 (`3.20`):** for each example theory (magmas/monoids, monoidal categories, fields,
  algebraic/coalgebraic theories), the round-trip functor calculations and coherence behind the
  equivalence of $M^T$ with the classical category of models. In
  `UlmerBialgebras/Sec3/Lemmas/MonModelCalc.lean` (`mem_thy_iff`, `comparison_comp_inverseFunctor`,
  `inverseFunctor_comp_comparison`), `UlmerBialgebras/Sec3/Examples/MonCalc.lean`,
  `UlmerBialgebras/Sec3/Examples/FieldCalc.lean` (`FieldEx.mem_thy_iff`),
  `UlmerBialgebras/Sec3/Examples/FieldEquiv.lean` (`FieldEx.nonempty_thyObj_equiv_fieldCat`),
  `UlmerBialgebras/Sec3/Lemmas/LaxLimitEquiv.lean`, and `UlmerBialgebras/Sec3/ProofsTheories.lean`.
- **Lemma 4.6 (`4.6`):** (1) the pointwise left Kan extensions in $\mathbf{Cat}$, which the paper
  cites from Mac Lane; (2), (3) the morphism bijections and naturality in $r$ for the extension
  categories of inserters and equifiers (the paper gives the object bijections). In `UlmerBialgebras/Sec4/Kan/KanProduct.lean`
  (`existsUnique_leftExt`, `kanFunctorLeft`), `UlmerBialgebras/Sec4/DefsExt.lean` (`leftExtToIns`,
  `leftExtToEquif`) and `UlmerBialgebras/Sec4/Lemmas/ExtensionCategories.lean` (`leftExtOfIns`,
  `leftExtOfEquif`).
- **Corollary 4.11 (`4.11`):** the coalgebraic right-lifting version and the isomorphism-transport
  remark, which the paper leaves to duality. In `UlmerBialgebras/Sec4/Lemmas/ModelKanRoute.lean` (`right_of_bialgebraic`,
  `transport_hom_property`) and `UlmerBialgebras/Sec4/Proofs.lean` (`cor_4_11_right`, `after_4_11_creates`).
- **Corollary 4.12 (`4.12`):** in the induction showing that $M(t)$ preserves left Kan extensions, the
  variable and constant cases (the paper gives the step $B(t_1, \dots, t_n)$), and the dual
  coalgebraic proof. In
  `UlmerBialgebras/Sec4/Kan/KanModel.lean` (`Model.tm_preserves_leftKan`,
  `Model.thy_strictlyCreates_leftKan_of_fn`, `Model.tm_preserves_rightKan`,
  `Model.thy_strictlyCreates_rightKan_of_fn`) and `UlmerBialgebras/Sec4/Proofs.lean` (`cor_4_12`,
  `cor_4_12_right`).
- **Corollary 4.13 (`4.13`):** "similarly one obtains the classic result for algebraic theories": the
  passage from componentwise limit preservation of $M(B)$ to the tuple functor
  $(M(t_1), \dots, M(t_n)) : \prod_s M_{\sigma(s)} \to \prod_i M_{c_i}$. In
  `UlmerBialgebras/Sec4/Proofs.lean` (`cor_4_13`).
- **Lemma 4.16 (`4.16`):** the induction from the binary case (the finality of
  $\Delta : \mathcal{I} \to \mathcal{I} \times \mathcal{I}$ for sifted $\mathcal{I}$) to any finite
  arity $n \in \mathbb{N}$, $n = 0$ included, with `Fin n`-indexed products. In
  `UlmerBialgebras/Sec4/Lemmas/SiftedSingle.lean` (`preservesColimit_pi_of_componentwise`) and
  `UlmerBialgebras/Sec4/Kan/SiftedPi.lean` (`preservesColimitsOfShape_pi_of_componentwise`).
- **Corollary 4.18 (`4.18`):** the sifted diagram $D : \bar{I} \to \mathcal{C}_1 \times \mathcal{C}_2$ of
  reflexive pairs whose coequalizers compute the $I$-indexed wide pushout of regular
  epimorphisms: its construction, the siftedness of $\bar{I}$, and the comparison with the wide
  pushout. In `UlmerBialgebras/Sec4/Lemmas/RegEpiWidePushoutPi.lean`
  (`preservesWidePushouts_and_regularEpis_pi`).
- **Theorem 5.5 (`5.5`):** (1) the transfinite free-algebra sequence ("similarly to Adámek's
  theorem"), its connecting maps and its convergence at $\gamma$; (2) for Beck's theorem, the
  reflexive coequalizers in $\operatorname{Ins}(F, G)$ and $\mathcal{C}^B$, preserved by $u_B$, and
  that $u_B$ reflects isomorphisms. In
  `UlmerBialgebras/Sec5/Monadicity/BigMonadicity.lean` (`monadicRightAdjointForget`),
  `UlmerBialgebras/Sec5/Lemmas/ChainCofinality.lean` (`hasChainColimitsLE_of_upTo`) and
  `UlmerBialgebras/Sec5/Lemmas/EquifJointEpi.lean` (`monadicRightAdjointForgetOfJointEpi`).
- **Lemma 5.6 (`5.6`):** in the pushout step in $\mathcal{E}(j, d)$, the unique lift of the pushout
  2-cell from $\mathcal{C}$ to $\operatorname{Ins}(F, G)$, and that the cocone is initial in the
  fiber over the pushed extension. In `UlmerBialgebras/Sec5/Lemmas/InsKanAbstract.lean`
  (`isRightAdjoint_push_and_exists_initial_leftExt`) and `UlmerBialgebras/Sec5/Lemmas/InsKanIso.lean`
  (`exists_leftExt_iso_algebra_pushoutStep`).
- **Corollary 5.8 (`5.8`):** to apply Theorem 5.7 to $U : M^T \to M_0$, the induction showing that
  every term functor $M(t)$, not only the atomic ones, preserves $\gamma$-chain colimits and has
  relative left adjoints. In
  `UlmerBialgebras/Sec5/Lemmas/ModelDatumMonadicity.lean` (`hasLeftKanExtension_of_thyForget`).
- **Theorem 5.11 (`5.11`):** the closure of $\mathbf{ACC}$ under inserters and equifiers, which the
  paper cites ([LPC] Theorem 2.72, Exercise 2.76) for the accessibility of
  $u_B : \mathcal{C}^B \to \mathcal{C}$. Proved directly, with an explicit cardinal, in `Foundations/CategoryTheory/Presentable/Inserter.lean`
  (`CategoryTheory.Inserter.isCardinalAccessibleCategory`,
  `CategoryTheory.Inserter.isCardinalFilteredGenerator_isCardinalPresentable`) and
  `Foundations/CategoryTheory/Presentable/Equifier.lean`
  (`CategoryTheory.Equifier.isCardinalAccessibleCategory`), the forms without a cardinal
  (`isAccessibleCategory`, `isAccessible_proj`, `isAccessible_lift`) in the same files, and the
  entry point `Foundations/CategoryTheory/Presentable/PIE.lean`.
- **Theorem 7.4 (`7.4`):** the check that the composite of the paper's four-step chain of hom-set bijections (for
  $a \in \mathcal{A}$, giving $L c' \cong R^* c'$) is precomposition with the canonical oplax mate,
  and the doctrinal assembly of the pointwise left adjoints into a 2-functor. In
  `UlmerBialgebras/Sec5/Lemmas/BiDense.lean` (`exists_leftAdjoint_of_isARightAdjoint`) and
  `UlmerBialgebras/Sec7/Density/ACotensorAdjoint.lean`.
- **Theorem 7.6 (`7.6`):** lifting Theorem 5.5(2) along the $\mathcal{K}(a, -)$, $a \in A$:
  the probe-wise transfer of $A$-joint epimorphy, and the assembly of the pointwise
  monadic adjunctions into a 2-adjunction by Theorem 7.4. In `UlmerBialgebras/Sec7/Proofs.lean` (`thm_7_6`,
  `thm_7_6_monadic`).
- **Theorem 7.7 (`7.7`):** for the $A$-accessibility and completeness of $M^T$ (the paper
  cites closure under PIE limits), the induction showing each $M(t)$ $A$-accessible and
  $A$-continuous, and the closure proofs. In `UlmerBialgebras/Sec5/Lemmas/BiDense.lean`
  (`uB_isAAccessibleMor'`, `uB_isAComplete_and_continuous`, `uB_hasAndPreservesARightKan`) and
  `UlmerBialgebras/Sec7/Proofs.lean` (`thm_7_7`, `thm_7_7_monadic`).
- **Lemma A.3 (`A.3`):** "a straightforward induction on $|E|$ by choosing a leaf $v \in V$ when
  $|E| \ge 1$": that a finite nonempty acyclic graph has a leaf, and the enriched colimit that glues
  the leaf edge back. In `UlmerBialgebras/AppendixA/Lemmas/Forest.lean`
  (`exists_paperVCat_free_of_isForest`), `UlmerBialgebras/AppendixA/Lemmas/Probes.lean`
  (`arrowFunctorDataEquiv`), `UlmerBialgebras/AppendixA/Lemmas/Reverse.lean` (`paperThreeFunctorDataEquiv`) and
  `UlmerBialgebras/AppendixA/Proofs.lean` (`lem_A_3`).
- **Theorem A.5 (`A.5`):** building $F : \mathcal{C} \to \mathcal{D}$ with $F_* \cong \Lambda$ from a
  pseudonatural transformation on the probes $\{\mathbf{1}, \mathbf{2}_x, \mathbf{3}_{x,y}\}$:
  the Yoneda factorization giving $F(c, c') : \mathcal{C}(c, c') \to \mathcal{D}(Fc, Fc')$, and the
  coherence on general linear forests (the paper sketches how the probes encode objects,
  morphisms and composition). In
  `UlmerBialgebras/AppendixA/VCat/VCatCellDense.lean` (`isACellDense_of_probes`),
  `UlmerBialgebras/AppendixA/Lemmas/LinearDensity.lean` (`isBiDense_paperLinear`), and `UlmerBialgebras/AppendixA/Proofs.lean`
  (`appendix_biDense`).
