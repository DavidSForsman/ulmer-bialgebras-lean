# Challenge and solution for *A Syntactic Approach to Ulmer's Bialgebras*

This file is for a reader who checks that the Lean statements say what the paper says: what to
read, what remains to check, how to read the Lean, and every difference from the paper.

A *checked statement* is one listed in the Comparator's configuration. Lean's
[Comparator](https://github.com/leanprover/comparator) and the two scripts below check its proof.
Each is written twice: with `sorry` (Lean's placeholder for "proof omitted") in place of the proof,
the copy to read, and with the proof.

| Path | Role |
|---|---|
| `UlmerBialgebras/Sec*/Statements*.lean`, `UlmerBialgebras/AppendixA/Statements*.lean` | The paper's results, with `sorry`; `UlmerBialgebras/AppendixA/StatementsA3A5.lean` holds two cases of Lemma A.3 and a form of Theorem A.5. **Review these.** |
| `UlmerBialgebras/Sec*/Defs*.lean`, `UlmerBialgebras/AppendixA/Defs*.lean` | The definitions the statements need that the library lacks or has in another form. **Review these.** |
| `UlmerBialgebras/Sec*/Proofs*.lean`, `UlmerBialgebras/AppendixA/Proofs*.lean` | The same statements with proofs, in a proof file of the same folder: the one with the same ending as the statement file (`StatementsHopf.lean` in `ProofsHopf.lean`), except for Theorems 5.7 and 5.11 (`UlmerBialgebras/Sec5/ProofsViaSec7.lean`), Theorem 6.6 (`UlmerBialgebras/Sec6/ProofsThm6_6.lean`) and Corollaries 6.7–6.9 (`UlmerBialgebras/Sec6/ProofsCor6_7to6_9.lean`). Only the proofs may differ. |
| `comparator.json`, `UlmerBialgebras/Extras/comparator.json` | The checked statements (`theorem_names`): the paper's, and the one beyond it; and the three axioms their proofs may use: `propext`, `Quot.sound`, `Classical.choice`. |
| `scripts/check_compiled_types.lean` | Checks that the type of each checked statement in the proof files (`Proofs*.lean`) is definitionally equal to its type in the statement files (`Statements*.lean`), with the same binder kinds. The Comparator checks that the two types are identical. |
| `scripts/check_axioms.py` | Lists the axioms that the proof of each checked statement uses. |
| `UlmerBialgebras/`, `Foundations/`, `AffineGroupSchemes/` | The library, whose definitions the statements use (item 3 below). |

## Status

- There are **125 checked statements**: 124 for the paper's results (`comparator.json`) and 1 beyond the paper (`UlmerBialgebras/Extras/comparator.json`). All 125 are proved with the permitted axioms.
- The author reviewed every definition and statement against the paper; approvals and known deviations are recorded in `docs/STATE.yml`.

## What a reviewer has to check

The proofs need not be read. You can review the statement files on their own: the checks above
guarantee that the proof files prove exactly the same statements, with the three allowed axioms.
Three things remain:

1. **The statements** in `UlmerBialgebras/Sec*/Statements*.lean` and `UlmerBialgebras/AppendixA/Statements.lean`, and in
   `UlmerBialgebras/AppendixA/StatementsA3A5.lean`, say what the paper says (differences: see
   below).
2. **The definitions in `UlmerBialgebras/Sec*/Defs*.lean` and `UlmerBialgebras/AppendixA/Defs*.lean`** say what the paper says:
   - bialgebraic data and the predicates of Sections 4–7 (`IsMonadic2`, `HasUniqueLiftedOFS`,
     `IsBiDense`, the `A`-properties): `UlmerBialgebras/Sec3/Defs.lean`, `UlmerBialgebras/Sec7/Defs.lean`,
     `UlmerBialgebras/Sec4/Defs.lean`, `UlmerBialgebras/Sec5/Defs.lean`, `UlmerBialgebras/Sec6/Defs.lean`;
   - Remark 4.5, Lemmas 4.6 and 5.6, Definition 4.9: `UlmerBialgebras/Sec4/DefsExt.lean`,
     `UlmerBialgebras/Sec5/DefsKanIns.lean`, `UlmerBialgebras/Sec4/DefsRelativelyAlgebraic.lean`;
   - Remarks 3.17 and 3.2: `UlmerBialgebras/Sec3/DefsMonadAlgObject.lean`,
     `UlmerBialgebras/Sec3/DefsTransposedDatum.lean`;
   - Examples 3.19 and 3.20, classical equational theories: `UlmerBialgebras/Sec3/DefsMonModel.lean`,
     `UlmerBialgebras/Sec3/DefsHopfModel.lean`, `UlmerBialgebras/Sec3/DefsLaxLimit.lean` (with the
     theory `T_Lax` of Examples 3.20 (4), `LaxEx.theory`, in
     `UlmerBialgebras/Sec3/Examples/LaxTheoryEx.lean`), `UlmerBialgebras/Sec5/DefsCart.lean`,
     `UlmerBialgebras/Sec6/DefsAlgTheory.lean`;
   - many-sorted equational theories (Corollaries 5.9 and 6.11): languages, theories and their
     models (`MSLanguage`, `MSLanguage.Theory`, `Theory.ModelCat`) in
     `Foundations/CategoryTheory/UniversalAlgebra/Basic.lean`; morphisms of languages
     (`LangMorphism`, `LangMorphism.translateEquation`) in
     `UlmerBialgebras/Sec6/UniversalAlgebra/TheoryMorphism.lean`; the language of groups with
     further symbols (`grpExtLanguage`, `grpInl`) in `UlmerBialgebras/Sec6/DefsTheoryMorphism.lean`;
     the theory of groups (`grpEqTheory`) in `UlmerBialgebras/Sec6/DefsAlgTheory.lean`, on the
     symbols `GrpFn` and `GrpEqn` of `UlmerBialgebras/Sec6/DefsGrp.lean`;
   - `Σ_A` of a bicategory and the model of a pseudofunctor (Examples 3.4, 3.9, 3.12):
     `UlmerBialgebras/Sec3/DefsPsFun.lean`;
   - Lemma 6.10: `UlmerBialgebras/Sec3/DefsLoc.lean`, `UlmerBialgebras/Sec6/DefsLoc.lean`;
     Corollary 6.11: `UlmerBialgebras/Sec6/DefsHopf.lean` (the symmetric structure of `Mod_R^op`)
     and the many-sorted equational theories above;
   - Hofstra–Karvonen bi-density: `UlmerBialgebras/Sec7/DefsVariant.lean`; Appendix A: `UlmerBialgebras/AppendixA/Defs*.lean`.
3. **The library definitions** the statements use say what the paper says. The main ones:
   - 2-categories: Mathlib's `Bicategory`, with `Bicategory.Strict` only where needed; `CAT` is
     `CategoryTheory.Cat.bicategory`;
   - PIE limits: `Product`, `Inserter`, `Equifier`, `PIEComplete`, `Ins`, `Equif`;
   - syntax and models: `TwoSig`, `OneSig`, `Theory`, `Model`, `LaxMor`, `OplaxMor`, `sigObj` and
     `thyObj` with the path evaluation `pathCell`, and Lemma 3.21's `LaxMor.sigMor` and
     `OplaxMor.sigMor`;
   - Kan extensions: `LeftExt`, `RightExt` and the predicates of `UlmerBialgebras/Sec4/Kan/Kan.lean`;
   - factorization and exactness: `OFS`, `Orthogonal`, `IsEquivRel` (only in `def_6_4_exact`), and
     `CategoryTheory.BarrExact` (`ExactCategory.lean`), defined here despite its namespace;
   - adjunctions and density: Mathlib's `Bicategory.Adjunction`, `RelLeftAdjoint`, `AHomFamily`,
     `IsACellDense` (in any bicategory);
   - von Neumann regular rings: `IsVonNeumannRegularRing`
     (`AffineGroupSchemes/VonNeumannRegular.lean`);
   - the example models `MonEx` and `FieldEx`.

## How to read the Lean

Every statement in a `Statements*.lean` file ends with `:= sorry`: it says what its proof file must
prove.

| Paper | Lean |
|---|---|
| $gf$ or $g \circ f$, $G \circ F$ | Diagram order: `f ≫ g` is "first `f`, then `g`"; `F ⋙ G` for functors. Whiskering: `k ◁ η`, `η ▷ k`. |
| $\mathrm{LE}(d, k)$, $\mathrm{RE}(d, k)$ | `LeftExt k d`, `RightExt k d`, arguments reversed (`k : I ⟶ X`, then `d : I ⟶ c`): other names (`abbrev`s) for Mathlib's `Bicategory.LeftExtension` and `Bicategory.RightExtension`. |
| "There is an initial object", "`f` is a regular epimorphism", … | `Nonempty (IsInitial L)`, `Nonempty (RegularEpi f)`, `Nonempty (CreatesLimitsOfShape J F)`, `Nonempty (MonadicRightAdjoint U)`: these Mathlib notions hold data, and `Nonempty` says "there is one", which is the same claim. |
| $I$-indexed (co)limits in $\mathrm{CAT}$ | Kan extensions along `toOne I : I ⟶ One`: `StrictlyCreatesLeftKan (toOne I) d U` says `U` strictly creates the colimit of `d`. |
| Functors as 1-cells of $\mathrm{CAT}$ | A 1-cell of Mathlib's `Cat` is a `Cat.Hom`: `.toFunctor` gives its functor `C ⥤ D`, `.toCatHom` the 1-cell of a functor. |
| Chosen PIE limits for $M^\sigma$, $M^T$ | Instance arguments: `[HasChosenFinProducts Obj]`, `[HasChosenInserters Obj]`, `[HasChosenEquifiers Obj]`, and three `[HasChosenProductsOfSize.{s} Obj]` for the independent sizes `s₁, s₂, s₃` of sorts (`sg.Srt`), function symbols (`sg.Fn`) and equations (`T.Eqn`). |
| $A$- and $\mathcal{A}$-properties (Definitions 7.2–7.3) | `IsAComplete`, `IsACocomplete`, `IsAContinuous`, `IsACocontinuous`, `IsAAccessibleObj`, `IsAAccessibleMor'` concern each $\mathcal{K}(a, -)$, $a \in A$; `IsCalAComplete`, `IsCalACocomplete`, `IsCalAContinuous`, `IsCalACocontinuous` (`Cal` for $\mathcal{A}$) also ask for or preserve Kan extensions along 1-cells of $\mathcal{A}$. `IsAAccessibleMor'`'s prime: like the paper, it asks for accessible domain and codomain (`IsAccessibleCategory`), which Mathlib's `Functor.IsAccessible` does not. |
| Adjunctions in a 2-category | Mathlib's `Bicategory.Adjunction f g`: unit `𝟙 a ⟶ f ≫ g`, counit `g ≫ f ⟶ 𝟙 b`, triangle laws up to associator and unitors. |
| Universes (sizes) | Bicategories: `[Bicategory.{w, v} Obj]`, `Obj : Type u`, with objects in `u`, 1-cells in `v`, 2-cells in `w`.<br>`Cat`: `Cat.{v, u}` has objects in `u` and morphisms in `v`; in `Cat.{v, max u v}`, inserters and comma categories stay in the universe.<br>Signatures: `TwoSig.{u₁, u₂, u₃}` for the category, functor and transformation symbols; `s₁, s₂, s₃` for the sorts, function symbols and equations.<br>Section 7: `w₀` (and `w₁`) bound the sizes of diagrams. |

## Conventions

- **An isomorphism of categories** is bijective on objects, full and faithful (Section 2.2). "Over
  `X`" means it commutes, as an equality of functors, with the forgetful functors to `X`. Some
  statements give the inverse instead, with `F ⋙ G = 𝟭` and `G ⋙ F = 𝟭`.
- **A bialgebraic datum** (Definition 3.1) contains its inserter. A result about `Bialg(B)` holds
  for every equifier `E` of the two equations; `u_B` is `E.e ≫ ins.u`.
- **Monadicity**: in `CAT`, Mathlib's `MonadicRightAdjoint`; in a 2-category (Definition 5.1),
  `IsMonadic2`: a left adjoint `f` exists, and each comparison functor of `K(x, f) ⊣ K(x, g)` is an
  equivalence. "Creates" (Lemma 5.2, Corollary 5.3) is Mathlib's `CreatesColimit`, up to
  isomorphism as in the paper.
- **Bi-density** (Definition 7.1, `IsBiDense`) asks for pseudonatural transformations also natural
  in the 2-cells of `𝒜`.
- **In any bicategory, with associators and unitors**: `PsFamily` and `IsBiDense` (Definition
  7.1); the cone of a candidate inserter (`Inserter.candHomCell`, `Inserter.candHomFunctor`) and
  `Inserter.phiAtId` (Definition 2.1, Section 4); Remark 3.2's transposition (`transpose`,
  `transposedEqn`). `relOfAdj` asks for a strict bicategory.
- **Regular and exact categories** (Definition 6.4) are Mathlib's `CategoryTheory.Regular` and this
  repository's `CategoryTheory.BarrExact` (regular, with every equivalence relation in Mathlib's
  sense, `IsEquivalenceRelation`, effective). The paper uses orthogonal factorization systems; the
  checked statements `def_6_4_regular` and `def_6_4_exact` show the definitions agree.
  **Extremal epimorphisms** (Lemma 6.5 (1)) are Mathlib's `ExtremalEpi`.
- **Sizes:**
  - statements about `CAT` (Section 2) use `Cat.{max w v, max w u}` for products indexed by
    `Type w` (`Cat.{v, u}` when `w = 0`), `Cat.{v, max u v}` for inserters and `Cat.{v, u}` for
    equifiers (`ex_2_3_1`, `rem_2_2_prod`, `rem_2_2_ins`, `rem_2_2_equif`); models in `CAT` take
    objects and morphisms in independent universes (`Cat.{v, u}` or `Cat.{v, max u v}`), so `Set = Type v` and `ModuleCat.{u} R` are instances;
  - in the syntax, a 2-signature takes its category, functor and transformation symbols in
    independent universes (`TwoSig.{u₁, u₂, u₃}`), and a 1-signature and a theory their sorts,
    function symbols and equations (`s₁, s₂, s₃`); the example signatures (`Σ_Cart`, `Σ_Mon`,
    `Σ_SMon`, `Σ_Mnd`, …) are in `Type`;
  - `PIEComplete.{s}` (PIE-complete_s) means chosen products indexed by `Type s`
    (`HasChosenProductsOfSize.{s}`) and chosen finite products, inserters and equifiers; `M^σ` and
    `M^T` take products of three independent sizes;
  - Section 7's `A`-properties (`IsAComplete`, `IsAAccessibleObj`, …) take a size `w₀` independent
    of `K`'s universes: the paper's "small" means its universe of sets, while `K(a, c)` is large
    and locally small, and measuring by the universe of 2-cells would make every complete
    hom-category a preorder (Freyd).

## How the statements compare with the paper

Every checked statement and definition was compared with the paper and with Mathlib. Each
difference is below; `docs/STATE.yml` lists them per statement.

### Assumptions and generalizations

No statement assumes more than the paper, or applies to fewer objects, except
`thm_5_11_acc_cardinal` (see *Refinements checked next to the paper's statements*). Section 3's
models live in a 2-category `K` with chosen finite products (`[HasChosenFinProducts K]`); the paper
assumes finite products in `K` too when it defines a `Σ`-model, Examples 3.9 and 3.12 included.
Lean's universes are not cumulative: a statement about `Cat.{v, max u v}`, or about
`C : Type (max u v)` with `[Category.{v} C]`, is about the categories whose objects live in a
universe at least as large as that of their morphisms (*Size migration*). The paper's categories,
with small hom-sets, are among them.

More general than the paper:
- **In any bicategory**, not only a strict 2-category:
  Lemma 3.18 (`lem_3_18_1`, `lem_3_18_2`; see *Stronger than the paper*);
  Remark 4.5 (`rem_4_5`); Lemma 4.6 (`lem_4_6_1`, `lem_4_6_2`, `lem_4_6_3`); Theorem 4.7
  (`thm_4_7_1_preserves`, `thm_4_7_1_creates`, `thm_4_7_1_quotient`, `thm_4_7_2_left`,
  `thm_4_7_2_right`, `thm_4_7_3_left`, `thm_4_7_3_right`); Lemma 5.2 and Corollary 5.3 (`lem_5_2`,
  `cor_5_3`); Lemma 5.6 (`lem_5_6`, `lem_5_6_iso`); Section 7.1's Yoneda lemma (`yoneda_biDense`)
  and the comparison with Hofstra–Karvonen bi-density (`isBiDense_iff_isBiDense_fullSubBicatι`),
  the checked statements of Definition 7.1; Theorem 7.4 (`thm_7_4`). Corollaries 4.8 and 4.10
  require a strict 2-category: they create along `u_B = e ≫ u`, whose two halves of the lift agree
  on the nose in a strict 2-category.
- **Theorems 7.6 and 7.7** (`thm_7_6`, `thm_7_6_monadic`, `thm_7_7`, `thm_7_7_monadic`) hold in any
  strict 2-category, not only a PIE-complete one, the standing assumption of the paper's Section
  7.2: they take the inserter and the equifier they use as data (`B.ins`, `E`).
- **Example 4.20 (2)** does not assume `[Nontrivial K]`; **Lemma 4.6 (1) and Theorem 4.7 (1)**
  allow products indexed by a type in any universe.

### Size migration

These statements take independent universes, so that large categories such as `Set` and
`ModuleCat.{u} R` are instances, and signatures and products of any size. This is information, not
a deviation: the paper does not handle sizes, so a statement whose only difference from the paper
is size has fidelity `exact`, and `stronger` is kept for mathematical strengthenings.
`docs/STATE.yml` keeps such a difference, where it records one, as a `size:` note.
- **Independent universes** (`Cat.{v, max u v}`): Corollaries 4.13–4.15 and 4.17, Theorems 5.7
  and 6.6, Corollaries 6.7–6.8.
- **Signatures in any universes** (`TwoSig.{u₁, u₂, u₃}`): 3.11, 3.15, 3.17, 3.18, 3.21–3.23.
- **Products**: `ex_2_3_1` has products of any size `w`. Proposition 3.11 asks for chosen finite
  products, as the paper does.
- **Examples 3.20 (1), (2) and (4)** (`ex_3_20_1`, `ex_3_20_2`, `ex_3_20_4_mnd`, `ex_3_20_4_mon`,
  `ex_3_20_4_smon`) take any `[Category.{v} C]` on `C : Type (max u v)`, so they apply to
  `ModuleCat.{u} R`; `ex_3_20_1_magma` and `ex_3_20_1_iff` take any `Σ_Mon`-model in
  `Cat.{v, max u v}`, and `ex_3_20_4_algebraic` any 2-signature.
- **Example 4.20 (1)–(3)** (`ex_4_20_1_coeq`, `ex_4_20_1_eq`, `ex_4_20_2_pushout`,
  `ex_4_20_2_pullback`, `ex_4_20_3`) take any `[Category.{v} C]`, with `Cat.{v, u}`'s products,
  inserters and equifiers as instance arguments; a shape of a kind (pushout, pullback, …) is any
  `J : Cat.{v, u}` equivalent to the standard one, as in `ex_4_20_general`.
- **Example 4.20 (2) for `Vect_k`** (`ex_4_20_2_vect`): the Hopf model of `ModuleCat.{u} k` lives in
  `Cat.{u, u + 1}`, so the shape of the joint pullback is a category `J : Cat.{u, u + 1}`; the
  finite index type `K` may lie in any universe.
- **Corollary 5.8** (`cor_5_8`): in `Cat.{v, u}`, for signatures in any universes
  (`TwoSig.{t₁, t₂, t₃}`) and sorts, symbols and equations in independent universes; size bounds
  are compared after `Cardinal.lift`, which moves cardinals to a common universe.
- **Corollary 5.9** (`modelCat_monadic`, `modelCat_strictlyCreates`) takes `C : Type (max s v w)`
  with `[Category.{max s v} C]`, so it applies to `Set`, and no instance argument on `Cat`;
  `cor_5_9_small` takes any `[Category.{v} C]`, with `Cat.{v, u}`'s products, inserters and
  equifiers as instance arguments.
- **Corollary 6.9**, `restrictFn` (`UlmerBialgebras/Sec6/Defs.lean`) and `LaxLimit.ThyObj`
  (`UlmerBialgebras/Sec3/DefsLaxLimit.lean`) take signatures in any universes.
- **Instance arguments**: `cor_5_8` and `LaxLimit.ThyObj` take `Cat.{v, u}`'s products, inserters
  and equifiers, and so does Theorem 4.19 (`thm_4_19`), stated for a model in `Cat.{v, u}`;
  `cor_6_9`, in `Cat.{v, max u v}`, takes only the three product instances, with the library's
  inserters and equifiers (`catPIEComplete`). The library gives the inserters and equifiers of
  `Cat.{v, max u v}` (`catPIEComplete`), so of `Cat.{v, v}` and `Cat.{v, v + 1}` too.
- **Corollary 3.24** (`cor_3_24`) holds in any universes, through Corollary 3.23 (1) as in the paper
  (`MonEx.exists_monFunctor_of_laxMonoidal`, `UlmerBialgebras/Sec3/Lemmas/MonoidalLaxInduced.lean`).
  Mathlib's `CategoryTheory.Functor.mapMon` is such a functor, so the statement also follows from
  Mathlib alone; the paper calls the result classical.
- **Lemma 6.10** (`lem_6_10`) is stated for `ModuleCat.{u} R` (`Loc.modCatModel R`, in
  `Cat.{u, u + 1}`).
- **Corollary 6.11** (`modelCat_barrExact_moduleCat`) is stated for `ModuleCat.{u} R`, with sorts
  and further function symbols in any universe `u₁`.
- **Theorem 7.7** (`thm_7_7`): the size `w₁` of the (co)limits is independent of the size `w₀` of
  the accessibility; the paper has one size (`w₁ = w₀`). `thm_7_7_monadic` takes both at `w₀`.
- **Lemma A.3** (`lem_A_3`) states the universal property of the free `V`-category against the
  `V`-categories whose objects live in the universe `Type u` of the forest's vertices.

### Stronger than the paper

- **Example 2.3 (2)**: `ex_2_3_2_prod_lift`, the functor `X ⥤ ∀ i, C i` induced by accessible
  functors `X ⥤ C i`, is accessible without the `C i` and `X` being accessible.
- **Examples 3.4, 3.9 and 3.12**: for a bicategory `A` and pseudofunctors `A → K`, in Mathlib's
  notions (the paper: a small 2-category, strict 2-functors); `Σ_A` needs no chosen products.
  Definitions in `UlmerBialgebras/Sec3/DefsPsFun.lean`, statements in `UlmerBialgebras/Sec3/StatementsExBicat.lean`
  (`ex_3_12_lax_bicat`, `ex_3_12_oplax_bicat`).
- **Lemma 3.18** (`lem_3_18_1`, `lem_3_18_2`): any substitution between arbitrary contexts, in any
  environment (the paper evaluates at `M_0`), in any bicategory. `lem_3_18_1` states (3.2) in
  environment form, `M.interp ρ (t.subst sub) = M.interp (fun v => M.interp ρ (sub v)) t`; in a
  strict 2-category it gives the paper's composite form by `PreModel.interp_lift` (proved, not
  checked).
- **Example 3.20 (2)** (`ex_3_20_2`): braided suffices (the paper: symmetric).
- **Example 4.20**: each statement assumes only what it needs of the paper's complete and
  cocomplete symmetric monoidal closed category whose `⊗` preserves finite limits.
- **Corollary 5.3 (in particular)** (`cor_5_3_bialg`): any strict 2-category, without chosen
  inserters or equifiers.
- **Corollary 5.9** (`modelCat_strictlyCreates`): in the clause that `U` strictly creates countable
  sifted colimits, only the shape's objects must be countable (the paper's shapes also have
  countably many morphisms).
- **Theorem 6.6 (3)**: `thm_6_6_3_coeq`, the clause that `U` strictly creates coequalizers of
  kernel pairs, needs no terminal object in `Bialg(B)`.
- **Corollary 6.9** (`cor_6_9`): the maps of the sub-signature's symbols and equations may be
  non-injective.
- **Lemma 6.10** (`lem_6_10`): joint conservativity and preservation for every family of lifts of
  the localizations, not only the induced one.
- **Corollary 7.5** (`cor_7_5`): any bicategory with a bi-dense class `A` (the paper: a
  PIE-complete strict 2-category).
- **Theorems 7.6 and 7.7**: the paper states all the conclusions of each theorem under the same
  hypotheses, with the bi-density of the class `A` fixed for all of Section 7. The
  (co)monadicity clauses are the separate statements `thm_7_6_monadic` and `thm_7_7_monadic`,
  which keep the bi-density hypothesis (and, for Theorem 7.6, the right Kan extensions of
  hypothesis 2). The other clauses do not use all of them, so an assumption is removed:
  - `thm_7_6` (Kan extensions, cocompleteness) assumes neither bi-density nor the right Kan
    extensions; the paper's proof of that part cites Lemma 5.6 alone;
  - `thm_7_7` (accessibility, local presentability) does not assume bi-density: only the
    monadicity and comonadicity conclusions use it.

  None of the four assumes `K` PIE-complete (*Assumptions and generalizations*).
- **Definition A.4** (`def_A_4_isForest`) also covers the linear graph with `n = 0`.

### Parts left out

- **Example 2.3 (2)**: only the ordinary case, `ACC` closed under the PIE limits of `CAT`
  (`ex_2_3_2_prod`, `ex_2_3_2_prod_lift`, `ex_2_3_2_ins`, `ex_2_3_2_equif`). The paper also cites
  ([LACK2023107196], Theorems 5.5 and 5.9) that `V-ACC` is closed under the PIE limits of `V-CAT`,
  for both notions of accessibility; this case is not formalized.
- **Examples 3.20 (4)**: the remark that `T_Lax` generalizes the lax limit of a strict 2-functor to
  the cartesian setting is not formalized; no statement compares `M^{T_Lax}` with a lax limit.
  `ex_3_20_4_algebraic` states that `T_Lax` is algebraic, which holds by construction, as in the
  paper: the coarity of each function symbol and the codomain of each equation is a sort. The
  closing sentence of (4) is checked as `ex_3_20_4_mnd`, `ex_3_20_4_mon` and `ex_3_20_4_smon`.

### Refinements checked next to the paper's statements

Each is checked next to the paper's statement, which is checked as it stands.
- `thm_5_10_2_cardinal` (stronger): the left adjoint of Theorem 5.10 (2) preserves κ″-presentable
  objects.
- `thm_5_11_1_cardinal` (stronger): Theorem 5.11 (1) at one fixed regular cardinal κ.
- `cor_4_12_right` (stronger): Corollary 4.12 for right Kan extensions.
- `thm_5_11_acc_cardinal` (different): Theorem 5.11's accessibility clause at cardinals
  κ ⊲ κ′ ⊲ κ″. It assumes less (`C` only κ-accessible) and more (`F`, `F′` preserve κ-presentable
  objects, `PreservesCardinalPresentable κ`).

### Same content, different form

- **Von Neumann regular rings**: Mathlib at our version has none, so
  Lemma 6.10 and Corollary 6.11 use `UlmerBialgebras.IsVonNeumannRegularRing` (an alias of
  `UlmerBialgebras.IsVonNeumannRegular`), related to Mathlib's `IsReduced R ∧ Ring.KrullDimLE 0 R`
  by `UlmerBialgebras.Paper.isVonNeumannRegular_iff_isReduced_and_krullDimLE_zero`.
- **Accessible functors** go between accessible categories by definition in the paper (after
  Adámek–Rosický), not in Mathlib (`Functor.IsAccessible`). So Example 2.3 (2), Theorems
  5.10 (2) and 5.11 and `IsAAccessibleMor'` also assume accessible domain and codomain
  (`IsAccessibleCategory`) where the paper's hypotheses do not give it. `ex_2_3_2_prod_lift`
  does not assume them. This makes the paper's
  convention explicit; it is not a strengthening.
- **Remark 3.2** (`rem_3_2_adj`, `rem_3_2_rel`), for every inserter `I'` of `r, id_c`:
  `Rem32.comparison : I' ⟶ Ins(f, g)` is an isomorphism over `c` (the paper's
  `Ins(f, g) ≅ Ins(r, id_c)`), the transposed equations have an equifier, and every such equifier
  is isomorphic over `c` to `Bialg(B)`. The transposed datum is `Rem32.transposedDatum`
  (`UlmerBialgebras/Sec3/DefsTransposedDatum.lean`).
- **Examples 3.20 (1), (2), (4)**: "`M^T` is the category of monoids (Hopf monoids, monad algebras,
  commutative monoids)" is an isomorphism over `C` with Mathlib's `Mon C`, `Hopf C`, `T.Algebra`,
  `CommMon C`.
- **Example 3.20 (1) for any `Σ_Mon`-model** (`ex_3_20_1_magma`, `ex_3_20_1_iff`): `M^σ`'s objects
  are pointed magmas `(x, m, e)`, in `M^T` exactly when associativity and the unit laws hold
  (notation: `UlmerBialgebras/Sec3/DefsMonModel.lean`). Some components use `eqToHom`, a cast along an equality
  of objects that Lean does not see as definitional.
- **Proposition 3.11** uses the paper's composite (`LaxData.comp`, `OplaxData.comp`).
  `prop_3_11_lax` and `prop_3_11_oplax` say that the composite data of two lax (oplax) morphisms is
  a lax (oplax) morphism, in a strict 2-category. `prop_3_11_strong` says only that the structure
  2-cells of the composite data `F.toLaxData.comp G.toLaxData` of two strong morphisms are
  invertible, which holds in any bicategory; with `prop_3_11_lax` it gives the paper's claim that
  strong morphisms are closed under composition.
- **Remark 3.17**: `IsThyRep` (an isomorphism `K(x, E) ≅ K(x, M)^T`, strictly 2-natural in `x`),
  with `rem_3_17_unique`, `rem_3_17_exists` and `rem_3_17_em` (the Eilenberg–Moore object). The
  remark's last sentence, that the universal property of a general `M^T` has an analogous explicit
  description, is not stated on its own: `IsThyRep` gives the universal property of a general
  `M^T`, and the explicit form of (1) and (2) is checked for monads only (`rem_3_17_em`).
- **Remark 4.5 and Lemma 4.6** (`rem_4_5`, `lem_4_6_1`–`lem_4_6_3`) encode isomorphisms of
  categories as above; Lemma 4.6 (1)'s comparison is `Product.kanFunctorLeft`. `rem_4_5` states
  that an isomorphism `LE(d, k) ≅ l\K(K, c)` over `K(K, c)` exists; the paper names it, the
  transposition along `η`, which is the one the proof uses (`LeftExt.toUnder`).
- **Definition 4.9** is `BialgDatum.IsRelativelyAlgebraic`, `IsRelativelyCoalgebraic` and, for a
  theory in a model, `Model.IsRelativelyAlgebraic`, `Model.IsRelativelyCoalgebraic`
  (`UlmerBialgebras/Sec4/DefsRelativelyAlgebraic.lean`). "Their subterminality" is read as in
  Corollary 4.8: `g'` sends each terminal right extension to a subterminal one. The unnumbered
  paragraph after Corollary 4.11, on relatively (co)algebraic data and theories, is checked as
  `after_4_11_creates` (`UlmerBialgebras/Sec4/Statements.lean`) and `after_4_11_algebraic_datum`,
  `after_4_11_coalgebraic_datum`, `after_4_11_theories`
  (`UlmerBialgebras/Sec4/StatementsRelativelyAlgebraic.lean`).
- **Corollary 4.10**: if every left Kan extension of `u_B d` along `k` is absolute, `u_B` strictly
  creates the left Kan extensions of `d` along `k` (the paper's statement: Kan extensions are
  unique up to isomorphism).
- **Example 4.20 (3) for shapes of any size** (`ex_4_20_3_small`): a filtered shape `J` that is
  `u`-small and locally `v`-small, but need not be a category in `Cat.{v, u}`, is created in
  Mathlib's sense, up to isomorphism (`CreatesColimitsOfShape`); the strict creation, for shapes in
  `Cat.{v, u}`, is `ex_4_20_3`.
- **Lemma 5.6** in two parts: `lem_5_6_iso`, the isomorphism `LE(d, k) ≅ Ins(H, id)` over
  `LE(ud, k)` with the preservation clause, and `lem_5_6`, the "in particular". `H` is
  `LeftExt.pushoutStep`; `Ins(H, id)` is Mathlib's `Endofunctor.Algebra H`.
- **Theorem 6.6 (2)** (`thm_6_6_2`): "`U` strictly creates pullbacks" is the strict creation of
  right Kan extensions along `toOne J : J ⟶ 1` for every `J : Cat` equivalent to `WalkingCospan`.

## Notes on particular results

### Corollary 6.11

`UniversalAlgebra.modelCat_barrExact_moduleCat` states it for a commutative von Neumann regular
ring `R`, for `A = Mod_R^op` (affine `R`-schemes) and `A = Mod_R = ModuleCat.{u} R`. `T` is an
equational theory in the language of groups in each sort plus further symbols (`grpExtLanguage`),
containing the translated group axioms; its models are `T.ModelCat`.
`Comon_A^coc` is Mathlib's `CommComon A`, with Fox's cartesian structure.

The proof follows the paper:
- **Reduction** (`modelCat_barrExact_reduction`, through `barrExact_modelCat` and
  `barrExact_cartThy_of_grp`): if `Hopf_A^coc = Grp (CommComon A)` is Barr-exact, so is
  `(Comon_A^coc)^T`. `GrpModels.grpModelEquiv : B^{T_Grp} ≌ (S → Grp B)` identifies group models
  with families of internal groups; Corollary 6.9 (`cor_6_9`) lifts exactness to
  every algebraic extension `T`. The reduction holds for any symmetric monoidal `A` with
  coreflexive equalizers and reflexive coequalizers that the tensor product preserves; it is a
  step of the proof, not a checked statement.
- **`A = Mod_R`, `Mod_R^op`:** cocommutative Hopf algebras over `A` are the models `Mod_R^{T}` of
  the theory of cocommutative Hopf monoids over `Σ_SMon`; their localizations at maximal ideals are
  functors of Theorem 3.22. Lemma 6.10 makes them jointly conservative and exact enough for Lemma
  6.5(3), which reduces exactness to the residue fields
  (`Loc.isBarrExact_grp_commComon_moduleCat`, `Loc.isBarrExact_grp_commComon_moduleCat_op`).
- **The fields**, whose Barr-exactness the paper cites. Both sources are papers on
  semi-abelianness; the formalization proves Barr-exactness, not semi-abelianness (for affine group
  schemes, that is Theorem 3.15 itself). So the proof also proves the cases the paper cites; the
  checked statement is the paper's:
  - affine group schemes (D. Forsman, *On the semi-abelianness of affine group schemes*,
    [arXiv:2602.21060](https://arxiv.org/abs/2602.21060), Theorem 3.15):
    `AffGrp.isBarrExact_affGrp_of_isField` and the library theorem
    `AffineGroupSchemes.isBarrExact_commHopfAlgCat_op`, from Takeuchi's correspondence;
  - cocommutative Hopf algebras (first proved by M. Gran, F. Sterck and J. Vercruysse, *A
    semi-abelian extension of a theorem by Takeuchi*, J. Pure Appl. Algebra 223, 2019): `InternalGroups.isBarrExact_cocommHopf_of_field`, from Newman's correspondence by the route of
    the README's announced results; Newman's categorical bi-ideal map is bijective for every
    internal group of `Comon_k^coc` (`InternalGroups.biIdealMap_bijective_of_field`), being
    conjugate to his algebraic one.
- **The correspondences** used in the field case, with
  `K⁺ = {x ∈ K | ε x = 0}` and the inverse sending `I` to `{x | Δ x - x ⊗ 1 ∈ H ⊗ I}`:
  - **Takeuchi** (*A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
    7, 1972): a commutative Hopf algebra `H` over a field is faithfully flat over each sub-Hopf
    algebra (Theorem 3.1), and `K ↦ K⁺H` is an
    order isomorphism onto the normal Hopf ideals (Theorem 4.3);
  - **Newman** (*A correspondence between bi-ideals and sub-Hopf algebras in cocommutative Hopf
    algebras*, J. Algebra 36, 1975): for `H` cocommutative over a field, `K ↦ H K⁺` is an order
    isomorphism onto the left ideals that are coideals.

### Appendix A

- **Lemma A.3** (`lem_A_3`): every labelled forest has a free enriched category, with hom-object
  `ℓ(p) = ℓ(p_n) ⊗ ⋯ ⊗ ℓ(p_1)` from `a` to `b` for the path `p : a → b`, initial if there is none.
  Composition, identities and edge inclusions are stated, and enriched functors out of it are
  vertex maps with edge maps. It works over any base with an absorbing initial object.
- **Definition A.4** (`def_A_4_isForest`): the linear graphs `0 → ⋯ → n-1` are forests, so the
  linear categories are free in Lemma A.3's sense.
- **Theorem A.5** (`appendix_biDense`; `appendix_linear_biDense` for carriers in any universe): the
  point, the arrows and the three-object linear categories form a bi-dense class. The proof
  (`UlmerBialgebras/AppendixA/Lemmas/LinearDensity.lean`) does not use the further results below.
- **The probes** (`UlmerBialgebras/AppendixA/StatementsA3A5.lean`): enriched functors out of the
  arrow and three-object probes are the target's labelled arrows (`appendix_arrow_classification`)
  and composable pairs of labelled arrows (`appendix_three_classification`), the two cases of
  Lemma A.3 that the appendix uses; and `appendix_linear_biDense`, Theorem A.5 for carriers in any
  universe (`appendix_biDense` is a case).
- **Further results**, proved in `UlmerBialgebras/Implicit/RepresentablesAndProbes.lean`: enriched
  functors out of the point are the target's objects (`appendix_unit_classification`); the
  transformations out of the arrow probe (`appendix_arrow_transformations`); and two larger, weaker
  bi-dense classes, all categories with at most three objects (`appendix_tiny_biDense`) and all
  small enriched categories (`appendix_small_biDense`) (a full sub-2-category containing a bi-dense
  one is bi-dense).
- **Tensor order.** The library composes `Hom(a,b) ⊗ Hom(b,c)`, the paper `Hom(b,c) ⊗ Hom(a,b)`;
  `UlmerBialgebras/AppendixA/DefsReverse.lean` translates through the base's monoidal opposite, with no
  symmetry or braiding.
