# Challenge and solution for *A Syntactic Approach to Ulmer's Bialgebras*

This file is for a reader who checks that the Lean statements say what the paper says: what to
read, what remains to check, how to read the Lean, and every difference from the paper.

A *checked statement* is one listed in the Comparator's configuration. Lean's
[Comparator](https://github.com/leanprover/comparator) and the two scripts below check its proof.
Each is written twice: with `sorry` (Lean's placeholder for "proof omitted") in place of the proof,
the copy to read, and with the proof.

| Path | Role |
|---|---|
| `UlmerBialgebras/Paper/Sec*.lean`, `UlmerBialgebras/Paper/Appendix.lean` | The paper's numbered results, with `sorry`. **Review these.** |
| `UlmerBialgebras/Paper/AppendixA3A5.lean` | Appendix A's auxiliary results. |
| `UlmerBialgebras/Paper/*Defs*.lean` | The definitions the statements need that the library lacks or has in another form. **Review these.** |
| `UlmerBialgebras/Proofs/` | The same statements with proofs. Only the proofs may differ. |
| `comparator.all.json` | The checked statements (`theorem_names`) and the three axioms their proofs may use: `propext`, `Quot.sound`, `Classical.choice`. |
| `scripts/check_compiled_types.lean` | Checks that each checked statement has exactly the same elaborated type in the proof files (`UlmerBialgebras/Proofs/`) as in the statement files (`UlmerBialgebras/Paper/`). |
| `scripts/check_axioms.py` | Lists the axioms that the proof of each checked statement uses. |
| `UlmerBialgebras/`, `Foundations/` | The library, whose definitions the statements use (item 3 below). |

## Status

- There are **125 checked statements**. All 125 are proved with the permitted axioms.
- The author reviewed every definition and statement against the paper; approvals and known deviations are recorded in `docs/STATE.yml`.

## What a reviewer has to check

The proofs need not be read. You can review the statement files on their own: the checks above
guarantee that the proof files prove exactly the same statements, with the three allowed axioms.
Three things remain:

1. **The statements** in `UlmerBialgebras/Paper/Sec*.lean` and `UlmerBialgebras/Paper/Appendix.lean` say what the paper says (differences: see below).
2. **The definitions in `UlmerBialgebras/Paper/*Defs*.lean`** say what the paper says:
   - bialgebraic data and the predicates of Sections 4–7 (`IsMonadic2`, `HasUniqueLiftedOFS`,
     `IsBiDense`, the `A`-properties): `UlmerBialgebras/Paper/Sec3Defs.lean`, `UlmerBialgebras/Paper/Sec7Defs.lean`,
     `UlmerBialgebras/Paper/Sec4Defs2.lean`, `UlmerBialgebras/Paper/Sec5Defs2.lean`, `UlmerBialgebras/Paper/Sec6Defs2.lean`;
   - Remark 4.5, Lemmas 4.6 and 5.6, Definition 4.9: `UlmerBialgebras/Paper/Sec4DefsExt.lean`,
     `UlmerBialgebras/Paper/Sec5DefsKanIns.lean`, `UlmerBialgebras/Paper/Sec4DefsRelativelyAlgebraic.lean`;
   - Remarks 3.17 and 3.2: `UlmerBialgebras/Paper/Sec3DefsMonadAlgObject.lean`,
     `UlmerBialgebras/Paper/Sec3DefsTransposedDatum.lean`;
   - Examples 3.19 and 3.20, classical equational theories: `UlmerBialgebras/Paper/Sec3DefsMonModel.lean`,
     `UlmerBialgebras/Paper/Sec3DefsHopfModel.lean`, `UlmerBialgebras/Paper/Sec3DefsLaxLimit.lean`, `UlmerBialgebras/Paper/Sec5DefsCart.lean`,
     `UlmerBialgebras/Paper/Sec6DefsAlgTheory.lean`;
   - monoids, commutative monoids and groups, the language of groups with further symbols, the
     translation of `Σ_Cart`-theories: `UlmerBialgebras/Paper/Sec6DefsClassical.lean`,
     `UlmerBialgebras/Paper/Sec6DefsTheoryMorphism.lean`; many-sorted
     languages, their models, theory morphisms and the translation to first-order logic are in
     `UlmerBialgebras/UniversalAlgebra/`;
   - `Σ_A` of a bicategory and the model of a pseudofunctor (Examples 3.4, 3.9, 3.12):
     `UlmerBialgebras/Paper/Sec3DefsPsFun.lean`;
   - the mates of a lax morphism's structure 2-cells, the identity lax data:
     `UlmerBialgebras/Paper/Sec5DefsDoctrinal.lean`;
   - Lemma 6.10 and Corollary 6.11: `UlmerBialgebras/Paper/Sec6DefsGrp.lean`, `UlmerBialgebras/Paper/Sec6DefsHopf.lean`,
     `UlmerBialgebras/Paper/Sec3DefsLoc.lean`, `UlmerBialgebras/Paper/Sec6DefsLoc.lean`;
   - Hofstra–Karvonen bi-density: `UlmerBialgebras/Paper/Sec7DefsSec7Variant.lean`; Appendix A: `DefsAppendix*.lean`.
3. **The library definitions** the statements use say what the paper says. The main ones:
   - 2-categories: Mathlib's `Bicategory`, with `Bicategory.Strict` only where needed; `CAT` is
     `CategoryTheory.Cat.bicategory`;
   - PIE limits: `Product`, `Inserter`, `Equifier`, `PIEComplete`, `Ins`, `Equif`;
   - syntax and models: `TwoSig`, `OneSig`, `Theory`, `Model`, `LaxMor`, `OplaxMor`, `sigObj` and
     `thyObj` with the path evaluation `pathCell`, and Lemma 3.21's `LaxMor.sigMor` and
     `OplaxMor.sigMor`;
   - Kan extensions: `LeftExt`, `RightExt` and the predicates of `UlmerBialgebras/Kan/Kan.lean`;
   - factorization and exactness: `OFS`, `Orthogonal`, `IsEquivRel` (only in `def_6_4_exact`), and
     `CategoryTheory.BarrExact` (`ExactCategory.lean`), defined here despite its namespace;
   - adjunctions and density: Mathlib's `Bicategory.Adjunction`, `RelLeftAdjoint`, `AHomFamily`,
     `IsACellDense` (in any bicategory);
   - the example models `MonEx` and `FieldEx`.

## How to read the Lean

Every statement in `UlmerBialgebras/Paper/` ends with `:= sorry`: it says what `UlmerBialgebras/Proofs/` must prove.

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
  repository's `CategoryTheory.BarrExact` (regular, with every equivalence relation effective). The
  paper uses orthogonal factorization systems; the checked statements `def_6_4_regular` and
  `def_6_4_exact` show the definitions agree. **Extremal epimorphisms** (Lemma 6.5 (1)) are
  Mathlib's `ExtremalEpi`.
- **Sizes:**
  - statements about `CAT` (Section 2) use `Cat.{v, max u v}` (small and locally small large
    categories); models in `CAT` take objects and morphisms in independent universes
    (`Cat.{v, u}` or `Cat.{v, max u v}`), so `Set = Type v` and `ModuleCat.{u} R` are instances;
  - in the syntax, signatures, sorts, symbols and equations are types in `Type`;
  - `PIEComplete.{s}` (PIE-complete_s) means chosen products indexed by `Type s`
    (`HasChosenProductsOfSize.{s}`) and chosen finite products, inserters and equifiers; `M^σ` and
    `M^T` take products of three independent sizes;
  - Section 7's `A`-properties (`IsAComplete`, `IsAAccessibleObj`, …) take a size `w₀` independent
    of `K`'s universes: the paper's "small" means its universe of sets, while `K(a, c)` is large
    and locally small, and measuring by the universe of 2-cells would make every complete
    hom-category a preorder (Freyd).

## How the statements compare with the paper

Every checked statement and definition was compared with the paper and with Mathlib. Each
difference is below; `docs/STATE.yml` lists them per statement, citing these sections.

### Assumptions and generalizations

No statement assumes more than the paper, or applies to fewer objects, except
`thm_5_11_acc_cardinal` (see *Refinements checked next to the paper's statements*). Section 3's
models live in a 2-category `K` with chosen finite products (`[HasChosenFinProducts K]`); the paper
assumes finite products in `K` too when it defines a `Σ`-model, Examples 3.9 and 3.12 included.

More general than the paper:
- **In any bicategory**, not only a strict 2-category:
  Lemma 3.18 (3.2) and (3.3) (`lem_3_18_1`, `lem_3_18_2`); Proposition 3.11
  for strong morphisms (`prop_3_11_strong`); Remark 4.5 (`rem_4_5`); Lemma 4.6 (`lem_4_6_1`,
  `lem_4_6_2`, `lem_4_6_3`); Theorem 4.7 (`thm_4_7_1_preserves`, `thm_4_7_1_creates`,
  `thm_4_7_1_quotient`, `thm_4_7_2_left`, `thm_4_7_2_right`, `thm_4_7_3_left`, `thm_4_7_3_right`);
  Lemma 5.2 and Corollary 5.3 (`lem_5_2`, `cor_5_3`); Lemma 5.6 (`lem_5_6`, `lem_5_6_iso`);
  Theorem 7.4 (`thm_7_4`); Section 7.1's Yoneda lemma (`yoneda_biDense`); and the comparison with
  Hofstra–Karvonen bi-density (`isBiDense_iff_isBiDense_fullSubBicatι`). Corollaries 4.8 and 4.10
  require a strict 2-category: they create along `u_B = e ≫ u`, whose two halves of the lift agree
  on the nose in a strict 2-category.
- **Example 3.20 (2)**: `ex_3_20_2` takes any `[Category.{v} C]` on `C : Type (max u v)`, so it
  applies to `ModuleCat.{u} R`.
- **Corollaries 5.8 and 5.9** do not bound the number of equations (the proof removes duplicates);
  **Example 4.20 (2)** does not assume `[Nontrivial K]`; **Lemma 4.6 (1) and Theorem 4.7 (1)**
  allow products indexed by a type in any universe.

### Size migration

These statements take independent universes, so that large categories such as `Set` and
`ModuleCat.{u} R` are instances, and signatures and products of any size. `docs/STATE.yml`
notes each with `size: … (CHALLENGE.md, *Size migration*)`. This is information, not a deviation:
the paper does not handle sizes, so a statement whose only difference from the paper is size has
fidelity `exact`, and `stronger` is kept for mathematical strengthenings.
- **Independent universes** (`Cat.{v, max u v}`): Corollaries 4.13–4.15 and 4.17, Theorems 4.19,
  5.7 and 6.6, Corollaries 6.7–6.8.
- **Signatures in any universes** (`TwoSig.{u₁, u₂, u₃}`): 3.11, 3.15, 3.18, 3.21–3.23.
- **Products**: `ex_2_3_1` has products of any size `w`. Proposition 3.11 asks for chosen finite
  products, as the paper does. Examples 3.20 (1) and (4) are stated in general.
- **Example 4.20 (1)–(3)** (`ex_4_20_1_coeq`, `ex_4_20_1_eq`, `ex_4_20_2_pushout`,
  `ex_4_20_2_pullback`, `ex_4_20_3`) take any `[Category.{v} C]`, with `Cat.{v, u}`'s products,
  inserters and equifiers as instance arguments; a shape of a kind (pushout, pullback, …) is any
  `J : Cat.{v, u}` equivalent to the standard one, as in `ex_4_20_general`.
- **Corollary 5.8** (`cor_5_8`): in `Cat.{v, u}`, for signatures in any universes
  (`TwoSig.{t₁, t₂, t₃}`) and sorts, symbols and equations in independent universes; size bounds
  are compared after `Cardinal.lift`, which moves cardinals to a common universe.
- **Corollary 5.9** (`modelCat_monadic`, `modelCat_strictlyCreates`) takes `C` in independent
  universes, so it applies to `Set`, and no instance argument on `Cat`.
- **Corollary 6.9**, `restrictFn` (`UlmerBialgebras/Paper/Sec6Defs2.lean`) and `LaxLimit.ThyObj`
  (`UlmerBialgebras/Paper/Sec3DefsLaxLimit.lean`) take signatures in any universes.
- **Instance arguments**: `cor_5_8` and `LaxLimit.ThyObj` take `Cat.{v, u}`'s products, inserters
  and equifiers; `cor_6_9`, in `Cat.{v, max u v}`, takes only the three product instances, with
  the library's inserters and equifiers (`catPIEComplete`).
- **Corollary 3.24** (`cor_3_24`) holds in any universes, through Corollary 3.23 (1) as in the paper
  (`MonEx.exists_monFunctor_of_laxMonoidal`, `UlmerBialgebras/Proofs/Sec3/MonoidalLaxInduced.lean`).
- **Lemma 6.10** (`lem_6_10`) is stated for `ModuleCat.{u} R` (`Loc.modCatModel R`, in
  `Cat.{u, u + 1}`).
- **Corollary 6.11**: `modelCat_barrExact_reduction` takes `A` in independent universes, and
  `modelCat_barrExact_moduleCat` is stated for `ModuleCat.{u} R`.

### Stronger than the paper

- **Example 2.3 (2)**: `ex_2_3_2_prod_lift`, the functor `X ⥤ ∀ i, C i` induced by accessible
  functors `X ⥤ C i`, is accessible without the `C i` and `X` being accessible.
- **Examples 3.4, 3.9 and 3.12**: for a bicategory `A` and pseudofunctors `A → K`, in Mathlib's
  notions (the paper: a small 2-category, strict 2-functors); `Σ_A` needs no chosen products.
  Definitions in `UlmerBialgebras/Paper/Sec3DefsPsFun.lean`, statements in `UlmerBialgebras/Paper/Sec3ExBicat.lean`
  (`ex_3_12_lax_bicat`, `ex_3_12_oplax_bicat`).
- **Example 3.20 (2)** (`ex_3_20_2`): braided suffices (the paper: symmetric).
- **Example 4.20**: each statement assumes only what it needs of the paper's complete and
  cocomplete symmetric monoidal closed category whose `⊗` preserves finite limits.
- **Corollary 5.9** (`modelCat_strictlyCreates`): in the clause that `U` strictly creates countable
  sifted colimits, only the shape's objects must be countable (the paper's shapes also have
  countably many morphisms).
- **Lemma 3.18 (3.3)** (`lem_3_18_2`): any substitution between arbitrary contexts, in any
  environment (the paper evaluates at `M_0`).
- **Corollary 7.5** (`cor_7_5`): any bicategory with a bi-dense class `A` (the paper: a
  PIE-complete strict 2-category).
- **Corollary 5.3 (in particular)** (`cor_5_3_bialg`): any strict 2-category, without chosen
  inserters or equifiers.
- **Theorem 6.6 (3)**: `thm_6_6_3_coeq`, the clause that `U` strictly creates coequalizers of
  kernel pairs, needs no terminal object in `Bialg(B)`.
- **Corollary 6.9** (`cor_6_9`): the maps of the sub-signature's symbols and equations may be
  non-injective.
- **Lemma 6.10** (`lem_6_10`): joint conservativity and preservation for every family of lifts of
  the localizations, not only the induced one.
- **Corollary 6.11** also proves the case the paper cites from Gran, Sterck and Vercruysse,
  `Hopf_k^coc` Barr-exact for every field `k`, and `modelCat_barrExact_reduction` takes any
  symmetric monoidal `A`. At the author's request, `modelCat_barrExact_moduleCat` also states local
  presentability, of the models in `Comon^coc(Mod_R)` and of the opposite of the models in
  `Comon^coc(Mod_R^op)` (the `T`-comodels in commutative `R`-algebras), for `u`-small sorts and
  function symbols.
- **Definition A.4** (`def_A_4_isForest`) also covers the linear graph with `n = 0`.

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
  (`UlmerBialgebras/Paper/Sec3DefsTransposedDatum.lean`).
- **Examples 3.20 (1), (2), (4)**: "`M^T` is the category of monoids (Hopf monoids, monad algebras,
  commutative monoids)" is an isomorphism over `C` with Mathlib's `Mon C`, `Hopf C`, `T.Algebra`,
  `CommMon C`.
- **Example 3.20 (1) for any `Σ_Mon`-model** (`ex_3_20_1_magma`, `ex_3_20_1_iff`): `M^σ`'s objects
  are pointed magmas `(x, m, e)`, in `M^T` exactly when associativity and the unit laws hold
  (notation: `UlmerBialgebras/Paper/Sec3DefsMonModel.lean`). Some components use `eqToHom`, a cast along an equality
  of objects that Lean does not see as definitional.
- **Proposition 3.11** for lax morphisms uses the paper's composite (`LaxData.comp`).
- **Remark 3.17**: `IsThyRep` (an isomorphism `K(x, E) ≅ K(x, M)^T`, strictly 2-natural in `x`),
  with `rem_3_17_unique`, `rem_3_17_exists` and `rem_3_17_em` (the Eilenberg–Moore object).
- **Remark 4.5 and Lemma 4.6** (`rem_4_5`, `lem_4_6_1`–`lem_4_6_3`) encode isomorphisms of
  categories as above; Lemma 4.6 (1)'s comparison is `Product.kanFunctorLeft`.
- **Definition 4.9**: `BialgDatum.IsRelativelyAlgebraic`, `IsRelativelyCoalgebraic`
  (`UlmerBialgebras/Paper/Sec4DefsRelativelyAlgebraic.lean`); the checked consequences are in
  `UlmerBialgebras/Paper/Sec4RelativelyAlgebraic.lean`.
- **Corollary 4.10**: if every left Kan extension of `u_B d` along `k` is absolute, `u_B` strictly
  creates the left Kan extensions of `d` along `k` (the paper's statement: Kan extensions are
  unique up to isomorphism).
- **Lemma 5.6** in two parts: `lem_5_6_iso`, the isomorphism `LE(d, k) ≅ Ins(H, id)` over
  `LE(ud, k)` with the preservation clause, and `lem_5_6`, the "in particular". `H` is
  `LeftExt.pushoutStep`; `Ins(H, id)` is Mathlib's `Endofunctor.Algebra H`.
- **Theorem 6.6 (2)** (`thm_6_6_2`): "`U` strictly creates pullbacks" is the strict creation of
  right Kan extensions along `toOne J : J ⟶ 1` for every `J : Cat` equivalent to `WalkingCospan`.
- **Theorems 7.6 and 7.7**: the paper states all the conclusions of each theorem under the same
  hypotheses, with the bi-density of `𝒜` fixed for all of Section 7. The (co)monadicity clauses
  are the separate statements `thm_7_6_monadic` and `thm_7_7_monadic`, which keep these
  hypotheses. The other clauses do not use all of them, so an assumption is removed:
  - `thm_7_6` (Kan extensions, cocompleteness) assumes neither bi-density nor the right Kan
    extensions; the paper's proof of that part cites Lemma 5.6 alone;
  - `thm_7_7` (accessibility, local presentability) does not assume bi-density: only the
    monadicity and comonadicity conclusions use it.

## Notes on particular results

### Corollary 6.11

`UniversalAlgebra.modelCat_barrExact_moduleCat` states it for a commutative von Neumann regular
ring `R`, for `A = Mod_R^op` (affine `R`-schemes) and `A = Mod_R = ModuleCat.{u} R`. `T` is an
equational theory in the language of groups in each sort plus further symbols (`grpExtLanguage`),
containing the translated group axioms; its models are `T.ModelCat`.
`Comon_A^coc` is Mathlib's `CommComon A`, with Fox's cartesian structure. The checked statements are
not proved from the separate `Σ_Cart` form `grpExt_barrExact_moduleCat` (`UlmerBialgebras/Proofs/Sec6/Sec6Hopf.lean`).

The proof follows the paper:
- **Reduction** (`modelCat_barrExact_reduction`, through `barrExact_modelCat` and
  `barrExact_cartThy_of_grp`): if `Hopf_A^coc = Grp (CommComon A)` is Barr-exact, so is
  `(Comon_A^coc)^T`. `GrpModels.grpModelEquiv : B^{T_Grp} ≌ (S → Grp B)` identifies group models
  with families of internal groups; Corollary 6.9 (`barrExact_thyObj_of_restrict`) lifts exactness
  to every algebraic extension `T`.
- **`A = Mod_R`, `Mod_R^op`:** cocommutative Hopf algebras over `A` are the models `Mod_R^{T}` of
  the theory of cocommutative Hopf monoids over `Σ_SMon`; their localizations at maximal ideals are
  functors of Theorem 3.22. Lemma 6.10 makes them jointly conservative and exact enough for Lemma
  6.5(3), which reduces exactness to the residue fields
  (`Loc.isBarrExact_grp_commComon_moduleCat`, `Loc.isBarrExact_grp_commComon_moduleCat_op`).
- **The fields**, whose Barr-exactness the paper cites. Both sources are papers on
  semi-abelianness; the formalization proves Barr-exactness, not semi-abelianness (for affine group
  schemes, that is Theorem 3.15 itself):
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
  (`UlmerBialgebras/Proofs/Appendix/AppendixLinearDensity.lean`) does not use the auxiliary results below.
- **Auxiliary checked statements** (`UlmerBialgebras/Paper/AppendixA3A5.lean`): enriched functors out of the point,
  arrow and three-object probes are the target's objects, labelled arrows and composable pairs;
  the arrow transformations; `appendix_linear_biDense` (`appendix_biDense` is a case); and two
  larger, weaker bi-dense classes, all categories with at most three objects and all small enriched
  categories (a full sub-2-category containing a bi-dense one is bi-dense).
- **Tensor order.** The library composes `Hom(a,b) ⊗ Hom(b,c)`, the paper `Hom(b,c) ⊗ Hom(a,b)`;
  `UlmerBialgebras/Paper/AppendixDefsReverse.lean` translates through the base's monoidal opposite, with no
  symmetry or braiding.
