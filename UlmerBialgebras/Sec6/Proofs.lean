module

public import UlmerBialgebras.Sec5.Proofs
public import UlmerBialgebras.Sec6.Lemmas.OFSTransfer

/-! # Section 6: Remark 6.2 to Lemma 6.5 (proofs)

Proofs on factorization systems, regularity and exactness.

## Main results

* `UlmerBialgebras.Paper.rem_6_2`: Remark 6.2: a pair of classes `(E, M)` is an orthogonal
  factorization system iff every morphism has an `(E, M)`-factorization, `E ⊥ M`, and both classes
  are closed under retracts.
* `UlmerBialgebras.Paper.thm_6_3_1`: Theorem 6.3 (1): the componentwise classes form the unique
  orthogonal factorization system on a product of categories preserved by the projections.
* `UlmerBialgebras.Paper.thm_6_3_2`, `UlmerBialgebras.Paper.thm_6_3_3`: Theorem 6.3 (2) and (3): if
  `F(E') ⊥ G(M')` (resp. `F(E') ⊥_! G(M')`), the inverse images of `E'` and `M'` form the unique
  orthogonal factorization system on the inserter `Ins(F, G)` (resp. the equifier `Eq(η, θ)`)
  preserved by the forgetful functor.
* `UlmerBialgebras.Paper.def_6_4_regular`, `UlmerBialgebras.Paper.def_6_4_exact`: Definition 6.4:
  Mathlib's regular and Barr-exact categories are the paper's regular and exact categories.
* `UlmerBialgebras.Paper.lem_6_5`: Lemma 6.5: transfer of regularity and exactness along a pullback
  preserving functor reflecting monomorphisms out of a finitely complete category.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Remark 6.2,
  Theorem 6.3, Definition 6.4 and Lemma 6.5
-/

@[expose] public section

universe u v w u' v' w₀ u₁ v₁ u₂ v₂

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-! ## Section 6: factorization systems, regularity, exactness -/

section Sec6

variable {C : Type u} [Category.{v} C]

/-- **Remark 6.2** ([forsman2026syntactic]): an orthogonal factorization system is equivalently a
pair `(E, M)` of classes such that every morphism has an `(E, M)`-factorization, `E ⊥ M`, and both
classes are closed under retracts in the arrow category. -/
theorem rem_6_2 (E M : MorphismProperty C) :
    (∃ S : OFS C, S.E = E ∧ S.M = M) ↔
      ((∀ ⦃x y : C⦄ (f : x ⟶ y), ∃ (z : C) (e : x ⟶ z) (m : z ⟶ y), E e ∧ M m ∧ e ≫ m = f) ∧
        (∀ ⦃x y z w : C⦄ (e : x ⟶ y) (m : z ⟶ w), E e → M m → Orthogonal e m) ∧
        E.IsStableUnderRetracts ∧ M.IsStableUnderRetracts) :=
  ⟨fun ⟨S, hE, hM⟩ => hE ▸ hM ▸ ⟨S.fact, fun _ _ _ _ _ _ he hm => S.orth he hm,
      S.e_isStableUnderRetracts, S.m_isStableUnderRetracts⟩,
    fun ⟨fact, orth, hE, hM⟩ => ⟨OFS.mk' E M fact orth hE hM, rfl, rfl⟩⟩

/-- **Theorem 6.3 (1)** ([forsman2026syntactic]): the product factorization system is the unique one
preserved by the projections. -/
theorem thm_6_3_1 {ι : Type w} {Ci : ι → Type u} [∀ i, Category.{v} (Ci i)] (S : ∀ i, OFS (Ci i)) :
    ∃ P : OFS (∀ i, Ci i),
      (∀ ⦃x y : ∀ i, Ci i⦄ (f : x ⟶ y), P.E f ↔ ∀ i, (S i).E (f i)) ∧
      (∀ ⦃x y : ∀ i, Ci i⦄ (f : x ⟶ y), P.M f ↔ ∀ i, (S i).M (f i)) ∧
      ∀ P' : OFS (∀ i, Ci i),
        (∀ ⦃x y : ∀ i, Ci i⦄ (f : x ⟶ y), P'.E f → ∀ i, (S i).E (f i)) →
        (∀ ⦃x y : ∀ i, Ci i⦄ (f : x ⟶ y), P'.M f → ∀ i, (S i).M (f i)) → P' = P :=
  ⟨prodOFS S, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun P' hE hM => prodOFS_unique S P' hE hM⟩

variable {D : Type u'} [Category.{v'} D]

/-- **Theorem 6.3 (2)** ([forsman2026syntactic]): if `F(E') ⊥ G(M')`, then `(U⁻¹E', U⁻¹M')` is the
unique OFS on `Ins(F, G)` preserved by `U`. -/
theorem thm_6_3_2 (S : OFS C) (F G : C ⥤ D)
    (horth : ∀ ⦃a b c d : C⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      Orthogonal (F.map e) (G.map m)) :
    ∃ P : OFS (CategoryTheory.Inserter F G),
      (∀ ⦃x y : CategoryTheory.Inserter F G⦄ (f : x ⟶ y), P.E f ↔ S.E f.hom) ∧
      (∀ ⦃x y : CategoryTheory.Inserter F G⦄ (f : x ⟶ y), P.M f ↔ S.M f.hom) ∧
      ∀ P' : OFS (CategoryTheory.Inserter F G),
        (∀ ⦃x y : CategoryTheory.Inserter F G⦄ (f : x ⟶ y), P'.E f → S.E f.hom) →
        (∀ ⦃x y : CategoryTheory.Inserter F G⦄ (f : x ⟶ y), P'.M f → S.M f.hom) → P' = P :=
  ⟨insOFS' S F G horth, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ hE hM => OFS.ext_of_le (fun _ _ _ h => hE _ h) (fun _ _ _ h => hM _ h)⟩

/-- **Theorem 6.3 (3)** ([forsman2026syntactic]): if `F(E') ⊥_! G(M')`, the equifier carries a
unique OFS `(E⁻¹E', E⁻¹M')` preserved by its inclusion. -/
theorem thm_6_3_3 (S : OFS C) {F G : C ⥤ D} (η θ : F ⟶ G)
    (horth : ∀ ⦃a b c d : C⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 (F.map e) (G.map m)) :
    ∃ P : OFS (CategoryTheory.Equifier η θ),
      (∀ ⦃x y : CategoryTheory.Equifier η θ⦄ (f : x ⟶ y), P.E f ↔ S.E f.hom) ∧
      (∀ ⦃x y : CategoryTheory.Equifier η θ⦄ (f : x ⟶ y), P.M f ↔ S.M f.hom) ∧
      ∀ P' : OFS (CategoryTheory.Equifier η θ),
        (∀ ⦃x y : CategoryTheory.Equifier η θ⦄ (f : x ⟶ y), P'.E f → S.E f.hom) →
        (∀ ⦃x y : CategoryTheory.Equifier η θ⦄ (f : x ⟶ y), P'.M f → S.M f.hom) → P' = P :=
  ⟨equifOFS' S η θ horth, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ hE hM => OFS.ext_of_le (fun _ _ _ h => hE _ h) (fun _ _ _ h => hM _ h)⟩

/-- **Definition 6.4, regularity** ([forsman2026syntactic]): Mathlib's regular categories
(`CategoryTheory.Regular`: finite limits, coequalizers of kernel pairs, and regular epimorphisms
stable under pullback) are the paper's: categories with finite limits and an orthogonal
factorization system `(E, M)` with `M` the monomorphisms and `E` stable under pullback. -/
theorem def_6_4_regular :
    Regular C ↔ HasFiniteLimits C ∧ ∃ S : OFS C,
      S.M = MorphismProperty.monomorphisms C ∧ S.E.IsStableUnderBaseChange := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := h.exists_ofs
    exact ⟨h.hasFiniteLimits, S, hS, by rw [S.e_eq_extremalEpi hS]; exact h.stable⟩
  · rintro ⟨hl, S, hS, hst⟩
    have hE : (extremalEpi C).IsStableUnderBaseChange := by rwa [← S.e_eq_extremalEpi hS]
    exact Regular.of_ofs ⟨S, hS⟩ hE

/-- **Definition 6.4, exactness** ([forsman2026syntactic]): Barr-exact categories
(`CategoryTheory.BarrExact`: regular, with every Mathlib equivalence relation effective) are the
paper's exact categories: regular categories in which every internal equivalence relation (a
jointly monomorphic pair `r, s : R ⇉ c` inducing an equivalence relation on each `Hom(x, c)`,
`UlmerBialgebras.IsEquivRel`) is the kernel pair of some morphism. -/
theorem def_6_4_exact :
    BarrExact C ↔ Regular C ∧ ∀ ⦃R c : C⦄ (r s : R ⟶ c), IsEquivRel r s →
      ∃ (d : C) (f : c ⟶ d), IsKernelPair f r s := by
  constructor
  · intro h
    exact ⟨h.toRegular, fun _ _ _ _ hrs => BarrExact.exists_isKernelPair_of_isEquivRel hrs⟩
  · rintro ⟨_, h⟩
    exact BarrExact.mk' fun p₁ p₂ _ =>
      h p₁ p₂ ((isEquivRel_iff_isEquivalenceRelation p₁ p₂).2 inferInstance)

/-- **Lemma 6.5** ([forsman2026syntactic]): transfer of regularity and exactness along a pullback
preserving functor reflecting monomorphisms out of a finitely complete category. As in the paper,
`E'` is the class of extremal epimorphisms of `C` (Mathlib's `ExtremalEpi`) and `M'` the class of
monomorphisms; `C` is not assumed to have pullbacks. -/
theorem lem_6_5 {Dc : Type u'} [Category.{v'} Dc] [HasFiniteLimits Dc] (U : Dc ⥤ C)
    [PreservesLimitsOfShape WalkingCospan U]
    (hmono : ∀ ⦃x y : Dc⦄ (f : x ⟶ y), Mono (U.map f) → Mono f) :
    -- (1)
    ((∃ S : OFS Dc, (∀ ⦃x y : Dc⦄ (f : x ⟶ y), S.E f ↔ ExtremalEpi (U.map f)) ∧
        (∀ ⦃x y : Dc⦄ (f : x ⟶ y), S.M f ↔ Mono (U.map f))) →
      MorphismProperty.IsStableUnderBaseChange
        (fun _ _ f => ExtremalEpi f : MorphismProperty C) →
      Regular Dc) ∧
    -- (2)
    (HasCoequalizersOfKernelPairs Dc → U.ReflectsIsomorphisms →
      (∀ ⦃x y : Dc⦄ (f : x ⟶ y), Nonempty (RegularEpi f) → Nonempty (RegularEpi (U.map f))) →
      Regular C → Regular Dc) ∧
    -- (3)
    ((∀ ⦃R x : Dc⦄ (r s : R ⟶ x), IsEquivalenceRelation r s →
        HasCoequalizer r s ∧ PreservesColimit (parallelPair r s) U) →
      U.ReflectsIsomorphisms → BarrExact C → BarrExact Dc) := by
  obtain ⟨-, h2, h3⟩ := regular_exact_transfer_of_preservesPullbacks U hmono
  refine ⟨?_, fun hc hcons hreg hC =>
      h2 hc hcons hreg hC, fun hce hcons hC =>
    (h3 (fun _ _ r s hrs =>
      hce r s ((isEquivRel_iff_isEquivalenceRelation r s).1 hrs)) hcons
      (hC))⟩
  rintro ⟨S, hE, hM⟩ hst
  have hSM : S.M = MorphismProperty.monomorphisms Dc := by
    ext x y f
    rw [hM f, MorphismProperty.monomorphisms.iff]
    exact ⟨hmono f, fun _ => inferInstance⟩
  refine Regular.of_ofs ⟨S, hSM⟩ ?_
  rw [← S.e_eq_extremalEpi hSM]
  constructor
  intro X Y Y' T f g f' g' sq hg
  exact (hE g').2 (hst.of_isPullback (sq.map U) ((hE g).1 hg))

end Sec6

end UlmerBialgebras.Paper
