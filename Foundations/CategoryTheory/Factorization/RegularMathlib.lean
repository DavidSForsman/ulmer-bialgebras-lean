module

public import Foundations.CategoryTheory.Factorization.ExactCategory
public import Foundations.CategoryTheory.Factorization.StableRegularOFS
public import Foundations.CategoryTheory.Factorization.RegularCharacterization

/-!
# The paper's regular and exact categories are Mathlib's

Definition 6.4 of the paper defines regular and exact categories through an orthogonal
factorization system. This file characterizes Mathlib's regular categories
(`CategoryTheory.Regular`) and the Barr-exact ones (`CategoryTheory.BarrExact`) in that form, and
proves the transfer criterion `UlmerBialgebras.regular_of_faithful`.

## Main results

* `UlmerBialgebras.isEquivRel_iff_isEquivalenceRelation`: with pullbacks, the paper's internal
  equivalence relations are Mathlib's;
* `CategoryTheory.BarrExact.regular`, `CategoryTheory.BarrExact.effective`,
  `CategoryTheory.BarrExact.of_effective`: a Barr-exact category is a regular one in which every
  internal equivalence relation in the paper's sense is effective;
* `UlmerBialgebras.regular_of_faithful`: a criterion for regularity along a faithful functor.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 6.4
* [M. Barr, *Exact Categories*][Ba]
-/

@[expose] public section

universe v u

namespace UlmerBialgebras

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C]

/-- A Mathlib equivalence relation is an internal equivalence relation in the paper's sense. -/
lemma EquivalenceRelation.isEquivRel {R X : C} {p₁ p₂ : R ⟶ X} (e : EquivalenceRelation p₁ p₂) :
    IsEquivRel p₁ p₂ where
  jointly_mono a b h₁ h₂ := e.right_cancellation a b h₁ h₂
  refl f := ⟨f ≫ e.r, by simp, by simp⟩
  symm d := ⟨d ≫ e.s, by rw [Category.assoc, e.symmetry₁], by rw [Category.assoc, e.symmetry₂]⟩
  trans d d' hdd' := ⟨PullbackCone.IsLimit.lift e.isLimit d d' hdd' ≫ e.t,
    by rw [Category.assoc, e.transitivity₁, ← Category.assoc, PullbackCone.IsLimit.lift_fst],
    by rw [Category.assoc, e.transitivity₂, ← Category.assoc, PullbackCone.IsLimit.lift_snd]⟩

/-- With pullbacks, an internal equivalence relation in the paper's sense is a Mathlib
equivalence relation (Mathlib asks for a limiting pullback cone for transitivity). -/
noncomputable def IsEquivRel.equivalenceRelation [HasPullbacks C] {R X : C} {p₁ p₂ : R ⟶ X}
    (h : IsEquivRel p₁ p₂) : EquivalenceRelation p₁ p₂ where
  right_cancellation _ a b h₁ h₂ := h.jointly_mono a b h₁ h₂
  r := h.diagonal.choose
  reflexivity₁ := h.diagonal.choose_spec.1
  reflexivity₂ := h.diagonal.choose_spec.2
  s := h.involution.choose
  symmetry₁ := h.involution.choose_spec.1
  symmetry₂ := h.involution.choose_spec.2
  c := PullbackCone.mk (pullback.fst p₂ p₁) (pullback.snd p₂ p₁) pullback.condition
  isLimit := pullbackIsPullback p₂ p₁
  t := (h.trans (pullback.fst p₂ p₁) (pullback.snd p₂ p₁) pullback.condition).choose
  transitivity₁ :=
    (h.trans (pullback.fst p₂ p₁) (pullback.snd p₂ p₁) pullback.condition).choose_spec.1
  transitivity₂ :=
    (h.trans (pullback.fst p₂ p₁) (pullback.snd p₂ p₁) pullback.condition).choose_spec.2

/-- With pullbacks, the paper's internal equivalence relations are exactly Mathlib's equivalence
relations. -/
lemma isEquivRel_iff_isEquivalenceRelation [HasPullbacks C] {R X : C} (p₁ p₂ : R ⟶ X) :
    IsEquivRel p₁ p₂ ↔ IsEquivalenceRelation p₁ p₂ :=
  ⟨fun h => h.equivalenceRelation.isEquivalenceRelation,
    fun ⟨⟨e⟩⟩ => EquivalenceRelation.isEquivRel e⟩

/-! ## Definition 6.4 for exact categories -/

/-- **Definition 6.4, an exact category is regular.** -/
theorem _root_.CategoryTheory.BarrExact.regular (h : BarrExact C) : Regular C := h.toRegular

/-- **Definition 6.4, effectiveness:** in a Barr-exact category every internal equivalence
relation in the paper's sense is the kernel pair of its coequalizer. -/
theorem _root_.CategoryTheory.BarrExact.effective (h : BarrExact C) {R c : C} (r s : R ⟶ c)
    (hrs : IsEquivRel r s) :
    ∃ (d : C) (f : c ⟶ d) (hk : IsKernelPair f r s), Nonempty (IsColimit (Cofork.ofπ f hk.w)) := by
  have := h
  have := (isEquivRel_iff_isEquivalenceRelation r s).1 hrs
  obtain ⟨e⟩ := (BarrExact.isEffectiveEquivalenceRelation r s).nonempty_effectiveEquivalenceRelation
  exact ⟨e.B, e.π, e.isKernelPair, ⟨e.isCoequalizer⟩⟩

/-- **Definition 6.4 gives the Barr-exact categories:** a regular category in which every
internal equivalence relation in the paper's sense is the kernel pair of a morphism is
Barr-exact. -/
theorem _root_.CategoryTheory.BarrExact.of_effective (hreg : Regular C)
    (heff : ∀ {R c : C} (r s : R ⟶ c), IsEquivRel r s →
      ∃ (d : C) (f : c ⟶ d) (hk : IsKernelPair f r s), Nonempty (IsColimit (Cofork.ofπ f hk.w))) :
    BarrExact C := by
  have := hreg
  refine BarrExact.mk' fun p₁ p₂ _ => ?_
  obtain ⟨d, f, hk, -⟩ := heff p₁ p₂ ((isEquivRel_iff_isEquivalenceRelation p₁ p₂).2 inferInstance)
  exact ⟨d, f, hk⟩

/-- In a Barr-exact category, every internal equivalence relation in the paper's sense is the
kernel pair of some morphism. -/
lemma BarrExact.exists_isKernelPair_of_isEquivRel [BarrExact C] {R X : C} {p₁ p₂ : R ⟶ X}
    (h : IsEquivRel p₁ p₂) : ∃ (Y : C) (f : X ⟶ Y), IsKernelPair f p₁ p₂ := by
  have := (isEquivRel_iff_isEquivalenceRelation p₁ p₂).1 h
  exact BarrExact.exists_isKernelPair p₁ p₂

/-! ## A criterion for regularity -/

section Criteria

variable {A : Type*} [Category A]

/-- **Regularity criterion.** If `U : A ⥤ C` is faithful and preserves finite limits, `A`
has finite limits, `C` is regular, and `S` is an orthogonal factorization system on `A`
whose right class consists of the morphisms sent by `U` to monomorphisms and whose left
class consists of the morphisms sent by `U` to extremal epimorphisms, then `A` is
regular. -/
theorem regular_of_faithful (U : A ⥤ C) [U.Faithful] [HasFiniteLimits A]
    [PreservesFiniteLimits U] (hC : Regular C) (S : OFS A)
    (hM : ∀ ⦃x y : A⦄ (f : x ⟶ y), S.M f ↔ Mono (U.map f))
    (hE : ∀ ⦃x y : A⦄ (f : x ⟶ y), S.E f ↔ extremalEpi C (U.map f)) :
    Regular A := by
  have hMmono : S.M = MorphismProperty.monomorphisms A := by
    ext x y f
    rw [hM f]
    constructor
    · intro h; exact U.mono_of_mono_map h
    · intro h
      have : Mono f := h
      infer_instance
  have hSE : S.E = extremalEpi A := S.e_eq_extremalEpi hMmono
  refine Regular.of_ofs ⟨S, hMmono⟩ ⟨?_⟩
  intro X Y Y' Z f g f' g' sq hg
  rw [← hSE] at hg ⊢
  rw [hE] at hg ⊢
  exact hC.stable.of_isPullback (sq.map U) hg

end Criteria

end UlmerBialgebras
