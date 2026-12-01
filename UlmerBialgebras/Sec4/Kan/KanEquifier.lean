module

public import UlmerBialgebras.Sec4.Kan.Kan
public import UlmerBialgebras.Sec2.Basic.HomCat

/-!
# Theorem 4.7 (3): lifting Kan extensions along an equifier

This file proves part (3) of Theorem 4.7 of *A Syntactic Approach to Ulmer's Bialgebras*:
the canonical 1-cell `e : Eq(η, θ) → a` out of an equifier of `η, θ : f ⟹ g : a → b`
strictly creates those left Kan extensions whose quotient initiality is preserved by `f`.

The proof is organized around the fact that post-composition with `e`,
`Bicategory.LeftExtension.whiskering E.e`, is a **fully faithful** functor
(`UlmerBialgebras.Equifier.push_full`, `UlmerBialgebras.Equifier.push_faithful`), so that it
reflects initial objects; the only real work is to show that an initial left extension of `d ≫ e`
along `k` equifies `η` and `θ` and hence lifts through the equifier.

The right Kan case is the left Kan case in `K^co` (`UlmerBialgebras/Sec4/Kan/CoKan.lean`); it is
derived in
`UlmerBialgebras/Sec4/Proofs.lean`.

## Main results

* `UlmerBialgebras.Equifier.push_full`, `UlmerBialgebras.Equifier.push_faithful`: post-composition
  with the canonical 1-cell `e` of an equifier is fully faithful on left extensions.
* `UlmerBialgebras.Equifier.strictlyCreates_leftKan`: `e` strictly creates those left Kan extensions
  whose quotient initiality `f` preserves (Theorem 4.7 (3)).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Lemma 4.6 (3) and Theorem 4.7 (3)
* [R. Street, R. Walters,
  *Yoneda structures on 2-categories*][streetYonedaStructures2categories1978]
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

namespace Equifier

variable {a b : Obj} {f g : a ⟶ b} {η θ : f ⟶ g} (E : Equifier η θ) {I X : Obj}

/-- Whiskering `E.cond` with a 1-cell into the equifier. -/
lemma cond_comp {x : Obj} (h : x ⟶ E.pt) : (h ≫ E.e) ◁ η = (h ≫ E.e) ◁ θ := by
  rw [Bicategory.comp_whiskerLeft, Bicategory.comp_whiskerLeft, E.cond]

/-- 1-cells into an equifier are determined by their composite with `e`. -/
lemma hom_ext {x : Obj} {k₁ k₂ : x ⟶ E.pt} (h : k₁ ≫ E.e = k₂ ≫ E.e) : k₁ = k₂ := by
  rw [E.lift_uniq k₁ (k₁ ≫ E.e) (cond_comp E k₁) rfl,
    E.lift_uniq k₂ (k₁ ≫ E.e) (cond_comp E k₁) h.symm]

/-- The underlying 1-cell of an initial left extension of `d ≫ e` equifies `η` and `θ`,
provided `f` preserves its quotient initiality. -/
lemma ext_equifies (k : I ⟶ X) (d : I ⟶ E.pt)
    (hf : ∀ L : LeftExt k (d ≫ E.e), Nonempty (Limits.IsInitial L) →
      QuotientInitial (L.whisker f))
    (L' : LeftExt k (d ≫ E.e)) (hL' : Nonempty (Limits.IsInitial L')) :
    L'.ext ◁ η = L'.ext ◁ θ := by
  have key : ∀ β : f ⟶ g, (d ≫ E.e) ◁ β = (d ≫ E.e) ◁ η →
      (L'.whisker f).unit ≫ (k ◁ (L'.ext ◁ β)) = ((d ≫ E.e) ◁ η) ≫ (L'.whisker g).unit := by
    intro β hβ
    rw [LeftExt.whisker_unit_whiskerLeft k β L', hβ]
  set Y : LeftExt k ((d ≫ E.e) ≫ f) :=
    LeftExt.mk (L'.ext ≫ g) (((d ≫ E.e) ◁ η) ≫ (L'.whisker g).unit)
  exact LeftExt.hom_ext_iff.mp (@Subsingleton.elim _ (hf L' hL' Y)
    (LeftExt.homMk (L'.ext ◁ η) (key η rfl) : L'.whisker f ⟶ Y)
    (LeftExt.homMk (L'.ext ◁ θ) (key θ (cond_comp E d).symm)))

section Left

variable (k : I ⟶ X) (d : I ⟶ E.pt)

/-- Post-composition with the equifier 1-cell `e`, `Bicategory.LeftExtension.whiskering E.e`, is
faithful. -/
instance push_faithful :
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) E.e).Faithful where
  map_injective h := LeftExt.hom_ext (E.faithful _ _ (LeftExt.hom_ext_iff.mp h))

/-- Post-composition with the equifier 1-cell `e`, `Bicategory.LeftExtension.whiskering E.e`, is
full. -/
instance push_full :
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) E.e).Full where
  map_surjective {L L'} β := by
    obtain ⟨α, hα⟩ := E.full (LeftExt.homCell β)
    have hβ : ((L.unit ▷ E.e) ≫ (α_ k L.extension E.e).hom) ≫
        (k ◁ (LeftExt.homCell β : L.extension ≫ E.e ⟶ L'.extension ≫ E.e))
        = (L'.unit ▷ E.e) ≫ (α_ k L'.extension E.e).hom := LeftExt.w β
    refine ⟨LeftExt.homMk α (E.faithful _ _ ?_), LeftExt.hom_ext hα⟩
    rw [← cancel_mono (α_ k L'.extension E.e).hom, ← hβ, Bicategory.comp_whiskerRight,
      Category.assoc, Bicategory.associator_naturality_middle, hα, Category.assoc]

/-- `Bicategory.LeftExtension.whiskering E.e` is injective on objects: a left extension of `d`
along `k` is determined by its image under post-composition with `e`. -/
lemma push_injective {L₁ L₂ : LeftExt k d}
    (h : L₁.whisker E.e = L₂.whisker E.e) : L₁ = L₂ := by
  have he : L₁.ext = L₂.ext := hom_ext E (congr(LeftExt.ext $h))
  refine LeftExt.eq_of_ext_eq he (E.faithful _ _ ?_)
  have h2 : ((L₁.unit ▷ E.e) ≫ (α_ k L₁.ext E.e).hom) ≫
      eqToHom (congr(k ≫ $he ≫ E.e)) = L₂.unit ▷ E.e ≫ (α_ k L₂.ext E.e).hom :=
    LeftExt.unit_congr h
  have key : ∀ {y : X ⟶ E.pt} (h : L₁.ext = y),
      eqToHom (congr((k ≫ $h) ≫ E.e)) ≫ (α_ k y E.e).hom =
        (α_ k L₁.ext E.e).hom ≫ eqToHom (congr(k ≫ $h ≫ E.e)) := by
    rintro _ rfl; simp
  rw [Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    ← cancel_mono (α_ k L₂.ext E.e).hom, ← h2]
  simp only [Category.assoc, key he]

/-- **Theorem 4.7 (3)** ([forsman2026syntactic]): the canonical 1-cell out of an equifier
strictly creates those left Kan extensions whose quotient initiality is preserved by `f`. -/
theorem strictlyCreates_leftKan
    (hf : ∀ L : LeftExt k (d ≫ E.e), Nonempty (Limits.IsInitial L) →
      QuotientInitial (L.whisker f)) :
    StrictlyCreatesLeftKan k d E.e := by
  intro (L' : LeftExt k (d ≫ E.e)) hL'
  have hcond : L'.ext ◁ η = L'.ext ◁ θ := ext_equifies E k d hf L' hL'
  have hle : E.lift L'.ext hcond ≫ E.e = L'.ext := E.lift_e L'.ext hcond
  obtain ⟨ε, hε⟩ := E.full (k₁ := d) (k₂ := k ≫ E.lift L'.ext hcond)
    (L'.unit ≫ eqToHom (by rw [hle]) ≫ (α_ k (E.lift L'.ext hcond) E.e).inv)
  have hpush : (LeftExt.mk (E.lift L'.ext hcond) ε).whisker E.e = L' := by
    refine LeftExt.eq_of_ext_eq hle ?_
    have h1 : (LeftExt.mk (E.lift L'.ext hcond) ε).unit ▷ E.e = _ := hε
    rw [LeftExt.unit, Bicategory.LeftExtension.whisker_unit, h1]
    simp
  refine ⟨⟨LeftExt.mk (E.lift L'.ext hcond) ε, hpush, fun L₁ h => push_injective E k d
    (h.trans hpush.symm)⟩, ?_⟩
  intro L₁ h
  subst h
  obtain ⟨hi⟩ := hL'
  exact ⟨isInitialOfFullyFaithful (Bicategory.LeftExtension.whiskering (f := k) (g := d) E.e) hi⟩

end Left


end Equifier

end UlmerBialgebras
