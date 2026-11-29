module

public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Interface lemmas for the self-enrichment of a monoidal closed category

Complementary lemmas for `CategoryTheory.MonoidalClosed.enrichedCategorySelf`, rewriting
`uncurry` applied to the self-enrichment identity (`eId`), composition (`eComp`), and
tensor-composition `(f ⊗ₘ g) ≫ eComp` in terms of `ihom`, `ihom.ev`, and `uncurry`.

## Main results

* `CategoryTheory.MonoidalClosed.uncurry_id`: `uncurry (MonoidalClosed.id x) = (ρ_ x).hom`.
* `CategoryTheory.MonoidalClosed.uncurry_comp`: `uncurry (MonoidalClosed.comp x y z)` in terms of
  `ihom.ev`.
* `CategoryTheory.MonoidalClosed.uncurry_tensorHom_comp`:
  `uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp x y z) = (α_ x A B).inv ≫ uncurry f ▷ B ≫ uncurry g`.
* `CategoryTheory.MonoidalClosed.uncurry_eq_rightUnitor_comp_uncurry'`:
  `uncurry g = (ρ_ X).hom ≫ uncurry' g`.
* `CategoryTheory.MonoidalClosed.enrichedCategorySelf_uncurry_id`,
  `CategoryTheory.MonoidalClosed.enrichedCategorySelf_uncurry_comp`,
  `CategoryTheory.MonoidalClosed.enrichedCategorySelf_uncurry_tensorHom_comp`: the same identities
  stated directly for `eId` and `eComp` of `enrichedCategorySelf`.
* `CategoryTheory.MonoidalClosed.enrichedCategorySelf_hom_ext`,
  `CategoryTheory.MonoidalClosed.enrichedCategorySelf_hom_ext'`: extensionality for morphisms into
  a self-enriched hom-object via `uncurry` and `uncurry'`.
* `CategoryTheory.MonoidalClosed.enrichedCategorySelf_comp_tensorHom_eComp_eq_iff`: uncurried form
  of an equality `h ≫ (f ⊗ₘ g) ≫ eComp = (f' ⊗ₘ g') ≫ eComp` in `enrichedCategorySelf`.

## References

* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched], §1.6
-/

@[expose] public section

universe v u

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory
open scoped MonoidalClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Uncurrying the internal identity `MonoidalClosed.id x` gives the right unitor `(ρ_ x).hom`. -/
@[simp]
lemma uncurry_id (x : C) [Closed x] : uncurry (MonoidalClosed.id x) = (ρ_ x).hom := by
  rw [id_eq, uncurry_curry]

/-- Uncurrying the internal composition `MonoidalClosed.comp x y z` evaluates twice via `ihom.ev`.
-/
lemma uncurry_comp (x y z : C) [Closed x] [Closed y] :
    uncurry (MonoidalClosed.comp x y z) =
      (α_ x ((ihom x).obj y) ((ihom y).obj z)).inv ≫
        (ihom.ev x).app y ▷ ((ihom y).obj z) ≫ (ihom.ev y).app z := by
  rw [comp_eq, uncurry_curry, compTranspose_eq]

/-- Uncurrying a tensor product of two morphisms followed by internal composition `comp x y z`
associates and applies `uncurry f` then `uncurry g`. -/
lemma uncurry_tensorHom_comp {A B x y z : C} [Closed x] [Closed y]
    (f : A ⟶ (ihom x).obj y) (g : B ⟶ (ihom y).obj z) :
    uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp x y z) =
      (α_ x A B).inv ≫ uncurry f ▷ B ≫ uncurry g := by
  rw [uncurry_natural_left, uncurry_comp]
  simp only [tensorHom_def, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq]
  simp only [Functor.id_obj]
  rw [← uncurry_eq]

/-- Relation between `uncurry` and `uncurry'` on morphisms out of the monoidal unit. -/
lemma uncurry_eq_rightUnitor_comp_uncurry' {X Y : C} [Closed X] (g : 𝟙_ C ⟶ (ihom X).obj Y) :
    uncurry g = (ρ_ X).hom ≫ uncurry' g := by
  simp [uncurry']

section SelfEnriched

variable [MonoidalClosed C]

/-- Two morphisms into a self-enriched hom-object `EnrichedCategory.Hom x y` are equal if their
uncurries are equal. -/
lemma enrichedCategorySelf_hom_ext {A x y : C} {f g : A ⟶ EnrichedCategory.Hom (V := C) x y}
    (h : uncurry (f : A ⟶ (ihom x).obj y) = uncurry (g : A ⟶ (ihom x).obj y)) : f = g :=
  uncurry_injective h

/-- Two morphisms from `𝟙_ C` into a self-enriched hom-object `EnrichedCategory.Hom x y` are equal
if their `uncurry'` transposes are equal. -/
lemma enrichedCategorySelf_hom_ext' {x y : C} {f g : 𝟙_ C ⟶ EnrichedCategory.Hom (V := C) x y}
    (h : uncurry' (f : 𝟙_ C ⟶ (ihom x).obj y) = uncurry' (g : 𝟙_ C ⟶ (ihom x).obj y)) : f = g :=
  uncurry'_injective h

/-- Uncurrying the enriched identity of `enrichedCategorySelf` gives the right unitor. -/
@[simp]
lemma enrichedCategorySelf_uncurry_id (x : C) :
    uncurry (eId C x : 𝟙_ C ⟶ (ihom x).obj x) = (ρ_ x).hom :=
  uncurry_id x

/-- Uncurrying the enriched composition of `enrichedCategorySelf` evaluates twice via `ihom.ev`. -/
lemma enrichedCategorySelf_uncurry_comp (x y z : C) :
    uncurry (eComp C x y z : ((ihom x).obj y) ⊗ ((ihom y).obj z) ⟶ (ihom x).obj z) =
      (α_ x ((ihom x).obj y) ((ihom y).obj z)).inv ≫
        (ihom.ev x).app y ▷ ((ihom y).obj z) ≫ (ihom.ev y).app z :=
  uncurry_comp x y z

/-- Uncurrying a tensor product of two morphisms followed by `eComp` in `enrichedCategorySelf`
associates and applies `uncurry f` then `uncurry g`. -/
lemma enrichedCategorySelf_uncurry_tensorHom_comp {A B x y z : C}
    (f : A ⟶ EnrichedCategory.Hom (V := C) x y) (g : B ⟶ EnrichedCategory.Hom (V := C) y z) :
    uncurry (((f ⊗ₘ g) ≫ eComp C x y z : A ⊗ B ⟶ (ihom x).obj z)) =
      (α_ x A B).inv ≫ uncurry (f : A ⟶ (ihom x).obj y) ▷ B ≫
        uncurry (g : B ⟶ (ihom y).obj z) :=
  uncurry_tensorHom_comp f g

/-- Uncurrying a precomposition with a tensor product and `eComp` in `enrichedCategorySelf`. -/
lemma enrichedCategorySelf_uncurry_comp_tensorHom_comp {W A B x y z : C}
    (h : W ⟶ A ⊗ B) (f : A ⟶ EnrichedCategory.Hom (V := C) x y)
    (g : B ⟶ EnrichedCategory.Hom (V := C) y z) :
    uncurry ((h ≫ (f ⊗ₘ g) ≫ eComp C x y z : W ⟶ (ihom x).obj z)) =
      x ◁ h ≫ (α_ x A B).inv ≫ uncurry (f : A ⟶ (ihom x).obj y) ▷ B ≫
        uncurry (g : B ⟶ (ihom y).obj z) := by
  rw [uncurry_natural_left, enrichedCategorySelf_uncurry_tensorHom_comp]

/-- Left-whiskering `eComp` of `enrichedCategorySelf` with `x` followed by `ihom.ev` equals
associating and evaluating `f` then `g`. -/
lemma enrichedCategorySelf_whiskerLeft_tensorHom_eComp_ev {A B x y z : C}
    (f : A ⟶ EnrichedCategory.Hom (V := C) x y) (g : B ⟶ EnrichedCategory.Hom (V := C) y z) :
    x ◁ ((f ⊗ₘ g) ≫ eComp C x y z) ≫ (ihom.ev x).app z =
      (α_ x A B).inv ≫ uncurry (f : A ⟶ (ihom x).obj y) ▷ B ≫
        uncurry (g : B ⟶ (ihom y).obj z) := by
  rw [← uncurry_eq, enrichedCategorySelf_uncurry_tensorHom_comp]

/-- An equality `h ≫ (f ⊗ₘ g) ≫ eComp = (f' ⊗ₘ g') ≫ eComp` in the self-enrichment of `C` is
equivalent to the corresponding equality of uncurried composites. -/
lemma enrichedCategorySelf_comp_tensorHom_eComp_eq_iff {A B x y₁ y₂ z : C}
    (h : B ⊗ A ⟶ A ⊗ B)
    (f : A ⟶ (ihom x).obj y₁) (g : B ⟶ (ihom y₁).obj z)
    (f' : B ⟶ (ihom x).obj y₂) (g' : A ⟶ (ihom y₂).obj z) :
    h ≫ ((f : A ⟶ EnrichedCategory.Hom (V := C) x y₁) ⊗ₘ
          (g : B ⟶ EnrichedCategory.Hom (V := C) y₁ z)) ≫ eComp C x y₁ z =
        ((f' : B ⟶ EnrichedCategory.Hom (V := C) x y₂) ⊗ₘ
          (g' : A ⟶ EnrichedCategory.Hom (V := C) y₂ z)) ≫ eComp C x y₂ z ↔
      x ◁ h ≫ (α_ x A B).inv ≫ uncurry f ▷ B ≫ uncurry g =
        (α_ x B A).inv ≫ uncurry f' ▷ A ≫ uncurry g' := by
  constructor
  · intro heq
    have hh := congr(uncurry ($heq : B ⊗ A ⟶ (ihom x).obj z))
    rwa [enrichedCategorySelf_uncurry_comp_tensorHom_comp,
      enrichedCategorySelf_uncurry_tensorHom_comp] at hh
  · intro heq
    apply enrichedCategorySelf_hom_ext
    rwa [enrichedCategorySelf_uncurry_comp_tensorHom_comp,
      enrichedCategorySelf_uncurry_tensorHom_comp]

end SelfEnriched

end CategoryTheory.MonoidalClosed
