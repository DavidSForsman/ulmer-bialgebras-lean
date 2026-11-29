module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Inserter.Basic

/-!
# The lift into an inserter category

Mathlib's inserter `CategoryTheory.Inserter F G` of `F, G : C ⥤ D`
(`Mathlib/CategoryTheory/Inserter/Basic.lean`) has its projection `Inserter.proj` and its structure
transformation `Inserter.τ`. This file adds the functor into it induced by a functor `h : X ⥤ C`
and a natural transformation `α : h ⋙ F ⟶ h ⋙ G`, which is the inserter's universal property in
`Cat`, and two facts about its objects.

## Main definitions

* `CategoryTheory.Inserter.lift h α : X ⥤ Inserter F G`, with
  `Inserter.liftCompProjIso : lift h α ⋙ proj F G ≅ h` (an identity), named after
  `ObjectProperty.lift` and `ObjectProperty.liftCompιIso`.
* `CategoryTheory.Inserter.eqToHom_hom`: the morphism underlying `eqToHom h`.
* `CategoryTheory.Inserter.obj_ext`: objects with equal underlying objects and, up to the
  transport, equal structure morphisms are equal.

## References

* [S. Lack, *A 2-Categories Companion*][lack2CategoriesCompanion2010]
* [G. J. Bird, G. M. Kelly, A. J. Power, R. Street,
  *Flexible limits for 2-categories*][birdFlexibleLimits2categories1989]
-/

@[expose] public section

namespace CategoryTheory

namespace Inserter

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

/-- The functor into the inserter induced by a functor `h` and a natural transformation
`h ⋙ F ⟶ h ⋙ G`: it sends `x` to `h x` with the structure morphism `α x`. -/
@[simps]
def lift {X : Type*} [Category* X] (h : X ⥤ C) (α : h ⋙ F ⟶ h ⋙ G) : X ⥤ Inserter F G where
  obj x := ⟨α.app x⟩
  map {_ _} f := ⟨h.map f, α.naturality f⟩
  map_id x := by ext; exact h.map_id x
  map_comp f g := by ext; exact h.map_comp f g

/-- The lift followed by the projection is the functor lifted, by the identity. -/
def liftCompProjIso {X : Type*} [Category* X] (h : X ⥤ C) (α : h ⋙ F ⟶ h ⋙ G) :
    lift h α ⋙ proj F G ≅ h :=
  Iso.refl _

/-- The morphism underlying `eqToHom h` is `eqToHom` of the equality of the underlying objects. -/
lemma eqToHom_hom {x y : Inserter F G} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg Inserter.obj h) := by
  subst h; rfl

/-- Objects of the inserter are determined by their underlying object and, up to the transport
along the equality of those, their structure morphism. -/
lemma obj_ext : ∀ {x y : Inserter F G} (h : x.obj = y.obj),
    x.hom = eqToHom (by rw [h]) ≫ y.hom ≫ eqToHom (by rw [h]) → x = y := by
  rintro ⟨cx⟩ ⟨cy⟩ h h'
  cases h
  simpa using h'

end Inserter

end CategoryTheory
