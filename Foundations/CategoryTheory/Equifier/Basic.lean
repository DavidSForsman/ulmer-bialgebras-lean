module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Whiskering

/-!
# Equifier categories

Let `η θ : F ⟶ G` be a parallel pair of natural transformations between functors `C ⥤ D`. Their
*equifier* `CategoryTheory.Equifier η θ` is the full subcategory of `C` on the objects `X` with
`η.app X = θ.app X`. It is the 2-categorical limit of the pair in `Cat` (Lack's companion, §6.6,
and Bird–Kelly–Power–Street), the sibling of Mathlib's inserter `CategoryTheory.Inserter`
(`Mathlib/CategoryTheory/Inserter/Basic.lean`), whose names this file follows.

## Main definitions

* `CategoryTheory.Equifier η θ`: the equifier, the full subcategory of
  `Equifier.objectProperty η θ`.
* `CategoryTheory.Equifier.proj η θ : Equifier η θ ⥤ C`: its inclusion, full and faithful.
* `CategoryTheory.Equifier.condition`: `η` and `θ` agree after the inclusion; this is the equation
  of the equifier, in the role of `Inserter.τ`.
* `CategoryTheory.Equifier.lift h H : X ⥤ Equifier η θ`, for `H : whiskerLeft h η =
  whiskerLeft h θ`, with `Equifier.liftCompProjIso`, after `ObjectProperty.lift`.
* `CategoryTheory.Equifier.hom_ext`, `mkIso`, `isIso_iff`, as for `Inserter`.

## References

* [S. Lack, *A 2-Categories Companion*][lack2CategoriesCompanion2010]
* [G. J. Bird, G. M. Kelly, A. J. Power, R. Street,
  *Flexible limits for 2-categories*][birdFlexibleLimits2categories1989]
-/

@[expose] public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

/-- The objects on which `η` and `θ` agree. -/
def Equifier.objectProperty (η θ : F ⟶ G) : ObjectProperty C := fun X ↦ η.app X = θ.app X

/-- The *equifier* of `η θ : F ⟶ G`: the full subcategory of the objects where they agree. -/
abbrev Equifier (η θ : F ⟶ G) := (Equifier.objectProperty η θ).FullSubcategory

namespace Equifier

variable (η θ : F ⟶ G)

/-- The inclusion of the equifier, `Equifier η θ ⥤ C`. -/
abbrev proj : Equifier η θ ⥤ C := (objectProperty η θ).ι

/-- On an object of the equifier, `η` and `θ` agree. -/
lemma app_eq (X : Equifier η θ) : η.app X.obj = θ.app X.obj := X.2

/-- The equation of the equifier: `η` and `θ` agree after the inclusion. -/
lemma condition : Functor.whiskerLeft (proj η θ) η = Functor.whiskerLeft (proj η θ) θ := by
  ext X
  exact app_eq η θ X

variable {η θ}

/-- The functor into the equifier induced by a functor `h` on which `η` and `θ` agree. -/
abbrev lift {X : Type*} [Category* X] (h : X ⥤ C)
    (H : Functor.whiskerLeft h η = Functor.whiskerLeft h θ) : X ⥤ Equifier η θ :=
  (objectProperty η θ).lift h (fun x ↦ NatTrans.congr_app H x)

/-- The lift followed by the inclusion is the functor lifted, by the identity. -/
def liftCompProjIso {X : Type*} [Category* X] (h : X ⥤ C)
    (H : Functor.whiskerLeft h η = Functor.whiskerLeft h θ) : lift h H ⋙ proj η θ ≅ h :=
  Iso.refl _

/-- Morphisms of the equifier are equal when their underlying morphisms are. -/
lemma hom_ext {X Y : Equifier η θ} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  ObjectProperty.hom_ext _ h

/-- An isomorphism of the equifier from one of the underlying objects. -/
abbrev mkIso {X Y : Equifier η θ} (e : X.obj ≅ Y.obj) : X ≅ Y :=
  ObjectProperty.isoMk _ e

/-- A morphism of the equifier is an isomorphism exactly when its underlying morphism is. -/
lemma isIso_iff {X Y : Equifier η θ} (f : X ⟶ Y) : IsIso f ↔ IsIso f.hom :=
  (ObjectProperty.isIso_hom_iff f).symm

end Equifier

end CategoryTheory
