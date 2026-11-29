module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Helpers for strict bicategories and `Cat`

The coherence isomorphisms of a strict bicategory have components given by `eqToHom`.
The hom-category of Mathlib's bicategory `Cat` is equivalent to the corresponding functor
category. Mathlib provides the coherence isomorphism equalities, but has no named `Cat`
hom-category equivalence.

## Main results

* `CategoryTheory.Bicategory.Strict.associator_hom_eqToHom` and its inverse and unitor analogues.
* `CategoryTheory.Cat.catHomEquiv`: the hom-category of `Cat` is a functor category.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic]
-/

@[expose] public section

universe w v u

open CategoryTheory Bicategory


namespace CategoryTheory.Bicategory.Strict

variable {B : Type u} [Bicategory.{w, v} B] [Strict B]
variable {a b c d : B}

/-- The associator of a strict bicategory is induced by associativity. -/
theorem associator_hom_eqToHom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom = eqToHom (Strict.assoc f g h) := by
  rw [Strict.associator_eqToIso]
  rfl

/-- The inverse associator of a strict bicategory is induced by associativity. -/
theorem associator_inv_eqToHom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv = eqToHom (Strict.assoc f g h).symm := by
  rw [Strict.associator_eqToIso]
  rfl

/-- The left unitor of a strict bicategory is induced by the identity law. -/
theorem leftUnitor_hom_eqToHom (f : a ⟶ b) :
    (λ_ f).hom = eqToHom (Strict.id_comp f) := by
  rw [Strict.leftUnitor_eqToIso]
  rfl

/-- The inverse left unitor of a strict bicategory is induced by the identity law. -/
theorem leftUnitor_inv_eqToHom (f : a ⟶ b) :
    (λ_ f).inv = eqToHom (Strict.id_comp f).symm := by
  rw [Strict.leftUnitor_eqToIso]
  rfl

/-- The right unitor of a strict bicategory is induced by the identity law. -/
theorem rightUnitor_hom_eqToHom (f : a ⟶ b) :
    (ρ_ f).hom = eqToHom (Strict.comp_id f) := by
  rw [Strict.rightUnitor_eqToIso]
  rfl

/-- The inverse right unitor of a strict bicategory is induced by the identity law. -/
theorem rightUnitor_inv_eqToHom (f : a ⟶ b) :
    (ρ_ f).inv = eqToHom (Strict.comp_id f).symm := by
  rw [Strict.rightUnitor_eqToIso]
  rfl

end CategoryTheory.Bicategory.Strict

namespace CategoryTheory.Cat

/-- The hom-category in `Cat` is equivalent to the corresponding functor category. -/
@[simps]
def catHomEquiv (X C : Cat.{v, u}) : (X ⟶ C) ≌ (X ⥤ C) where
  functor := { obj := Cat.Hom.toFunctor, map := Cat.Hom₂.toNatTrans }
  inverse := { obj := fun F => ⟨F⟩, map := fun α => ⟨α⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end CategoryTheory.Cat
