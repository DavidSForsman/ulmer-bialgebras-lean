module

public import UlmerBialgebras.Sec2.Basic.CatTwoCat
public import UlmerBialgebras.Sec3.Models.BicatTwoCat
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Adjunctions in the strict 2-category `CAT`

In the strict 2-category `Cat.{v, u}` (`CategoryTheory.Cat.bicategory`), an adjunction
`Bicategory.Adjunction F G` is the same thing as an ordinary adjunction `F ⊣ G` of functors:
Mathlib's `CategoryTheory.Adjunction.ofCat` and `CategoryTheory.Adjunction.toCat` are the
dictionary. This file records the component lemmas of 2-cells of `Cat.{v, u}`, and that a functor
is a right (left) adjoint in the bicategorical sense exactly when it is one in Mathlib's sense.

## Main results

* `UlmerBialgebras.exists_twoAdj_left_iff_isRightAdjoint`,
  `UlmerBialgebras.exists_twoAdj_right_iff_isLeftAdjoint`: a functor is a right (left) adjoint in
  the 2-categorical sense exactly when it is one in Mathlib's sense.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Section 2 and
  Definition 5.1 (adjunctions in a 2-category, specialised to `CAT`)
* [G. M. Kelly, R. Street,
  *Review of the elements of 2-categories*][kellyReviewElements2categories1974]
-/

universe v u

namespace UlmerBialgebras

open CategoryTheory

section Cells

variable {A B D : Cat.{v, u}}

/- Mathlib's component lemmas for 2-cells of `Cat.{v, u}`, as simp lemmas (the others are
already). -/
attribute [simp] Cat.whiskerLeft_app Cat.whiskerRight_app Cat.eqToHom_app Cat.Hom.comp_obj

/-- Two 2-cells of `Cat.{v, u}` with the same components are equal. -/
lemma catVU_cell_ext {F G : A ⟶ B} {α β : F ⟶ G} (h : ∀ x, α.toNatTrans.app x = β.toNatTrans.app
    x) : α = β :=
  Cat.Hom₂.ext (NatTrans.ext (funext h))

end Cells

variable {C D : Cat.{v, u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A functor is a right adjoint in the 2-category `Cat` if and only if it is a right adjoint. -/
theorem exists_twoAdj_left_iff_isRightAdjoint (G : D ⟶ C) :
    (∃ f : C ⟶ D, Nonempty (Bicategory.Adjunction f G)) ↔ G.toFunctor.IsRightAdjoint :=
  ⟨fun ⟨_, ⟨A⟩⟩ => (Adjunction.ofCat A).isRightAdjoint,
    fun _ => ⟨G.toFunctor.leftAdjoint.toCatHom, ⟨(Adjunction.ofIsRightAdjoint _).toCat⟩⟩⟩

/-- A functor is a left adjoint in the 2-category `Cat` if and only if it is a left adjoint. -/
theorem exists_twoAdj_right_iff_isLeftAdjoint (F : C ⟶ D) :
    (∃ g : D ⟶ C, Nonempty (Bicategory.Adjunction F g)) ↔ F.toFunctor.IsLeftAdjoint :=
  ⟨fun ⟨_, ⟨A⟩⟩ => (Adjunction.ofCat A).isLeftAdjoint,
    fun _ => ⟨F.toFunctor.rightAdjoint.toCatHom, ⟨(Adjunction.ofIsLeftAdjoint _).toCat⟩⟩⟩

end UlmerBialgebras
