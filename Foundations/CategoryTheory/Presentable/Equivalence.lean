module

public import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Accessible functors and equivalences

An equivalence of categories preserves all colimits, so it is an accessible functor
(`CategoryTheory.Functor.isAccessible_of_isEquivalence`). Accessibility of a functor is also
transported along an equality of functors (`CategoryTheory.Functor.isAccessible_of_eq`), which is
convenient when a functor is only propositionally equal to one known to be accessible. Mathlib's
`CategoryTheory.Equivalence.isAccessibleCategory` transports the accessibility of a category
along an equivalence.

## Main results

* `CategoryTheory.Functor.isAccessible_of_isEquivalence`: an equivalence is accessible;
* `CategoryTheory.Functor.isAccessible_of_eq`: accessibility transfers along an equality of
  functors.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
-/

@[expose] public section

universe w v v' u u'

namespace CategoryTheory.Functor

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

/-- Accessibility of a functor transfers along an equality of functors. -/
theorem isAccessible_of_eq {F G : A ⥤ B} (h : F = G) [IsAccessible.{w} F] : IsAccessible.{w} G := by
  subst h; infer_instance

/-- An equivalence of categories is an accessible functor: it preserves all colimits. -/
instance isAccessible_of_isEquivalence (F : A ⥤ B) [F.IsEquivalence] : IsAccessible.{w} F := by
  have : Fact (Cardinal.aleph0.{w}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  exact isAccessible_of_isCardinalAccessible _ Cardinal.aleph0.{w}

end CategoryTheory.Functor
