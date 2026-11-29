module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Equivalence

/-!
# Conjugating by `eqToHom`, and isomorphisms of categories

Solving an equation `eqToHom p ≫ u ≫ eqToHom q = v` for `u`. It complements Mathlib's
`CategoryTheory.eqToHom_comp_iff` and `CategoryTheory.conj_eqToHom_iff_heq`. Also, two functors
that are mutually inverse on the nose give an equivalence whose unit and counit are `eqToIso`s.

## Main results

* `CategoryTheory.eqToHom_conj`: `u = eqToHom p.symm ≫ v ≫ eqToHom q.symm` from
  `eqToHom p ≫ u ≫ eqToHom q = v`.
* `CategoryTheory.equivOfInverse`: the equivalence given by functors `F`, `G` with
  `F ⋙ G = 𝟭` and `G ⋙ F = 𝟭`.

## References

* S. Mac Lane, *Categories for the Working Mathematician* (1998)
-/

@[expose] public section

namespace CategoryTheory

/-- Solving a conjugation equation between morphisms transported along equalities. -/
lemma eqToHom_conj {C : Type*} [Category C] {X Y X' Y' : C} {p : X' = X} {q : Y = Y'}
    {u : X ⟶ Y} {v : X' ⟶ Y'} (h : eqToHom p ≫ u ≫ eqToHom q = v) :
    u = eqToHom p.symm ≫ v ≫ eqToHom q.symm := by
  subst p; subst q; simpa using h

/-- An isomorphism of categories, given by two functors that are mutually inverse, as an
equivalence. -/
def equivOfInverse {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (G : D ⥤ C)
    (h₁ : F ⋙ G = 𝟭 C) (h₂ : G ⋙ F = 𝟭 D) : C ≌ D :=
  Equivalence.mk F G (eqToIso h₁.symm) (eqToIso h₂)

end CategoryTheory
