module

public import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Commutative, and commutative and cocommutative, Hopf monoids

For a braided monoidal category `V`, two full subcategories of Mathlib's category `Hopf V` of Hopf
monoids:

* `CommHopf V`, on the commutative Hopf monoids (`IsCommMonObj`). For `V = ModuleCat R` these are
  the commutative Hopf algebras over `R`, the category `Hopf_R^{com}`.
* `CommCocommHopf V`, on those that are commutative and cocommutative (`IsCommComonObj`). For
  `V = ModuleCat R` these are the commutative and cocommutative Hopf algebras over `R`, the
  category `Hopf_R^{coc,com}`.

The cocommutative Hopf monoids are `UlmerBialgebras.GrpHopf.CocommHopf V`
(`Hopf/Cocommutative/GrpCommComonHopf.lean`).

## Main definitions

* `UlmerBialgebras.GrpHopf.commHopf`: the property of a Hopf monoid of being commutative.
* `UlmerBialgebras.GrpHopf.CommHopf`: the corresponding full subcategory of `Hopf V`.
* `UlmerBialgebras.GrpHopf.commCocommHopf`: the property of a Hopf monoid of being commutative and
  cocommutative.
* `UlmerBialgebras.GrpHopf.CommCocommHopf`: the corresponding full subcategory of `Hopf V`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Examples 3.20 (2) (Hopf monoids), Section 6.3
-/

@[expose] public section

universe v u

open CategoryTheory

namespace UlmerBialgebras.GrpHopf

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]

/-- The property of a Hopf monoid of being commutative. -/
def commHopf : ObjectProperty (Hopf V) := fun A => IsCommMonObj A.X

/-- **The category of commutative Hopf monoids of `V`**, as a full subcategory of `Hopf V`. -/
abbrev CommHopf := (commHopf V).FullSubcategory

/-- The property of a Hopf monoid of being commutative and cocommutative. -/
def commCocommHopf : ObjectProperty (Hopf V) := fun A => IsCommMonObj A.X ∧ IsCommComonObj A.X

/-- **The category of commutative and cocommutative Hopf monoids of `V`**, as a full subcategory of
`Hopf V`. -/
abbrev CommCocommHopf := (commCocommHopf V).FullSubcategory

end UlmerBialgebras.GrpHopf
