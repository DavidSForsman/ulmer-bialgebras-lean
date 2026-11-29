module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits

/-!
# Limits of internal groups

Let `C` be a cartesian monoidal category. Mathlib
(`Mathlib/CategoryTheory/Monoidal/Cartesian/GrpLimits.lean`) proves that the forgetful functor
`Grp.forget C : Grp C ⥤ C` creates limits, so `Grp C` has limits of every shape that `C` has.
This file adds what Mathlib does not register in the pinned version:
* the instance that `Grp.forget C` reflects isomorphisms, which packages Mathlib's instance for
  the composite `Grp.forget₂Mon C ⋙ Mon.forget C` (typeclass search does not find it for
  `Grp.forget C` directly);
* the trivial group object is terminal;
* if `C` has pullbacks, then `Grp C` has finite limits: `C` then has finite limits, and Mathlib's
  shape-wise instances give them in `Grp C`.

For `C = (CommAlgCat R)ᵒᵖ` the last item says that the category of affine group `R`-schemes has
finite limits, i.e. that the category of commutative Hopf `R`-algebras has finite colimits; see
`AffineGroupSchemes/HopfGrpEquiv.lean`.

## Main results

* `CategoryTheory.Grp.forget_reflectsIsomorphisms`: the forgetful functor `Grp C ⥤ C` reflects
  isomorphisms;
* `CategoryTheory.isTerminalGrpTrivial`: the trivial group object is terminal in `Grp C`;
* `CategoryTheory.hasFiniteLimits_grp`: the category of internal group objects of a cartesian
  monoidal category with pullbacks has finite limits.

## References

* [H.-E. Porst, *On categories of monoids, comonoids, and bimonoids*][Porst01062008]
* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 4.11
* [D. Forsman, *On the semi-abelianness of affine
  group schemes*][forsman2026semiabeliannessaffinegroupschemes], Proposition 3.1
* [W. C. Waterhouse, *Introduction to Affine Group
  Schemes*][waterhouseIntroductionAffineGroup1979], Section 1.4
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

namespace Grp

/-- The forgetful functor `Grp C ⥤ C` reflects isomorphisms. -/
instance forget_reflectsIsomorphisms : (Grp.forget C).ReflectsIsomorphisms := by
  have : (Grp.forget₂Mon C ⋙ Mon.forget C).ReflectsIsomorphisms := inferInstance
  exact this

end Grp

/-- The trivial group object is terminal in `Grp C` (from Mathlib's `Grp.isZero_trivial`). -/
noncomputable def isTerminalGrpTrivial : IsTerminal (Grp.trivial C) :=
  (Grp.isZero_trivial C).isTerminal

/-- The category of internal group objects of a cartesian monoidal category with pullbacks has
finite limits. -/
instance hasFiniteLimits_grp [HasPullbacks C] : HasFiniteLimits (Grp C) := by
  have : HasFiniteLimits C := hasFiniteLimits_of_hasTerminal_and_pullbacks
  exact ⟨fun _ _ _ => inferInstance⟩

end CategoryTheory
