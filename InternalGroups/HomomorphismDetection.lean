module

public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Foundations.CategoryTheory.Grp.GrpObjPullback

/-!
# Detecting homomorphisms of internal groups through a monomorphism

`InternalGroups.isMonHom_of_comp_mono`: in a cartesian monoidal category, a morphism
`h : T ⟶ W` between internal groups is a homomorphism of internal monoids as soon as its
composite `h ≫ m` with a monomorphism `m : W ⟶ V` that is a homomorphism is one.

Its lemma is elementary and general, not a result of the author; it is part of the library because
the exactness criterion uses it.

## Main results

* `InternalGroups.isMonHom_of_comp_mono`: cancellation of a monomorphic monoid morphism.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 6.11
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Limits CartesianMonoidalCategory MonObj

namespace InternalGroups

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism whose composite with a monomorphism of monoid objects is a monoid morphism is a
monoid morphism. -/
lemma isMonHom_of_comp_mono {M N P : C} [MonObj M] [MonObj N] [MonObj P]
    (f : M ⟶ N) (g : N ⟶ P) (hm : Mono g) (hg : IsMonHom g) (hfg : IsMonHom (f ≫ g)) :
    IsMonHom f :=
  letI := hm
  letI := hg
  letI := hfg
  { one_hom := by
      refine (cancel_mono g).1 ?_
      rw [Category.assoc, IsMonHom.one_hom (f := f ≫ g), IsMonHom.one_hom (f := g)]
    mul_hom := by
      refine (cancel_mono g).1 ?_
      have hL : (μ[M] ≫ f) ≫ g = ((f ≫ g) ⊗ₘ (f ≫ g)) ≫ μ[P] := by
        rw [Category.assoc, IsMonHom.mul_hom (f := f ≫ g)]
      have hR : ((f ⊗ₘ f) ≫ μ[N]) ≫ g = (f ⊗ₘ f) ≫ ((g ⊗ₘ g) ≫ μ[P]) := by
        rw [Category.assoc, IsMonHom.mul_hom (f := g)]
      rw [hL, hR, ← tensorHom_comp_tensorHom, Category.assoc] }

end InternalGroups
