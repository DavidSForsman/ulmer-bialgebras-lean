module

public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
public import Mathlib.CategoryTheory.Monad.Adjunction
public import UlmerBialgebras.Paper.Sec3Defs
public import UlmerBialgebras.Paper.Sec7Defs
public import UlmerBialgebras.Kan.ColimKan
public import Foundations.CategoryTheory.Limits.PiColimits
public import UlmerBialgebras.Kan.SiftedModel
public import UlmerBialgebras.Examples.MonEquiv
public import UlmerBialgebras.Examples.FieldEquiv
public import UlmerBialgebras.Density.AAdjointRep

/-!
# Section 5: supplementary definitions

Definitions used in the Section 5 statements: chain colimits up to a cardinal, joint
epimorphism and monomorphism preservation, small colimits up to a bound, and 2-categorical
monadicity and comonadicity.

## Main results

* `UlmerBialgebras.Paper.HasChainColimitsUpTo`, `UlmerBialgebras.Paper.HasColimitsOfSizeLE`
* `UlmerBialgebras.Paper.PreservesJointEpiOfShape`,
  `UlmerBialgebras.Paper.PreservesJointMonoOfShape`
* `UlmerBialgebras.Paper.IsMonadic2`, `UlmerBialgebras.Paper.IsComonadic2`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 5
-/

@[expose] public section

universe u v w u' v' uu₁ uu₂ uu₃ s s₁ s₂ s₃

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-- **Definition 5.4** ([forsman2026syntactic]): `C` is `κ_≤`-cocomplete: it has colimits of
`μ`-chains for every infinite cardinal `μ ≤ κ` (a `μ`-chain is a functor out of `μ`, viewed as a
well-ordered set). -/
def HasChainColimitsUpTo (κ : Cardinal.{w}) (C : Type u) [Category.{v} C] : Prop :=
  ∀ μ : Cardinal.{w}, Cardinal.aleph0 ≤ μ → μ ≤ κ → HasColimitsOfShape μ.ord.ToType C

/-- `F` preserves the joint epicness of colimiting cocones of shape `J`. -/
def PreservesJointEpiOfShape (J : Type w) [Category.{v'} J] {C : Type u} [Category.{v} C]
    {D : Type u'} [Category D] (F : C ⥤ D) : Prop :=
  ∀ (Kd : J ⥤ C) (c : Cocone Kd), IsColimit c → ∀ ⦃y : D⦄ (p q : F.obj c.pt ⟶ y),
    (∀ j, F.map (c.ι.app j) ≫ p = F.map (c.ι.app j) ≫ q) → p = q

/-- `F` preserves the joint monicness of limiting cones of shape `J`. -/
def PreservesJointMonoOfShape (J : Type w) [Category.{v'} J] {C : Type u} [Category.{v} C]
    {D : Type u'} [Category D] (F : C ⥤ D) : Prop :=
  ∀ (Kd : J ⥤ C) (c : Cone Kd), IsLimit c → ∀ ⦃y : D⦄ (p q : y ⟶ F.obj c.pt),
    (∀ j, p ≫ F.map (c.π.app j) = q ≫ F.map (c.π.app j)) → p = q

/-- `C` has all colimits of size at most `κ` (indexed by small categories with at most `κ`
morphisms). -/
def HasColimitsOfSizeLE (κ : Cardinal.{w}) (C : Type u) [Category.{v} C] : Prop :=
  ∀ (J : Type w) [SmallCategory J], Cardinal.mk (Σ X Y : J, X ⟶ Y) ≤ κ →
    HasColimitsOfShape J C

/-! ## Definition 5.1: monadicity in a 2-category -/

section Monadic2

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- **Definition 5.1** ([forsman2026syntactic]). A 1-cell `g : d ⟶ c` is **monadic** if it has a
left adjoint `f` (unit `η`, counit `ε`) such that `(d, g, gε)` is an Eilenberg–Moore object of the
monad `(gf, gεf, η)` up to equivalence. Concretely: for each object `x`, the adjunction
`K(x, f) ⊣ K(x, g)` (`CategoryTheory.Bicategory.Adjunction.postcompAdj`) has a comparison functor
`K(x, d) → K(x, c)^{K(x, gf)}`, `h ↦ (gh, gεh)`, and this functor is an equivalence. -/
def IsMonadic2 {c d : Obj} (g : d ⟶ c) : Prop :=
  ∃ (f : c ⟶ d) (A : Bicategory.Adjunction f g), ∀ x : Obj,
    (Monad.comparison (A.postcompAdj x)).IsEquivalence

/-- **Definition 5.1** ([forsman2026syntactic]), dual: `f : c ⟶ d` is **comonadic** if it has a
right adjoint `g` such that, for each object `x`, the comparison functor of the induced adjunction
`K(x, f) ⊣ K(x, g)` into the coalgebras of the comonad `K(x, fg)` is an equivalence. -/
def IsComonadic2 {c d : Obj} (f : c ⟶ d) : Prop :=
  ∃ (g : d ⟶ c) (A : Bicategory.Adjunction f g), ∀ x : Obj,
    (Comonad.comparison (A.postcompAdj x)).IsEquivalence

end Monadic2

end UlmerBialgebras.Paper

/-! ## Corollary 6.9: sub-1-signatures and sub-theories

([forsman2026syntactic], Corollary 6.9.) -/

namespace UlmerBialgebras

end UlmerBialgebras
