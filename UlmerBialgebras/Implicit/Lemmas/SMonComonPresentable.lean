module

public import Foundations.CategoryTheory.EqToHom
public import Foundations.CategoryTheory.Monoidal.CommComonClosed
public import UlmerBialgebras.Implicit.Lemmas.SMonComonModelEquiv
public import UlmerBialgebras.Implicit.Lemmas.SMonPresentable

/-!
# Comonoids in a locally presentable symmetric monoidal category

Let `A` be a locally presentable symmetric monoidal category, `κ` a regular cardinal, and suppose
that `X ⊗ -` is `κ`-accessible for every object `X` of `A`. The theories `T_comon` and
`T_cocComon` over `Σ_SMon` are coalgebraic (`UlmerBialgebras.SMonComonEx.theoryOn_isCoalgebraic`),
so their categories of bialgebras are locally presentable
(`UlmerBialgebras.Paper.Loc.smon_isLocallyPresentable_thyObj_of_isCoalgebraic`). These categories
are isomorphic to Mathlib's `Comon A` and `CommComon A`
(`UlmerBialgebras/Implicit/Lemmas/SMonComonModelEquiv.lean`), so:

* `Comon A` and `CommComon A` are locally presentable;
* the product `X ⊗ -` of `CommComon A` is `κ`-accessible, since the forgetful functor to `A`
  creates colimits and turns the product into the tensor product
  (`UlmerBialgebras.CommComon.preservesColimitsOfShape_tensorLeft`).

## Main results

* `UlmerBialgebras.Paper.ComonPresentable.comonEquiv`, `commComonEquiv`: the isomorphisms
  `M^{T_comon} ≅ Comon A` and `M^{T_cocComon} ≅ CommComon A`, as equivalences.
* `UlmerBialgebras.Paper.ComonPresentable.isLocallyPresentable_comon`,
  `isLocallyPresentable_commComon`: comonoids and cocommutative comonoids in `A` form locally
  presentable categories.
* `UlmerBialgebras.Paper.ComonPresentable.commComon_tensorLeft_isCardinalAccessible`: the product
  of `CommComon A` is `κ`-accessible in each variable.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 3.7, Theorem 5.11
* [H.-E. Porst, *On categories of monoids, comonoids, and bimonoids*][Porst01062008]
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.ComonPresentable

open CategoryTheory Limits MonoidalCategory SMonComonEx

variable (A : Type (max u v)) [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A]

/-! ## The isomorphisms of categories as equivalences -/

/-- The isomorphism of categories `M^{T_comon} ≅ Comon A` (`SMonComonModel.comonComparison`,
`SMonComonModel.comonInverse`), as an equivalence. -/
noncomputable def comonEquiv : SMonComonModel.ThyObj.{v, u} A IsComonEqn ≌ Comon A :=
  equivOfInverse (SMonComonModel.comonComparison.{v, u} A)
    (SMonComonModel.comonInverse.{v, u} A)
    (SMonComonModel.comonComparison_comp_comonInverse.{v, u} A)
    (SMonComonModel.comonInverse_comp_comonComparison.{v, u} A)

/-- The isomorphism of categories `M^{T_cocComon} ≅ CommComon A`
(`SMonComonModel.cocComparison`, `SMonComonModel.cocInverse`), as an equivalence. -/
noncomputable def commComonEquiv : SMonComonModel.ThyObj.{v, u} A (fun _ => True) ≌ CommComon A :=
  equivOfInverse (SMonComonModel.cocComparison.{v, u} A) (SMonComonModel.cocInverse.{v, u} A)
    (SMonComonModel.cocComparison_comp_cocInverse.{v, u} A)
    (SMonComonModel.cocInverse_comp_cocComparison.{v, u} A)

/-! ## Local presentability -/

section Presentable

variable [IsLocallyPresentable.{v} A] (κ : Cardinal.{v}) [Fact κ.IsRegular]
  (hA : ∀ X : A, (tensorLeft X).IsCardinalAccessible κ)

include hA

/-- **Comonoids in a locally presentable symmetric monoidal category with accessible tensor
product form a locally presentable category.** The theory `T_comon` is coalgebraic. -/
theorem isLocallyPresentable_comon : IsLocallyPresentable.{v} (Comon A) :=
  have := Loc.smon_isLocallyPresentable_thyObj_of_isCoalgebraic A κ hA oneSig
    (theoryOn IsComonEqn) (theoryOn_isCoalgebraic _)
  (comonEquiv A).isLocallyPresentable

/-- **Cocommutative comonoids in a locally presentable symmetric monoidal category with accessible
tensor product form a locally presentable category.** The theory `T_cocComon` is coalgebraic. -/
theorem isLocallyPresentable_commComon : IsLocallyPresentable.{v} (CommComon A) :=
  have := Loc.smon_isLocallyPresentable_thyObj_of_isCoalgebraic A κ hA oneSig
    (theoryOn fun _ => True) (theoryOn_isCoalgebraic _)
  (commComonEquiv A).isLocallyPresentable

end Presentable

/-! ## The product of cocommutative comonoids -/

/-- **The product of cocommutative comonoids is `κ`-accessible in each variable** when the tensor
product of `A` is: the forgetful functor creates the colimits and turns the product into the
tensor product (`UlmerBialgebras.CommComon.preservesColimitsOfShape_tensorLeft`). -/
theorem commComon_tensorLeft_isCardinalAccessible [HasColimitsOfSize.{v, v} A]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (hA : ∀ X : A, (tensorLeft X).IsCardinalAccessible κ)
    (X : CommComon A) : (tensorLeft X).IsCardinalAccessible κ :=
  ⟨fun J _ _ =>
    have : ∀ Y : A, PreservesColimitsOfShape J (tensorLeft Y) := fun Y =>
      (tensorLeft Y).preservesColimitsOfShape_of_isCardinalAccessible κ J
    inferInstance⟩

end UlmerBialgebras.Paper.ComonPresentable
