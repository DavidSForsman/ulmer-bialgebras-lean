module

public import UlmerBialgebras.Extras.UniversalAlgebra.SymmetricMonoidalClosed
public import UlmerBialgebras.Implicit.MonoidsPresentable

/-!
# Monoids for the tensor product of models of a commutative theory

Let `C` be a braided locally presentable cartesian closed category and `T` a commutative
single-sorted theory with `Fn : Type`. The category `T.ModelCat C` of models is locally presentable
and symmetric monoidal closed under the tensor product `⊠` of models
(`UlmerBialgebras.Paper.UniversalAlgebra.commTheory_locallyPresentable_symmetricMonoidalClosed`).
In a closed category `X ⊠ -` is a left adjoint, so it preserves colimits, and so does `- ⊠ X`
by the braiding. So the results of `UlmerBialgebras/Implicit/MonoidsPresentable.lean` apply to
`V := (T.ModelCat C, ⊠)`:

* `commTheory_mon_isLocallyPresentable` (Theorem 5.11 (1)): the category `M^{T_Mon}` of monoids in
  `(T.ModelCat C, ⊠)` is accessible and locally presentable, and its forgetful functor to
  `T.ModelCat C` is accessible and monadic;
* `commTheory_mon_isMonadic2` (Theorem 7.7, monadic clause, with `A = {1}`): the
  forgetful functor is monadic in `CAT`;
* `commTheory_isLocallyPresentable_mon`: Mathlib's `Mon (T.ModelCat C)` is locally presentable.

**Remark (Hopf rings).** For `C = CommComon (ModuleCat k)` over a field `k`, which is cartesian
closed, and `T` the theory of abelian groups,
the models are the commutative and cocommutative Hopf algebras over `k`. The monoids for `⊠` are
then the (ungraded) Hopf rings of Ravenel and Wilson (D. C. Ravenel, W. S. Wilson, The Hopf ring
for complex cobordism, J. Pure Appl. Algebra 9 (1977)). This file does not formalize that
identification.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.commTheory_mon_isLocallyPresentable`
* `UlmerBialgebras.Paper.UniversalAlgebra.commTheory_mon_isMonadic2`
* `UlmerBialgebras.Paper.UniversalAlgebra.commTheory_isLocallyPresentable_mon`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Examples
  3.20 (1), Theorems 5.11 and 7.7
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits UlmerBialgebras UlmerBialgebras.Paper
  UlmerBialgebras.Paper.MonoidsPresentable

namespace UlmerBialgebras.Paper.UniversalAlgebra

section Closed

variable (V : Type (u + 1)) [Category.{u} V] [MonoidalCategory V] [MonoidalClosed V]

/-- In a monoidal closed category, every `X ⊗ -` preserves colimits: it is a left adjoint. -/
lemma preservesColimits_tensorLeft_of_closed (X : V) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- In a braided monoidal closed category, every `- ⊗ X` preserves colimits: it is isomorphic to
`X ⊗ -` by the braiding. -/
lemma preservesColimits_tensorRight_of_closed [BraidedCategory V] (X : V) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  have := preservesColimits_tensorLeft_of_closed V X
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end Closed

variable {Fn : Type} {arity : Fn → ℕ} (C : Type (u + 1)) [Category.{u} C]
  [CartesianMonoidalCategory C] [MonoidalClosed C] [IsLocallyPresentable.{u} C] [BraidedCategory C]
  {T : (MSLanguage.single Fn arity).Theory} (hT : T.IsCommutativeIn C)

/-- **Monoids for the tensor product of models, by Theorem 5.11 (1).** For a commutative
single-sorted theory `T` and a braided locally presentable cartesian closed category `C`, the
category `M^{T_Mon}` of monoids in `(T.ModelCat C, ⊠)` is accessible and locally presentable, and
its forgetful functor `u_B` to `T.ModelCat C` is accessible and monadic. -/
theorem commTheory_mon_isLocallyPresentable :
    letI := modelCatMonoidalCategory.{u, u + 1} C hT
    letI := singleSorted_isLocallyPresentable.{u, u + 1} C T
    letI := modelCatMonoidalClosed.{u, u + 1} C hT
    letI := modelCatSymmetricCategory.{u, u + 1} C hT
    letI := preservesColimits_tensorLeft_of_closed (T.ModelCat C)
    letI := preservesColimits_tensorRight_of_closed (T.ModelCat C)
    (IsAccessibleCategory.{u} ((monEquifier (T.ModelCat C)).pt : Type (u + 1)) ∧
        Functor.IsAccessible.{u}
          ((monDatum (T.ModelCat C)).uB (monEquifier (T.ModelCat C))).toFunctor) ∧
      IsLocallyPresentable.{u} ((monEquifier (T.ModelCat C)).pt : Type (u + 1)) ∧
      Nonempty (MonadicRightAdjoint
        ((monDatum (T.ModelCat C)).uB (monEquifier (T.ModelCat C))).toFunctor) :=
  letI := modelCatMonoidalCategory.{u, u + 1} C hT
  letI := singleSorted_isLocallyPresentable.{u, u + 1} C T
  letI := modelCatMonoidalClosed.{u, u + 1} C hT
  letI := modelCatSymmetricCategory.{u, u + 1} C hT
  letI := preservesColimits_tensorLeft_of_closed (T.ModelCat C)
  letI := preservesColimits_tensorRight_of_closed (T.ModelCat C)
  monEquifier_isLocallyPresentable (T.ModelCat C)

/-- **Monoids for the tensor product of models, by Theorem 7.7** (monadic clause, in `CAT` with
the bi-dense class `A = {1}`): `u_B` from the monoids in `(T.ModelCat C, ⊠)` is monadic in
`CAT`. -/
theorem commTheory_mon_isMonadic2 :
    letI := modelCatMonoidalCategory.{u, u + 1} C hT
    letI := singleSorted_isLocallyPresentable.{u, u + 1} C T
    letI := modelCatMonoidalClosed.{u, u + 1} C hT
    letI := modelCatSymmetricCategory.{u, u + 1} C hT
    letI := preservesColimits_tensorLeft_of_closed (T.ModelCat C)
    letI := preservesColimits_tensorRight_of_closed (T.ModelCat C)
    IsMonadic2 ((monDatum (T.ModelCat C)).uB (monEquifier (T.ModelCat C))) :=
  letI := modelCatMonoidalCategory.{u, u + 1} C hT
  letI := singleSorted_isLocallyPresentable.{u, u + 1} C T
  letI := modelCatMonoidalClosed.{u, u + 1} C hT
  letI := modelCatSymmetricCategory.{u, u + 1} C hT
  letI := preservesColimits_tensorLeft_of_closed (T.ModelCat C)
  letI := preservesColimits_tensorRight_of_closed (T.ModelCat C)
  monEquifier_isMonadic2 (T.ModelCat C)

/-- **Mathlib's monoids in `(T.ModelCat C, ⊠)` form a locally presentable category**: `M^{T_Mon}`
is isomorphic to `Mon (T.ModelCat C)` (`ex_3_20_1`). -/
theorem commTheory_isLocallyPresentable_mon :
    letI := modelCatMonoidalCategory.{u, u + 1} C hT
    IsLocallyPresentable.{u} (Mon (T.ModelCat C)) := by
  let _ := modelCatMonoidalCategory.{u, u + 1} C hT
  let _ := singleSorted_isLocallyPresentable.{u, u + 1} C T
  let _ := modelCatMonoidalClosed.{u, u + 1} C hT
  let _ := modelCatSymmetricCategory.{u, u + 1} C hT
  let _ := preservesColimits_tensorLeft_of_closed (T.ModelCat C)
  let _ := preservesColimits_tensorRight_of_closed (T.ModelCat C)
  obtain ⟨F, G, hFG, hGF, -⟩ := ex_3_20_1.{u + 1, u} (T.ModelCat C)
  have : IsLocallyPresentable.{u} (MonEx.ThyObj.{u, u + 1} (T.ModelCat C)) :=
    (commTheory_mon_isLocallyPresentable C hT).2.1
  exact (CategoryTheory.Equivalence.mk F G (eqToIso hFG.symm) (eqToIso hGF)).isLocallyPresentable

end UlmerBialgebras.Paper.UniversalAlgebra
