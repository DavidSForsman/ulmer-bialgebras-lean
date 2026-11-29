module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Hopf.Cocommutative.HopfBiIdeal
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# The antipode of a cocommutative Hopf algebra is involutive

Mathlib proves that the antipode of an arbitrary Hopf algebra `H` over a commutative ring `k` is
an anti-morphism of algebras,
`HopfAlgebra.antipode_mul_antidistrib` and `HopfAlgebra.antipode_comp_mul_comp_comm`.  This file
keeps the further result for a **cocommutative** `H`: the antipode is involutive, `S ∘ S = id`.

## Main results

* `HopfAlgebra.Cocommutative.antipode_antipode`: for a **cocommutative** `H` the antipode is
  involutive, `S ∘ S = id`.

## References

* [M. E. Sweedler, *Hopf algebras*][Sweedler], 4.0.1
* [S. Montgomery, *Hopf algebras and their actions on rings*][Montgomery1993], Section 1.5
* [K. Newman, *A correspondence between bi-ideals and sub-Hopf algebras in cocommutative Hopf
  algebras*][Newman1975]
-/

@[expose] public section

open TensorProduct Coalgebra HopfAlgebra WithConv

namespace HopfAlgebra.Cocommutative


/-! ### The antipode of a cocommutative Hopf algebra is involutive -/

section Involutive

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]

/-- The Sweedler representation with the two legs exchanged; available because `H` is
cocommutative. -/
noncomputable def Repr.swap {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    Coalgebra.Repr k x ι where
  index := r.index
  left := r.right
  right := r.left
  eq := by
    have hcomm := congr($(Coalgebra.IsCocomm.comm_comp_comul (R := k) (A := H)) x)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hcomm
    rw [← hcomm, ← r.eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl

/-- `∑ x₍₂₎ S(x₍₁₎) = ε(x) 1` for a cocommutative Hopf algebra. -/
lemma sum_right_mul_antipode_left {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    ∑ i ∈ r.index, r.right i * antipode k (r.left i) = (counit (R := k) x) • (1 : H) :=
  HopfAlgebra.sum_mul_antipode_eq_smul (Repr.swap r)

/-- **The antipode of a cocommutative Hopf algebra is involutive**: `S (S x) = x`. -/
theorem antipode_antipode (x : H) : antipode k (antipode k x) = x := by
  have hAId : toConv (antipode k : H →ₗ[k] H) * toConv (LinearMap.id (R := k) (M := H)) = 1 := by
    apply toConv_injective
    ext y
    rw [(ℛ k y).convMul_apply]
    simpa [Algebra.algebraMap_eq_smul_one] using HopfAlgebra.sum_antipode_mul_eq_smul (ℛ k y)
  have hA2A : toConv ((antipode k : H →ₗ[k] H) ∘ₗ (antipode k : H →ₗ[k] H)) *
      toConv (antipode k : H →ₗ[k] H) = 1 := by
    apply toConv_injective
    ext y
    rw [(ℛ k y).convMul_apply]
    have hstep : ∀ i ∈ (ℛ k y).index,
        (antipode k (antipode k ((ℛ k y).left i))) * antipode k ((ℛ k y).right i)
          = antipode k ((ℛ k y).right i * antipode k ((ℛ k y).left i)) := by
      intro i _
      rw [antipode_mul_antidistrib]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [Finset.sum_congr rfl hstep, ← map_sum, sum_right_mul_antipode_left (ℛ k y)]
    simp [Algebra.algebraMap_eq_smul_one]
  have h : toConv ((antipode k : H →ₗ[k] H) ∘ₗ (antipode k : H →ₗ[k] H))
      = toConv (LinearMap.id (R := k) (M := H)) :=
    left_inv_eq_right_inv hA2A hAId
  have := congr($(congrArg WithConv.ofConv h) x)
  simpa using this

end Involutive

/-! ### The antipode exchanges the left and the right bi-ideal of a sub-Hopf algebra -/

section TauRight

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

end TauRight

end HopfAlgebra.Cocommutative
