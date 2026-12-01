module

public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# The counit law for Sweedler representations

A Sweedler-calculus lemma used in the proof of Takeuchi's faithful flatness theorem: the counit law
in the form `∑ ε(xᵢ'') • xᵢ' = x`. The products of representations, `Coalgebra.Repr.mul`
(`Δ(xy) = ∑ xᵢ'yⱼ' ⊗ xᵢ''yⱼ''`), are Mathlib's, in `Mathlib.RingTheory.Bialgebra.TensorProduct`,
which this file imports.

## Main results

* `Coalgebra.sum_smul_counit`: for a representation `r` of `Δ a`,
  `∑ i ∈ r.index, ε (r.right i) • r.left i = a`.

## References

* [M. E. Sweedler, *Hopf algebras*][Sweedler], Chapter I
* [M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*][Takeuchi1972]
-/

@[expose] public section

namespace Coalgebra

open _root_.TensorProduct

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

variable {a : A}

/-- The counit law `∑ ε(a₍₂₎) • a₍₁₎ = a`. -/
lemma sum_smul_counit {ι : Type*} (r : Repr R a ι) :
    ∑ i ∈ r.index, (counit (R := R) (r.right i)) • r.left i = a := by
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
    one_smul] using congr(TensorProduct.lift ((LinearMap.lsmul R A).flip)
      $(sum_tmul_counit_eq (R := R) r))

end Coalgebra
