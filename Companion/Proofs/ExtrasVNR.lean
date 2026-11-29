module

public import Foundations.RingTheory.VonNeumannRegular

/-!
# Proofs: commutative von Neumann regular rings against Mathlib

Proves `UlmerBialgebras.Paper.isVonNeumannRegular_iff_isReduced_and_krullDimLE_zero` directly from
`UlmerBialgebras.IsVonNeumannRegular.iff_isReduced_and_krullDimLE_zero`.

## Main results

* `UlmerBialgebras.Paper.isVonNeumannRegular_iff_isReduced_and_krullDimLE_zero`: a commutative
  ring is von Neumann regular if and only if it is reduced and of Krull dimension at most zero.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Lemma 6.10,
  Corollary 6.11
* [M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah_introduction_1969],
  Chapter 3, Exercise 11
-/

@[expose] public section

universe u

namespace UlmerBialgebras.Paper

/-- **Commutative von Neumann regular rings are exactly the reduced rings of Krull dimension at
most zero** (additional checked result; [atiyah_introduction_1969], Chapter 3, Exercise 11):
bridges `UlmerBialgebras.IsVonNeumannRegular` (and its alias `IsVonNeumannRegularRing`) to
Mathlib's `IsReduced` and `Ring.KrullDimLE`. -/
theorem isVonNeumannRegular_iff_isReduced_and_krullDimLE_zero (R : Type u) [CommRing R] :
    IsVonNeumannRegular R ↔ IsReduced R ∧ Ring.KrullDimLE 0 R :=
  IsVonNeumannRegular.iff_isReduced_and_krullDimLE_zero

end UlmerBialgebras.Paper
