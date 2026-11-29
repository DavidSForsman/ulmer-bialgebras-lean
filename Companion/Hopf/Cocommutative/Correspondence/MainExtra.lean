module

public import Hopf.Cocommutative.Correspondence.Main
public import Hopf.Cocommutative.CoinvAntipode

/-!
# Newman's correspondence as an order isomorphism

This companion file to `Hopf/Cocommutative/Correspondence/Main.lean` upgrades the bijection
`HopfAlgebra.Cocommutative.Correspondence.tauEquiv` to an order isomorphism
`HopfAlgebra.Cocommutative.Correspondence.tauOrderIso` using the Galois connection
`HopfAlgebra.Cocommutative.galoisConnection_tauMap_muMap`.

## Main results

* `HopfAlgebra.Cocommutative.Correspondence.tauOrderIso`: Newman's correspondence as an order
  isomorphism between sub-Hopf algebras and left bi-ideals.

## References

* [K. Newman, *A correspondence between bi-ideals and sub-Hopf algebras in cocommutative Hopf
  algebras*][Newman1975], Theorems 3.1–3.4
-/

@[expose] public section

universe u

open Coalgebra HopfAlgebra

namespace HopfAlgebra.Cocommutative.Correspondence

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [Coalgebra.IsCocomm k H]

/-- Newman's correspondence as an order isomorphism: by the Galois connection,
`τ K ≤ τ L ↔ K ≤ μ (τ L) = L` (Newman [Newman1975]). -/
noncomputable def tauOrderIso : SubHopfAlg k H ≃o LeftBiIdeal k H where
  toEquiv := tauEquiv
  map_rel_iff' {K L} := by
    simpa only [tauEquiv, Equiv.coe_fn_mk, muMap_tauMap] using
      galoisConnection_tauMap_muMap K (tauMap L)

end HopfAlgebra.Cocommutative.Correspondence
