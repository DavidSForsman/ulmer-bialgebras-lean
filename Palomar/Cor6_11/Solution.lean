module

public import Foundations.CategoryTheory.Monoidal.CocommProducts
public import UlmerBialgebras.Sec6.DefsAlgTheory
public import UlmerBialgebras.Sec6.ProofsHopf

/-!
# The solution of the Palomar entry for Corollary 6.11

The statements of `Palomar/Cor6_11/Challenge.lean` are proved in the library of this repository,
under the same names; this file imports the modules that prove them. Lean's Comparator checks that
it proves exactly the statements of the challenge (`Palomar/Cor6_11/comparator.json`).
`Palomar/Cor6_11/README.md` links each proof.

## The results

* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_barrExact_moduleCat`:
  `UlmerBialgebras/Sec6/ProofsHopf.lean`, line 65

## The lemmas that the challenge's definitions need

* `UlmerBialgebras.CocommComon.isComonHom_fst`:
  `Foundations/CategoryTheory/Monoidal/CocommProducts.lean`, line 136
* `UlmerBialgebras.CocommComon.isComonHom_lift`:
  `Foundations/CategoryTheory/Monoidal/CocommProducts.lean`, line 199
* `UlmerBialgebras.Paper.grpEquation_neZero_one`:
  `UlmerBialgebras/Sec6/DefsAlgTheory.lean`, line 186
* `UlmerBialgebras.CocommComon.lift_fst`:
  `Foundations/CategoryTheory/Monoidal/CocommProducts.lean`, line 94
* `UlmerBialgebras.CocommComon.lift_snd`:
  `Foundations/CategoryTheory/Monoidal/CocommProducts.lean`, line 103
* `UlmerBialgebras.CocommComon.comul_tensorμ`:
  `Foundations/CategoryTheory/Monoidal/CocommProducts.lean`, line 116
* `UlmerBialgebras.CocommComon.hom_ext`:
  `Foundations/CategoryTheory/Monoidal/CocommProducts.lean`, line 215
-/
