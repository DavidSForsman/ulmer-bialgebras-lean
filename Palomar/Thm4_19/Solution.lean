module

public import Foundations.CategoryTheory.Bicategory.PIE
public import UlmerBialgebras.Sec3.Models.Bialgebra
public import UlmerBialgebras.Sec3.Models.Semantics
public import UlmerBialgebras.Sec4.Proofs

/-!
# The solution of the Palomar entry for Theorem 4.19

The statements of `Palomar/Thm4_19/Challenge.lean` are proved in the library of this repository,
under the same names; this file imports the modules that prove them. Lean's Comparator checks that
it proves exactly the statements of the challenge (`Palomar/Thm4_19/comparator.json`).
`Palomar/Thm4_19/README.md` links each proof.

## The results

* `UlmerBialgebras.Paper.thm_4_19`: `UlmerBialgebras/Sec4/Proofs.lean`, line 473

## The lemmas that the challenge's definitions need

* `UlmerBialgebras.PreModel.interp_comp`: `UlmerBialgebras/Sec3/Models/Semantics.lean`, line 89
* `UlmerBialgebras.Product.lift₂_comp`: `Foundations/CategoryTheory/Bicategory/PIE.lean`, line 81
* `UlmerBialgebras.Product.lift₂_id`: `Foundations/CategoryTheory/Bicategory/PIE.lean`, line 88
* `UlmerBialgebras.Product.comp_lift`: `Foundations/CategoryTheory/Bicategory/PIE.lean`, line 150
* `UlmerBialgebras.PreModel.interp_app`: `UlmerBialgebras/Sec3/Models/Semantics.lean`, line 74
* `UlmerBialgebras.PreModel.interp_subst`: `UlmerBialgebras/Sec3/Models/Semantics.lean`, line 101
* `UlmerBialgebras.Model.sigTm_subst`: `UlmerBialgebras/Sec3/Models/Bialgebra.lean`, line 321
-/
