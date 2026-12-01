module

public import UlmerBialgebras.Sec7.Density.AAdjointRep
public import UlmerBialgebras.Sec7.Proofs

/-!
# The solution of the Palomar entry for Theorem 7.7

The statements of `Palomar/Thm7_7/Challenge.lean` are proved in the library of this repository,
under the same names; this file imports the modules that prove them. Lean's Comparator checks that
it proves exactly the statements of the challenge (`Palomar/Thm7_7/comparator.json`).
`Palomar/Thm7_7/README.md` links each proof.

## The results

* `UlmerBialgebras.Paper.thm_7_7`: `UlmerBialgebras/Sec7/Proofs.lean`, line 147
* `UlmerBialgebras.Paper.thm_7_7_monadic`: `UlmerBialgebras/Sec7/Proofs.lean`, line 170

## The lemmas that the challenge's definitions need

* `CategoryTheory.Bicategory.Adjunction.postcompUnit_naturality`:
  `UlmerBialgebras/Sec7/Density/AAdjointRep.lean`, line 48
* `CategoryTheory.Bicategory.Adjunction.postcompCounit_naturality`:
  `UlmerBialgebras/Sec7/Density/AAdjointRep.lean`, line 66
* `CategoryTheory.Bicategory.Adjunction.postcompAdj_left_triangle`:
  `UlmerBialgebras/Sec7/Density/AAdjointRep.lean`, line 82
* `CategoryTheory.Bicategory.Adjunction.postcompAdj_right_triangle`:
  `UlmerBialgebras/Sec7/Density/AAdjointRep.lean`, line 98
-/
