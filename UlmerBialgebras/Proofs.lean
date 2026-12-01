module

public import UlmerBialgebras.Sec2.Proofs
public import UlmerBialgebras.Sec3.Proofs
public import UlmerBialgebras.Sec3.ProofsExBicat
public import UlmerBialgebras.Sec3.ProofsMonadAlgObject
public import UlmerBialgebras.Sec3.ProofsTheories
public import UlmerBialgebras.Sec4.Proofs
public import UlmerBialgebras.Sec4.ProofsEx420
public import UlmerBialgebras.Sec4.ProofsHopf
public import UlmerBialgebras.Sec4.ProofsRelativelyAlgebraic
public import UlmerBialgebras.Sec5.Proofs
public import UlmerBialgebras.Sec5.ProofsUniversalAlgebra
public import UlmerBialgebras.Sec5.ProofsViaSec7
public import UlmerBialgebras.Sec6.Proofs
public import UlmerBialgebras.Sec6.ProofsCor6_7to6_9
public import UlmerBialgebras.Sec6.ProofsHopf
public import UlmerBialgebras.Sec6.ProofsLoc
public import UlmerBialgebras.Sec6.ProofsThm6_6
public import UlmerBialgebras.Sec7.Proofs
public import UlmerBialgebras.Sec7.ProofsVariant
public import UlmerBialgebras.AppendixA.Proofs
public import UlmerBialgebras.AppendixA.ProofsA3A5

/-!
# The proofs of the paper

The proofs of the statements of `UlmerBialgebras.Statements`, section by section, under the same
names: `UlmerBialgebras/SecN/Proofs*.lean` proves the statements of
`UlmerBialgebras/SecN/Statements*.lean`, each in the file with the matching name, except the results
of a section's `Statements.lean` that `UlmerBialgebras/Sec5/ProofsViaSec7.lean`,
`UlmerBialgebras/Sec6/ProofsCor6_7to6_9.lean` and `UlmerBialgebras/Sec6/ProofsThm6_6.lean` prove.
The lemmas that only these proofs need are in `UlmerBialgebras/SecN/Lemmas/`; the results that the
paper uses without stating them as numbered results are in `UlmerBialgebras.Implicit`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic]
-/
