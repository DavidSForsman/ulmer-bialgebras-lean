module

public import UlmerBialgebras.Sec2.Statements
public import UlmerBialgebras.Sec3.Statements
public import UlmerBialgebras.Sec3.StatementsExBicat
public import UlmerBialgebras.Sec3.StatementsMonadAlgObject
public import UlmerBialgebras.Sec3.StatementsTheories
public import UlmerBialgebras.Sec4.Statements
public import UlmerBialgebras.Sec4.StatementsEx420
public import UlmerBialgebras.Sec4.StatementsHopf
public import UlmerBialgebras.Sec4.StatementsRelativelyAlgebraic
public import UlmerBialgebras.Sec5.Statements
public import UlmerBialgebras.Sec5.StatementsUniversalAlgebra
public import UlmerBialgebras.Sec6.Statements
public import UlmerBialgebras.Sec6.StatementsHopf
public import UlmerBialgebras.Sec6.StatementsLoc
public import UlmerBialgebras.Sec7.Statements
public import UlmerBialgebras.Sec7.StatementsVariant
public import UlmerBialgebras.AppendixA.Statements
public import UlmerBialgebras.AppendixA.StatementsA3A5
public import UlmerBialgebras.Sec3.Defs
public import UlmerBialgebras.Sec3.DefsHopfModel
public import UlmerBialgebras.Sec3.DefsLaxLimit
public import UlmerBialgebras.Sec3.DefsLoc
public import UlmerBialgebras.Sec3.DefsMonModel
public import UlmerBialgebras.Sec3.DefsMonadAlgObject
public import UlmerBialgebras.Sec3.DefsPsFun
public import UlmerBialgebras.Sec3.DefsTransposedDatum
public import UlmerBialgebras.Sec4.Defs
public import UlmerBialgebras.Sec4.DefsEx420
public import UlmerBialgebras.Sec4.DefsExt
public import UlmerBialgebras.Sec4.DefsRelativelyAlgebraic
public import UlmerBialgebras.Sec5.Defs
public import UlmerBialgebras.Sec5.DefsCart
public import UlmerBialgebras.Sec5.DefsKanIns
public import UlmerBialgebras.Sec6.Defs
public import UlmerBialgebras.Sec6.DefsAlgTheory
public import UlmerBialgebras.Sec6.DefsGrp
public import UlmerBialgebras.Sec6.DefsHopf
public import UlmerBialgebras.Sec6.DefsLoc
public import UlmerBialgebras.Sec6.DefsTheoryMorphism
public import UlmerBialgebras.Sec7.Defs
public import UlmerBialgebras.Sec7.DefsVariant
public import UlmerBialgebras.AppendixA.Defs
public import UlmerBialgebras.AppendixA.DefsForest
public import UlmerBialgebras.AppendixA.DefsReverse
public import UlmerBialgebras.AppendixA.DefsThree

/-!
# The statements of the paper

Every numbered definition and result of the paper, stated in Lean, section by section, with `sorry`
in place of the proofs: `UlmerBialgebras/SecN/Statements*.lean` states the results of Section N
(`AppendixA/` for Appendix A), and `UlmerBialgebras/SecN/Defs*.lean` holds the paper's definitions
that the library lacks or has in another form (a few of them serve only the proofs and the results
of `UlmerBialgebras.Implicit`).

Each statement is proved under the same name in a file `UlmerBialgebras/SecN/Proofs*.lean`: the file
with the matching name (`StatementsHopf.lean` is proved in `ProofsHopf.lean`, and so on), except the
results of a section's `Statements.lean` that `UlmerBialgebras/Sec5/ProofsViaSec7.lean`,
`UlmerBialgebras/Sec6/ProofsCor6_7to6_9.lean` and `UlmerBialgebras/Sec6/ProofsThm6_6.lean` prove.
The root `UlmerBialgebras.Proofs` imports all of them. Lean's Comparator (`comparator.json`) checks
that the proofs prove exactly these statements.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic]
-/
