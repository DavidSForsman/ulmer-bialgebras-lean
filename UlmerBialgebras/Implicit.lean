module

public import UlmerBialgebras.Implicit.AlgTheory
public import UlmerBialgebras.Implicit.AlgTheoryFO
public import UlmerBialgebras.Implicit.AlgTranslations
public import UlmerBialgebras.Implicit.AlgTranslationsFO
public import UlmerBialgebras.Implicit.CartToAlgIso
public import UlmerBialgebras.Implicit.CatPIEComparison
public import UlmerBialgebras.Implicit.CatSmallProducts
public import UlmerBialgebras.Implicit.ClassicalTheories
public import UlmerBialgebras.Implicit.DefsAlgTranslations
public import UlmerBialgebras.Implicit.DefsClassical
public import UlmerBialgebras.Implicit.DefsDoctrinal
public import UlmerBialgebras.Implicit.Doctrinal
public import UlmerBialgebras.Implicit.DoctrinalBicat
public import UlmerBialgebras.Implicit.Example3_12
public import UlmerBialgebras.Implicit.FirstOrder
public import UlmerBialgebras.Implicit.FirstOrderSemantics
public import UlmerBialgebras.Implicit.LanguageIso
public import UlmerBialgebras.Implicit.LeftExtensionBicat
public import UlmerBialgebras.Implicit.ModelEvalOplax
public import UlmerBialgebras.Implicit.MonoidsPresentable
public import UlmerBialgebras.Implicit.RepresentablesAndProbes
public import UlmerBialgebras.Implicit.RightExtensionBicat
public import UlmerBialgebras.Implicit.SMonCells
public import UlmerBialgebras.Implicit.SMonInverses
public import UlmerBialgebras.Implicit.SMonMorphisms
public import UlmerBialgebras.Implicit.SubterminalMathlib
public import UlmerBialgebras.Implicit.TheoryMorphism
public import UlmerBialgebras.Implicit.TwoFunBridge
public import UlmerBialgebras.Implicit.WithInverses
public import UlmerBialgebras.Implicit.Lemmas.BoundedMonadicity
public import UlmerBialgebras.Implicit.Lemmas.CardinalMonadicityExtra
public import UlmerBialgebras.Implicit.Lemmas.CatCardinalMonadicityExtra
public import UlmerBialgebras.Implicit.Lemmas.ClassicalModels
public import UlmerBialgebras.Implicit.Lemmas.ClassicalModelsCMonGrp
public import UlmerBialgebras.Implicit.Lemmas.GrpPresentable
public import UlmerBialgebras.Implicit.Lemmas.HopfCommAbelian
public import UlmerBialgebras.Implicit.Lemmas.HopfCommPresentable
public import UlmerBialgebras.Implicit.Lemmas.ModelCardinalMonadicityUniv
public import UlmerBialgebras.Implicit.Lemmas.SMonComonModelEquiv
public import UlmerBialgebras.Implicit.Lemmas.SMonComonPresentable
public import UlmerBialgebras.Implicit.Lemmas.SMonPresentable

/-!
# Results that the paper uses without numbering them

Results that the paper states in passing, uses, or cites as known, without a numbered statement of
its own, and comparisons of its notions with independent definitions: for example, the categories of
models of the theories of monoids, commutative monoids and groups in a cartesian monoidal category
`C` are isomorphic to Mathlib's `Mon C`, `CommMon C` and `Grp C`
(`UlmerBialgebras.Implicit.ClassicalTheories`). Some proofs of the numbered results use them.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic]
-/
