module

public import UlmerBialgebras.Paper.Sec6DefsTheoryMorphism
public import UlmerBialgebras.Proofs.Sec6.GrpPresentable

/-!
# Local presentability of the categories of Corollary 6.11 over `Mod_R`

Corollary 6.11 of [forsman2026syntactic]
(`UlmerBialgebras/Proofs/Sec6/UniversalAlgebra/Exactness.lean`) concerns the models `T.ModelCat
(CommComon (ModuleCat R))` of an equational theory `T` over `grpExtLanguage S Fn' …`, with sorts and
function symbols in any universe `u₁`. When `S` and `Fn'` are `u`-small, these categories are
locally presentable: the language is shrunk into `Type u` without changing its models
(`MSLanguage.shrinkEquiv`), and Corollary 5.8 at a fixed regular cardinal applies
(`GrpPresentable.isLocallyPresentable_modelCat_commComon_moduleCat`).

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_isLocallyPresentable_moduleCat`: for
  `[Small.{u} S] [Small.{u} Fn']`, the models of `T` in `Comon^coc(Mod_R)` form a locally
  presentable category.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Corollaries 5.8
  and 6.11
-/

@[expose] public section

universe u u₁

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Cart MSLanguage

/-- **The models of a theory of Corollary 6.11 in `Comon^coc(Mod_R)` form a locally presentable
category**, for every commutative ring `R` and every equational theory `T` over
`grpExtLanguage S Fn' …` whose sorts and further function symbols are `u`-small
(`[Small.{u} S]`, `[Small.{u} Fn']`). This is
`GrpPresentable.isLocallyPresentable_modelCat_commComon_moduleCat`; the function symbols
`(S × GrpFn) ⊕ Fn'` of the language are `u`-small. -/
theorem modelCat_isLocallyPresentable_moduleCat {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S} [Small.{u} S] [Small.{u} Fn']
    (R : Type u) [CommRing R] (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory) :
    IsLocallyPresentable.{u} (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R))) :=
  have : Small.{u} (grpExtLanguage S Fn' arity' argSorts' resSort').Functions :=
    inferInstanceAs (Small.{u} ((S × GrpFn) ⊕ Fn'))
  have : Small.{u} (grpExtLanguage S Fn' arity' argSorts' resSort').Sorts :=
    inferInstanceAs (Small.{u} S)
  GrpPresentable.isLocallyPresentable_modelCat_commComon_moduleCat R T

end UlmerBialgebras.Paper.UniversalAlgebra
