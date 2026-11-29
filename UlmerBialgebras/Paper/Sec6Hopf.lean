module

public import Mathlib.CategoryTheory.Monoidal.Grp
public import UlmerBialgebras.Paper.Sec6DefsHopf
public import UlmerBialgebras.Paper.Sec6DefsTheoryMorphism
public import Foundations.CategoryTheory.Factorization.ExactCategory

/-!
# Challenge: Corollary 6.11

`T` ranges over the multi-sorted theories of universal algebra extending the theory of groups in
each sort: an equational theory `T` over `UniversalAlgebra.grpExtLanguage S Fn' arity' argSorts'
resSort'`, the many-sorted language of groups in each sort `s ∈ S` together with further function
symbols `Fn'`, that contains the group axioms translated along the inclusion
`UniversalAlgebra.grpInl` (`∀ φ ∈ grpEqTheory S, grpInl.translateEquation φ ∈ T`). For a category
`B` with finite products, `B^T` is `T.ModelCat B`, the category of models of `T` in `B`.

Exactness is Barr-exactness `CategoryTheory.BarrExact` (Mathlib's regular categories in which
every equivalence relation is effective), which is the paper's Definition 6.4 by `def_6_4_exact`.
It is used both in the hypothesis on cocommutative Hopf monoids and in the conclusions.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_barrExact_moduleCat`: the same for
  `Mod_R = ModuleCat.{u} R`, with objects in `Type (u + 1)` and morphisms in `Type u`
  (Corollary 6.11).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 6.11 (with Lemma 6.10, Corollary 6.9)
* [M. Gran, F. Sterck, J. Vercruysse, *A semi-abelian extension of a theorem by Takeuchi*]
  [GRAN20194171]
* [D. Forsman, *On the semi-abelianness of affine group schemes*]
  [forsman2026semiabeliannessaffinegroupschemes]
* [M. Bevilacqua, *Coalgebraic Models of Ω-Groups*][bevilacquaCoalgebraicModelsOmega2026]
* [M. Gran, A. Sciandra, *Hopf braces and semi-abelian categories*][granHopfBracesSemiabelian2026]
* [A. Agore, A. Chirvasitu, *On the category of Hopf braces*][agoreCategoryHopfBraces2026]
* [I. Angiono, C. Galindo, L. Vendramin, *Hopf braces and Yang-Baxter operators*][Angiono_2016]
-/

@[expose] public section

universe u v u₁

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory Cart Loc MSLanguage

/-- **Corollary 6.11, for `ModuleCat R`** ([forsman2026syntactic], §6).

```latex
Consider a commutative regular ring $R$. Let $T$ be a multi-sorted theory of universal algebra
extending the theory of groups in each sort $s\in S$. Then $(\Comon_A^\coc)^T$ is exact for $A =
\Mod_R, \Mod_R^\mathrm{op}$.
```

**Reading.**
* "commutative regular ring $R$" ↦ `[CommRing R] (hR : IsVonNeumannRegularRing R)`.
* "$T$ a multi-sorted theory of universal algebra extending the theory of groups in each sort" ↦
  an equational theory `T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory`, over the
  language of groups in each sort of `S` with further function symbols `Fn'`, containing the
  translated group axioms (`hT`).
* "$(\Comon_A^\coc)^T$" ↦ `T.ModelCat (CategoryTheory.CommComon A)`, the category of models.
* "$A = \Mod_R^\mathrm{op}$" and "$A = \Mod_R$" ↦ `(ModuleCat.{u} R)ᵒᵖ` and `ModuleCat.{u} R`
  (with objects in `Type (u + 1)` and morphisms in `Type u`).
* "exact" ↦ `CategoryTheory.BarrExact`.

**Deviations.**
- stronger: also proves the case the paper cites from Gran, Sterck and Vercruysse: Hopf_k^coc is
  Barr-exact for every field k (CHALLENGE.md, *Stronger than the paper*).
-/
theorem modelCat_barrExact_moduleCat {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S}
    (R : Type u) [CommRing R] (hR : IsVonNeumannRegularRing R)
    (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T) :
    BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ)) ∧
      BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R))) := sorry

end UlmerBialgebras.Paper.UniversalAlgebra
