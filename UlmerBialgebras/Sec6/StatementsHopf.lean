module

public import Mathlib.CategoryTheory.Monoidal.Grp
public import UlmerBialgebras.Sec6.DefsHopf
public import UlmerBialgebras.Sec6.DefsTheoryMorphism
public import Foundations.CategoryTheory.Factorization.ExactCategory

/-!
# Corollary 6.11 (statements)

`T` ranges over the multi-sorted theories of universal algebra extending the theory of groups in
each sort: an equational theory `T` over `UniversalAlgebra.grpExtLanguage S Fn' arity' argSorts'
resSort'`, the many-sorted language of groups in each sort `s ∈ S` together with further function
symbols `Fn'`, that contains the group axioms translated along the inclusion
`UniversalAlgebra.grpInl` (`∀ φ ∈ grpEqTheory S, grpInl.translateEquation φ ∈ T`). For a category
`B` with finite products, `B^T` is `T.ModelCat B`, the category of models of `T` in `B`.

Exactness is Barr-exactness, `CategoryTheory.BarrExact`: a regular category in Mathlib's sense in
which every equivalence relation (Mathlib's `IsEquivalenceRelation`) is effective. It is the
paper's Definition 6.4 by `def_6_4_exact`.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_barrExact_moduleCat`: for a commutative von
  Neumann regular ring `R`, the models of `T` in the cocommutative comonoids of `Mod_R^op` and of
  `Mod_R = ModuleCat.{u} R` (objects in `Type (u + 1)`, morphisms in `Type u`) form Barr-exact
  categories (Corollary 6.11).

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
* "commutative regular ring $R$" ↦ `[CommRing R] (hR : IsVonNeumannRegularRing R)`: "regular" is
  read as von Neumann regular.
* "$T$ a multi-sorted theory of universal algebra extending the theory of groups in each sort" ↦
  an equational theory `T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory`, over the
  language of groups in each sort of `S` with further function symbols `Fn'`, containing the
  translated group axioms (`hT`).
* "$(\Comon_A^\coc)^T$" ↦ `T.ModelCat (CategoryTheory.CommComon A)`, the category of models.
* "$A = \Mod_R^\mathrm{op}$" and "$A = \Mod_R$" ↦ `(ModuleCat.{u} R)ᵒᵖ` and `ModuleCat.{u} R`
  (with objects in `Type (u + 1)` and morphisms in `Type u`).
* "exact" ↦ `CategoryTheory.BarrExact`.

**Deviations.**
- reading: "commutative regular ring" as von Neumann regular (`IsVonNeumannRegularRing`), the
  sense in which the paper uses "regular ring".
-/
theorem modelCat_barrExact_moduleCat {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S}
    (R : Type u) [CommRing R] (hR : IsVonNeumannRegularRing R)
    (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T) :
    BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ)) ∧
      BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R))) := sorry

end UlmerBialgebras.Paper.UniversalAlgebra
