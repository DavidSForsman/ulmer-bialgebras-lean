module

public import UlmerBialgebras.Paper.Sec4Defs2
public import UlmerBialgebras.Paper.Sec5Defs2
public import UlmerBialgebras.Paper.Sec6Defs2
public import UlmerBialgebras.Examples.SignatureEx
public import UlmerBialgebras.Examples.MonModel
public import AffineGroupSchemes.VonNeumannRegular
public import Foundations.CategoryTheory.Limits.SiftedShapes
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import UlmerBialgebras.Paper.Sec3DefsLoc

/-!
# Section 6: localization of `Mod_R`-models

The `Σ_SMon`-model `modCatModel` of `ModuleCat R` and the localized signature category
`locSigCat` used in Lemma 6.10.

## Main results

* `UlmerBialgebras.Paper.Loc.modCatModel`
* `UlmerBialgebras.Paper.Loc.locSigCat`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Lemma 6.10
-/

@[expose] public section

universe v u s₁ s₂

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory MonoidalCategory

/-! ## The model `Mod_R` and localizations -/

section Mod

variable (R : Type u) [CommRing R]

/-- **`Mod_R` at its own size, as a `Σ_SMon`-model in `CAT`**: `ModuleCat.{u} R`, an object of
`Cat.{u, u + 1}` (objects in `Type (u + 1)`, morphisms in `Type u`). -/
abbrev modCatModel : Model SigEx.smonSig Cat.{u, u + 1} := smonModel (ModuleCat.{u} R)

/-- The localization `L_p^S : ∏_{s ∈ S} Mod_R → ∏_{s ∈ S} Mod_{R_p}` for `modCatModel`,
componentwise `M ↦ R_p ⊗_R M` (`ModuleCat.extendScalars`), for a 1-signature in arbitrary universes
and any chosen size-`s₁` products in `Cat.{u, u + 1}`. -/
noncomputable def locSigCat (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig)
    [HasChosenProductsOfSize.{s₁} Cat.{u, u + 1}] (p : Ideal R) [p.IsPrime] :
    ((modCatModel R).P0 sg).pt ⟶ ((modCatModel (Localization.AtPrime p)).P0 sg).pt :=
  ((modCatModel (Localization.AtPrime p)).P0 sg).lift fun s =>
    (((modCatModel R).P0 sg).π s ≫
        (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p))).toCatHom)

end Mod

end UlmerBialgebras.Paper.Loc
