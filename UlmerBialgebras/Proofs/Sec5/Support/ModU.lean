module

public import UlmerBialgebras.Paper.Sec3DefsLoc
public import UlmerBialgebras.Paper.Sec6DefsLoc
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# `Mod_R` with lifted hom-sets, and its localizations

`ModuleCat.{u} R` with its hom-sets lifted to `Type (u + 1)`, an object of `Cat.{u + 1, u + 1}`,
as a `Σ_SMon`-model, and the localizations `M ↦ R_p ⊗_R M` on it. Lemma 6.10 is stated for
`ModuleCat.{u} R` itself (`Loc.modCatModel`, `UlmerBialgebras/Paper/Sec6DefsLoc.lean`); this copy is
the change of universe of that model, and the proofs of Corollary 6.11 and the old form of Lemma
6.10 use it.

## Main results

* `UlmerBialgebras.Paper.Loc.ModU R`: the category of `R`-modules with its hom-sets lifted to
  `Type (u + 1)`. The symmetric monoidal structure is transported from `ModuleCat.{u} R`.
* `UlmerBialgebras.Paper.Loc.modEquiv R`: the identification of `ModuleCat.{u} R` with `ModU R`.
* `UlmerBialgebras.Paper.Loc.modModel R`: `ModU R` as a `Σ_SMon`-model.
* `UlmerBialgebras.Paper.Loc.locFunctor R p`: the localization `M ↦ R_p ⊗_R M` on `ModU`.
* `UlmerBialgebras.Paper.Loc.locSig R sg p`: the localization on `∏_{s ∈ S} ModU R`,
  componentwise.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Lemma 6.10
  and Corollary 6.11
* [M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*]
  [atiyah_introduction_1969], Chapter 3
-/

@[expose] public section

universe u

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory MonoidalCategory

section Mod

variable (R : Type u) [CommRing R]

/-- `R`-modules, with hom-sets lifted to `Type (u + 1)`, carrying the symmetric monoidal
structure transported from `ModuleCat.{u} R`. -/
abbrev ModU : Type (u + 1) :=
  Monoidal.Transported (ULiftHom.equiv : ModuleCat.{u} R ≌ ULiftHom.{u + 1} (ModuleCat.{u} R))

/-- The identification of `ModuleCat.{u} R` with `ModU R`. -/
abbrev modEquiv : ModuleCat.{u} R ≌ ModU R :=
  Monoidal.equivalenceTransported
    (ULiftHom.equiv : ModuleCat.{u} R ≌ ULiftHom.{u + 1} (ModuleCat.{u} R))

/-- **`Mod_R` as a `Σ_SMon`-model in `CAT`.** -/
abbrev modModel : Model SigEx.smonSig Cat.{u + 1, u + 1} := smonModel (ModU R)

/-- The localization `L_p : Mod_R → Mod_{R_p}`, `M ↦ R_p ⊗_R M` (Lemma 6.10 of
[forsman2026syntactic]; Atiyah–Macdonald [atiyah_introduction_1969], Chapter 3). -/
noncomputable def locFunctor (p : Ideal R) [p.IsPrime] : ModU R ⥤ ModU (Localization.AtPrime p) :=
  (modEquiv R).inverse ⋙ ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p)) ⋙
    (modEquiv (Localization.AtPrime p)).functor

/-- The localization `L_p^S : M₀ → N₀` on the product `∏_{s ∈ S} Mod_R`, componentwise. -/
noncomputable def locSig (sg : OneSig SigEx.smonSig) (p : Ideal R) [p.IsPrime] :
    ((modModel R).P0 sg).pt ⟶ ((modModel (Localization.AtPrime p)).P0 sg).pt :=
  ((modModel (Localization.AtPrime p)).P0 sg).lift fun s =>
    (((modModel R).P0 sg).π s ≫
        (locFunctor R p).toCatHom)

end Mod

end UlmerBialgebras.Paper.Loc
