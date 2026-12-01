module

public import UlmerBialgebras.Sec3.DefsLoc
public import UlmerBialgebras.Sec6.DefsLoc
public import UlmerBialgebras.Sec6.Lemmas.LocModel
public import UlmerBialgebras.Sec6.Lemmas.LocModuleCat
public import Foundations.RingTheory.VonNeumannRegularFlat
public import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Lemma 6.10: localizations (proofs)

`R` is a commutative ring in `Type u`. The statement is about `Mod_R = Loc.modCatModel R`, that is
`ModuleCat.{u} R` in `Cat.{u, u + 1}` (see `UlmerBialgebras/Sec3/DefsLoc.lean`,
`UlmerBialgebras/Sec6/DefsLoc.lean`). `T` is any theory over a 1-signature `sg` relative to
`Σ_SMon`; its sorts are `sg.Srt`.

`lem_6_10` is proved directly on `Loc.modCatModel R` by `Loc.modCatModel_localizations` in
`UlmerBialgebras/Sec6/Lemmas/LocModuleCat.lean`, for arbitrary chosen products.

The proof follows the paper. Each localization `L_p` is a braided monoidal functor, hence a
strong morphism of `Σ_SMon`-models (`Loc.smonLaxMor`), and induces `L_p^T` over `L_p^S`
(`LaxMor.exists_unique_thyMor_of_strong`). The `L_p` are jointly conservative, and so are the
`L_p^T`, since `U : Mod_R^T → ∏_S Mod_R` reflects isomorphisms. The tensor product of modules
preserves colimits in each variable, so `U` strictly creates sifted colimits (Corollary 4.17)
and `L_p^T` preserves them. Over a von Neumann regular ring every module is flat, so the tensor
product preserves finite limits in each variable, `U` strictly creates finite cosifted limits,
and `L_p^T` preserves them since `L_p` is exact.

## Main results

* `UlmerBialgebras.Paper.lem_6_10`: Lemma 6.10: for the maximal ideals `p` of `R`, there are 1-cells
  `L_p^T : Mod_R^T → Mod_{R_p}^T` over the componentwise localizations; every such family is
  jointly conservative and each member preserves small sifted colimits; if `R` is von Neumann
  regular, each member also preserves finite cosifted limits and each `R_p` is a field.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Lemma 6.10
* [M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah_introduction_1969],
  Chapter 2, Exercise 27; Chapter 3, Exercise 10
-/

@[expose] public section

universe u s₁ s₂ s₃

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits

namespace UlmerBialgebras.Paper

open CategoryTheory Limits Loc

/-- **Lemma 6.10** ([forsman2026syntactic]): localizing at the maximal ideals `p` of `R` gives
functors `L_p^T : Mod_R^T → Mod_{R_p}^T` over the componentwise localizations
`L_p^S : ∏_S Mod_R → ∏_S Mod_{R_p}` (for instance the functors induced by the strong monoidal
localizations, Corollary 3.23 (3)). Every such family of lifts is jointly conservative, and each
member preserves small sifted colimits. If `R` is von Neumann regular, each member also preserves
finite cosifted limits, and each `R_p` is a field.

The proof is `UlmerBialgebras.Paper.Loc.modCatModel_localizations`, in
`UlmerBialgebras/Sec6/Lemmas/LocModuleCat.lean`. -/
theorem lem_6_10 (R : Type u) [CommRing R] (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig)
    [HasChosenProductsOfSize.{s₁} Cat.{u, u + 1}]
    [HasChosenProductsOfSize.{s₂} Cat.{u, u + 1}]
    (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃} Cat.{u, u + 1}] :
    (∃ L : ∀ (p : Ideal R) [p.IsMaximal],
        (modCatModel R).thyObj sg T ⟶ (modCatModel (Localization.AtPrime p)).thyObj sg T,
      ∀ (p : Ideal R) [p.IsMaximal],
        L p ≫ (modCatModel (Localization.AtPrime p)).thyForget sg T =
          (modCatModel R).thyForget sg T ≫ locSigCat R sg p) ∧
    ∀ L : ∀ (p : Ideal R) [p.IsMaximal],
        (modCatModel R).thyObj sg T ⟶ (modCatModel (Localization.AtPrime p)).thyObj sg T,
      (∀ (p : Ideal R) [p.IsMaximal],
        L p ≫ (modCatModel (Localization.AtPrime p)).thyForget sg T =
          (modCatModel R).thyForget sg T ≫ locSigCat R sg p) →
      (∀ ⦃X Y : ((modCatModel R).thyObj sg T : Type (u + 1))⦄ (f : X ⟶ Y),
        (∀ (p : Ideal R) [p.IsMaximal],
          IsIso ((L p).toFunctor.map f)) → IsIso f) ∧
      (∀ (p : Ideal R) [p.IsMaximal] (J : Type u) [SmallCategory J] [IsSifted J],
        PreservesColimitsOfShape J (L p).toFunctor) ∧
      (IsVonNeumannRegularRing R → ∀ (p : Ideal R) [p.IsMaximal],
        (∀ (J : Type) [SmallCategory J] [FinCategory J] [IsCosifted J],
          PreservesLimitsOfShape J (L p).toFunctor) ∧
        IsField (Localization.AtPrime p)) :=
  Loc.modCatModel_localizations R sg T

end UlmerBialgebras.Paper
