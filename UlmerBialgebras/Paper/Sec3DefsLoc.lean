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

/-!
# Section 3: symmetric monoidal categories as `Σ_SMon`-models

The `Σ_SMon`-model `smonModel` of a symmetric monoidal category in `CAT`.

## Main results

* `UlmerBialgebras.Paper.Loc.smonPreModel`, `UlmerBialgebras.Paper.Loc.smonCell`
* `UlmerBialgebras.Paper.Loc.smonModel`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Examples 3.19 and 3.20
-/

@[expose] public section

universe v u s₁ s₂

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory MonoidalCategory

/-! ## A symmetric monoidal category as a `Σ_SMon`-model -/

section SMon

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The interpretation of the category and functor symbols of `Σ_SMon`: the tensor product
and the unit. -/
def smonPreModel : PreModel SigEx.smonSig Cat.{v, u} where
  obj := fun _ => Cat.of C
  fn := fun B => match B with
    | .tens => (MonEx.tensFunctor C).toCatHom
    | .unit => (MonEx.unitFunctor C).toCatHom

/-- The interpretation of a transformation symbol of `Σ_SMon`. -/
def smonCell : ∀ a : SigEx.SMonTr,
    (smonPreModel C).interp ((smonPreModel C).Pctx a).π (SigEx.smonSig.trsrc a) ⟶
      (smonPreModel C).interp ((smonPreModel C).Pctx a).π (SigEx.smonSig.trtgt a)
  | .assoc =>
    NatTrans.toCatHom₂ {
      app := fun p => (α_ (MonEx.ev C p 0) (MonEx.ev C p 1) (MonEx.ev C p 2)).hom
      naturality := fun _ _ f =>
        associator_naturality (MonEx.evMap C f 0) (MonEx.evMap C f 1) (MonEx.evMap C f 2) }
  | .assocInv =>
    NatTrans.toCatHom₂ {
      app := fun p => (α_ (MonEx.ev C p 0) (MonEx.ev C p 1) (MonEx.ev C p 2)).inv
      naturality := fun _ _ f =>
        associator_inv_naturality (MonEx.evMap C f 0) (MonEx.evMap C f 1) (MonEx.evMap C f 2) }
  | .lunit =>
    NatTrans.toCatHom₂ {
      app := fun p => (λ_ (MonEx.ev C p 0)).hom
      naturality := fun _ _ f => MonEx.lunit_naturality f 0 }
  | .lunitInv =>
    NatTrans.toCatHom₂ {
      app := fun p => (λ_ (MonEx.ev C p 0)).inv
      naturality := fun _ _ f => MonEx.lunit_inv_naturality f 0 }
  | .runit =>
    NatTrans.toCatHom₂ {
      app := fun p => (ρ_ (MonEx.ev C p 0)).hom
      naturality := fun _ _ f => MonEx.runit_naturality f 0 }
  | .runitInv =>
    NatTrans.toCatHom₂ {
      app := fun p => (ρ_ (MonEx.ev C p 0)).inv
      naturality := fun _ _ f => MonEx.runit_inv_naturality f 0 }
  | .sym =>
    NatTrans.toCatHom₂ {
      app := fun p => (β_ (MonEx.ev C p 0) (MonEx.ev C p 1)).hom
      naturality := fun _ _ f =>
        BraidedCategory.braiding_naturality (MonEx.evMap C f 0) (MonEx.evMap C f 1) }

/-- **A symmetric monoidal category is a `Σ_SMon`-model in `CAT`.** -/
def smonModel : Model SigEx.smonSig Cat.{v, u} where
  toPreModel := smonPreModel C
  tr := smonCell C

end SMon

end UlmerBialgebras.Paper.Loc
