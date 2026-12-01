module

public import UlmerBialgebras.Sec5.ProofsUniversalAlgebra
public import UlmerBialgebras.Sec6.Lemmas.Paths
public import UlmerBialgebras.Sec6.Lemmas.CartSmall
public import UlmerBialgebras.Implicit.AlgTheory
public import UlmerBialgebras.Sec5.Lemmas.AlgTheoryTransport
public import Foundations.CategoryTheory.EqToHom
public import UlmerBialgebras.Sec6.Lemmas.HopfOpLoc
public import UlmerBialgebras.Sec6.ProofsCor6_7to6_9
public import UlmerBialgebras.Sec6.Lemmas.CommComonOp
public import UlmerBialgebras.Sec3.Lemmas.LaxLimitEquivSMon
public import UlmerBialgebras.Sec4.Kan.CatModelLimits
public import UlmerBialgebras.Sec6.DefsTheoryMorphism
public import UlmerBialgebras.Sec6.Lemmas.Cor6_11Steps

/-!
# Corollary 6.11 (proofs)

Corollary 6.11 of [forsman2026syntactic]: for a commutative von Neumann regular ring `R` and a
multi-sorted theory `T` of universal algebra extending the theory of groups in each sort,
`(Comon_A^coc)^T` is exact for `A = Mod_R^op` and `A = Mod_R`. This file states it for an
equational theory `T` over `grpExtLanguage S Fn' …` that contains the translated group axioms
(`UlmerBialgebras/Sec6/DefsTheoryMorphism.lean`), with `T.ModelCat` the category of models of `T`.

The proof: the translated theory `T.toCartTheory`
restricts, along the group symbols, to the translation of the equational theory of groups
(`pushGrp_toPath`). The models of that translation are the models of the theory of groups
(`modelCat_iso_cartThy_univ`, `grp_modelCat_iso`), an exact category when `Grp B` is
Barr-exact (`Cart.barrExact_grpModel`). Corollary 6.9 (`cor_6_9`) passes
exactness to `T.toCartTheory`, and the isomorphism `T.ModelCat B ≅ B^{T'}` to `T.ModelCat B`.
The sorts and function symbols may lie in any universe `u₁`. For a category `B` in any universes,
the proof goes through the copy `CartSmall B`, with objects and hom-sets lifted to a universe that
contains `u₁` and the universes of `B`, and transports the models back along `AsSmall.up`
(`modelCat_transport`).

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.barrExact_modelCat`: if `Grp B` is Barr-exact, the
  models of `T` in `B` form an exact category.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_barrExact_moduleCat`: Corollary 6.11 for
  `T.ModelCat`, over `ModuleCat.{u} R` (the checked statement).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Corollaries 6.9
  and 6.11
-/

@[expose] public section

universe u v u₁

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory Cart MSLanguage

variable {S Fn' : Type u₁} {arity' : Fn' → ℕ} {argSorts' : ∀ f, Fin (arity' f) → S}
  {resSort' : Fn' → S}

section Cor611

open Loc

/-- **Corollary 6.11 for a theory of universal algebra, for `ModuleCat R`**
([forsman2026syntactic]). Let `R` be a commutative von Neumann regular ring and `T` a multi-sorted
theory of universal algebra extending the theory of groups in each sort: an equational theory over
`grpExtLanguage S Fn' …` (the language of groups in each sort of `S` and further function symbols)
containing the group axioms. Then the category of models of `T` in `Comon_A^coc` is Barr-exact,
for `A = Mod_R^op` and for `A = Mod_R`, with `Mod_R = ModuleCat.{u} R`. -/
theorem modelCat_barrExact_moduleCat {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S}
    (R : Type u) [CommRing R] (hR : IsVonNeumannRegularRing R)
    (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T) :
    BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ)) ∧
      BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R))) := by
  refine ⟨?_, ?_⟩
  · have := fun Z => Loc.moduleCatOp_preservesReflexiveCoeq_tensorLeft R hR Z
    have := fun Z => Loc.moduleCatOp_preservesReflexiveCoeq_tensorRight R hR Z
    have := Loc.isBarrExact_grp_commComon_moduleCat_op R hR
    exact modelCat_barrExact_reduction (ModuleCat.{u} R)ᵒᵖ T hT
  · have := fun Z => Loc.moduleCat_preservesCoreflexiveEq_tensorLeft R hR Z
    have := fun Z => Loc.moduleCat_preservesCoreflexiveEq_tensorRight R hR Z
    have := Loc.isBarrExact_grp_commComon_moduleCat R hR
    exact modelCat_barrExact_reduction (ModuleCat.{u} R) T hT

end Cor611

end UlmerBialgebras.Paper.UniversalAlgebra
