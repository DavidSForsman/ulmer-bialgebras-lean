module

public import Mathlib.CategoryTheory.Adjunction.Opposites
public import UlmerBialgebras.Sec6.DefsHopf
public import UlmerBialgebras.Sec6.Lemmas.GrpTheoryExactness
public import UlmerBialgebras.Sec6.ProofsLoc
public import UlmerBialgebras.Sec6.Lemmas.CommComonOp
public import UlmerBialgebras.Sec6.Lemmas.CommMonModule

/-!
# The two instances of Corollary 6.11: `A = Mod_R` and `A = Mod_R^op`

For a commutative von Neumann regular ring `R`, `Mod_R = ModuleCat R` and `Mod_R^op` have finite
limits and finite colimits. Every `R`-module is flat, so `X ⊗ -` and `- ⊗ X` preserve finite
limits as well as all colimits. Hence both `Mod_R` and `Mod_R^op` satisfy the hypotheses of the
reduction `UniversalAlgebra.modelCat_barrExact_reduction`. The Barr-exactness of
`Hopf^coc_{Mod_R}` and `Hopf^coc_{Mod_R^op}` is proved by Lemma 6.10
(`UlmerBialgebras/Sec6/Lemmas/HopfLocModuleCat.lean`, `UlmerBialgebras/Sec6/Lemmas/HopfOpLoc.lean`).

## Main results

* `UlmerBialgebras.Paper.Loc.moduleCat_preservesCoreflexiveEq_tensorLeft` and
  `UlmerBialgebras.Paper.Loc.moduleCatOp_preservesReflexiveCoeq_tensorLeft`: the tensor product
  of `Mod_R` and of `Mod_R^op` preserves the limits and colimits that the reduction needs (and
  their `tensorRight` forms).
* `UlmerBialgebras.Paper.Loc.commComonOpEquivCommAlgOp'`: an equivalence
  `CommComon (ModuleCat R)ᵒᵖ ≌ (CommAlgCat R)ᵒᵖ`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 6.11
* [M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative
  Algebra*][atiyah_introduction_1969], Chapter 2, Exercise 27; Chapter 3, Exercise 10
-/

@[expose] public section

universe u

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory Limits MonoidalCategory Opposite Loc

noncomputable section

/-! ## Generalities -/

/-- In `Cᵒᵖ`, tensoring with `Z` is the opposite of tensoring with `unop Z`. -/
lemma tensorLeft_op_eq {C : Type*} [Category* C] [MonoidalCategory C] (Z : Cᵒᵖ) :
    tensorLeft Z = (tensorLeft (unop Z)).op := rfl

/-- In `Cᵒᵖ`, `- ⊗ Z` is the opposite of `- ⊗ unop Z`. -/
lemma tensorRight_op_eq {C : Type*} [Category* C] [MonoidalCategory C] (Z : Cᵒᵖ) :
    tensorRight Z = (tensorRight (unop Z)).op := rfl


/-! ## `ModuleCat R` itself -/

section ModCat

variable (R : Type u) [CommRing R]

/-- Over a von Neumann regular ring `R`, `X ⊗ -` on `ModuleCat R` preserves finite limits (every
module is flat). -/
theorem moduleCat_preservesFiniteLimits_tensorLeft (hR : IsVonNeumannRegularRing R)
    (X : ModuleCat.{u} R) : PreservesFiniteLimits (tensorLeft X) :=
  haveI : Module.Flat R X := IsVonNeumannRegular.flat hR _
  inferInstance

/-- Over a von Neumann regular ring `R`, `- ⊗ X` on `ModuleCat R` preserves finite limits. -/
theorem moduleCat_preservesFiniteLimits_tensorRight (hR : IsVonNeumannRegularRing R)
    (X : ModuleCat.{u} R) : PreservesFiniteLimits (tensorRight X) :=
  haveI := moduleCat_preservesFiniteLimits_tensorLeft R hR X
  preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- In `ModuleCat R`, `- ⊗ X` preserves finite colimits (from `X ⊗ -` via the braiding). -/
instance moduleCat_preservesFiniteColimits_tensorRight (X : ModuleCat.{u} R) :
    PreservesFiniteColimits (tensorRight X) :=
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- In `ModuleCat R`, `X ⊗ -` preserves reflexive coequalizers. -/
instance moduleCat_preservesReflexiveCoeq_tensorLeft (X : ModuleCat.{u} R) :
    CategoryTheory.PreservesReflexiveCoeq (tensorLeft X) :=
  ⟨fun _ _ _ _ _ => inferInstance⟩

/-- In `ModuleCat R`, `- ⊗ X` preserves reflexive coequalizers. -/
instance moduleCat_preservesReflexiveCoeq_tensorRight (X : ModuleCat.{u} R) :
    CategoryTheory.PreservesReflexiveCoeq (tensorRight X) :=
  ⟨fun _ _ _ _ _ => inferInstance⟩

/-- Over a von Neumann regular ring `R`, `X ⊗ -` on `ModuleCat R` preserves coreflexive
equalizers. -/
theorem moduleCat_preservesCoreflexiveEq_tensorLeft (hR : IsVonNeumannRegularRing R)
    (X : ModuleCat.{u} R) : Comonad.PreservesLimitOfIsCoreflexivePair (tensorLeft X) :=
  haveI := moduleCat_preservesFiniteLimits_tensorLeft R hR X
  ⟨fun _ _ => inferInstance⟩

/-- Over a von Neumann regular ring `R`, `- ⊗ X` on `ModuleCat R` preserves coreflexive
equalizers. -/
theorem moduleCat_preservesCoreflexiveEq_tensorRight (hR : IsVonNeumannRegularRing R)
    (X : ModuleCat.{u} R) : Comonad.PreservesLimitOfIsCoreflexivePair (tensorRight X) :=
  haveI := moduleCat_preservesFiniteLimits_tensorRight R hR X
  ⟨fun _ _ => inferInstance⟩

/-- In `(ModuleCat R)ᵒᵖ`, `Z ⊗ -` preserves coreflexive equalizers. -/
instance moduleCatOp_preservesCoreflexiveEq_tensorLeft (Z : (ModuleCat.{u} R)ᵒᵖ) :
    Comonad.PreservesLimitOfIsCoreflexivePair (tensorLeft Z) := by
  have := preservesFiniteLimits_op (tensorLeft (unop Z))
  rw [tensorLeft_op_eq]
  exact ⟨fun _ _ => inferInstance⟩

/-- In `(ModuleCat R)ᵒᵖ`, `- ⊗ Z` preserves coreflexive equalizers. -/
instance moduleCatOp_preservesCoreflexiveEq_tensorRight (Z : (ModuleCat.{u} R)ᵒᵖ) :
    Comonad.PreservesLimitOfIsCoreflexivePair (tensorRight Z) := by
  have := preservesFiniteLimits_op (tensorRight (unop Z))
  rw [tensorRight_op_eq]
  exact ⟨fun _ _ => inferInstance⟩

/-- Over a von Neumann regular ring `R`, `Z ⊗ -` on `(ModuleCat R)ᵒᵖ` preserves reflexive
coequalizers. -/
theorem moduleCatOp_preservesReflexiveCoeq_tensorLeft (hR : IsVonNeumannRegularRing R)
    (Z : (ModuleCat.{u} R)ᵒᵖ) : CategoryTheory.PreservesReflexiveCoeq (tensorLeft Z) := by
  have := moduleCat_preservesFiniteLimits_tensorLeft R hR (unop Z)
  have := preservesFiniteColimits_op (tensorLeft (unop Z))
  rw [tensorLeft_op_eq]
  exact ⟨fun _ _ _ _ _ => inferInstance⟩

/-- Over a von Neumann regular ring `R`, `- ⊗ Z` on `(ModuleCat R)ᵒᵖ` preserves reflexive
coequalizers. -/
theorem moduleCatOp_preservesReflexiveCoeq_tensorRight (hR : IsVonNeumannRegularRing R)
    (Z : (ModuleCat.{u} R)ᵒᵖ) : CategoryTheory.PreservesReflexiveCoeq (tensorRight Z) := by
  have := moduleCat_preservesFiniteLimits_tensorRight R hR (unop Z)
  have := preservesFiniteColimits_op (tensorRight (unop Z))
  rw [tensorRight_op_eq]
  exact ⟨fun _ _ _ _ _ => inferInstance⟩

/-- Cocommutative comonoids in `(ModuleCat R)ᵒᵖ` are affine `R`-schemes. -/
def commComonOpEquivCommAlgOp' :
    CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ ≌ (CommAlgCat.{u} R)ᵒᵖ :=
  (CommComonOp.commMonOpEquiv (ModuleCat.{u} R)).trans
    (CommMonModuleEquivalenceCommAlgebra.equivalence R).op

end ModCat

end

end UlmerBialgebras.Paper.Loc
