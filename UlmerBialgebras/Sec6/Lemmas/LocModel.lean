module

public import UlmerBialgebras.Sec3.DefsLoc
public import UlmerBialgebras.Sec6.DefsLoc
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.RingTheory.Smooth.Flat
public import UlmerBialgebras.Sec6.Lemmas.ExtScalarsMonoidal
public import UlmerBialgebras.Sec6.Lemmas.SMonLax
public import UlmerBialgebras.Sec4.Kan.CosiftedModel
public import UlmerBialgebras.Sec4.Kan.SiftedModel
public import Foundations.CategoryTheory.Limits.PiLimits
public import UlmerBialgebras.Sec3.Examples.MonModelUpdate

/-!
# Lemma 6.10: the model `Mod_R` and its localizations

## Main results

* `UlmerBialgebras.Paper.Loc.smon_colimitsComponentwise`: if every `X ⊗ -` preserves `I`-colimits,
  the functor symbols of the `Σ_SMon`-model of `C` preserve them componentwise.
* `UlmerBialgebras.Paper.Loc.smon_limitsComponentwise`: the same for `I`-limits.
* `UlmerBialgebras.Paper.Loc.bijective_of_baseChange`,
  `UlmerBialgebras.Paper.Loc.isIso_of_extendScalars`: the local-global principle behind the joint
  conservativity of the localizations (Lemma 6.10).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Lemma 6.10
* [M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah_introduction_1969],
  Chapter 3
-/

@[expose] public section

universe u v

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory MonoidalCategory Limits TensorProduct

/-! ## Componentwise preservation for `Σ_SMon`-models -/


section Componentwise

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- If `X ⊗ -` preserves `I`-colimits for every `X`, the structural functors `⊗` and `I` of the
`Σ_SMon`-model of a symmetric monoidal category `C` preserve `I`-colimits componentwise. -/
theorem smon_colimitsComponentwise (I : Type*) [Category I]
    (h : ∀ X : C, PreservesColimitsOfShape I (tensorLeft X)) :
    ∀ B, PreservesColimitsComponentwise (smonModel C) I B := by
  intro B
  cases B with
  | tens =>
    intro i x
    refine ⟨?_⟩
    have key : ∀ (i : Fin 2) (x : ∀ _ : Fin 2, C),
        PreservesColimitsOfShape I (updateFunctor x i ⋙ MonEx.tensFunctor C) := by
      intro i x
      fin_cases i
      · have := h (x 1)
        have : PreservesColimitsOfShape I (tensorRight (x 1)) :=
          preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (x 1))
        exact preservesColimitsOfShape_of_natIso (MonEx.updateTensZero x).symm
      · have := h (x 0)
        exact preservesColimitsOfShape_of_natIso (MonEx.updateTensOne x).symm
    exact key i x
  | unit => exact fun i _ => i.elim0

/-- If `X ⊗ -` preserves `I`-limits for every `X`, the structural functors `⊗` and `I` of the
`Σ_SMon`-model of a symmetric monoidal category `C` preserve `I`-limits componentwise. -/
theorem smon_limitsComponentwise (I : Type*) [Category I]
    (h : ∀ X : C, PreservesLimitsOfShape I (tensorLeft X)) :
    ∀ B, PreservesLimitsComponentwise (smonModel C) I B := by
  intro B
  cases B with
  | tens =>
    intro i x
    refine ⟨?_⟩
    have key : ∀ (i : Fin 2) (x : ∀ _ : Fin 2, C),
        PreservesLimitsOfShape I (updateFunctor x i ⋙ MonEx.tensFunctor C) := by
      intro i x
      fin_cases i
      · have := h (x 1)
        have : PreservesLimitsOfShape I (tensorRight (x 1)) :=
          preservesLimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (x 1))
        exact preservesLimitsOfShape_of_natIso (MonEx.updateTensZero x).symm
      · have := h (x 0)
        exact preservesLimitsOfShape_of_natIso (MonEx.updateTensOne x).symm
    exact key i x
  | unit => exact fun i _ => i.elim0

end Componentwise

/-! ## The localization functors -/

section Loc

variable (R : Type u) [CommRing R]

/-- Local-global principle: a linear map is bijective if its base changes to all localizations
at maximal ideals are. -/
theorem bijective_of_baseChange {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (F : M →ₗ[R] N)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      Function.Bijective (F.baseChange (Localization.AtPrime P))) :
    Function.Bijective F := by
  refine bijective_of_isLocalized_maximal (fun P _ => Localization.AtPrime P ⊗[R] M)
    (fun P _ => TensorProduct.mk R (Localization.AtPrime P) M 1)
    (fun P _ => Localization.AtPrime P ⊗[R] N)
    (fun P _ => TensorProduct.mk R (Localization.AtPrime P) N 1) F (fun P _ => ?_)
  have : IsLocalizedModule.map P.primeCompl (TensorProduct.mk R (Localization.AtPrime P) M 1)
      (TensorProduct.mk R (Localization.AtPrime P) N 1) F =
        (F.baseChange (Localization.AtPrime P)).restrictScalars R := by
    refine IsLocalizedModule.linearMap_ext P.primeCompl
      (TensorProduct.mk R (Localization.AtPrime P) M 1)
      (TensorProduct.mk R (Localization.AtPrime P) N 1) ?_
    rw [IsLocalizedModule.map_comp]
    ext m
    simp
  rw [this]
  exact h P

/-- Extension of scalars to the localizations at maximal ideals is jointly conservative. -/
theorem isIso_of_extendScalars {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      IsIso ((ModuleCat.extendScalars (algebraMap R (Localization.AtPrime P))).map g)) :
    IsIso g := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine bijective_of_baseChange R g.hom (fun P _ => ?_)
  have h1 := (ConcreteCategory.isIso_iff_bijective _).mp (h P)
  let e₀ : ((ModuleCat.restrictScalars (algebraMap R (Localization.AtPrime P))).obj
      (ModuleCat.of _ (Localization.AtPrime P))) ≃ₗ[R] Localization.AtPrime P :=
    { toFun := fun s => s
      invFun := fun s => s
      map_add' := fun _ _ => rfl
      map_smul' := fun r s => (Algebra.smul_def r (show Localization.AtPrime P from s)).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eM := TensorProduct.congr e₀ (LinearEquiv.refl R M)
  let eN := TensorProduct.congr e₀ (LinearEquiv.refl R N)
  have hsq : ⇑(g.hom.baseChange (Localization.AtPrime P)) =
      eN ∘ ((ModuleCat.extendScalars (algebraMap R (Localization.AtPrime P))).map g) ∘
        eM.symm := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, ha, hb]
      let f := ((ModuleCat.extendScalars (algebraMap R (Localization.AtPrime P))).map g).hom
      change eN (f (eM.symm a)) + eN (f (eM.symm b)) = eN (f (eM.symm (a + b)))
      rw [map_add eM.symm]
      exact (congr(eN $(f.map_add (eM.symm a) (eM.symm b))).trans (eN.map_add _ _)).symm
    | tmul s m => rfl
  rw [hsq]
  exact eN.bijective.comp (h1.comp eM.symm.bijective)

end Loc

end UlmerBialgebras.Paper.Loc
