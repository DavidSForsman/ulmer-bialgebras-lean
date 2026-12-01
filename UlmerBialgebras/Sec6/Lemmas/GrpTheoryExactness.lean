module

public import UlmerBialgebras.Sec6.Lemmas.GrpModels
public import UlmerBialgebras.Sec5.ProofsViaSec7
public import UlmerBialgebras.Sec6.Lemmas.LocModel
public import Foundations.CategoryTheory.Limits.PiColimits
public import Foundations.CategoryTheory.Limits.PiLimits
public import Foundations.CategoryTheory.Exact.JointlyConservative
public import Foundations.CategoryTheory.Grp.GrpReflexiveCoeq
public import Foundations.CategoryTheory.Grp.GrpLimits
public import UlmerBialgebras.Sec6.Factorization.LPMonoFactorization
public import Foundations.CategoryTheory.Factorization.Malcev
public import Foundations.CategoryTheory.Factorization.RegularMathlib
public import AffineGroupSchemes.CoexactTheorem
public import Foundations.CategoryTheory.Grp.GrpTensorReflexive
public import Foundations.CategoryTheory.Exact.SemiAbelianEquiv

/-!
# Exactness of the models of the theory of groups (for Corollary 6.11)

Let `B` be a cartesian category with finite limits and reflexive coequalizers, the binary product
preserving reflexive coequalizers in each variable. If `Grp B` is Barr-exact, the models of the
theory of groups in `B` form an exact category: they form `S → Grp B`
(`GrpModels.grpModelEquiv`), which is exact as a product of exact categories. The proof of
Corollary 6.11 (`UlmerBialgebras/Sec6/ProofsHopf.lean`) passes from there to a theory extending
the theory of groups by Corollary 6.9.

## Main results

* `UlmerBialgebras.Paper.Cart.barrExact_grpModel`: if `Grp B` is Barr-exact, the models of the
  theory of groups in `B` form an exact category.
* `UlmerBialgebras.Paper.Cart.cartModel_preservesReflexiveCoeqComponentwise`: the functor symbols
  of `Σ_Cart` preserve reflexive coequalizers componentwise in the cartesian model.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollaries 6.9 and 6.11
-/

@[expose] public section

universe u u₁

namespace UlmerBialgebras.Paper.Cart

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

section GrpModel

variable {B : Type (max u₁ u)} [Category.{max u₁ u} B] [CartesianMonoidalCategory B]
  [HasFiniteLimits B] [HasReflexiveCoequalizers B]
  [∀ Z : B, CategoryTheory.PreservesReflexiveCoeq (tensorLeft Z)]
  [∀ Z : B, CategoryTheory.PreservesReflexiveCoeq (tensorRight Z)]

include B in
/-- A power of the Barr-exact category `Grp B` is Barr-exact. -/
theorem isBarrExact_pi_grp (S : Type u₁) (h : CategoryTheory.BarrExact (Grp B)) :
    CategoryTheory.BarrExact (S → Grp B) := by
  -- The evaluations `S → Grp B ⥤ Grp B` are jointly conservative and preserve the relevant
  -- limits and coequalizers, which are computed sortwise; so exactness of `Grp B` transfers.
  classical
  have := h
  have : HasReflexiveCoequalizers (Grp B) :=
    CategoryTheory.GrpReflexiveCoeq.hasReflexiveCoequalizers_grp
      B
  have hrefl : ∀ {X Y : S → Grp B} (u v : X ⟶ Y), IsReflexivePair u v → HasCoequalizer u v := by
    intro X Y u v huv
    have : ∀ s, HasColimit (parallelPair u v ⋙ Pi.eval (fun _ : S => Grp B) s) := by
      intro s
      have hs : IsReflexivePair (u s) (v s) := by
        obtain ⟨r, hr₁, hr₂⟩ := huv.common_section
        exact IsReflexivePair.mk' (r s) (funext_iff.1 hr₁ s) (funext_iff.1 hr₂ s)
      have : HasColimit (parallelPair ((parallelPair u v ⋙ Pi.eval (fun _ : S => Grp B) s).map
          WalkingParallelPairHom.left) ((parallelPair u v ⋙ Pi.eval (fun _ : S => Grp B) s).map
            WalkingParallelPairHom.right)) := by
        have : IsReflexivePair ((parallelPair u v ⋙ Pi.eval (fun _ : S => Grp B) s).map
            WalkingParallelPairHom.left) ((parallelPair u v ⋙ Pi.eval (fun _ : S => Grp B) s).map
              WalkingParallelPairHom.right) := hs
        infer_instance
      exact hasColimit_of_iso (diagramIsoParallelPair _)
    exact ⟨⟨⟨piCoconeOfCocones (parallelPair u v) fun _ => colimit.cocone _,
      piIsColimitOfEval fun _ => colimit.isColimit _⟩⟩⟩
  -- the four hypotheses of the transfer: joint conservativity, preservation, and coequalizers
  -- of kernel pairs and of equivalence relations
  refine CategoryTheory.isBarrExact_of_jointlyReflectIsomorphisms (D := fun _ : S => Grp B)
    (fun s => Pi.eval (fun _ : S => Grp B) s) ?_ ?_ ?_ ?_
  · refine ⟨?_⟩
    intro X Y f hf
    exact (isIso_pi_iff f).2 hf
  · exact fun _ => ⟨fun _ _ _ _ _ => inferInstance⟩
  · intro X Y Z f g₁ g₂ hk
    exact hrefl g₁ g₂ (IsReflexivePair.mk' (hk.lift (𝟙 _) (𝟙 _) rfl) (hk.lift_fst _ _ _)
      (hk.lift_snd _ _ _))
  · intro R X r₁ r₂ hr
    exact hrefl r₁ r₂ hr.isReflexivePair

include B in
/-- Models of the theory of groups in `B` form an exact category. -/
theorem barrExact_grpModel (S : Type u₁) (h : CategoryTheory.BarrExact (Grp B)) :
    BarrExact (GrpModels.GrpModel B S) := by
  have := isBarrExact_pi_grp S h
  exact isBarrExact_of_equivalence (GrpModels.grpModelEquiv B S)

end GrpModel

section CartModel

variable {B : Type u} [Category.{u} B] [CartesianMonoidalCategory B] [HasFiniteLimits B]
  [HasReflexiveCoequalizers B] [∀ Z : B, CategoryTheory.PreservesReflexiveCoeq (tensorLeft Z)]
  [∀ Z : B, CategoryTheory.PreservesReflexiveCoeq (tensorRight Z)]

omit [HasFiniteLimits B] [HasReflexiveCoequalizers B] in
include B in
/-- The functor symbols of `Σ_Cart` preserve reflexive coequalizers componentwise in the
cartesian model of `B`. -/
theorem cartModel_preservesReflexiveCoeqComponentwise :
    ∀ F : sigCart.Fun,
      PreservesColimitsComponentwise (cartModel B) WalkingReflexivePair F := by
  intro F
  cases F with
  | tens =>
    intro i x
    refine ⟨?_⟩
    have key : ∀ (i : Fin 2) (x : ∀ _ : Fin 2, B),
        PreservesColimitsOfShape WalkingReflexivePair
          (updateFunctor x i ⋙ MonEx.tensFunctor B) := by
      intro i x
      fin_cases i
      · have := preservesColimitsOfShape_walkingReflexivePair_of_preservesReflexiveCoeq
          (tensorRight (x 1))
        exact preservesColimitsOfShape_of_natIso (MonEx.updateTensZero x).symm
      · have := preservesColimitsOfShape_walkingReflexivePair_of_preservesReflexiveCoeq
          (tensorLeft (x 0))
        exact preservesColimitsOfShape_of_natIso (MonEx.updateTensOne x).symm
    exact key i x
  | unit => exact fun i _ => i.elim0

end CartModel

end UlmerBialgebras.Paper.Cart
