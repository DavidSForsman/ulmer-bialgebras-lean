module

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Monad.Monadicity

/-!
# Functors preserving reflexive coequalizers

The one local notion of preservation of reflexive coequalizers, for functors between categories
with possibly different hom universes, and its comparison with Mathlib's
`CategoryTheory.Monad.PreservesColimitOfIsReflexivePair`, which asks for one hom universe.

## Main definitions

* `CategoryTheory.PreservesReflexiveCoeq`: `F` preserves the coequalizer of every reflexive pair.

## Main results

* `CategoryTheory.preservesReflexiveCoeq_iff`: for one hom universe, the class is Mathlib's
  `Monad.PreservesColimitOfIsReflexivePair`; both directions are instances.
* `CategoryTheory.preservesReflexiveCoeq_of_preservesColimitsOfShape`: preservation of colimits
  indexed by `WalkingReflexivePair` gives the class.
* `CategoryTheory.preservesLimitOfIsCoreflexivePair_of_preservesLimitsOfShape`: preservation of
  limits indexed by `WalkingReflexivePairᵒᵖ` gives Mathlib's
  `Comonad.PreservesLimitOfIsCoreflexivePair`.

## References

* [M. Barr, C. Wells, *Toposes, triples, and theories*][barrToposesTriplesTheories1985]
-/

@[expose] public section

universe v u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory

/-- The functor `F` preserves the coequalizer of every reflexive pair. -/
class PreservesReflexiveCoeq {A : Type*} [Category A] {B : Type*} [Category B] (F : A ⥤ B) :
    Prop where
  preserves : ∀ ⦃X Y : A⦄ (u v : X ⟶ Y), IsReflexivePair u v → PreservesColimit (parallelPair u v) F

/-- A functor with `PreservesReflexiveCoeq` preserves the coequalizer of any reflexive pair. -/
instance preservesColimit_parallelPair_of_preservesReflexiveCoeq {A : Type*} [Category A]
    {B : Type*} [Category B] (F : A ⥤ B) [PreservesReflexiveCoeq F] {X Y : A} (u v : X ⟶ Y)
    [h : IsReflexivePair u v] : PreservesColimit (parallelPair u v) F :=
  PreservesReflexiveCoeq.preserves u v h

/-- A functor that preserves colimits indexed by the walking reflexive pair preserves reflexive
coequalizers. The parallel pair of a reflexive pair `u v` is `ofIsReflexivePair u v` restricted
along the inclusion of the walking parallel pair, which is final. -/
lemma preservesReflexiveCoeq_of_preservesColimitsOfShape {A : Type*} [Category A] {B : Type*}
    [Category B] (F : A ⥤ B) [PreservesColimitsOfShape WalkingReflexivePair F] :
    PreservesReflexiveCoeq F where
  preserves _ _ u v h :=
    have := h
    preservesColimit_of_iso_diagram F (inclusionWalkingReflexivePairOfIsReflexivePairIso u v)

section SameUniverse

variable {A : Type u₁} [Category.{v} A] {B : Type u₂} [Category.{v} B] (F : A ⥤ B)

/-- Mathlib's `Monad.PreservesColimitOfIsReflexivePair` gives `PreservesReflexiveCoeq`. -/
instance preservesReflexiveCoeq_of_preservesColimitOfIsReflexivePair
    [Monad.PreservesColimitOfIsReflexivePair F] : PreservesReflexiveCoeq F where
  preserves _ _ u v _ := Monad.PreservesColimitOfIsReflexivePair.out u v

/-- `PreservesReflexiveCoeq` gives Mathlib's `Monad.PreservesColimitOfIsReflexivePair`. -/
instance preservesColimitOfIsReflexivePair_of_preservesReflexiveCoeq [PreservesReflexiveCoeq F] :
    Monad.PreservesColimitOfIsReflexivePair F where
  out _ _ _ _ _ := inferInstance

/-- For one hom universe, `PreservesReflexiveCoeq` is Mathlib's
`Monad.PreservesColimitOfIsReflexivePair`. -/
theorem preservesReflexiveCoeq_iff :
    PreservesReflexiveCoeq F ↔ Monad.PreservesColimitOfIsReflexivePair F :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

/-- A functor that preserves limits indexed by `WalkingReflexivePairᵒᵖ` preserves coreflexive
equalizers (Mathlib's `Comonad.PreservesLimitOfIsCoreflexivePair`). The parallel pair of a
coreflexive pair `f g` is the left-opposite of the reflexive pair `f.op, g.op` restricted along the
initial inclusion `walkingParallelPairOpEquiv.functor ⋙ inclusionWalkingReflexivePair.op`. -/
lemma preservesLimitOfIsCoreflexivePair_of_preservesLimitsOfShape
    [PreservesLimitsOfShape WalkingReflexivePairᵒᵖ F] :
    Comonad.PreservesLimitOfIsCoreflexivePair F where
  out X Y f g h := by
    have : IsCoreflexivePair f g := h
    let r : Y ⟶ X := commonRetraction f g
    have hr₁ : r.op ≫ f.op = 𝟙 (Opposite.op X) := by
      rw [← op_comp, left_comp_retraction, op_id]
    have hr₂ : r.op ≫ g.op = 𝟙 (Opposite.op X) := by
      rw [← op_comp, right_comp_retraction, op_id]
    let D : WalkingReflexivePairᵒᵖ ⥤ A :=
      (reflexivePair f.op g.op r.op hr₁ hr₂).leftOp
    let ι : WalkingParallelPair ⥤ WalkingReflexivePairᵒᵖ :=
      walkingParallelPairOpEquiv.functor ⋙
        WalkingParallelPair.inclusionWalkingReflexivePair.op
    have : Functor.Initial ι := Functor.initial_comp _ _
    have : PreservesLimit (ι ⋙ D) F := Functor.Initial.comp_preservesLimit ι
    let e : ι ⋙ D ≅ parallelPair f g := diagramIsoParallelPair (ι ⋙ D)
    exact preservesLimit_of_iso_diagram F e

end SameUniverse

end CategoryTheory
