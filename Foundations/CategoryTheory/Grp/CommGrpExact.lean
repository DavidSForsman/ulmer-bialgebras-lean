module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Foundations.CategoryTheory.Exact.JointlyConservative
public import Foundations.CategoryTheory.Grp.GrpReflexiveCoeq

/-!
# Commutative group objects form a Barr-exact category

Let `C` be a cartesian monoidal category with a braiding, with finite limits and reflexive
coequalizers, in which the binary product preserves reflexive coequalizers in each variable.
The full subcategory `CommGrp C` of `Grp C` is closed under these limits and colimits:

* a group object with a jointly monic family of morphisms into commutative group objects is
  commutative, so the limit in `Grp C` of a diagram of commutative group objects is commutative;
* a quotient `q : G ⟶ Q` of a commutative group object is commutative as soon as `q ⊗ₘ q` is an
  epimorphism, which holds for the coequalizer of a reflexive pair, since then `q ⊗ₘ q` is the
  composite of two reflexive coequalizers.

So the inclusion `CommGrp C ⥤ Grp C` creates finite limits and reflexive coequalizers, and since it
is fully faithful it reflects isomorphisms. When `Grp C` is Barr-exact, so is `CommGrp C`, by the
transfer of Barr-exactness along a conservative functor preserving finite limits and reflexive
coequalizers (`CategoryTheory.isBarrExact_of_jointlyReflectIsomorphisms`).

## Main results

* `CategoryTheory.CommGrp.isCommMonObj_of_jointlyMono`,
  `CategoryTheory.CommGrp.isCommMonObj_of_epi_tensorHom`: the two closure properties above;
* `CategoryTheory.CommGrp.createsLimitsOfShapeForget₂Grp`: the inclusion creates the limits
  that `C` has;
* `CategoryTheory.CommGrp.isColimitCoforkCommGrp`,
  `CategoryTheory.CommGrp.hasReflexiveCoequalizers`,
  `CategoryTheory.CommGrp.preservesReflexiveCoeq_forget₂Grp`: reflexive coequalizers of
  commutative group objects are computed in `C`;
* `CategoryTheory.CommGrp.isBarrExact`: `CommGrp C` is Barr-exact when `Grp C` is.

## References

* [M. Barr, *Exact categories*][Ba]
* [D. Forsman, *On the semi-abelianness of affine
  group schemes*][forsman2026semiabeliannessaffinegroupschemes], Lemma 4.1
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits MonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

namespace CommGrp

/-- A group object `L` with a family of morphisms into commutative group objects whose underlying
morphisms are jointly monic is commutative. -/
lemma isCommMonObj_of_jointlyMono {L : Grp C} {I : Type*} {G : I → CommGrp C}
    (f : ∀ i, L ⟶ (G i).toGrp)
    (hf : ∀ {W : C} (a b : W ⟶ L.X), (∀ i, a ≫ (f i).hom.hom = b ≫ (f i).hom.hom) → a = b) :
    IsCommMonObj L.X where
  mul_comm := hf _ _ fun i => by
    rw [Category.assoc, IsMonHom.mul_hom,
      ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]

/-- A group object `Q` admitting a morphism `q` from a commutative group object such that
`q ⊗ₘ q` is an epimorphism is commutative. -/
lemma isCommMonObj_of_epi_tensorHom {G : CommGrp C} {Q : Grp C} (q : G.toGrp ⟶ Q)
    [Epi (q.hom.hom ⊗ₘ q.hom.hom)] : IsCommMonObj Q.X where
  mul_comm := by
    rw [← cancel_epi (q.hom.hom ⊗ₘ q.hom.hom), BraidedCategory.braiding_naturality_assoc,
      ← IsMonHom.mul_hom, ← Category.assoc, IsCommMonObj.mul_comm]

section Limits

variable (J : Type w) [Category J] [HasLimitsOfShape J C]

/-- **The inclusion `CommGrp C ⥤ Grp C` creates the limits that `C` has**: the limit of a diagram
of commutative group objects, computed in `Grp C`, is commutative. -/
noncomputable instance createsLimitsOfShapeForget₂Grp :
    CreatesLimitsOfShape J (forget₂Grp C) where
  CreatesLimit {K} := by
    let L := limit (K ⋙ forget₂Grp C)
    have hL := isLimitOfPreserves (Grp.forget C) (limit.isLimit (K ⋙ forget₂Grp C))
    have : IsCommMonObj L.X := isCommMonObj_of_jointlyMono (G := K.obj)
      (fun j => limit.π (K ⋙ forget₂Grp C) j) (fun a b h => hL.hom_ext h)
    exact createsLimitOfFullyFaithfulOfIso ⟨L.X⟩ (Iso.refl L)

/-- The category of commutative group objects has the limits that `C` has. -/
instance hasLimitsOfShape : HasLimitsOfShape J (CommGrp C) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget₂Grp C)

end Limits

/-- The category of commutative group objects has finite limits when `C` has. -/
instance hasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (CommGrp C) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- The inclusion `CommGrp C ⥤ Grp C` preserves finite limits. -/
instance preservesFiniteLimits_forget₂Grp [HasFiniteLimits C] :
    PreservesFiniteLimits (forget₂Grp C) :=
  ⟨fun _ _ _ => inferInstance⟩

section Coequalizers

variable [∀ Z : C, PreservesReflexiveCoeq (tensorLeft Z)]
  [∀ Z : C, PreservesReflexiveCoeq (tensorRight Z)]

section

variable {G H : CommGrp C} {u v : G ⟶ H} (hr : IsReflexivePair u.hom.hom.hom v.hom.hom.hom)
  {Q : C} {q : H.X ⟶ Q} {w : u.hom.hom.hom ≫ q = v.hom.hom.hom ≫ q}
  (hq : IsColimit (Cofork.ofπ q w))

include hr hq

/-- The coequalizer in `C` of a reflexive pair of morphisms of commutative group objects is a
commutative group object. -/
lemma isCommMonObj_coeqGrp :
    letI := GrpReflexiveCoeq.grpObj (u := u.hom) (v := v.hom) hr hq
    IsCommMonObj Q := by
  have : Epi ((GrpReflexiveCoeq.coeqGrpπ (u := u.hom) (v := v.hom) hr hq).hom.hom ⊗ₘ
      (GrpReflexiveCoeq.coeqGrpπ (u := u.hom) (v := v.hom) hr hq).hom.hom) :=
    ReflexiveTensor.epi_tensorHom hr hq
  exact isCommMonObj_of_epi_tensorHom (GrpReflexiveCoeq.coeqGrpπ hr hq)

/-- The coequalizer of a reflexive pair of commutative group objects. -/
noncomputable abbrev coeqCommGrp : CommGrp C :=
  letI := GrpReflexiveCoeq.grpObj (u := u.hom) (v := v.hom) hr hq
  letI := isCommMonObj_coeqGrp hr hq
  .mk Q

/-- The projection onto the coequalizer, as a morphism of commutative group objects. -/
noncomputable def coeqCommGrpπ : H ⟶ coeqCommGrp hr hq :=
  InducedCategory.homMk (GrpReflexiveCoeq.coeqGrpπ (u := u.hom) (v := v.hom) hr hq)

/-- The underlying morphism of `coeqCommGrpπ hr hq` is `q`. -/
@[simp]
lemma coeqCommGrpπ_hom : (coeqCommGrpπ hr hq).hom.hom.hom = q := rfl

/-- The projection `coeqCommGrpπ hr hq` coequalizes `u` and `v`. -/
lemma coeqCommGrp_condition : u ≫ coeqCommGrpπ hr hq = v ≫ coeqCommGrpπ hr hq :=
  InducedCategory.hom_ext (GrpReflexiveCoeq.coeqGrp_condition (u := u.hom) (v := v.hom) hr hq)

/-- **Reflexive coequalizers of commutative group objects are computed in `C`.** -/
noncomputable def isColimitCoforkCommGrp :
    IsColimit (Cofork.ofπ (coeqCommGrpπ hr hq) (coeqCommGrp_condition hr hq)) :=
  isColimitOfReflects (forget₂Grp C)
    ((isColimitMapCoconeCoforkEquiv (forget₂Grp C) (coeqCommGrp_condition hr hq)).symm
    (GrpReflexiveCoeq.isColimitCoforkGrp (u := u.hom) (v := v.hom) hr hq))

end

variable (C) [HasReflexiveCoequalizers C]

/-- The category of commutative group objects has reflexive coequalizers, computed in `C`. -/
instance hasReflexiveCoequalizers : HasReflexiveCoequalizers (CommGrp C) where
  has_coeq {G H} u v h := by
    have hr : IsReflexivePair u.hom.hom.hom v.hom.hom.hom := isReflexivePair_map (forget C) h
    have := HasReflexiveCoequalizers.has_coeq u.hom.hom.hom v.hom.hom.hom
    exact HasColimit.mk ⟨_, isColimitCoforkCommGrp hr (coequalizerIsCoequalizer _ _)⟩

/-- The inclusion `CommGrp C ⥤ Grp C` preserves reflexive coequalizers. -/
instance preservesReflexiveCoeq_forget₂Grp : PreservesReflexiveCoeq (forget₂Grp C) where
  preserves {G H} u v h := by
    have hr : IsReflexivePair u.hom.hom.hom v.hom.hom.hom := isReflexivePair_map (forget C) h
    have := HasReflexiveCoequalizers.has_coeq u.hom.hom.hom v.hom.hom.hom
    exact preservesColimit_of_preserves_colimit_cocone
      (isColimitCoforkCommGrp hr (coequalizerIsCoequalizer _ _))
      ((isColimitMapCoconeCoforkEquiv (forget₂Grp C) _).symm
        (GrpReflexiveCoeq.isColimitCoforkGrp (u := u.hom) (v := v.hom) hr
          (coequalizerIsCoequalizer _ _)))

/-- **The commutative group objects of `C` form a Barr-exact category when the group objects
do.** -/
theorem isBarrExact [HasFiniteLimits C] [BarrExact (Grp C)] : BarrExact (CommGrp C) :=
  isBarrExact_of_jointlyReflectIsomorphisms (I := PUnit.{1}) (D := fun _ => Grp C)
    (fun _ => forget₂Grp C)
    ⟨fun f hf => by
      have := hf PUnit.unit
      exact isIso_of_reflects_iso f (forget₂Grp C)⟩
    (fun _ => inferInstance)
    (fun hk => by
      have := hk.isReflexivePair
      exact HasReflexiveCoequalizers.has_coeq _ _)
    (fun h => by
      have := h.isReflexivePair
      exact HasReflexiveCoequalizers.has_coeq _ _)

end Coequalizers

end CommGrp

end CategoryTheory
