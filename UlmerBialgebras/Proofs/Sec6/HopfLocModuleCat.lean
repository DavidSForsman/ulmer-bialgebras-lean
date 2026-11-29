module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Foundations.CategoryTheory.Limits.PreservesReflexiveCoeq
public import Foundations.CategoryTheory.Limits.SiftedShapes
public import Foundations.RingTheory.VonNeumannRegularFlat
public import Hopf.Cocommutative.CoreflexiveTensor
public import UlmerBialgebras.Proofs.Sec6.CocommHopfExactField
public import UlmerBialgebras.Proofs.Sec6.ExactnessFamilyTransfer
public import UlmerBialgebras.Proofs.Sec6.ExtScalarsMonoidal
public import UlmerBialgebras.Proofs.Sec4.HopfModelLimits
public import UlmerBialgebras.Proofs.Sec6.HopfThyProducts
public import UlmerBialgebras.Proofs.Sec6.Sec6Loc
public import UlmerBialgebras.Proofs.Sec6.SMonHopfInduced

/-!
# The localizations of `Mod_R^T` for theories of Hopf type, and Lemma 6.10

The paper proves Corollary 6.11 for `A = Mod_R` by Lemma 6.5 (3), applied to the localizations
`L_p : Mod_R^T → Mod_{R_p}^T` of Lemma 6.10 for `T = T_cocHopf`. This file builds that family and
proves the facts about it that do not depend on the notion of exactness:

* `L p` (`locHopf`) is the functor `F^T` of Theorem 3.22 (`mapThy`) for the braided monoidal
  functor `F = R_p ⊗_R -` (`ModuleCat.extendScalars`). It is defined for every theory
  `theoryOn P` of Hopf type, so that the dual case of Corollary 6.11 (`P = (· ≠ .comulComm)`)
  uses the same family. It lies over the componentwise
  localization `L_p^S` (`Loc.locSigCat`), which is the hypothesis of Lemma 6.10 (`locHopf_forget`).
* By Lemma 6.10, the family is jointly conservative, and each `L p` preserves sifted colimits,
  hence reflexive coequalizers. Over a von Neumann regular ring, each `L p` also preserves finite
  cosifted limits, hence coreflexive equalizers (`locHopf_preservesCoreflexive`), and `R_p` is a
  field (`locHopf_lem_6_10`, `locHopf_preservesReflexiveCoeq`).
* For every braided monoidal `F`, `F^T` preserves the finite products of `M^{T_cocHopf}`
  (`mapThy_preservesFiniteProducts`). A binary product and a terminal object are detected by
  `comul ≫ (p₁ ⊗ p₂)` and by `counit` (`thy_nonempty_isLimit_iff`,
  `thy_nonempty_isTerminal_iff`), and `F^T` sends these maps to `F (-) ≫ δ` and `F (-) ≫ η`.
* Over a von Neumann regular ring, each `L p` for `T_cocHopf` preserves finite limits
  (`locHopf_preservesFiniteLimits`), each target `M^{T_cocHopf}` over the field `R_p` is Barr-exact
  (`barrExact_thyObj_moduleCat_of_field`), and Lemma 6.5 (3) (`isBarrExact_of_family_transfer`)
  gives `BarrExact (ThyObj (ModuleCat R) (· ≠ .mulComm))` (`barrExact_thyObj_moduleCat`).
* Along `Ψ` (`thyGrpEquiv`), this is the case `A = Mod_R` of Corollary 6.11 for the theory of
  groups: `Hopf^coc_R = Grp (Comon^coc (Mod_R))` is Barr-exact
  (`Loc.isBarrExact_grp_commComon_moduleCat`).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Theorem 3.22, Lemmas 6.5 and 6.10, Corollary 6.11
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.SMonHopfModel

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal SMonHopfEx
open Loc.SigCalc (ob bs)

/-! ## `F^T` preserves finite products -/

section Products

variable {C D : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D) [F.Braided]

/-- If `comul z ≫ (a ⊗ b)` is an isomorphism, so is `comul (F^σ z) ≫ (F a ⊗ F b)`: it is
`F (comul z ≫ (a ⊗ b)) ≫ δ`. -/
lemma isIso_comul_mapSig_comp {z z₁ z₂ : SigObj.{v, u} C} (a : ob z ⟶ ob z₁) (b : ob z ⟶ ob z₂)
    [IsIso (comul z ≫ (a ⊗ₘ b))] : IsIso (comul ((mapSig F).obj z) ≫ (F.map a ⊗ₘ F.map b)) := by
  have e : (F.map (comul z) ≫ δ F (ob z) (ob z)) ≫ (F.map a ⊗ₘ F.map b) =
      F.map (comul z ≫ (a ⊗ₘ b)) ≫ δ F (ob z₁) (ob z₂) := by
    rw [Category.assoc, δ_natural, Functor.map_comp_assoc]
  have : IsIso ((F.map (comul z) ≫ δ F (ob z) (ob z)) ≫ (F.map a ⊗ₘ F.map b)) := by
    rw [e]
    infer_instance
  rw [comul_mapSig_obj]
  exact this

/-- If the counit of `z` is an isomorphism, so is the counit of `F^σ z`, which is
`F (counit z) ≫ η`. -/
lemma isIso_counit_mapSig {z : SigObj.{v, u} C} [IsIso (counit z)] :
    IsIso (counit ((mapSig F).obj z)) := by
  rw [counit_mapSig_obj]
  exact (inferInstance : IsIso (F.map (counit z) ≫ η F))

/-- `F^T` sends a binary product of `M^{T_cocHopf}` to a binary product. -/
noncomputable def isLimitMapThyBinaryFan {X t₁ t₂ : ThyObj.{v, u} C (· ≠ .mulComm)}
    {f : X ⟶ t₁} {g : X ⟶ t₂} (hc : IsLimit (BinaryFan.mk f g)) :
    IsLimit (BinaryFan.mk ((mapThy F (· ≠ .mulComm)).map f)
      ((mapThy F (· ≠ .mulComm)).map g)) :=
  have : IsIso (comul X.obj ≫ (bs f.hom ⊗ₘ bs g.hom)) :=
    (thy_nonempty_isLimit_iff (BinaryFan.mk f g)).1 ⟨hc⟩
  Classical.choice <| (thy_nonempty_isLimit_iff _).2 <|
    isIso_comul_mapSig_comp F (bs f.hom) (bs g.hom)

/-- **`F^T` preserves binary products** of `M^{T_cocHopf}`. -/
instance mapThy_preservesBinaryProducts :
    PreservesLimitsOfShape (Discrete WalkingPair) (mapThy F (· ≠ .mulComm)) where
  preservesLimit {K} :=
    have : PreservesLimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) (mapThy F (· ≠ .mulComm)) :=
      preservesLimit_of_preserves_limit_cone (prodIsProd _ _)
        ((isLimitMapConeBinaryFanEquiv _ _ _).symm (isLimitMapThyBinaryFan F (prodIsProd _ _)))
    preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm

/-- **`F^T` preserves the terminal object** of `M^{T_cocHopf}`. -/
instance mapThy_preservesTerminal :
    PreservesLimitsOfShape (Discrete.{0} PEmpty) (mapThy F (· ≠ .mulComm)) where
  preservesLimit {K} :=
    have : IsIso (counit (⊤_ ThyObj.{v, u} C (· ≠ .mulComm)).obj) :=
      (thy_nonempty_isTerminal_iff _).1 ⟨terminalIsTerminal⟩
    have : PreservesLimit (Functor.empty.{0} (ThyObj.{v, u} C (· ≠ .mulComm)))
        (mapThy F (· ≠ .mulComm)) :=
      preservesLimit_of_preserves_limit_cone terminalIsTerminal <|
        (isLimitMapConeEmptyConeEquiv _ _).symm <| Classical.choice <|
          (thy_nonempty_isTerminal_iff _).2 <|
            isIso_counit_mapSig F (z := (⊤_ ThyObj.{v, u} C (· ≠ .mulComm)).obj)
    preservesLimit_of_iso_diagram _ (Functor.emptyExt (Functor.empty.{0} _) K)

/-- **`F^T` preserves finite products** of `M^{T_cocHopf}`, for every braided monoidal `F`. -/
instance mapThy_preservesFiniteProducts : PreservesFiniteProducts (mapThy F (· ≠ .mulComm)) :=
  .of_preserves_binary_and_terminal _

end Products

/-! ## The localizations `L p` and Lemma 6.10 -/

section Loc

variable (R : Type u) [CommRing R] (P : EqnSym → Prop)

/-- A maximal ideal of the subtype of maximal ideals is maximal. -/
instance isMaximalOfMaximalSubtype (p : {p : Ideal R // p.IsMaximal}) : p.1.IsMaximal := p.2

/-- **The localization `L p : Mod_R^{theoryOn P} ⥤ Mod_{R_p}^{theoryOn P}`** at a prime `p`: the
functor `F^T` of Theorem 3.22 for the braided monoidal functor `F = R_p ⊗_R -`. For
`P = (· ≠ .mulComm)` it is the localization of cocommutative Hopf algebras of Corollary 6.11. -/
noncomputable abbrev locHopf (p : Ideal R) [p.IsPrime] :
    ThyObj.{u, u + 1} (ModuleCat.{u} R) P ⥤
      ThyObj.{u, u + 1} (ModuleCat.{u} (Localization.AtPrime p)) P :=
  mapThy.{u, u + 1} (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p))) P

/-- `L p` lies over the componentwise localization `L_p^S`: the hypothesis of Lemma 6.10. -/
lemma locHopf_forget (p : Ideal R) [p.IsPrime] :
    (locHopf R P p).toCatHom ≫
        (Loc.modCatModel (Localization.AtPrime p)).thyForget oneSig (theoryOn P) =
      (Loc.modCatModel R).thyForget oneSig (theoryOn P) ≫ Loc.locSigCat R oneSig p :=
  mapThy_forget _ _

/-- **Lemma 6.10 for the localizations `L p` of `theoryOn P`.** The family is jointly
conservative, each `L p` preserves sifted colimits, and over a von Neumann regular ring each `L p`
preserves finite cosifted limits and `R_p` is a field. -/
theorem locHopf_lem_6_10 :
    (∀ ⦃X Y : ThyObj.{u, u + 1} (ModuleCat.{u} R) P⦄ (f : X ⟶ Y),
        (∀ (p : Ideal R) [p.IsMaximal], IsIso ((locHopf R P p).map f)) → IsIso f) ∧
      (∀ (p : Ideal R) [p.IsMaximal] (J : Type u) [SmallCategory J] [IsSifted J],
        PreservesColimitsOfShape J (locHopf R P p)) ∧
      (IsVonNeumannRegularRing R → ∀ (p : Ideal R) [p.IsMaximal],
        (∀ (J : Type) [SmallCategory J] [FinCategory J] [IsCosifted J],
          PreservesLimitsOfShape J (locHopf R P p)) ∧
        IsField (Localization.AtPrime p)) :=
  (lem_6_10 R oneSig (theoryOn P)).2 (fun p _ => (locHopf R P p).toCatHom)
    fun p _ => locHopf_forget R P p

/-- Each `L p` preserves reflexive coequalizers: the walking reflexive pair is sifted, so the
sifted clause of Lemma 6.10 applies to it, lifted to `Type u`. -/
theorem locHopf_preservesReflexiveCoeq (p : Ideal R) [p.IsMaximal] :
    PreservesReflexiveCoeq (locHopf R P p) :=
  have : IsSifted (ULiftHom.{u} (ULift.{u} WalkingReflexivePair)) :=
    IsSifted.isSifted_of_equiv (ULiftHomULiftCategory.equiv.{u, u} WalkingReflexivePair).symm
  have := (locHopf_lem_6_10 R P).2.1 p (ULiftHom.{u} (ULift.{u} WalkingReflexivePair))
  have : PreservesColimitsOfShape WalkingReflexivePair (locHopf R P p) :=
    preservesColimitsOfShape_of_equiv (ULiftHomULiftCategory.equiv.{u, u} _).symm _
  preservesReflexiveCoeq_of_preservesColimitsOfShape _

/-- Over a von Neumann regular ring, each `L p` preserves coreflexive equalizers: the walking
coreflexive pair is finite and cosifted, so the cosifted clause of Lemma 6.10 applies directly. -/
theorem locHopf_preservesCoreflexive (hR : IsVonNeumannRegularRing R)
    (p : Ideal R) [p.IsMaximal] :
    Comonad.PreservesLimitOfIsCoreflexivePair (locHopf R P p) :=
  have := ((locHopf_lem_6_10 R P).2.2 hR p).1 WalkingCoreflexivePair
  CategoryTheory.preservesLimitOfIsCoreflexivePair_of_preservesLimitsOfShape _

end Loc

/-! ## Exactness of `M^{T_cocHopf}` over a von Neumann regular ring (Corollary 6.11) -/

section Exact

/-- Over a von Neumann regular ring `R`, `M^{T_cocHopf}` on `ModuleCat R` has finite limits. -/
lemma hasFiniteLimits_thyObj_moduleCat (R : Type u) [CommRing R]
    (hR : IsVonNeumannRegularRing R) :
    HasFiniteLimits (ThyObj.{u, u + 1} (ModuleCat.{u} R) (· ≠ .mulComm)) :=
  have : ∀ X : ModuleCat.{u} R, PreservesFiniteLimits (tensorLeft X) := fun X =>
    have : Module.Flat R X := IsVonNeumannRegular.flat hR _
    inferInstance
  have : ∀ X : ModuleCat.{u} R, Comonad.PreservesLimitOfIsCoreflexivePair (tensorLeft X) :=
    fun _ => ⟨fun _ _ => inferInstance⟩
  have : ∀ X : ModuleCat.{u} R, Comonad.PreservesLimitOfIsCoreflexivePair (tensorRight X) :=
    fun X =>
      have : PreservesFiniteLimits (tensorRight X) :=
        preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
      ⟨fun _ _ => inferInstance⟩
  hasFiniteLimits_thyObj.{u, u + 1} (ModuleCat.{u} R)

/-- Over a von Neumann regular ring `R`, each localization `L p` for `T_cocHopf` preserves
finite limits: it preserves finite products (`mapThy_preservesFiniteProducts`) and coreflexive
equalizers (`locHopf_preservesCoreflexive`), hence all equalizers and all finite limits. -/
theorem locHopf_preservesFiniteLimits (R : Type u) [CommRing R]
    (hR : IsVonNeumannRegularRing R) (p : Ideal R) [p.IsMaximal] :
    PreservesFiniteLimits (locHopf R (· ≠ .mulComm) p) :=
  have : HasFiniteLimits (ThyObj.{u, u + 1} (ModuleCat.{u} R) (· ≠ .mulComm)) :=
    hasFiniteLimits_thyObj_moduleCat R hR
  have : Comonad.PreservesLimitOfIsCoreflexivePair (locHopf R (· ≠ .mulComm) p) :=
    locHopf_preservesCoreflexive R (· ≠ .mulComm) hR p
  have : PreservesLimitsOfShape WalkingParallelPair (locHopf R (· ≠ .mulComm) p) :=
    UlmerBialgebras.preservesEqualizers_of_coreflexive (locHopf R (· ≠ .mulComm) p)
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts _

/-- Over a field `k`, `M^{T_cocHopf}` on `ModuleCat k` is Barr-exact, via the equivalence
`cocEquiv` with `GrpHopf.CocommHopf (ModuleCat k)`. -/
theorem barrExact_thyObj_moduleCat_of_field (k : Type u) [Field k] :
    BarrExact (ThyObj.{u, u + 1} (ModuleCat.{u} k) (· ≠ .mulComm)) :=
  have : BarrExact (GrpHopf.CocommHopf (ModuleCat.{u} k)) :=
    InternalGroups.isBarrExact_cocommHopf_of_field (k := k)
  isBarrExact_of_equivalence (cocEquiv.{u, u + 1} (ModuleCat.{u} k))

/-- **Corollary 6.11 for `A = Mod_R`:** over a commutative von Neumann regular ring `R`,
`M^{T_cocHopf}` on `ModuleCat R` is Barr-exact, by Lemma 6.5 (3)
(`isBarrExact_of_family_transfer`) applied to the localization family `L p` at the maximal
ideals of `R`. -/
theorem barrExact_thyObj_moduleCat (R : Type u) [CommRing R]
    (hR : IsVonNeumannRegularRing R) :
    BarrExact (ThyObj.{u, u + 1} (ModuleCat.{u} R) (· ≠ .mulComm)) :=
  have : HasFiniteLimits (ThyObj.{u, u + 1} (ModuleCat.{u} R) (· ≠ .mulComm)) :=
    hasFiniteLimits_thyObj_moduleCat R hR
  have : ∀ X : ModuleCat.{u} R, PreservesReflexiveCoeq (tensorLeft X) :=
    fun _ => ⟨fun _ _ _ _ _ => inferInstance⟩
  have : HasReflexiveCoequalizers (ThyObj.{u, u + 1} (ModuleCat.{u} R) (· ≠ .mulComm)) :=
    hasReflexiveCoequalizers_thyObj.{u, u + 1} (ModuleCat.{u} R)
  have : ∀ p : {p : Ideal R // p.IsMaximal},
      BarrExact (ThyObj.{u, u + 1}
        (ModuleCat.{u} (@Localization.AtPrime R _ p.1 p.2.isPrime)) (· ≠ .mulComm)) := fun p =>
    have : p.1.IsMaximal := p.2
    let : Field (Localization.AtPrime p.1) :=
      ((locHopf_lem_6_10 R (· ≠ .mulComm)).2.2 hR p.1).2.toField
    barrExact_thyObj_moduleCat_of_field (Localization.AtPrime p.1)
  have : ∀ p : {p : Ideal R // p.IsMaximal},
      HasReflexiveCoequalizers (ThyObj.{u, u + 1}
        (ModuleCat.{u} (@Localization.AtPrime R _ p.1 p.2.isPrime)) (· ≠ .mulComm)) := fun p =>
    have : p.1.IsMaximal := p.2
    have : ∀ X : ModuleCat.{u} (Localization.AtPrime p.1), PreservesReflexiveCoeq (tensorLeft X) :=
      fun _ => ⟨fun _ _ _ _ _ => inferInstance⟩
    hasReflexiveCoequalizers_thyObj.{u, u + 1} (ModuleCat.{u} (Localization.AtPrime p.1))
  have : ∀ p : {p : Ideal R // p.IsMaximal},
      PreservesFiniteLimits (@locHopf R _ (· ≠ .mulComm) p.1 p.2.isPrime) := fun p =>
    have : p.1.IsMaximal := p.2
    locHopf_preservesFiniteLimits R hR p.1
  have hcons : JointlyReflectIsomorphisms (fun p : {p : Ideal R // p.IsMaximal} =>
      @locHopf R _ (· ≠ .mulComm) p.1 p.2.isPrime) :=
    ⟨fun f hf => (locHopf_lem_6_10 R (· ≠ .mulComm)).1 f fun p _ => hf ⟨p, inferInstance⟩⟩
  isBarrExact_of_family_transfer
    (fun p : {p : Ideal R // p.IsMaximal} => @locHopf R _ (· ≠ .mulComm) p.1 p.2.isPrime)
    (fun p => have : p.1.IsMaximal := p.2; locHopf_preservesReflexiveCoeq R (· ≠ .mulComm) p.1)
    hcons

end Exact

end UlmerBialgebras.Paper.SMonHopfModel

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory SMonHopfModel

/-- **`Hopf^coc_{ModuleCat R}` is Barr-exact** for a von Neumann regular ring `R`. It is
`M^{T_cocHopf}` over `ModuleCat R` (`thyGrpEquiv`), which is Barr-exact by Lemmas 6.10 and 6.5 (3)
(`barrExact_thyObj_moduleCat`). -/
theorem isBarrExact_grp_commComon_moduleCat (R : Type u) [CommRing R]
    (hR : IsVonNeumannRegularRing R) :
    CategoryTheory.BarrExact (Grp (CategoryTheory.CommComon (ModuleCat.{u} R))) :=
  have := barrExact_thyObj_moduleCat R hR
  isBarrExact_of_equivalence (thyGrpEquiv.{u, u + 1} (ModuleCat.{u} R)).symm

end UlmerBialgebras.Paper.Loc
