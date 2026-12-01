module

public import UlmerBialgebras.Sec6.Lemmas.HopfExactness
public import UlmerBialgebras.Sec6.Lemmas.HopfLocModuleCat
public import UlmerBialgebras.Sec6.Lemmas.HopfThyProducts
public import UlmerBialgebras.Sec6.Lemmas.SMonHopfDual
public import UlmerBialgebras.Sec6.Lemmas.SMonHopfInduced
public import AffineGroupSchemes.CoexactTheorem
public import AffineGroupSchemes.HopfGrpEquiv
public import Foundations.CategoryTheory.Exact.SemiAbelianEquiv

/-!
# Corollary 6.11 for `A = Mod_Rᵒᵖ` by the paper's route

The paper proves Corollary 6.11 for `A = Mod_Rᵒᵖ` "in the same manner" as for `A = Mod_R`: the
cocommutative Hopf monoids of `Mod_Rᵒᵖ` are the duals of the commutative Hopf algebras over `R`,
and the localizations `L_p` of Lemma 6.10 at the maximal ideals `p` of `R` give, by Lemma 6.5 (3),
the Barr-exactness for `R` von Neumann regular from that over the fields `R_p`.

This file runs that proof on `M^{T_cocHopf}` over `Cᵒᵖ`, `ThyObj Cᵒᵖ (· ≠ .mulComm)`.
* `opMapThy F` is the functor that a braided strong monoidal `F : C ⥤ D` induces there: the
  opposite of `F^T` on commutative Hopf monoids (`mapThy F (· ≠ .comulComm)`), through the
  duality `dualThyEquiv`. Its comultiplication and counit are the duals of `µ_F ≫ F(µ)` and
  `ε_F ≫ F(u)`, so it preserves finite products (`thy_nonempty_isLimit_iff`). It preserves
  coreflexive equalizers when `F^T` preserves reflexive coequalizers, and so finite limits.
* `isBarrExact_thyObj_op_of_family` is Lemma 6.5 (3) on that side.
* For `F = M ↦ R_p ⊗_R M` (`locHopf`), Lemma 6.10 (`locHopf_lem_6_10`) gives the joint
  conservativity of the `F^T`, sifted colimits and, for `R` von Neumann regular, finite cosifted
  limits; the field case is that of affine group schemes (`AffGrp.isBarrExact_affGrp_of_isField`).

## Main results

* `UlmerBialgebras.Paper.SMonHopfModel.preservesFiniteLimits_opMapThy`: `opMapThy F` preserves
  finite limits.
* `UlmerBialgebras.Paper.SMonHopfModel.isBarrExact_thyObj_op_of_family`: Lemma 6.5 (3) for the
  cocommutative Hopf monoids of opposite categories.
* `UlmerBialgebras.Paper.SMonHopfModel.isBarrExact_thyObj_moduleCatOp`: Corollary 6.11 for
  `A = Mod_Rᵒᵖ` on `M^{T_cocHopf}`.
* `UlmerBialgebras.Paper.Loc.isBarrExact_grp_commComon_moduleCat_op`: the same for
  `Grp (CommComon (ModuleCat R)ᵒᵖ)`, along `thyGrpEquiv`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Lemma 6.5,
  Lemma 6.10 and Corollary 6.11
-/

@[expose] public section

universe u v

namespace UlmerBialgebras.Paper.SMonHopfModel

open CategoryTheory Limits MonoidalCategory Opposite SMonHopfEx
open Loc.SigCalc (ob bs)

section CoreflexiveOp

variable {A : Type*} [Category* A] {B : Type*} [Category* B]

/-- A functor preserving reflexive coequalizers has an opposite preserving coreflexive
equalizers. -/
lemma preservesLimit_parallelPair_op (M : A ⥤ B) [PreservesColimitsOfShape WalkingReflexivePair M]
    {X Y : Aᵒᵖ} (u v : X ⟶ Y) [IsCoreflexivePair u v] : PreservesLimit (parallelPair u v) M.op := by
  obtain ⟨s, hu, hv⟩ := IsCoreflexivePair.common_retraction (f := u) (g := v)
  have : IsReflexivePair u.unop v.unop :=
    IsReflexivePair.mk' s.unop (by rw [← unop_comp, hu, unop_id]) (Quiver.Hom.op_inj hv)
  have := preservesColimit_parallelPair_of_reflexive M u.unop v.unop
  have : PreservesColimit (walkingParallelPairOpEquiv.inverse ⋙ parallelPair u.unop v.unop) M :=
    inferInstance
  have e : walkingParallelPairOpEquiv.inverse ⋙ parallelPair u.unop v.unop ≅
      (parallelPair u v).leftOp :=
    NatIso.ofComponents (fun j => by rcases j with ⟨_ | _⟩ <;> exact Iso.refl _) (by
      rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _ | _⟩ <;> simp)
  have : PreservesColimit (parallelPair u v).leftOp M := preservesColimit_of_iso_diagram M e
  exact preservesLimit_op _ M

end CoreflexiveOp

section OpMap

variable {C D : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D) [F.Braided]

variable (C) in
/-- `M^{theoryOn P} ≌ M^{theoryOn Q}` when `P` and `Q` hold for the same equations. -/
def thyCongr {P Q : EqnSym → Prop} (h : ∀ r, P r ↔ Q r) :
    ThyObj.{v, u} C P ≌ ThyObj.{v, u} C Q where
  functor := ObjectProperty.ιOfLE fun _ hz => (mem_thyOn_iff _ _).2 fun r hr =>
    (mem_thyOn_iff _ _).1 hz r ((h r).2 hr)
  inverse := ObjectProperty.ιOfLE fun _ hz => (mem_thyOn_iff _ _).2 fun r hr =>
    (mem_thyOn_iff _ _).1 hz r ((h r).1 hr)
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := (Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _)

/-- The swap of an equation is the cocommutativity of the comultiplication exactly when the
equation is the commutativity of the multiplication. -/
lemma swap_ne_comulComm_iff (r : EqnSym) : r.swap ≠ .comulComm ↔ r ≠ .mulComm := by
  cases r <;> simp [EqnSym.swap]

/-- The functor that `F` induces on cocommutative Hopf monoids of the opposite categories: the
opposite of `F^T` on commutative Hopf monoids, through the duality. -/
noncomputable def opMapThy : ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm) ⥤ ThyObj.{v, u} Dᵒᵖ (· ≠ .mulComm) :=
  (thyCongr Cᵒᵖ swap_ne_comulComm_iff).inverse ⋙
    (dualThyEquiv C (· ≠ .comulComm)).inverse ⋙ (mapThy F (· ≠ .comulComm)).op ⋙
      (dualThyEquiv D (· ≠ .comulComm)).functor ⋙ (thyCongr Dᵒᵖ swap_ne_comulComm_iff).functor

/-- The object of `M^σ` under `opMapThy F t`: the dual of `F^σ` of the dual of `t`. -/
lemma opMapThy_obj_obj (t : ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm)) :
    ((opMapThy F).obj t).obj = dualSig ((mapSig F).obj (undualSig t.obj)) := rfl

/-- The morphism of `C` under `opMapThy F f`. -/
lemma bs_opMapThy_map {t t' : ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm)} (f : t ⟶ t') :
    bs ((opMapThy F).map f).hom = (F.map (bs f.hom).unop).op := rfl

/-- The comultiplication of `opMapThy F t`: the dual of the multiplication `µ_F ≫ F(µ)` of the
image of the dual of `t`. -/
lemma comul_opMapThy_obj (t : ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm)) :
    comul ((opMapThy F).obj t).obj =
      (F.map (comul t.obj).unop).op ≫ (Functor.LaxMonoidal.μ F _ _).op := by
  simp only [opMapThy_obj_obj, comul_dualSig, mul_mapSig_obj, mul_undualSig]
  exact op_comp

/-- The comparison map of `thy_nonempty_isLimit_iff` for the image of a binary fan under
`opMapThy F` is the dual of `µ_F` followed by the image of the comparison map of the fan. -/
lemma opMapThy_comparison {t₁ t₂ : ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm)} (c : BinaryFan t₁ t₂) :
    comul ((opMapThy F).obj c.pt).obj ≫
        (bs ((opMapThy F).map c.fst).hom ⊗ₘ bs ((opMapThy F).map c.snd).hom) =
      (Functor.LaxMonoidal.μ F _ _ ≫
        F.map (comul c.pt.obj ≫ (bs c.fst.hom ⊗ₘ bs c.snd.hom)).unop).op := by
  rw [comul_opMapThy_obj, bs_opMapThy_map, bs_opMapThy_map]
  calc _ = ((F.map (bs c.fst.hom).unop ⊗ₘ F.map (bs c.snd.hom).unop) ≫
          Functor.LaxMonoidal.μ F _ _ ≫ F.map (comul c.pt.obj).unop).op := rfl
    _ = (Functor.LaxMonoidal.μ F _ _ ≫ F.map ((bs c.fst.hom).unop ⊗ₘ (bs c.snd.hom).unop) ≫
          F.map (comul c.pt.obj).unop).op := by rw [Functor.LaxMonoidal.μ_natural_assoc]
    _ = _ := congrArg (fun g => (Functor.LaxMonoidal.μ F _ _ ≫ g).op) (F.map_comp _ _).symm

/-- `opMapThy F` preserves binary products: the comparison map of the image of a product is the
dual of `µ_F` followed by the image of an isomorphism. -/
theorem preservesLimit_pair_opMapThy (t₁ t₂ : ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm)) :
    PreservesLimit (pair t₁ t₂) (opMapThy F) := by
  have hc := prodIsProd t₁ t₂
  refine preservesLimit_of_preserves_limit_cone hc ((isLimitMapConeBinaryFanEquiv _ _ _).symm ?_)
  have hiso := (thy_nonempty_isLimit_iff _).1 ⟨hc⟩
  refine ((thy_nonempty_isLimit_iff _).2 ?_).some
  have h := opMapThy_comparison F (BinaryFan.mk (prod.fst : t₁ ⨯ t₂ ⟶ t₁) prod.snd)
  dsimp only [BinaryFan.mk_pt, BinaryFan.mk_fst, BinaryFan.mk_snd] at h hiso ⊢
  rw [h]
  have hμ : IsIso (Functor.LaxMonoidal.μ F (unop (ob t₁.obj)) (unop (ob t₂.obj))) :=
    (Functor.Monoidal.μIso F _ _).isIso_hom
  have hF : IsIso (F.map (comul (t₁ ⨯ t₂).obj ≫
      (bs (prod.fst : t₁ ⨯ t₂ ⟶ t₁).hom ⊗ₘ bs (prod.snd : t₁ ⨯ t₂ ⟶ t₂).hom)).unop) :=
    Functor.map_isIso F _
  have := IsIso.comp_isIso' hμ hF
  exact isIso_op _

/-- The counit of `opMapThy F t`: the dual of the unit `ε_F ≫ F(u)` of the image of the dual of
`t`. -/
lemma counit_opMapThy_obj (t : ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm)) :
    counit ((opMapThy F).obj t).obj =
      (F.map (counit t.obj).unop).op ≫ (Functor.LaxMonoidal.ε F).op := by
  simp only [opMapThy_obj_obj, counit_dualSig, one_mapSig_obj, one_undualSig]
  exact op_comp

/-- `opMapThy F` preserves the terminal object: the counit of the image of a terminal object is
the dual of `ε_F` followed by the image of an isomorphism. -/
theorem preservesTerminal_opMapThy :
    PreservesLimit (Functor.empty.{0} (ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm))) (opMapThy F) := by
  have hiso := (thy_nonempty_isTerminal_iff (⊤_ ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm))).1
    ⟨terminalIsTerminal⟩
  have hε : IsIso (Functor.LaxMonoidal.ε F) := (Functor.Monoidal.εIso F).isIso_hom
  have hF : IsIso (F.map (counit (⊤_ ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm)).obj).unop) :=
    Functor.map_isIso F _
  have := IsIso.comp_isIso' hε hF
  have hT : IsIso (counit ((opMapThy F).obj (⊤_ ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm))).obj) := by
    rw [counit_opMapThy_obj, ← op_comp]
    exact isIso_op _
  exact preservesTerminal_of_iso _
    (((thy_nonempty_isTerminal_iff _).2 hT).some.uniqueUpToIso terminalIsTerminal)

/-- `opMapThy F` preserves coreflexive equalizers when `F^T` preserves reflexive coequalizers of
commutative Hopf monoids. -/
theorem preservesCoreflexiveEq_opMapThy
    [PreservesColimitsOfShape WalkingReflexivePair (mapThy F (· ≠ .comulComm))] :
    Comonad.PreservesLimitOfIsCoreflexivePair (opMapThy F) := by
  refine ⟨fun X Y u v h => ?_⟩
  let E := (thyCongr Cᵒᵖ swap_ne_comulComm_iff).inverse ⋙
    (dualThyEquiv C (· ≠ .comulComm)).inverse
  obtain ⟨s, hu, hv⟩ := h.common_retraction
  have : IsCoreflexivePair (E.map u) (E.map v) :=
    IsCoreflexivePair.mk' (E.map s) (by rw [← E.map_comp, hu, E.map_id])
      (by rw [← E.map_comp, hv, E.map_id])
  have := preservesLimit_parallelPair_op (mapThy F (· ≠ .comulComm)) (E.map u) (E.map v)
  have : PreservesLimit (parallelPair u v ⋙ E) (mapThy F (· ≠ .comulComm)).op :=
    preservesLimit_of_iso_diagram (K₁ := parallelPair (E.map u) (E.map v)) _
      (diagramIsoParallelPair (parallelPair u v ⋙ E)).symm
  have : PreservesLimit (parallelPair u v)
      (E ⋙ (mapThy F (· ≠ .comulComm)).op) := inferInstance
  exact (inferInstance : PreservesLimit (parallelPair u v) ((E ⋙ (mapThy F (· ≠ .comulComm)).op) ⋙
    (dualThyEquiv D (· ≠ .comulComm)).functor ⋙ (thyCongr Dᵒᵖ swap_ne_comulComm_iff).functor))

/-- **`opMapThy F` preserves finite limits** when `F^T` preserves reflexive coequalizers of
commutative Hopf monoids: finite products by the formulas for `µ_F` and `ε_F`, and equalizers from
finite products and coreflexive equalizers. -/
theorem preservesFiniteLimits_opMapThy [HasFiniteLimits (ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm))]
    [PreservesColimitsOfShape WalkingReflexivePair (mapThy F (· ≠ .comulComm))] :
    PreservesFiniteLimits (opMapThy F) := by
  have : PreservesLimitsOfShape (Discrete WalkingPair) (opMapThy F) := ⟨fun {K} =>
    have := preservesLimit_pair_opMapThy F (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)
    preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (opMapThy F) := ⟨fun {K} =>
    have := preservesTerminal_opMapThy F
    preservesLimit_of_iso_diagram _ (Functor.emptyExt (Functor.empty.{0} _) K)⟩
  have := PreservesFiniteProducts.of_preserves_binary_and_terminal (opMapThy F)
  have := preservesCoreflexiveEq_opMapThy F
  have := UlmerBialgebras.preservesEqualizers_of_coreflexive (opMapThy F)
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts _

/-- `opMapThy F` preserves reflexive coequalizers when `F^T` preserves coreflexive equalizers of
commutative Hopf monoids. -/
theorem preservesReflexiveCoeq_opMapThy
    [PreservesLimitsOfShape WalkingCoreflexivePair (mapThy F (· ≠ .comulComm))] :
    CategoryTheory.PreservesReflexiveCoeq (opMapThy F) := by
  refine ⟨fun X Y u v h => ?_⟩
  let E := (thyCongr Cᵒᵖ swap_ne_comulComm_iff).inverse ⋙
    (dualThyEquiv C (· ≠ .comulComm)).inverse
  have := h
  have : PreservesColimitsOfShape WalkingReflexivePair (mapThy F (· ≠ .comulComm)).op :=
    preservesColimitsOfShape_op _ _
  have : IsReflexivePair (E.map u) (E.map v) := isReflexivePair_map E h
  have := preservesColimit_parallelPair_of_reflexive (mapThy F (· ≠ .comulComm)).op
    (E.map u) (E.map v)
  have : PreservesColimit (parallelPair u v ⋙ E) (mapThy F (· ≠ .comulComm)).op :=
    preservesColimit_of_iso_diagram (K₁ := parallelPair (E.map u) (E.map v)) _
      (diagramIsoParallelPair (parallelPair u v ⋙ E)).symm
  have : PreservesColimit (parallelPair u v)
      (E ⋙ (mapThy F (· ≠ .comulComm)).op) := inferInstance
  exact (inferInstance : PreservesColimit (parallelPair u v)
    ((E ⋙ (mapThy F (· ≠ .comulComm)).op) ⋙
      (dualThyEquiv D (· ≠ .comulComm)).functor ⋙ (thyCongr Dᵒᵖ swap_ne_comulComm_iff).functor))

end OpMap

/-! ## Lemma 6.5 (3) on the opposite side -/

section Transfer

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {I : Type*} {D : I → Type (max u v)} [∀ i, Category.{v} (D i)]
  [∀ i, MonoidalCategory (D i)] [∀ i, SymmetricCategory (D i)] (F : ∀ i, C ⥤ D i)
  [∀ i, (F i).Braided]

/-- **Cocommutative Hopf monoids of `Cᵒᵖ` form a Barr-exact category** if those of every `(D i)ᵒᵖ`
do, and the functors `F i^T` on commutative Hopf monoids are jointly conservative and preserve
reflexive coequalizers and coreflexive equalizers (Lemma 6.5 (3) through the duality). -/
theorem isBarrExact_thyObj_op_of_family
    [HasFiniteLimits (ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm))]
    [HasReflexiveCoequalizers (ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm))]
    [∀ i, CategoryTheory.BarrExact (ThyObj.{v, u} (D i)ᵒᵖ (· ≠ .mulComm))]
    [∀ i, HasReflexiveCoequalizers (ThyObj.{v, u} (D i)ᵒᵖ (· ≠ .mulComm))]
    [∀ i, PreservesColimitsOfShape WalkingReflexivePair (mapThy (F i) (· ≠ .comulComm))]
    [∀ i, PreservesLimitsOfShape WalkingCoreflexivePair (mapThy (F i) (· ≠ .comulComm))]
    (hcons : ∀ ⦃X Y : ThyObj.{v, u} C (· ≠ .comulComm)⦄ (f : X ⟶ Y),
      (∀ i, IsIso ((mapThy (F i) (· ≠ .comulComm)).map f)) → IsIso f) :
    CategoryTheory.BarrExact (ThyObj.{v, u} Cᵒᵖ (· ≠ .mulComm)) := by
  have := fun i => preservesFiniteLimits_opMapThy (F i)
  refine isBarrExact_of_family_transfer (fun i => opMapThy (F i))
    (fun i => preservesReflexiveCoeq_opMapThy (F i)) ((jointlyReflectIsomorphisms_iff _).2 ?_)
  intro X Y f hf
  let E := (thyCongr Cᵒᵖ swap_ne_comulComm_iff).inverse ⋙
    (dualThyEquiv C (· ≠ .comulComm)).inverse
  have : IsIso (E.map f) := by
    refine (isIso_unop_iff _).1 (hcons _ fun i => ?_)
    have : IsIso (((dualThyEquiv (D i) (· ≠ .comulComm)).functor ⋙
        (thyCongr (D i)ᵒᵖ swap_ne_comulComm_iff).functor).map
          (((mapThy (F i) (· ≠ .comulComm)).op).map (E.map f))) := hf i
    have : IsIso (((mapThy (F i) (· ≠ .comulComm)).op).map (E.map f)) :=
      isIso_of_reflects_iso _ ((dualThyEquiv (D i) (· ≠ .comulComm)).functor ⋙
        (thyCongr (D i)ᵒᵖ swap_ne_comulComm_iff).functor)
    exact (isIso_op_iff _).1 this
  exact isIso_of_reflects_iso f E

end Transfer

/-! ## Affine group schemes over a von Neumann regular ring -/

section ModCat

variable (R : Type u) [CommRing R]

/-- **Barr exactness of internal groups transfers along an equivalence of cartesian monoidal
categories**: the equivalence preserves finite products, so it lifts to internal groups
(`Equivalence.mapGrp`). -/
theorem _root_.UlmerBialgebras.Paper.Loc.isBarrExact_grp_of_equivalence {C₁ D₁ : Type*}
    [Category C₁] [Category D₁] [CartesianMonoidalCategory C₁] [CartesianMonoidalCategory D₁]
    (e : C₁ ≌ D₁)
    [CategoryTheory.BarrExact (Grp D₁)] : CategoryTheory.BarrExact (Grp C₁) :=
  letI := Functor.Monoidal.ofChosenFiniteProducts e.functor
  letI := Functor.Monoidal.ofChosenFiniteProducts e.inverse
  CategoryTheory.isBarrExact_of_equivalence e.mapGrp

/-- Over a field, affine group schemes form a Barr-exact category
([forsman2026semiabeliannessaffinegroupschemes], Theorem 3.15, via Takeuchi [Takeuchi1972]). -/
theorem _root_.UlmerBialgebras.Paper.AffGrp.isBarrExact_affGrp_of_isField (k : Type u)
    [CommRing k] (hk : IsField k) : CategoryTheory.BarrExact (Grp (CommAlgCat.{u} k)ᵒᵖ) := by
  have h : CategoryTheory.BarrExact (CommHopfAlgCat.{u} k)ᵒᵖ := by
    let : Field k := hk.toField
    exact AffineGroupSchemes.isBarrExact_commHopfAlgCat_op k
  have := h
  exact CategoryTheory.isBarrExact_of_equivalence
      (AffineGroupSchemes.opCommHopfAlgCatEquivGrp k).symm

/-- Cocommutative Hopf monoids of `(ModuleCat k)ᵒᵖ` over a field `k` form a Barr-exact category:
they are the affine group schemes over `k`. -/
theorem isBarrExact_thyObj_moduleCatOp_of_isField (k : Type u) [CommRing k] (hk : IsField k) :
    CategoryTheory.BarrExact (ThyObj.{u, u + 1} (ModuleCat.{u} k)ᵒᵖ (· ≠ .mulComm)) := by
  have : CategoryTheory.BarrExact (Grp (CommAlgCat.{u} k)ᵒᵖ) :=
    AffGrp.isBarrExact_affGrp_of_isField k hk
  have : CategoryTheory.BarrExact (Grp (CategoryTheory.CommComon (ModuleCat.{u} k)ᵒᵖ)) :=
    Loc.isBarrExact_grp_of_equivalence (Loc.commComonOpEquivCommAlgOp' k)
  exact isBarrExact_of_equivalence (thyGrpEquiv.{u, u + 1} (ModuleCat.{u} k)ᵒᵖ)

/-- `M^{T_cocHopf}` over `(ModuleCat R)ᵒᵖ` has reflexive coequalizers for `R` von Neumann
regular. -/
theorem hasReflexiveCoequalizers_thyObj_moduleCatOp (hR : IsVonNeumannRegularRing R) :
    HasReflexiveCoequalizers (ThyObj.{u, u + 1} (ModuleCat.{u} R)ᵒᵖ (· ≠ .mulComm)) :=
  have := Loc.moduleCatOp_preservesReflexiveCoeq_tensorLeft R hR
  inferInstance

/-- **Corollary 6.11 for `A = Mod_Rᵒᵖ`, on `M^{T_cocHopf}`**: for `R` von Neumann regular, the
cocommutative Hopf monoids of `(ModuleCat R)ᵒᵖ` form a Barr-exact category. Lemma 6.5 (3) with
the localizations of Lemma 6.10 at the maximal ideals, through the duality with commutative Hopf
algebras; the field case is that of affine group schemes. -/
theorem isBarrExact_thyObj_moduleCatOp (hR : IsVonNeumannRegularRing R) :
    CategoryTheory.BarrExact (ThyObj.{u, u + 1} (ModuleCat.{u} R)ᵒᵖ (· ≠ .mulComm)) := by
  have := hasReflexiveCoequalizers_thyObj_moduleCatOp R hR
  obtain ⟨hcons, hsift, hcosift⟩ := locHopf_lem_6_10 R (· ≠ .comulComm)
  have : IsSifted (AsSmall.{u} WalkingReflexivePair) :=
    IsSifted.isSifted_of_equiv AsSmall.equiv.symm
  have : ∀ i : {p : Ideal R // p.IsMaximal}, PreservesColimitsOfShape WalkingReflexivePair
      (mapThy.{u, u + 1} (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime i.1)))
        (· ≠ .comulComm)) := fun i =>
    have : PreservesColimitsOfShape (AsSmall.{u} WalkingReflexivePair)
        (mapThy.{u, u + 1} (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime i.1)))
          (· ≠ .comulComm)) := hsift i.1 _
    preservesColimitsOfShape_of_equiv AsSmall.equiv.symm _
  have : ∀ i : {p : Ideal R // p.IsMaximal}, PreservesLimitsOfShape WalkingCoreflexivePair
      (mapThy.{u, u + 1} (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime i.1)))
        (· ≠ .comulComm)) := fun i =>
    (hcosift hR i.1).1 WalkingCoreflexivePair
  have : ∀ i : {p : Ideal R // p.IsMaximal}, CategoryTheory.BarrExact
      (ThyObj.{u, u + 1} (ModuleCat.{u} (Localization.AtPrime i.1))ᵒᵖ (· ≠ .mulComm)) := fun i =>
    isBarrExact_thyObj_moduleCatOp_of_isField _ (hcosift hR i.1).2
  have : ∀ i : {p : Ideal R // p.IsMaximal}, HasReflexiveCoequalizers
      (ThyObj.{u, u + 1} (ModuleCat.{u} (Localization.AtPrime i.1))ᵒᵖ (· ≠ .mulComm)) := fun i =>
    hasReflexiveCoequalizers_thyObj_moduleCatOp _
      (IsVonNeumannRegularRing.of_isField (hcosift hR i.1).2)
  exact isBarrExact_thyObj_op_of_family
    (fun i : {p : Ideal R // p.IsMaximal} =>
      ModuleCat.extendScalars (algebraMap R (Localization.AtPrime i.1)))
    fun X Y f hf => hcons f fun p _ => hf ⟨p, inferInstance⟩

end ModCat

end UlmerBialgebras.Paper.SMonHopfModel

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory SMonHopfModel

/-- **`Hopf^coc_{(ModuleCat R)ᵒᵖ}` is Barr-exact** for a von Neumann regular ring `R`: it is the
category of affine group schemes over `R`. It is `M^{T_cocHopf}` over `(ModuleCat R)ᵒᵖ`
(`thyGrpEquiv`), exact by Lemmas 6.10 and 6.5 (3) (`isBarrExact_thyObj_moduleCatOp`). -/
theorem isBarrExact_grp_commComon_moduleCat_op (R : Type u) [CommRing R]
    (hR : IsVonNeumannRegularRing R) :
    CategoryTheory.BarrExact (Grp (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ)) :=
  have := isBarrExact_thyObj_moduleCatOp R hR
  isBarrExact_of_equivalence (thyGrpEquiv.{u, u + 1} (ModuleCat.{u} R)ᵒᵖ).symm

end UlmerBialgebras.Paper.Loc
