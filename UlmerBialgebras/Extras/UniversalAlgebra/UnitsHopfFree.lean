module

public import Hopf.Cocommutative.CoinvAntipode
public import Hopf.Embed.UnitsHopf
public import Hopf.Mathlib.CocommEquivalenceExtra
public import Hopf.Mathlib.HopfEquivalence
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import UlmerBialgebras.Extras.UniversalAlgebra.HopfClosed

/-!
# `UnitsHopf k C` is the free bicommutative Hopf algebra on a cocommutative coalgebra `C`

Let `k` be a commutative ring and `C` a cocommutative `k`-coalgebra.  `Coalgebra.UnitsHopf k C`
(`Hopf/Embed/UnitsHopf.lean`) is the commutative cocommutative `k`-Hopf algebra
representing the group of units of the convolution ring `Conv(C, -)`.  This file proves:

1. **The Hopf-level universal property (`UnitsHopf.bialgHomEquiv`):** for any commutative
   cocommutative `k`-Hopf algebra `H`, bialgebra (= Hopf algebra) maps `UnitsHopf k C →ₐc[k] H`
   correspond bijectively to coalgebra maps `C →ₗc[k] H`, via restriction along
   `UnitsHopf.coalgHom k C : C →ₗc[k] UnitsHopf k C`.
2. **Identification with the free model over a commutative ring (`unitsHopfIsoFree`):** for any
   commutative ring `k`, the free Hopf monoid functor `commCocommHopfFreeFunctor` of
   `UlmerBialgebras/Extras/UniversalAlgebra/HopfClosed.lean`, at `A = ModuleCat k`, is left adjoint
   to the underlying cocommutative coalgebra functor.  For every cocommutative coalgebra `X`,
   `UnitsHopf k X` is canonically isomorphic to its value at `X`.
3. **Strong symmetric monoidality (`unitsHopfTensorIso`, `unitsHopfUnitIso`):** the free Hopf
   monoid functor is strong symmetric monoidal (`commCocommHopfFreeBraided`) from
   `(CommComon (ModuleCat k), ⊗)` to `(GrpHopf.CommCocommHopf (ModuleCat k), ⊠)`, yielding
   canonical isomorphisms `UnitsHopf k (X ⊗ Y) ≅ UnitsHopf k X ⊠ UnitsHopf k Y` and
   `UnitsHopf k k ≅ 𝟙_`.

## Main results

* `Coalgebra.UnitsHopf.bialgLift`, `Coalgebra.UnitsHopf.bialgHomEquiv`: the Hopf-level universal
  property of `UnitsHopf k C` for cocommutative `C` and bicommutative `H`.
* `UlmerBialgebras.Paper.UniversalAlgebra.unitsHopfIsoFree`: canonical isomorphism
  `unitsHopfObj X ≅ (commCocommHopfFreeFunctor (ModuleCat k)).obj X`.
* `UlmerBialgebras.Paper.UniversalAlgebra.unitsHopfTensorIso`,
  `UlmerBialgebras.Paper.UniversalAlgebra.unitsHopfUnitIso`: canonical isomorphisms
  `unitsHopfObj (X ⊗ Y) ≅ unitsHopfObj X ⊠ unitsHopfObj Y` and `unitsHopfObj (𝟙_) ≅ 𝟙_`.

## References

* [M. E. Sweedler, *Hopf algebras*][Sweedler]
* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 5.8
-/

@[expose] public section

universe u

open TensorProduct WithConv
open Coalgebra (comul counit IsCocomm)
open scoped RingTheory.LinearMap

/-! ## Part 1: The Hopf-level universal property of `UnitsHopf k C` -/

namespace Coalgebra.UnitsHopf

section UniversalProperty

variable {k : Type u} [CommRing k]
variable {C : Type u} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- For a coalgebra map `f : C →ₗc[k] H` into a Hopf algebra `H`, `f * (S ∘ f) = 1` in the
convolution ring `Conv(C, H)`. -/
lemma toConv_mul_antipode (f : C →ₗc[k] H) :
    toConv f.toLinearMap * toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) = 1 := by
  ext c
  have h1 : (f.toLinearMap ⊗ₘ (HopfAlgebra.antipode k ∘ₗ f.toLinearMap)) (comul (R := k) c) =
      (LinearMap.lTensor H (HopfAlgebra.antipode k))
        ((f.toLinearMap ⊗ₘ f.toLinearMap) (comul (R := k) c)) := by
    rw [← LinearMap.comp_apply (f := LinearMap.lTensor H _), LinearMap.lTensor,
      ← TensorProduct.map_comp, LinearMap.id_comp]
  have hf := congr($(f.map_comp_comul) c)
  have h2 := congr($(HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := H)) (f c))
  have h3 := congr($(f.counit_comp) c)
  rw [LinearMap.comp_apply] at h3
  calc LinearMap.mul' k H ((f.toLinearMap ⊗ₘ (HopfAlgebra.antipode k ∘ₗ f.toLinearMap))
          (comul (R := k) c))
      = LinearMap.mul' k H ((LinearMap.lTensor H (HopfAlgebra.antipode k))
          (comul (R := k) (f c))) := by
        rw [h1, ← LinearMap.comp_apply (f := f.toLinearMap ⊗ₘ f.toLinearMap), hf]
        rfl
    _ = algebraMap k H (counit (R := k) (f c)) := h2
    _ = algebraMap k H (counit (R := k) c) := congr(algebraMap k H $h3)

/-- For a coalgebra map `f : C →ₗc[k] H` into a Hopf algebra `H`, `(S ∘ f) * f = 1` in the
convolution ring `Conv(C, H)`. -/
lemma antipode_mul_toConv (f : C →ₗc[k] H) :
    toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap) * toConv f.toLinearMap = 1 := by
  ext c
  have h1 : ((HopfAlgebra.antipode k ∘ₗ f.toLinearMap) ⊗ₘ f.toLinearMap) (comul (R := k) c) =
      (LinearMap.rTensor H (HopfAlgebra.antipode k))
        ((f.toLinearMap ⊗ₘ f.toLinearMap) (comul (R := k) c)) := by
    rw [← LinearMap.comp_apply (f := LinearMap.rTensor H _), LinearMap.rTensor,
      ← TensorProduct.map_comp, LinearMap.id_comp]
  have hf := congr($(f.map_comp_comul) c)
  have h2 := congr($(HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H)) (f c))
  have h3 := congr($(f.counit_comp) c)
  rw [LinearMap.comp_apply] at h3
  calc LinearMap.mul' k H (((HopfAlgebra.antipode k ∘ₗ f.toLinearMap) ⊗ₘ f.toLinearMap)
          (comul (R := k) c))
      = LinearMap.mul' k H ((LinearMap.rTensor H (HopfAlgebra.antipode k))
          (comul (R := k) (f c))) := by
        rw [h1, ← LinearMap.comp_apply (f := f.toLinearMap ⊗ₘ f.toLinearMap), hf]
        rfl
    _ = algebraMap k H (counit (R := k) (f c)) := h2
    _ = algebraMap k H (counit (R := k) c) := congr(algebraMap k H $h3)

/-- Any bialgebra map between Hopf algebras commutes with the antipode. -/
lemma bialgHom_map_antipode {A B : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] (ψ : A →ₐc[k] B) (a : A) :
    ψ (HopfAlgebra.antipode k a) = HopfAlgebra.antipode k (ψ a) := by
  have h1 : toConv (ψ.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv ψ.toLinearMap = 1 := by
    have h := congr(ψ.toAlgHom.convPostcomp (C := A)
      $(LinearMap.antipode_mul_id (R := k) (C := A)))
    rw [map_mul, map_one] at h
    exact h
  have h2 : toConv ψ.toLinearMap * toConv (HopfAlgebra.antipode k ∘ₗ ψ.toLinearMap) = 1 :=
    toConv_mul_antipode (H := B) ψ.toCoalgHom
  have heq := left_inv_eq_right_inv h1 h2
  exact congr(($(heq)).ofConv a)

variable [IsCocomm k C] [IsCocomm k H]

/-- **Hopf-level universal property of `UnitsHopf k C`:** every coalgebra map `f : C →ₗc[k] H`
into a commutative cocommutative Hopf algebra `H` lifts to a bialgebra (hence Hopf algebra) map
`UnitsHopf k C →ₐc[k] H`. -/
noncomputable def bialgLift (f : C →ₗc[k] H) : UnitsHopf k C →ₐc[k] H :=
  let φ : UnitsHopf k C →ₐ[k] H :=
    lift (toConv f.toLinearMap) (toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap))
      (toConv_mul_antipode f) (antipode_mul_toConv f)
  { φ.toLinearMap with
    map_one' := φ.map_one
    map_mul' := φ.map_mul
    counit_comp := by
      have h : (Bialgebra.counitAlgHom k H).comp φ = counitAlg k C := by
        refine algHom_ext (R := k) ?_ ?_
        · rw [convPostcomp_comp_apply, lift_gen, counitAlg_gen]
          ext c
          exact congr($(f.counit_comp) c)
        · rw [convPostcomp_comp_apply, lift_genInv, counitAlg_genInv]
          ext c
          exact (HopfAlgebra.counit_antipode (R := k) (f c)).trans (congr($(f.counit_comp) c))
      exact LinearMap.ext fun x => congr($h x)
    map_comp_comul := by
      have h : (Algebra.TensorProduct.map φ φ).comp (comulAlg k C) =
          (Bialgebra.comulAlgHom k H).comp φ := by
        refine algHom_ext (R := H ⊗[k] H) ?_ ?_
        · rw [convPostcomp_comp_apply, comulAlg_gen, map_mul, map_convPostcomp_includeLeft,
            map_convPostcomp_includeRight, lift_gen, inl_mul_inr_eq, convPostcomp_comp_apply,
            lift_gen]
          ext c
          exact congr($(f.map_comp_comul) c)
        · rw [convPostcomp_comp_apply, comulAlg_genInv, map_mul, map_convPostcomp_includeRight,
            map_convPostcomp_includeLeft, lift_genInv, mul_comm, inl_mul_inr_eq,
            convPostcomp_comp_apply, lift_genInv]
          ext c
          -- Both sides equal `(S ⊗ S) ∘ (f ⊗ f) ∘ Δ_C = Δ_H ∘ S ∘ f` since `H` is cocommutative.
          calc ((HopfAlgebra.antipode k ∘ₗ f.toLinearMap) ⊗ₘ
                  (HopfAlgebra.antipode k ∘ₗ f.toLinearMap)) (comul (R := k) c)
              = (HopfAlgebra.antipode k ⊗ₘ HopfAlgebra.antipode k)
                  ((f.toLinearMap ⊗ₘ f.toLinearMap) (comul (R := k) c)) := by
                rw [TensorProduct.map_comp, LinearMap.comp_apply]
            _ = (HopfAlgebra.antipode k ⊗ₘ HopfAlgebra.antipode k)
                  (comul (R := k) (f c)) := by
                rw [← LinearMap.comp_apply (f := f.toLinearMap ⊗ₘ f.toLinearMap),
                  congr($(f.map_comp_comul) c)]
                rfl
            _ = comul (R := k) (HopfAlgebra.antipode k (f c)) :=
                (congr($(HopfAlgebra.comul_comp_antipode_of_isCocomm
                  (k := k) (H := H)) (f c))).symm
      exact LinearMap.ext fun x => AlgHom.congr_fun h x }

/-- `bialgLift f` composed with `coalgHom k C` is `f`. -/
@[simp] lemma bialgLift_comp_coalgHom (f : C →ₗc[k] H) :
    (bialgLift f).toCoalgHom.comp (coalgHom k C) = f := by
  ext c
  exact congr(($(lift_gen (toConv f.toLinearMap)
    (toConv (HopfAlgebra.antipode k ∘ₗ f.toLinearMap))
    (toConv_mul_antipode f) (antipode_mul_toConv f))).ofConv c)

/-- **Bijection between Hopf algebra maps `UnitsHopf k C →ₐc[k] H` and coalgebra maps
`C →ₗc[k] H`** for cocommutative `C` and bicommutative `H`. -/
noncomputable def bialgHomEquiv : (UnitsHopf k C →ₐc[k] H) ≃ (C →ₗc[k] H) where
  toFun ψ := ψ.toCoalgHom.comp (coalgHom k C)
  invFun f := bialgLift f
  right_inv f := bialgLift_comp_coalgHom f
  left_inv ψ := by
    apply BialgHom.coe_toAlgHom_injective
    have hlift : (bialgLift (ψ.toCoalgHom.comp (coalgHom k C))).toAlgHom =
        lift (toConv (ψ.toCoalgHom.comp (coalgHom k C)).toLinearMap)
          (toConv (HopfAlgebra.antipode k ∘ₗ (ψ.toCoalgHom.comp (coalgHom k C)).toLinearMap))
          (toConv_mul_antipode _) (antipode_mul_toConv _) :=
      AlgHom.ext fun _ => rfl
    rw [hlift]
    refine algHom_ext (R := H) ?_ ?_
    · exact lift_gen _ _ _ _
    · rw [lift_genInv]
      have hL : ψ.toAlgHom.convPostcomp (genInv k C) * ψ.toAlgHom.convPostcomp (gen k C) = 1 := by
        rw [← map_mul, genInv_mul_gen, map_one]
      have hR : ψ.toAlgHom.convPostcomp (gen k C) *
          toConv (HopfAlgebra.antipode k ∘ₗ (ψ.toCoalgHom.comp (coalgHom k C)).toLinearMap) = 1 :=
        toConv_mul_antipode (ψ.toCoalgHom.comp (coalgHom k C))
      exact (left_inv_eq_right_inv hL hR).symm

end UniversalProperty

end Coalgebra.UnitsHopf

/-! ## Part 2: `UnitsHopf k C ≅ F C` over a commutative ring and strong monoidality -/

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory
open UlmerBialgebras UlmerBialgebras.Paper UlmerBialgebras.Paper.MSLanguage

section UnitsHopfFree

variable (k : Type u) [CommRing k]

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

/-- The underlying cocommutative coalgebra functor from bicommutative `k`-Hopf algebras: the
right adjoint of `commCocommHopfFreeAdjunction` at `A = ModuleCat k`. -/
noncomputable abbrev commCocommHopfForget :
    GrpHopf.CommCocommHopf (ModuleCat.{u} k) ⥤ CommComon (ModuleCat.{u} k) :=
  GrpHopf.commCocommHopfToCommGrp (ModuleCat.{u} k) ⋙ CommGrp.forget (CommComon (ModuleCat.{u} k))

/-- For a cocommutative `k`-coalgebra `X : CommComon (ModuleCat.{u} k)`, the bicommutative Hopf
algebra `UnitsHopf k X` as an object of `GrpHopf.CommCocommHopf (ModuleCat.{u} k)`. -/
noncomputable def unitsHopfObj (X : CommComon (ModuleCat.{u} k)) :
    GrpHopf.CommCocommHopf (ModuleCat.{u} k) :=
  letI := CoalgCat.ofComonObjCoalgebraStruct X.X
  letI : Coalgebra.IsCocomm k (CoalgCat.ofComonObj X.X) :=
    have : IsCommComonObj (ModuleCat.of k (CoalgCat.ofComonObj X.X)) := X.comm
    CoalgCat.isCocomm_of_isCommComonObj (CoalgCat.ofComonObj X.X)
  let H : HopfAlgCat.{u} k := HopfAlgCat.of k (Coalgebra.UnitsHopf k (CoalgCat.ofComonObj X.X))
  have hcomm : IsCommMonObj ((HopfAlgCat.toHopf k).obj H).X := ⟨by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    exact mul_comm (G := Coalgebra.UnitsHopf k (CoalgCat.ofComonObj X.X)) y x⟩
  ⟨(HopfAlgCat.toHopf k).obj H, ⟨hcomm, HopfAlgCat.instCommComonObj H⟩⟩

section UniversalIso

attribute [local instance] ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing
  ModuleCat.MonModuleEquivalenceAlgebra.Algebra_of_Mon_
  CoalgCat.ofComonObjCoalgebraStruct

/-- A commutative monoid object in `ModuleCat k` carries a `CommRing` structure extending
`MonObj.toRing`. -/
@[instance_reducible]
noncomputable def commRingOfIsCommMonObj (M : ModuleCat.{u} k) [MonObj M]
    [IsCommMonObj M] : CommRing M :=
  { ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing M with
    mul_comm := fun x y => by
      have h := ModuleCat.hom_ext_iff.mp (IsCommMonObj.mul_comm M)
      exact congr($h (y ⊗ₜ x)) }

/-- A morphism `unitsHopfObj k X ⟶ H` in `GrpHopf.CommCocommHopf (ModuleCat.{u} k)` corresponds
to a `BialgHom` from `UnitsHopf k X` to `H.obj.X`. -/
noncomputable def hopfHomEquivBialgHom (X : CommComon (ModuleCat.{u} k))
    (H : GrpHopf.CommCocommHopf (ModuleCat.{u} k)) :
    letI : HopfAlgebra k H.obj.X := Hopf.instHopfAlgebra H.obj
    (unitsHopfObj k X ⟶ H) ≃
      (Coalgebra.UnitsHopf k (CoalgCat.ofComonObj X.X) →ₐc[k] H.obj.X) := by
  letI : HopfAlgebra k H.obj.X := Hopf.instHopfAlgebra H.obj
  letI : Coalgebra.IsCocomm k (CoalgCat.ofComonObj X.X) :=
    have : IsCommComonObj (ModuleCat.of k (CoalgCat.ofComonObj X.X)) := X.comm
    CoalgCat.isCocomm_of_isCommComonObj (CoalgCat.ofComonObj X.X)
  refine
    { toFun := fun f =>
        { toLinearMap := f.hom.hom.hom.hom.hom
          map_one' := by
            have h := ModuleCat.hom_ext_iff.mp (IsMonHom.one_hom f.hom.hom.hom.hom)
            exact congr($h (1 : k))
          map_mul' := fun x y => by
            have h := ModuleCat.hom_ext_iff.mp (IsMonHom.mul_hom f.hom.hom.hom.hom)
            exact congr($h (x ⊗ₜ[k] y))
          counit_comp :=
            ModuleCat.hom_ext_iff.mp (congr(($(f.hom.hom.isComonHom_hom.hom_counit)).hom))
          map_comp_comul :=
            (ModuleCat.hom_ext_iff.mp (congr(($(f.hom.hom.isComonHom_hom.hom_comul)).hom))).symm }
      invFun := fun φ =>
        let fM : (unitsHopfObj k X).obj.X ⟶ H.obj.X :=
          ModuleCat.ofHom (X := (unitsHopfObj k X).obj.X) (Y := H.obj.X) φ.toLinearMap
        let hMon : IsMonHom fM :=
          { one_hom := ModuleCat.hom_ext <| LinearMap.ext_ring φ.map_one
            mul_hom := ModuleCat.hom_ext <| TensorProduct.ext' fun x y => φ.map_mul x y }
        let fMon : (unitsHopfObj k X).obj.toBimon.X ⟶ H.obj.toBimon.X :=
          { hom := fM, isMonHom_hom := hMon }
        letI : ComonObj (unitsHopfObj k X).obj.toBimon.X := (unitsHopfObj k X).obj.toBimon.comon
        letI : ComonObj H.obj.toBimon.X := H.obj.toBimon.comon
        let hComon : IsComonHom fMon :=
          { hom_counit := Mon.Hom.ext <| ModuleCat.hom_ext φ.counit_comp
            hom_comul := Mon.Hom.ext <| ModuleCat.hom_ext φ.map_comp_comul.symm }
        let fBimon : (unitsHopfObj k X).obj.toBimon ⟶ H.obj.toBimon :=
          { hom := fMon, isComonHom_hom := hComon }
        ObjectProperty.homMk (InducedCategory.homMk fBimon)
      left_inv := fun f => by
        apply ObjectProperty.hom_ext
        apply InducedCategory.hom_ext
        apply Comon.Hom.ext
        apply Mon.Hom.ext
        apply ModuleCat.hom_ext
        ext x
        rfl
      right_inv := fun φ => by
        ext x
        rfl }

/-- A morphism `X ⟶ (commCocommHopfForget k).obj H` in `CommComon (ModuleCat.{u} k)` corresponds
to a `CoalgHom` from `X` to `H.obj.X`. -/
noncomputable def commComonHomEquivCoalgHom (X : CommComon (ModuleCat.{u} k))
    (H : GrpHopf.CommCocommHopf (ModuleCat.{u} k)) :
    (X ⟶ (commCocommHopfForget k).obj H) ≃ (CoalgCat.ofComonObj X.X →ₗc[k] H.obj.X) where
  toFun g :=
    { toLinearMap := g.hom.hom.hom
      counit_comp := ModuleCat.hom_ext_iff.mp (IsComonHom.hom_counit (f := g.hom.hom))
      map_comp_comul := (ModuleCat.hom_ext_iff.mp (IsComonHom.hom_comul (f := g.hom.hom))).symm }
  invFun ψ :=
    let gM : X.X ⟶ ((commCocommHopfForget k).obj H).X :=
      ModuleCat.ofHom ψ.toLinearMap
    haveI : IsComonHom gM :=
      { hom_counit := ModuleCat.hom_ext ψ.counit_comp
        hom_comul := ModuleCat.hom_ext ψ.map_comp_comul.symm }
    CommComon.homMk gM
  left_inv g := CommComon.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  right_inv ψ := by
    ext x
    rfl

/-- **Categorical universal property of `unitsHopfObj k X`**: morphisms out of `unitsHopfObj k X`
in `GrpHopf.CommCocommHopf (ModuleCat.{u} k)` are in bijection with cocommutative coalgebra
morphisms out of `X`. -/
noncomputable def unitsHopfHomEquiv (X : CommComon (ModuleCat.{u} k))
    (H : GrpHopf.CommCocommHopf (ModuleCat.{u} k)) :
    (unitsHopfObj k X ⟶ H) ≃ (X ⟶ (commCocommHopfForget k).obj H) :=
  letI : Coalgebra.IsCocomm k (CoalgCat.ofComonObj X.X) :=
    have : IsCommComonObj (ModuleCat.of k (CoalgCat.ofComonObj X.X)) := X.comm
    CoalgCat.isCocomm_of_isCommComonObj (CoalgCat.ofComonObj X.X)
  letI : IsCommMonObj H.obj.X := H.property.1
  letI : IsCommComonObj H.obj.X := H.property.2
  letI : CommRing H.obj.X := commRingOfIsCommMonObj k H.obj.X
  letI : HopfAlgebra k H.obj.X := Hopf.instHopfAlgebra H.obj
  haveI : @Coalgebra.IsCocomm k H.obj.X _ _ _ (Hopf.instHopfAlgebra H.obj).toCoalgebra :=
    ⟨ModuleCat.hom_ext_iff.mp (IsCommComonObj.comul_comm H.obj.X)⟩
  (hopfHomEquivBialgHom k X H).trans
    ((@Coalgebra.UnitsHopf.bialgHomEquiv k _ (CoalgCat.ofComonObj X.X) _ _ _ H.obj.X _
        (Hopf.instHopfAlgebra H.obj) _ ‹_›).trans
      (commComonHomEquivCoalgHom k X H).symm)

/-- Naturality of `unitsHopfHomEquiv` in the target bicommutative Hopf algebra `H`. -/
lemma unitsHopfHomEquiv_comp (X : CommComon (ModuleCat.{u} k))
    {H₁ H₂ : GrpHopf.CommCocommHopf (ModuleCat.{u} k)}
    (f : unitsHopfObj k X ⟶ H₁) (g : H₁ ⟶ H₂) :
    unitsHopfHomEquiv k X H₂ (f ≫ g) =
      unitsHopfHomEquiv k X H₁ f ≫ (commCocommHopfForget k).map g :=
  CommComon.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- **Canonical isomorphism `unitsHopfObj k X ≅ (commCocommHopfFreeFunctor (ModuleCat k)).obj X`**
over a commutative ring `k`: `Coalgebra.UnitsHopf k C` is canonically isomorphic to the free
bicommutative Hopf algebra on `X`, the general free Hopf monoid functor at `A = ModuleCat k`. -/
noncomputable def unitsHopfIsoFree (X : CommComon (ModuleCat.{u} k)) :
    unitsHopfObj k X ≅ (commCocommHopfFreeFunctor (ModuleCat.{u} k)).obj X :=
  let e (H : GrpHopf.CommCocommHopf (ModuleCat.{u} k)) :
      (unitsHopfObj k X ⟶ H) ≃ ((commCocommHopfFreeFunctor (ModuleCat.{u} k)).obj X ⟶ H) :=
    (unitsHopfHomEquiv k X H).trans
      ((commCocommHopfFreeAdjunction (ModuleCat.{u} k)).homEquiv X H).symm
  have hnat : ∀ {H₁ H₂ : GrpHopf.CommCocommHopf (ModuleCat.{u} k)}
      (f : unitsHopfObj k X ⟶ H₁) (g : H₁ ⟶ H₂),
      e H₂ (f ≫ g) = e H₁ f ≫ g := fun f g => by
    simp only [e, Equiv.trans_apply, unitsHopfHomEquiv_comp,
      Adjunction.homEquiv_naturality_right_symm]
  { hom := (e ((commCocommHopfFreeFunctor (ModuleCat.{u} k)).obj X)).symm (𝟙 _)
    inv := e (unitsHopfObj k X) (𝟙 _)
    hom_inv_id := (e (unitsHopfObj k X)).injective (by
      rw [hnat, Equiv.apply_symm_apply, Category.id_comp])
    inv_hom_id := by
      rw [← hnat, Category.id_comp, Equiv.apply_symm_apply] }

/-- **Strong monoidality of `UnitsHopf` (tensor product)**: for cocommutative `k`-coalgebras
`X, Y`, `UnitsHopf k (X ⊗ Y) ≅ UnitsHopf k X ⊠ UnitsHopf k Y` in
`GrpHopf.CommCocommHopf (ModuleCat.{u} k)`. -/
noncomputable def unitsHopfTensorIso (X Y : CommComon (ModuleCat.{u} k)) :
    letI := commCocommHopfMonoidalCategory (ModuleCat.{u} k)
    unitsHopfObj k (X ⊗ Y) ≅ unitsHopfObj k X ⊗ unitsHopfObj k Y :=
  letI := commCocommHopfMonoidalCategory (ModuleCat.{u} k)
  letI := commCocommHopfSymmetricCategory (ModuleCat.{u} k)
  letI := commCocommHopfFreeBraided (ModuleCat.{u} k)
  unitsHopfIsoFree k (X ⊗ Y) ≪≫
    (Functor.Monoidal.μIso (commCocommHopfFreeFunctor (ModuleCat.{u} k)) X Y).symm ≪≫
    tensorIso (unitsHopfIsoFree k X).symm (unitsHopfIsoFree k Y).symm

/-- **Strong monoidality of `UnitsHopf` (monoidal unit)**: `UnitsHopf k (𝟙_) ≅ 𝟙_` in
`GrpHopf.CommCocommHopf (ModuleCat.{u} k)`. -/
noncomputable def unitsHopfUnitIso :
    letI := commCocommHopfMonoidalCategory (ModuleCat.{u} k)
    unitsHopfObj k (𝟙_ (CommComon (ModuleCat.{u} k))) ≅
      𝟙_ (GrpHopf.CommCocommHopf (ModuleCat.{u} k)) :=
  letI := commCocommHopfMonoidalCategory (ModuleCat.{u} k)
  letI := commCocommHopfSymmetricCategory (ModuleCat.{u} k)
  letI := commCocommHopfFreeBraided (ModuleCat.{u} k)
  unitsHopfIsoFree k (𝟙_ (CommComon (ModuleCat.{u} k))) ≪≫
    (Functor.Monoidal.εIso (commCocommHopfFreeFunctor (ModuleCat.{u} k))).symm

end UniversalIso

end UnitsHopfFree

end UlmerBialgebras.Paper.UniversalAlgebra
