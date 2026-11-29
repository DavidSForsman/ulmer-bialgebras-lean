module

public import UlmerBialgebras.Proofs.Sec6.SubgroupCorrespondenceCategorical
public import Hopf.Cocommutative.BiIdealDictionary
public import InternalGroups.GrpObjSubgroupCorrespondenceBiIdeal

/-!
# Newman's bi-ideal correspondence for `Comon_k^coc`

Let `k` be a field and `H` a group object of `Comon_k^coc = CommComon (ModuleCat k)`, a
cocommutative Hopf algebra.  This file compares Newman's categorical bi-ideal map
(`InternalGroups.biIdealMap`, `InternalGroups/GrpObjSubgroupCorrespondenceBiIdeal.lean`) with
Newman's algebraic correspondence `τ : K ↦ H K⁺`
(`HopfAlgebra.Cocommutative.Correspondence.tauEquiv`).

* Subgroup objects are ordered by their images in `H` (`InternalGroups.SubGrp.le_iff_range_le`).
* The kernel of the coset quotient `H ⟶ H/s` is `H K⁺`, where `K` is the image of `s`
  (`InternalGroups.SubGrp.ker_quotLinearMap`).
* The bi-ideal of `s` is `H K⁺` (`InternalGroups.SubGrp.biIdeal_toLeftBiIdeal`), so the
  bi-ideal map is conjugate to `τ`, and bijective once every sub-Hopf algebra is the image of a
  subgroup object (`InternalGroups.biIdealMap_bijective_of_surjective`).
* Every sub-Hopf algebra is the image of a subgroup object
  (`InternalGroups.SubGrp.toSubHopfAlg_surjective`): its subcoalgebra is an object of
  `Comon_k^coc`, closed under the operations of `H` on generalized elements.  Hence the bi-ideal
  map is bijective (`InternalGroups.biIdealMap_bijective_of_field`).

## Main results

* `InternalGroups.SubGrp.le_iff_range_le`: `s ≤ t` iff the image of `s` lies in that of `t`;
* `InternalGroups.SubGrp.ker_quotLinearMap`: the kernel of the coset quotient is `H K⁺`;
* `InternalGroups.biIdealMap_bijective_of_surjective`: the bi-ideal map is bijective if every
  sub-Hopf algebra is the image of a subgroup object;
* `InternalGroups.biIdealMap_bijective_of_field`: the bi-ideal map is bijective.

## References

* [K. Newman, *A correspondence between bi-ideals and sub-Hopf algebras*][Newman1975]
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj ComonObj

attribute [local implicit_reducible] CategoryTheory.Mod.regular

namespace InternalGroups

open HopfAlgebra.Cocommutative.GrpDict UlmerBialgebras.GrpHopf UlmerBialgebras
open _root_.HopfAlgebra.Cocommutative (tau SubHopfAlg tauMap tauMap_carrier
  LeftBiIdeal Correspondence.tauEquiv)

variable {k : Type u} [Field k] {H : Grp (CategoryTheory.CommComon (ModuleCat.{u} k))}

/-- **Subgroup objects are ordered by their images.** -/
theorem SubGrp.le_iff_range_le (s t : SubGrp H.X) :
    s ≤ t ↔ LinearMap.range (SubGrp.inclLinearMap (H := H) s) ≤
      LinearMap.range (SubGrp.inclLinearMap (H := H) t) := by
  constructor
  · rintro ⟨f, hf⟩ _ ⟨x, rfl⟩
    exact ⟨f.hom.hom.hom x, congr(($hf).hom.hom.hom x)⟩
  · intro h
    obtain ⟨f, hf⟩ := SubGrp.mem_of_range_le (H := H) t s.i h
    exact ⟨f, hf⟩

/-- The underlying linear map of the coset quotient `H ⟶ H/s`. -/
noncomputable abbrev SubGrp.quotLinearMap (s : SubGrp H.X) :
    (H.X.X : ModuleCat.{u} k) →ₗ[k] (s.quot.V.X.X : ModuleCat.{u} k) :=
  modLinearMap s.quot.p

/-- `s.quotLinearMap` is the underlying linear map of the coset quotient's map of modules. -/
lemma SubGrp.modHomA_quot_p_hom (s : SubGrp H.X) :
    (modHomA s.quot.p).hom = s.quotLinearMap := rfl

/-- **The kernel of the coset quotient `H ⟶ H/s` is `H K⁺`**, where `K` is the image of `s`. -/
theorem SubGrp.ker_quotLinearMap (s : SubGrp H.X) :
    LinearMap.ker s.quotLinearMap =
      tau (LinearMap.range (SubGrp.inclLinearMap (H := H) s)) :=
  le_antisymm (SubGrp.ker_quotπLinearMap_le_tau (H := H) s)
    (SubGrp.tau_le_ker_quotπLinearMap (H := H) s)

/-! ## The bi-ideal map is conjugate to `τ` -/

/-- The image of a subgroup object, a sub-Hopf algebra of `H`. -/
noncomputable def SubGrp.toSubHopfAlg (s : SubGrp H.X) :
    SubHopfAlg k (H.X.X : ModuleCat.{u} k) :=
  ⟨SubGrp.rangeSubalgebra (H := H) s, SubGrp.isSubHopf_rangeSubalgebra (H := H) s⟩

/-- The underlying subspace of the image of `s` is the range of its inclusion. -/
lemma SubGrp.toSubmodule_toSubHopfAlg (s : SubGrp H.X) :
    Subalgebra.toSubmodule s.toSubHopfAlg.carrier =
      LinearMap.range (SubGrp.inclLinearMap (H := H) s) :=
  SubGrp.toSubmodule_rangeSubalgebra (H := H) s

/-- **The bi-ideal of a subgroup object is `H K⁺`**, where `K` is its image. -/
theorem SubGrp.biIdeal_toLeftBiIdeal (s : SubGrp H.X) :
    s.biIdeal.toLeftBiIdeal = tauMap s.toSubHopfAlg := by
  apply LeftBiIdeal.ext
  change ModuleCat.subobjectModule _ (kernelSubobject (modHomA s.quot.p)) = _
  rw [subobjectModule_kernelSubobject, s.modHomA_quot_p_hom, s.ker_quotLinearMap, tauMap_carrier,
    s.toSubmodule_toSubHopfAlg]

/-- **Newman's bi-ideal map is bijective as soon as every sub-Hopf algebra is the image of a
subgroup object.**  It is injective because every subgroup object is the stabilizer of its quotient
(`InternalGroups.biIdealMap_injective_iff`, `InternalGroups.SubGrp.stab_quot_le_of_field`). It is
surjective because it is conjugate to Newman's algebraic correspondence `τ`
(`InternalGroups.SubGrp.biIdeal_toLeftBiIdeal`), which is bijective
(`HopfAlgebra.Cocommutative.Correspondence.tauEquiv`), and bi-ideals embed into left bi-ideals. -/
theorem biIdealMap_bijective_of_surjective
    (hC : Function.Surjective (SubGrp.toSubHopfAlg (H := H))) :
    Function.Bijective (biIdealMap H.X) := by
  have key : ∀ s : SubGrp H.X, (biIdealMap H.X (toAntisymmetrization (· ≤ ·) s)).toLeftBiIdeal =
      Correspondence.tauEquiv s.toSubHopfAlg :=
    fun s => s.biIdeal_toLeftBiIdeal
  refine ⟨biIdealMap_injective_iff.2 fun s => s.stab_quot_le_of_field, fun I => ?_⟩
  obtain ⟨s, hs⟩ := hC (Correspondence.tauEquiv.symm I.toLeftBiIdeal)
  refine ⟨toAntisymmetrization (· ≤ ·) s, BiIdeal.toLeftBiIdeal_injective ?_⟩
  rw [key, hs, Equiv.apply_symm_apply]

/-! ## Every sub-Hopf algebra is the image of a subgroup object -/

/-- **Every sub-Hopf algebra of `H` is the image of a subgroup object.** -/
theorem exists_subGrp_range_eq
    (K : SubHopfAlg k (H.X.X : ModuleCat.{u} k)) :
    ∃ S : SubGrp H.X,
      LinearMap.range (SubGrp.inclLinearMap (H := H) S) = Subalgebra.toSubmodule K.carrier := by
  -- `K` is the image of a subcoalgebra `n : N ⟶ H`; it is closed under the unit, the
  -- multiplication and the antipode, so `n` is a subgroup object (`hmem` factors through `n`)
  set E := Subalgebra.toSubmodule K.carrier
  obtain ⟨N, n, hn, hrange⟩ := exists_subcoalgebra_hom H.X E K.isSubHopf.comul_mem
  have hmem : ∀ {T : CategoryTheory.CommComon (ModuleCat.{u} k)} (x : T ⟶ H.X),
      (∀ t, x.hom.hom.hom t ∈ K.carrier) → ∃ z : T ⟶ N, z ≫ n = x := fun x hx =>
    exists_comp_eq_of_range_le n hn x (by rintro _ ⟨t, rfl⟩; rw [hrange]; exact hx t)
  have hv : ∀ a, n.hom.hom.hom a ∈ K.carrier := fun a => by
    have : n.hom.hom.hom a ∈ LinearMap.range n.hom.hom.hom := ⟨a, rfl⟩
    rwa [hrange] at this
  let nl : (N.X : ModuleCat.{u} k) →ₗ[k] (H.X.X : ModuleCat.{u} k) := n.hom.hom.hom
  have hw : ∀ w : TensorProduct k (N.X : ModuleCat.{u} k) (N.X : ModuleCat.{u} k),
      LinearMap.mul' k (H.X.X : ModuleCat.{u} k) (TensorProduct.map nl nl w) ∈ K.carrier :=
    fun w => by
      induction w using TensorProduct.inductionOn with
      | tmul a b =>
        rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
        exact K.carrier.mul_mem (hv a) (hv b)
      | add v w hv' hw' => rw [map_add, map_add]; exact add_mem hv' hw'
  have : Mono n := by
    have : Mono ((CommComon.forgetV (ModuleCat.{u} k)).map n) :=
      (ModuleCat.mono_iff_injective _).2 hn
    exact (CommComon.forgetV (ModuleCat.{u} k)).mono_of_mono_map this
  refine ⟨SubGrp.ofElements n (fun T => ?_) (fun {T} x y => ?_) (fun {T} x => ?_), hrange⟩
  · -- the unit
    refine hmem _ fun t => ?_
    rw [show (1 : T ⟶ H.X).hom.hom.hom t = (unitHom H).hom (ε[T.X].hom t) from
      congr(($(one_hom_eq H)).hom t), ← algebraMap_eq]
    exact K.carrier.algebraMap_mem _
  · -- products
    refine hmem _ fun t => ?_
    have h := congr(($(mul_hom_eq H (x ≫ n) (y ≫ n))).hom t)
    have h' : ((x ≫ n) * (y ≫ n)).hom.hom.hom t = LinearMap.mul' k (H.X.X : ModuleCat.{u} k)
        (TensorProduct.map nl nl
          (TensorProduct.map x.hom.hom.hom y.hom.hom.hom (Δ[T.X].hom t))) := by
      rw [mul'_eq]
      exact h.trans (congr((mulHom H).hom $(LinearMap.congr_fun
        (TensorProduct.map_comp nl nl x.hom.hom.hom y.hom.hom.hom) (Δ[T.X].hom t))))
    rw [h']
    exact hw _
  · -- the antipode
    refine hmem _ fun t => ?_
    exact K.isSubHopf.antipode_mem _ (hv (x.hom.hom.hom t))

/-- **Every sub-Hopf algebra of `H` is the image of a subgroup object.** -/
theorem SubGrp.toSubHopfAlg_surjective :
    Function.Surjective (SubGrp.toSubHopfAlg (H := H)) := fun K => by
  obtain ⟨S, hS⟩ := exists_subGrp_range_eq K
  refine ⟨S, SubHopfAlg.ext (Subalgebra.toSubmodule_injective ?_)⟩
  rw [SubGrp.toSubmodule_toSubHopfAlg]
  exact hS

/-- **Newman's bi-ideal correspondence holds for cocommutative Hopf algebras over a field**: the
bi-ideal map of every group object of `Comon_k^coc` is bijective. -/
theorem biIdealMap_bijective_of_field (h : CategoryTheory.CommComon (ModuleCat.{u} k))
    [GrpObj h] : Function.Bijective (biIdealMap h) :=
  biIdealMap_bijective_of_surjective (H := Grp.mk h) SubGrp.toSubHopfAlg_surjective

end InternalGroups
