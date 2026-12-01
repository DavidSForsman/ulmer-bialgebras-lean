module

public import Foundations.RingTheory.AmitsurEqualizer
public import Hopf.Basic.HopfQuotAugHopf
public import Hopf.Basic.HopfTensorQuotEquiv
public import Hopf.Basic.SubHopfAlgebra
public import Hopf.Commutative.AugSpanUnconditional
public import Hopf.Commutative.FaithfulFlatnessUnconditional

/-!
# Takeuchi's correspondence

Let `H` be a commutative Hopf algebra over a field `k`. Takeuchi's Theorem 4.3 [Takeuchi1972] says
that `K ↦ K⁺H` is a bijection from the sub-Hopf algebras of `H` onto its normal Hopf ideals, with
inverse `I ↦ K(I) = {x | Δ x - x ⊗ 1 ∈ H ⊗ I}`. Both maps preserve inclusions, so the bijection is
an order isomorphism.

`Hopf/Commutative/AugSpanUnconditional.lean` proves the surjectivity half, `I = K(I)⁺H`
(`HopfAlgebra.Commutative.normalHopfIdealEqAugSpan_holds`). This file proves the rest:

* `K⁺H` is a normal Hopf ideal. For `x ∈ K⁺` the terms of `ad x = ∑ x₍₁₎ S(x₍₃₎) ⊗ x₍₂₎` lie in
  `K`, and `x₍₂₎ ≡ ε(x₍₂₎)` modulo `K⁺H`, so `ad x ≡ ∑ x₍₁₎ S(x₍₂₎) ⊗ 1 = ε(x) ⊗ 1 = 0`. Since `ad`
  is multiplicative, the same holds on all of `K⁺H`.
* `K(K⁺H) = K`. The Galois map `H ⊗_K H → H ⊗ H/K⁺H`, `a ⊗ b ↦ ∑ a b₍₁₎ ⊗ b₍₂₎`, is injective
  (Waterhouse's isomorphism, `HopfAlgebra.galoisInvTensor_galoisTensor`). It sends `1 ⊗ x` to
  `(id ⊗ π) (Δ x)` and `x ⊗ 1` to `x ⊗ 1`, so `x ∈ K(K⁺H)` gives `1 ⊗ x = x ⊗ 1` in `H ⊗_K H`.
  Since `H` is faithfully flat over `K` (Takeuchi's Theorem 3.1), descent gives `x ∈ K`.

## Main results

* `HopfAlgebra.Commutative.isNormalHopfIdeal_augIdeal`: `K⁺H` is a normal Hopf ideal.
* `HopfAlgebra.Commutative.coinvOfIdeal_augIdeal`: `K(K⁺H) = K`.
* `HopfAlgebra.Commutative.mem_coinvOfIdeal_iff`: Takeuchi's description of `K(I)`,
  `x ∈ K(I) ↔ Δ x - x ⊗ 1 ∈ H ⊗ I`.
* `HopfAlgebra.Commutative.augIdealOrderIso`: Takeuchi's correspondence, as an order isomorphism
  between the sub-Hopf algebras and the normal Hopf ideals.

## References

* [M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*][Takeuchi1972],
  Theorems 3.1 and 4.3
* [W. C. Waterhouse, *Introduction to Affine Group Schemes*]
  [waterhouseIntroductionAffineGroup1979], Section 14.2
-/

@[expose] public section

universe u

open TensorProduct Coalgebra

namespace HopfAlgebra.Commutative

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-! ### `K(I)` as Takeuchi defines it -/

/-- `x ∈ K(I)` iff `(id ⊗ π) (Δ x) = x ⊗ 1`, with `π : H → H/I`: the library's definition. -/
lemma mem_coinvOfIdeal {I : Ideal H} {x : H} :
    x ∈ coinvOfIdeal (k := k) I ↔ lTensorQuot I (comul (R := k) x) = x ⊗ₜ[k] 1 := Iff.rfl

/-- **Takeuchi's description of `K(I)`**: `x ∈ K(I)` iff `Δ x - x ⊗ 1 ∈ H ⊗ I`, where `H ⊗ I` is
the image of `H ⊗ I → H ⊗ H`. The library defines `K(I)` by `(id ⊗ π) (Δ x) = x ⊗ 1`, with
`π : H → H/I`; the two agree by the right exactness of `H ⊗ -`. -/
theorem mem_coinvOfIdeal_iff {I : Ideal H} {x : H} :
    x ∈ coinvOfIdeal (k := k) I ↔
      comul (R := k) x - x ⊗ₜ[k] (1 : H) ∈
        LinearMap.range (LinearMap.lTensor H (I.restrictScalars k).subtype) := by
  set e := Submodule.Quotient.restrictScalarsEquiv k I
  have hq : ∀ z : H ⊗[k] H, lTensorQuot I z =
      LinearMap.lTensor H e.toLinearMap (LinearMap.lTensor H (I.restrictScalars k).mkQ z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add u v hu hv => rw [map_add, hu, hv, map_add, map_add]
  have hinj : Function.Injective (LinearMap.lTensor H e.toLinearMap) :=
    (LinearEquiv.lTensor H e).injective
  rw [mem_coinvOfIdeal, ← lTensor_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero, hq,
    ← hinj.eq_iff]
  rfl

/-- `K(I)` grows with `I`. -/
lemma coinvOfIdeal_mono {I J : Ideal H} (h : I ≤ J) :
    coinvOfIdeal (k := k) I ≤ coinvOfIdeal (k := k) J := by
  intro x hx
  rw [mem_coinvOfIdeal_iff] at hx ⊢
  exact TensorProduct.range_map_mono le_rfl (by simpa using h) hx

section SubHopf

variable (K : Subalgebra k H)

/-- Modulo `K⁺H`, an element `y ∈ K` is its counit. -/
lemma mk_augIdeal_of_mem {y : H} (hy : y ∈ K) :
    Ideal.Quotient.mk (augIdeal K) y =
      algebraMap k (H ⧸ augIdeal K) (Coalgebra.counit (R := k) y) := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  refine Ideal.subset_span ⟨K.sub_mem hy (K.algebraMap_mem _), ?_⟩
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one, smul_eq_mul,
    mul_one, sub_self]

/-- `(id ⊗ π) (a ⊗ y) = ε(y) a ⊗ 1` for `y ∈ K`, where `π : H → H/K⁺H`. -/
private lemma lTensorQuot_tmul_of_mem (a : H) {y : H} (hy : y ∈ K) :
    lTensorQuot (augIdeal K) (a ⊗ₜ[k] y) =
      (Coalgebra.counit (R := k) y • a) ⊗ₜ[k] (1 : H ⧸ augIdeal K) := by
  rw [lTensorQuot, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    Ideal.Quotient.mkₐ_eq_mk, mk_augIdeal_of_mem K hy, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']

variable [IsSubHopfAlgebra k K]

/-- A Sweedler representation of `x ∈ K` whose terms lie in `K`: the image in `H` of a
representation of `x` in the Hopf algebra `↥K`. -/
private noncomputable def reprIn (x : ↥K) : Coalgebra.Repr k (x : H) (↥K × ↥K) where
  index := (ℛ k x).index
  left i := ((ℛ k x).left i : H)
  right i := ((ℛ k x).right i : H)
  eq := by
    rw [← mapVal2_comul x, ← (ℛ k x).eq, map_sum]
    rfl

private lemma reprIn_left_mem (x : ↥K) (i : ↥K × ↥K) : (reprIn K x).left i ∈ K :=
  ((ℛ k x).left i).2

private lemma reprIn_right_mem (x : ↥K) (i : ↥K × ↥K) : (reprIn K x).right i ∈ K :=
  ((ℛ k x).right i).2

/-- **`K⁺H` is a Hopf ideal.** -/
theorem isHopfIdeal_augIdeal : IsHopfIdeal k (augIdeal K) := by
  rw [← augIdealB_eq_augIdeal K]
  exact isHopfIdeal_augIdealB (subInclusion (K := K)) fun _ => rfl

/-- **`K⁺H` is a normal Hopf ideal**: `∑ x₍₁₎ S(x₍₃₎) ⊗ x₍₂₎ ∈ H ⊗ K⁺H` for `x ∈ K⁺H`. -/
theorem isNormalHopfIdeal_augIdeal : IsNormalHopfIdeal k (augIdeal K) where
  toIsHopfIdeal := isHopfIdeal_augIdeal K
  ad_mem x hx := by
    suffices h : augSet K ⊆
        (RingHom.ker ((lTensorQuot (augIdeal K)).comp (adAlgHom k H)) : Set H) from
      Ideal.span_le.2 h hx
    rintro y ⟨hyK, hy0⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply]
    set r : Coalgebra.Repr k y (↥K × ↥K) := reprIn K ⟨y, hyK⟩
    set r2 : ∀ i, Coalgebra.Repr k (r.right i) (↥K × ↥K) := fun i =>
      reprIn K ((ℛ k (⟨y, hyK⟩ : ↥K)).right i)
    have hj : ∀ i, lTensorQuot (augIdeal K) (∑ j ∈ (r2 i).index,
        (r.left i * antipode k ((r2 i).right j)) ⊗ₜ[k] (r2 i).left j) =
          (r.left i * antipode k (r.right i)) ⊗ₜ[k] (1 : H ⧸ augIdeal K) := by
      intro i
      rw [map_sum, Finset.sum_congr rfl fun j _ =>
        lTensorQuot_tmul_of_mem K _ (reprIn_left_mem K _ j), ← TensorProduct.sum_tmul]
      congr 1
      calc ∑ j ∈ (r2 i).index,
            Coalgebra.counit (R := k) ((r2 i).left j) • (r.left i * antipode k ((r2 i).right j))
          = r.left i * antipode k
              (∑ j ∈ (r2 i).index, Coalgebra.counit (R := k) ((r2 i).left j) • (r2 i).right j) := by
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [map_smul, mul_smul_comm]
        _ = r.left i * antipode k (r.right i) := by rw [Coalgebra.sum_counit_smul]
    rw [adAlgHom_apply y r r2, map_sum, Finset.sum_congr rfl fun i _ => hj i,
      ← TensorProduct.sum_tmul, HopfAlgebra.sum_mul_antipode_eq_smul r, hy0, zero_smul,
      TensorProduct.zero_tmul]

/-- `K ≤ K(K⁺H)`. -/
theorem le_coinvOfIdeal_augIdeal : K ≤ coinvOfIdeal (k := k) (augIdeal K) := by
  intro y hy
  rw [mem_coinvOfIdeal]
  set r : Coalgebra.Repr k y (↥K × ↥K) := reprIn K ⟨y, hy⟩
  rw [← r.eq, map_sum, Finset.sum_congr rfl fun i _ =>
    lTensorQuot_tmul_of_mem K _ (reprIn_right_mem K _ i), ← TensorProduct.sum_tmul,
    Coalgebra.sum_smul_counit r]

/-- `K(K⁺H) ≤ K`, by faithfully flat descent along `K → H`. -/
theorem coinvOfIdeal_augIdeal_le : coinvOfIdeal (k := k) (augIdeal K) ≤ K := by
  intro x hx
  rw [mem_coinvOfIdeal, ← augIdealB_eq_augIdeal] at hx
  have : Module.FaithfullyFlat (↥K) H := faithfullyFlat_subHopfAlgebra k H K inferInstance
  have halg : ∀ a : ↥K, algebraMap (↥K) H a = subInclusion (K := K) a := fun _ => rfl
  have hL : galoisQuot k (↥K) H ((1 : H) ⊗ₜ[k] x) =
      lTensorQuot (HopfAlgebra.augIdealB k (↥K) H) (comul (R := k) x) := by
    rw [galoisQuot_tmul 1 x (ℛ k x), ← (ℛ k x).eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [one_mul]; rfl
  have hR : galoisQuot k (↥K) H (x ⊗ₜ[k] (1 : H)) = x ⊗ₜ[k] 1 := by
    rw [galoisQuot_tmul x 1 (oneRepr (k := k) (K := H))]
    simp [oneRepr]
  have h : (1 : H) ⊗ₜ[↥K] x = x ⊗ₜ[↥K] (1 : H) := by
    apply Function.LeftInverse.injective (galoisInvTensor_galoisTensor (subInclusion (K := K)) halg)
    rw [galoisTensor_tmul, galoisTensor_tmul, hL, hx, hR]
  obtain ⟨a, ha⟩ := Algebra.TensorProduct.mem_range_of_tmul_eq x h.symm
  rw [← ha]
  exact a.2

/-- **`K(K⁺H) = K`**: the injectivity half of Takeuchi's Theorem 4.3. -/
theorem coinvOfIdeal_augIdeal : coinvOfIdeal (k := k) (augIdeal K) = K :=
  le_antisymm (coinvOfIdeal_augIdeal_le K) (le_coinvOfIdeal_augIdeal K)

end SubHopf

/-- **Takeuchi's correspondence** (Theorem 4.3 of [Takeuchi1972]): for a commutative Hopf algebra
`H` over a field, `K ↦ K⁺H` is an order isomorphism from the sub-Hopf algebras of `H` onto its
normal Hopf ideals, with inverse `I ↦ K(I)`. -/
noncomputable def augIdealOrderIso :
    {K : Subalgebra k H // IsSubHopfAlgebra k K} ≃o {I : Ideal H // IsNormalHopfIdeal k I} :=
  Equiv.toOrderIso
    { toFun K := ⟨augIdeal K.1, haveI := K.2; isNormalHopfIdeal_augIdeal K.1⟩
      invFun I := ⟨coinvOfIdeal I.1, isSubHopfAlgebra_coinv I.1 I.2⟩
      left_inv K := Subtype.ext (haveI := K.2; coinvOfIdeal_augIdeal K.1)
      right_inv I := Subtype.ext (normalHopfIdealEqAugSpan_holds I.1 I.2).symm }
    (fun _ _ h => Ideal.span_mono fun _ hx => ⟨h hx.1, hx.2⟩)
    (fun _ _ h => coinvOfIdeal_mono h)

/-- `augIdealOrderIso K = K⁺H`. -/
@[simp] lemma coe_augIdealOrderIso_apply (K : {K : Subalgebra k H // IsSubHopfAlgebra k K}) :
    (augIdealOrderIso K : Ideal H) = augIdeal K.1 := rfl

/-- `augIdealOrderIso.symm I = K(I)`. -/
@[simp] lemma coe_augIdealOrderIso_symm_apply (I : {I : Ideal H // IsNormalHopfIdeal k I}) :
    (augIdealOrderIso.symm I : Subalgebra k H) = coinvOfIdeal I.1 := rfl

end HopfAlgebra.Commutative
