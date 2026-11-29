module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The convolution calculus of `H → H ⊗ H`

The one copy of the convolution lemmas that both the commutative adjoint-coaction calculus
(`Hopf/Basic/HopfAdjointCoaction.lean`) and the anti-morphism of coalgebras of an arbitrary Hopf
algebra (`Hopf/Cocommutative/CoinvAntipode.lean`) use. Only `[Ring H]` is assumed.

## Main results

* `HopfAlgebra.comul_comp_antipode`: `Δ ∘ S = SR ⋆ SL` in the convolution monoid;
* `HopfAlgebra.comul_comp_antipode_eq`: `Δ ∘ S = τ ∘ (S ⊗ S) ∘ Δ`;
* `HopfAlgebra.comul_comp_antipode_of_isCocomm`: `Δ ∘ S = (S ⊗ S) ∘ Δ` for a cocommutative `H`.

## References

* [M. E. Sweedler, *Hopf algebras*][Sweedler], 4.0.1
-/

@[expose] public section

open TensorProduct Coalgebra HopfAlgebra WithConv LinearMap

namespace HopfAlgebra

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

variable (k H) in
/-- The element `L : x ↦ x ⊗ 1` of the convolution monoid `Hom(H, H ⊗ H)`. -/
noncomputable def convL : WithConv (H →ₗ[k] H ⊗[k] H) := toConv ((TensorProduct.mk k H H).flip 1)

variable (k H) in
/-- The element `R : x ↦ 1 ⊗ x` of the convolution monoid `Hom(H, H ⊗ H)`. -/
noncomputable def convR : WithConv (H →ₗ[k] H ⊗[k] H) := toConv (TensorProduct.mk k H H 1)

variable (k H) in
/-- The element `SL : x ↦ S x ⊗ 1` of the convolution monoid `Hom(H, H ⊗ H)`. -/
noncomputable def convSL : WithConv (H →ₗ[k] H ⊗[k] H) :=
  toConv (((TensorProduct.mk k H H).flip 1) ∘ₗ (antipode k : H →ₗ[k] H))

variable (k H) in
/-- The element `SR : x ↦ 1 ⊗ S x` of the convolution monoid `Hom(H, H ⊗ H)`. -/
noncomputable def convSR : WithConv (H →ₗ[k] H ⊗[k] H) :=
  toConv ((TensorProduct.mk k H H 1) ∘ₗ (antipode k : H →ₗ[k] H))

/-- `convL x = x ⊗ 1`. -/
@[simp] lemma convL_apply (x : H) : (convL k H).ofConv x = x ⊗ₜ[k] 1 := rfl

/-- `convR x = 1 ⊗ x`. -/
@[simp] lemma convR_apply (x : H) : (convR k H).ofConv x = 1 ⊗ₜ[k] x := rfl

/-- `convSL x = S x ⊗ 1`. -/
@[simp] lemma convSL_apply (x : H) : (convSL k H).ofConv x = antipode k x ⊗ₜ[k] 1 := rfl

/-- `convSR x = 1 ⊗ S x`. -/
@[simp] lemma convSR_apply (x : H) : (convSR k H).ofConv x = 1 ⊗ₜ[k] antipode k x := rfl

/-- Convolution products are computed on a Sweedler representation. -/
lemma conv_apply (f g : WithConv (H →ₗ[k] H ⊗[k] H)) (x : H) {ι : Type*}
    (r : Coalgebra.Repr k x ι) :
    (f * g).ofConv x = ∑ i ∈ r.index, f.ofConv (r.left i) * g.ofConv (r.right i) :=
  r.convMul_apply f g

/-- `L ⋆ R = Δ`. -/
lemma convL_convMul_convR : convL k H * convR k H = toConv (comul (R := k) (A := H)) := by
  ext x
  rw [conv_apply _ _ x (ℛ k x)]
  simp only [convL_apply, convR_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [(ℛ k x).eq]

/-- `R ⋆ L = τ ∘ Δ`, where `τ` is the flip. -/
lemma convR_convMul_convL :
    convR k H * convL k H =
      toConv ((TensorProduct.comm k H H).toLinearMap ∘ₗ (comul (R := k) (A := H))) := by
  apply toConv_injective
  ext x
  rw [conv_apply _ _ x (ℛ k x)]
  simp only [convL_apply, convR_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    LinearMap.coe_comp, Function.comp_apply]
  rw [← (ℛ k x).eq]
  simp

/-- `SL ⋆ L = 1`. -/
lemma convSL_convMul_convL : convSL k H * convL k H = 1 := by
  ext x
  rw [conv_apply _ _ x (ℛ k x)]
  simp only [convSL_apply, convL_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [← TensorProduct.sum_tmul, HopfAlgebra.sum_antipode_mul_eq_smul (ℛ k x)]
  simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]

/-- `L ⋆ SL = 1`. -/
lemma convL_convMul_convSL : convL k H * convSL k H = 1 := by
  apply toConv_injective
  ext x
  rw [conv_apply _ _ x (ℛ k x)]
  simp only [convSL_apply, convL_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [← TensorProduct.sum_tmul, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ k x)]
  simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]

/-- `SR ⋆ R = 1`. -/
lemma convSR_convMul_convR : convSR k H * convR k H = 1 := by
  ext x
  rw [conv_apply _ _ x (ℛ k x)]
  simp only [convSR_apply, convR_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [← TensorProduct.tmul_sum, HopfAlgebra.sum_antipode_mul_eq_smul (ℛ k x)]
  simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]

/-- `Δ ⋆ (Δ ∘ S) = 1`: the comultiplication and its composite with the antipode are convolution
inverse to each other. -/
lemma comul_convMul_comul_antipode :
    toConv (comul (R := k) (A := H)) *
      toConv ((comul (R := k) (A := H)) ∘ₗ (antipode k : H →ₗ[k] H)) = 1 := by
  ext x
  rw [conv_apply _ _ x (ℛ k x)]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [Finset.sum_congr rfl (fun i _ =>
    (Bialgebra.comul_mul (R := k) ((ℛ k x).left i) (antipode k ((ℛ k x).right i))).symm),
    ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ k x)]
  simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]

/-- **The antipode of an arbitrary Hopf algebra is an anti-morphism of coalgebras**, in
convolution form: `Δ ∘ S = SR ⋆ SL`, that is `Δ (S x) = ∑ S(x₍₂₎) ⊗ S(x₍₁₎)`. -/
theorem comul_comp_antipode :
    toConv ((comul (R := k) (A := H)) ∘ₗ (antipode k : H →ₗ[k] H)) = convSR k H * convSL k H := by
  refine (left_inv_eq_right_inv (a := toConv (comul (R := k) (A := H)))
    (b := convSR k H * convSL k H) ?_ comul_convMul_comul_antipode).symm
  calc convSR k H * convSL k H * toConv (comul (R := k) (A := H))
      = convSR k H * convSL k H * (convL k H * convR k H) := by rw [convL_convMul_convR]
    _ = convSR k H * ((convSL k H * convL k H) * convR k H) := by simp only [mul_assoc]
    _ = 1 := by rw [convSL_convMul_convL, one_mul, convSR_convMul_convR]

/-- The convolution form under its historical name. -/
alias comul_comp_antipode_conv := comul_comp_antipode

/-- The Sweedler form of anti-comultiplicativity of the antipode. -/
theorem comul_antipode_apply (x : H) {ι : Type*} (r : Coalgebra.Repr k x ι) :
    comul (R := k) (antipode k x) =
      ∑ i ∈ r.index, antipode k (r.right i) ⊗ₜ[k] antipode k (r.left i) := by
  have antiComul := comul_comp_antipode (k := k) (H := H)
  apply_fun (fun t => t.ofConv x) at antiComul
  simp only [LinearMap.comp_apply] at antiComul
  rw [antiComul, conv_apply _ _ x r]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- **The antipode is an anti-morphism of coalgebras**: `Δ ∘ S = τ ∘ (S ⊗ S) ∘ Δ`, where `τ` is
the flip of the two tensor factors.  No commutativity or cocommutativity of `H` is used. -/
theorem comul_comp_antipode_eq :
    (comul (R := k) (A := H)) ∘ₗ (antipode k : H →ₗ[k] H)
      = (TensorProduct.comm k H H).toLinearMap ∘ₗ
        TensorProduct.map (antipode k) (antipode k) ∘ₗ (comul (R := k) (A := H)) := by
  ext x
  have h := congr(WithConv.ofConv $(comul_comp_antipode (k := k) (H := H)) x)
  simp only [LinearMap.coe_comp, Function.comp_apply] at h ⊢
  rw [h, conv_apply _ _ x (ℛ k x), ← (ℛ k x).eq]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- For a **cocommutative** Hopf algebra the antipode is an honest morphism of coalgebras:
`Δ ∘ S = (S ⊗ S) ∘ Δ`. -/
theorem comul_comp_antipode_of_isCocomm [Coalgebra.IsCocomm k H] :
    (comul (R := k) (A := H)) ∘ₗ (antipode k : H →ₗ[k] H)
      = TensorProduct.map (antipode k) (antipode k) ∘ₗ (comul (R := k) (A := H)) := by
  ext x
  have hcomm := congr($(Coalgebra.IsCocomm.comm_comp_comul (R := k) (A := H)) x)
  have hmap : ∀ t : H ⊗[k] H,
      (TensorProduct.comm k H H) (TensorProduct.map (antipode k) (antipode k) t)
        = TensorProduct.map (antipode k) (antipode k) ((TensorProduct.comm k H H) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  have h := congr($(comul_comp_antipode_eq (k := k) (H := H)) x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h hcomm ⊢
  rw [h, hmap, hcomm]

end HopfAlgebra
