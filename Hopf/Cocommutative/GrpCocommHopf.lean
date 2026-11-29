module

public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Hopf.Cocommutative.GrpConvolution

/-!
# Group objects of `Comon_k^coc` are cocommutative Hopf algebras

Let `k` be a commutative ring and `C = CommComon (ModuleCat k)` the category of cocommutative
`k`-coalgebras.  A group object `H : Grp C` is, classically, a cocommutative Hopf `k`-algebra.
This file makes the translation explicit: for `H : Grp C` the underlying `k`-module `H.X.X`
carries a `Coalgebra`, `Ring`, `Algebra`, `Bialgebra` and `HopfAlgebra` structure, and the
generalized elements of `H` — the morphisms `T ⟶ H.X` of `C` — multiply by the *convolution*
product of the underlying linear maps.

The main tool is `UlmerBialgebras.GrpHopf.mul_hom_eq` (`GrpConvolution.lean`): for `x y : T ⟶ H.X`,

`(x * y).hom.hom = Δ[T.X] ≫ (x.hom.hom ⊗ₘ y.hom.hom) ≫ mulHom H`.

Everything else — associativity, unitality, the bialgebra compatibilities and the antipode
identities — is deduced from the group axioms of `Hom (T, H.X)` applied to well-chosen
generalized elements, together with the universal property of the tensor product of
cocommutative comonoids.

## Main results

* `HopfAlgebra.Cocommutative.GrpDict.instBialgebra`: for `H : Grp (CommComon (ModuleCat k))`, the
  underlying module `H.X.X` is a `k`-bialgebra.
* `HopfAlgebra.Cocommutative.GrpDict.instHopfAlgebra`: `H.X.X` is a Hopf `k`-algebra, with antipode
  the inverse morphism of `H`.
* `HopfAlgebra.Cocommutative.GrpDict.instIsCocomm`: the underlying coalgebra of `H.X.X` is
  cocommutative.

## References

* [M. Gran, F. Sterck, J. Vercruysse, *A semi-abelian extension of a theorem by
  Takeuchi*][GRAN20194171]
* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 6, before Corollary 6.11
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory TensorProduct
open UlmerBialgebras

attribute [local instance] ComonObj.instTensorUnit

namespace HopfAlgebra.Cocommutative.GrpDict

open scoped MonObj Obj ComonObj

-- `A.toComon.X` is `A.X` by definition; instance arguments are compared at instance
-- transparency, so the coercion to `Comon C` (and the trivial comonoid) has to unfold there.
attribute [local instance_reducible] CommComon.toComon CommComon.trivial

variable {k : Type u} [CommRing k]

/-! ## The coalgebra structure -/

/-- A comonoid object of `ModuleCat k` is a `k`-coalgebra. -/
noncomputable scoped instance instCoalgebra (X : ModuleCat.{u} k) [ComonObj X] :
    Coalgebra k X :=
  { CoalgCat.ofComonObjCoalgebraStruct X with
    coassoc := ModuleCat.hom_ext_iff.mp (ComonObj.comul_assoc X).symm
    rTensor_counit_comp_comul := ModuleCat.hom_ext_iff.mp (ComonObj.counit_comul X)
    lTensor_counit_comp_comul := ModuleCat.hom_ext_iff.mp (ComonObj.comul_counit X) }
/-- The comultiplication of `instCoalgebra X` is the comonoid comultiplication of `X`. -/
@[simp] lemma comul_eq (X : ModuleCat.{u} k) [ComonObj X] :
    (Coalgebra.comul (R := k) (A := X)) = (ComonObj.comul (X := X)).hom := rfl

/-- The counit of `instCoalgebra X` is the comonoid counit of `X`. -/
@[simp] lemma counit_eq (X : ModuleCat.{u} k) [ComonObj X] :
    (Coalgebra.counit (R := k) (A := X)) = (ComonObj.counit (X := X)).hom := rfl

variable (H : Grp (CommComon (ModuleCat.{u} k)))

/-! ## The structure maps

The multiplication, unit and antipode of `H` as `k`-linear maps (`mulHom`, `unitHom`, `invHom`),
and the monoid and antipode identities, are the case `V = ModuleCat k` of
`Hopf/Cocommutative/GrpConvolution.lean`. -/

open UlmerBialgebras.GrpHopf

/-! ## The Hopf algebra structure on the underlying `k`-module -/

/-- The multiplication of the Hopf algebra underlying a group object. -/
noncomputable instance instMul : Mul (H.X.X : ModuleCat.{u} k) :=
  ⟨fun a b => (mulHom H).hom (a ⊗ₜ[k] b)⟩

/-- `a * b` is the multiplication morphism applied to `a ⊗ b`. -/
lemma mul_def (a b : (H.X.X : ModuleCat.{u} k)) : a * b = (mulHom H).hom (a ⊗ₜ[k] b) := rfl

/-- The unit of the Hopf algebra underlying a group object. -/
noncomputable instance instOne : One (H.X.X : ModuleCat.{u} k) := ⟨(unitHom H).hom (1 : k)⟩

/-- `1` is the unit morphism applied to `1 : k`. -/
lemma one_def : (1 : (H.X.X : ModuleCat.{u} k)) = (unitHom H).hom (1 : k) := rfl

/-- **The underlying module of a group object of `Comon_k^coc` is a ring.** -/
noncomputable instance instRing : Ring (H.X.X : ModuleCat.{u} k) :=
  { (inferInstance : AddCommGroup (H.X.X : ModuleCat.{u} k)), instMul H, instOne H with
    mul_assoc := by
      intro a b c
      have h := congrArg (fun f : (H.X.X ⊗ H.X.X) ⊗ H.X.X ⟶ H.X.X =>
        f.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] c)) (mulHom_assoc H)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul,
        ModuleCat.MonoidalCategory.associator_hom_apply] at h
      exact h
    one_mul := by
      intro a
      have h := congrArg (fun f : H.X.X ⟶ H.X.X => f.hom a) (unitHom_mulHom_left H)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply] at h
      simpa [mul_def, one_def] using h
    mul_one := by
      intro a
      have h := congrArg (fun f : H.X.X ⟶ H.X.X => f.hom a) (unitHom_mulHom_right H)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
      simpa [mul_def, one_def] using h
    left_distrib := by intro a b c; simp [mul_def, TensorProduct.tmul_add]
    right_distrib := by intro a b c; simp [mul_def, TensorProduct.add_tmul]
    zero_mul := by intro a; simp [mul_def]
    mul_zero := by intro a; simp [mul_def] }

/-- **The underlying module of a group object of `Comon_k^coc` is a `k`-algebra.** -/
noncomputable instance instAlgebra : Algebra k (H.X.X : ModuleCat.{u} k) :=
  Algebra.ofModule
    (fun r x y => by rw [mul_def, mul_def, ← TensorProduct.smul_tmul', map_smul])
    (fun r x y => by rw [mul_def, mul_def, TensorProduct.tmul_smul, map_smul])

/-- `algebraMap k A r` is the unit morphism applied to `r`. -/
lemma algebraMap_eq (r : k) :
    algebraMap k (H.X.X : ModuleCat.{u} k) r = (unitHom H).hom r := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← map_smul]
  simp

/-- Multiplication on the underlying module is the multiplication morphism. -/
lemma mul'_eq (t : (H.X.X : ModuleCat.{u} k) ⊗[k] (H.X.X : ModuleCat.{u} k)) :
    LinearMap.mul' k (H.X.X : ModuleCat.{u} k) t = (mulHom H).hom t := by
  induction t with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The shuffle map computes the product of the tensor square. -/
lemma tensorMu_mul (x y : (H.X.X : ModuleCat.{u} k) ⊗[k] (H.X.X : ModuleCat.{u} k)) :
    ((tensorμ H.X.X H.X.X H.X.X H.X.X ≫ (mulHom H ⊗ₘ mulHom H)).hom (x ⊗ₜ[k] y)) = x * y := by
  induction x with
  | add x₁ x₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, h₁, h₂, add_mul]
  | tmul a b =>
    induction y with
    | add y₁ y₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, h₁, h₂, mul_add]
    | tmul c d =>
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_def]
        rfl

/-- **The underlying module of a group object of `Comon_k^coc` is a `k`-bialgebra.** -/
noncomputable instance instBialgebra : Bialgebra k (H.X.X : ModuleCat.{u} k) :=
  Bialgebra.mk' k _
    (counit_one := by
      have h := congrArg (fun f : (𝟙_ (ModuleCat.{u} k)) ⟶ 𝟙_ (ModuleCat.{u} k) => f.hom (1 : k))
        (IsComonHom.hom_counit (f := unitHom H))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h)
    (counit_mul := by
      intro a b
      have h := congrArg (fun f : (H.X.X ⊗ H.X.X : ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) =>
        f.hom (a ⊗ₜ[k] b)) (IsComonHom.hom_counit (f := mulHom H))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Comon.tensorObj_counit,
        ModuleCat.MonoidalCategory.tensorHom_tmul,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply] at h
      simpa [mul_def, smul_eq_mul] using h)
    (comul_one := by
      have h := congrArg
        (fun f : (𝟙_ (ModuleCat.{u} k)) ⟶ (H.X.X ⊗ H.X.X : ModuleCat.{u} k) => f.hom (1 : k))
        (IsComonHom.hom_comul (f := unitHom H))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      simpa [one_def, Algebra.TensorProduct.one_def] using h)
    (comul_mul := by
      intro a b
      have h := congrArg
        (fun f : (H.X.X ⊗ H.X.X : ModuleCat.{u} k) ⟶ (H.X.X ⊗ H.X.X : ModuleCat.{u} k) =>
          f.hom (a ⊗ₜ[k] b)) (IsComonHom.hom_comul (f := mulHom H))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Comon.tensorObj_comul] at h
      rw [mul_def]
      simp only [comul_eq] at h ⊢
      exact h.trans (tensorMu_mul H _ _))

/-- **The underlying module of a group object of `Comon_k^coc` is a Hopf `k`-algebra**, with
antipode the inverse morphism of the group object. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (H.X.X : ModuleCat.{u} k) where
  antipode := (invHom H).hom
  mul_antipode_rTensor_comul := by
    ext a
    have h := congrArg (fun f : H.X.X ⟶ H.X.X => f.hom a) (invHom_mulHom H)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, CocommComon.lift] at h
    rw [ModuleCat.hom_tensorHom, ModuleCat.hom_id] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      mul'_eq, Algebra.linearMap_apply, algebraMap_eq]
    exact h
  mul_antipode_lTensor_comul := by
    ext a
    have h := congrArg (fun f : H.X.X ⟶ H.X.X => f.hom a) (mulHom_invHom H)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, CocommComon.lift] at h
    rw [ModuleCat.hom_tensorHom, ModuleCat.hom_id] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      mul'_eq, Algebra.linearMap_apply, algebraMap_eq]
    exact h

/-- **The underlying coalgebra of a group object of `Comon_k^coc` is cocommutative.** -/
instance instIsCocomm : Coalgebra.IsCocomm k (H.X.X : ModuleCat.{u} k) where
  comm_comp_comul := by
    ext a
    have h := congrArg (fun f : H.X.X ⟶ (H.X.X ⊗ H.X.X : ModuleCat.{u} k) => f.hom a)
      (IsCommComonObj.comul_comm (X := H.X.X))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h

end HopfAlgebra.Cocommutative.GrpDict
