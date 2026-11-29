module

public import Hopf.Cocommutative.CocommProj
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Group objects of cocommutative comonoids: multiplication is convolution

Let `V` be a symmetric monoidal category and `H` a group object of `CommComon V`, the cartesian
category of cocommutative comonoids. This file extracts the structure maps of `H` as morphisms of
`V` and proves the monoid and antipode identities from the group axioms. The main tool is that the
product of two generalized elements `x y : T ⟶ H.X` is their convolution product
(`UlmerBialgebras.GrpHopf.mul_hom_eq`).

It is shared by `Hopf/Cocommutative/GrpCommComonHopf.lean` (the Hopf monoid structure, for any
`V`) and `Hopf/Cocommutative/GrpCocommHopf.lean` (the Hopf algebra structure, for
`V = ModuleCat k`).

## Main definitions

* `UlmerBialgebras.GrpHopf.mulHom`, `unitHom`, `invHom`: the multiplication, unit and antipode of
  `H`, as morphisms of `V`;
* `UlmerBialgebras.GrpHopf.eHom`: the comparison from the tensor product of two cocommutative
  comonoids to their product.

## Main results

* `UlmerBialgebras.GrpHopf.mul_hom_eq`, `one_hom_eq`: the product of two generalized elements is
  their convolution product, and the unit is the counit followed by the unit;
* `UlmerBialgebras.GrpHopf.mulHom_assoc`, `unitHom_mulHom_left`, `unitHom_mulHom_right`,
  `invHom_mulHom`, `mulHom_invHom`: the monoid and antipode identities;
* `UlmerBialgebras.GrpHopf.tensorHom_hom_hom`, `mulHom_eq`, `unitHom_eq`: Fox's product of
  morphisms is their tensor product, and `mulHom`, `unitHom` are `μ`, `η`;
* `UlmerBialgebras.GrpHopf.mulHom_comp`, `unitHom_comp`: a morphism of group objects intertwines
  the multiplications and the units.

## References

* [T. F. Fox, *Coalgebras and cartesian categories*][foxCoalgebrasCartesianCategories1976]
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory MonObj ComonObj
open scoped MonObj ComonObj

namespace UlmerBialgebras.GrpHopf

open UlmerBialgebras.CocommComon (fst snd)

attribute [local instance_reducible] CommComon.toComon CommComon.trivial

attribute [local instance] ComonObj.instTensorUnit

variable {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V] [SymmetricCategory V]

/-! ## Preliminaries on `CommComon V` -/

/-- The counit `ε : X → 𝟙_` of a comonoid object is a morphism of comonoids. -/
instance isComonHom_counit (X : V) [ComonObj X] : IsComonHom (ε[X] : X ⟶ 𝟙_ V) where
  hom_counit := by simp
  hom_comul := by simp [unitors_inv_equal]

/-- The comparison morphism from the tensor product of two cocommutative comonoids to their
categorical product. -/
noncomputable def eHom (X Y : CommComon V) : UlmerBialgebras.CommComon.tensorObj X Y ⟶ X ⊗ Y :=
  lift (UlmerBialgebras.CommComon.homMk (fst X.X Y.X))
    (UlmerBialgebras.CommComon.homMk (snd X.X Y.X))

/-- The unique morphism to the trivial cocommutative comonoid. -/
noncomputable def toTrivial (T : CommComon V) : T ⟶ CommComon.trivial V :=
  UlmerBialgebras.CommComon.homMk (A := T) (B := CommComon.trivial V) ε[T.X]

/-- The underlying morphism of the identity of a cocommutative comonoid is the identity. -/
lemma id_hom_hom (A : CommComon V) : (𝟙 A : A ⟶ A).hom.hom = 𝟙 A.X := rfl

/-- The underlying morphism of a composite is the composite. -/
lemma comp_hom_hom {A B D : CommComon V} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom.hom = f.hom.hom ≫ g.hom.hom := rfl

variable (H : Grp (CommComon V))

/-! ## The multiplication, the unit and the antipode -/

/-- The multiplication of the group object, as a morphism `H ⊗ H ⟶ H` of `V`. -/
noncomputable def mulHom : H.X.X ⊗ H.X.X ⟶ H.X.X := (eHom H.X H.X ≫ μ[H.X]).hom.hom

/-- The unit of the group object, as a morphism out of the trivial comonoid. -/
noncomputable def oneMor : CommComon.trivial V ⟶ H.X := 1

/-- The unit of the group object, as a morphism `𝟙_ V ⟶ H` of `V`. -/
noncomputable def unitHom : 𝟙_ V ⟶ H.X.X := (oneMor H).hom.hom

/-- The antipode of the group object, as a morphism of `V`. -/
noncomputable def invHom : H.X.X ⟶ H.X.X := ((𝟙 H.X)⁻¹ : H.X ⟶ H.X).hom.hom

instance : IsComonHom (mulHom H) := (eHom H.X H.X ≫ μ[H.X]).hom.isComonHom_hom

instance : IsComonHom (unitHom H) := (oneMor H).hom.isComonHom_hom

instance : IsComonHom (invHom H) := ((𝟙 H.X)⁻¹ : H.X ⟶ H.X).hom.isComonHom_hom

/-! ## Multiplication of generalized elements is convolution -/

/-- The pairing `lift x y` into `H.X ⊗ H.X` is the tensor-product pairing of `x` and `y`
followed by the comparison morphism. -/
lemma lift_eq {T : CommComon V} (x y : T ⟶ H.X) :
    lift x y = UlmerBialgebras.CommComon.homMk
      (UlmerBialgebras.CocommComon.lift x.hom.hom y.hom.hom) ≫ eHom H.X H.X := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, eHom, lift_fst]
    ext : 2
    exact (UlmerBialgebras.CocommComon.lift_fst x.hom.hom y.hom.hom).symm
  · rw [lift_snd, Category.assoc, eHom, lift_snd]
    ext : 2
    exact (UlmerBialgebras.CocommComon.lift_snd x.hom.hom y.hom.hom).symm

/-- **The product of two generalized elements is their convolution product.** -/
lemma mul_hom_eq {T : CommComon V} (x y : T ⟶ H.X) :
    (x * y).hom.hom = UlmerBialgebras.CocommComon.lift x.hom.hom y.hom.hom ≫ mulHom H := by
  rw [CategoryTheory.Hom.mul_def, lift_eq H x y, Category.assoc, comp_hom_hom,
    UlmerBialgebras.CommComon.homMk_hom]
  rfl

/-- **The unit generalized element is the counit followed by the unit.** -/
lemma one_hom_eq {T : CommComon V} :
    (1 : T ⟶ H.X).hom.hom = ε[T.X] ≫ unitHom H := by
  have h : (1 : T ⟶ H.X) = toTrivial T ≫ oneMor H := by
    rw [oneMor, CategoryTheory.Hom.one_def, CategoryTheory.Hom.one_def, ← Category.assoc]
    congr 1
    exact toUnit_unique _ _
  rw [h, comp_hom_hom]
  rfl

/-! ## The monoid and antipode identities -/

/-- Associativity of the multiplication. -/
theorem mulHom_assoc :
    (mulHom H ⊗ₘ 𝟙 H.X.X) ≫ mulHom H
      = (α_ H.X.X H.X.X H.X.X).hom ≫ (𝟙 H.X.X ⊗ₘ mulHom H) ≫ mulHom H := by
  let T : CommComon V := CommComon.mk ((H.X.X ⊗ H.X.X) ⊗ H.X.X)
  let p1 : T ⟶ H.X := UlmerBialgebras.CommComon.homMk
    (fst (H.X.X ⊗ H.X.X) H.X.X ≫ fst H.X.X H.X.X)
  let p2 : T ⟶ H.X := UlmerBialgebras.CommComon.homMk
    (fst (H.X.X ⊗ H.X.X) H.X.X ≫ snd H.X.X H.X.X)
  let p3 : T ⟶ H.X := UlmerBialgebras.CommComon.homMk (snd (H.X.X ⊗ H.X.X) H.X.X)
  have key := congr(($(mul_assoc p1 p2 p3)).hom.hom)
  simp only [mul_hom_eq, UlmerBialgebras.CommComon.homMk_hom, p1, p2, p3] at key
  rw [CocommComon.lift_comp_left, CocommComon.lift_fst_fst_snd H.X.X H.X.X H.X.X,
    CocommComon.lift_fst_snd_self (H.X.X ⊗ H.X.X) H.X.X] at key
  rw [CocommComon.lift_comp_right, CocommComon.lift_eq_associator H.X.X H.X.X H.X.X] at key
  rw [Category.assoc, Category.assoc] at key
  exact (Category.id_comp _).symm.trans key

/-- The left unit law. -/
theorem unitHom_mulHom_left :
    (λ_ H.X.X).inv ≫ (unitHom H ▷ H.X.X) ≫ mulHom H = 𝟙 H.X.X := by
  have h := congr(($(one_mul (𝟙 H.X))).hom.hom)
  simp only [mul_hom_eq, one_hom_eq, id_hom_hom] at h
  have h1 : CocommComon.lift ε[H.X.X] (𝟙 H.X.X) = (λ_ H.X.X).inv := by
    rw [CocommComon.lift, ComonObj.counit_comul_hom, Category.id_comp]
  rw [CocommComon.lift_comp_left, h1, MonoidalCategory.tensorHom_id, Category.assoc] at h
  exact h

/-- The right unit law. -/
theorem unitHom_mulHom_right :
    (ρ_ H.X.X).inv ≫ (H.X.X ◁ unitHom H) ≫ mulHom H = 𝟙 H.X.X := by
  have h := congr(($(mul_one (𝟙 H.X))).hom.hom)
  simp only [mul_hom_eq, one_hom_eq, id_hom_hom] at h
  have h1 : CocommComon.lift (𝟙 H.X.X) ε[H.X.X] = (ρ_ H.X.X).inv := by
    rw [CocommComon.lift, ComonObj.comul_counit_hom, Category.id_comp]
  rw [CocommComon.lift_comp_right, h1, MonoidalCategory.id_tensorHom, Category.assoc] at h
  exact h

/-- The first antipode identity. -/
theorem invHom_mulHom :
    CocommComon.lift (invHom H) (𝟙 H.X.X) ≫ mulHom H = ε[H.X.X] ≫ unitHom H := by
  have h := congr(($(inv_mul_cancel (𝟙 H.X))).hom.hom)
  simp only [mul_hom_eq, one_hom_eq] at h
  exact h

/-- The second antipode identity. -/
theorem mulHom_invHom :
    CocommComon.lift (𝟙 H.X.X) (invHom H) ≫ mulHom H = ε[H.X.X] ≫ unitHom H := by
  have h := congr(($(mul_inv_cancel (𝟙 H.X))).hom.hom)
  simp only [mul_hom_eq, one_hom_eq] at h
  exact h

/-! ## Morphisms -/

/-- The categorical product of two morphisms of cocommutative comonoids has underlying morphism
their tensor product. -/
lemma tensorHom_hom_hom {A B A' B' : CommComon V} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g).hom.hom = f.hom.hom ⊗ₘ g.hom.hom := by
  change Δ[(UlmerBialgebras.CommComon.tensorObj A B).X] ≫
      ((fst A.X B.X ≫ f.hom.hom) ⊗ₘ (snd A.X B.X ≫ g.hom.hom)) = _
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc, CocommComon.lift_fst_snd,
    Category.id_comp]

/-- The comparison `eHom` is the identity for Fox's product. -/
lemma eHom_eq_id (X Y : CommComon V) : eHom X Y = 𝟙 _ :=
  CartesianMonoidalCategory.lift_fst_snd

/-- The multiplication of a group object is its structure morphism `μ`. -/
lemma mulHom_eq : mulHom H = μ[H.X].hom.hom := by
  rw [mulHom, eHom_eq_id, Category.id_comp]

/-- The unit of a group object is its structure morphism `η`. -/
lemma unitHom_eq : unitHom H = η[H.X].hom.hom := by
  have h : oneMor H = η[H.X] := by
    rw [oneMor, CategoryTheory.Hom.one_def]
    rw [toUnit_unique (toUnit (CommComon.trivial V)) (𝟙 (𝟙_ (CommComon V)))]
    exact Category.id_comp _
  rw [unitHom, h]

variable {H} {G : Grp (CommComon V)} (f : G ⟶ H)

/-- The underlying morphism of `V` of a morphism of group objects. -/
abbrev underlying : G.X.X ⟶ H.X.X := f.hom.hom.hom.hom

/-- **A morphism of group objects intertwines the multiplications.** -/
lemma mulHom_comp : mulHom G ≫ underlying f = (underlying f ⊗ₘ underlying f) ≫ mulHom H := by
  have h : μ[G.X] ≫ f.hom.hom = (f.hom.hom ⊗ₘ f.hom.hom) ≫ μ[H.X] :=
    IsMonHom.mul_hom (f := f.hom.hom)
  have h2 := congr(($h).hom.hom)
  rw [comp_hom_hom, comp_hom_hom, tensorHom_hom_hom] at h2
  rw [mulHom_eq, mulHom_eq, underlying, h2]

/-- **A morphism of group objects preserves the units.** -/
lemma unitHom_comp : unitHom G ≫ underlying f = unitHom H := by
  have h : η[G.X] ≫ f.hom.hom = η[H.X] := IsMonHom.one_hom (f := f.hom.hom)
  have h1 : oneMor G ≫ f.hom.hom = oneMor H := by
    rw [oneMor, oneMor, CategoryTheory.Hom.one_def, CategoryTheory.Hom.one_def, Category.assoc, h]
  exact congr(($h1).hom.hom)

end UlmerBialgebras.GrpHopf
