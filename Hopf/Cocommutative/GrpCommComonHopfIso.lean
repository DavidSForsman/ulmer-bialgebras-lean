module

public import Hopf.Cocommutative.GrpCommComonHopf
public import Hopf.Cocommutative.CommCocommHopf
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Group objects of cocommutative comonoids are cocommutative Hopf monoids: isomorphisms

Let `V` be a symmetric monoidal category and `CommComon V` the category of its cocommutative
comonoids, cartesian monoidal with the tensor product of `V` as product (Fox's theorem,
`Foundations/CategoryTheory/Monoidal/CocommProducts.lean`). `GrpCommComonHopf.lean` gives an
equivalence `Grp (CommComon V) ≌ CocommHopf V`. This file makes it an isomorphism of categories, and
restricts it to an isomorphism between the commutative group objects of `CommComon V` (for the
braiding of a cartesian monoidal category) and the commutative and cocommutative Hopf monoids:

* `Grp (CommComon V) ≅ CocommHopf V` (`grpToCocommHopf`, `cocommHopfToGrp`);
* `CommGrp (CommComon V) ≅ CommCocommHopf V` (`commGrpToCommCocommHopf`,
  `commCocommHopfToCommGrp`).

The Hopf monoid `hopfOfGrp H` of a group object `H` takes the underlying morphisms of `μ`, `η` and
`ι` as multiplication, unit and antipode, so that both composites with `ofHopf` are the identity
functors on the nose. Commutativity transfers because the braiding `lift snd fst` of Fox's product
is the braiding of `V` (`CocommComon.lift_snd_fst`).

## Main definitions

* `UlmerBialgebras.GrpHopf.hopfOfGrp`: the Hopf monoid of a group object of `CommComon V`.
* `UlmerBialgebras.GrpHopf.grpToCocommHopf`, `cocommHopfToGrp`: the isomorphism
  `Grp (CommComon V) ≅ CocommHopf V`.
* `UlmerBialgebras.GrpHopf.commGrpToCommCocommHopf`, `commCocommHopfToCommGrp`: the isomorphism
  `CommGrp (CommComon V) ≅ CommCocommHopf V`.

## Main results

* `UlmerBialgebras.CocommComon.lift_snd_fst`: `Δ[A ⊗ B] ≫ (snd A B ⊗ₘ fst A B) = (β_ A B).hom`.
* `UlmerBialgebras.GrpHopf.braiding_hom_hom`: the braiding of `CommComon V` has underlying
  morphism the braiding of `V`.
* `UlmerBialgebras.GrpHopf.grpToCocommHopf_comp_cocommHopfToGrp` and the three other composites.

## References

* [T. F. Fox, *Coalgebras and cartesian categories*][foxCoalgebrasCartesianCategories1976]
* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 6.3 (`Hopf_k^coc = Grp(Comon_k^coc)`)
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory MonObj ComonObj
open scoped MonObj ComonObj HopfObj

namespace UlmerBialgebras

namespace CocommComon

variable {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V] [BraidedCategory V]

/-- **The pairing of the two projections in the reverse order is the braiding**:
`Δ[A ⊗ B] ≫ (snd A B ⊗ₘ fst A B) = (β_ A B).hom`. -/
theorem lift_snd_fst (A B : V) [ComonObj A] [ComonObj B] :
    Δ[A ⊗ B] ≫ (snd A B ⊗ₘ fst A B) = (β_ A B).hom := by
  rw [fst, snd, ← tensorHom_comp_tensorHom, Comon.tensorObj_comul]
  simp only [Category.assoc]
  rw [← MonoidalCategory.tensorHom_id ε[A] B, ← id_tensorHom A ε[B],
    ← tensorμ_natural_assoc ε[A] (𝟙 A) (𝟙 B) ε[B], ← Category.assoc, tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_id, id_tensorHom, counit_comul, comul_counit]
  dsimp only [tensorμ]
  monoidal

end CocommComon

namespace GrpHopf

attribute [local instance_reducible] CommComon.toComon CommComon.trivial

attribute [local instance] ComonObj.instTensorUnit

variable {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V] [SymmetricCategory V]

/-! ## The Hopf monoid of a group object, on the nose -/

section Direct

variable (H : Grp (CommComon V))

/-- The antipode `invHom H` is the underlying morphism of the inverse of the group object. -/
lemma invHom_eq : invHom H = (GrpObj.inv : H.X ⟶ H.X).hom.hom := by
  rw [invHom, CategoryTheory.Hom.inv_def, comp_hom_hom, id_hom_hom]
  exact Category.id_comp _

/-- The left unit law of the underlying morphisms of `η` and `μ`. -/
lemma direct_one_mul : η[H.X].hom.hom ▷ H.X.X ≫ μ[H.X].hom.hom = (λ_ H.X.X).hom := by
  rw [← unitHom_eq, ← mulHom_eq]
  exact MonObj.one_mul H.X.X

/-- The right unit law of the underlying morphisms of `η` and `μ`. -/
lemma direct_mul_one : H.X.X ◁ η[H.X].hom.hom ≫ μ[H.X].hom.hom = (ρ_ H.X.X).hom := by
  rw [← unitHom_eq, ← mulHom_eq]
  exact MonObj.mul_one H.X.X

/-- The associativity of the underlying morphism of `μ`. -/
lemma direct_mul_assoc : μ[H.X].hom.hom ▷ H.X.X ≫ μ[H.X].hom.hom =
    (α_ H.X.X H.X.X H.X.X).hom ≫ H.X.X ◁ μ[H.X].hom.hom ≫ μ[H.X].hom.hom := by
  rw [← mulHom_eq]
  exact MonObj.mul_assoc H.X.X

/-- The underlying morphism of `μ` is compatible with the comultiplications. -/
lemma direct_mul_comul : μ[H.X].hom.hom ≫ Δ[H.X.X] = (Δ[H.X.X] ⊗ₘ Δ[H.X.X]) ≫
    tensorμ H.X.X H.X.X H.X.X H.X.X ≫ (μ[H.X].hom.hom ⊗ₘ μ[H.X].hom.hom) := by
  rw [← mulHom_eq]
  exact BimonObj.mul_comul H.X.X

/-- The underlying morphism of `η` is compatible with the comultiplications. -/
lemma direct_one_comul :
    η[H.X].hom.hom ≫ Δ[H.X.X] = (λ_ (𝟙_ V)).inv ≫ (η[H.X].hom.hom ⊗ₘ η[H.X].hom.hom) := by
  rw [← unitHom_eq]
  exact BimonObj.one_comul H.X.X

/-- The underlying morphism of `μ` is compatible with the counits. -/
lemma direct_mul_counit : μ[H.X].hom.hom ≫ ε[H.X.X] = ε[H.X.X ⊗ H.X.X] := by
  rw [← mulHom_eq]
  exact BimonObj.mul_counit H.X.X

/-- The underlying morphism of `η` is compatible with the counits. -/
lemma direct_one_counit : η[H.X].hom.hom ≫ ε[H.X.X] = 𝟙 (𝟙_ V) := by
  rw [← unitHom_eq]
  exact BimonObj.one_counit H.X.X

/-- The left antipode law of the underlying morphisms of `ι`, `μ` and `η`. -/
lemma direct_antipode_left : Δ[H.X.X] ≫ (GrpObj.inv : H.X ⟶ H.X).hom.hom ▷ H.X.X ≫
    μ[H.X].hom.hom = ε[H.X.X] ≫ η[H.X].hom.hom := by
  rw [← invHom_eq, ← mulHom_eq, ← unitHom_eq]
  exact HopfObj.antipode_left H.X.X

/-- The right antipode law of the underlying morphisms of `ι`, `μ` and `η`. -/
lemma direct_antipode_right : Δ[H.X.X] ≫ H.X.X ◁ (GrpObj.inv : H.X ⟶ H.X).hom.hom ≫
    μ[H.X].hom.hom = ε[H.X.X] ≫ η[H.X].hom.hom := by
  rw [← invHom_eq, ← mulHom_eq, ← unitHom_eq]
  exact HopfObj.antipode_right H.X.X

/-- The Hopf monoid structure of the underlying object of a group object of `CommComon V`, with
multiplication, unit and antipode the underlying morphisms of `μ`, `η` and `ι`. -/
@[instance_reducible] noncomputable def directHopfObj : HopfObj H.X.X where
  one := η[H.X].hom.hom
  mul := μ[H.X].hom.hom
  one_mul := direct_one_mul H
  mul_one := direct_mul_one H
  mul_assoc := direct_mul_assoc H
  mul_comul := direct_mul_comul H
  one_comul := direct_one_comul H
  mul_counit := direct_mul_counit H
  one_counit := direct_one_counit H
  antipode := (GrpObj.inv : H.X ⟶ H.X).hom.hom
  antipode_left := direct_antipode_left H
  antipode_right := direct_antipode_right H

/-- **The Hopf monoid of a group object of `CommComon V`**: the underlying object, with the
underlying morphisms of `μ`, `η` and `ι` as multiplication, unit and antipode. -/
noncomputable def hopfOfGrp : Hopf V where
  X := H.X.X
  hopf := directHopfObj H

end Direct

/-- A morphism of group objects of `CommComon V`, as a morphism of their Hopf monoids. -/
noncomputable def hopfOfGrpHom {G H : Grp (CommComon V)} (f : G ⟶ H) :
    hopfOfGrp G ⟶ hopfOfGrp H :=
  have hu : η[G.X].hom.hom ≫ underlying f = η[H.X].hom.hom := by
    rw [← unitHom_eq, ← unitHom_eq]
    exact unitHom_comp f
  have hm : μ[G.X].hom.hom ≫ underlying f = (underlying f ⊗ₘ underlying f) ≫ μ[H.X].hom.hom := by
    rw [← mulHom_eq, ← mulHom_eq]
    exact mulHom_comp f
  { hom := Comon.Hom.mk' (Mon.Hom.mk' (underlying f) hu hm)
      (Mon.Hom.ext (IsComonHom.hom_counit (underlying f)))
      (Mon.Hom.ext (IsComonHom.hom_comul (underlying f))) }

/-- The underlying morphism of a morphism of cocommutative Hopf monoids, as a morphism of
cocommutative comonoids. -/
noncomputable def comonHomOfHopfHom {A B : Hopf V} [IsCommComonObj A.X] [IsCommComonObj B.X]
    (g : A ⟶ B) : comonOf A.X ⟶ comonOf B.X :=
  @UlmerBialgebras.CommComon.homMk V _ _ _ (comonOf A.X) (comonOf B.X) g.hom.hom.hom
    (isComonHom_hopfHom g)

/-- The underlying morphism of `comonHomOfHopfHom g` is that of `g`. -/
@[simp] lemma comonHomOfHopfHom_hom_hom {A B : Hopf V} [IsCommComonObj A.X] [IsCommComonObj B.X]
    (g : A ⟶ B) : (comonHomOfHopfHom g).hom.hom = g.hom.hom.hom :=
  rfl

/-- The underlying morphism of a morphism of cocommutative Hopf monoids is a morphism of the
monoid objects of `CommComon V`. -/
instance {A B : Hopf V} [IsCommComonObj A.X] [IsCommComonObj B.X] (g : A ⟶ B) :
    IsMonHom (comonHomOfHopfHom g) where
  one_hom := by
    apply CategoryTheory.CommComon.hom_ext
    exact IsMonHom.one_hom g.hom.hom.hom
  mul_hom := by
    apply CategoryTheory.CommComon.hom_ext
    rw [comp_hom_hom, comp_hom_hom, tensorHom_hom_hom, comonHomOfHopfHom_hom_hom]
    exact IsMonHom.mul_hom g.hom.hom.hom

/-- A morphism of cocommutative Hopf monoids, as a morphism of their group objects. -/
noncomputable def grpHomOfHopfHom {A B : Hopf V} [IsCommComonObj A.X] [IsCommComonObj B.X]
    (g : A ⟶ B) : ofHopf A.X ⟶ ofHopf B.X :=
  Grp.homMk (comonHomOfHopfHom g)

/-! ## `Grp (CommComon V) ≅ CocommHopf V` -/

variable (V) in
/-- **Group objects of cocommutative comonoids are cocommutative Hopf monoids**: the functor
`Grp (CommComon V) ⥤ CocommHopf V` of an isomorphism of categories. -/
noncomputable def grpToCocommHopf : Grp (CommComon V) ⥤ CocommHopf V where
  obj H := ⟨hopfOfGrp H, (inferInstance : IsCommComonObj H.X.X)⟩
  map f := ObjectProperty.homMk (hopfOfGrpHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (V) in
/-- The inverse of `grpToCocommHopf`: the group object of a cocommutative Hopf monoid. -/
noncomputable def cocommHopfToGrp : CocommHopf V ⥤ Grp (CommComon V) where
  obj A :=
    haveI : IsCommComonObj A.obj.X := A.property
    ofHopf A.obj.X
  map {A B} g :=
    haveI : IsCommComonObj A.obj.X := A.property
    haveI : IsCommComonObj B.obj.X := B.property
    grpHomOfHopfHom g.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (V) in
/-- `cocommHopfToGrp` is a strict left inverse of `grpToCocommHopf`. -/
lemma grpToCocommHopf_comp_cocommHopfToGrp :
    grpToCocommHopf V ⋙ cocommHopfToGrp V = 𝟭 (Grp (CommComon V)) :=
  rfl

variable (V) in
/-- `grpToCocommHopf` is a strict left inverse of `cocommHopfToGrp`. -/
lemma cocommHopfToGrp_comp_grpToCocommHopf :
    cocommHopfToGrp V ⋙ grpToCocommHopf V = 𝟭 (CocommHopf V) :=
  rfl

/-! ## `CommGrp (CommComon V) ≅ CommCocommHopf V` -/

section Comm

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

/-- The braiding of `CommComon V`, the braiding of a cartesian monoidal category, has underlying
morphism the braiding of `V`. -/
lemma braiding_hom_hom (A B : CommComon V) : (β_ A B).hom.hom.hom = (β_ A.X B.X).hom := by
  rw [← CartesianMonoidalCategory.lift_snd_fst, lift_hom_hom]
  exact CocommComon.lift_snd_fst A.X B.X

/-- The Hopf monoid of a commutative group object of `CommComon V` is commutative. -/
lemma isCommMonObj_hopfOfGrp (H : CommGrp (CommComon V)) : IsCommMonObj (hopfOfGrp H.toGrp).X where
  mul_comm := by
    have h := congr(($(IsCommMonObj.mul_comm H.X)).hom.hom)
    rw [comp_hom_hom, braiding_hom_hom] at h
    exact h

/-- The group object of a commutative and cocommutative Hopf monoid is commutative. -/
instance isCommMonObj_comonOf (X : V) [HopfObj X] [IsCommComonObj X] [IsCommMonObj X] :
    IsCommMonObj (comonOf X) where
  mul_comm := by
    apply CategoryTheory.CommComon.hom_ext
    rw [comp_hom_hom, braiding_hom_hom]
    exact IsCommMonObj.mul_comm X

variable (V) in
/-- **Commutative group objects of cocommutative comonoids are commutative and cocommutative Hopf
monoids**: the functor `CommGrp (CommComon V) ⥤ CommCocommHopf V` of an isomorphism of
categories. -/
noncomputable def commGrpToCommCocommHopf : CommGrp (CommComon V) ⥤ CommCocommHopf V where
  obj H := ⟨hopfOfGrp H.toGrp, isCommMonObj_hopfOfGrp H, (inferInstance : IsCommComonObj H.X.X)⟩
  map f := ObjectProperty.homMk (hopfOfGrpHom f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (V) in
/-- The inverse of `commGrpToCommCocommHopf`: the commutative group object of a commutative and
cocommutative Hopf monoid. -/
noncomputable def commCocommHopfToCommGrp : CommCocommHopf V ⥤ CommGrp (CommComon V) where
  obj A :=
    haveI : IsCommMonObj A.obj.X := A.property.1
    haveI : IsCommComonObj A.obj.X := A.property.2
    ⟨comonOf A.obj.X⟩
  map {A B} g :=
    haveI : IsCommComonObj A.obj.X := A.property.2
    haveI : IsCommComonObj B.obj.X := B.property.2
    InducedCategory.homMk (grpHomOfHopfHom g.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (V) in
/-- `commCocommHopfToCommGrp` is a strict left inverse of `commGrpToCommCocommHopf`. -/
lemma commGrpToCommCocommHopf_comp_commCocommHopfToCommGrp :
    commGrpToCommCocommHopf V ⋙ commCocommHopfToCommGrp V = 𝟭 (CommGrp (CommComon V)) :=
  rfl

variable (V) in
/-- `commGrpToCommCocommHopf` is a strict left inverse of `commCocommHopfToCommGrp`. -/
lemma commCocommHopfToCommGrp_comp_commGrpToCommCocommHopf :
    commCocommHopfToCommGrp V ⋙ commGrpToCommCocommHopf V = 𝟭 (CommCocommHopf V) :=
  rfl

end Comm

end GrpHopf

end UlmerBialgebras
