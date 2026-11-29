module

public import Foundations.CategoryTheory.Enriched.VCat
public import Foundations.CategoryTheory.Limits.InsEqCat
public import Foundations.CategoryTheory.Bicategory.PIE

/-!
# Inserters in `CAT_V`

The inserter of a parallel pair of `V`-functors `F, G : A ⟶ B`.  Its underlying category is
the ordinary inserter `UlmerBialgebras.Ins` of the underlying functors: objects are pairs of an
object `x` of `A` and a morphism `F x ⟶ G x`.  Its hom-objects are the equalizers, in `V`, of the
two maps
`(x ⟶[V] y) ⟶ (F x ⟶[V] G y)` given by "apply `F`, then postcompose with the structure
morphism of `y`" and "apply `G`, then precompose with the structure morphism of `x`".

* `UlmerBialgebras.eHom_whisker_mid` — the "middle" compatibility of whiskering with enriched
  composition, used throughout.
* `UlmerBialgebras.vInsEnrichedOrdinaryCategory` — the `V`-category structure on the inserter.
* `UlmerBialgebras.vCatInserter` — the inserter, with both universal properties (Definition 2.1).

The universal property uses the underlying functors into `VIns F G` and computes the
components of the 2-cells before simplifying their transports.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definition 2.1
* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched]
-/

@[expose] public section


universe w v u u₁ u₂ u₃

open scoped CategoryTheory.Bicategory

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory Limits

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-! ## The middle whiskering law -/

section Mid

variable {C : Type u} [Category.{w} C] [EnrichedOrdinaryCategory V C]

/-- Whiskering in the middle: composing after whiskering on the left of the first factor is
the same as composing after whiskering on the right of the second factor. -/
@[reassoc]
lemma eHom_whisker_mid (X Z : C) {Y Y' : C} (c : Y ⟶ Y') :
    eHomWhiskerLeft V X c ▷ (Y' ⟶[V] Z) ≫ eComp V X Y' Z
      = (X ⟶[V] Y) ◁ eHomWhiskerRight V c Z ≫ eComp V X Y Z := by
  dsimp [eHomWhiskerLeft, eHomWhiskerRight]
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, ← e_assoc, ← e_assoc']
  simp

end Mid

/-! ## The hom-objects of the inserter -/

section

variable {A : Type u₁} [Category.{w} A] [EnrichedOrdinaryCategory V A]
  {B : Type u₂} [Category.{w} B] [EnrichedOrdinaryCategory V B]

variable (F G : VFunctor V A B)

/-- The underlying category of the inserter of two `V`-functors: an object is an object of
`A` together with a morphism `F X ⟶ G X`, so the inserter lives in the universe
`max u₁ w`. -/
abbrev VIns : Type (max u₁ w) := CategoryTheory.Inserter F.toFunctor G.toFunctor

variable {F G}

/-- The first of the two maps whose equalizer is the hom-object of the inserter: apply `F`,
then postcompose with the structure morphism of the target. -/
def insPhi (X Y : VIns F G) : (X.obj ⟶[V] Y.obj) ⟶ (F.obj X.obj ⟶[V] G.obj Y.obj) :=
  F.emap X.obj Y.obj ≫ eHomWhiskerLeft V (F.obj X.obj) Y.hom

/-- The second of the two maps whose equalizer is the hom-object of the inserter: apply `G`,
then precompose with the structure morphism of the source. -/
def insPsi (X Y : VIns F G) : (X.obj ⟶[V] Y.obj) ⟶ (F.obj X.obj ⟶[V] G.obj Y.obj) :=
  G.emap X.obj Y.obj ≫ eHomWhiskerRight V X.hom (G.obj Y.obj)

/-- The name of `f : X.pt ⟶ Y.pt`, followed by `insPhi X Y`, is the name of `F.map f ≫ Y.cell`:
`eHomEquiv V f ≫ insPhi X Y = eHomEquiv V (F.map f ≫ Y.cell)`. -/
lemma eHomEquiv_insPhi {X Y : VIns F G} (f : X.obj ⟶ Y.obj) :
    eHomEquiv V f ≫ insPhi X Y = eHomEquiv V (F.map f ≫ Y.hom) := by
  rw [insPhi, ← Category.assoc, F.emap_hom, eHomEquiv_comp_eHomWhiskerLeft]

/-- The name of `f : X.pt ⟶ Y.pt`, followed by `insPsi X Y`, is the name of `X.cell ≫ G.map f`:
`eHomEquiv V f ≫ insPsi X Y = eHomEquiv V (X.cell ≫ G.map f)`. -/
lemma eHomEquiv_insPsi {X Y : VIns F G} (f : X.obj ⟶ Y.obj) :
    eHomEquiv V f ≫ insPsi X Y = eHomEquiv V (X.hom ≫ G.map f) := by
  rw [insPsi, ← Category.assoc, G.emap_hom, eHomEquiv_comp_eHomWhiskerRight]

section LiftNat

variable {D : Type u₃} [Category.{w} D] [EnrichedOrdinaryCategory V D]

/-- The ordinary natural transformation underlying a 2-cell `h ≫ F ⟶ h ≫ G`. -/
def vInsLiftNat (h : VFunctor V D A) (α : VNatTrans (h.comp F) (h.comp G)) :
    h.toFunctor ⋙ F.toFunctor ⟶ h.toFunctor ⋙ G.toFunctor where
  app X := α.app X
  naturality _ _ f := α.naturality f

/-- The components of the underlying natural transformation of the lifted `V`-functor. -/
@[simp] lemma vInsLiftNat_app (h : VFunctor V D A) (α : VNatTrans (h.comp F) (h.comp G))
    (X : D) : (vInsLiftNat h α).app X = α.app X := rfl

end LiftNat

variable [HasEqualizers V]

/-- The hom-object of the inserter. -/
noncomputable def insHom (X Y : VIns F G) : V := equalizer (insPhi X Y) (insPsi X Y)

/-- The inclusion of the hom-object of the inserter into the hom-object of the source. -/
noncomputable def insIota (X Y : VIns F G) : insHom X Y ⟶ (X.obj ⟶[V] Y.obj) := equalizer.ι _ _

instance (X Y : VIns F G) : Mono (insIota X Y) := equalizer.ι_mono

/-- The lift into the hom-object of the inserter, composed with the inclusion into the
hom-object of the source, is the given morphism. -/
@[simp, reassoc] lemma equalizerLift_insIota {W : V} {X Y : VIns F G}
    (t : W ⟶ (X.obj ⟶[V] Y.obj)) (h : t ≫ insPhi X Y = t ≫ insPsi X Y) :
    equalizer.lift t h ≫ insIota X Y = t :=
  equalizer.lift_ι _ _

/-- The inclusion of the hom-object of the inserter equalizes the two maps whose equalizer
defines it. -/
@[reassoc] lemma insIota_condition (X Y : VIns F G) :
    insIota X Y ≫ insPhi X Y = insIota X Y ≫ insPsi X Y :=
  equalizer.condition _ _

/-- Two generalized elements of a hom-object of the inserter agreeing after the inclusion
into the hom-object of the source are equal (the inclusion is a monomorphism). -/
lemma insHom_ext {W : V} {X Y : VIns F G} {u u' : W ⟶ insHom X Y}
    (h : u ≫ insIota X Y = u' ≫ insIota X Y) : u = u' :=
  (cancel_mono (insIota X Y)).1 h

/-- The identity of the inserter. -/
noncomputable def insId (X : VIns F G) : 𝟙_ V ⟶ insHom X X :=
  equalizer.lift (eId V X.obj) (by
    rw [← eHomEquiv_id, eHomEquiv_insPhi, eHomEquiv_insPsi]
    simp)

/-- The identity of the inserter, composed with the inclusion, is the enriched identity. -/
@[reassoc (attr := simp)] lemma insId_iota (X : VIns F G) :
    insId X ≫ insIota X X = eId V X.obj :=
  equalizer.lift_ι _ _

/-- The equalizer condition making the composition of the source descend to the inserter. -/
lemma insComp_cond (X Y Z : VIns F G) :
    ((insIota X Y ⊗ₘ insIota Y Z) ≫ eComp V X.obj Y.obj Z.obj) ≫ insPhi X Z
      = ((insIota X Y ⊗ₘ insIota Y Z) ≫ eComp V X.obj Y.obj Z.obj) ≫ insPsi X Z := by
  have hA : insIota X Y ≫ F.emap X.obj Y.obj ≫ eHomWhiskerLeft V (F.obj X.obj) Y.hom
      = insIota X Y ≫ G.emap X.obj Y.obj ≫ eHomWhiskerRight V X.hom (G.obj Y.obj) := by
    simpa [insPhi, insPsi] using insIota_condition X Y
  have hB : insIota Y Z ≫ F.emap Y.obj Z.obj ≫ eHomWhiskerLeft V (F.obj Y.obj) Z.hom
      = insIota Y Z ≫ G.emap Y.obj Z.obj ≫ eHomWhiskerRight V Y.hom (G.obj Z.obj) := by
    simpa [insPhi, insPsi] using insIota_condition Y Z
  simp only [insPhi, insPsi, Category.assoc]
  rw [← Category.assoc (eComp V X.obj Y.obj Z.obj), F.emap_comp,
    ← Category.assoc (eComp V X.obj Y.obj Z.obj), G.emap_comp, Category.assoc, Category.assoc,
    eComp_eHomWhiskerLeft, eComp_eHomWhiskerRight,
    ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [hB, ← Category.comp_id (F.emap X.obj Y.obj),
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.id_tensorHom,
    ← eHom_whisker_mid, ← MonoidalCategory.tensorHom_id]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [hA]

/-- The composition of the inserter. -/
noncomputable def insComp (X Y Z : VIns F G) : insHom X Y ⊗ insHom Y Z ⟶ insHom X Z :=
  equalizer.lift ((insIota X Y ⊗ₘ insIota Y Z) ≫ eComp V X.obj Y.obj Z.obj) (insComp_cond X Y Z)

/-- The enriched composition of the inserter, composed with the inclusion, is the enriched
composition of the source. -/
@[reassoc (attr := simp)] lemma insComp_iota (X Y Z : VIns F G) :
    insComp X Y Z ≫ insIota X Z = (insIota X Y ⊗ₘ insIota Y Z) ≫ eComp V X.obj Y.obj Z.obj :=
  equalizer.lift_ι _ _

/-- Naming a morphism of the inserter. -/
noncomputable def insHomEquiv {X Y : VIns F G} : (X ⟶ Y) ≃ (𝟙_ V ⟶ insHom X Y) where
  toFun f := equalizer.lift (eHomEquiv V f.hom) (by
    rw [eHomEquiv_insPhi, eHomEquiv_insPsi, f.comm.symm])
  invFun u := ⟨(eHomEquiv V).symm (u ≫ insIota X Y), by
    apply (eHomEquiv V).injective
    rw [← eHomEquiv_insPsi, ← eHomEquiv_insPhi]
    simp only [Equiv.apply_symm_apply]
    rw [Category.assoc, Category.assoc, insIota_condition]⟩
  left_inv f := by
    apply CategoryTheory.Inserter.hom_ext
    exact congr((eHomEquiv V (C := A) (X := X.obj) (Y := Y.obj)).symm
      $(equalizerLift_insIota (eHomEquiv V f.hom) _)).trans
        ((eHomEquiv V (C := A) (X := X.obj) (Y := Y.obj)).symm_apply_apply f.hom)
  right_inv u := by
    refine insHom_ext ?_
    exact (equalizerLift_insIota (X := X) (Y := Y) _ _).trans
      ((eHomEquiv V (C := A) (X := X.obj) (Y := Y.obj)).apply_symm_apply (u ≫ insIota X Y))

/-- Naming a morphism of the inserter and then including into the hom-object of the source
is naming the underlying morphism. -/
@[simp] lemma insHomEquiv_iota {X Y : VIns F G} (f : X ⟶ Y) :
    insHomEquiv f ≫ insIota X Y = eHomEquiv V f.hom :=
  equalizer.lift_ι _ _

/-- The inserter of two `V`-functors is a `V`-category. -/
noncomputable instance vInsEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory V (VIns F G) where
  Hom := insHom
  id := insId
  comp := insComp
  id_comp X Y := by
    refine insHom_ext ?_
    rw [Category.assoc, Category.assoc, insComp_iota, Category.id_comp,
      ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      insId_iota, Category.id_comp, MonoidalCategory.tensorHom_def']
    simp only [Category.assoc]
    rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    simp
  comp_id X Y := by
    refine insHom_ext ?_
    rw [Category.assoc, Category.assoc, insComp_iota, Category.id_comp,
      ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      insId_iota, Category.id_comp, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    simp
  assoc W X Y Z := by
    refine insHom_ext ?_
    simp only [Category.assoc, insComp_iota]
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, insComp_iota, insComp_iota,
      Category.id_comp, Category.id_comp]
    have h₁ : ((insIota W X ⊗ₘ insIota X Y) ≫ eComp V W.obj X.obj Y.obj ⊗ₘ insIota Y Z)
        = ((insIota W X ⊗ₘ insIota X Y) ⊗ₘ insIota Y Z) ≫ (eComp V W.obj X.obj Y.obj ▷ _) := by
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id]
    have h₂ : (insIota W X ⊗ₘ (insIota X Y ⊗ₘ insIota Y Z) ≫ eComp V X.obj Y.obj Z.obj)
        = (insIota W X ⊗ₘ (insIota X Y ⊗ₘ insIota Y Z)) ≫ (_ ◁ eComp V X.obj Y.obj Z.obj) := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id]
    rw [h₁, h₂, Category.assoc, Category.assoc,
      ← MonoidalCategory.associator_inv_naturality_assoc, e_assoc]
  homEquiv := insHomEquiv
  homEquiv_id X := by
    refine insHom_ext ?_
    simp [eId, eHomEquiv_id]
  homEquiv_comp f g := by
    refine insHom_ext ?_
    simp only [eComp, Category.assoc, insComp_iota, insHomEquiv_iota]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, insHomEquiv_iota, insHomEquiv_iota]
    simpa [eComp] using eHomEquiv_comp V f.hom g.hom

/-- The enriched identity of the inserter is `insId`. -/
@[simp] lemma vIns_eId (X : VIns F G) : eId V X = insId X := rfl

/-- The enriched composition of the inserter is `insComp`. -/
@[simp] lemma vIns_eComp (X Y Z : VIns F G) : eComp V X Y Z = insComp X Y Z := rfl

/-- Naming a morphism of the inserter is `insHomEquiv`. -/
@[simp] lemma vIns_eHomEquiv {X Y : VIns F G} (f : X ⟶ Y) : eHomEquiv V f = insHomEquiv f := rfl

/-- Left whiskering in the inserter, followed by the inclusion of hom-objects. -/
lemma insIota_eHomWhiskerLeft (X : VIns F G) {Y Y' : VIns F G} (g : Y ⟶ Y') :
    eHomWhiskerLeft V X g ≫ insIota X Y' = insIota X Y ≫ eHomWhiskerLeft V X.obj g.hom := by
  dsimp [eHomWhiskerLeft]
  simp only [Category.assoc]
  rw [insComp_iota, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, insHomEquiv_iota]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [← MonoidalCategory.rightUnitor_inv_naturality_assoc]

/-- Right whiskering in the inserter, followed by the inclusion of hom-objects. -/
lemma insIota_eHomWhiskerRight {X X' : VIns F G} (f : X ⟶ X') (Y : VIns F G) :
    eHomWhiskerRight V f Y ≫ insIota X Y = insIota X' Y ≫ eHomWhiskerRight V f.hom Y.obj := by
  dsimp [eHomWhiskerRight]
  simp only [Category.assoc]
  rw [insComp_iota, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, insHomEquiv_iota]
  simp only [MonoidalCategory.tensorHom_def', Category.assoc]
  rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]

/-- Transporting the inclusion of hom-objects of the inserter along equalities of
objects. -/
lemma insIota_eqToHom {X X' Y Y' : VIns F G} (hX : X = X') (hY : Y = Y')
    (p : insHom X Y = insHom X' Y') (q : (X.obj ⟶[V] Y.obj) = (X'.obj ⟶[V] Y'.obj)) :
    eqToHom p ≫ insIota X' Y' = insIota X Y ≫ eqToHom q := by
  subst hX; subst hY; simp

/-! ## The universal properties -/

/-- The forgetful `V`-functor from the inserter. -/
noncomputable def vInsForget : VFunctor V (VIns F G) A where
  toFunctor := CategoryTheory.Inserter.proj F.toFunctor G.toFunctor
  emap X Y := insIota X Y
  emap_comp X Y Z := insComp_iota X Y Z
  emap_hom f := insHomEquiv_iota f

/-- The forgetful `V`-functor sends an object to its underlying object. -/
@[simp] lemma vInsForget_obj (X : VIns F G) : (vInsForget (F := F) (G := G)).obj X = X.obj := rfl

/-- The forgetful `V`-functor sends a morphism to its underlying morphism. -/
@[simp] lemma vInsForget_map {X Y : VIns F G} (f : X ⟶ Y) :
    (vInsForget (F := F) (G := G)).map f = f.hom := rfl

/-- The forgetful `V`-functor acts on hom-objects by the inclusion of the inserter's
hom-object into that of the source. -/
@[simp] lemma vInsForget_emap (X Y : VIns F G) :
    (vInsForget (F := F) (G := G)).emap X Y = insIota X Y := rfl

/-- The universal 2-cell of the inserter. -/
noncomputable def vInsCell :
    VNatTrans ((vInsForget (F := F) (G := G)).comp F) ((vInsForget (F := F) (G := G)).comp G) where
  app X := X.hom
  vnaturality X Y := by
    simpa [insPhi, insPsi, VFunctor.comp_toFunctor, VFunctor.comp_emap, VFunctor.comp_obj,
      VFunctor.comp_map, Category.assoc] using insIota_condition X Y

/-- The universal 2-cell of the inserter has component the structure morphism. -/
@[simp] lemma vInsCell_app (X : VIns F G) : (vInsCell (F := F) (G := G)).app X = X.hom := rfl

section Lift

variable {D : Type u₃} [Category.{w} D] [EnrichedOrdinaryCategory V D]

/-- The `V`-functor into the inserter induced by a `V`-functor `h` together with a 2-cell
`h ≫ F ⟶ h ≫ G`. -/
noncomputable def vInsLift (h : VFunctor V D A) (α : VNatTrans (h.comp F) (h.comp G)) :
    VFunctor V D (VIns F G) where
  toFunctor := CategoryTheory.Inserter.lift h.toFunctor (vInsLiftNat h α)
  emap X Y := equalizer.lift (h.emap X Y) (by
    simpa [insPhi, insPsi, VFunctor.comp_toFunctor, VFunctor.comp_emap, VFunctor.comp_obj,
      CategoryTheory.Inserter.lift_obj_obj,
      CategoryTheory.Inserter.lift_obj_hom, Category.assoc] using α.vnaturality X Y)
  emap_comp X Y Z := by
    refine insHom_ext ?_
    simp only [Category.assoc, insComp_iota, vIns_eComp]
    -- the objects of the lifted functor, as objects of the inserter
    let X' : VIns F G := CategoryTheory.Inserter.mk (obj := h.obj X) (α.app X)
    let Y' : VIns F G := CategoryTheory.Inserter.mk (obj := h.obj Y) (α.app Y)
    let Z' : VIns F G := CategoryTheory.Inserter.mk (obj := h.obj Z) (α.app Z)
    exact (Category.assoc _ _ _).trans
      ((whisker_eq _ (equalizerLift_insIota (X := X') (Y := Z') (h.emap X Z) _)).trans
        ((h.emap_comp X Y Z).trans ((eq_whisker (congrArg₂ (· ⊗ₘ ·)
          (equalizerLift_insIota (X := X') (Y := Y') (h.emap X Y) _)
          (equalizerLift_insIota (X := Y') (Y := Z') (h.emap Y Z) _)).symm _).trans
            (MonoidalCategory.tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm)))
  emap_hom {X Y} f := by
    refine insHom_ext ?_
    let X' : VIns F G := CategoryTheory.Inserter.mk (obj := h.obj X) (α.app X)
    let Y' : VIns F G := CategoryTheory.Inserter.mk (obj := h.obj Y) (α.app Y)
    exact (Category.assoc _ _ _).trans
      ((whisker_eq _ (equalizerLift_insIota (X := X') (Y := Y') (h.emap X Y) _)).trans
        ((h.emap_hom f).trans (insHomEquiv_iota (X := X') (Y := Y')
          ((CategoryTheory.Inserter.lift h.toFunctor (vInsLiftNat h α)).map f)).symm))

/-- The object component of the `V`-functor into the inserter. -/
@[simp] lemma vInsLift_obj (h : VFunctor V D A) (α : VNatTrans (h.comp F) (h.comp G)) (X : D) :
    (vInsLift h α).obj X = CategoryTheory.Inserter.mk (obj := h.obj X) (α.app X) := rfl

/-- The action on hom-objects of the `V`-functor into the inserter, followed by the
inclusion, is the original action. -/
@[simp] lemma vInsLift_emap_iota (h : VFunctor V D A) (α : VNatTrans (h.comp F) (h.comp G))
    (X Y : D) :
    (vInsLift h α).emap X Y ≫
        insIota (CategoryTheory.Inserter.mk (obj := h.obj X) (α.app X))
          (CategoryTheory.Inserter.mk (obj := h.obj Y) (α.app Y)) =
      h.emap X Y :=
  equalizerLift_insIota (X := (vInsLift h α).obj X) (Y := (vInsLift h α).obj Y)
    (h.emap X Y) (by
      simpa [insPhi, insPsi, VFunctor.comp_toFunctor, VFunctor.comp_emap, VFunctor.comp_obj,
        CategoryTheory.Inserter.lift_obj_obj,
      CategoryTheory.Inserter.lift_obj_hom, Category.assoc] using α.vnaturality X Y)

/-- The `V`-functor into the inserter, composed with the forgetful `V`-functor, is the
original `V`-functor. -/
lemma vInsLift_comp_forget (h : VFunctor V D A) (α : VNatTrans (h.comp F) (h.comp G)) :
    (vInsLift h α).comp vInsForget = h := by
  refine VFunctor.extHEq rfl ?_
  intro X Y
  exact heq_of_eq (vInsLift_emap_iota h α X Y)

/-- A functor into the inserter is the lift of its underlying functor when its
structure maps are the components of the specified transformation. -/
lemma vInsLift_eq_of_cell (k : VFunctor V D (VIns F G))
    (α : VNatTrans ((k.comp vInsForget).comp F) ((k.comp vInsForget).comp G))
    (hcell : ∀ X, (k.obj X).hom = α.app X) : k = vInsLift (k.comp vInsForget) α := by
  let l := vInsLift (k.comp vInsForget) α
  have hobj : k.toFunctor = l.toFunctor := by
    refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y u => ?_)
    · refine CategoryTheory.Inserter.obj_ext rfl ?_
      exact (hcell X).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
    · apply CategoryTheory.Inserter.hom_ext
      rw [CategoryTheory.Inserter.comp_hom, CategoryTheory.Inserter.comp_hom,
          CategoryTheory.Inserter.eqToHom_hom, CategoryTheory.Inserter.eqToHom_hom]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine VFunctor.ext' hobj fun X Y => insHom_ext ?_
  have hX : k.obj X = l.obj X := Functor.congr_obj hobj X
  have hY : k.obj Y = l.obj Y := Functor.congr_obj hobj Y
  have hι := insIota_eqToHom hX hY (congrArg₂ insHom hX hY) rfl
  exact (Category.assoc _ _ _).trans
    ((k.emap X Y ≫= hι.trans (Category.comp_id _)).trans
      (vInsLift_emap_iota (k.comp vInsForget) α X Y).symm)

end Lift

end

/-! ## The inserter in `CAT_V` -/

section

variable [HasEqualizers V] {a b : VCat.{w, v, max u w} V}

/-- The data of the strict inserter of a parallel pair of `V`-functors in `CAT_V`. -/
noncomputable def vCatInserterData (f g : a ⟶ b) : Inserter.StrictData f g where
  pt := VCat.of (VIns f g)
  u := vInsForget
  φ := vInsCell
  lift h α := vInsLift h α
  lift_u h α := vInsLift_comp_forget h α
  lift_φ h α := by
    refine VNatTrans.ext (funext fun X => ?_)
    simp only [vCat_vcomp_app, VNatTrans.eqToHom_app]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  lift_uniq k h α hu hφ := by
    subst hu
    have hcell : ∀ X, (k.obj X).hom = α.app X := by
      intro X
      have hX := congr(($hφ).app X)
      simp only [vCat_vcomp_app, VNatTrans.eqToHom_app] at hX
      exact hX.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact vInsLift_eq_of_cell k α hcell
  lift₂ := fun {x k₁ k₂} α H =>
    have hw : ∀ X : x.carrier, (k₁.obj X).hom ≫ g.map (α.app X)
        = f.map (α.app X) ≫ (k₂.obj X).hom := fun X => by
      have hX := congr(($H).app X)
      simp only [vCat_whiskerRight_app, vCat_vcomp_app,
        VNatTrans.eqToHom_app] at hX
      have hX : (𝟙 _ ≫ (k₁.obj X).hom ≫ 𝟙 _) ≫ g.map (α.app X) =
        f.map (α.app X) ≫ (𝟙 _ ≫ (k₂.obj X).hom ≫ 𝟙 _) := hX
      simp only [Category.id_comp, Category.comp_id] at hX
      exact hX.trans (f.map (α.app X) ≫= Category.comp_id (k₂.obj X).hom)
    { app := fun X => ⟨α.app X, (hw X).symm⟩
      vnaturality := fun X Y => by
        refine insHom_ext ?_
        let F₁ : VFunctor V _ (VIns f g) := k₁
        let F₂ : VFunctor V _ (VIns f g) := k₂
        let m (Z : x.carrier) : F₁.obj Z ⟶ F₂.obj Z := ⟨α.app Z, (hw Z).symm⟩
        rw [Category.assoc, Category.assoc, insIota_eHomWhiskerLeft, insIota_eHomWhiskerRight,
          ← Category.assoc, ← Category.assoc]
        exact α.vnaturality X Y }
  lift₂_u α H := VNatTrans.ext (funext fun _ => rfl)
  lift₂_uniq β γ h := VNatTrans.ext (funext fun X =>
    CategoryTheory.Inserter.hom_ext (congr(($h).app X)))

/-- **Inserters in `CAT_V`**: a parallel pair of `V`-functors has a strict inserter. -/
noncomputable def vCatInserter (f g : a ⟶ b) : Inserter f g :=
  (vCatInserterData f g).toInserter

end

end UlmerBialgebras
