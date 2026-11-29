module

public import UlmerBialgebras.Proofs.Sec2.Support.TwoFun
public import UlmerBialgebras.Paper.Sec3DefsPsFun
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict 2-functors as pseudofunctors (Example 3.12, G4)

A strict 2-functor `F : A → K` between strict bicategories is a pseudofunctor with identity
compositors (`StrictTwoFunctor.toPsd`).

## Main results

* `UlmerBialgebras.Paper.TwoFun.StrictTwoFunctor.toPsd`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Examples 3.4, 3.9, 3.12
-/

@[expose] public section

universe u v w ua va wa

namespace UlmerBialgebras.Paper.TwoFun

open CategoryTheory

variable {A : Type ua} [Bicategory.{wa, va} A] [Bicategory.Strict A]
variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K]

namespace StrictTwoFunctor

variable (F : StrictTwoFunctor K A)

omit [Bicategory.Strict K] in
/-- A strict 2-functor sends `eqToHom` 2-cells to `eqToHom` 2-cells. -/
lemma map₂_eqToHom {a b : A} {f g : a ⟶ b} (h : f = g) :
    F.map₂ (eqToHom h) = eqToHom (congrArg F.map h) := by
  subst h
  simp [F.map₂_id]

/-- A strict 2-functor as a strict pseudofunctor. -/
def toStrictPsd : StrictPseudofunctor A K :=
  StrictPseudofunctor.mk' {
    obj := F.obj
    map := F.map
    map₂ := F.map₂
    map₂_id := F.map₂_id
    map₂_comp := F.map₂_comp
    map_id := F.map_id
    map_comp := F.map_comp
    map₂_whisker_left := F.map₂_whiskerLeft
    map₂_whisker_right := F.map₂_whiskerRight
    map₂_left_unitor := fun f => by
      simp [Bicategory.Strict.leftUnitor_eqToIso, map₂_eqToHom]
    map₂_right_unitor := fun f => by
      simp [Bicategory.Strict.rightUnitor_eqToIso, map₂_eqToHom]
    map₂_associator := fun f g h => by
      simp [Bicategory.Strict.associator_eqToIso, map₂_eqToHom] }

/-- A strict 2-functor as a pseudofunctor: the compositors are `eqToIso`. -/
abbrev toPsd : Pseudofunctor A K where
  obj := F.obj
  map := F.map
  map₂ := F.map₂
  map₂_id := F.map₂_id
  map₂_comp := F.map₂_comp
  mapId a := eqToIso (F.map_id a)
  mapComp f g := eqToIso (F.map_comp f g)
  map₂_whisker_left := F.toStrictPsd.map₂_whisker_left
  map₂_whisker_right := F.toStrictPsd.map₂_whisker_right
  map₂_associator := F.toStrictPsd.map₂_associator
  map₂_left_unitor := F.toStrictPsd.map₂_left_unitor
  map₂_right_unitor := F.toStrictPsd.map₂_right_unitor

end StrictTwoFunctor

/-! ## Lax transformations -/

section Lax

variable {F G : StrictTwoFunctor K A}

/-- A lax natural transformation of strict 2-functors as a lax transformation of the
pseudofunctors. -/
def LaxNat.toLaxTrans (σ : LaxNat F G) : Lax.LaxTrans F.toPsd.toLax G.toPsd.toLax where
  app := σ.app
  naturality f := σ.nat f
  naturality_naturality η := (σ.nat_cell η).symm
  naturality_id a := by
    simp [σ.nat_id, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  naturality_comp f g := by
    rw [σ.nat_comp]
    simp [Bicategory.Strict.associator_eqToIso]

/-- A lax transformation of the pseudofunctors as a lax natural transformation of the strict
2-functors. -/
def LaxNat.ofLaxTrans (τ : Lax.LaxTrans F.toPsd.toLax G.toPsd.toLax) : LaxNat F G where
  app := τ.app
  nat f := τ.naturality f
  nat_cell η := (τ.naturality_naturality η).symm
  nat_comp f g := by
    have h := τ.naturality_comp f g
    simp only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapComp, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
      Bicategory.eqToHom_whiskerRight, eqToHom_trans] at h
    rw [(eqToHom_comp_iff _ _ _).1 h]
    simp
  nat_id a := by
    have h := τ.naturality_id a
    simp only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.eqToHom_whiskerRight, eqToHom_trans] at h
    rw [(eqToHom_comp_iff _ _ _).1 h]
    simp

/-- Lax natural transformations of strict 2-functors are the lax transformations of the
pseudofunctors. -/
def LaxNat.equivLaxTrans : LaxNat F G ≃ Lax.LaxTrans F.toPsd.toLax G.toPsd.toLax where
  toFun := LaxNat.toLaxTrans
  invFun := LaxNat.ofLaxTrans
  left_inv _ := rfl
  right_inv _ := rfl

/-- Modifications of lax natural transformations are the modifications of the lax
transformations. -/
def LaxModif.equivModification (σ τ : LaxNat F G) :
    LaxModif σ τ ≃ Lax.LaxTrans.Modification σ.toLaxTrans τ.toLaxTrans where
  toFun Γ := ⟨Γ.app, Γ.naturality⟩
  invFun Γ := ⟨Γ.app, Γ.naturality⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Lax

/-! ## Oplax transformations -/

section Oplax

variable {F G : StrictTwoFunctor K A}

/-- An oplax natural transformation of strict 2-functors as an oplax transformation of the
pseudofunctors. -/
def OplaxNat.toOplaxTrans (σ : OplaxNat F G) : Lax.OplaxTrans F.toPsd.toLax G.toPsd.toLax where
  app := σ.app
  naturality f := σ.nat f
  naturality_naturality η := σ.nat_cell η
  naturality_id a := by
    simp [σ.nat_id, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  naturality_comp f g := by
    rw [σ.nat_comp]
    simp [Bicategory.Strict.associator_eqToIso]

/-- An oplax transformation of the pseudofunctors as an oplax natural transformation of the
strict 2-functors. -/
def OplaxNat.ofOplaxTrans (τ : Lax.OplaxTrans F.toPsd.toLax G.toPsd.toLax) : OplaxNat F G where
  app := τ.app
  nat f := τ.naturality f
  nat_cell η := τ.naturality_naturality η
  nat_comp f g := by
    have h := τ.naturality_comp f g
    simp only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapComp, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
      Bicategory.eqToHom_whiskerRight, eqToHom_trans] at h
    rw [(eqToHom_comp_iff _ _ _).1 h]
    simp
  nat_id a := by
    have h := τ.naturality_id a
    simp only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.eqToHom_whiskerRight, eqToHom_trans] at h
    rw [(eqToHom_comp_iff _ _ _).1 h]
    simp

/-- Oplax natural transformations of strict 2-functors are the oplax transformations of the
pseudofunctors. -/
def OplaxNat.equivOplaxTrans : OplaxNat F G ≃ Lax.OplaxTrans F.toPsd.toLax G.toPsd.toLax where
  toFun := OplaxNat.toOplaxTrans
  invFun := OplaxNat.ofOplaxTrans
  left_inv _ := rfl
  right_inv _ := rfl

/-- Modifications of oplax natural transformations are the modifications of the oplax
transformations. -/
def OplaxModif.equivModification (σ τ : OplaxNat F G) :
    OplaxModif σ τ ≃ Lax.OplaxTrans.Modification σ.toOplaxTrans τ.toOplaxTrans where
  toFun Γ := ⟨Γ.app, Γ.naturality⟩
  invFun Γ := ⟨Γ.app, Γ.naturality⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Oplax

/-! ## The models over the two signatures -/

section Models

variable [HasChosenFinProducts.{u, v, w} K]

/-- On a composite, the transformation cell of the pseudofunctor underlying a strict 2-functor is
the strict one. -/
lemma psModel_tr_comp (F : StrictTwoFunctor K A) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    PsFun.trCell F.toPsd (.comp f g) = F.trCell (.comp f g) := by
  simp only [PsFun.trCell, PsFun.trCellComp, StrictTwoFunctor.trCell, eqToIso.hom,
    Bicategory.whiskerLeft_eqToHom]
  exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans _ _)

/-- On an identity, the transformation cell of the pseudofunctor underlying a strict 2-functor is
the strict one. -/
lemma psModel_tr_unit (F : StrictTwoFunctor K A) (a : A) :
    PsFun.trCell F.toPsd (.unit a) = F.trCell (.unit a) := by
  simp only [PsFun.trCell, PsFun.trCellUnit, StrictTwoFunctor.trCell, eqToIso.hom,
    Bicategory.whiskerLeft_eqToHom]
  exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans _ _)

variable {F G : StrictTwoFunctor K A}

/-- A lax morphism `M_F → M_G` over `Σ_A` of the strict 2-category `A` as a lax morphism over
`Σ_A` of `A` as a bicategory. -/
def laxMorToPs (m : LaxMor F.model G.model) :
    LaxMor (PsFun.model F.toPsd) (PsFun.model G.toPsd) where
  cell := m.cell
  str := m.str
  tr_compat a := by
    cases a with
    | cell η => exact m.tr_compat (.cell η)
    | comp f g =>
      simp only [Model.trAt]
      rw [psModel_tr_comp F f g, psModel_tr_comp G f g]
      exact m.tr_compat (.comp f g)
    | unit a =>
      simp only [Model.trAt]
      rw [psModel_tr_unit F a, psModel_tr_unit G a]
      exact m.tr_compat (.unit a)

/-- A lax morphism over `Σ_A` of the bicategory `A` as a lax morphism over `Σ_A` of the strict
2-category `A`. -/
def laxMorOfPs (m : LaxMor (PsFun.model F.toPsd) (PsFun.model G.toPsd)) :
    LaxMor F.model G.model where
  cell := m.cell
  str := m.str
  tr_compat a := by
    cases a with
    | cell η => exact m.tr_compat (.cell η)
    | comp f g =>
      have h := m.tr_compat (.comp f g)
      simp only [Model.trAt] at h
      rw [psModel_tr_comp F f g, psModel_tr_comp G f g] at h
      exact h
    | unit a =>
      have h := m.tr_compat (.unit a)
      simp only [Model.trAt] at h
      rw [psModel_tr_unit F a, psModel_tr_unit G a] at h
      exact h

/-- Lax morphisms `M_F → M_G` over the two forms of `Σ_A` agree. -/
def laxMorEquiv : LaxMor F.model G.model ≃ LaxMor (PsFun.model F.toPsd) (PsFun.model G.toPsd) where
  toFun := laxMorToPs
  invFun := laxMorOfPs
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transformations of lax morphisms over the two forms of `Σ_A` agree. -/
def laxTwoCellEquiv (m m' : LaxMor F.model G.model) :
    LaxTwoCell (laxMorToPs m).toLaxData (laxMorToPs m').toLaxData ≃
      LaxTwoCell m.toLaxData m'.toLaxData where
  toFun Γ := ⟨Γ.app, Γ.str_compat⟩
  invFun Γ := ⟨Γ.app, Γ.str_compat⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An oplax morphism `M_F → M_G` over `Σ_A` of the strict 2-category `A` as an oplax morphism
over `Σ_A` of `A` as a bicategory. -/
def oplaxMorToPs (m : OplaxMor F.model G.model) :
    OplaxMor (PsFun.model F.toPsd) (PsFun.model G.toPsd) where
  cell := m.cell
  str := m.str
  tr_compat a := by
    cases a with
    | cell η => exact m.tr_compat (.cell η)
    | comp f g =>
      simp only [Model.trAt]
      rw [psModel_tr_comp F f g, psModel_tr_comp G f g]
      exact m.tr_compat (.comp f g)
    | unit a =>
      simp only [Model.trAt]
      rw [psModel_tr_unit F a, psModel_tr_unit G a]
      exact m.tr_compat (.unit a)

/-- An oplax morphism over `Σ_A` of the bicategory `A` as an oplax morphism over `Σ_A` of the
strict 2-category `A`. -/
def oplaxMorOfPs (m : OplaxMor (PsFun.model F.toPsd) (PsFun.model G.toPsd)) :
    OplaxMor F.model G.model where
  cell := m.cell
  str := m.str
  tr_compat a := by
    cases a with
    | cell η => exact m.tr_compat (.cell η)
    | comp f g =>
      have h := m.tr_compat (.comp f g)
      simp only [Model.trAt] at h
      rw [psModel_tr_comp F f g, psModel_tr_comp G f g] at h
      exact h
    | unit a =>
      have h := m.tr_compat (.unit a)
      simp only [Model.trAt] at h
      rw [psModel_tr_unit F a, psModel_tr_unit G a] at h
      exact h

/-- Oplax morphisms `M_F → M_G` over the two forms of `Σ_A` agree. -/
def oplaxMorEquiv :
    OplaxMor F.model G.model ≃ OplaxMor (PsFun.model F.toPsd) (PsFun.model G.toPsd) where
  toFun := oplaxMorToPs
  invFun := oplaxMorOfPs
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transformations of oplax morphisms over the two forms of `Σ_A` agree. -/
def oplaxTwoCellEquiv (m m' : OplaxMor F.model G.model) :
    OplaxTwoCell (oplaxMorToPs m).toOplaxData (oplaxMorToPs m').toOplaxData ≃
      OplaxTwoCell m.toOplaxData m'.toOplaxData where
  toFun Γ := ⟨Γ.app, Γ.str_compat⟩
  invFun Γ := ⟨Γ.app, Γ.str_compat⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Models

end UlmerBialgebras.Paper.TwoFun
