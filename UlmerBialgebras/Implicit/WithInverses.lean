module

public import UlmerBialgebras.Sec3.Models.LaxCell
public import UlmerBialgebras.Sec3.Models.Oplax

/-!
# Formal inverses of transformation symbols

Adding to a 2-signature `Σ` a formal inverse of some of its transformation symbols, with the same
context and the source and target swapped, gives a 2-signature `Σ⁺`. A Σ-model in which those
symbols are interpreted by invertible 2-cells is a `Σ⁺`-model, with the inverses interpreting the
new symbols. The lax (and oplax) morphisms between two such models are the same for `Σ` and for
`Σ⁺`: the compatibility with a new symbol follows from the one with the old symbol by inverting
both sides.

The new symbol `.inr a` has the context, the type and the terms of `a` definitionally, so the
bijections keep the 1-cells and the structure 2-cells. The interpretations of a term for Σ and for
`Σ⁺` agree only up to an equality (`UlmerBialgebras.PreModel.withInverses_interp`), since
`UlmerBialgebras.PreModel.interp` recurses on the term; the interpretations of the transformation
symbols carry the matching `eqToHom`s. Strong morphisms correspond, since
strongness only asks for the structure 2-cells to be invertible, and so do the 2-cells between
morphisms (`UlmerBialgebras.LaxTwoCell` only mentions the function signature).

## Main results

* `UlmerBialgebras.TwoSig.withInverses`: the 2-signature `Σ⁺` with formal inverses of the
  transformation symbols in `A`.
* `UlmerBialgebras.Model.withInverses`: a Σ-model with the symbols of `A` invertible, as a
  `Σ⁺`-model.
* `UlmerBialgebras.LaxMor.withInversesEquiv`: the lax morphisms of Σ-models are those of the
  `Σ⁺`-models.
* `UlmerBialgebras.OplaxMor.withInversesEquiv`: the same for oplax morphisms.
* `UlmerBialgebras.LaxTwoCell.withInversesEquiv`: the 2-cells between lax morphisms are unchanged.
* `UlmerBialgebras.TwoSig.restrict`, `UlmerBialgebras.LaxMor.restrict`,
  `UlmerBialgebras.OplaxMor.restrict`: the restriction of a 2-signature along a map to its
  transformation symbols, and of the (op)lax morphisms of models along it.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions 3.3, 3.8, 3.10
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

/-- The 2-signature `Σ⁺` with a formal inverse `.inr a` for each transformation symbol `a` in `A`:
the same category and functor symbols, and `.inr a` has the context and type of `a`, with source
and target swapped. -/
abbrev TwoSig.withInverses (Sg : TwoSig) (A : Sg.Tr → Prop) : TwoSig where
  toFunSig := Sg.toFunSig
  Tr := Sg.Tr ⊕ {a // A a}
  trn
    | .inl a => Sg.trn a
    | .inr a => Sg.trn a.1
  trt
    | .inl a => Sg.trt a
    | .inr a => Sg.trt a.1
  trty
    | .inl a => Sg.trty a
    | .inr a => Sg.trty a.1
  trsrc
    | .inl a => Sg.trsrc a
    | .inr a => Sg.trtgt a.1
  trtgt
    | .inl a => Sg.trtgt a
    | .inr a => Sg.trsrc a.1

variable {Obj : Type u} [Bicategory.{w, v} Obj] [HasChosenFinProducts.{u, v, w} Obj]
variable {Sg : TwoSig} {A : Sg.Tr → Prop}

/-- A pre-model of `Σ` is a pre-model of `Σ⁺`: both only use the function signature. -/
abbrev PreModel.withInverses (M : PreModel Sg Obj) (A : Sg.Tr → Prop) :
    PreModel (Sg.withInverses A) Obj :=
  ⟨M.obj, M.fn⟩

namespace PreModel

variable (M : PreModel Sg Obj)

/-- The interpretation of a term is the same for `Σ` and `Σ⁺`. It is an equality and not a
definitional one: `PreModel.interp` recurses on the term. -/
lemma withInverses_interp {V : Type*} {vty : V → Sg.Cat} {x : Obj}
    (ρ : ∀ v, x ⟶ M.obj (vty v)) {c : Sg.Cat} (t : Trm Sg.toFunSig vty c) :
    (M.withInverses A).interp ρ t = M.interp ρ t := by
  induction t with
  | var v => rfl
  | app B args ih =>
      rw [interp_app, interp_app]
      exact congrArg (fun g => (M.P B).lift g ≫ M.fn B) (funext ih)

/-- `appCell` is the same for `Σ` and `Σ⁺`. -/
lemma withInverses_appCell (B : Sg.Fun) {x : Obj} {g g' : ∀ i, x ⟶ M.obj (Sg.art B i)}
    (γ : ∀ i, g i ⟶ g' i) : (M.withInverses A).appCell B γ = M.appCell B γ := rfl

end PreModel

/-- A Σ-model in which the symbols of `A` are invertible, as a `Σ⁺`-model: the new symbol `.inr a`
is interpreted by the inverse of the interpretation of `a`. -/
noncomputable abbrev Model.withInverses (M : Model Sg Obj) (A : Sg.Tr → Prop)
    (hA : ∀ a, A a → IsIso (M.tr a)) : Model (Sg.withInverses A) Obj where
  toPreModel := M.toPreModel.withInverses A
  tr
    | .inl a => eqToHom (M.toPreModel.withInverses_interp _ _) ≫ M.tr a ≫
        eqToHom (M.toPreModel.withInverses_interp _ _).symm
    | .inr a => eqToHom (M.toPreModel.withInverses_interp _ _) ≫
        @inv _ _ _ _ (M.tr a.1) (hA a.1 a.2) ≫ eqToHom (M.toPreModel.withInverses_interp _ _).symm

namespace Model

variable [Bicategory.Strict Obj]

/-- The interpretation of a transformation symbol at any environment is invertible when it is
at the generic environment. -/
instance trAt_isIso (M : Model Sg Obj) (a : Sg.Tr) [IsIso (M.tr a)] {x : Obj}
    (ρ : ∀ i, x ⟶ M.obj (Sg.trt a i)) : IsIso (M.trAt a ρ) := by
  rw [trAt]; infer_instance

variable (M : Model Sg Obj) (hA : ∀ a, A a → IsIso (M.tr a))

/-- The interpretation of `.inl a` in `Σ⁺`, at any environment, is that of `a`. -/
lemma withInverses_trAt_inl (a : Sg.Tr) {x : Obj}
    (ρ : ∀ i, x ⟶ (M.withInverses A hA).obj ((Sg.withInverses A).trt (.inl a) i)) :
    (M.withInverses A hA).trAt (.inl a) ρ =
      eqToHom (M.toPreModel.withInverses_interp _ _) ≫ M.trAt a ρ ≫
        eqToHom (M.toPreModel.withInverses_interp _ _).symm := by
  rw [trAt_eq_eqToHom, trAt_eq_eqToHom]
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom,
    Bicategory.whiskerLeft_eqToHom]
  simp

/-- The interpretation of `.inr a` in `Σ⁺`, at any environment, is the inverse of that of `a`. -/
lemma withInverses_trAt_inr (a : {a // A a}) [IsIso (M.tr a.1)] {x : Obj}
    (ρ : ∀ i, x ⟶ (M.withInverses A hA).obj ((Sg.withInverses A).trt (.inr a) i)) :
    (M.withInverses A hA).trAt (.inr a) ρ =
      eqToHom (M.toPreModel.withInverses_interp _ _) ≫ inv (M.trAt a.1 ρ) ≫
        eqToHom (M.toPreModel.withInverses_interp _ _).symm := by
  simp only [trAt_eq_eqToHom]
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom,
    Bicategory.whiskerLeft_eqToHom]
  simp [Bicategory.inv_whiskerLeft]

end Model

namespace LaxData

variable {M N : PreModel Sg Obj}

/-- The data of a lax morphism of Σ-models, read for the `Σ⁺`-models. -/
abbrev withInverses (F : LaxData M N) (A : Sg.Tr → Prop) :
    LaxData (M.withInverses A) (N.withInverses A) :=
  ⟨F.cell, F.str⟩

/-- The data of a lax morphism of `Σ⁺`-models, read for the Σ-models. -/
abbrev ofWithInverses (F : LaxData (M.withInverses A) (N.withInverses A)) : LaxData M N :=
  ⟨F.cell, F.str⟩

/-- Reading lax data of `Σ⁺`-models for Σ and back gives the same data. -/
lemma withInverses_ofWithInverses (F : LaxData (M.withInverses A) (N.withInverses A)) :
    F.ofWithInverses.withInverses A = F := rfl

/-- The structure 2-cells of a lax morphism are the same for `Σ` and `Σ⁺`. -/
lemma withInverses_strAt (F : LaxData M N) (B : Sg.Fun) {x : Obj}
    (g : ∀ i, x ⟶ M.obj (Sg.art B i)) : (F.withInverses A).strAt B g = F.strAt B g := rfl

/-- The comparison 2-cells of a lax morphism are the same for `Σ` and `Σ⁺`, up to the
identification of the interpretations. -/
lemma withInverses_eta (F : LaxData M N) {V : Type*} {vty : V → Sg.Cat} {x : Obj}
    (ρ : ∀ v, x ⟶ M.obj (vty v)) {c : Sg.Cat} (t : Trm Sg.toFunSig vty c) :
    (F.withInverses A).eta ρ t =
      eqToHom (N.withInverses_interp _ t) ≫ F.eta ρ t ≫
        eqToHom (by rw [M.withInverses_interp ρ t]) := by
  induction t with
  | var v => simp [eta]
  | app B args ih =>
      rw [eta_app, eta_app, PreModel.appCell_congr (N.withInverses A) B ih,
        ← PreModel.appCell_comp, ← PreModel.appCell_comp, PreModel.appCell_eqToHom,
        PreModel.appCell_eqToHom,
        strAt_congr (F.withInverses A) B (fun i => (M.withInverses_interp ρ (args i)).symm)]
      simp only [Category.assoc, eqToHom_trans_assoc, PreModel.withInverses_appCell,
        withInverses_strAt]
      congr 2
      rw [eqToHom_refl, Category.id_comp]

end LaxData

namespace LaxMor

variable {M N : Model Sg Obj} (hM : ∀ a, A a → IsIso (M.tr a)) (hN : ∀ a, A a → IsIso (N.tr a))
variable [Bicategory.Strict Obj]

/-- A lax morphism of Σ-models, as a lax morphism of the `Σ⁺`-models. -/
def withInverses (F : LaxMor M N) : LaxMor (M.withInverses A hM) (N.withInverses A hN) where
  toLaxData := F.toLaxData.withInverses A
  tr_compat a' := by
    cases a' with
    | inl a =>
        rw [Model.withInverses_trAt_inl N hN a, LaxData.withInverses_eta, LaxData.withInverses_eta]
        simp only [Model.withInverses, Bicategory.comp_whiskerRight,
          Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
        rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp,
          reassoc_of% (F.tr_compat a)]
    | inr a =>
        have := hM a.1 a.2
        have := hN a.1 a.2
        have key : inv (N.trAt a.1 fun i => (M.Pctx a.1).π i ≫ F.cell (Sg.trt a.1 i)) ≫
            F.eta (M.Pctx a.1).π (Sg.trsrc a.1) =
              F.eta (M.Pctx a.1).π (Sg.trtgt a.1) ≫ (inv (M.tr a.1) ▷ F.cell (Sg.trty a.1)) := by
          rw [← Bicategory.inv_whiskerRight, IsIso.inv_comp_eq, ← Category.assoc,
            IsIso.eq_comp_inv]
          exact (F.tr_compat a.1).symm
        rw [Model.withInverses_trAt_inr N hN a, LaxData.withInverses_eta,
          LaxData.withInverses_eta]
        simp only [Model.withInverses, Bicategory.comp_whiskerRight,
          Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
        rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, reassoc_of% key]

/-- A lax morphism of `Σ⁺`-models, as a lax morphism of the Σ-models. -/
def ofWithInverses (F : LaxMor (M.withInverses A hM) (N.withInverses A hN)) : LaxMor M N where
  toLaxData := F.toLaxData.ofWithInverses
  tr_compat a := by
    have h := F.tr_compat (.inl a)
    rw [← LaxData.withInverses_ofWithInverses F.toLaxData, Model.withInverses_trAt_inl N hN a,
      LaxData.withInverses_eta, LaxData.withInverses_eta] at h
    simp only [Model.withInverses, Bicategory.comp_whiskerRight,
      Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc] at h
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, cancel_epi] at h
    simp only [← Category.assoc] at h
    exact (cancel_mono _).1 h

/-- The lax morphisms of Σ-models in which the symbols of `A` are invertible are the lax
morphisms of the `Σ⁺`-models, with the same 1-cells and structure 2-cells. In particular a lax
morphism is strong for `Σ` if and only if it is strong for `Σ⁺`. -/
def withInversesEquiv : LaxMor M N ≃ LaxMor (M.withInverses A hM) (N.withInverses A hN) where
  toFun F := F.withInverses hM hN
  invFun F := ofWithInverses hM hN F
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection `withInversesEquiv` keeps the 1-cells. -/
@[simp] lemma withInversesEquiv_cell (F : LaxMor M N) (c : Sg.Cat) :
    (withInversesEquiv hM hN F).cell c = F.cell c := rfl

/-- The bijection `withInversesEquiv` keeps the structure 2-cells. -/
@[simp] lemma withInversesEquiv_str (F : LaxMor M N) (B : Sg.Fun) :
    (withInversesEquiv hM hN F).str B = F.str B := rfl

end LaxMor

namespace LaxTwoCell

variable {M N : PreModel Sg Obj}

/-- The 2-cells between lax morphisms are the same for `Σ` and `Σ⁺`: they only mention the
function signature. -/
def withInversesEquiv (H H' : LaxData M N) (A : Sg.Tr → Prop) :
    LaxTwoCell H H' ≃ LaxTwoCell (H.withInverses A) (H'.withInverses A) where
  toFun γ := ⟨γ.app, γ.str_compat⟩
  invFun γ := ⟨γ.app, γ.str_compat⟩
  left_inv _ := rfl
  right_inv _ := rfl

end LaxTwoCell

namespace OplaxData

variable {M N : PreModel Sg Obj}

/-- The data of an oplax morphism of Σ-models, read for the `Σ⁺`-models. -/
abbrev withInverses (F : OplaxData M N) (A : Sg.Tr → Prop) :
    OplaxData (M.withInverses A) (N.withInverses A) :=
  ⟨F.cell, F.str⟩

/-- The data of an oplax morphism of `Σ⁺`-models, read for the Σ-models. -/
abbrev ofWithInverses (F : OplaxData (M.withInverses A) (N.withInverses A)) : OplaxData M N :=
  ⟨F.cell, F.str⟩

/-- Reading oplax data of `Σ⁺`-models for Σ and back gives the same data. -/
lemma withInverses_ofWithInverses (F : OplaxData (M.withInverses A) (N.withInverses A)) :
    F.ofWithInverses.withInverses A = F := rfl

/-- The structure 2-cells of an oplax morphism are the same for `Σ` and `Σ⁺`. -/
lemma withInverses_strAt (F : OplaxData M N) (B : Sg.Fun) {x : Obj}
    (g : ∀ i, x ⟶ M.obj (Sg.art B i)) : (F.withInverses A).strAt B g = F.strAt B g := rfl

/-- The comparison 2-cells of an oplax morphism are the same for `Σ` and `Σ⁺`, up to the
identification of the interpretations. -/
lemma withInverses_eta (F : OplaxData M N) {V : Type*} {vty : V → Sg.Cat} {x : Obj}
    (ρ : ∀ v, x ⟶ M.obj (vty v)) {c : Sg.Cat} (t : Trm Sg.toFunSig vty c) :
    (F.withInverses A).eta ρ t =
      eqToHom (by rw [M.withInverses_interp ρ t]) ≫ F.eta ρ t ≫
        eqToHom (N.withInverses_interp _ t).symm := by
  induction t with
  | var v => simp [eta]
  | app B args ih =>
      rw [eta_app, eta_app, PreModel.appCell_congr (N.withInverses A) B ih,
        ← PreModel.appCell_comp, ← PreModel.appCell_comp, PreModel.appCell_eqToHom,
        PreModel.appCell_eqToHom,
        strAt_congr (F.withInverses A) B (fun i => (M.withInverses_interp ρ (args i)).symm)]
      simp only [Category.assoc, eqToHom_trans_assoc, PreModel.withInverses_appCell,
        withInverses_strAt]
      congr 1
      rw [eqToHom_refl, Category.id_comp]

end OplaxData

namespace OplaxMor

variable {M N : Model Sg Obj} (hM : ∀ a, A a → IsIso (M.tr a)) (hN : ∀ a, A a → IsIso (N.tr a))
variable [Bicategory.Strict Obj]

/-- An oplax morphism of Σ-models, as an oplax morphism of the `Σ⁺`-models. -/
def withInverses (F : OplaxMor M N) : OplaxMor (M.withInverses A hM) (N.withInverses A hN) where
  toOplaxData := F.toOplaxData.withInverses A
  tr_compat a' := by
    cases a' with
    | inl a =>
        rw [Model.withInverses_trAt_inl N hN a, OplaxData.withInverses_eta,
          OplaxData.withInverses_eta]
        simp only [Model.withInverses, Bicategory.comp_whiskerRight,
          Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
        rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp,
          reassoc_of% (F.tr_compat a)]
    | inr a =>
        have := hM a.1 a.2
        have := hN a.1 a.2
        have key : (inv (M.tr a.1) ▷ F.cell (Sg.trty a.1)) ≫
            F.eta (M.Pctx a.1).π (Sg.trsrc a.1) =
              F.eta (M.Pctx a.1).π (Sg.trtgt a.1) ≫
                inv (N.trAt a.1 fun i => (M.Pctx a.1).π i ≫ F.cell (Sg.trt a.1 i)) := by
          rw [← Bicategory.inv_whiskerRight, IsIso.inv_comp_eq, ← Category.assoc,
            IsIso.eq_comp_inv]
          exact (F.tr_compat a.1).symm
        rw [Model.withInverses_trAt_inr N hN a, OplaxData.withInverses_eta,
          OplaxData.withInverses_eta]
        simp only [Model.withInverses, Bicategory.comp_whiskerRight,
          Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
        rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, reassoc_of% key]

/-- An oplax morphism of `Σ⁺`-models, as an oplax morphism of the Σ-models. -/
def ofWithInverses (F : OplaxMor (M.withInverses A hM) (N.withInverses A hN)) : OplaxMor M N where
  toOplaxData := F.toOplaxData.ofWithInverses
  tr_compat a := by
    have h := F.tr_compat (.inl a)
    rw [← OplaxData.withInverses_ofWithInverses F.toOplaxData,
      Model.withInverses_trAt_inl N hN a, OplaxData.withInverses_eta,
      OplaxData.withInverses_eta] at h
    simp only [Model.withInverses, Bicategory.comp_whiskerRight,
      Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc] at h
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, cancel_epi] at h
    simp only [← Category.assoc] at h
    exact (cancel_mono _).1 h

/-- The oplax morphisms of Σ-models in which the symbols of `A` are invertible are the oplax
morphisms of the `Σ⁺`-models, with the same 1-cells and structure 2-cells. -/
def withInversesEquiv : OplaxMor M N ≃ OplaxMor (M.withInverses A hM) (N.withInverses A hN) where
  toFun F := F.withInverses hM hN
  invFun F := ofWithInverses hM hN F
  left_inv _ := rfl
  right_inv _ := rfl

end OplaxMor

/-! ## Restricting a 2-signature to some of its transformation symbols -/

/-- The 2-signature with the category and functor symbols of `Sg` and the transformation symbols
`T`, each `a : T` having the context and terms of `ι a`. -/
abbrev TwoSig.restrict (Sg : TwoSig) {T : Type*} (ι : T → Sg.Tr) : TwoSig where
  toFunSig := Sg.toFunSig
  Tr := T
  trn a := Sg.trn (ι a)
  trt a := Sg.trt (ι a)
  trty a := Sg.trty (ι a)
  trsrc a := Sg.trsrc (ι a)
  trtgt a := Sg.trtgt (ι a)

section Restrict

variable {T : Type*} (ι : T → Sg.Tr)

/-- A pre-model of `Sg` is a pre-model of `Sg.restrict ι`. -/
abbrev PreModel.restrict (M : PreModel Sg Obj) : PreModel (Sg.restrict ι) Obj :=
  ⟨M.obj, M.fn⟩

/-- The interpretation of a term is the same for `Sg` and `Sg.restrict ι`. -/
lemma PreModel.restrict_interp (M : PreModel Sg Obj) {V : Type*} {vty : V → Sg.Cat} {x : Obj}
    (ρ : ∀ v, x ⟶ M.obj (vty v)) {c : Sg.Cat} (t : Trm Sg.toFunSig vty c) :
    (M.restrict ι).interp ρ t = M.interp ρ t := by
  induction t with
  | var v => rfl
  | app B args ih =>
      rw [interp_app, interp_app]
      exact congrArg (fun g => (M.P B).lift g ≫ M.fn B) (funext ih)

/-- `appCell` is the same for `Sg` and `Sg.restrict ι`. -/
lemma PreModel.restrict_appCell (M : PreModel Sg Obj) (B : Sg.Fun) {x : Obj}
    {g g' : ∀ i, x ⟶ M.obj (Sg.art B i)} (γ : ∀ i, g i ⟶ g' i) :
    (M.restrict ι).appCell B γ = M.appCell B γ := rfl

/-- A Σ-model as a model of `Sg.restrict ι`: the symbol `a` is interpreted as `ι a`. -/
abbrev Model.restrict (M : Model Sg Obj) : Model (Sg.restrict ι) Obj where
  obj := M.obj
  fn := M.fn
  tr a := eqToHom (M.toPreModel.restrict_interp ι _ _) ≫ M.tr (ι a) ≫
    eqToHom (M.toPreModel.restrict_interp ι _ _).symm

variable [Bicategory.Strict Obj] in
/-- The interpretation of `a` in `Sg.restrict ι`, at any environment, is that of `ι a`. -/
lemma Model.restrict_trAt (M : Model Sg Obj) (a : T) {x : Obj}
    (ρ : ∀ i, x ⟶ (M.restrict ι).obj ((Sg.restrict ι).trt a i)) :
    (M.restrict ι).trAt a ρ =
      eqToHom (M.toPreModel.restrict_interp ι _ _) ≫ M.trAt (ι a) ρ ≫
        eqToHom (M.toPreModel.restrict_interp ι _ _).symm := by
  rw [trAt_eq_eqToHom, trAt_eq_eqToHom]
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom,
    Bicategory.whiskerLeft_eqToHom]
  simp

/-- The data of a lax morphism of Σ-models, read for `Sg.restrict ι`. -/
abbrev LaxData.restrict {M N : PreModel Sg Obj} (F : LaxData M N) :
    LaxData (M.restrict ι) (N.restrict ι) :=
  ⟨F.cell, F.str⟩

/-- The comparison 2-cells of a lax morphism are the same for `Sg` and `Sg.restrict ι`, up to the
identification of the interpretations. -/
lemma LaxData.restrict_eta {M N : PreModel Sg Obj} (F : LaxData M N) {V : Type*}
    {vty : V → Sg.Cat} {x : Obj} (ρ : ∀ v, x ⟶ M.obj (vty v)) {c : Sg.Cat}
    (t : Trm Sg.toFunSig vty c) :
    (F.restrict ι).eta ρ t =
      eqToHom (N.restrict_interp ι _ t) ≫ F.eta ρ t ≫
        eqToHom (by rw [M.restrict_interp ι ρ t]) := by
  induction t with
  | var v => simp [eta]
  | app B args ih =>
      rw [eta_app, eta_app, PreModel.appCell_congr (N.restrict ι) B ih,
        ← PreModel.appCell_comp, ← PreModel.appCell_comp, PreModel.appCell_eqToHom,
        PreModel.appCell_eqToHom,
        strAt_congr (F.restrict ι) B (fun i => (M.restrict_interp ι ρ (args i)).symm)]
      simp only [Category.assoc, eqToHom_trans_assoc, PreModel.restrict_appCell]
      congr 2
      rw [eqToHom_refl, Category.id_comp]
      rfl

/-- The data of an oplax morphism of Σ-models, read for `Sg.restrict ι`. -/
abbrev OplaxData.restrict {M N : PreModel Sg Obj} (F : OplaxData M N) :
    OplaxData (M.restrict ι) (N.restrict ι) :=
  ⟨F.cell, F.str⟩

/-- The comparison 2-cells of an oplax morphism are the same for `Sg` and `Sg.restrict ι`, up to
the identification of the interpretations. -/
lemma OplaxData.restrict_eta {M N : PreModel Sg Obj} (F : OplaxData M N) {V : Type*}
    {vty : V → Sg.Cat} {x : Obj} (ρ : ∀ v, x ⟶ M.obj (vty v)) {c : Sg.Cat}
    (t : Trm Sg.toFunSig vty c) :
    (F.restrict ι).eta ρ t =
      eqToHom (by rw [M.restrict_interp ι ρ t]) ≫ F.eta ρ t ≫
        eqToHom (N.restrict_interp ι _ t).symm := by
  induction t with
  | var v => simp [eta]
  | app B args ih =>
      rw [eta_app, eta_app, PreModel.appCell_congr (N.restrict ι) B ih,
        ← PreModel.appCell_comp, ← PreModel.appCell_comp, PreModel.appCell_eqToHom,
        PreModel.appCell_eqToHom,
        strAt_congr (F.restrict ι) B (fun i => (M.restrict_interp ι ρ (args i)).symm)]
      simp only [Category.assoc, eqToHom_trans_assoc, PreModel.restrict_appCell]
      congr 1
      rw [eqToHom_refl, Category.id_comp]
      rfl

variable [Bicategory.Strict Obj] in
/-- A lax morphism of Σ-models is a lax morphism of the models of `Sg.restrict ι`. -/
def LaxMor.restrict {M N : Model Sg Obj} (F : LaxMor M N) :
    LaxMor (M.restrict ι) (N.restrict ι) where
  toLaxData := F.toLaxData.restrict ι
  tr_compat a := by
    rw [Model.restrict_trAt ι N a, LaxData.restrict_eta ι F.toLaxData _ (Sg.trtgt (ι a)),
      LaxData.restrict_eta ι F.toLaxData _ (Sg.trsrc (ι a))]
    simp only [Model.restrict, Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
      Category.assoc, eqToHom_trans_assoc]
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp,
      reassoc_of% (F.tr_compat (ι a))]

variable [Bicategory.Strict Obj] in
/-- An oplax morphism of Σ-models is an oplax morphism of the models of `Sg.restrict ι`. -/
def OplaxMor.restrict {M N : Model Sg Obj} (F : OplaxMor M N) :
    OplaxMor (M.restrict ι) (N.restrict ι) where
  toOplaxData := F.toOplaxData.restrict ι
  tr_compat a := by
    rw [Model.restrict_trAt ι N a, OplaxData.restrict_eta ι F.toOplaxData _ (Sg.trtgt (ι a)),
      OplaxData.restrict_eta ι F.toOplaxData _ (Sg.trsrc (ι a))]
    simp only [Model.restrict, Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
      Category.assoc, eqToHom_trans_assoc]
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp,
      reassoc_of% (F.tr_compat (ι a))]

end Restrict

end UlmerBialgebras
