module

public import Foundations.CategoryTheory.Monoidal.OplaxBraided
public import UlmerBialgebras.Proofs.Sec6.SMonLax
public import Companion.Proofs.Support.ModelEvalOplax

/-!
# Morphisms of `Σ_SMon`-models are symmetric monoidal functors

Let `C` and `D` be symmetric monoidal categories, with their `Σ_SMon`-models `smonModel C` and
`smonModel D` in `CAT` (`UlmerBialgebras/Paper/Sec3DefsLoc.lean`,
`UlmerBialgebras/Paper/Sec6DefsLoc.lean`). A lax morphism of `Σ_SMon`-models (Definition 3.10)
consists of a functor `F : C ⥤ D` and structure 2-cells for the two functor symbols, `μ : F X ⊗ F Y
⟶ F (X ⊗ Y)` for `⊗` and `ε : 𝟙_ D ⟶ F (𝟙_ C)` for `I`. Its compatibility with the associator and
the unitors is the lax monoidal structure, and its compatibility with the symmetry is the braiding
condition. So the lax morphisms `C → D` are the lax braided functors. Dually, an oplax morphism has
structure 2-cells `δ : F (X ⊗ Y) ⟶ F X ⊗ F Y` and `η : F (𝟙_ C) ⟶ 𝟙_ D`, and the oplax morphisms `C
→ D` are the oplax braided functors.

## Main results

* `UlmerBialgebras.Paper.Loc.laxBraidedOfLaxMor`: the lax braided structure on the functor of a lax
  morphism of `Σ_SMon`-models.
* `UlmerBialgebras.Paper.Loc.smonLaxEquiv`: lax braided functors `C ⥤ D` correspond to lax
  morphisms `smonModel C → smonModel D`.
* `UlmerBialgebras.Paper.Loc.smonLaxEquiv_strong_iff`: under this correspondence the strong
  morphisms are the lax braided functors with invertible `μ` and `ε`, that is the braided strong
  monoidal functors.
* `UlmerBialgebras.Paper.Loc.smonOplaxMor`: an oplax braided functor `C ⥤ D` as an oplax morphism
  of `Σ_SMon`-models.
* `UlmerBialgebras.Paper.Loc.oplaxBraidedOfOplaxMor`: the oplax braided structure on the functor of
  an oplax morphism of `Σ_SMon`-models.
* `UlmerBialgebras.Paper.Loc.smonOplaxEquiv`: oplax braided functors `C ⥤ D` correspond to oplax
  morphisms `smonModel C → smonModel D`.
* `UlmerBialgebras.Paper.Loc.smonOplaxEquiv_strong_iff`: under this correspondence the oplax
  morphisms with invertible structure 2-cells are the oplax braided functors with invertible `δ`
  and `η`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definition 3.10
  and Examples 3.19
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-! ## Points of the product categories of `Σ_SMon` -/

/-- A pair of morphisms as a morphism of `∀ _ : Fin 2, C`. -/
def pairHom {X X' Y Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (![X, X'] : ∀ _ : Fin 2, C) ⟶ ![Y, Y'] := fun i =>
  Fin.cases (motive := fun i => (![X, X'] : ∀ _ : Fin 2, C) i ⟶ (![Y, Y'] : ∀ _ : Fin 2, C) i) f
    (fun j => Fin.cases (motive := fun j : Fin 1 =>
        (![X, X'] : ∀ _ : Fin 2, C) j.succ ⟶ (![Y, Y'] : ∀ _ : Fin 2, C) j.succ) g
      (fun k => k.elim0) j) i

/-! ## The lax data of a lax morphism of `Σ_SMon`-models -/

section LaxData

variable (L : LaxData (smonModel C).toPreModel (smonModel D).toPreModel)

/-- The underlying functor of lax data of `Σ_SMon`-models. -/
abbrev laxFun : C ⥤ D := (L.cell ()).toFunctor

/-- The tensorator of lax data of `Σ_SMon`-models: the component of the structure 2-cell of `⊗` at
`(X, Y)`. -/
def laxMu (X Y : C) : (laxFun L).obj X ⊗ (laxFun L).obj Y ⟶ (laxFun L).obj (X ⊗ Y) :=
  (L.str .tens).toNatTrans.app ![X, Y]

/-- The unit morphism of lax data of `Σ_SMon`-models: the component of the structure 2-cell of `I`.
-/
def laxEps : 𝟙_ D ⟶ (laxFun L).obj (𝟙_ C) :=
  (L.str .unit).toNatTrans.app ![]

/-- Every component of the structure 2-cell of `⊗` is a component of `laxMu`. -/
lemma str_tens_app
    (q : ∀ i : Fin (SigEx.smonSig.arn SigEx.MonFun.tens),
      ((smonModel C).obj (SigEx.smonSig.art SigEx.MonFun.tens i) : Type u)) :
    (L.str .tens).toNatTrans.app q = laxMu L (q 0) (q 1) :=
  eq_of_heq (congr_arg_heq (L.str .tens).toNatTrans.app (by funext i; fin_cases i <;> rfl))

/-- Every component of the structure 2-cell of `I` is `laxEps`. -/
lemma str_unit_app
    (q : ∀ i : Fin (SigEx.smonSig.arn SigEx.MonFun.unit),
      ((smonModel C).obj (SigEx.smonSig.art SigEx.MonFun.unit i) : Type u)) :
    (L.str .unit).toNatTrans.app q = laxEps L :=
  eq_of_heq (congr_arg_heq (L.str .unit).toNatTrans.app (funext fun i => i.elim0))

/-- The naturality of `laxMu`, in both variables. -/
lemma laxMu_natural {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    ((laxFun L).map f ⊗ₘ (laxFun L).map g) ≫ laxMu L Y Y' =
      laxMu L X X' ≫ (laxFun L).map (f ⊗ₘ g) :=
  (L.str .tens).toNatTrans.naturality (pairHom f g)

variable {V : Type} {vty : V → SigEx.smonSig.Cat} {x : Cat.{v, u}}
  (ρ : ∀ v, x ⟶ (smonModel C).obj (vty v))

/-- Evaluating `eta` on a tensor term tensors the evaluations at the factors and postcomposes with
`laxMu`. -/
lemma laxEta_tens_app (a b : Trm SigEx.smonSig.toFunSig vty ()) (p : x) :
    (L.eta ρ (SigEx.monTens a b)).toNatTrans.app p =
      CategoryStruct.comp (obj := D)
        (MonoidalCategoryStruct.tensorHom (C := D)
          ((L.eta ρ a).toNatTrans.app p) ((L.eta ρ b).toNatTrans.app p))
        (laxMu L (((smonModel C).interp ρ a).toFunctor.obj p)
          (((smonModel C).interp ρ b).toFunctor.obj p)) :=
  (ModelEval.cat_eta_app_app L ρ SigEx.MonFun.tens ![a, b] p).trans
    ((smonModel_fn_tens_map D _ =≫ _).trans (_ ≫= str_tens_app L _))

/-- Evaluating `eta` on the unit term gives `laxEps`. -/
lemma laxEta_unit_app (p : x) :
    (L.eta ρ SigEx.monUnit).toNatTrans.app p = laxEps L :=
  (ModelEval.cat_eta_app_app L ρ SigEx.MonFun.unit (fun i => i.elim0) p).trans
    ((smonModel_fn_unit_map D _ =≫ _).trans ((Category.id_comp _).trans (str_unit_app L _)))

/-- Evaluating `eta` on a binary tensor of variables gives `laxMu`. -/
lemma laxEta_tens_var_var (i j : V) (p : x) :
    (L.eta ρ (SigEx.monTens (Trm.var i) (Trm.var j))).toNatTrans.app p =
      laxMu L ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p) := by
  rw [laxEta_tens_app, ModelEval.cat_eta_var_app, ModelEval.cat_eta_var_app]
  exact (id_tensorHom_id _ _ =≫ _).trans (Category.id_comp _)

/-- Evaluating `eta` on `I ⊗ x`. -/
lemma laxEta_tens_unit_var (i : V) (p : x) :
    (L.eta ρ (SigEx.monTens SigEx.monUnit (Trm.var i))).toNatTrans.app p =
      (laxEps L ▷ (laxFun L).obj ((ρ i).toFunctor.obj p)) ≫
        laxMu L (𝟙_ C) ((ρ i).toFunctor.obj p) := by
  rw [laxEta_tens_app, laxEta_unit_app, ModelEval.cat_eta_var_app]
  exact tensorHom_id _ _ =≫ _

/-- Evaluating `eta` on `x ⊗ I`. -/
lemma laxEta_tens_var_unit (i : V) (p : x) :
    (L.eta ρ (SigEx.monTens (Trm.var i) SigEx.monUnit)).toNatTrans.app p =
      ((laxFun L).obj ((ρ i).toFunctor.obj p) ◁ laxEps L) ≫
        laxMu L ((ρ i).toFunctor.obj p) (𝟙_ C) := by
  rw [laxEta_tens_app, ModelEval.cat_eta_var_app, laxEta_unit_app]
  exact id_tensorHom _ _ =≫ _

/-- Evaluating `eta` on `x ⊗ (y ⊗ z)`. -/
lemma laxEta_tens_var_tens (i j k : V) (p : x) :
    (L.eta ρ
        (SigEx.monTens (Trm.var i) (SigEx.monTens (Trm.var j) (Trm.var k)))).toNatTrans.app p =
      ((laxFun L).obj ((ρ i).toFunctor.obj p) ◁
          laxMu L ((ρ j).toFunctor.obj p) ((ρ k).toFunctor.obj p)) ≫
        laxMu L ((ρ i).toFunctor.obj p)
          (MonoidalCategoryStruct.tensorObj (C := C)
            ((ρ j).toFunctor.obj p) ((ρ k).toFunctor.obj p)) := by
  rw [laxEta_tens_app, ModelEval.cat_eta_var_app, laxEta_tens_var_var]
  exact id_tensorHom _ _ =≫ _

/-- Evaluating `eta` on `(x ⊗ y) ⊗ z`. -/
lemma laxEta_tens_tens_var (i j k : V) (p : x) :
    (L.eta ρ
        (SigEx.monTens (SigEx.monTens (Trm.var i) (Trm.var j)) (Trm.var k))).toNatTrans.app p =
      (laxMu L ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p) ▷
          (laxFun L).obj ((ρ k).toFunctor.obj p)) ≫
        laxMu L (MonoidalCategoryStruct.tensorObj (C := C)
            ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p))
          ((ρ k).toFunctor.obj p) := by
  rw [laxEta_tens_app, laxEta_tens_var_var, ModelEval.cat_eta_var_app]
  exact tensorHom_id _ _ =≫ _

end LaxData

/-! ## The source and target terms of the coherence symbols -/

/-- The source term of the associator symbol: `(x□y)□z`. -/
lemma smonSig_trsrc_assoc : SigEx.smonSig.trsrc .assoc =
    SigEx.monTens (SigEx.monTens (.var 0) (.var 1)) (.var 2) := rfl

/-- The target term of the associator symbol: `x□(y□z)`. -/
lemma smonSig_trtgt_assoc : SigEx.smonSig.trtgt .assoc =
    SigEx.monTens (.var 0) (SigEx.monTens (.var 1) (.var 2)) := rfl

/-- The source term of the left unitor symbol: `I□x`. -/
lemma smonSig_trsrc_lunit : SigEx.smonSig.trsrc .lunit = SigEx.monTens SigEx.monUnit (.var 0) :=
  rfl

/-- The target term of the left unitor symbol: `x`. -/
lemma smonSig_trtgt_lunit : SigEx.smonSig.trtgt .lunit = .var 0 := rfl

/-- The source term of the right unitor symbol: `x□I`. -/
lemma smonSig_trsrc_runit : SigEx.smonSig.trsrc .runit = SigEx.monTens (.var 0) SigEx.monUnit :=
  rfl

/-- The target term of the right unitor symbol: `x`. -/
lemma smonSig_trtgt_runit : SigEx.smonSig.trtgt .runit = .var 0 := rfl

/-- The source term of the inverse left unitor symbol: `x`. -/
lemma smonSig_trsrc_lunitInv : SigEx.smonSig.trsrc .lunitInv = .var 0 := rfl

/-- The target term of the inverse left unitor symbol: `I□x`. -/
lemma smonSig_trtgt_lunitInv :
    SigEx.smonSig.trtgt .lunitInv = SigEx.monTens SigEx.monUnit (.var 0) := rfl

/-- The source term of the inverse right unitor symbol: `x`. -/
lemma smonSig_trsrc_runitInv : SigEx.smonSig.trsrc .runitInv = .var 0 := rfl

/-- The target term of the inverse right unitor symbol: `x□I`. -/
lemma smonSig_trtgt_runitInv :
    SigEx.smonSig.trtgt .runitInv = SigEx.monTens (.var 0) SigEx.monUnit := rfl

/-- The source term of the symmetry symbol: `x□y`. -/
lemma smonSig_trsrc_sym : SigEx.smonSig.trsrc .sym = SigEx.monTens (.var 0) (.var 1) := rfl

/-- The target term of the symmetry symbol: `y□x`. -/
lemma smonSig_trtgt_sym : SigEx.smonSig.trtgt .sym = SigEx.monTens (.var 1) (.var 0) := rfl

/-! ## From a lax morphism to a lax braided functor -/

section LaxMor

variable (G : LaxMor (smonModel C) (smonModel D))

/-- The compatibility of a lax morphism with a transformation symbol, at a point. -/
lemma laxMor_tr_app (a : SigEx.SMonTr) (p : ((smonModel C).Pctx a).pt) :
    ((smonModel D).trAt a
          (fun i => ((smonModel C).Pctx a).π i ≫ G.cell (SigEx.smonSig.trt a i))).toNatTrans.app p ≫
        (G.eta ((smonModel C).Pctx a).π (SigEx.smonSig.trtgt a)).toNatTrans.app p =
      (G.eta ((smonModel C).Pctx a).π (SigEx.smonSig.trsrc a)).toNatTrans.app p ≫
        (G.cell (SigEx.smonSig.trty a)).toFunctor.map (((smonModel C).tr a).toNatTrans.app p) := by
  have h := congr(($(G.tr_compat a)).toNatTrans.app p)
  simpa only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerRight_app] using h

/-- The associativity of `laxMu`, from the compatibility with the associator. -/
lemma laxMor_assoc (X Y Z : C) :
    (laxMu G.toLaxData X Y ⊗ₘ 𝟙 ((laxFun G.toLaxData).obj Z)) ≫ laxMu G.toLaxData (X ⊗ Y) Z ≫
        (laxFun G.toLaxData).map (α_ X Y Z).hom =
      (α_ ((laxFun G.toLaxData).obj X) ((laxFun G.toLaxData).obj Y)
          ((laxFun G.toLaxData).obj Z)).hom ≫
        (𝟙 ((laxFun G.toLaxData).obj X) ⊗ₘ laxMu G.toLaxData Y Z) ≫
          laxMu G.toLaxData X (Y ⊗ Z) := by
  let p : ((smonModel C).Pctx .assoc).pt := ![X, Y, Z]
  have h := laxMor_tr_app G .assoc p
  simp only [smonSig_trsrc_assoc, smonSig_trtgt_assoc] at h
  rw [smonModel_trAt_assoc_app, laxEta_tens_var_tens, laxEta_tens_tens_var,
    smonModel_tr_assoc_app] at h
  rw [tensorHom_id, id_tensorHom, ← Category.assoc]
  exact h.symm

/-- The left unitality of `laxMu` and `laxEps`, from the compatibility with the left unitor. -/
lemma laxMor_left_unitality (X : C) :
    (λ_ ((laxFun G.toLaxData).obj X)).hom =
      (laxEps G.toLaxData ⊗ₘ 𝟙 ((laxFun G.toLaxData).obj X)) ≫ laxMu G.toLaxData (𝟙_ C) X ≫
        (laxFun G.toLaxData).map (λ_ X).hom := by
  let p : ((smonModel C).Pctx .lunit).pt := ![X]
  have h := laxMor_tr_app G .lunit p
  simp only [smonSig_trsrc_lunit, smonSig_trtgt_lunit] at h
  rw [smonModel_trAt_lunit_app, ModelEval.cat_eta_var_app, laxEta_tens_unit_var,
    smonModel_tr_lunit_app] at h
  rw [tensorHom_id, ← Category.assoc]
  exact (Category.comp_id _).symm.trans h

/-- The right unitality of `laxMu` and `laxEps`, from the compatibility with the right unitor. -/
lemma laxMor_right_unitality (X : C) :
    (ρ_ ((laxFun G.toLaxData).obj X)).hom =
      (𝟙 ((laxFun G.toLaxData).obj X) ⊗ₘ laxEps G.toLaxData) ≫ laxMu G.toLaxData X (𝟙_ C) ≫
        (laxFun G.toLaxData).map (ρ_ X).hom := by
  let p : ((smonModel C).Pctx .runit).pt := ![X]
  have h := laxMor_tr_app G .runit p
  simp only [smonSig_trsrc_runit, smonSig_trtgt_runit] at h
  rw [smonModel_trAt_runit_app, ModelEval.cat_eta_var_app, laxEta_tens_var_unit,
    smonModel_tr_runit_app] at h
  rw [id_tensorHom, ← Category.assoc]
  exact (Category.comp_id _).symm.trans h

/-- The compatibility of `laxMu` with the symmetry. -/
lemma laxMor_braided (X Y : C) :
    laxMu G.toLaxData X Y ≫ (laxFun G.toLaxData).map (β_ X Y).hom =
      (β_ ((laxFun G.toLaxData).obj X) ((laxFun G.toLaxData).obj Y)).hom ≫
        laxMu G.toLaxData Y X := by
  let p : ((smonModel C).Pctx .sym).pt := ![X, Y]
  have h := laxMor_tr_app G .sym p
  simp only [smonSig_trsrc_sym, smonSig_trtgt_sym] at h
  rw [smonModel_trAt_sym_app, laxEta_tens_var_var, laxEta_tens_var_var,
    smonModel_tr_sym_app] at h
  exact h.symm

/-- **The lax braided structure of a lax morphism of `Σ_SMon`-models**, on its underlying functor:
`μ` and `ε` are the components of the structure 2-cells. -/
@[instance_reducible]
def laxBraidedOfLaxMor : (laxFun G.toLaxData).LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom (F := laxFun G.toLaxData) (laxEps G.toLaxData)
    (laxMu G.toLaxData) (laxMu_natural G.toLaxData) (laxMor_assoc G) (laxMor_left_unitality G)
    (laxMor_right_unitality G)
  braided := laxMor_braided G

end LaxMor

/-! ## Lax morphisms of `Σ_SMon`-models are lax braided functors -/

/-- Two lax morphisms of `Σ_SMon`-models are equal if they have the same functor and the same
`laxMu` and `laxEps`. -/
lemma laxMor_ext {G G' : LaxMor (smonModel C) (smonModel D)} (hc : G.cell () = G'.cell ())
    (hμ : ∀ X Y : C, HEq (laxMu G.toLaxData X Y) (laxMu G'.toLaxData X Y))
    (hε : HEq (laxEps G.toLaxData) (laxEps G'.toLaxData)) : G = G' := by
  obtain ⟨⟨cell, str⟩, h⟩ := G
  obtain ⟨⟨cell', str'⟩, h'⟩ := G'
  obtain rfl : cell = cell' := funext fun _ => hc
  obtain rfl : str = str' := by
    funext B
    cases B with
    | tens =>
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun q => ?_))
      exact (str_tens_app ⟨cell, str⟩ q).trans
        ((eq_of_heq (hμ _ _)).trans (str_tens_app ⟨cell, str'⟩ q).symm)
    | unit =>
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun q => ?_))
      exact (str_unit_app ⟨cell, str⟩ q).trans
        ((eq_of_heq hε).trans (str_unit_app ⟨cell, str'⟩ q).symm)
  rfl

/-- **Lax morphisms of `Σ_SMon`-models are lax braided functors.** A lax braided functor `F` goes to
the lax morphism `smonLaxMor F`, whose structure 2-cells are `μ` and `ε`; a lax morphism goes to its
functor, with the lax braided structure `laxBraidedOfLaxMor`. -/
def smonLaxEquiv : LaxBraidedFunctor C D ≃ LaxMor (smonModel C) (smonModel D) where
  toFun F := smonLaxMor F.toFunctor
  invFun G := { toFunctor := laxFun G.toLaxData, laxBraided := laxBraidedOfLaxMor G }
  left_inv _ := rfl
  right_inv _ := laxMor_ext rfl (fun _ _ => HEq.rfl) HEq.rfl

/-- The lax morphism of a lax braided functor has the functor itself as its 1-cell. -/
@[simp] lemma smonLaxEquiv_cell (F : LaxBraidedFunctor C D) :
    (smonLaxEquiv F).cell () = F.toFunctor.toCatHom := rfl

/-- The structure 2-cell of `⊗` of the lax morphism of a lax braided functor has components `μ`. -/
lemma smonLaxEquiv_laxMu (F : LaxBraidedFunctor C D) (X Y : C) :
    laxMu (smonLaxEquiv F).toLaxData X Y = μ F.toFunctor X Y := rfl

/-- The structure 2-cell of `I` of the lax morphism of a lax braided functor has component `ε`. -/
lemma smonLaxEquiv_laxEps (F : LaxBraidedFunctor C D) :
    laxEps (smonLaxEquiv F).toLaxData = ε F.toFunctor := rfl

/-- The lax braided functor of a lax morphism has the 1-cell of the morphism as its functor. -/
@[simp] lemma smonLaxEquiv_symm_toFunctor (G : LaxMor (smonModel C) (smonModel D)) :
    (smonLaxEquiv.symm G).toFunctor = (G.cell ()).toFunctor := rfl

/-- **Strong morphisms of `Σ_SMon`-models are braided strong monoidal functors**: under
`smonLaxEquiv`, the strong morphisms are the lax braided functors with invertible `μ` and `ε`. -/
theorem smonLaxEquiv_strong_iff (F : LaxBraidedFunctor C D) :
    (∀ B, IsIso ((smonLaxEquiv F).str B)) ↔
      IsIso (ε F.toFunctor) ∧ ∀ X Y : C, IsIso (μ F.toFunctor X Y) := by
  constructor
  · intro h
    refine ⟨?_, fun X Y => ?_⟩
    · have := h .unit
      have : IsIso ((smonLaxEquiv F).str .unit).toNatTrans :=
        inferInstanceAs (IsIso (asIso ((smonLaxEquiv F).str .unit)).hom.toNatTrans)
      exact NatIso.isIso_app_of_isIso ((smonLaxEquiv F).str .unit).toNatTrans ![]
    · have := h .tens
      have : IsIso ((smonLaxEquiv F).str .tens).toNatTrans :=
        inferInstanceAs (IsIso (asIso ((smonLaxEquiv F).str .tens)).hom.toNatTrans)
      exact NatIso.isIso_app_of_isIso ((smonLaxEquiv F).str .tens).toNatTrans ![X, Y]
  · rintro ⟨hε, hμ⟩ B
    cases B with
    | tens =>
      have : ∀ X : Fin 2 → C, IsIso (((smonLaxEquiv F).str .tens).toNatTrans.app X) :=
        fun X => hμ (X 0) (X 1)
      have : IsIso ((smonLaxEquiv F).str .tens).toNatTrans :=
        @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this
      exact (Cat.Hom.isoMk (asIso ((smonLaxEquiv F).str .tens).toNatTrans)).isIso_hom
    | unit =>
      have : ∀ X : Fin 0 → C, IsIso (((smonLaxEquiv F).str .unit).toNatTrans.app X) :=
        fun _ => hε
      have : IsIso ((smonLaxEquiv F).str .unit).toNatTrans :=
        @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this
      exact (Cat.Hom.isoMk (asIso ((smonLaxEquiv F).str .unit).toNatTrans)).isIso_hom

/-- The braided strong monoidal structure on the functor of a strong morphism of `Σ_SMon`-models:
the lax braided structure `laxBraidedOfLaxMor`, whose `μ` and `ε` are invertible. -/
@[instance_reducible]
noncomputable def braidedOfStrong (G : LaxMor (smonModel C) (smonModel D))
    (hG : ∀ B, IsIso (G.str B)) : (laxFun G.toLaxData).Braided :=
  letI := laxBraidedOfLaxMor G
  have h := (smonLaxEquiv_strong_iff (smonLaxEquiv.symm G)).1 (by
    rw [Equiv.apply_symm_apply]
    exact hG)
  haveI : IsIso (ε (laxFun G.toLaxData)) := h.1
  haveI : ∀ X Y, IsIso (μ (laxFun G.toLaxData) X Y) := h.2
  { toMonoidal := Functor.Monoidal.ofLaxMonoidal (laxFun G.toLaxData)
    braided := (laxBraidedOfLaxMor G).braided }

/-! ## The oplax data of an oplax morphism of `Σ_SMon`-models -/

section OplaxData

variable (O : OplaxData (smonModel C).toPreModel (smonModel D).toPreModel)

/-- The underlying functor of oplax data of `Σ_SMon`-models. -/
abbrev oplaxFun : C ⥤ D := (O.cell ()).toFunctor

/-- The cotensorator of oplax data of `Σ_SMon`-models: the component of the structure 2-cell of `⊗`
at `(X, Y)`. -/
def oplaxDelta (X Y : C) : (oplaxFun O).obj (X ⊗ Y) ⟶ (oplaxFun O).obj X ⊗ (oplaxFun O).obj Y :=
  (O.str .tens).toNatTrans.app ![X, Y]

/-- The counit of oplax data of `Σ_SMon`-models: the component of the structure 2-cell of `I`. -/
def oplaxEta : (oplaxFun O).obj (𝟙_ C) ⟶ 𝟙_ D :=
  (O.str .unit).toNatTrans.app ![]

/-- Every component of the oplax structure 2-cell of `⊗` is a component of `oplaxDelta`. -/
lemma oplax_str_tens_app
    (q : ∀ i : Fin (SigEx.smonSig.arn SigEx.MonFun.tens),
      ((smonModel C).obj (SigEx.smonSig.art SigEx.MonFun.tens i) : Type u)) :
    (O.str .tens).toNatTrans.app q = oplaxDelta O (q 0) (q 1) :=
  eq_of_heq (congr_arg_heq (O.str .tens).toNatTrans.app
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

/-- Every component of the oplax structure 2-cell of `I` is `oplaxEta`. -/
lemma oplax_str_unit_app
    (q : ∀ i : Fin (SigEx.smonSig.arn SigEx.MonFun.unit),
      ((smonModel C).obj (SigEx.smonSig.art SigEx.MonFun.unit i) : Type u)) :
    (O.str .unit).toNatTrans.app q = oplaxEta O :=
  eq_of_heq (congr_arg_heq (O.str .unit).toNatTrans.app (funext fun i => i.elim0))

/-- The naturality of `oplaxDelta`, in both variables. -/
lemma oplaxDelta_natural {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (oplaxFun O).map (f ⊗ₘ g) ≫ oplaxDelta O Y Y' =
      oplaxDelta O X X' ≫ ((oplaxFun O).map f ⊗ₘ (oplaxFun O).map g) :=
  (O.str .tens).toNatTrans.naturality (pairHom f g)

/-- The naturality of `oplaxDelta` in the first variable. -/
lemma oplaxDelta_natural_left {X Y : C} (f : X ⟶ Y) (X' : C) :
    oplaxDelta O X X' ≫ (oplaxFun O).map f ▷ (oplaxFun O).obj X' =
      (oplaxFun O).map (f ▷ X') ≫ oplaxDelta O Y X' := by
  have h := oplaxDelta_natural O f (𝟙 X')
  rw [(oplaxFun O).map_id, tensorHom_id, tensorHom_id] at h
  exact h.symm

/-- The naturality of `oplaxDelta` in the second variable. -/
lemma oplaxDelta_natural_right {X Y : C} (X' : C) (f : X ⟶ Y) :
    oplaxDelta O X' X ≫ (oplaxFun O).obj X' ◁ (oplaxFun O).map f =
      (oplaxFun O).map (X' ◁ f) ≫ oplaxDelta O X' Y := by
  have h := oplaxDelta_natural O (𝟙 X') f
  rw [(oplaxFun O).map_id, id_tensorHom, id_tensorHom] at h
  exact h.symm

variable {V : Type} {vty : V → SigEx.smonSig.Cat} {x : Cat.{v, u}}
  (ρ : ∀ v, x ⟶ (smonModel C).obj (vty v))

/-- Evaluating the oplax `eta` on a tensor term precomposes the tensor of the evaluations at the
factors with `oplaxDelta`. -/
lemma oplaxData_eta_tens_app (a b : Trm SigEx.smonSig.toFunSig vty ()) (p : x) :
    (O.eta ρ (SigEx.monTens a b)).toNatTrans.app p =
      CategoryStruct.comp (obj := D)
        (oplaxDelta O (((smonModel C).interp ρ a).toFunctor.obj p)
          (((smonModel C).interp ρ b).toFunctor.obj p))
        (MonoidalCategoryStruct.tensorHom (C := D)
          ((O.eta ρ a).toNatTrans.app p) ((O.eta ρ b).toNatTrans.app p)) :=
  (ModelEval.cat_oplax_eta_app_app O ρ SigEx.MonFun.tens ![a, b] p).trans
    ((oplax_str_tens_app O _ =≫ _).trans (_ ≫= smonModel_fn_tens_map D _))

/-- Evaluating the oplax `eta` on the unit term gives `oplaxEta`. -/
lemma oplaxData_eta_unit_app (p : x) :
    (O.eta ρ SigEx.monUnit).toNatTrans.app p = oplaxEta O :=
  (ModelEval.cat_oplax_eta_app_app O ρ SigEx.MonFun.unit (fun i => i.elim0) p).trans
    ((_ ≫= smonModel_fn_unit_map D _).trans ((Category.comp_id _).trans (oplax_str_unit_app O _)))

/-- Evaluating the oplax `eta` on a binary tensor of variables gives `oplaxDelta`. -/
lemma oplaxData_eta_tens_var_var (i j : V) (p : x) :
    (O.eta ρ (SigEx.monTens (Trm.var i) (Trm.var j))).toNatTrans.app p =
      oplaxDelta O ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p) := by
  rw [oplaxData_eta_tens_app, ModelEval.cat_oplax_eta_var_app, ModelEval.cat_oplax_eta_var_app]
  exact (_ ≫= id_tensorHom_id _ _).trans (Category.comp_id _)

/-- Evaluating the oplax `eta` on `I ⊗ x`. -/
lemma oplaxData_eta_tens_unit_var (i : V) (p : x) :
    (O.eta ρ (SigEx.monTens SigEx.monUnit (Trm.var i))).toNatTrans.app p =
      oplaxDelta O (𝟙_ C) ((ρ i).toFunctor.obj p) ≫
        (oplaxEta O ▷ (oplaxFun O).obj ((ρ i).toFunctor.obj p)) := by
  rw [oplaxData_eta_tens_app, oplaxData_eta_unit_app, ModelEval.cat_oplax_eta_var_app]
  exact _ ≫= tensorHom_id _ _

/-- Evaluating the oplax `eta` on `x ⊗ I`. -/
lemma oplaxData_eta_tens_var_unit (i : V) (p : x) :
    (O.eta ρ (SigEx.monTens (Trm.var i) SigEx.monUnit)).toNatTrans.app p =
      oplaxDelta O ((ρ i).toFunctor.obj p) (𝟙_ C) ≫
        ((oplaxFun O).obj ((ρ i).toFunctor.obj p) ◁ oplaxEta O) := by
  rw [oplaxData_eta_tens_app, ModelEval.cat_oplax_eta_var_app, oplaxData_eta_unit_app]
  exact _ ≫= id_tensorHom _ _

/-- Evaluating the oplax `eta` on `x ⊗ (y ⊗ z)`. -/
lemma oplaxData_eta_tens_var_tens (i j k : V) (p : x) :
    (O.eta ρ
        (SigEx.monTens (Trm.var i) (SigEx.monTens (Trm.var j) (Trm.var k)))).toNatTrans.app p =
      oplaxDelta O ((ρ i).toFunctor.obj p)
          (MonoidalCategoryStruct.tensorObj (C := C)
            ((ρ j).toFunctor.obj p) ((ρ k).toFunctor.obj p)) ≫
        ((oplaxFun O).obj ((ρ i).toFunctor.obj p) ◁
          oplaxDelta O ((ρ j).toFunctor.obj p) ((ρ k).toFunctor.obj p)) := by
  rw [oplaxData_eta_tens_app, ModelEval.cat_oplax_eta_var_app, oplaxData_eta_tens_var_var]
  exact _ ≫= id_tensorHom _ _

/-- Evaluating the oplax `eta` on `(x ⊗ y) ⊗ z`. -/
lemma oplaxData_eta_tens_tens_var (i j k : V) (p : x) :
    (O.eta ρ
        (SigEx.monTens (SigEx.monTens (Trm.var i) (Trm.var j)) (Trm.var k))).toNatTrans.app p =
      oplaxDelta O (MonoidalCategoryStruct.tensorObj (C := C)
            ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p))
          ((ρ k).toFunctor.obj p) ≫
        (oplaxDelta O ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p) ▷
          (oplaxFun O).obj ((ρ k).toFunctor.obj p)) := by
  rw [oplaxData_eta_tens_app, oplaxData_eta_tens_var_var, ModelEval.cat_oplax_eta_var_app]
  exact _ ≫= tensorHom_id _ _

end OplaxData

/-! ## An oplax braided functor is an oplax morphism of `Σ_SMon`-models -/

section SMonOplax

variable (F : C ⥤ D) [F.OplaxBraided]

/-- Oplax data of `Σ_SMon`-models is compatible with a transformation symbol as soon as it is
compatible with it at every point. -/
lemma oplaxData_tr_compat_of_app
    (O : OplaxData (smonModel C).toPreModel (smonModel D).toPreModel) (a : SigEx.SMonTr)
    (h : ∀ p : ((smonModel C).Pctx a).pt,
      (O.cell (SigEx.smonSig.trty a)).toFunctor.map (((smonModel C).tr a).toNatTrans.app p) ≫
          (O.eta ((smonModel C).Pctx a).π (SigEx.smonSig.trtgt a)).toNatTrans.app p =
        (O.eta ((smonModel C).Pctx a).π (SigEx.smonSig.trsrc a)).toNatTrans.app p ≫
          ((smonModel D).trAt a (fun i => ((smonModel C).Pctx a).π i ≫
            O.cell (SigEx.smonSig.trt a i))).toNatTrans.app p) :
    Bicategory.whiskerRight ((smonModel C).tr a) (O.cell (SigEx.smonSig.trty a)) ≫
        O.eta ((smonModel C).Pctx a).π (SigEx.smonSig.trtgt a) =
      O.eta ((smonModel C).Pctx a).π (SigEx.smonSig.trsrc a) ≫
        (smonModel D).trAt a
          (fun i => ((smonModel C).Pctx a).π i ≫ O.cell (SigEx.smonSig.trt a i)) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext p
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerRight_app]
  exact h p

/-- The oplax data of an oplax monoidal functor: `δ` and `η`. -/
def smonOplaxData : OplaxData (smonModel C).toPreModel (smonModel D).toPreModel where
  cell := fun _ => F.toCatHom
  str := fun B =>
    match B with
    | .tens =>
      NatTrans.toCatHom₂ {
        app := fun p => δ F (MonEx.ev C p 0) (MonEx.ev C p 1)
        naturality := fun _ _ f => by
          dsimp [smonModel, smonPreModel, MonEx.tensFunctor, MonEx.ev]
          exact (Functor.OplaxMonoidal.δ_natural F (MonEx.evMap C f 0) (MonEx.evMap C f 1)).symm }
    | .unit =>
      NatTrans.toCatHom₂ {
        app := fun _ => η F
        naturality := fun _ _ _ =>
          ((F.map_id _ =≫ η F).trans (Category.id_comp _)).trans (Category.comp_id _).symm }

/-- **An oplax braided functor is an oplax morphism of `Σ_SMon`-models**, with structure 2-cells
`δ` (for `⊗`) and `η` (for `I`). -/
def smonOplaxMor : OplaxMor (smonModel C) (smonModel D) where
  toOplaxData := smonOplaxData F
  tr_compat a := oplaxData_tr_compat_of_app (smonOplaxData F) a fun p => by
    cases a
    case assoc =>
      rw [smonModel_trAt_assoc_app]
      exact (_ ≫= oplaxData_eta_tens_var_tens (smonOplaxData F) _ 0 1 2 p).trans
        (((Functor.OplaxMonoidal.associativity F (p 0) (p 1) (p 2)).symm.trans
          (Category.assoc _ _ _).symm).trans
          (oplaxData_eta_tens_tens_var (smonOplaxData F) _ 0 1 2 p =≫ _).symm)
    case assocInv =>
      rw [smonModel_trAt_assocInv_app]
      exact (_ ≫= oplaxData_eta_tens_tens_var (smonOplaxData F) _ 0 1 2 p).trans
        (((Functor.OplaxMonoidal.associativity_inv F (p 0) (p 1) (p 2)).symm.trans
          (Category.assoc _ _ _).symm).trans
          (oplaxData_eta_tens_var_tens (smonOplaxData F) _ 0 1 2 p =≫ _).symm)
    case lunit =>
      rw [smonModel_trAt_lunit_app]
      exact (Category.comp_id _).trans
        (((Functor.OplaxMonoidal.left_unitality_hom F (p 0)).symm.trans
          (Category.assoc _ _ _).symm).trans
          (oplaxData_eta_tens_unit_var (smonOplaxData F) _ 0 p =≫ _).symm)
    case lunitInv =>
      rw [smonModel_trAt_lunitInv_app]
      exact (_ ≫= oplaxData_eta_tens_unit_var (smonOplaxData F) _ 0 p).trans
        ((Functor.OplaxMonoidal.left_unitality F (p 0)).symm.trans (Category.id_comp _).symm)
    case runit =>
      rw [smonModel_trAt_runit_app]
      exact (Category.comp_id _).trans
        (((Functor.OplaxMonoidal.right_unitality_hom F (p 0)).symm.trans
          (Category.assoc _ _ _).symm).trans
          (oplaxData_eta_tens_var_unit (smonOplaxData F) _ 0 p =≫ _).symm)
    case runitInv =>
      rw [smonModel_trAt_runitInv_app]
      exact (_ ≫= oplaxData_eta_tens_var_unit (smonOplaxData F) _ 0 p).trans
        ((Functor.OplaxMonoidal.right_unitality F (p 0)).symm.trans (Category.id_comp _).symm)
    case sym =>
      rw [smonModel_trAt_sym_app]
      exact (_ ≫= oplaxData_eta_tens_var_var (smonOplaxData F) _ 1 0 p).trans
        ((Functor.OplaxBraided.braided (F := F) (p 0) (p 1)).symm.trans
          (oplaxData_eta_tens_var_var (smonOplaxData F) _ 0 1 p =≫ _).symm)

end SMonOplax

/-! ## From an oplax morphism to an oplax braided functor -/

section OplaxMor

variable (G : OplaxMor (smonModel C) (smonModel D))

/-- The compatibility of an oplax morphism with a transformation symbol, at a point. -/
lemma oplaxMor_tr_app (a : SigEx.SMonTr) (p : ((smonModel C).Pctx a).pt) :
    (G.cell (SigEx.smonSig.trty a)).toFunctor.map (((smonModel C).tr a).toNatTrans.app p) ≫
        (G.eta ((smonModel C).Pctx a).π (SigEx.smonSig.trtgt a)).toNatTrans.app p =
      (G.eta ((smonModel C).Pctx a).π (SigEx.smonSig.trsrc a)).toNatTrans.app p ≫
        ((smonModel D).trAt a
          (fun i => ((smonModel C).Pctx a).π i ≫ G.cell (SigEx.smonSig.trt a i))).toNatTrans.app
          p := by
  have h := congr(($(G.tr_compat a)).toNatTrans.app p)
  simpa only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerRight_app] using h

/-- The associativity of `oplaxDelta`, from the compatibility with the associator. -/
lemma oplaxMor_assoc (X Y Z : C) :
    oplaxDelta G.toOplaxData (X ⊗ Y) Z ≫
        oplaxDelta G.toOplaxData X Y ▷ (oplaxFun G.toOplaxData).obj Z ≫
          (α_ ((oplaxFun G.toOplaxData).obj X) ((oplaxFun G.toOplaxData).obj Y)
            ((oplaxFun G.toOplaxData).obj Z)).hom =
      (oplaxFun G.toOplaxData).map (α_ X Y Z).hom ≫ oplaxDelta G.toOplaxData X (Y ⊗ Z) ≫
        (oplaxFun G.toOplaxData).obj X ◁ oplaxDelta G.toOplaxData Y Z := by
  let p : ((smonModel C).Pctx .assoc).pt := ![X, Y, Z]
  have h := oplaxMor_tr_app G .assoc p
  simp only [smonSig_trsrc_assoc, smonSig_trtgt_assoc] at h
  rw [smonModel_trAt_assoc_app, oplaxData_eta_tens_var_tens, oplaxData_eta_tens_tens_var,
    smonModel_tr_assoc_app] at h
  exact (Category.assoc _ _ _).symm.trans h.symm

/-- The left unitality of `oplaxDelta` and `oplaxEta`, from the compatibility with the inverse
left unitor. -/
lemma oplaxMor_left_unitality (X : C) :
    (λ_ ((oplaxFun G.toOplaxData).obj X)).inv =
      (oplaxFun G.toOplaxData).map (λ_ X).inv ≫ oplaxDelta G.toOplaxData (𝟙_ C) X ≫
        oplaxEta G.toOplaxData ▷ (oplaxFun G.toOplaxData).obj X := by
  let p : ((smonModel C).Pctx .lunitInv).pt := ![X]
  have h := oplaxMor_tr_app G .lunitInv p
  simp only [smonSig_trsrc_lunitInv, smonSig_trtgt_lunitInv] at h
  rw [smonModel_trAt_lunitInv_app, ModelEval.cat_oplax_eta_var_app, oplaxData_eta_tens_unit_var,
    smonModel_tr_lunitInv_app] at h
  exact (Category.id_comp _).symm.trans h.symm

/-- The right unitality of `oplaxDelta` and `oplaxEta`, from the compatibility with the inverse
right unitor. -/
lemma oplaxMor_right_unitality (X : C) :
    (ρ_ ((oplaxFun G.toOplaxData).obj X)).inv =
      (oplaxFun G.toOplaxData).map (ρ_ X).inv ≫ oplaxDelta G.toOplaxData X (𝟙_ C) ≫
        (oplaxFun G.toOplaxData).obj X ◁ oplaxEta G.toOplaxData := by
  let p : ((smonModel C).Pctx .runitInv).pt := ![X]
  have h := oplaxMor_tr_app G .runitInv p
  simp only [smonSig_trsrc_runitInv, smonSig_trtgt_runitInv] at h
  rw [smonModel_trAt_runitInv_app, ModelEval.cat_oplax_eta_var_app, oplaxData_eta_tens_var_unit,
    smonModel_tr_runitInv_app] at h
  exact (Category.id_comp _).symm.trans h.symm

/-- The compatibility of `oplaxDelta` with the symmetry. -/
lemma oplaxMor_braided (X Y : C) :
    oplaxDelta G.toOplaxData X Y ≫
        (β_ ((oplaxFun G.toOplaxData).obj X) ((oplaxFun G.toOplaxData).obj Y)).hom =
      (oplaxFun G.toOplaxData).map (β_ X Y).hom ≫ oplaxDelta G.toOplaxData Y X := by
  let p : ((smonModel C).Pctx .sym).pt := ![X, Y]
  have h := oplaxMor_tr_app G .sym p
  simp only [smonSig_trsrc_sym, smonSig_trtgt_sym] at h
  rw [smonModel_trAt_sym_app, oplaxData_eta_tens_var_var, oplaxData_eta_tens_var_var,
    smonModel_tr_sym_app] at h
  exact h.symm

/-- **The oplax braided structure of an oplax morphism of `Σ_SMon`-models**, on its underlying
functor: `δ` and `η` are the components of the structure 2-cells. -/
@[instance_reducible]
def oplaxBraidedOfOplaxMor : (oplaxFun G.toOplaxData).OplaxBraided where
  η := oplaxEta G.toOplaxData
  δ := oplaxDelta G.toOplaxData
  δ_natural_left := oplaxDelta_natural_left G.toOplaxData
  δ_natural_right := oplaxDelta_natural_right G.toOplaxData
  oplax_associativity := oplaxMor_assoc G
  oplax_left_unitality := oplaxMor_left_unitality G
  oplax_right_unitality := oplaxMor_right_unitality G
  braided := oplaxMor_braided G

end OplaxMor

/-! ## Oplax morphisms of `Σ_SMon`-models are oplax braided functors -/

/-- Two oplax morphisms of `Σ_SMon`-models are equal if they have the same functor and the same
`oplaxDelta` and `oplaxEta`. -/
lemma oplaxMor_ext {G G' : OplaxMor (smonModel C) (smonModel D)} (hc : G.cell () = G'.cell ())
    (hδ : ∀ X Y : C, HEq (oplaxDelta G.toOplaxData X Y) (oplaxDelta G'.toOplaxData X Y))
    (hη : HEq (oplaxEta G.toOplaxData) (oplaxEta G'.toOplaxData)) : G = G' := by
  obtain ⟨⟨cell, str⟩, h⟩ := G
  obtain ⟨⟨cell', str'⟩, h'⟩ := G'
  obtain rfl : cell = cell' := funext fun _ => hc
  obtain rfl : str = str' := by
    funext B
    cases B with
    | tens =>
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun q => ?_))
      exact (oplax_str_tens_app ⟨cell, str⟩ q).trans
        ((eq_of_heq (hδ _ _)).trans (oplax_str_tens_app ⟨cell, str'⟩ q).symm)
    | unit =>
      refine Cat.Hom₂.ext (NatTrans.ext (funext fun q => ?_))
      exact (oplax_str_unit_app ⟨cell, str⟩ q).trans
        ((eq_of_heq hη).trans (oplax_str_unit_app ⟨cell, str'⟩ q).symm)
  rfl

/-- **Oplax morphisms of `Σ_SMon`-models are oplax braided functors.** An oplax braided functor `F`
goes to the oplax morphism `smonOplaxMor F`, whose structure 2-cells are `δ` and `η`; an oplax
morphism goes to its functor, with the oplax braided structure `oplaxBraidedOfOplaxMor`. -/
def smonOplaxEquiv : OplaxBraidedFunctor C D ≃ OplaxMor (smonModel C) (smonModel D) where
  toFun F := smonOplaxMor F.toFunctor
  invFun G := { toFunctor := oplaxFun G.toOplaxData, oplaxBraided := oplaxBraidedOfOplaxMor G }
  left_inv _ := rfl
  right_inv _ := oplaxMor_ext rfl (fun _ _ => HEq.rfl) HEq.rfl

/-- The oplax morphism of an oplax braided functor has the functor itself as its 1-cell. -/
@[simp] lemma smonOplaxEquiv_cell (F : OplaxBraidedFunctor C D) :
    (smonOplaxEquiv F).cell () = F.toFunctor.toCatHom := rfl

/-- The structure 2-cell of `⊗` of the oplax morphism of an oplax braided functor has components
`δ`. -/
lemma smonOplaxEquiv_oplaxDelta (F : OplaxBraidedFunctor C D) (X Y : C) :
    oplaxDelta (smonOplaxEquiv F).toOplaxData X Y = δ F.toFunctor X Y := rfl

/-- The structure 2-cell of `I` of the oplax morphism of an oplax braided functor has component
`η`. -/
lemma smonOplaxEquiv_oplaxEta (F : OplaxBraidedFunctor C D) :
    oplaxEta (smonOplaxEquiv F).toOplaxData = η F.toFunctor := rfl

/-- The oplax braided functor of an oplax morphism has the 1-cell of the morphism as its
functor. -/
@[simp] lemma smonOplaxEquiv_symm_toFunctor (G : OplaxMor (smonModel C) (smonModel D)) :
    (smonOplaxEquiv.symm G).toFunctor = (G.cell ()).toFunctor := rfl

/-- **Strong oplax morphisms of `Σ_SMon`-models**: under `smonOplaxEquiv`, the oplax morphisms
with invertible structure 2-cells are the oplax braided functors with invertible `η` and `δ`. -/
theorem smonOplaxEquiv_strong_iff (F : OplaxBraidedFunctor C D) :
    (∀ B, IsIso ((smonOplaxEquiv F).str B)) ↔
      IsIso (η F.toFunctor) ∧ ∀ X Y : C, IsIso (δ F.toFunctor X Y) := by
  constructor
  · intro h
    refine ⟨?_, fun X Y => ?_⟩
    · have := h .unit
      have : IsIso ((smonOplaxEquiv F).str .unit).toNatTrans :=
        inferInstanceAs (IsIso (asIso ((smonOplaxEquiv F).str .unit)).hom.toNatTrans)
      exact NatIso.isIso_app_of_isIso ((smonOplaxEquiv F).str .unit).toNatTrans ![]
    · have := h .tens
      have : IsIso ((smonOplaxEquiv F).str .tens).toNatTrans :=
        inferInstanceAs (IsIso (asIso ((smonOplaxEquiv F).str .tens)).hom.toNatTrans)
      exact NatIso.isIso_app_of_isIso ((smonOplaxEquiv F).str .tens).toNatTrans ![X, Y]
  · rintro ⟨hη, hδ⟩ B
    cases B with
    | tens =>
      have : ∀ X : Fin 2 → C, IsIso (((smonOplaxEquiv F).str .tens).toNatTrans.app X) :=
        fun X => hδ (X 0) (X 1)
      have : IsIso ((smonOplaxEquiv F).str .tens).toNatTrans :=
        @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this
      exact (Cat.Hom.isoMk (asIso ((smonOplaxEquiv F).str .tens).toNatTrans)).isIso_hom
    | unit =>
      have : ∀ X : Fin 0 → C, IsIso (((smonOplaxEquiv F).str .unit).toNatTrans.app X) :=
        fun _ => hη
      have : IsIso ((smonOplaxEquiv F).str .unit).toNatTrans :=
        @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this
      exact (Cat.Hom.isoMk (asIso ((smonOplaxEquiv F).str .unit).toNatTrans)).isIso_hom

end UlmerBialgebras.Paper.Loc
