module

public import UlmerBialgebras.Proofs.Sec6.SMonHopfModelEquiv
public import UlmerBialgebras.Proofs.Sec6.SMonInduced

/-!
# Induced functors of Hopf algebras over `Σ_SMon`

Let `F : C ⥤ D` be a braided strong monoidal functor between symmetric monoidal categories. It is
a strong morphism of `Σ_SMon`-models (`Loc.smonLaxMor F`), so Lemma 3.21 (1) gives the functor
`F^σ : M^σ → N^σ` on the objects of the 1-signature `σ_Hopf`, and Theorem 3.22 restricts it to
`F^T : M^T → N^T` for every theory `T = theoryOn P` of `UlmerBialgebras.Examples.SMonHopfEx`.

This file computes `F^σ`:
* the underlying object of `F^σ z` is `F (ob z)`, and the underlying morphism of `F^σ f` is
  `F (bs f)`, by definition;
* the five structure maps are those of the image of a Hopf monoid under a strong monoidal functor:
  `µ_F ≫ F(µ)`, `ε_F ≫ F(u)`, `F(δ) ≫ δ_F`, `F(ε) ≫ η_F` and `F(S)`.

The formulas come from equation (3.5) of Lemma 3.21 (2) at the five function symbols
(`LaxMor.theta_arr`): the comparison cell of `F` at `s` is the identity, at `s □ s` it is `µ_F`,
and at `I` it is `ε_F`.

The functor `mapThy F P : M^{theoryOn P} ⥤ N^{theoryOn P}` is the restriction of `F^σ`. Its
objects are bialgebras by Theorem 3.22 (`Loc.braidedThyMor_e`), and it is the induced functor of
that theorem (`mapThy_eq_braidedThyMor`).

## Main definitions

* `UlmerBialgebras.Paper.SMonHopfModel.mapSig`: the functor `F^σ : M^σ ⥤ N^σ`.
* `UlmerBialgebras.Paper.SMonHopfModel.mapThy`: the functor
  `F^T : M^{theoryOn P} ⥤ N^{theoryOn P}`.

## Main results

* `UlmerBialgebras.Paper.SMonHopfModel.mul_mapSig_obj`, `one_mapSig_obj`, `comul_mapSig_obj`,
  `counit_mapSig_obj`, `antipode_mapSig_obj`: the structure maps of `F^σ z`.
* `UlmerBialgebras.Paper.SMonHopfModel.mapThy_forget`: `F^T` lies over the componentwise functor
  along the forgetful functors.
* `UlmerBialgebras.Paper.SMonHopfModel.mapThy_eq_braidedThyMor`: `F^T` is the functor of
  Theorem 3.22.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Lemma 3.21,
  Theorem 3.22 and Corollary 3.23 (3)
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.SMonHopfModel

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal SMonPaths SMonHopfEx
open Loc.SigCalc (ob bs)

variable {C D : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D) [F.Braided]

/-! ## The functor `F^σ` -/

/-- The comparison cells of `F` at the codomains of the function symbols are invertible, since `F`
is strong. -/
lemma isIso_etaTm_fncod :
    ∀ f : oneSig.Fn, IsIso ((Loc.smonLaxMor F).etaTm oneSig (oneSig.fncod f)) :=
  fun f => (Loc.smonLaxMor F).toLaxData.eta_isIso_of_strong (Loc.smonLaxMor_strong F) _
    (oneSig.fncod f)

/-- **The functor `F^σ : M^σ ⥤ N^σ`** of Lemma 3.21 (1), for the strong morphism of models given
by a braided strong monoidal functor `F`. -/
noncomputable abbrev mapSig : SigObj.{v, u} C ⥤ SigObj.{v, u} D :=
  ((Loc.smonLaxMor F).sigMor oneSig (isIso_etaTm_fncod F)).toFunctor

/-- The underlying object of `F^σ z` is `F (ob z)`. -/
lemma ob_mapSig_obj (z : SigObj.{v, u} C) : ob ((mapSig F).obj z) = F.obj (ob z) := rfl

/-- The underlying morphism of `F^σ f` is `F (bs f)`. -/
lemma bs_mapSig_map {z z' : SigObj.{v, u} C} (f : z ⟶ z') :
    bs ((mapSig F).map f) = F.map (bs f) := rfl

/-- Strip the identities left by equation (3.5) at a function symbol into the sort. -/
private lemma strip_into {A : Type*} [Category A] {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {k : X ⟶ Z} (h : f ≫ 𝟙 Y ≫ g = (𝟙 X ≫ 𝟙 X) ≫ k) : f ≫ g = k := by
  simpa using h

/-- Strip the identities left by equation (3.5) at a function symbol out of the sort. -/
private lemma strip_out {A : Type*} [Category A] {X Y Z : A} {f : X ⟶ Z} {g : X ⟶ Y}
    {k : Y ⟶ Z} (h : f ≫ 𝟙 Z ≫ 𝟙 Z = (𝟙 X ≫ g) ≫ k) : f = g ≫ k := by
  simpa using h

/-- The comparison cell of `F` at the sort, at `z`, is the identity. -/
private lemma eta_sTm (z : SigObj.{v, u} C) :
    ((Loc.smonLaxMor F).eta ((Loc.smonModel C).sigEnv oneSig) sTm).toNatTrans.app z = 𝟙 _ :=
  Loc.smonLaxData_eta_var_app F _ () z

/-- The comparison cell of `F` at `s □ s`, at `z`, is `µ_F`. -/
private lemma eta_tens (z : SigObj.{v, u} C) :
    ((Loc.smonLaxMor F).eta ((Loc.smonModel C).sigEnv oneSig)
      (SigEx.monTens sTm sTm)).toNatTrans.app z = μ F (ob z) (ob z) :=
  Loc.smonLaxData_eta_tens_var_var F _ () () z

/-- The comparison cell of `F` at `I`, at `z`, is `ε_F`. -/
private lemma eta_unit (z : SigObj.{v, u} C) :
    ((Loc.smonLaxMor F).eta ((Loc.smonModel C).sigEnv oneSig)
      SigEx.monUnit).toNatTrans.app z = ε F :=
  Loc.smonLaxData_eta_unit_app F _ z

/-- The comultiplication of `F^σ z` is `F(δ) ≫ δ_F`. -/
lemma comul_mapSig_obj (z : SigObj.{v, u} C) :
    comul ((mapSig F).obj z) = F.map (comul z) ≫ δ F (ob z) (ob z) := by
  have h := (Loc.smonLaxMor F).theta_arr oneSig (isIso_etaTm_fncod F)
    (OneSig.Arr.fn (sg := oneSig) FnSym.comul)
  replace h := congr(($h).toNatTrans.app z)
  simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [LaxMor.theta_eq_eta, LaxMor.theta_eq_eta] at h
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom₂.eqToHom_toNatTrans,
    eqToHom_app] at h
  have e₁ : ((Loc.smonModel D).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.comul)).toNatTrans.app ((mapSig F).obj z) =
        comul ((mapSig F).obj z) :=
    arrCell_comul_app _
  have e₂ : ((Loc.smonModel C).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.comul)).toNatTrans.app z = comul z :=
    arrCell_comul_app z
  rw [eta_tens, eta_sTm, e₁, e₂] at h
  exact (Iso.eq_comp_inv (Functor.Monoidal.μIso F (ob z) (ob z))).2 (strip_into h)

/-- The counit of `F^σ z` is `F(ε) ≫ η_F`. -/
lemma counit_mapSig_obj (z : SigObj.{v, u} C) :
    counit ((mapSig F).obj z) = F.map (counit z) ≫ η F := by
  have h := (Loc.smonLaxMor F).theta_arr oneSig (isIso_etaTm_fncod F)
    (OneSig.Arr.fn (sg := oneSig) FnSym.counit)
  replace h := congr(($h).toNatTrans.app z)
  simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [LaxMor.theta_eq_eta, LaxMor.theta_eq_eta] at h
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom₂.eqToHom_toNatTrans,
    eqToHom_app] at h
  have e₁ : ((Loc.smonModel D).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.counit)).toNatTrans.app ((mapSig F).obj z) =
        counit ((mapSig F).obj z) :=
    arrCell_counit_app _
  have e₂ : ((Loc.smonModel C).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.counit)).toNatTrans.app z = counit z :=
    arrCell_counit_app z
  rw [eta_unit, eta_sTm, e₁, e₂] at h
  exact (Iso.eq_comp_inv (Functor.Monoidal.εIso F)).2 (strip_into h)

/-- The multiplication of `F^σ z` is `µ_F ≫ F(µ)`. -/
lemma mul_mapSig_obj (z : SigObj.{v, u} C) :
    mul ((mapSig F).obj z) = μ F (ob z) (ob z) ≫ F.map (mul z) := by
  have h := (Loc.smonLaxMor F).theta_arr oneSig (isIso_etaTm_fncod F)
    (OneSig.Arr.fn (sg := oneSig) FnSym.mul)
  replace h := congr(($h).toNatTrans.app z)
  simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [LaxMor.theta_eq_eta, LaxMor.theta_eq_eta] at h
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom₂.eqToHom_toNatTrans,
    eqToHom_app] at h
  have e₁ : ((Loc.smonModel D).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.mul)).toNatTrans.app ((mapSig F).obj z) =
        mul ((mapSig F).obj z) :=
    arrCell_mul_app _
  have e₂ : ((Loc.smonModel C).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.mul)).toNatTrans.app z = mul z :=
    arrCell_mul_app z
  rw [eta_tens, eta_sTm, e₁, e₂] at h
  exact strip_out h

/-- The unit of `F^σ z` is `ε_F ≫ F(u)`. -/
lemma one_mapSig_obj (z : SigObj.{v, u} C) :
    one ((mapSig F).obj z) = ε F ≫ F.map (one z) := by
  have h := (Loc.smonLaxMor F).theta_arr oneSig (isIso_etaTm_fncod F)
    (OneSig.Arr.fn (sg := oneSig) FnSym.one)
  replace h := congr(($h).toNatTrans.app z)
  simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [LaxMor.theta_eq_eta, LaxMor.theta_eq_eta] at h
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom₂.eqToHom_toNatTrans,
    eqToHom_app] at h
  have e₁ : ((Loc.smonModel D).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.one)).toNatTrans.app ((mapSig F).obj z) =
        one ((mapSig F).obj z) :=
    arrCell_one_app _
  have e₂ : ((Loc.smonModel C).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.one)).toNatTrans.app z = one z :=
    arrCell_one_app z
  rw [eta_unit, eta_sTm, e₁, e₂] at h
  exact strip_out h

/-- The antipode of `F^σ z` is `F(S)`. -/
lemma antipode_mapSig_obj (z : SigObj.{v, u} C) :
    antipode ((mapSig F).obj z) = F.map (antipode z) := by
  have h := (Loc.smonLaxMor F).theta_arr oneSig (isIso_etaTm_fncod F)
    (OneSig.Arr.fn (sg := oneSig) FnSym.antipode)
  replace h := congr(($h).toNatTrans.app z)
  simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  rw [LaxMor.theta_eq_eta] at h
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom₂.eqToHom_toNatTrans,
    eqToHom_app] at h
  have e₁ : ((Loc.smonModel D).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.antipode)).toNatTrans.app ((mapSig F).obj z) =
        antipode ((mapSig F).obj z) :=
    arrCell_antipode_app _
  have e₂ : ((Loc.smonModel C).arrCell oneSig
      (OneSig.Arr.fn (sg := oneSig) FnSym.antipode)).toNatTrans.app z = antipode z :=
    arrCell_antipode_app z
  rw [eta_sTm, e₁, e₂] at h
  exact (strip_out h).trans (Category.id_comp _)

/-! ## The functor `F^T` -/

variable (P : EqnSym → Prop)

/-- The bialgebra `F^T t` of Theorem 3.22 has underlying object `F^σ t` of `N^σ`. -/
lemma braidedThyMor_obj_obj (t : ThyObj.{v, u} C P) :
    ((Loc.braidedThyMor F oneSig (theoryOn P)).toFunctor.obj t).obj = (mapSig F).obj t.obj :=
  congr(($(Loc.braidedThyMor_e F oneSig (theoryOn P))).toFunctor.obj t)

/-- **The functor `F^T : M^{theoryOn P} ⥤ N^{theoryOn P}`**, the restriction of `F^σ` to the
bialgebras. Its objects are bialgebras by Theorem 3.22. -/
noncomputable def mapThy : ThyObj.{v, u} C P ⥤ ThyObj.{v, u} D P :=
  ObjectProperty.lift _ (((Loc.smonModel C).e oneSig (theoryOn P)).toFunctor ⋙ mapSig F)
    fun t => braidedThyMor_obj_obj F P t ▸
      ((Loc.braidedThyMor F oneSig (theoryOn P)).toFunctor.obj t).property

/-- The underlying object of `M^σ` of `F^T t` is `F^σ t`. -/
lemma mapThy_obj_obj (t : ThyObj.{v, u} C P) : ((mapThy F P).obj t).obj = (mapSig F).obj t.obj :=
  rfl

/-- The underlying morphism of `M^σ` of `F^T f` is `F^σ f`. -/
lemma mapThy_map_hom {t t' : ThyObj.{v, u} C P} (f : t ⟶ t') :
    ((mapThy F P).map f).hom = (mapSig F).map f.hom :=
  rfl

/-- `F^T` commutes with the equifier inclusions `e` over `F^σ`. -/
lemma mapThy_e : (mapThy F P).toCatHom ≫ (Loc.smonModel D).e oneSig (theoryOn P) =
    (Loc.smonModel C).e oneSig (theoryOn P) ≫
      (Loc.smonLaxMor F).sigMor oneSig (isIso_etaTm_fncod F) :=
  rfl

/-- `F^T` lies over the componentwise functor `(smonLaxMor F).prod0` along the forgetful
functors. -/
lemma mapThy_forget : (mapThy F P).toCatHom ≫ (Loc.smonModel D).thyForget oneSig (theoryOn P) =
    (Loc.smonModel C).thyForget oneSig (theoryOn P) ≫ (Loc.smonLaxMor F).prod0 oneSig := by
  dsimp only [Model.thyForget]
  rw [← Category.assoc, mapThy_e, Category.assoc, LaxMor.sigMor_u, ← Category.assoc]

/-- `F^T` is the induced functor of Theorem 3.22 (`Loc.braidedThyMor`). -/
lemma mapThy_eq_braidedThyMor :
    (mapThy F P).toCatHom = Loc.braidedThyMor F oneSig (theoryOn P) :=
  Loc.braidedThyMor_unique F oneSig (theoryOn P) _ (mapThy_e F P)

end UlmerBialgebras.Paper.SMonHopfModel
