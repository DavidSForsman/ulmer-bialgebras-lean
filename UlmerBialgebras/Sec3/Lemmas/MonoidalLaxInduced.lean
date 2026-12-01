module

public import UlmerBialgebras.Sec3.Lemmas.ModelEval
public import UlmerBialgebras.Sec3.Lemmas.MonModelCalc
public import UlmerBialgebras.Sec3.Models.Induced
public import UlmerBialgebras.Sec3.Examples.MonEquiv
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Lax monoidal functors and the syntactic theory of monoids

Corollary 3.24 by the paper's route. A lax monoidal functor `F : C ⥤ D` is a lax morphism of
`Σ_Mon`-models (its tensor and unit comparisons, compatible with the transformation symbols by the
lax monoidal laws). The theory of monoids is algebraic, so Corollary 3.23 (1) induces
`F^T : M^{T_Mon} → N^{T_Mon}` over `F^σ`. Read through Example 3.20 (1), this is
`F̄ : Mon(C) ⥤ Mon(D)`, and `F^σ` gives the formulas `μ_F ≫ F(m)` and `ε_F ≫ F(e)`. The objects of
bialgebras are formed in one `Cat.{w, w}`, so `C` and `D` are first lifted to a common size.

## Main results

* `UlmerBialgebras.MonEx.monoidalLaxMor`: a lax monoidal functor as a lax morphism of
  `Σ_Mon`-models.
* `UlmerBialgebras.MonEx.monF`: the induced functor `Mon(C) ⥤ Mon(D)`, at one size, with
  `UlmerBialgebras.MonEx.monF_forget`, `UlmerBialgebras.MonEx.monF_mul` and
  `UlmerBialgebras.MonEx.monF_one`.
* `UlmerBialgebras.MonEx.exists_monFunctor_of_laxMonoidal`: Corollary 3.24 at independent
  universes.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Example 3.20 (1), Corollaries 3.23 and 3.24
-/

@[expose] public section

universe w w' v u v' u'

namespace UlmerBialgebras.MonEx

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

section Data

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]

/-- The tensor and unit comparisons of a lax monoidal functor as lax model data. -/
def monoidalLaxData : LaxData (monPreModel C) (monPreModel D) where
  cell := fun _ => F.toCatHom
  str := fun B =>
    match B with
    | .tens =>
      NatTrans.toCatHom₂ {
        app := fun p => μ F (ev C p 0) (ev C p 1)
        naturality := fun _ _ f => by
          dsimp [monPreModel, tensFunctor, ev]
          exact μ_natural F (evMap C f 0) (evMap C f 1) }
    | .unit =>
      NatTrans.toCatHom₂ {
        app := fun _ => ε F
        naturality := fun _ _ _ => by
          exact (Category.id_comp _).trans
            ((Category.comp_id _).symm.trans (ε F ≫= (F.map_id _).symm)) }

/-- Evaluating `monoidalLaxData.eta` on a variable term gives the identity. -/
lemma monoidalLaxData_eta_var_app {V : Type} {vty : V → twoSig.Cat} {x : Cat.{v, u}}
    (ρ : ∀ v, x ⟶ (monPreModel C).obj (vty v)) (v : V) (p : x) :
    ((monoidalLaxData F).eta ρ (Trm.var v)).toNatTrans.app p =
      𝟙 (F.obj ((ρ v).toFunctor.obj p)) := rfl

/-- Evaluating `monoidalLaxData.eta` on a tensor term `a □ b` tensors the recursive components and
postcomposes with `μ F`. -/
lemma monoidalLaxData_eta_tens_app {V : Type} {vty : V → twoSig.Cat} {x : Cat.{v, u}}
    (ρ : ∀ v, x ⟶ (monPreModel C).obj (vty v)) (a b : Tm vty) (p : x) :
    ((monoidalLaxData F).eta ρ (tens a b)).toNatTrans.app p =
      CategoryStruct.comp (obj := D)
        (MonoidalCategoryStruct.tensorHom (C := D)
          (((monoidalLaxData F).eta ρ a).toNatTrans.app p)
          (((monoidalLaxData F).eta ρ b).toNatTrans.app p))
        (μ F (((monPreModel C).interp ρ a).toFunctor.obj p)
          (((monPreModel C).interp ρ b).toFunctor.obj p)) :=
  (Paper.ModelEval.cat_eta_app_app (monoidalLaxData F) ρ FunSym.tens ![a, b] p).trans
    (monPreModel_fn_tens_map D _ =≫ _)

/-- Evaluating `monoidalLaxData.eta` on the unit term gives `ε F`. -/
lemma monoidalLaxData_eta_unit_app {V : Type} {vty : V → twoSig.Cat} {x : Cat.{v, u}}
    (ρ : ∀ v, x ⟶ (monPreModel C).obj (vty v)) (p : x) :
    ((monoidalLaxData F).eta ρ unitT).toNatTrans.app p = ε F := by
  rw [Paper.ModelEval.cat_eta_app_app, monPreModel_fn_unit_map]
  exact Category.id_comp (ε F)

/-- Evaluating `monoidalLaxData.eta` on a binary tensor of variables gives `μ F`. -/
lemma monoidalLaxData_eta_tens_var_var {V : Type} {vty : V → twoSig.Cat} {x : Cat.{v, u}}
    (ρ : ∀ v, x ⟶ (monPreModel C).obj (vty v)) (i j : V) (p : x) :
    ((monoidalLaxData F).eta ρ (tens (Trm.var i) (Trm.var j))).toNatTrans.app p =
      μ F ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p) := by
  rw [monoidalLaxData_eta_tens_app, monoidalLaxData_eta_var_app, monoidalLaxData_eta_var_app]
  exact (id_tensorHom_id _ _ =≫ _).trans (Category.id_comp _)

/-- Evaluating `monoidalLaxData.eta` on `I □ x` gives `(ε F ▷ F x) ≫ μ F I x`. -/
lemma monoidalLaxData_eta_tens_unit_var {V : Type} {vty : V → twoSig.Cat} {x : Cat.{v, u}}
    (ρ : ∀ v, x ⟶ (monPreModel C).obj (vty v)) (i : V) (p : x) :
    ((monoidalLaxData F).eta ρ (tens unitT (Trm.var i))).toNatTrans.app p =
      (ε F ▷ F.obj ((ρ i).toFunctor.obj p)) ≫ μ F (𝟙_ C) ((ρ i).toFunctor.obj p) := by
  rw [monoidalLaxData_eta_tens_app, monoidalLaxData_eta_unit_app, monoidalLaxData_eta_var_app]
  exact tensorHom_id _ _ =≫ _

/-- Evaluating `monoidalLaxData.eta` on `x □ I` gives `(F x ◁ ε F) ≫ μ F x I`. -/
lemma monoidalLaxData_eta_tens_var_unit {V : Type} {vty : V → twoSig.Cat} {x : Cat.{v, u}}
    (ρ : ∀ v, x ⟶ (monPreModel C).obj (vty v)) (i : V) (p : x) :
    ((monoidalLaxData F).eta ρ (tens (Trm.var i) unitT)).toNatTrans.app p =
      (F.obj ((ρ i).toFunctor.obj p) ◁ ε F) ≫ μ F ((ρ i).toFunctor.obj p) (𝟙_ C) := by
  rw [monoidalLaxData_eta_tens_app, monoidalLaxData_eta_var_app, monoidalLaxData_eta_unit_app]
  exact id_tensorHom _ _ =≫ _

/-- Evaluating `monoidalLaxData.eta` on `x □ (y □ z)`. -/
lemma monoidalLaxData_eta_tens_var_tens {V : Type} {vty : V → twoSig.Cat} {x : Cat.{v, u}}
    (ρ : ∀ v, x ⟶ (monPreModel C).obj (vty v)) (i j k : V) (p : x) :
    ((monoidalLaxData F).eta ρ (tens (Trm.var i) (tens (Trm.var j) (Trm.var k)))).toNatTrans.app
        p =
      (F.obj ((ρ i).toFunctor.obj p) ◁ μ F ((ρ j).toFunctor.obj p) ((ρ k).toFunctor.obj p)) ≫
        μ F ((ρ i).toFunctor.obj p)
          (MonoidalCategoryStruct.tensorObj (C := C)
            ((ρ j).toFunctor.obj p) ((ρ k).toFunctor.obj p)) := by
  rw [monoidalLaxData_eta_tens_app, monoidalLaxData_eta_var_app, monoidalLaxData_eta_tens_var_var]
  exact id_tensorHom _ _ =≫ _

/-- Evaluating `monoidalLaxData.eta` on `(x □ y) □ z`. -/
lemma monoidalLaxData_eta_tens_tens_var {V : Type} {vty : V → twoSig.Cat} {x : Cat.{v, u}}
    (ρ : ∀ v, x ⟶ (monPreModel C).obj (vty v)) (i j k : V) (p : x) :
    ((monoidalLaxData F).eta ρ (tens (tens (Trm.var i) (Trm.var j)) (Trm.var k))).toNatTrans.app
        p =
      (μ F ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p) ▷ F.obj ((ρ k).toFunctor.obj p)) ≫
        μ F (MonoidalCategoryStruct.tensorObj (C := C)
            ((ρ i).toFunctor.obj p) ((ρ j).toFunctor.obj p))
          ((ρ k).toFunctor.obj p) := by
  rw [monoidalLaxData_eta_tens_app, monoidalLaxData_eta_tens_var_var, monoidalLaxData_eta_var_app]
  exact tensorHom_id _ _ =≫ _

/-- **A lax monoidal functor is a lax morphism of `Σ_Mon`-models.** The compatibility with the
transformation symbols is the associativity and unit laws of the lax structure. -/
def monoidalLaxMor : LaxMor (monModel C) (monModel D) where
  toLaxData := monoidalLaxData F
  tr_compat := by
    intro a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext p
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerRight_app]
    cases a
    case assoc =>
      exact (monModel_trAt_assoc_app D _ p =≫ _).trans
        ((_ ≫= monoidalLaxData_eta_tens_var_tens F _ 0 1 2 p).trans
          (((Functor.LaxMonoidal.associativity F (p 0) (p 1) (p 2)).symm.trans
            (Category.assoc _ _ _).symm).trans
            (monoidalLaxData_eta_tens_tens_var F _ 0 1 2 p =≫ _).symm))
    case lunit =>
      exact (monModel_trAt_lunit_app D _ p =≫ _).trans
        ((Category.comp_id _).trans
          (((Functor.LaxMonoidal.left_unitality F (p 0)).trans
            (Category.assoc _ _ _).symm).trans
            (monoidalLaxData_eta_tens_unit_var F _ 0 p =≫ _).symm))
    case runit =>
      exact (monModel_trAt_runit_app D _ p =≫ _).trans
        ((Category.comp_id _).trans
          (((Functor.LaxMonoidal.right_unitality F (p 0)).trans
            (Category.assoc _ _ _).symm).trans
            (monoidalLaxData_eta_tens_var_unit F _ 0 p =≫ _).symm))

/-- The codomains of the operations and equations of the monoid theory are sorts. -/
lemma monTheory_isAlgebraic : monTheory.IsAlgebraic :=
  ⟨fun _ => trivial, fun _ => trivial⟩

end Data

section Core

/-! ## The induced functor at one size -/

variable {C D : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]

/-- The inverse of a morphism equal to an `eqToHom`. -/
lemma inv_eq_eqToHom' {A : Type*} [Category A] {X Y : A} {f : X ⟶ Y} {h : X = Y}
    (hf : f = eqToHom h) {i : IsIso f} : @inv _ _ _ _ f i = eqToHom h.symm := by
  subst hf; simp

/-- `Ψ` at the sort term is an `eqToHom`: `η` is the identity at a variable. -/
lemma psi_sTm : (monoidalLaxMor F).Psi oneSig sTm = eqToHom
    (((monoidalLaxMor F).sig_src_eq oneSig sTm).trans
      (show (monModel C).u oneSig ≫ ((monModel C).tm oneSig sTm ≫ (monoidalLaxMor F).cell ()) = _
        by rw [← Category.assoc, ← Model.sigTm_eq])) := by
  rw [LaxMor.Psi]
  have : (monoidalLaxMor F).etaTm oneSig sTm = 𝟙 _ := rfl
  rw [this, Bicategory.whiskerLeft_id, Category.id_comp, eqToHom_trans]

/-- The functor `F^σ : M^σ → N^σ` of Lemma 3.21 (1) for `F`. -/
noncomputable abbrev sigF : SigObj C ⥤ SigObj D :=
  ((monoidalLaxMor F).sigMor oneSig
    (fun f => (monoidalLaxMor F).toLaxData.eta_isVar _ (monTheory_isAlgebraic.1 f))).toFunctor

/-- The structure maps of `F^σ z` are the components of the 2-cell (3.4). -/
lemma cell_sigF (z : SigObj C) (f : FnSym) :
    ((sigF F).obj z).hom f = ((monoidalLaxMor F).sigStr oneSig
      (fun f => (monoidalLaxMor F).toLaxData.eta_isVar _
        (monTheory_isAlgebraic.1 f))).toNatTrans.app z f := rfl

/-- Strip the definitional `eqToHom` flanks from `Paper.ModelEval.cat_sigStr_app`. -/
private lemma strip_sigStr {A : Type*} [Category A] {X Y Z : A}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') :
    𝟙 X ≫ 𝟙 X ≫ f ≫ 𝟙 Y ≫ g ≫ 𝟙 Z ≫ 𝟙 Z = f' ≫ g' := by
  rw [hf, hg]
  simp only [Category.id_comp, Category.comp_id]

/-- The multiplication and unit of `F^σ z` are `μ_F ≫ F(m)` and `ε_F ≫ F(e)`. -/
lemma mul_one_sigF (z : SigObj C) :
    mul ((sigF F).obj z) = μ F (ob z) (ob z) ≫ F.map (mul z) ∧
      one ((sigF F).obj z) = ε F ≫ F.map (one z) := by
  constructor
  · rw [mul, cell_sigF,
      Paper.ModelEval.cat_sigStr_app (monoidalLaxMor F) oneSig _ FnSym.mul (psi_sTm F) z]
    have h := monoidalLaxData_eta_tens_var_var F ((monModel C).P0 oneSig).π () ()
      (((monModel C).u oneSig).toFunctor.obj z)
    exact strip_sigStr h
      congr(F.map $(arrCell_fn_mul_app z))
  · rw [one, cell_sigF,
      Paper.ModelEval.cat_sigStr_app (monoidalLaxMor F) oneSig _ FnSym.one (psi_sTm F) z]
    exact strip_sigStr
      (monoidalLaxData_eta_unit_app F _ (((monModel C).u oneSig).toFunctor.obj z))
      congr(F.map $(arrCell_fn_one_app z))

/-- The multiplication of `F^σ z` is `μ_F ≫ F(m)`. -/
lemma mul_sigF (z : SigObj C) : mul ((sigF F).obj z) = μ F (ob z) (ob z) ≫ F.map (mul z) :=
  (mul_one_sigF F z).1

/-- The unit of `F^σ z` is `ε_F ≫ F(e)`. -/
lemma one_sigF (z : SigObj C) : one ((sigF F).obj z) = ε F ≫ F.map (one z) :=
  (mul_one_sigF F z).2

/-- The functor `M^{T_Mon} → N^{T_Mon}` induced by Corollary 3.23 (1). -/
noncomputable def thyF : ThyObj C ⥤ ThyObj D :=
  ((monoidalLaxMor F).exists_unique_thyMor_of_algebraic oneSig monTheory
    monTheory_isAlgebraic).exists.choose.toFunctor

/-- `F^T` lies over `F^σ`. -/
lemma thyF_e : thyF F ⋙ ((monModel D).e oneSig monTheory).toFunctor =
    ((monModel C).e oneSig monTheory).toFunctor ⋙ sigF F :=
  Cat.Hom.ext_iff.mp ((monoidalLaxMor F).exists_unique_thyMor_of_algebraic oneSig
    monTheory monTheory_isAlgebraic).exists.choose_spec

/-- The functor `Mon(C) → Mon(D)` of Corollary 3.24, through `M^{T_Mon}`. -/
noncomputable def monF : Mon C ⥤ Mon D := inverseFunctor C ⋙ thyF F ⋙ comparison D

/-- The underlying `σ_Mon`-structure of `F̄ M` is `F^σ` of that of `M`. -/
lemma monF_obj_obj (M : Mon C) :
    ((thyF F).obj ((inverseFunctor C).obj M)).obj = (sigF F).obj (ofMonSig M) :=
  Functor.congr_obj (thyF_e F) ((inverseFunctor C).obj M)

/-- The multiplication of `F̄ M` is that of `F^T` of `M`. -/
lemma mul_monF_obj (M : Mon C) :
    HEq (MonObj.mul (X := ((monF F).obj M).X))
      (mul ((thyF F).obj ((inverseFunctor C).obj M)).obj) :=
  HEq.rfl

/-- The unit of `F̄ M` is that of `F^T` of `M`. -/
lemma one_monF_obj (M : Mon C) :
    HEq (MonObj.one (X := ((monF F).obj M).X))
      (one ((thyF F).obj ((inverseFunctor C).obj M)).obj) :=
  HEq.rfl

/-- The multiplication of `F̄ M` is `μ_F ≫ F(m)`. -/
lemma monF_mul (M : Mon C) : HEq (MonObj.mul (X := ((monF F).obj M).X))
    (μ F M.X M.X ≫ F.map (MonObj.mul (X := M.X))) := by
  refine (mul_monF_obj F M).trans ?_
  rw [monF_obj_obj]
  exact heq_of_eq (mul_sigF F _)

/-- The unit of `F̄ M` is `ε_F ≫ F(e)`. -/
lemma monF_one (M : Mon C) : HEq (MonObj.one (X := ((monF F).obj M).X))
    (ε F ≫ F.map (MonObj.one (X := M.X))) := by
  refine (one_monF_obj F M).trans ?_
  rw [monF_obj_obj]
  exact heq_of_eq (one_sigF F _)

/-- `F̄` lies over `F`. -/
lemma monF_forget : monF F ⋙ Mon.forget D = Mon.forget C ⋙ F := by
  have h : thyF F ⋙ ((monModel D).thyForget oneSig monTheory).toFunctor ⋙
      (((monModel D).P0 oneSig).π ()).toFunctor =
      ((monModel C).thyForget oneSig monTheory).toFunctor ⋙
        (((monModel C).P0 oneSig).π ()).toFunctor ⋙ F := by
    have := congr(($((monoidalLaxMor F).sigMor_u oneSig
        (fun f => (monoidalLaxMor F).toLaxData.eta_isVar _ (monTheory_isAlgebraic.1 f))) ≫
      ((monModel D).P0 oneSig).π ()).toFunctor)
    exact (congr($(thyF_e F) ⋙ (((monModel D).u oneSig).toFunctor ⋙
      (((monModel D).P0 oneSig).π ()).toFunctor))).trans
      (congr(((monModel C).e oneSig monTheory).toFunctor ⋙ $this))
  rw [monF, Functor.assoc, Functor.assoc, comparison_comp_forget]
  exact congr(inverseFunctor C ⋙ $h)

end Core

/-! ## Lifting to a common size -/

attribute [local instance] uliftCategory

section Lift
variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- `C` with objects and morphisms lifted to universe `w`. -/
abbrev Lifted : Type (max u w) := ULiftHom.{w} (ULift.{w} C)

/-- The equivalence `C ≌ Lifted C`. -/
abbrev liftEquiv : C ≌ Lifted.{w} C := ULift.equivalence.trans ULiftHom.equiv

/-- The monoidal structure of `C`, lifted. -/
@[instance_reducible]
def liftedStruct : MonoidalCategoryStruct (Lifted.{w} C) where
  tensorObj X Y :=
    (liftEquiv C).functor.obj ((liftEquiv C).inverse.obj X ⊗ (liftEquiv C).inverse.obj Y)
  whiskerLeft X _ _ f :=
    (liftEquiv C).functor.map ((liftEquiv C).inverse.obj X ◁ (liftEquiv C).inverse.map f)
  whiskerRight f X :=
    (liftEquiv C).functor.map ((liftEquiv C).inverse.map f ▷ (liftEquiv C).inverse.obj X)
  tensorHom f g :=
    (liftEquiv C).functor.map ((liftEquiv C).inverse.map f ⊗ₘ (liftEquiv C).inverse.map g)
  tensorUnit := (liftEquiv C).functor.obj (𝟙_ C)
  associator X Y Z := (liftEquiv C).functor.mapIso
    (α_ ((liftEquiv C).inverse.obj X) ((liftEquiv C).inverse.obj Y) ((liftEquiv C).inverse.obj Z))
  leftUnitor X := (liftEquiv C).functor.mapIso (λ_ ((liftEquiv C).inverse.obj X))
  rightUnitor X := (liftEquiv C).functor.mapIso (ρ_ ((liftEquiv C).inverse.obj X))

attribute [local instance] liftedStruct

/-- The lifted monoidal structure. -/
@[instance_reducible]
def liftedMonoidal : MonoidalCategory (Lifted.{w} C) where
  tensorHom_def _ _ := (liftEquiv C).inverse.map_injective (tensorHom_def _ _)
  id_tensorHom_id _ _ := (liftEquiv C).inverse.map_injective (id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ :=
    (liftEquiv C).inverse.map_injective (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := (liftEquiv C).inverse.map_injective (whiskerLeft_id _ _)
  id_whiskerRight _ _ := (liftEquiv C).inverse.map_injective (id_whiskerRight _ _)
  associator_naturality _ _ _ :=
    (liftEquiv C).inverse.map_injective (associator_naturality _ _ _)
  leftUnitor_naturality _ := (liftEquiv C).inverse.map_injective (leftUnitor_naturality _)
  rightUnitor_naturality _ := (liftEquiv C).inverse.map_injective (rightUnitor_naturality _)
  pentagon _ _ _ _ := (liftEquiv C).inverse.map_injective (pentagon _ _ _ _)
  triangle _ _ := (liftEquiv C).inverse.map_injective (triangle _ _)

attribute [local instance] liftedMonoidal

/-- A monoid of `C`, as a monoid of `Lifted C`. -/
def toLiftedObj (M : Mon C) : Mon (Lifted.{w} C) where
  X := (liftEquiv C).functor.obj M.X
  mon :=
    { one := (liftEquiv C).functor.map (MonObj.one (X := M.X))
      mul := (liftEquiv C).functor.map (MonObj.mul (X := M.X))
      one_mul := (liftEquiv C).inverse.map_injective (MonObj.one_mul M.X)
      mul_one := (liftEquiv C).inverse.map_injective (MonObj.mul_one M.X)
      mul_assoc := (liftEquiv C).inverse.map_injective (MonObj.mul_assoc M.X) }

/-- Monoids of `C` as monoids of `Lifted C`. -/
def toLifted : Mon C ⥤ Mon (Lifted.{w} C) where
  obj := toLiftedObj C
  map {M N} f := Mon.Hom.mk' (M := toLiftedObj C M) (N := toLiftedObj C N)
    ((liftEquiv C).functor.map f.hom)
    ((liftEquiv C).inverse.map_injective (IsMonHom.one_hom f.hom))
    ((liftEquiv C).inverse.map_injective (IsMonHom.mul_hom f.hom))

/-- A monoid of `Lifted C`, as a monoid of `C`. -/
def fromLiftedObj (M : Mon (Lifted.{w} C)) : Mon C where
  X := (liftEquiv C).inverse.obj M.X
  mon :=
    { one := (liftEquiv C).inverse.map (MonObj.one (X := M.X))
      mul := (liftEquiv C).inverse.map (MonObj.mul (X := M.X))
      one_mul := (liftEquiv C).inverse.congr_map (MonObj.one_mul M.X)
      mul_one := (liftEquiv C).inverse.congr_map (MonObj.mul_one M.X)
      mul_assoc := (liftEquiv C).inverse.congr_map (MonObj.mul_assoc M.X) }

/-- Monoids of `Lifted C` as monoids of `C`. -/
def fromLifted : Mon (Lifted.{w} C) ⥤ Mon C where
  obj := fromLiftedObj C
  map {M N} f := Mon.Hom.mk' (M := fromLiftedObj C M) (N := fromLiftedObj C N)
    ((liftEquiv C).inverse.map f.hom)
    ((liftEquiv C).inverse.congr_map (IsMonHom.one_hom f.hom))
    ((liftEquiv C).inverse.congr_map (IsMonHom.mul_hom f.hom))

/-- `fromLifted` lies over `(liftEquiv C).inverse`. -/
lemma fromLifted_comp_forget :
    fromLifted C ⋙ Mon.forget C = Mon.forget (Lifted.{w} C) ⋙ (liftEquiv C).inverse := rfl

end Lift

attribute [local instance] liftedStruct liftedMonoidal

section LiftFunctor
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]

/-- `F` between the lifted categories. -/
abbrev liftF : Lifted.{w} C ⥤ Lifted.{w'} D :=
  (liftEquiv C).inverse ⋙ F ⋙ (liftEquiv D).functor

/-- The lax monoidal structure of `F`, lifted. -/
@[instance_reducible]
def liftFLax : (liftF.{w, w'} F).LaxMonoidal where
  ε := (liftEquiv D).functor.map (ε F)
  μ X Y :=
    (liftEquiv D).functor.map (μ F ((liftEquiv C).inverse.obj X) ((liftEquiv C).inverse.obj Y))
  μ_natural_left _ _ := (liftEquiv D).inverse.map_injective (μ_natural_left F _ _)
  μ_natural_right _ _ := (liftEquiv D).inverse.map_injective (μ_natural_right F _ _)
  associativity _ _ _ := (liftEquiv D).inverse.map_injective (associativity F _ _ _)
  left_unitality _ := (liftEquiv D).inverse.map_injective (left_unitality F _)
  right_unitality _ := (liftEquiv D).inverse.map_injective (right_unitality F _)

end LiftFunctor

/-- **Corollary 3.24 by the paper's route**: a lax monoidal functor `F : C ⥤ D` induces
`F̄ : Mon(C) ⥤ Mon(D)` over `F`, with multiplication `μ_F ≫ F(m)` and unit `ε_F ≫ F(e)`. It is the
functor of Corollary 3.23 (1) for the lax morphism `monoidalLaxMor` of `Σ_Mon`-models, read through
Example 3.20 (1), after lifting `C` and `D` to a common size. -/
theorem exists_monFunctor_of_laxMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (D : Type u')
    [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] :
    ∃ G : Mon C ⥤ Mon D, G ⋙ Mon.forget D = Mon.forget C ⋙ F ∧
      ∀ M : Mon C,
        HEq (MonObj.mul (X := (G.obj M).X))
            (Functor.LaxMonoidal.μ F M.X M.X ≫ F.map (MonObj.mul (X := M.X))) ∧
          HEq (MonObj.one (X := (G.obj M).X))
            (Functor.LaxMonoidal.ε F ≫ F.map (MonObj.one (X := M.X))) := by
  let _ := liftFLax.{max u v u' v', max u v u' v'} F
  let F' := liftF.{max u v u' v', max u v u' v'} F
  have hF := monF_forget.{max u v u' v', max u v u' v'} F'
  refine ⟨toLifted.{max u v u' v'} C ⋙ monF.{max u v u' v', max u v u' v'} F' ⋙
    fromLifted.{max u v u' v'} D, ?_, fun M => ⟨?_, ?_⟩⟩
  · rw [Functor.assoc, Functor.assoc, fromLifted_comp_forget, ← Functor.assoc (monF F'), hF]
    rfl
  · have h := Functor.congr_obj hF ((toLifted C).obj M)
    exact (UlmerBialgebras.Paper.MonModel.heq_map (liftEquiv D).inverse
      congr($h ⊗ $h) h (monF_mul F' _)).trans (heq_of_eq rfl)
  · have h := Functor.congr_obj hF ((toLifted C).obj M)
    exact (UlmerBialgebras.Paper.MonModel.heq_map (liftEquiv D).inverse rfl h
      (monF_one F' _)).trans (heq_of_eq rfl)


end UlmerBialgebras.MonEx
