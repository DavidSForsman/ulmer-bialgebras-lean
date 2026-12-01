module

public import UlmerBialgebras.Sec3.Syntax.CoTheory
public import UlmerBialgebras.Sec3.DefsLoc
public import UlmerBialgebras.Sec6.DefsLoc
public import UlmerBialgebras.Sec3.Examples.SMonPaths
public import UlmerBialgebras.Sec3.Models.CatCells

/-!
# Evaluating the term graph of a `Σ_SMon`-signature

For a symmetric monoidal category `C`, viewed as the `Σ_SMon`-model `M = Loc.smonModel C`, and a
1-signature `σ` relative to `Σ_SMon`, the arrows and paths of
`UlmerBialgebras.Sec3.Examples.SMonPaths` evaluate at an object `z` of `M^σ` to the corresponding
morphisms of `C`:

* a closed term evaluates to the tensor product of the values of its sorts (`ev`);
* the images `g □ b` and `a □ g` of an arrow evaluate to whiskerings, and the instances of the
  transformation symbols to the associator, the unitors, their inverses and the braiding;
* the interchange path evaluates to `tensorμ`.

The defining condition of `M^T` for a theory `T` over `σ` is that the two paths of each equation
agree (`mem_thyObj_iff`).

## Main results

* `UlmerBialgebras.Paper.Loc.SigCalc.pathCell_leftPath_app`, `pathCell_rightPath_app`,
  `pathCell_tensPath_app`: paths under `□` evaluate to whiskerings and tensor products.
* `UlmerBialgebras.Paper.Loc.SigCalc.pathCell_interchangeP_app`: the interchange path evaluates to
  `tensorμ`.
* `UlmerBialgebras.Paper.Loc.SigCalc.mem_thyObj_iff`: an object of `M^σ` is a bialgebra of `T` iff
  the two paths of each equation agree at it.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions 3.13 and 3.14, Examples 3.19
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.Loc.SigCalc

open CategoryTheory MonoidalCategory SigEx SMonPaths

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {sg : OneSig smonSig}

variable (C sg) in
/-- The objects of `M^σ` for the `Σ_SMon`-model of `C`. -/
abbrev SigObj : Type (max u v) := ((smonModel C).sigObj sg : Type (max u v))

/-- The value at `z ∈ M^σ` of a closed term. -/
abbrev ev (t : sg.CTrm ()) (z : SigObj C sg) : C := ((smonModel C).sigTm sg t).toFunctor.obj z

/-- A sort evaluates at `z ∈ M^σ` to its component. -/
@[simp] lemma ev_var (z : SigObj C sg) (s : sg.Srt) : ev (.var s) z = Ins.pt z s := rfl

/-- The term `a □ b` evaluates to the tensor product of the values of `a` and `b`. -/
@[simp] lemma ev_monTens (z : SigObj C sg) (a b : sg.CTrm ()) :
    ev (monTens a b) z = (ev a z ⊗ ev b z : C) := rfl

/-- The term `I` evaluates to the unit object. -/
@[simp] lemma ev_monUnit (z : SigObj C sg) : ev (monUnit : sg.CTrm ()) z = 𝟙_ C := rfl

/-! ## The arrows of the term graph -/

/-- The arrow `g □ b` evaluates to `g ▷ b`. -/
@[simp] lemma arrCell_leftArr_app {a a' : sg.CTrm ()} (b : sg.CTrm ()) (g : sg.Arr a a')
    (z : SigObj C sg) :
    ((smonModel C).arrCell sg (leftArr b g)).toNatTrans.app z =
      MonoidalCategory.whiskerRight (C := C)
        (((smonModel C).arrCell sg g).toNatTrans.app z) (ev b z) := by
  have h := (smonModel C).arrCell_app sg SigEx.MonFun.tens 0
    ![a, b] ![a', b] (fun j hj => by fin_cases j <;> simp_all) g
  refine (congr(($h).toNatTrans.app z)).trans ?_
  let f : ev a z ⟶ ev a' z := ((smonModel C).arrCell sg g).toNatTrans.app z
  calc _ = (𝟙 _ ≫ f ≫ 𝟙 _) ⊗ₘ (𝟙 (ev b z) ≫ 𝟙 (ev b z) ≫ 𝟙 (ev b z)) := rfl
    _ = f ▷ ev b z := by simp only [Category.id_comp, Category.comp_id, tensorHom_id]

/-- The arrow `a □ g` evaluates to `a ◁ g`. -/
@[simp] lemma arrCell_rightArr_app (a : sg.CTrm ()) {b b' : sg.CTrm ()} (g : sg.Arr b b')
    (z : SigObj C sg) :
    ((smonModel C).arrCell sg (rightArr a g)).toNatTrans.app z =
      MonoidalCategory.whiskerLeft (C := C) (ev a z)
        (((smonModel C).arrCell sg g).toNatTrans.app z) := by
  have h := (smonModel C).arrCell_app sg SigEx.MonFun.tens 1
    ![a, b] ![a, b'] (fun j hj => by fin_cases j <;> simp_all) g
  refine (congr(($h).toNatTrans.app z)).trans ?_
  let f : ev b z ⟶ ev b' z := ((smonModel C).arrCell sg g).toNatTrans.app z
  calc _ = (𝟙 (ev a z) ≫ 𝟙 (ev a z) ≫ 𝟙 (ev a z)) ⊗ₘ (𝟙 _ ≫ f ≫ 𝟙 _) := rfl
    _ = ev a z ◁ f := by simp only [Category.id_comp, Category.comp_id, id_tensorHom]

/-- The associator arrow evaluates to the associator. -/
@[simp] lemma arrCell_assocArr_app (t₁ t₂ t₃ : sg.CTrm ()) (z : SigObj C sg) :
    ((smonModel C).arrCell sg (assocArr sg t₁ t₂ t₃)).toNatTrans.app z =
      (α_ (ev t₁ z) (ev t₂ z) (ev t₃ z)).hom := by
  rw [assocArr, Model.arrCell_transport, Model.arrCell_tr, Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The inverse associator arrow evaluates to the inverse associator. -/
@[simp] lemma arrCell_assocInvArr_app (t₁ t₂ t₃ : sg.CTrm ()) (z : SigObj C sg) :
    ((smonModel C).arrCell sg (assocInvArr sg t₁ t₂ t₃)).toNatTrans.app z =
      (α_ (ev t₁ z) (ev t₂ z) (ev t₃ z)).inv := by
  rw [assocInvArr, Model.arrCell_transport, Model.arrCell_tr, Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The left unitor arrow evaluates to the left unitor. -/
@[simp] lemma arrCell_lunitArr_app (t : sg.CTrm ()) (z : SigObj C sg) :
    ((smonModel C).arrCell sg (lunitArr sg t)).toNatTrans.app z = (λ_ (ev t z)).hom := by
  rw [lunitArr, Model.arrCell_transport, Model.arrCell_tr, Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The inverse left unitor arrow evaluates to the inverse left unitor. -/
@[simp] lemma arrCell_lunitInvArr_app (t : sg.CTrm ()) (z : SigObj C sg) :
    ((smonModel C).arrCell sg (lunitInvArr sg t)).toNatTrans.app z = (λ_ (ev t z)).inv := by
  rw [lunitInvArr, Model.arrCell_transport, Model.arrCell_tr, Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The right unitor arrow evaluates to the right unitor. -/
@[simp] lemma arrCell_runitArr_app (t : sg.CTrm ()) (z : SigObj C sg) :
    ((smonModel C).arrCell sg (runitArr sg t)).toNatTrans.app z = (ρ_ (ev t z)).hom := by
  rw [runitArr, Model.arrCell_transport, Model.arrCell_tr, Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The inverse right unitor arrow evaluates to the inverse right unitor. -/
@[simp] lemma arrCell_runitInvArr_app (t : sg.CTrm ()) (z : SigObj C sg) :
    ((smonModel C).arrCell sg (runitInvArr sg t)).toNatTrans.app z = (ρ_ (ev t z)).inv := by
  rw [runitInvArr, Model.arrCell_transport, Model.arrCell_tr, Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The symmetry arrow evaluates to the braiding. -/
@[simp] lemma arrCell_symArr_app (t₁ t₂ : sg.CTrm ()) (z : SigObj C sg) :
    ((smonModel C).arrCell sg (symArr sg t₁ t₂)).toNatTrans.app z =
      (β_ (ev t₁ z) (ev t₂ z)).hom := by
  rw [symArr, Model.arrCell_transport, Model.arrCell_tr, Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Cat.Hom₂.comp_app,
    Cat.eqToHom_app, Cat.whiskerLeft_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-! ## The paths of the term graph -/

/-- Path evaluation sends concatenation of paths to vertical composition of 2-cells. -/
@[simp] lemma pathCell_comp {t t' t'' : sg.CTrm ()} (p : sg.Path t t') (q : sg.Path t' t'') :
    (smonModel C).pathCell sg (p.comp q) =
      (smonModel C).pathCell sg p ≫ (smonModel C).pathCell sg q :=
  (smonModel C).pathCell_comp sg p q

/-- A one-arrow path evaluates to the 2-cell of that arrow. -/
@[simp] lemma pathCell_arrPath {t t' : sg.CTrm ()} (g : sg.Arr t t') :
    (smonModel C).pathCell sg (arrPath g) = (smonModel C).arrCell sg g := by
  simp [arrPath]

/-- The path `p □ b` evaluates to `p ▷ b`. -/
@[simp] lemma pathCell_leftPath_app (b : sg.CTrm ()) {a t : sg.CTrm ()} (p : sg.Path a t)
    (z : SigObj C sg) :
    ((smonModel C).pathCell sg (leftPath b p)).toNatTrans.app z =
      MonoidalCategory.whiskerRight (C := C)
        (((smonModel C).pathCell sg p).toNatTrans.app z) (ev b z) := by
  induction p with
  | nil t =>
    simp only [leftPath, Model.pathCell_nil, Cat.Hom₂.id_app]
    exact (MonoidalCategory.id_whiskerRight (C := C) _ _).symm
  | cons g p ih =>
    simp only [leftPath, Model.pathCell_cons, Cat.Hom₂.comp_app, ih, arrCell_leftArr_app]
    exact (MonoidalCategory.comp_whiskerRight (C := C) _ _ _).symm

/-- The path `a □ p` evaluates to `a ◁ p`. -/
@[simp] lemma pathCell_rightPath_app (a : sg.CTrm ()) {b t : sg.CTrm ()} (p : sg.Path b t)
    (z : SigObj C sg) :
    ((smonModel C).pathCell sg (rightPath a p)).toNatTrans.app z =
      MonoidalCategory.whiskerLeft (C := C) (ev a z)
        (((smonModel C).pathCell sg p).toNatTrans.app z) := by
  induction p with
  | nil t =>
    simp only [rightPath, Model.pathCell_nil, Cat.Hom₂.id_app]
    exact (MonoidalCategory.whiskerLeft_id (C := C) _ _).symm
  | cons g p ih =>
    simp only [rightPath, Model.pathCell_cons, Cat.Hom₂.comp_app, ih, arrCell_rightArr_app]
    exact (MonoidalCategory.whiskerLeft_comp (C := C) _ _ _).symm

/-- The path `p □ q` evaluates to `p ⊗ q`. -/
@[simp] lemma pathCell_tensPath_app {a a' b b' : sg.CTrm ()} (p : sg.Path a a')
    (q : sg.Path b b') (z : SigObj C sg) :
    ((smonModel C).pathCell sg (tensPath p q)).toNatTrans.app z =
      MonoidalCategory.tensorHom (C := C) (((smonModel C).pathCell sg p).toNatTrans.app z)
        (((smonModel C).pathCell sg q).toNatTrans.app z) := by
  simp only [tensPath, pathCell_comp, Cat.Hom₂.comp_app, pathCell_leftPath_app,
    pathCell_rightPath_app]
  exact (MonoidalCategory.tensorHom_def (C := C) _ _).symm

/-- The interchange path evaluates to `tensorμ`. -/
@[simp] lemma pathCell_interchangeP_app (t₁ t₂ t₃ t₄ : sg.CTrm ()) (z : SigObj C sg) :
    ((smonModel C).pathCell sg (interchangeP sg t₁ t₂ t₃ t₄)).toNatTrans.app z =
      tensorμ (ev t₁ z) (ev t₂ z) (ev t₃ z) (ev t₄ z) := by
  simp only [interchangeP, Model.pathCell_cons, Model.pathCell_nil, Cat.Hom₂.comp_app,
    arrCell_assocArr_app, arrCell_assocInvArr_app, arrCell_rightArr_app,
    arrCell_leftArr_app, arrCell_symArr_app, Category.comp_id]
  rfl

/-! ## The defining condition of `M^T` -/

/-- The `r`-component at `z` of the 2-cell of left-hand sides is the evaluation at `z` of the path
`T.lhs r`. -/
lemma lhsCell_app (T : Theory sg) (z : SigObj C sg) (r : T.Eqn) :
    ((smonModel C).lhsCell sg T).toNatTrans.app z r =
      ((smonModel C).pathCell sg (T.lhs r)).toNatTrans.app z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The `r`-component at `z` of the 2-cell of right-hand sides is the evaluation at `z` of the
path `T.rhs r`. -/
lemma rhsCell_app (T : Theory sg) (z : SigObj C sg) (r : T.Eqn) :
    ((smonModel C).rhsCell sg T).toNatTrans.app z r =
      ((smonModel C).pathCell sg (T.rhs r)).toNatTrans.app z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **The defining condition of `M^T`**: an object of `M^σ` is a bialgebra of `T` exactly when the
two paths of each equation of `T` agree at it. -/
lemma mem_thyObj_iff (T : Theory sg) (z : SigObj C sg) :
    ((smonModel C).lhsCell sg T).toNatTrans.app z =
        ((smonModel C).rhsCell sg T).toNatTrans.app z ↔
      ∀ r, ((smonModel C).pathCell sg (T.lhs r)).toNatTrans.app z =
        ((smonModel C).pathCell sg (T.rhs r)).toNatTrans.app z := by
  constructor
  · intro h r
    exact (lhsCell_app T z r).symm.trans (congr($h r).trans (rhsCell_app T z r))
  · intro h
    funext r
    exact (lhsCell_app T z r).trans ((h r).trans (rhsCell_app T z r).symm)

end UlmerBialgebras.Paper.Loc.SigCalc
