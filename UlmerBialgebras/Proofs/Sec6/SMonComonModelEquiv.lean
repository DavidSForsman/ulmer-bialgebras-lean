module

public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import UlmerBialgebras.Paper.Sec3DefsLoc
public import UlmerBialgebras.Paper.Sec6DefsLoc
public import UlmerBialgebras.Examples.SMonComonEx
public import UlmerBialgebras.Proofs.Sec6.SMonSigObj
public import UlmerBialgebras.Proofs.Sec3.CategoryIso

/-!
# `M^T` for the theories of comonoids over `Σ_SMon`

For a symmetric monoidal category `C` and its `Σ_SMon`-model `M = Loc.smonModel C`, this file
computes the objects of bialgebras `M^T` of the theories `T = theoryOn P` of
`UlmerBialgebras.Examples.SMonComonEx`, among them `T_comon` and `T_cocComon`:

* an object of `M^σ` is an object `x` of `C` with morphisms `δ : x ⟶ x ⊗ x` and `ε : x ⟶ 𝟙_ C`
  (`ob`, `comul`, `counit`);
* the two paths of each of the four equations agree at `z` iff `EqnHolds z r`, the corresponding
  axiom of Mathlib's `ComonObj` or `IsCommComonObj` (`pathCell_eqn_iff`), so the defining condition
  of `M^{theoryOn P}` is that the equations `r` with `P r` hold (`mem_thyOn_iff`).

Consequently the comparison functors to Mathlib's categories of comonoids and of cocommutative
comonoids are isomorphisms of categories over `C`:

* `M^{T_comon} ≅ Comon C` (`comonComparison_comp_comonInverse`,
  `comonInverse_comp_comonComparison`);
* `M^{T_cocComon} ≅ CommComon C` (`cocComparison_comp_cocInverse`,
  `cocInverse_comp_cocComparison`).

## Main results

* `UlmerBialgebras.Paper.SMonComonModel.mem_thyOn_iff`: an object of `M^σ` is a bialgebra of
  `theoryOn P` iff it satisfies the equations `r` with `P r`.
* `UlmerBialgebras.Paper.SMonComonModel.comparison`: the comparison functor
  `M^{theoryOn P} ⥤ Comon C`, when `P` contains the three comonoid equations.
* `UlmerBialgebras.Paper.SMonComonModel.comonInverse`, `cocInverse`: the strict inverses of the
  comparison functors of `T_comon` and `T_cocComon`.
* `UlmerBialgebras.Paper.SMonComonModel.comonComparison_comp_forget`,
  `cocComparison_comp_forget`: the comparison functors lie over `C`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions 3.13 and 3.14, Examples 3.19
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.SMonComonModel

open CategoryTheory MonoidalCategory SMonPaths SMonComonEx
open Loc.SigCalc hiding SigObj ThyObj

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-! ## The objects of `M^σ` -/

variable (C) in
/-- The objects of `M^σ` for the `Σ_SMon`-model of `C`. -/
abbrev SigObj : Type (max u v) := Loc.SigCalc.SigObj C oneSig

variable (C) in
/-- The category `M^{theoryOn P}` of bialgebras of `theoryOn P` in the `Σ_SMon`-model of `C`. -/
abbrev ThyObj (P : EqnSym → Prop) : Type (max u v) :=
  ((Loc.smonModel C).thyObj oneSig (theoryOn P) : Type (max u v))

/-- The comultiplication of an object of `M^σ`. -/
def comul (z : SigObj C) : ob z ⟶ ob z ⊗ ob z := Ins.cell z FnSym.comul

/-- The counit of an object of `M^σ`. -/
def counit (z : SigObj C) : ob z ⟶ 𝟙_ C := Ins.cell z FnSym.counit

/-- The sort `s` evaluates at `z ∈ M^σ` to the underlying object `ob z`. -/
@[simp] lemma ev_sTm (z : SigObj C) : ev sTm z = ob z := rfl

/-! ## The arrows and paths of the function symbols -/

/-- The arrow of the function symbol `δ` evaluates at `z ∈ M^σ` to `comul z`. -/
@[simp] lemma arrCell_comul_app (z : SigObj C) :
    ((Loc.smonModel C).arrCell oneSig (fnArr FnSym.comul)).toNatTrans.app z = comul z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The arrow of the function symbol `ε` evaluates at `z ∈ M^σ` to `counit z`. -/
@[simp] lemma arrCell_counit_app (z : SigObj C) :
    ((Loc.smonModel C).arrCell oneSig (fnArr FnSym.counit)).toNatTrans.app z = counit z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The path `δ` evaluates at `z ∈ M^σ` to `comul z`. -/
@[simp] lemma pathCell_comulP_app (z : SigObj C) :
    ((Loc.smonModel C).pathCell oneSig comulP).toNatTrans.app z = comul z := by
  simpa only [comulP, pathCell_arrPath] using arrCell_comul_app (C := C) z

/-- The path `ε` evaluates at `z ∈ M^σ` to `counit z`. -/
@[simp] lemma pathCell_counitP_app (z : SigObj C) :
    ((Loc.smonModel C).pathCell oneSig counitP).toNatTrans.app z = counit z := by
  simpa only [counitP, pathCell_arrPath] using arrCell_counit_app (C := C) z

/-! ## The equations -/

/-- The equation `r`, evaluated at an object `z` of `M^σ`: the corresponding axiom of Mathlib's
`ComonObj` or `IsCommComonObj`. -/
def EqnHolds (z : SigObj C) : EqnSym → Prop
  | .comulAssoc =>
      comul z ≫ ob z ◁ comul z = comul z ≫ comul z ▷ ob z ≫ (α_ (ob z) (ob z) (ob z)).hom
  | .counitComul => comul z ≫ counit z ▷ ob z = (λ_ (ob z)).inv
  | .comulCounit => comul z ≫ ob z ◁ counit z = (ρ_ (ob z)).inv
  | .comulComm => comul z ≫ (β_ (ob z) (ob z)).hom = comul z

/-- **The evaluation of the equations**: the two paths of the equation `r` agree at `z ∈ M^σ` iff
`EqnHolds z r`. -/
lemma pathCell_eqn_iff (z : SigObj C) (r : EqnSym) :
    ((Loc.smonModel C).pathCell oneSig (eqnLhs r)).toNatTrans.app z =
        ((Loc.smonModel C).pathCell oneSig (eqnRhs r)).toNatTrans.app z ↔ EqnHolds z r := by
  cases r <;>
    simp only [eqnLhs, eqnRhs, EqnHolds, pathCell_comp, pathCell_arrPath, Cat.Hom₂.comp_app,
      pathCell_leftPath_app, pathCell_rightPath_app, pathCell_comulP_app, pathCell_counitP_app,
      arrCell_assocArr_app, arrCell_lunitInvArr_app, arrCell_runitInvArr_app, arrCell_symArr_app,
      ev_sTm] <;>
    exact Iff.rfl

/-- **The defining condition of `M^{theoryOn P}`**: an object of `M^σ` is a bialgebra of
`theoryOn P` exactly when it satisfies the equations `r` with `P r`. -/
lemma mem_thyOn_iff (P : EqnSym → Prop) (z : SigObj C) :
    ((Loc.smonModel C).lhsCell oneSig (theoryOn P)).toNatTrans.app z =
        ((Loc.smonModel C).rhsCell oneSig (theoryOn P)).toNatTrans.app z ↔
      ∀ r, P r → EqnHolds z r :=
  (mem_thyObj_iff (theoryOn P) z).trans
    ⟨fun h r hr => (pathCell_eqn_iff z r).1 (h ⟨r, hr⟩),
      fun h r => (pathCell_eqn_iff z r.1).2 (h r.1 r.2)⟩

/-- The equations `r` with `P r` hold in a bialgebra of `theoryOn P`. -/
lemma thy_holds {P : EqnSym → Prop} (t : ThyObj C P) : ∀ r, P r → EqnHolds t.obj r :=
  (mem_thyOn_iff P t.obj).1 t.property

/-! ## Morphisms of `M^σ` -/

/-- The underlying morphism of a morphism of `M^σ` commutes with the comultiplications. -/
lemma bs_comul {z z' : SigObj C} (f : z ⟶ z') : bs f ≫ comul z' = comul z ≫ (bs f ⊗ₘ bs f) :=
  congr($(f.w) FnSym.comul).symm

/-- The underlying morphism of a morphism of `M^σ` commutes with the counits. -/
lemma bs_counit {z z' : SigObj C} (f : z ⟶ z') : bs f ≫ counit z' = counit z := by
  have h : counit z ≫ 𝟙 (𝟙_ C) = bs f ≫ counit z' := congr($(f.w) FnSym.counit)
  simpa using h.symm

/-! ## Objects of `M^σ` satisfying the comonoid equations are comonoids -/

/-- The comonoid structure of an object of `M^σ` satisfying the equations of `T_comon`. -/
@[instance_reducible] def comonObjOf (z : SigObj C) (h : ∀ r, IsComonEqn r → EqnHolds z r) :
    ComonObj (ob z) where
  counit := counit z
  comul := comul z
  counit_comul := h .counitComul (by decide)
  comul_counit := h .comulCounit (by decide)
  comul_assoc := h .comulAssoc (by decide)

/-- An object of `M^σ` satisfying the equations of `T_comon`, as a comonoid of `C`. -/
def toComon (z : SigObj C) (h : ∀ r, IsComonEqn r → EqnHolds z r) : Comon C where
  X := ob z
  comon := comonObjOf z h

/-- A morphism of `M^σ` between objects satisfying the equations of `T_comon`, as a morphism of
comonoids. -/
def comonHom {z z' : SigObj C} (h : ∀ r, IsComonEqn r → EqnHolds z r)
    (h' : ∀ r, IsComonEqn r → EqnHolds z' r) (f : z ⟶ z') : toComon z h ⟶ toComon z' h' :=
  Comon.Hom.mk' (bs f) (bs_counit f) (bs_comul f)

/-! ## The comparison functor -/

variable (C) in
/-- **The comparison functor** from the bialgebras of `theoryOn P` to the comonoids of `C`, when
`P` contains the three equations of `T_comon`. -/
def comparison (P : EqnSym → Prop) (hP : ∀ r, IsComonEqn r → P r) : ThyObj C P ⥤ Comon C where
  obj t := toComon t.obj fun r hr => thy_holds t r (hP r hr)
  map f := comonHom _ _ f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison functor is faithful. -/
instance (P : EqnSym → Prop) (hP : ∀ r, IsComonEqn r → P r) : (comparison C P hP).Faithful where
  map_injective h := thyHom_ext congr(($h).hom)

/-- A morphism of `C` between the underlying objects of two bialgebras of `theoryOn P` that is
compatible with the comultiplications and the counits, as a morphism of bialgebras. -/
def thyHomMk {P : EqnSym → Prop} {t t' : ThyObj C P} (g : ob t.obj ⟶ ob t'.obj)
    (hc : g ≫ comul t'.obj = comul t.obj ≫ (g ⊗ₘ g)) (hu : g ≫ counit t'.obj = counit t.obj) :
    t ⟶ t' :=
  ObjectProperty.homMk <| sigHomMk (fun _ => g) fun f => by
    cases f
    · exact hc.symm
    · exact (Category.comp_id _).trans hu.symm

/-- A morphism of comonoids between the images of two bialgebras of `theoryOn P`, as a morphism of
bialgebras. -/
def homOfComonHom {P : EqnSym → Prop} {hP : ∀ r, IsComonEqn r → P r} {t t' : ThyObj C P}
    (g : (comparison C P hP).obj t ⟶ (comparison C P hP).obj t') : t ⟶ t' :=
  thyHomMk g.hom (IsComonHom.hom_comul g.hom) (IsComonHom.hom_counit g.hom)

/-! ## Comonoids are objects of `M^T` -/

/-- A comonoid of `C`, as an object of `M^σ`. -/
def ofComonSig (M : Comon C) : SigObj C where
  obj := fun _ => M.X
  hom := fun f => match f with
    | FnSym.comul => (ComonObj.comul : M.X ⟶ M.X ⊗ M.X)
    | FnSym.counit => (ComonObj.counit : M.X ⟶ 𝟙_ C)

/-- A comonoid satisfies the three equations of `T_comon`. -/
lemma eqnHolds_ofComonSig (M : Comon C) : ∀ r, IsComonEqn r → EqnHolds (ofComonSig M) r
  | .comulAssoc, _ => ComonObj.comul_assoc M.X
  | .counitComul, _ => ComonObj.counit_comul M.X
  | .comulCounit, _ => ComonObj.comul_counit M.X
  | .comulComm, h => absurd rfl h

/-- A comonoid satisfying the equations `r` with `P r`, as a bialgebra of `theoryOn P`. -/
def ofComon (P : EqnSym → Prop) (M : Comon C) (h : ∀ r, P r → EqnHolds (ofComonSig M) r) :
    ThyObj C P :=
  ⟨ofComonSig M, (mem_thyOn_iff P (ofComonSig M)).2 h⟩

/-- The comonoid of a bialgebra of `theoryOn P` satisfies the equations `r` with `P r`. -/
lemma eqnHolds_ofComonSig_comparison {P : EqnSym → Prop} {hP : ∀ r, IsComonEqn r → P r}
    (t : ThyObj C P) : ∀ r, P r → EqnHolds (ofComonSig ((comparison C P hP).obj t)) r := by
  intro r hr
  cases r <;> exact thy_holds t _ hr

/-- Rebuilding a bialgebra of `theoryOn P` from its comonoid gives it back. -/
lemma ofComon_comparison_obj {P : EqnSym → Prop} {hP : ∀ r, IsComonEqn r → P r}
    (t : ThyObj C P) :
    ofComon P ((comparison C P hP).obj t) (eqnHolds_ofComonSig_comparison t) = t := by
  apply ObjectProperty.FullSubcategory.ext
  obtain ⟨@⟨pt, cell⟩, ht⟩ := t
  exact sigObj_ext rfl (heq_of_eq (funext fun f => by cases f <;> rfl))

/-! ## `M^{T_comon}` is the category of comonoids -/

variable (C) in
/-- The comparison functor of `T_comon`. -/
abbrev comonComparison : ThyObj C IsComonEqn ⥤ Comon C := comparison C IsComonEqn fun _ h => h

variable (C) in
/-- The strict inverse of the comparison functor of `T_comon`: a comonoid, as a bialgebra of
`T_comon`. -/
def comonInverse : Comon C ⥤ ThyObj C IsComonEqn where
  obj M := ofComon IsComonEqn M (eqnHolds_ofComonSig M)
  map g := homOfComonHom (hP := fun _ h => h) g
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The comparison functor of `T_comon` is a strict left inverse of `comonInverse`. -/
lemma comonInverse_comp_comonComparison : comonInverse C ⋙ comonComparison C = 𝟭 (Comon C) :=
  rfl

variable (C) in
/-- `comonInverse` is a strict left inverse of the comparison functor of `T_comon`. -/
lemma comonComparison_comp_comonInverse :
    comonComparison C ⋙ comonInverse C = 𝟭 (ThyObj C IsComonEqn) :=
  comp_eq_id_of_faithful _ _ (comonInverse_comp_comonComparison C) fun t => ofComon_comparison_obj t

variable (C) in
/-- The comparison functor of `T_comon` lies over `C`. -/
lemma comonComparison_comp_forget :
    comonComparison C ⋙ Comon.forget C =
      ((Loc.smonModel C).thyForget oneSig (theoryOn IsComonEqn)).toFunctor ⋙
        (((Loc.smonModel C).P0 oneSig).π ()).toFunctor :=
  rfl

/-! ## `M^{T_cocComon}` is the category of cocommutative comonoids -/

/-- A cocommutative comonoid satisfies the equations of `T_cocComon`. -/
lemma eqnHolds_ofComonSig_cocomm (M : CommComon C) :
    ∀ r, True → EqnHolds (ofComonSig M.toComon) r
  | .comulComm, _ => IsCommComonObj.comul_comm M.X
  | .comulAssoc, _ => eqnHolds_ofComonSig M.toComon .comulAssoc (by decide)
  | .counitComul, _ => eqnHolds_ofComonSig M.toComon .counitComul (by decide)
  | .comulCounit, _ => eqnHolds_ofComonSig M.toComon .comulCounit (by decide)

variable (C) in
/-- The comparison functor of `T_cocComon`, into the cocommutative comonoids. -/
def cocComparison : ThyObj C (fun _ => True) ⥤ CommComon C where
  obj t :=
    letI := comonObjOf t.obj fun r _ => thy_holds t r trivial
    { X := ob t.obj
      comm := ⟨thy_holds t .comulComm trivial⟩ }
  map f := InducedCategory.homMk (F := CommComon.toComon)
    (comonHom (fun r _ => thy_holds _ r trivial) (fun r _ => thy_holds _ r trivial) f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison functor of `T_cocComon` is faithful. -/
instance : (cocComparison C).Faithful where
  map_injective h := thyHom_ext congr(($h).hom.hom)

variable (C) in
/-- The strict inverse of the comparison functor of `T_cocComon`. -/
def cocInverse : CommComon C ⥤ ThyObj C (fun _ => True) where
  obj M := ofComon _ M.toComon (eqnHolds_ofComonSig_cocomm M)
  map g := thyHomMk g.hom.hom (IsComonHom.hom_comul g.hom.hom) (IsComonHom.hom_counit g.hom.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The comparison functor of `T_cocComon` is a strict left inverse of `cocInverse`. -/
lemma cocInverse_comp_cocComparison : cocInverse C ⋙ cocComparison C = 𝟭 _ := rfl

variable (C) in
/-- `cocInverse` is a strict left inverse of the comparison functor of `T_cocComon`. -/
lemma cocComparison_comp_cocInverse : cocComparison C ⋙ cocInverse C = 𝟭 _ :=
  comp_eq_id_of_faithful _ _ (cocInverse_comp_cocComparison C)
    fun t => ofComon_comparison_obj (hP := fun _ _ => trivial) t

variable (C) in
/-- The comparison functor of `T_cocComon` lies over `C`. -/
lemma cocComparison_comp_forget :
    cocComparison C ⋙ CommComon.forget₂Comon C ⋙ Comon.forget C =
      ((Loc.smonModel C).thyForget oneSig (theoryOn fun _ => True)).toFunctor ⋙
        (((Loc.smonModel C).P0 oneSig).π ()).toFunctor :=
  rfl

end UlmerBialgebras.Paper.SMonComonModel
