module

public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import UlmerBialgebras.Paper.Sec3DefsLoc
public import UlmerBialgebras.Paper.Sec6DefsLoc
public import UlmerBialgebras.Paper.Sec3DefsHopfModel
public import UlmerBialgebras.Examples.SMonHopfEx
public import UlmerBialgebras.Proofs.Sec6.SMonSigObj
public import UlmerBialgebras.Proofs.Sec3.CategoryIso
public import Hopf.Cocommutative.CommCocommHopf
public import Hopf.Cocommutative.GrpCommComonHopf

/-!
# `M^T` for the theories of Hopf algebras over `Σ_SMon`

For a symmetric monoidal category `C` and its `Σ_SMon`-model `M = Loc.smonModel C`, this file
computes the objects of bialgebras `M^T` of the theories `T = theoryOn P` of
`UlmerBialgebras.Examples.SMonHopfEx`, among them `T_Hopf`, `T_cocHopf`, `T_commHopf` and
`T_coccomHopf`:

* an object of `M^σ` is an object `x` of `C` with morphisms `µ : x ⊗ x ⟶ x`, `u : 𝟙_ C ⟶ x`,
  `δ : x ⟶ x ⊗ x`, `ε : x ⟶ 𝟙_ C` and `S : x ⟶ x` (`ob`, `mul`, …);
* the arrows and paths of the term graph evaluate to the corresponding composites of these
  morphisms with whiskerings, associators, unitors and the symmetry; the interchange path evaluates
  to `tensorμ` (`UlmerBialgebras/Proofs/Sec6/SMonSigCalc.lean`, for any 1-signature over `Σ_SMon`);
* the two paths of each of the fourteen equations agree at `z` iff `EqnHolds z r`, the
  corresponding axiom of Mathlib's classes (`pathCell_eqn_iff`), so the defining condition of
  `M^{theoryOn P}` is that the equations `r` with `P r` hold (`mem_thyOn_iff`).

Consequently the comparison functors to Mathlib's category `Hopf C` of Hopf monoids and to its full
subcategories of cocommutative, of commutative, and of commutative and cocommutative Hopf monoids
are isomorphisms of categories over `C`:

* `M^{T_Hopf} ≅ Hopf C` (`comparison_comp_hopfInverse`, `hopfInverse_comp_comparison`);
* `M^{T_cocHopf} ≅ CocommHopf C` (`cocComparison_comp_cocInverse`,
  `cocInverse_comp_cocComparison`);
* `M^{T_commHopf} ≅ CommHopf C` (`commComparison_comp_commInverse`,
  `commInverse_comp_commComparison`);
* `M^{T_coccomHopf} ≅ CommCocommHopf C` (`coccomComparison_comp_coccomInverse`,
  `coccomInverse_comp_coccomComparison`).

## Main results

* `UlmerBialgebras.Paper.SMonHopfModel.mem_thyOn_iff`: an object of `M^σ` is a bialgebra of
  `theoryOn P` iff it satisfies the equations `r` with `P r`.
* `UlmerBialgebras.Paper.SMonHopfModel.comparison`: the comparison functor
  `M^{theoryOn P} ⥤ Hopf C`, when `P` contains the twelve Hopf equations.
* `UlmerBialgebras.Paper.SMonHopfModel.hopfInverse`, `cocInverse`, `commInverse`,
  `coccomInverse`: the strict inverses of the comparison functors of `T_Hopf`, `T_cocHopf`,
  `T_commHopf` and `T_coccomHopf`.
* `UlmerBialgebras.Paper.SMonHopfModel.comparison_comp_hopfForget` and its three variants: the
  comparison functors lie over `C`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions 3.13 and 3.14, Examples 3.19 and 3.20 (2)
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.SMonHopfModel

open CategoryTheory MonoidalCategory SMonPaths SMonHopfEx
open Loc.SigCalc hiding SigObj ThyObj sigHomMk

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-! ## The objects of `M^σ` -/

variable (C) in
/-- The objects of `M^σ` for the `Σ_SMon`-model of `C`. -/
abbrev SigObj : Type (max u v) := Loc.SigCalc.SigObj C oneSig

variable (C) in
/-- The category `M^{theoryOn P}` of bialgebras of `theoryOn P` in the `Σ_SMon`-model of `C`. -/
abbrev ThyObj (P : EqnSym → Prop) : Type (max u v) :=
  ((Loc.smonModel C).thyObj oneSig (theoryOn P) : Type (max u v))

/-- The multiplication of an object of `M^σ`. -/
def mul (z : SigObj C) : ob z ⊗ ob z ⟶ ob z := Ins.cell z FnSym.mul

/-- The unit of an object of `M^σ`. -/
def one (z : SigObj C) : 𝟙_ C ⟶ ob z := Ins.cell z FnSym.one

/-- The comultiplication of an object of `M^σ`. -/
def comul (z : SigObj C) : ob z ⟶ ob z ⊗ ob z := Ins.cell z FnSym.comul

/-- The counit of an object of `M^σ`. -/
def counit (z : SigObj C) : ob z ⟶ 𝟙_ C := Ins.cell z FnSym.counit

/-- The antipode of an object of `M^σ`. -/
def antipode (z : SigObj C) : ob z ⟶ ob z := Ins.cell z FnSym.antipode

/-- The sort `s` evaluates at `z ∈ M^σ` to the underlying object `ob z`. -/
@[simp] lemma ev_sTm (z : SigObj C) : ev sTm z = ob z := rfl

/-! ## The arrows of the term graph -/

/-- The arrow of the function symbol `µ` evaluates at `z ∈ M^σ` to `mul z`. -/
@[simp] lemma arrCell_mul_app (z : SigObj C) :
    ((Loc.smonModel C).arrCell oneSig (fnArr FnSym.mul)).toNatTrans.app z = mul z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The arrow of the function symbol `u` evaluates at `z ∈ M^σ` to `one z`. -/
@[simp] lemma arrCell_one_app (z : SigObj C) :
    ((Loc.smonModel C).arrCell oneSig (fnArr FnSym.one)).toNatTrans.app z = one z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The arrow of the function symbol `δ` evaluates at `z ∈ M^σ` to `comul z`. -/
@[simp] lemma arrCell_comul_app (z : SigObj C) :
    ((Loc.smonModel C).arrCell oneSig (fnArr FnSym.comul)).toNatTrans.app z = comul z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The arrow of the function symbol `ε` evaluates at `z ∈ M^σ` to `counit z`. -/
@[simp] lemma arrCell_counit_app (z : SigObj C) :
    ((Loc.smonModel C).arrCell oneSig (fnArr FnSym.counit)).toNatTrans.app z = counit z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The arrow of the function symbol `S` evaluates at `z ∈ M^σ` to `antipode z`. -/
@[simp] lemma arrCell_antipode_app (z : SigObj C) :
    ((Loc.smonModel C).arrCell oneSig (fnArr FnSym.antipode)).toNatTrans.app z = antipode z := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-! ## The paths of the term graph -/

/-- The path `µ` evaluates at `z ∈ M^σ` to `mul z`. -/
@[simp] lemma pathCell_mulP_app (z : SigObj C) :
    ((Loc.smonModel C).pathCell oneSig mulP).toNatTrans.app z = mul z := by
  simpa only [mulP, pathCell_arrPath] using arrCell_mul_app (C := C) z

/-- The path `u` evaluates at `z ∈ M^σ` to `one z`. -/
@[simp] lemma pathCell_oneP_app (z : SigObj C) :
    ((Loc.smonModel C).pathCell oneSig oneP).toNatTrans.app z = one z := by
  simpa only [oneP, pathCell_arrPath] using arrCell_one_app (C := C) z

/-- The path `δ` evaluates at `z ∈ M^σ` to `comul z`. -/
@[simp] lemma pathCell_comulP_app (z : SigObj C) :
    ((Loc.smonModel C).pathCell oneSig comulP).toNatTrans.app z = comul z := by
  simpa only [comulP, pathCell_arrPath] using arrCell_comul_app (C := C) z

/-- The path `ε` evaluates at `z ∈ M^σ` to `counit z`. -/
@[simp] lemma pathCell_counitP_app (z : SigObj C) :
    ((Loc.smonModel C).pathCell oneSig counitP).toNatTrans.app z = counit z := by
  simpa only [counitP, pathCell_arrPath] using arrCell_counit_app (C := C) z

/-- The path `S` evaluates at `z ∈ M^σ` to `antipode z`. -/
@[simp] lemma pathCell_antipodeP_app (z : SigObj C) :
    ((Loc.smonModel C).pathCell oneSig antipodeP).toNatTrans.app z = antipode z := by
  simpa only [antipodeP, pathCell_arrPath] using arrCell_antipode_app (C := C) z

/-! ## The equations -/

/-- The equation `r`, evaluated at an object `z` of `M^σ`: the corresponding axiom of Mathlib's
`MonObj`, `ComonObj`, `BimonObj`, `HopfObj`, `IsCommMonObj` or `IsCommComonObj`. -/
def EqnHolds (z : SigObj C) : EqnSym → Prop
  | .mulAssoc => mul z ▷ ob z ≫ mul z = (α_ (ob z) (ob z) (ob z)).hom ≫ ob z ◁ mul z ≫ mul z
  | .oneMul => one z ▷ ob z ≫ mul z = (λ_ (ob z)).hom
  | .mulOne => ob z ◁ one z ≫ mul z = (ρ_ (ob z)).hom
  | .comulAssoc =>
      comul z ≫ ob z ◁ comul z = comul z ≫ comul z ▷ ob z ≫ (α_ (ob z) (ob z) (ob z)).hom
  | .counitComul => comul z ≫ counit z ▷ ob z = (λ_ (ob z)).inv
  | .comulCounit => comul z ≫ ob z ◁ counit z = (ρ_ (ob z)).inv
  | .mulComul => mul z ≫ comul z =
      (comul z ⊗ₘ comul z) ≫ tensorμ (ob z) (ob z) (ob z) (ob z) ≫ (mul z ⊗ₘ mul z)
  | .oneComul => one z ≫ comul z = (λ_ (𝟙_ C)).inv ≫ (one z ⊗ₘ one z)
  | .mulCounit => mul z ≫ counit z = (counit z ⊗ₘ counit z) ≫ (λ_ (𝟙_ C)).hom
  | .oneCounit => one z ≫ counit z = 𝟙 (𝟙_ C)
  | .antipodeLeft => comul z ≫ antipode z ▷ ob z ≫ mul z = counit z ≫ one z
  | .antipodeRight => comul z ≫ ob z ◁ antipode z ≫ mul z = counit z ≫ one z
  | .mulComm => (β_ (ob z) (ob z)).hom ≫ mul z = mul z
  | .comulComm => comul z ≫ (β_ (ob z) (ob z)).hom = comul z

/-- **The evaluation of the equations**: the two paths of the equation `r` agree at `z ∈ M^σ` iff
`EqnHolds z r`. -/
lemma pathCell_eqn_iff (z : SigObj C) (r : EqnSym) :
    ((Loc.smonModel C).pathCell oneSig (eqnLhs r)).toNatTrans.app z =
        ((Loc.smonModel C).pathCell oneSig (eqnRhs r)).toNatTrans.app z ↔ EqnHolds z r := by
  cases r <;>
    simp only [eqnLhs, eqnRhs, EqnHolds, pathCell_comp, pathCell_arrPath, Cat.Hom₂.comp_app,
      Model.pathCell_nil, Cat.Hom₂.id_app, pathCell_leftPath_app, pathCell_rightPath_app,
      pathCell_tensPath_app, pathCell_interchangeP_app, pathCell_mulP_app, pathCell_oneP_app,
      pathCell_comulP_app, pathCell_counitP_app, pathCell_antipodeP_app, arrCell_assocArr_app,
      arrCell_lunitArr_app, arrCell_runitArr_app, arrCell_lunitInvArr_app,
      arrCell_runitInvArr_app, arrCell_symArr_app, ev_sTm, ev_monUnit] <;>
    exact Iff.rfl

/-! ## The defining condition of `M^T` -/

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

/-- The underlying morphism of a morphism of `M^σ` commutes with the multiplications. -/
lemma bs_mul {z z' : SigObj C} (f : z ⟶ z') : mul z ≫ bs f = (bs f ⊗ₘ bs f) ≫ mul z' :=
  congr($(f.w) FnSym.mul)

/-- The underlying morphism of a morphism of `M^σ` commutes with the units. -/
lemma bs_one {z z' : SigObj C} (f : z ⟶ z') : one z ≫ bs f = one z' := by
  have h : one z ≫ bs f = 𝟙 (𝟙_ C) ≫ one z' := congr($(f.w) FnSym.one)
  simpa using h

/-- The underlying morphism of a morphism of `M^σ` commutes with the comultiplications. -/
lemma bs_comul {z z' : SigObj C} (f : z ⟶ z') : bs f ≫ comul z' = comul z ≫ (bs f ⊗ₘ bs f) :=
  congr($(f.w) FnSym.comul).symm

/-- The underlying morphism of a morphism of `M^σ` commutes with the counits. -/
lemma bs_counit {z z' : SigObj C} (f : z ⟶ z') : bs f ≫ counit z' = counit z := by
  have h : counit z ≫ 𝟙 (𝟙_ C) = bs f ≫ counit z' := congr($(f.w) FnSym.counit)
  simpa using h.symm

/-- A morphism of `M^σ`, built from a morphism of `C` compatible with the five operations. -/
def sigHomMk {z z' : SigObj C} (g : ob z ⟶ ob z')
    (hm : mul z ≫ g = (g ⊗ₘ g) ≫ mul z') (he : one z ≫ g = one z')
    (hc : g ≫ comul z' = comul z ≫ (g ⊗ₘ g)) (hu : g ≫ counit z' = counit z)
    (hs : antipode z ≫ g = g ≫ antipode z') : z ⟶ z' :=
  Loc.SigCalc.sigHomMk (fun _ => g) fun f => by
    cases f
    · exact hm
    · exact he.trans (Category.id_comp _).symm
    · exact hc.symm
    · exact (Category.comp_id _).trans hu.symm
    · exact hs

/-! ## Objects of `M^σ` satisfying the Hopf equations are Hopf monoids -/

section HopfOf

variable (z : SigObj C) (h : ∀ r, IsHopfEqn r → EqnHolds z r)

/-- The monoid structure of an object of `M^σ` satisfying the equations of `T_Hopf`. -/
@[instance_reducible] def monObjOf : MonObj (ob z) where
  one := one z
  mul := mul z
  one_mul := h .oneMul (by decide)
  mul_one := h .mulOne (by decide)
  mul_assoc := h .mulAssoc (by decide)

/-- The comonoid structure of an object of `M^σ` satisfying the equations of `T_Hopf`. -/
@[instance_reducible] def comonObjOf : ComonObj (ob z) where
  counit := counit z
  comul := comul z
  counit_comul := h .counitComul (by decide)
  comul_counit := h .comulCounit (by decide)
  comul_assoc := h .comulAssoc (by decide)

/-- The bimonoid structure of an object of `M^σ` satisfying the equations of `T_Hopf`. -/
@[instance_reducible] def bimonObjOf : BimonObj (ob z) where
  toMonObj := monObjOf z h
  toComonObj := comonObjOf z h
  mul_comul := h .mulComul (by decide)
  one_comul := h .oneComul (by decide)
  mul_counit := h .mulCounit (by decide)
  one_counit := h .oneCounit (by decide)

/-- The Hopf monoid structure of an object of `M^σ` satisfying the equations of `T_Hopf`. -/
@[instance_reducible] def hopfObjOf : HopfObj (ob z) where
  toBimonObj := bimonObjOf z h
  antipode := antipode z
  antipode_left := h .antipodeLeft (by decide)
  antipode_right := h .antipodeRight (by decide)

/-- An object of `M^σ` satisfying the equations of `T_Hopf`, as a Hopf monoid of `C`. -/
def toHopf : Hopf C where
  X := ob z
  hopf := hopfObjOf z h

end HopfOf

/-- A morphism of `M^σ` between objects satisfying the equations of `T_Hopf`, as a morphism of
Hopf monoids. -/
def hopfHom {z z' : SigObj C} (h : ∀ r, IsHopfEqn r → EqnHolds z r)
    (h' : ∀ r, IsHopfEqn r → EqnHolds z' r) (f : z ⟶ z') : toHopf z h ⟶ toHopf z' h' where
  hom := Comon.Hom.mk' (Mon.Hom.mk' (bs f) (bs_one f) (bs_mul f))
    (Mon.Hom.ext (bs_counit f)) (Mon.Hom.ext (bs_comul f))

/-! ## The comparison functor -/

variable (C) in
/-- **The comparison functor** from the bialgebras of `theoryOn P` to the Hopf monoids of `C`, when
`P` contains the twelve equations of `T_Hopf`. -/
def comparison (P : EqnSym → Prop) (hP : ∀ r, IsHopfEqn r → P r) : ThyObj C P ⥤ Hopf C where
  obj t := toHopf t.obj fun r hr => thy_holds t r (hP r hr)
  map f := hopfHom _ _ f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison functor is faithful. -/
instance (P : EqnSym → Prop) (hP : ∀ r, IsHopfEqn r → P r) : (comparison C P hP).Faithful where
  map_injective h := thyHom_ext congr(($h).hom.hom.hom)

/-- A morphism of Hopf monoids between the images of two bialgebras of `theoryOn P`, as a morphism
of bialgebras. -/
def homOfHopfHom {P : EqnSym → Prop} {hP : ∀ r, IsHopfEqn r → P r} {t t' : ThyObj C P}
    (g : (comparison C P hP).obj t ⟶ (comparison C P hP).obj t') : t ⟶ t' :=
  have hm : mul t.obj ≫ g.hom.hom.hom = (g.hom.hom.hom ⊗ₘ g.hom.hom.hom) ≫ mul t'.obj :=
    IsMonHom.mul_hom g.hom.hom.hom
  have he : one t.obj ≫ g.hom.hom.hom = one t'.obj := IsMonHom.one_hom g.hom.hom.hom
  have hc : g.hom.hom.hom ≫ comul t'.obj = comul t.obj ≫ (g.hom.hom.hom ⊗ₘ g.hom.hom.hom) :=
    (GrpHopf.isComonHom_hopfHom g).hom_comul
  have hu : g.hom.hom.hom ≫ counit t'.obj = counit t.obj :=
    (GrpHopf.isComonHom_hopfHom g).hom_counit
  haveI : IsBimonHom (M := ((comparison C P hP).obj t).X) (N := ((comparison C P hP).obj t').X)
      g.hom.hom.hom :=
    { one_hom := he, mul_hom := hm, hom_counit := hu, hom_comul := hc }
  have hs : antipode t.obj ≫ g.hom.hom.hom = g.hom.hom.hom ≫ antipode t'.obj :=
    (HopfObj.hom_antipode (A := ((comparison C P hP).obj t).X)
      (B := ((comparison C P hP).obj t').X) g.hom.hom.hom).symm
  ObjectProperty.homMk (sigHomMk g.hom.hom.hom hm he hc hu hs)

/-! ## Hopf monoids are objects of `M^T` -/

/-- A Hopf monoid of `C`, as an object of `M^σ`. -/
def ofHopfSig (H : Hopf C) : SigObj C where
  obj := fun _ => H.X
  hom := fun f => match f with
    | FnSym.mul => (MonObj.mul : H.X ⊗ H.X ⟶ H.X)
    | FnSym.one => (MonObj.one : 𝟙_ C ⟶ H.X)
    | FnSym.comul => (ComonObj.comul : H.X ⟶ H.X ⊗ H.X)
    | FnSym.counit => (ComonObj.counit : H.X ⟶ 𝟙_ C)
    | FnSym.antipode => (HopfObj.antipode : H.X ⟶ H.X)

/-- A Hopf monoid satisfies the twelve equations of `T_Hopf`. -/
lemma eqnHolds_ofHopfSig (H : Hopf C) : ∀ r, IsHopfEqn r → EqnHolds (ofHopfSig H) r
  | .mulAssoc, _ => MonObj.mul_assoc H.X
  | .oneMul, _ => MonObj.one_mul H.X
  | .mulOne, _ => MonObj.mul_one H.X
  | .comulAssoc, _ => ComonObj.comul_assoc H.X
  | .counitComul, _ => ComonObj.counit_comul H.X
  | .comulCounit, _ => ComonObj.comul_counit H.X
  | .mulComul, _ => BimonObj.mul_comul H.X
  | .oneComul, _ => BimonObj.one_comul H.X
  | .mulCounit, _ => BimonObj.mul_counit H.X
  | .oneCounit, _ => BimonObj.one_counit H.X
  | .antipodeLeft, _ => HopfObj.antipode_left H.X
  | .antipodeRight, _ => HopfObj.antipode_right H.X
  | .mulComm, h => absurd rfl h.1
  | .comulComm, h => absurd rfl h.2

/-- A commutative Hopf monoid satisfies commutativity. -/
lemma eqnHolds_ofHopfSig_mulComm (H : Hopf C) [IsCommMonObj H.X] :
    EqnHolds (ofHopfSig H) .mulComm :=
  IsCommMonObj.mul_comm H.X

/-- A cocommutative Hopf monoid satisfies cocommutativity. -/
lemma eqnHolds_ofHopfSig_comulComm (H : Hopf C) [IsCommComonObj H.X] :
    EqnHolds (ofHopfSig H) .comulComm :=
  IsCommComonObj.comul_comm H.X

/-- A Hopf monoid satisfying the equations `r` with `P r`, as a bialgebra of `theoryOn P`. -/
def ofHopf (P : EqnSym → Prop) (H : Hopf C) (h : ∀ r, P r → EqnHolds (ofHopfSig H) r) :
    ThyObj C P :=
  ⟨ofHopfSig H, (mem_thyOn_iff P (ofHopfSig H)).2 h⟩

/-- The Hopf monoid of a bialgebra of `theoryOn P` satisfies the equations `r` with `P r`. -/
lemma eqnHolds_ofHopfSig_comparison {P : EqnSym → Prop} {hP : ∀ r, IsHopfEqn r → P r}
    (t : ThyObj C P) : ∀ r, P r → EqnHolds (ofHopfSig ((comparison C P hP).obj t)) r := by
  intro r hr
  cases r <;> exact thy_holds t _ hr

/-- Rebuilding a bialgebra of `theoryOn P` from its Hopf monoid gives it back. -/
lemma ofHopf_comparison_obj {P : EqnSym → Prop} {hP : ∀ r, IsHopfEqn r → P r} (t : ThyObj C P) :
    ofHopf P ((comparison C P hP).obj t) (eqnHolds_ofHopfSig_comparison t) = t := by
  apply ObjectProperty.FullSubcategory.ext
  obtain ⟨@⟨pt, cell⟩, ht⟩ := t
  exact sigObj_ext rfl (heq_of_eq (funext fun f => by cases f <;> rfl))

/-! ## `M^{T_Hopf}` is the category of Hopf monoids -/

variable (C) in
/-- The comparison functor of `T_Hopf`. -/
abbrev hopfComparison : ThyObj C IsHopfEqn ⥤ Hopf C := comparison C IsHopfEqn fun _ h => h

variable (C) in
/-- The strict inverse of the comparison functor of `T_Hopf`: a Hopf monoid, as a bialgebra of
`T_Hopf`. -/
def hopfInverse : Hopf C ⥤ ThyObj C IsHopfEqn where
  obj H := ofHopf IsHopfEqn H (eqnHolds_ofHopfSig H)
  map g := homOfHopfHom (hP := fun _ h => h) g
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The comparison functor of `T_Hopf` is a strict left inverse of `hopfInverse`. -/
lemma hopfInverse_comp_comparison : hopfInverse C ⋙ hopfComparison C = 𝟭 (Hopf C) := rfl

variable (C) in
/-- `hopfInverse` is a strict left inverse of the comparison functor of `T_Hopf`. -/
lemma comparison_comp_hopfInverse : hopfComparison C ⋙ hopfInverse C = 𝟭 (ThyObj C IsHopfEqn) :=
  comp_eq_id_of_faithful _ _ (hopfInverse_comp_comparison C) fun t => ofHopf_comparison_obj t

variable (C) in
/-- The comparison functor of `T_Hopf` lies over `C`. -/
lemma comparison_comp_hopfForget :
    hopfComparison C ⋙ HopfModel.hopfForget C =
      ((Loc.smonModel C).thyForget oneSig (theoryOn IsHopfEqn)).toFunctor ⋙
        (((Loc.smonModel C).P0 oneSig).π ()).toFunctor :=
  rfl

/-! ## `M^{T_cocHopf}` is the category of cocommutative Hopf monoids -/

/-- A cocommutative Hopf monoid satisfies the equations of `T_cocHopf`. -/
lemma eqnHolds_ofHopfSig_cocomm (H : Hopf C) [IsCommComonObj H.X] :
    ∀ r, r ≠ .mulComm → EqnHolds (ofHopfSig H) r := by
  intro r hr
  by_cases h : r = .comulComm
  · subst h
    exact eqnHolds_ofHopfSig_comulComm H
  · exact eqnHolds_ofHopfSig H r ⟨hr, h⟩

variable (C) in
/-- The comparison functor of `T_cocHopf`, into the cocommutative Hopf monoids. -/
abbrev cocComparison : ThyObj C (· ≠ .mulComm) ⥤ GrpHopf.CocommHopf C :=
  (GrpHopf.cocommHopf C).lift (comparison C (· ≠ .mulComm) fun _ h => h.1)
    fun t => IsCommComonObj.mk (thy_holds t .comulComm (by decide))

/-- The comparison functor of `T_cocHopf` is faithful. -/
instance : (cocComparison C).Faithful :=
  Functor.Faithful.of_comp_iso ((GrpHopf.cocommHopf C).liftCompιIso _ _)

variable (C) in
/-- The strict inverse of the comparison functor of `T_cocHopf`. -/
def cocInverse : GrpHopf.CocommHopf C ⥤ ThyObj C (· ≠ .mulComm) where
  obj A :=
    haveI : IsCommComonObj A.obj.X := A.property
    ofHopf _ A.obj (eqnHolds_ofHopfSig_cocomm A.obj)
  map g := homOfHopfHom (hP := fun _ h => h.1) g.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The comparison functor of `T_cocHopf` is a strict left inverse of `cocInverse`. -/
lemma cocInverse_comp_cocComparison : cocInverse C ⋙ cocComparison C = 𝟭 _ := rfl

variable (C) in
/-- `cocInverse` is a strict left inverse of the comparison functor of `T_cocHopf`. -/
lemma cocComparison_comp_cocInverse : cocComparison C ⋙ cocInverse C = 𝟭 _ :=
  comp_eq_id_of_faithful _ _ (cocInverse_comp_cocComparison C)
    fun t => ofHopf_comparison_obj (hP := fun _ h => h.1) t

variable (C) in
/-- The comparison functor of `T_cocHopf` lies over `C`. -/
lemma cocComparison_comp_forget :
    cocComparison C ⋙ (GrpHopf.cocommHopf C).ι ⋙ HopfModel.hopfForget C =
      ((Loc.smonModel C).thyForget oneSig (theoryOn (· ≠ .mulComm))).toFunctor ⋙
        (((Loc.smonModel C).P0 oneSig).π ()).toFunctor :=
  rfl

/-! ## `M^{T_commHopf}` is the category of commutative Hopf monoids -/

/-- A commutative Hopf monoid satisfies the equations of `T_commHopf`. -/
lemma eqnHolds_ofHopfSig_comm (H : Hopf C) [IsCommMonObj H.X] :
    ∀ r, r ≠ .comulComm → EqnHolds (ofHopfSig H) r := by
  intro r hr
  by_cases h : r = .mulComm
  · subst h
    exact eqnHolds_ofHopfSig_mulComm H
  · exact eqnHolds_ofHopfSig H r ⟨h, hr⟩

variable (C) in
/-- The comparison functor of `T_commHopf`, into the commutative Hopf monoids. -/
abbrev commComparison : ThyObj C (· ≠ .comulComm) ⥤ GrpHopf.CommHopf C :=
  (GrpHopf.commHopf C).lift (comparison C (· ≠ .comulComm) fun _ h => h.2)
    fun t => IsCommMonObj.mk (thy_holds t .mulComm (by decide))

/-- The comparison functor of `T_commHopf` is faithful. -/
instance : (commComparison C).Faithful :=
  Functor.Faithful.of_comp_iso ((GrpHopf.commHopf C).liftCompιIso _ _)

variable (C) in
/-- The strict inverse of the comparison functor of `T_commHopf`. -/
def commInverse : GrpHopf.CommHopf C ⥤ ThyObj C (· ≠ .comulComm) where
  obj A :=
    haveI : IsCommMonObj A.obj.X := A.property
    ofHopf _ A.obj (eqnHolds_ofHopfSig_comm A.obj)
  map g := homOfHopfHom (hP := fun _ h => h.2) g.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The comparison functor of `T_commHopf` is a strict left inverse of `commInverse`. -/
lemma commInverse_comp_commComparison : commInverse C ⋙ commComparison C = 𝟭 _ := rfl

variable (C) in
/-- `commInverse` is a strict left inverse of the comparison functor of `T_commHopf`. -/
lemma commComparison_comp_commInverse : commComparison C ⋙ commInverse C = 𝟭 _ :=
  comp_eq_id_of_faithful _ _ (commInverse_comp_commComparison C)
    fun t => ofHopf_comparison_obj (hP := fun _ h => h.2) t

variable (C) in
/-- The comparison functor of `T_commHopf` lies over `C`. -/
lemma commComparison_comp_forget :
    commComparison C ⋙ (GrpHopf.commHopf C).ι ⋙ HopfModel.hopfForget C =
      ((Loc.smonModel C).thyForget oneSig (theoryOn (· ≠ .comulComm))).toFunctor ⋙
        (((Loc.smonModel C).P0 oneSig).π ()).toFunctor :=
  rfl

/-! ## `M^{T_coccomHopf}` is the category of commutative and cocommutative Hopf monoids -/

/-- A commutative and cocommutative Hopf monoid satisfies the equations of `T_coccomHopf`. -/
lemma eqnHolds_ofHopfSig_coccom (H : Hopf C) [IsCommMonObj H.X] [IsCommComonObj H.X] :
    ∀ r, True → EqnHolds (ofHopfSig H) r := by
  intro r _
  by_cases h : r = .mulComm
  · subst h
    exact eqnHolds_ofHopfSig_mulComm H
  · exact eqnHolds_ofHopfSig_cocomm H r h

variable (C) in
/-- The comparison functor of `T_coccomHopf`, into the commutative and cocommutative Hopf
monoids. -/
abbrev coccomComparison : ThyObj C (fun _ => True) ⥤ GrpHopf.CommCocommHopf C :=
  (GrpHopf.commCocommHopf C).lift (comparison C (fun _ => True) fun _ _ => trivial)
    fun t => ⟨IsCommMonObj.mk (thy_holds t .mulComm trivial),
      IsCommComonObj.mk (thy_holds t .comulComm trivial)⟩

/-- The comparison functor of `T_coccomHopf` is faithful. -/
instance : (coccomComparison C).Faithful :=
  Functor.Faithful.of_comp_iso ((GrpHopf.commCocommHopf C).liftCompιIso _ _)

variable (C) in
/-- The strict inverse of the comparison functor of `T_coccomHopf`. -/
def coccomInverse : GrpHopf.CommCocommHopf C ⥤ ThyObj C (fun _ => True) where
  obj A :=
    haveI : IsCommMonObj A.obj.X := A.property.1
    haveI : IsCommComonObj A.obj.X := A.property.2
    ofHopf _ A.obj (eqnHolds_ofHopfSig_coccom A.obj)
  map g := homOfHopfHom (hP := fun _ _ => trivial) g.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The comparison functor of `T_coccomHopf` is a strict left inverse of `coccomInverse`. -/
lemma coccomInverse_comp_coccomComparison : coccomInverse C ⋙ coccomComparison C = 𝟭 _ := rfl

variable (C) in
/-- `coccomInverse` is a strict left inverse of the comparison functor of `T_coccomHopf`. -/
lemma coccomComparison_comp_coccomInverse : coccomComparison C ⋙ coccomInverse C = 𝟭 _ :=
  comp_eq_id_of_faithful _ _ (coccomInverse_comp_coccomComparison C)
    fun t => ofHopf_comparison_obj (hP := fun _ _ => trivial) t

variable (C) in
/-- The comparison functor of `T_coccomHopf` lies over `C`. -/
lemma coccomComparison_comp_forget :
    coccomComparison C ⋙ (GrpHopf.commCocommHopf C).ι ⋙ HopfModel.hopfForget C =
      ((Loc.smonModel C).thyForget oneSig (theoryOn fun _ => True)).toFunctor ⋙
        (((Loc.smonModel C).P0 oneSig).π ()).toFunctor :=
  rfl

end UlmerBialgebras.Paper.SMonHopfModel
