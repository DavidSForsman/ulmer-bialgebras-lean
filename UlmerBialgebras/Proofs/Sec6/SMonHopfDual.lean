module

public import UlmerBialgebras.Proofs.Sec6.SMonHopfModelEquiv
public import UlmerBialgebras.Paper.Sec6DefsHopf

/-!
# The duality of Hopf algebras over `Σ_SMon`

The fourteen equations of `UlmerBialgebras.SMonHopfEx` come in dual pairs: reversing the arrows
and exchanging `µ ↔ δ`, `u ↔ ε` takes each to its partner (`EqnSym.swap`):
* `mulAssoc ↔ comulAssoc`, `oneMul ↔ counitComul`, `mulOne ↔ comulCounit`;
* `oneComul ↔ mulCounit`;
* `mulComm ↔ comulComm`.

`mulComul`, `oneCounit`, `antipodeLeft` and `antipodeRight` are their own duals.

For a symmetric monoidal category `C`, an object `z` of `M^σ` (an object of `C` with the five
structure maps) gives an object `dualSig z` of `M^σ` for `Cᵒᵖ`: the object `op (ob z)`, whose
multiplication is `(δ_z)ᵒᵖ`, unit `(ε_z)ᵒᵖ`, comultiplication `(µ_z)ᵒᵖ`, counit `(u_z)ᵒᵖ` and
antipode `(S_z)ᵒᵖ`. It satisfies the dual of each equation that `z` satisfies, in the symmetric
monoidal category `Cᵒᵖ`: Mathlib's braiding, symmetric by `UlmerBialgebras.symmetricCategoryOp`
(`eqnHolds_dualSig_iff`).

This gives the duality of bialgebras: `(M^{theoryOn P})ᵒᵖ` is equivalent to
`M^{theoryOn (P ∘ swap)}` over `Cᵒᵖ` (`dualThyEquiv`), over `op` on the underlying objects and
morphisms. For `P = (· ≠ .comulComm)` it relates the commutative Hopf monoids of `C` to the
cocommutative ones of `Cᵒᵖ`, the case that Corollary 6.11 needs for `A = Mod_Rᵒᵖ`.

## Main definitions

* `UlmerBialgebras.SMonHopfEx.EqnSym.swap`: the duality of the fourteen equations.
* `UlmerBialgebras.Paper.SMonHopfModel.dualSig`, `undualSig`: the dual of an object of `M^σ`, and
  its inverse.
* `UlmerBialgebras.Paper.SMonHopfModel.dualThy`, `undualThy`: the functors
  `(M^{theoryOn P})ᵒᵖ ⇄ M^{theoryOn (P ∘ swap)}` over `Cᵒᵖ`.
* `UlmerBialgebras.Paper.SMonHopfModel.dualThyEquiv`: the equivalence they form.

## Main results

* `UlmerBialgebras.Paper.SMonHopfModel.eqnHolds_dualSig_iff`: `dualSig z` satisfies the dual of
  the equation `r` iff `z` satisfies `r`.
* `UlmerBialgebras.Paper.SMonHopfModel.undualSig_dualSig`, `dualSig_undualSig`: the two
  constructions are mutually inverse on objects.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Section 6
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.SMonHopfEx

/-- **The duality of the fourteen equations**: reversing the arrows and exchanging `µ ↔ δ` and
`u ↔ ε` takes each equation to its partner. -/
def EqnSym.swap : EqnSym → EqnSym
  | .mulAssoc => .comulAssoc
  | .oneMul => .counitComul
  | .mulOne => .comulCounit
  | .comulAssoc => .mulAssoc
  | .counitComul => .oneMul
  | .comulCounit => .mulOne
  | .mulComul => .mulComul
  | .oneComul => .mulCounit
  | .mulCounit => .oneComul
  | .oneCounit => .oneCounit
  | .antipodeLeft => .antipodeLeft
  | .antipodeRight => .antipodeRight
  | .mulComm => .comulComm
  | .comulComm => .mulComm

/-- The duality of the equations is an involution. -/
@[simp] lemma EqnSym.swap_swap (r : EqnSym) : r.swap.swap = r := by
  cases r
  all_goals rfl

end UlmerBialgebras.SMonHopfEx

namespace UlmerBialgebras.Paper.SMonHopfModel

open CategoryTheory MonoidalCategory BraidedCategory Opposite SMonHopfEx
open Loc.SigCalc (ob bs bs_injective sigObj_ext)

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- **The dual of an object of `M^σ`**: the object `op (ob z)` of `Cᵒᵖ`, with multiplication
`(δ_z)ᵒᵖ`, unit `(ε_z)ᵒᵖ`, comultiplication `(µ_z)ᵒᵖ`, counit `(u_z)ᵒᵖ` and antipode `(S_z)ᵒᵖ`. -/
def dualSig (z : SigObj C) : SigObj Cᵒᵖ where
  obj := fun _ => op (ob z)
  hom := fun f => match f with
    | FnSym.mul => (comul z).op
    | FnSym.one => (counit z).op
    | FnSym.comul => (mul z).op
    | FnSym.counit => (one z).op
    | FnSym.antipode => (antipode z).op

/-- The underlying object of `dualSig z` is `op (ob z)`. -/
@[simp] lemma ob_dualSig (z : SigObj C) : ob (dualSig z) = op (ob z) := rfl
/-- The multiplication of `dualSig z` is `(δ_z)ᵒᵖ`. -/
@[simp] lemma mul_dualSig (z : SigObj C) : mul (dualSig z) = (comul z).op := rfl
/-- The unit of `dualSig z` is `(ε_z)ᵒᵖ`. -/
@[simp] lemma one_dualSig (z : SigObj C) : one (dualSig z) = (counit z).op := rfl
/-- The comultiplication of `dualSig z` is `(µ_z)ᵒᵖ`. -/
@[simp] lemma comul_dualSig (z : SigObj C) : comul (dualSig z) = (mul z).op := rfl
/-- The counit of `dualSig z` is `(u_z)ᵒᵖ`. -/
@[simp] lemma counit_dualSig (z : SigObj C) : counit (dualSig z) = (one z).op := rfl
/-- The antipode of `dualSig z` is `(S_z)ᵒᵖ`. -/
@[simp] lemma antipode_dualSig (z : SigObj C) : antipode (dualSig z) = (antipode z).op := rfl

/-- **The duality of the equations, semantically**: `dualSig z` satisfies the dual of the
equation `r`, in the symmetric monoidal category `Cᵒᵖ`, iff `z` satisfies `r`. -/
lemma eqnHolds_dualSig_iff (z : SigObj C) (r : EqnSym) :
    EqnHolds (dualSig z) r.swap ↔ EqnHolds z r := by
  cases r <;>
  simp only [EqnSym.swap, EqnHolds, mul_dualSig, one_dualSig, comul_dualSig, counit_dualSig,
    antipode_dualSig, ob_dualSig, ← Quiver.Hom.unop_inj.eq_iff, unop_comp, unop_whiskerLeft,
    unop_whiskerRight, unop_tensorHom, Quiver.Hom.unop_op, unop_hom_associator,
    unop_hom_leftUnitor, unop_inv_leftUnitor, unop_hom_rightUnitor, unop_inv_rightUnitor,
    unop_hom_braiding, unop_tensorμ, unop_id, unop_tensorUnit, Category.assoc] <;>
  -- the two associativity laws differ by moving `α` to the other side
  first
    | rw [Iso.eq_inv_comp, eq_comm]
    | (simp only [← Category.assoc]; rw [Iso.eq_comp_inv, eq_comm])

/-- The underlying morphism of a morphism of `M^σ` commutes with the antipodes. -/
lemma bs_antipode {z z' : SigObj C} (f : z ⟶ z') :
    antipode z ≫ bs f = bs f ≫ antipode z' :=
  congr($(f.w) FnSym.antipode)

/-- **The dual of a morphism of `M^σ`**: the morphism `(bs f)ᵒᵖ` of `Cᵒᵖ`, from the dual of the
target of `f` to the dual of its source. -/
def dualHom {z z' : SigObj C} (f : z ⟶ z') : dualSig z' ⟶ dualSig z :=
  sigHomMk (bs f).op
    (Quiver.Hom.unop_inj (by simpa using bs_comul f))
    (Quiver.Hom.unop_inj (by simpa using bs_counit f))
    (Quiver.Hom.unop_inj (by simpa using bs_mul f))
    (Quiver.Hom.unop_inj (by simpa using bs_one f))
    (Quiver.Hom.unop_inj (by simpa using (bs_antipode f).symm))

/-- The underlying morphism of `dualHom f` is `(bs f)ᵒᵖ`. -/
@[simp] lemma bs_dualHom {z z' : SigObj C} (f : z ⟶ z') : bs (dualHom f) = (bs f).op := rfl

/-- **The object of `M^σ` with a given dual**: for `w` in `M^σ` over `Cᵒᵖ`, the object
`unop (ob w)` of `C` with the five structure maps of `w` reversed and relabelled. -/
def undualSig (w : SigObj Cᵒᵖ) : SigObj C where
  obj := fun _ => unop (ob w : Cᵒᵖ)
  hom := fun f => match f with
    | FnSym.mul => (comul w : (ob w : Cᵒᵖ) ⟶ ob w ⊗ ob w).unop
    | FnSym.one => (counit w : (ob w : Cᵒᵖ) ⟶ 𝟙_ Cᵒᵖ).unop
    | FnSym.comul => (mul w : (ob w : Cᵒᵖ) ⊗ ob w ⟶ ob w).unop
    | FnSym.counit => (one w : 𝟙_ Cᵒᵖ ⟶ (ob w : Cᵒᵖ)).unop
    | FnSym.antipode => (antipode w : (ob w : Cᵒᵖ) ⟶ ob w).unop

/-- The underlying object of `undualSig w` is `unop (ob w)`. -/
@[simp] lemma ob_undualSig (w : SigObj Cᵒᵖ) : ob (undualSig w) = unop (ob w : Cᵒᵖ) := rfl
/-- The multiplication of `undualSig w` is the reversed comultiplication of `w`. -/
@[simp] lemma mul_undualSig (w : SigObj Cᵒᵖ) :
    mul (undualSig w) = (comul w : (ob w : Cᵒᵖ) ⟶ ob w ⊗ ob w).unop := rfl
/-- The unit of `undualSig w` is the reversed counit of `w`. -/
@[simp] lemma one_undualSig (w : SigObj Cᵒᵖ) :
    one (undualSig w) = (counit w : (ob w : Cᵒᵖ) ⟶ 𝟙_ Cᵒᵖ).unop := rfl
/-- The comultiplication of `undualSig w` is the reversed multiplication of `w`. -/
@[simp] lemma comul_undualSig (w : SigObj Cᵒᵖ) :
    comul (undualSig w) = (mul w : (ob w : Cᵒᵖ) ⊗ ob w ⟶ ob w).unop := rfl
/-- The counit of `undualSig w` is the reversed unit of `w`. -/
@[simp] lemma counit_undualSig (w : SigObj Cᵒᵖ) :
    counit (undualSig w) = (one w : 𝟙_ Cᵒᵖ ⟶ (ob w : Cᵒᵖ)).unop := rfl
/-- The antipode of `undualSig w` is the reversed antipode of `w`. -/
@[simp] lemma antipode_undualSig (w : SigObj Cᵒᵖ) :
    antipode (undualSig w) = (antipode w : (ob w : Cᵒᵖ) ⟶ ob w).unop := rfl

/-- `undualSig` is a left inverse of `dualSig`. -/
@[simp] lemma undualSig_dualSig (z : SigObj C) : undualSig (dualSig z) = z := by
  rcases z with @⟨pt, cell⟩
  refine sigObj_ext rfl (heq_of_eq (funext fun f => ?_))
  cases f
  all_goals rfl

/-- `undualSig` is a right inverse of `dualSig`. -/
@[simp] lemma dualSig_undualSig (w : SigObj Cᵒᵖ) : dualSig (undualSig w) = w := by
  rcases w with @⟨pt, cell⟩
  refine sigObj_ext rfl (heq_of_eq (funext fun f => ?_))
  cases f
  all_goals rfl

/-- `undualSig w` satisfies the equation `r` iff `w` satisfies its dual. -/
lemma eqnHolds_undualSig_iff (w : SigObj Cᵒᵖ) (r : EqnSym) :
    EqnHolds (undualSig w) r ↔ EqnHolds w r.swap := by
  conv_rhs => rw [← dualSig_undualSig w]
  exact (eqnHolds_dualSig_iff _ r).symm

variable (C) in
/-- **The dual of a category of bialgebras**: `(M^{theoryOn P})ᵒᵖ ⥤ M^{theoryOn (P ∘ swap)}`
for `Cᵒᵖ`, sending a bialgebra to its dual and a morphism `f` to `(bs f)ᵒᵖ`. -/
def dualThy (P : EqnSym → Prop) :
    (ThyObj C P)ᵒᵖ ⥤ ThyObj Cᵒᵖ (fun r => P r.swap) where
  obj t := ⟨dualSig t.unop.obj, (mem_thyOn_iff _ _).2 fun r hr =>
    (r.swap_swap ▸ (eqnHolds_dualSig_iff t.unop.obj r.swap).2 (thy_holds t.unop _ hr) :)⟩
  map f := ObjectProperty.homMk (dualHom f.unop.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- **The inverse of `dualThy`**: a bialgebra of `theoryOn (P ∘ swap)` over `Cᵒᵖ` is the dual
of the bialgebra `undualSig` of `theoryOn P` over `C`. -/
def undualThy (P : EqnSym → Prop) :
    ThyObj Cᵒᵖ (fun r => P r.swap) ⥤ (ThyObj C P)ᵒᵖ where
  obj w := op ⟨undualSig w.obj, (mem_thyOn_iff _ _).2 fun r hr =>
    (eqnHolds_undualSig_iff w.obj r).2 (thy_holds w _ (by simpa using hr))⟩
  map {w w'} g := (ObjectProperty.homMk (C := SigObj C) (P := _)
    (X := ⟨undualSig w'.obj, _⟩) (Y := ⟨undualSig w.obj, _⟩)
    (sigHomMk (bs g.hom).unop
      (Quiver.Hom.op_inj (by simpa using bs_comul g.hom))
      (Quiver.Hom.op_inj (by simpa using bs_counit g.hom))
      (Quiver.Hom.op_inj (by simpa using bs_mul g.hom))
      (Quiver.Hom.op_inj (by simpa using bs_one g.hom))
      (Quiver.Hom.op_inj (by simpa using (bs_antipode g.hom).symm)))).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `dualThy` lies over `op` on the underlying objects. -/
@[simp] lemma ob_dualThy_obj {P : EqnSym → Prop} (t : (ThyObj C P)ᵒᵖ) :
    ob ((dualThy C P).obj t).obj = op (ob t.unop.obj) :=
  rfl

/-- `dualThy` lies over `op` on the underlying morphisms. -/
@[simp] lemma bs_dualThy_map {P : EqnSym → Prop} {t t' : (ThyObj C P)ᵒᵖ} (f : t ⟶ t') :
    bs ((dualThy C P).map f).hom = (bs f.unop.hom).op :=
  rfl

/-- `undualThy` lies over `unop` on the underlying objects. -/
@[simp] lemma ob_undualThy_obj {P : EqnSym → Prop} (w : ThyObj Cᵒᵖ (fun r => P r.swap)) :
    ob ((undualThy C P).obj w).unop.obj = unop (ob w.obj : Cᵒᵖ) :=
  rfl

/-- The underlying morphism of `C` of a morphism built by `sigHomMk`. -/
@[simp] lemma bs_sigHomMk {z z' : SigObj C} (g : ob z ⟶ ob z') (hm he hc hu hs) :
    bs (sigHomMk g hm he hc hu hs : z ⟶ z') = g :=
  rfl

/-- `z` and `undualSig (dualSig z)` have the same underlying object and structure maps. -/
def undualDualIso (z : SigObj C) : z ≅ undualSig (dualSig z) where
  hom := sigHomMk (𝟙 (ob z)) (by simp) (by simp) (by simp) (by simp) (by simp)
  inv := sigHomMk (𝟙 (ob z)) (by simp) (by simp) (by simp) (by simp) (by simp)
  hom_inv_id := bs_injective (Category.id_comp (𝟙 (ob z)))
  inv_hom_id := bs_injective (Category.id_comp (𝟙 (ob z)))

/-- `dualSig (undualSig w)` and `w` have the same underlying object and structure maps. -/
def dualUndualIso (w : SigObj Cᵒᵖ) : dualSig (undualSig w) ≅ w where
  hom := sigHomMk (𝟙 (ob w)) (by simp) (by simp) (by simp) (by simp) (by simp)
  inv := sigHomMk (𝟙 (ob w)) (by simp) (by simp) (by simp) (by simp) (by simp)
  hom_inv_id := bs_injective (Category.id_comp (𝟙 (ob w)))
  inv_hom_id := bs_injective (Category.id_comp (𝟙 (ob w)))

variable (C) in
/-- **The duality of bialgebras**: `(M^{theoryOn P})ᵒᵖ` is equivalent to `M^{theoryOn (P ∘ swap)}`
over `Cᵒᵖ`, by reversing and relabelling the five structure maps. The unit and the counit have
identity underlying morphisms. -/
def dualThyEquiv (P : EqnSym → Prop) :
    (ThyObj C P)ᵒᵖ ≌ ThyObj Cᵒᵖ (fun r => P r.swap) :=
  CategoryTheory.Equivalence.mk (dualThy C P) (undualThy C P)
    (NatIso.ofComponents
      (fun t => (ObjectProperty.isoMk _ (undualDualIso t.unop.obj)).op.symm)
      (fun f => by
        apply Quiver.Hom.unop_inj
        apply ObjectProperty.hom_ext
        apply bs_injective
        exact (Category.id_comp (bs f.unop.hom)).trans (Category.comp_id _).symm))
    (NatIso.ofComponents
      (fun w => ObjectProperty.isoMk _ (dualUndualIso w.obj))
      (fun g => by
        apply ObjectProperty.hom_ext
        apply bs_injective
        exact (Category.comp_id (bs g.hom)).trans (Category.id_comp _).symm))

end UlmerBialgebras.Paper.SMonHopfModel
