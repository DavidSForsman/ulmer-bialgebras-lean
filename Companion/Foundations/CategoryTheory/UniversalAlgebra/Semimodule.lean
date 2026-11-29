module

public import Foundations.CategoryTheory.UniversalAlgebra.SingleSorted
public import Mathlib.Algebra.Category.ModuleCat.Semi

/-!
# The commutative algebraic theory of `R`-semimodules

For a semiring `R`, this file defines the single-sorted equational theory `semimoduleTheory R`
(over `MSLanguage.single`, with constant `0`, binary `+`, and unary scalar multiplications
`r • -` for `r : R`).

When `R` is a commutative semiring, `semimoduleTheory R` is commutative in `Type u`
(`semimoduleTheory_isCommutativeIn_type`). The equivalence
`(semimoduleTheory R).ModelCat (Type u) ≌ SemimoduleCat.{u} R` (with Mathlib's `SemimoduleCat`)
and the specializations `R = ℕ` (`AddCommMonCat`) and `R = ℤ` (`ModuleCat ℤ`, `AddCommGrpCat`)
are in `Companion.Foundations.CategoryTheory.UniversalAlgebra.SemimoduleEquiv`.

## Main definitions and results

* `UlmerBialgebras.semimoduleLang`, `UlmerBialgebras.semimoduleTheory`: the single-sorted
  language and equational theory `T_R` of `R`-semimodules.
* `UlmerBialgebras.semimoduleTheory_isCommutativeIn_type`: when `R` is a commutative semiring,
  `T_R` is commutative in `Type u` (`MSLanguage.Theory.IsCommutativeIn`).

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe s u

namespace UlmerBialgebras

open CategoryTheory Limits UlmerBialgebras.Paper UlmerBialgebras.Paper.MSLanguage

/-! ## The single-sorted language and equational theory of `R`-semimodules -/

/-- Function symbols for the single-sorted theory of `R`-semimodules: `0`, `+`, and `r • -`. -/
inductive SemimoduleOp (R : Type s) : Type s
  /-- The zero constant (arity 0). -/
  | zero
  /-- Binary addition (arity 2). -/
  | add
  /-- Scalar multiplication by `r : R` (arity 1). -/
  | smul (r : R)

/-- Arity of each operation symbol of `R`-semimodules. -/
abbrev semimoduleArity (R : Type s) : SemimoduleOp R → ℕ
  | .zero => 0
  | .add => 2
  | .smul _ => 1

/-- The single-sorted algebraic language of `R`-semimodules. -/
abbrev semimoduleLang (R : Type s) : MSLanguage.{s, s} :=
  MSLanguage.single (SemimoduleOp R) (semimoduleArity R)

namespace SemimoduleTheory

variable {R : Type s}

/-- Constant sort context of length `n` for `semimoduleLang R`. -/
abbrev ctx (n : ℕ) : Fin n → PUnit.{s + 1} := fun _ => ⟨⟩

/-- The zero term in context of length `n`. -/
def tZero {n : ℕ} : (semimoduleLang R).Term (ctx n) ⟨⟩ :=
  Term.func (L := semimoduleLang R) SemimoduleOp.zero (fun i : Fin 0 => Fin.elim0 i)

/-- The addition term `t₁ + t₂`. -/
def tAdd {n : ℕ} (t₁ t₂ : (semimoduleLang R).Term (ctx n) ⟨⟩) :
    (semimoduleLang R).Term (ctx n) ⟨⟩ :=
  Term.func (L := semimoduleLang R) SemimoduleOp.add ![t₁, t₂]

/-- The scalar multiplication term `r • t`. -/
def tSmul {n : ℕ} (r : R) (t : (semimoduleLang R).Term (ctx n) ⟨⟩) :
    (semimoduleLang R).Term (ctx n) ⟨⟩ :=
  Term.func (L := semimoduleLang R) (SemimoduleOp.smul r) ![t]

/-- The variable `xᵢ` in context of length `n`. -/
def tVar {n : ℕ} (i : Fin n) : (semimoduleLang R).Term (ctx n) ⟨⟩ :=
  Term.var i

/-- Helper to package two terms of length `n` into an equation. -/
abbrev mkEq (n : ℕ) (l r : (semimoduleLang R).Term (ctx n) ⟨⟩) :
    (semimoduleLang R).Equation :=
  ⟨n, ctx n, ⟨⟩, l, r⟩

/-- `(x + y) + z = x + (y + z)`. -/
abbrev eqAddAssoc : (semimoduleLang R).Equation :=
  mkEq 3 (tAdd (tAdd (tVar 0) (tVar 1)) (tVar 2)) (tAdd (tVar 0) (tAdd (tVar 1) (tVar 2)))

/-- `0 + x = x`. -/
abbrev eqZeroAdd : (semimoduleLang R).Equation :=
  mkEq 1 (tAdd tZero (tVar 0)) (tVar 0)

/-- `x + y = y + x`. -/
abbrev eqAddComm : (semimoduleLang R).Equation :=
  mkEq 2 (tAdd (tVar 0) (tVar 1)) (tAdd (tVar 1) (tVar 0))

variable [Semiring R]

/-- `1 • x = x`. -/
abbrev eqOneSmul : (semimoduleLang R).Equation :=
  mkEq 1 (tSmul (1 : R) (tVar 0)) (tVar 0)

/-- `(r * s) • x = r • (s • x)`. -/
abbrev eqMulSmul (r s : R) : (semimoduleLang R).Equation :=
  mkEq 1 (tSmul (r * s) (tVar 0)) (tSmul r (tSmul s (tVar 0)))

/-- `r • 0 = 0`. -/
abbrev eqSmulZero (r : R) : (semimoduleLang R).Equation :=
  mkEq 0 (tSmul r tZero) tZero

/-- `r • (x + y) = r • x + r • y`. -/
abbrev eqSmulAdd (r : R) : (semimoduleLang R).Equation :=
  mkEq 2 (tSmul r (tAdd (tVar 0) (tVar 1))) (tAdd (tSmul r (tVar 0)) (tSmul r (tVar 1)))

/-- `(r + s) • x = r • x + s • x`. -/
abbrev eqAddSmul (r s : R) : (semimoduleLang R).Equation :=
  mkEq 1 (tSmul (r + s) (tVar 0)) (tAdd (tSmul r (tVar 0)) (tSmul s (tVar 0)))

/-- `0 • x = 0`. -/
abbrev eqZeroSmul : (semimoduleLang R).Equation :=
  mkEq 1 (tSmul (0 : R) (tVar 0)) tZero

end SemimoduleTheory

/-- The equational theory `T_R` of `R`-semimodules, for a semiring `R`. -/
def semimoduleTheory (R : Type s) [Semiring R] : (semimoduleLang R).Theory :=
  {SemimoduleTheory.eqAddAssoc, SemimoduleTheory.eqZeroAdd, SemimoduleTheory.eqAddComm,
    SemimoduleTheory.eqOneSmul, SemimoduleTheory.eqZeroSmul} ∪
    Set.range (SemimoduleTheory.eqSmulZero (R := R)) ∪
    Set.range (SemimoduleTheory.eqSmulAdd (R := R)) ∪
    {φ | ∃ r s : R, φ = SemimoduleTheory.eqMulSmul r s} ∪
    {φ | ∃ r s : R, φ = SemimoduleTheory.eqAddSmul r s}

/-! ## Extracting the `R`-semimodule structure from a `Type u`-model -/

section TypeProductHelpers

/-- Pack a tuple `Fin n → X` into the categorical product `∏ᶜ fun _ : Fin n => X` in `Type u`. -/
noncomputable def packFin {n : ℕ} {X : Type u} (v : Fin n → X) :
    (∏ᶜ fun _ : Fin n => X : Type u) :=
  (Types.productIso (fun _ : Fin n => X)).inv v

/-- Projecting the `i`-th coordinate of `packFin v` recovers `v i`. -/
@[simp] lemma pi_π_packFin {n : ℕ} {X : Type u} (v : Fin n → X) (i : Fin n) :
    Pi.π (fun _ : Fin n => X) i (packFin v) = v i :=
  ConcreteCategory.congr_hom (Types.productIso_inv_comp_π (fun _ : Fin n => X) i) v

/-- Packing the projections of an element of a finite product in `Type u` recovers it. -/
lemma packFin_pi_π {n : ℕ} {X : Type u} (p : (∏ᶜ fun _ : Fin n => X : Type u)) :
    packFin (fun i => Pi.π (fun _ : Fin n => X) i p) = p := by
  have h : (Types.productIso (fun _ : Fin n => X)).hom p =
      fun i => Pi.π (fun _ : Fin n => X) i p := by
    funext i
    exact ConcreteCategory.congr_hom (Types.productIso_hom_comp_eval (fun _ : Fin n => X) i) p
  rw [packFin, ← h]
  exact ConcreteCategory.congr_hom (Types.productIso (fun _ : Fin n => X)).hom_inv_id p

/-- Evaluating `Pi.lift f` at `y` packs the values `f i y`. -/
lemma pi_lift_apply {n : ℕ} {Y X : Type u} (f : ∀ _ : Fin n, Y ⟶ X) (y : Y) :
    Pi.lift f y = packFin (fun i => f i y) := by
  have h : ∀ i, Pi.π (fun _ : Fin n => X) i (Pi.lift f y) =
      Pi.π (fun _ : Fin n => X) i (packFin (fun i => f i y)) := by
    intro i
    rw [pi_π_packFin]
    exact ConcreteCategory.congr_hom (limit.lift_π (Fan.mk Y f) ⟨i⟩) y
  rw [← packFin_pi_π (Pi.lift f y), ← packFin_pi_π (packFin (fun i => f i y))]
  congr 1
  exact funext h

/-- Evaluating `Limits.Pi.map (fun _ => g)` on `packFin v` applies `g` coordinatewise. -/
lemma pi_map_packFin {n : ℕ} {X Y : Type u} (g : X ⟶ Y) (v : Fin n → X) :
    Limits.Pi.map (fun _ : Fin n => g) (packFin v) = packFin (fun i => g (v i)) := by
  have h : ∀ i, Pi.π (fun _ : Fin n => Y) i (Limits.Pi.map (fun _ : Fin n => g) (packFin v)) =
      Pi.π (fun _ : Fin n => Y) i (packFin (fun i => g (v i))) := by
    intro i
    rw [pi_π_packFin]
    have hπ := ConcreteCategory.congr_hom (Limits.Pi.map_π (fun _ : Fin n => g) i) (packFin v)
    simp only [types_comp_apply, pi_π_packFin] at hπ
    exact hπ
  rw [← packFin_pi_π (Limits.Pi.map (fun _ : Fin n => g) (packFin v)),
    ← packFin_pi_π (packFin (fun i => g (v i)))]
  congr 1
  exact funext h

/-- The zero element of a `semimoduleLang R`-structure in `Type u`. -/
noncomputable def strZero (R : Type s) (M : PUnit.{s + 1} → Type u)
    [(semimoduleLang R).Structure M] : M ⟨⟩ :=
  funMap (L := semimoduleLang R) (M := M) SemimoduleOp.zero (packFin (X := M ⟨⟩) Fin.elim0)

/-- The addition operation of a `semimoduleLang R`-structure in `Type u`. -/
noncomputable def strAdd (R : Type s) (M : PUnit.{s + 1} → Type u)
    [(semimoduleLang R).Structure M] (x y : M ⟨⟩) : M ⟨⟩ :=
  funMap (L := semimoduleLang R) (M := M) SemimoduleOp.add (packFin ![x, y])

/-- The scalar multiplication of a `semimoduleLang R`-structure in `Type u`. -/
noncomputable def strSmul (R : Type s) (M : PUnit.{s + 1} → Type u)
    [(semimoduleLang R).Structure M] (r : R) (x : M ⟨⟩) : M ⟨⟩ :=
  funMap (L := semimoduleLang R) (M := M) (SemimoduleOp.smul r) (packFin ![x])

section RealizeEval

variable (R : Type s) (M : PUnit.{s + 1} → Type u) [(semimoduleLang R).Structure M]

/-- Realization of a variable term `tVar i` on `packFin v` is `v i`. -/
lemma realize_tVar {n : ℕ} (i : Fin n) (v : Fin n → M ⟨⟩) :
    (SemimoduleTheory.tVar (R := R) i).realize M (packFin v) = v i :=
  pi_π_packFin v i

/-- Realization of `tZero` on `packFin v` is `strZero R M`. -/
lemma realize_tZero {n : ℕ} (v : Fin n → M ⟨⟩) :
    (SemimoduleTheory.tZero (R := R)).realize M (packFin v) = strZero R M := by
  rw [SemimoduleTheory.tZero, Term.realize_func, types_comp_apply, strZero]
  congr 1
  refine (pi_lift_apply (fun i : Fin 0 => (Fin.elim0 i :
    (semimoduleLang R).Term (SemimoduleTheory.ctx n) ⟨⟩).realize M) (packFin v)).trans ?_
  congr 1
  exact funext fun i => Fin.elim0 i

/-- Realization of `tAdd t₁ t₂` on `packFin v` applies `strAdd R M`. -/
lemma realize_tAdd {n : ℕ} (t₁ t₂ : (semimoduleLang R).Term (SemimoduleTheory.ctx n) ⟨⟩)
    (v : Fin n → M ⟨⟩) :
    (SemimoduleTheory.tAdd t₁ t₂).realize M (packFin v) =
      strAdd R M (t₁.realize M (packFin v)) (t₂.realize M (packFin v)) := by
  rw [SemimoduleTheory.tAdd, Term.realize_func, types_comp_apply, strAdd]
  congr 1
  refine (pi_lift_apply (fun i : Fin 2 => (![t₁, t₂] i).realize M) (packFin v)).trans ?_
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Realization of `tSmul r t` on `packFin v` applies `strSmul R M r`. -/
lemma realize_tSmul {n : ℕ} (r : R) (t : (semimoduleLang R).Term (SemimoduleTheory.ctx n) ⟨⟩)
    (v : Fin n → M ⟨⟩) :
    (SemimoduleTheory.tSmul r t).realize M (packFin v) =
      strSmul R M r (t.realize M (packFin v)) := by
  rw [SemimoduleTheory.tSmul, Term.realize_func, types_comp_apply, strSmul]
  congr 1
  refine (pi_lift_apply (fun i : Fin 1 => (![t] i).realize M) (packFin v)).trans ?_
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl

end RealizeEval

end TypeProductHelpers

section TypeModels

variable {R : Type s} [Semiring R]

/-- `eqAddAssoc` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqAddAssoc : SemimoduleTheory.eqAddAssoc ∈ semimoduleTheory R := by
  simp [semimoduleTheory]

/-- `eqZeroAdd` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqZeroAdd : SemimoduleTheory.eqZeroAdd ∈ semimoduleTheory R := by
  simp [semimoduleTheory]

/-- `eqAddComm` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqAddComm : SemimoduleTheory.eqAddComm ∈ semimoduleTheory R := by
  simp [semimoduleTheory]

/-- `eqOneSmul` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqOneSmul : SemimoduleTheory.eqOneSmul ∈ semimoduleTheory R := by
  simp [semimoduleTheory]

/-- `eqZeroSmul` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqZeroSmul : SemimoduleTheory.eqZeroSmul ∈ semimoduleTheory R := by
  simp [semimoduleTheory]

/-- `eqSmulZero r` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqSmulZero (r : R) : SemimoduleTheory.eqSmulZero r ∈ semimoduleTheory R := by
  simp [semimoduleTheory]

/-- `eqSmulAdd r` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqSmulAdd (r : R) : SemimoduleTheory.eqSmulAdd r ∈ semimoduleTheory R :=
  Or.inl (Or.inl (Or.inr ⟨r, rfl⟩))

/-- `eqMulSmul r s` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqMulSmul (r s : R) : SemimoduleTheory.eqMulSmul r s ∈ semimoduleTheory R :=
  Or.inl (Or.inr ⟨r, s, rfl⟩)

/-- `eqAddSmul r s` is an axiom of `semimoduleTheory R`. -/
lemma mem_eqAddSmul (r s : R) : SemimoduleTheory.eqAddSmul r s ∈ semimoduleTheory R :=
  Or.inr ⟨r, s, rfl⟩

/-- Addition in a `Type u`-model of `T_R` is associative. -/
lemma model_add_assoc (m : (semimoduleTheory R).ModelCat (Type u))
    (x y z : m.Carrier ⟨⟩) :
    strAdd R m.Carrier (strAdd R m.Carrier x y) z =
      strAdd R m.Carrier x (strAdd R m.Carrier y z) := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqAddAssoc (R := R))) (packFin ![x, y, z])
  simpa only [SemimoduleTheory.eqAddAssoc, SemimoduleTheory.mkEq,
    realize_tAdd, realize_tVar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

/-- `strZero` is a left identity for `strAdd` in a `Type u`-model of `T_R`. -/
lemma model_zero_add (m : (semimoduleTheory R).ModelCat (Type u)) (x : m.Carrier ⟨⟩) :
    strAdd R m.Carrier (strZero R m.Carrier) x = x := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqZeroAdd (R := R))) (packFin ![x])
  simpa only [SemimoduleTheory.eqZeroAdd, SemimoduleTheory.mkEq,
    realize_tAdd, realize_tZero, realize_tVar, Matrix.cons_val_zero] using h

/-- Addition in a `Type u`-model of `T_R` is commutative. -/
lemma model_add_comm (m : (semimoduleTheory R).ModelCat (Type u)) (x y : m.Carrier ⟨⟩) :
    strAdd R m.Carrier x y = strAdd R m.Carrier y x := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqAddComm (R := R))) (packFin ![x, y])
  simpa only [SemimoduleTheory.eqAddComm, SemimoduleTheory.mkEq,
    realize_tAdd, realize_tVar, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Extract the `AddCommMonoid` structure on `m.Carrier ⟨⟩` from a model of `T_R` in `Type u`. -/
@[instance_reducible]
noncomputable def modelAddCommMonoid (m : (semimoduleTheory R).ModelCat (Type u)) :
    AddCommMonoid (m.Carrier ⟨⟩) :=
  letI : Zero (m.Carrier ⟨⟩) := ⟨strZero R m.Carrier⟩
  letI : Add (m.Carrier ⟨⟩) := ⟨strAdd R m.Carrier⟩
  { add := strAdd R m.Carrier
    zero := strZero R m.Carrier
    add_assoc := model_add_assoc m
    zero_add := model_zero_add m
    add_zero := fun x => (model_add_comm m x _).trans (model_zero_add m x)
    add_comm := model_add_comm m
    nsmul := nsmulRec }

/-- `1 • x = x` in a `Type u`-model of `T_R`. -/
lemma model_one_smul (m : (semimoduleTheory R).ModelCat (Type u)) (x : m.Carrier ⟨⟩) :
    strSmul R m.Carrier (1 : R) x = x := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqOneSmul (R := R))) (packFin ![x])
  simpa only [SemimoduleTheory.eqOneSmul, SemimoduleTheory.mkEq,
    realize_tSmul, realize_tVar, Matrix.cons_val_zero] using h

/-- `(r * s) • x = r • (s • x)` in a `Type u`-model of `T_R`. -/
lemma model_mul_smul (m : (semimoduleTheory R).ModelCat (Type u))
    (r s : R) (x : m.Carrier ⟨⟩) :
    strSmul R m.Carrier (r * s) x = strSmul R m.Carrier r (strSmul R m.Carrier s x) := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqMulSmul r s)) (packFin ![x])
  simpa only [SemimoduleTheory.eqMulSmul, SemimoduleTheory.mkEq,
    realize_tSmul, realize_tVar, Matrix.cons_val_zero] using h

/-- `r • 0 = 0` in a `Type u`-model of `T_R`. -/
lemma model_smul_zero (m : (semimoduleTheory R).ModelCat (Type u)) (r : R) :
    strSmul R m.Carrier r (strZero R m.Carrier) = strZero R m.Carrier := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqSmulZero r)) (packFin (X := m.Carrier ⟨⟩) Fin.elim0)
  simpa only [SemimoduleTheory.eqSmulZero, SemimoduleTheory.mkEq,
    realize_tSmul, realize_tZero] using h

/-- `r • (x + y) = r • x + r • y` in a `Type u`-model of `T_R`. -/
lemma model_smul_add (m : (semimoduleTheory R).ModelCat (Type u))
    (r : R) (x y : m.Carrier ⟨⟩) :
    strSmul R m.Carrier r (strAdd R m.Carrier x y) =
      strAdd R m.Carrier (strSmul R m.Carrier r x) (strSmul R m.Carrier r y) := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqSmulAdd r)) (packFin ![x, y])
  simpa only [SemimoduleTheory.eqSmulAdd, SemimoduleTheory.mkEq,
    realize_tSmul, realize_tAdd, realize_tVar, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

/-- `(r + s) • x = r • x + s • x` in a `Type u`-model of `T_R`. -/
lemma model_add_smul (m : (semimoduleTheory R).ModelCat (Type u))
    (r s : R) (x : m.Carrier ⟨⟩) :
    strSmul R m.Carrier (r + s) x =
      strAdd R m.Carrier (strSmul R m.Carrier r x) (strSmul R m.Carrier s x) := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqAddSmul r s)) (packFin ![x])
  simpa only [SemimoduleTheory.eqAddSmul, SemimoduleTheory.mkEq,
    realize_tSmul, realize_tAdd, realize_tVar, Matrix.cons_val_zero] using h

/-- `0 • x = 0` in a `Type u`-model of `T_R`. -/
lemma model_zero_smul (m : (semimoduleTheory R).ModelCat (Type u)) (x : m.Carrier ⟨⟩) :
    strSmul R m.Carrier (0 : R) x = strZero R m.Carrier := by
  have h := ConcreteCategory.congr_hom
    (m.is_model.realize_of_mem _ (mem_eqZeroSmul (R := R))) (packFin ![x])
  simpa only [SemimoduleTheory.eqZeroSmul, SemimoduleTheory.mkEq,
    realize_tSmul, realize_tZero, realize_tVar, Matrix.cons_val_zero] using h

/-- Extract the `Module R` structure on `m.Carrier ⟨⟩` from a model of `T_R` in `Type u`. -/
@[instance_reducible]
noncomputable def modelModule (m : (semimoduleTheory R).ModelCat (Type u)) :
    @Module R (m.Carrier ⟨⟩) _ (modelAddCommMonoid m) :=
  letI : AddCommMonoid (m.Carrier ⟨⟩) := modelAddCommMonoid m
  { smul := strSmul R m.Carrier
    one_smul := model_one_smul m
    mul_smul := model_mul_smul m
    smul_zero := model_smul_zero m
    smul_add := model_smul_add m
    add_smul := model_add_smul m
    zero_smul := model_zero_smul m }

/-! ## Commutativity of `T_R` in `Type u` when `R` is commutative -/

/-- **When `R` is a commutative semiring, the theory `T_R` of `R`-semimodules is commutative in
`Type u`** (`MSLanguage.Theory.IsCommutativeIn`). -/
theorem semimoduleTheory_isCommutativeIn_type {R : Type s} [CommSemiring R] :
    (semimoduleTheory R).IsCommutativeIn (Type u) := by
  intro m f g Y x
  let _ : AddCommMonoid (m.Carrier ⟨⟩) := modelAddCommMonoid m
  let _ : Module R (m.Carrier ⟨⟩) := modelModule m
  have hzero : ∀ v : Fin 0 → m.Carrier ⟨⟩,
      funMap (L := semimoduleLang R) (M := m.Carrier) SemimoduleOp.zero (packFin v) =
        (0 : m.Carrier ⟨⟩) := by
    intro v
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hv]
    rfl
  have hadd : ∀ v : Fin 2 → m.Carrier ⟨⟩,
      funMap (L := semimoduleLang R) (M := m.Carrier) SemimoduleOp.add (packFin v) =
        v 0 + v 1 := by
    intro v
    have hv : v = ![v 0, v 1] := funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hv]
    rfl
  have hsmul : ∀ (r : R) (v : Fin 1 → m.Carrier ⟨⟩),
      funMap (L := semimoduleLang R) (M := m.Carrier) (SemimoduleOp.smul r) (packFin v) =
        r • v 0 := by
    intro r v
    have hv : v = ![v 0] := funext fun i => match i with | ⟨0, _⟩ => rfl
    rw [hv]
    rfl
  -- Check all 9 pairs `(f, g)` of operations in `SemimoduleOp R`.
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  simp only [types_comp_apply, pi_lift_apply]
  cases f <;> cases g
  · rw [hzero, hzero]
  · simp only [hadd, hzero, zero_add]
  · simp only [hsmul, hzero, smul_zero]
  · simp only [hadd, hzero, zero_add]
  · simp only [hadd]
    exact add_add_add_comm (x 0 0 y) (x 1 0 y) (x 0 1 y) (x 1 1 y)
  · simp only [hsmul, hadd, smul_add]
  · simp only [hsmul, hzero, smul_zero]
  · simp only [hsmul, hadd, smul_add]
  · rename_i r₁ r₂
    simp only [hsmul, ← mul_smul, mul_comm r₁ r₂]

end TypeModels

end UlmerBialgebras
