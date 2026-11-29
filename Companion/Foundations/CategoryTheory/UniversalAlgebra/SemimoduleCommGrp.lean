module

public import Companion.Foundations.CategoryTheory.UniversalAlgebra.Semimodule
public import Companion.Foundations.CategoryTheory.UniversalAlgebra.Tensor
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.Tactic.FinCases

/-!
# Models of `ℕ`- and `ℤ`-semimodules in a cartesian category

Let `C` be a cartesian monoidal category with a braiding. A model of the theory
`semimoduleTheory R` of `R`-semimodules in `C` has a zero `𝟙_ C ⟶ M` and an addition
`M ⊗ M ⟶ M`, which make `M` a commutative monoid object (`modelToCommMon`). For `R = ℕ` the
scalar multiplications are forced, `n • a = a ^ n` in the monoid `Y ⟶ M` of generalized elements,
and a commutative monoid object is a model with `n • a := a ^ n`. For `R = ℤ`, `(-1) • -` is an
inverse, and a commutative group object is a model with `n • a := a ^ n` (`zpow`). This gives
equivalences, compatible with the forgetful functors to `C`:

* `(semimoduleTheory ℕ).ModelCat C ≌ CommMon C`,
* `(semimoduleTheory ℤ).ModelCat C ≌ CommGrp C`.

The braiding of a cartesian monoidal category is unique (`Subsingleton (BraidedCategory C)`), so
the statements hold for any braiding.

All identities are checked on generalized elements `Y ⟶ M`: `opZero`, `opAdd` and `opSmul` are
the operations of a structure applied to generalized elements, and the equations of the theory
hold for them (`model_opAdd_assoc`, …).

## Main results

* `UlmerBialgebras.modelToCommMon`: models of `semimoduleTheory R` to commutative monoid objects.
* `UlmerBialgebras.natSemimoduleModelEquivCommMon`:
  `(semimoduleTheory ℕ).ModelCat C ≌ CommMon C`, with `natSemimoduleModelEquivCommMonForgetIso`.
* `UlmerBialgebras.intSemimoduleModelEquivCommGrp`:
  `(semimoduleTheory ℤ).ModelCat C ≌ CommGrp C`, with `intSemimoduleModelEquivCommGrpForgetIso`.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v u

namespace UlmerBialgebras

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  UlmerBialgebras.Paper UlmerBialgebras.Paper.MSLanguage

open scoped MonObj

/-! ## Operations on generalized elements -/

section Ops

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] (R : Type) (M : PUnit.{1} → C)
  [S : (semimoduleLang R).Structure M]

/-- The zero of a `semimoduleLang R`-structure as a generalized element `Y ⟶ M ⟨⟩`. -/
noncomputable def opZero (Y : C) : Y ⟶ M ⟨⟩ :=
  Pi.lift (f := fun _ : Fin 0 => M ⟨⟩) (fun i => Fin.elim0 i) ≫
    funMap (L := semimoduleLang R) (M := M) SemimoduleOp.zero

/-- The sum of two generalized elements `Y ⟶ M ⟨⟩` of a `semimoduleLang R`-structure. -/
noncomputable def opAdd {Y : C} (a b : Y ⟶ M ⟨⟩) : Y ⟶ M ⟨⟩ :=
  Pi.lift (f := fun _ : Fin 2 => M ⟨⟩) ![a, b] ≫
    funMap (L := semimoduleLang R) (M := M) SemimoduleOp.add

/-- The scalar multiple `r • a` of a generalized element `a : Y ⟶ M ⟨⟩`. -/
noncomputable def opSmul (r : R) {Y : C} (a : Y ⟶ M ⟨⟩) : Y ⟶ M ⟨⟩ :=
  Pi.lift (f := fun _ : Fin 1 => M ⟨⟩) ![a] ≫
    funMap (L := semimoduleLang R) (M := M) (SemimoduleOp.smul r)

variable {R M}

/-- Precomposing the zero with `g` gives the zero. -/
lemma comp_opZero {Y Y' : C} (g : Y' ⟶ Y) : g ≫ opZero R M Y = opZero R M Y' := by
  rw [opZero, opZero, ← Category.assoc]
  exact Pi.hom_ext _ _ (fun i => Fin.elim0 i) =≫ _

/-- Precomposing a sum with `g` gives the sum of the precomposites. -/
lemma comp_opAdd {Y Y' : C} (g : Y' ⟶ Y) (a b : Y ⟶ M ⟨⟩) :
    g ≫ opAdd R M a b = opAdd R M (g ≫ a) (g ≫ b) := by
  rw [opAdd, opAdd, ← Category.assoc]
  refine (Pi.hom_ext _ _ fun i => ?_) =≫ _
  fin_cases i <;> simp

/-- Precomposing a scalar multiple with `g` gives the scalar multiple of the precomposite. -/
lemma comp_opSmul (r : R) {Y Y' : C} (g : Y' ⟶ Y) (a : Y ⟶ M ⟨⟩) :
    g ≫ opSmul R M r a = opSmul R M r (g ≫ a) := by
  rw [opSmul, opSmul, ← Category.assoc]
  refine (Pi.hom_ext _ _ fun i => ?_) =≫ _
  fin_cases i
  simp

/-- The variable `xᵢ` realizes on a tuple `v` of generalized elements as `v i`. -/
lemma lift_realize_tVar {Y : C} {n : ℕ} (v : Fin n → (Y ⟶ M ⟨⟩)) (i : Fin n) :
    Pi.lift v ≫ (SemimoduleTheory.tVar (R := R) i).realize M = v i :=
  Pi.lift_comp_π v i

/-- The zero term realizes on a tuple of generalized elements as `opZero`. -/
lemma lift_realize_tZero {Y : C} {n : ℕ} (v : Fin n → (Y ⟶ M ⟨⟩)) :
    Pi.lift v ≫ (SemimoduleTheory.tZero (R := R) (n := n)).realize M = opZero R M Y := by
  rw [SemimoduleTheory.tZero, Term.realize_func, ← Category.assoc, opZero]
  exact Pi.hom_ext _ _ (fun i => Fin.elim0 i) =≫ _

/-- The term `t₁ + t₂` realizes on a tuple of generalized elements as the `opAdd` of the
realizations. -/
lemma lift_realize_tAdd {Y : C} {n : ℕ}
    (t₁ t₂ : (semimoduleLang R).Term (SemimoduleTheory.ctx n) ⟨⟩) (v : Fin n → (Y ⟶ M ⟨⟩)) :
    Pi.lift v ≫ (SemimoduleTheory.tAdd t₁ t₂).realize M =
      opAdd R M (Pi.lift v ≫ t₁.realize M) (Pi.lift v ≫ t₂.realize M) := by
  rw [SemimoduleTheory.tAdd, Term.realize_func, ← Category.assoc, opAdd]
  refine (Pi.hom_ext _ _ fun i => ?_) =≫ _
  fin_cases i <;> simp

/-- The term `r • t` realizes on a tuple of generalized elements as the `opSmul` of the
realization. -/
lemma lift_realize_tSmul {Y : C} {n : ℕ} (r : R)
    (t : (semimoduleLang R).Term (SemimoduleTheory.ctx n) ⟨⟩) (v : Fin n → (Y ⟶ M ⟨⟩)) :
    Pi.lift v ≫ (SemimoduleTheory.tSmul r t).realize M =
      opSmul R M r (Pi.lift v ≫ t.realize M) := by
  rw [SemimoduleTheory.tSmul, Term.realize_func, ← Category.assoc, opSmul]
  refine (Pi.hom_ext _ _ fun i => ?_) =≫ _
  fin_cases i
  simp

/-- Two terms have the same realization if they agree on the tuple of product projections. -/
lemma realize_eq_of_lift {n : ℕ} {t₁ t₂ : (semimoduleLang R).Term (SemimoduleTheory.ctx n) ⟨⟩}
    (h : Pi.lift (fun i => Pi.π (fun _ : Fin n => M ⟨⟩) i) ≫ t₁.realize M =
      Pi.lift (fun i => Pi.π (fun _ : Fin n => M ⟨⟩) i) ≫ t₂.realize M) :
    t₁.realize M = t₂.realize M := by
  rwa [Pi.lift_π, Category.id_comp, Category.id_comp] at h

/-- The zero operation is the zero on the generalized element given by the empty product. -/
lemma funMap_zero_eq :
    funMap (L := semimoduleLang R) (M := M) SemimoduleOp.zero =
      opZero R M (∏ᶜ fun _ : Fin 0 => M ⟨⟩) := by
  rw [opZero, (Pi.hom_ext _ (𝟙 _) fun i => Fin.elim0 i : Pi.lift _ = 𝟙 _), Category.id_comp]

/-- The addition operation is the sum of the two product projections. -/
lemma funMap_add_eq :
    funMap (L := semimoduleLang R) (M := M) SemimoduleOp.add =
      opAdd R M (Pi.π (fun _ : Fin 2 => M ⟨⟩) 0) (Pi.π (fun _ : Fin 2 => M ⟨⟩) 1) := by
  have h : Pi.lift (f := fun _ : Fin 2 => M ⟨⟩)
      ![Pi.π (fun _ : Fin 2 => M ⟨⟩) 0, Pi.π (fun _ : Fin 2 => M ⟨⟩) 1] = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp
  rw [opAdd, h, Category.id_comp]

/-- The scalar multiplication by `r` is the scalar multiple of the product projection. -/
lemma funMap_smul_eq (r : R) :
    funMap (L := semimoduleLang R) (M := M) (SemimoduleOp.smul r) =
      opSmul R M r (Pi.π (fun _ : Fin 1 => M ⟨⟩) 0) := by
  have h : Pi.lift (f := fun _ : Fin 1 => M ⟨⟩) ![Pi.π (fun _ : Fin 1 => M ⟨⟩) 0] = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i
    simp
  rw [opSmul, h, Category.id_comp]

end Ops

/-! ## Model homomorphisms on generalized elements -/

section Homs

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {R : Type} [Semiring R]
  {m n : (semimoduleTheory R).ModelCat C}

/-- A model homomorphism sends the zero to the zero. -/
lemma opZero_comp_toFun (h : m ⟶ n) (Y : C) :
    opZero R m.Carrier Y ≫ h.toFun ⟨⟩ = opZero R n.Carrier Y := by
  refine (lift_funMap_comp_toFun (T := semimoduleTheory R) SemimoduleOp.zero _ h).trans ?_
  exact Pi.hom_ext _ _ (fun i => Fin.elim0 i) =≫ _

/-- A model homomorphism preserves sums of generalized elements. -/
lemma opAdd_comp_toFun (h : m ⟶ n) {Y : C} (a b : Y ⟶ m.Carrier ⟨⟩) :
    opAdd R m.Carrier a b ≫ h.toFun ⟨⟩ = opAdd R n.Carrier (a ≫ h.toFun ⟨⟩) (b ≫ h.toFun ⟨⟩) := by
  refine (lift_funMap_comp_toFun (T := semimoduleTheory R) SemimoduleOp.add _ h).trans ?_
  refine (Pi.hom_ext _ _ fun i => ?_) =≫ _
  fin_cases i <;> simp

end Homs

/-! ## The equations of the theory on generalized elements -/

section ModelEquations

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {R : Type} [Semiring R]
  (m : (semimoduleTheory R).ModelCat C) {Y : C}

/-- An equation of the theory, precomposed with a tuple of generalized elements. -/
lemma model_lift_realize {φ : (semimoduleLang R).Equation} (hφ : φ ∈ semimoduleTheory R)
    (v : Fin φ.ctxLen → (Y ⟶ m.Carrier ⟨⟩)) :
    Pi.lift v ≫ φ.lhs.realize m.Carrier = Pi.lift v ≫ φ.rhs.realize m.Carrier :=
  Pi.lift v ≫= m.is_model.realize_of_mem φ hφ

/-- Addition of generalized elements of a model is associative. -/
lemma model_opAdd_assoc (a b c : Y ⟶ m.Carrier ⟨⟩) :
    opAdd R m.Carrier (opAdd R m.Carrier a b) c = opAdd R m.Carrier a (opAdd R m.Carrier b c) := by
  simpa only [SemimoduleTheory.eqAddAssoc, SemimoduleTheory.mkEq, lift_realize_tAdd,
    lift_realize_tVar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using model_lift_realize m mem_eqAddAssoc ![a, b, c]

/-- The zero of a model is a left identity for addition of generalized elements. -/
lemma model_opZero_add (a : Y ⟶ m.Carrier ⟨⟩) : opAdd R m.Carrier (opZero R m.Carrier Y) a = a := by
  simpa only [SemimoduleTheory.eqZeroAdd, SemimoduleTheory.mkEq, lift_realize_tAdd,
    lift_realize_tZero, lift_realize_tVar, Matrix.cons_val_zero] using
    model_lift_realize m mem_eqZeroAdd ![a]

/-- Addition of generalized elements of a model is commutative. -/
lemma model_opAdd_comm (a b : Y ⟶ m.Carrier ⟨⟩) :
    opAdd R m.Carrier a b = opAdd R m.Carrier b a := by
  simpa only [SemimoduleTheory.eqAddComm, SemimoduleTheory.mkEq, lift_realize_tAdd,
    lift_realize_tVar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
    model_lift_realize m mem_eqAddComm ![a, b]

/-- `1 • a = a` for generalized elements of a model. -/
lemma model_opSmul_one (a : Y ⟶ m.Carrier ⟨⟩) : opSmul R m.Carrier 1 a = a := by
  simpa only [SemimoduleTheory.eqOneSmul, SemimoduleTheory.mkEq, lift_realize_tSmul,
    lift_realize_tVar, Matrix.cons_val_zero] using model_lift_realize m mem_eqOneSmul ![a]

/-- `0 • a = 0` for generalized elements of a model. -/
lemma model_zero_opSmul (a : Y ⟶ m.Carrier ⟨⟩) : opSmul R m.Carrier 0 a = opZero R m.Carrier Y := by
  simpa only [SemimoduleTheory.eqZeroSmul, SemimoduleTheory.mkEq, lift_realize_tSmul,
    lift_realize_tZero, lift_realize_tVar, Matrix.cons_val_zero] using
    model_lift_realize m mem_eqZeroSmul ![a]

/-- `(r + s) • a = r • a + s • a` for generalized elements of a model. -/
lemma model_add_opSmul (r s : R) (a : Y ⟶ m.Carrier ⟨⟩) :
    opSmul R m.Carrier (r + s) a =
      opAdd R m.Carrier (opSmul R m.Carrier r a) (opSmul R m.Carrier s a) := by
  simpa only [SemimoduleTheory.eqAddSmul, SemimoduleTheory.mkEq, lift_realize_tSmul,
    lift_realize_tAdd, lift_realize_tVar, Matrix.cons_val_zero] using
    model_lift_realize m (mem_eqAddSmul r s) ![a]

/-- `(r * s) • a = r • (s • a)` for generalized elements of a model. -/
lemma model_mul_opSmul (r s : R) (a : Y ⟶ m.Carrier ⟨⟩) :
    opSmul R m.Carrier (r * s) a = opSmul R m.Carrier r (opSmul R m.Carrier s a) := by
  simpa only [SemimoduleTheory.eqMulSmul, SemimoduleTheory.mkEq, lift_realize_tSmul,
    lift_realize_tVar, Matrix.cons_val_zero] using model_lift_realize m (mem_eqMulSmul r s) ![a]

end ModelEquations

/-! ## From models to commutative monoid objects -/

section ToCommMon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {R : Type} [Semiring R]
  (m : (semimoduleTheory R).ModelCat C)

/-- The zero of a model is a left unit for its addition `M ⊗ M ⟶ M`. -/
lemma model_one_mul :
    opZero R m.Carrier (𝟙_ C) ▷ m.Carrier ⟨⟩ ≫ opAdd R m.Carrier (fst _ _) (snd _ _) =
      (λ_ _).hom := by
  rw [comp_opAdd, whiskerRight_fst, whiskerRight_snd, comp_opZero, model_opZero_add,
    leftUnitor_hom]

/-- The zero of a model is a right unit for its addition `M ⊗ M ⟶ M`. -/
lemma model_mul_one :
    m.Carrier ⟨⟩ ◁ opZero R m.Carrier (𝟙_ C) ≫ opAdd R m.Carrier (fst _ _) (snd _ _) =
      (ρ_ _).hom := by
  rw [comp_opAdd, whiskerLeft_fst, whiskerLeft_snd, comp_opZero, model_opAdd_comm,
    model_opZero_add, rightUnitor_hom]

/-- The addition `M ⊗ M ⟶ M` of a model is associative. -/
lemma model_mul_assoc :
    opAdd R m.Carrier (fst _ _) (snd _ _) ▷ m.Carrier ⟨⟩ ≫ opAdd R m.Carrier (fst _ _) (snd _ _) =
      (α_ _ _ _).hom ≫ m.Carrier ⟨⟩ ◁ opAdd R m.Carrier (fst _ _) (snd _ _) ≫
        opAdd R m.Carrier (fst _ _) (snd _ _) := by
  simp only [comp_opAdd, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst, whiskerLeft_snd,
    associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd]
  exact model_opAdd_assoc m _ _ _

/-- The monoid object structure on the carrier of a model: the unit is the zero and the
multiplication is the addition. -/
@[instance_reducible]
noncomputable def modelMonObj : MonObj (m.Carrier ⟨⟩) where
  one := opZero R m.Carrier (𝟙_ C)
  mul := opAdd R m.Carrier (fst _ _) (snd _ _)
  one_mul := model_one_mul m
  mul_one := model_mul_one m
  mul_assoc := model_mul_assoc m

/-- In the monoid `Y ⟶ M` of generalized elements of `modelMonObj m`, the unit is the zero. -/
lemma modelMonObj_one_eq (Y : C) :
    letI := modelMonObj m
    (1 : Y ⟶ m.Carrier ⟨⟩) = opZero R m.Carrier Y :=
  comp_opZero _

/-- In the monoid `Y ⟶ M` of generalized elements of `modelMonObj m`, the product is the sum. -/
lemma modelMonObj_mul_eq {Y : C} (a b : Y ⟶ m.Carrier ⟨⟩) :
    letI := modelMonObj m
    a * b = opAdd R m.Carrier a b :=
  (comp_opAdd (lift a b) _ _).trans
    (congrArg₂ (opAdd R m.Carrier) (lift_fst a b) (lift_snd a b))

/-- In the monoid of generalized elements of `modelMonObj m`, the scalar multiple by a natural
number `n` is the `n`-th power. -/
lemma model_natCast_opSmul {Y : C} (a : Y ⟶ m.Carrier ⟨⟩) (n : ℕ) :
    letI := modelMonObj m
    opSmul R m.Carrier (n : R) a = a ^ n := by
  let := modelMonObj m
  induction n with
  | zero => rw [Nat.cast_zero, model_zero_opSmul, pow_zero, modelMonObj_one_eq]
  | succ n ih =>
    rw [Nat.cast_succ, model_add_opSmul, ih, model_opSmul_one, pow_succ, modelMonObj_mul_eq]

/-- A model homomorphism is a homomorphism of the monoid objects of the models. -/
lemma modelIsMonHom {m n : (semimoduleTheory R).ModelCat C} (h : m ⟶ n) :
    letI := modelMonObj m
    letI := modelMonObj n
    IsMonHom (h.toFun ⟨⟩) :=
  letI := modelMonObj m
  letI := modelMonObj n
  ⟨opZero_comp_toFun h _, (opAdd_comp_toFun h _ _).trans
    ((congrArg₂ (opAdd R n.Carrier) (tensorHom_fst _ _).symm
      (tensorHom_snd _ _).symm).trans (comp_opAdd _ _ _).symm)⟩

variable [BraidedCategory C]

/-- The monoid object of a model is commutative. -/
lemma modelIsCommMonObj :
    letI := modelMonObj m
    IsCommMonObj (m.Carrier ⟨⟩) :=
  letI := modelMonObj m
  ⟨(comp_opAdd (β_ _ _).hom (fst _ _) (snd _ _)).trans
    ((congrArg₂ (opAdd R m.Carrier) (braiding_hom_fst _ _)
      (braiding_hom_snd _ _)).trans (model_opAdd_comm m _ _))⟩

/-- The commutative monoid object of a model of `semimoduleTheory R`. -/
noncomputable def modelCommMon : CommMon C :=
  letI := modelMonObj m
  letI := modelIsCommMonObj m
  CommMon.mk (m.Carrier ⟨⟩)

/-- **Models of `semimoduleTheory R` to commutative monoid objects**: the unit is the zero and the
multiplication is the addition. -/
noncomputable def modelToCommMon (R : Type) [Semiring R] :
    (semimoduleTheory R).ModelCat C ⥤ CommMon C where
  obj m := modelCommMon m
  map h := CommMon.homMk { hom := h.toFun ⟨⟩, isMonHom_hom := modelIsMonHom h }
  map_id _ := rfl
  map_comp _ _ := rfl

end ToCommMon

/-! ## Monoid objects as structures -/

section OfMon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (R : Type) (X : C) [MonObj X]
  (p : ∀ {Y : C}, R → (Y ⟶ X) → (Y ⟶ X))

/-- The `semimoduleLang R`-structure on a monoid object `X` with zero the unit, addition the
multiplication, and scalar multiplication `r • a := p r a` on generalized elements. -/
@[instance_reducible]
noncomputable def monStructure : (semimoduleLang R).Structure (fun _ : PUnit.{1} => X) where
  funMap
    | .zero => (1 : (∏ᶜ fun _ : Fin 0 => X) ⟶ X)
    | .add => Pi.π (fun _ : Fin 2 => X) 0 * Pi.π (fun _ : Fin 2 => X) 1
    | .smul r => p r (Pi.π (fun _ : Fin 1 => X) 0)

variable {R X p}

/-- The zero of `monStructure R X p` on generalized elements is the unit. -/
lemma opZero_monStructure (Y : C) : opZero (S := monStructure R X p) R (fun _ => X) Y = 1 :=
  MonObj.comp_one _

/-- The sum of `monStructure R X p` on generalized elements is the product. -/
lemma opAdd_monStructure {Y : C} (a b : Y ⟶ X) :
    opAdd (S := monStructure R X p) R (fun _ => X) a b = a * b :=
  (MonObj.comp_mul _ _ _).trans
    (congrArg₂ (· * ·) (Pi.lift_comp_π _ 0) (Pi.lift_comp_π _ 1))

/-- The scalar multiplication of `monStructure R X p` on generalized elements is `p`, when `p` is
natural in the generalized elements. -/
lemma opSmul_monStructure
    (hp : ∀ {Y Y' : C} (g : Y' ⟶ Y) (r : R) (a : Y ⟶ X), g ≫ p r a = p r (g ≫ a))
    (r : R) {Y : C} (a : Y ⟶ X) :
    opSmul (S := monStructure R X p) R (fun _ => X) r a = p r a := by
  refine (hp _ r _).trans ?_
  simp only [Pi.lift_comp_π, Matrix.cons_val_zero]

/-- The zero of `monStructure R X p` at `𝟙_ C` is the unit of `X`. -/
lemma opZero_monStructure_unit : opZero (S := monStructure R X p) R (fun _ => X) (𝟙_ C) = η[X] :=
  (opZero_monStructure _).trans (MonObj.one_eq_one X).symm

/-- The sum of the projections for `monStructure R X p` is the multiplication of `X`. -/
lemma opAdd_monStructure_fst_snd :
    opAdd (S := monStructure R X p) R (fun _ => X) (fst X X) (snd X X) = μ[X] :=
  (opAdd_monStructure _ _).trans (MonObj.mul_eq_mul X).symm

/-- A monoid homomorphism `f` commutes with the operations of `monStructure`, when `p` and `p'`
are natural and `f` carries `p` to `p'`. -/
lemma monStructure_map_fun {X' : C} [MonObj X'] {p' : ∀ {Y : C}, R → (Y ⟶ X') → (Y ⟶ X')}
    (hp' : ∀ {Y Y' : C} (g : Y' ⟶ Y) (r : R) (a : Y ⟶ X'), g ≫ p' r a = p' r (g ≫ a))
    (f : X ⟶ X') [IsMonHom f] (hpf : ∀ {Y : C} (r : R) (a : Y ⟶ X), p r a ≫ f = p' r (a ≫ f))
    (op : SemimoduleOp R) :
    (monStructure R X p).funMap op ≫ f =
      Limits.Pi.map (fun _ => f) ≫ (monStructure R X' p').funMap op := by
  cases op with
  | zero => exact (MonObj.one_comp f).trans (MonObj.comp_one _).symm
  | add =>
    exact (MonObj.mul_comp _ _ f).trans ((congrArg₂ (· * ·) (Pi.map_π (fun _ => f) 0).symm
      (Pi.map_π (fun _ => f) 1).symm).trans
        (MonObj.comp_mul (Limits.Pi.map fun _ => f) _ _).symm)
  | smul r =>
    refine (hpf r _).trans (Eq.trans ?_ (hp' (Limits.Pi.map fun _ => f) r _).symm)
    rw [Pi.map_π]

/-- The operations of a model agree with those of `monStructure` on its monoid object, when
`p` is its scalar multiplication on generalized elements. -/
lemma model_funMap_eq_monStructure [Semiring R] (m : (semimoduleTheory R).ModelCat C)
    {q : ∀ {Y : C}, R → (Y ⟶ m.Carrier ⟨⟩) → (Y ⟶ m.Carrier ⟨⟩)}
    (hq : ∀ {Y : C} (r : R) (a : Y ⟶ m.Carrier ⟨⟩), opSmul R m.Carrier r a = q r a)
    (op : SemimoduleOp R) :
    m.struc.funMap op = (@monStructure _ _ _ R _ (modelMonObj m) q).funMap op := by
  cases op with
  | zero => exact funMap_zero_eq.trans (modelMonObj_one_eq m _).symm
  | add => exact funMap_add_eq.trans (modelMonObj_mul_eq m _ _).symm
  | smul r => exact (funMap_smul_eq r).trans (hq r _)

/-- Two structures with the same operations are related by identity morphisms. -/
lemma funMap_comp_id_of_eq {M : PUnit.{1} → C} {S S' : (semimoduleLang R).Structure M}
    {op : SemimoduleOp R} (h : S.funMap op = S'.funMap op) :
    S.funMap op ≫ 𝟙 _ = Limits.Pi.map (fun _ => 𝟙 _) ≫ S'.funMap op := by
  rw [Category.comp_id, Limits.Pi.map_id, Category.id_comp, h]

end OfMon

/-! ## Commutative monoid objects as models -/

section MonModel

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : Type} [Semiring R] (X : C) [MonObj X] [IsCommMonObj X]
  {p : ∀ {Y : C}, R → (Y ⟶ X) → (Y ⟶ X)}

/-- The laws making `p` a scalar multiplication of `R` on the generalized elements of a
commutative monoid object `X`, naturally in the generalized elements. -/
structure IsSmulOn (p : ∀ {Y : C}, R → (Y ⟶ X) → (Y ⟶ X)) : Prop where
  /-- `p r` is natural in the generalized elements. -/
  comp_smul : ∀ {Y Y' : C} (g : Y' ⟶ Y) (r : R) (a : Y ⟶ X), g ≫ p r a = p r (g ≫ a)
  /-- `1 • a = a`. -/
  one_smul : ∀ {Y : C} (a : Y ⟶ X), p 1 a = a
  /-- `0 • a = 1`. -/
  zero_smul : ∀ {Y : C} (a : Y ⟶ X), p 0 a = 1
  /-- `(r + s) • a = r • a * s • a`. -/
  add_smul : ∀ {Y : C} (r s : R) (a : Y ⟶ X), p (r + s) a = p r a * p s a
  /-- `(r * s) • a = r • s • a`. -/
  mul_smul : ∀ {Y : C} (r s : R) (a : Y ⟶ X), p (r * s) a = p r (p s a)
  /-- `r • 1 = 1`. -/
  smul_one : ∀ {Y : C} (r : R), p r (1 : Y ⟶ X) = 1
  /-- `r • (a * b) = r • a * r • b`. -/
  smul_mul : ∀ {Y : C} (r : R) (a b : Y ⟶ X), p r (a * b) = p r a * p r b

variable {X}

/-- A commutative monoid object with a scalar multiplication `p` satisfying `IsSmulOn` is a model
of `semimoduleTheory R` with the structure `monStructure R X p`. -/
theorem monStructure_isModel (hp : IsSmulOn X p) :
    @Theory.Model _ _ _ _ (fun _ : PUnit.{1} => X) (monStructure R X p) (semimoduleTheory R) := by
  let := monStructure R X p
  refine ⟨fun φ hφ => ?_⟩
  simp only [semimoduleTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, Set.mem_ofPred_eq] at hφ
  rcases hφ with ((((rfl | rfl | rfl | rfl | rfl) | ⟨r, rfl⟩) | ⟨r, rfl⟩) | ⟨r, s, rfl⟩) |
    ⟨r, s, rfl⟩ <;>
  refine realize_eq_of_lift ?_ <;>
  simp only [SemimoduleTheory.eqAddAssoc, SemimoduleTheory.eqZeroAdd, SemimoduleTheory.eqAddComm,
    SemimoduleTheory.eqOneSmul, SemimoduleTheory.eqZeroSmul, SemimoduleTheory.eqSmulZero,
    SemimoduleTheory.eqSmulAdd, SemimoduleTheory.eqMulSmul, SemimoduleTheory.eqAddSmul,
    SemimoduleTheory.mkEq, lift_realize_tAdd (M := fun _ => X),
    lift_realize_tZero (M := fun _ => X), lift_realize_tSmul (M := fun _ => X),
    lift_realize_tVar (M := fun _ => X), opZero_monStructure, opAdd_monStructure,
    opSmul_monStructure hp.comp_smul,
    hp.one_smul, hp.zero_smul, hp.add_smul, hp.mul_smul, hp.smul_one, hp.smul_mul,
    mul_comm]
  · exact mul_assoc _ _ _
  · exact one_mul _

variable (R X p) in
/-- The model of `semimoduleTheory R` on a commutative monoid object `X` with a scalar
multiplication `p`. -/
noncomputable def monModel (hp : IsSmulOn X p) : (semimoduleTheory R).ModelCat C :=
  @Theory.ModelCat.mk _ _ _ _ _ (fun _ => X) (monStructure R X p) (monStructure_isModel hp)

/-- A monoid homomorphism carrying `p` to `p'` is a homomorphism of the models `monModel`. -/
noncomputable def monModelHom {X' : C} [MonObj X'] [IsCommMonObj X']
    {p' : ∀ {Y : C}, R → (Y ⟶ X') → (Y ⟶ X')} (hp : IsSmulOn X p) (hp' : IsSmulOn X' p')
    (f : X ⟶ X') [IsMonHom f] (hpf : ∀ {Y : C} (r : R) (a : Y ⟶ X), p r a ≫ f = p' r (a ≫ f)) :
    monModel R X p hp ⟶ monModel R X' p' hp' where
  toFun _ := f
  map_fun' := monStructure_map_fun hp'.comp_smul f hpf

/-- A model of `semimoduleTheory R` is isomorphic, by identity morphisms, to the model
`monModel` on its monoid object, when `q` is its scalar multiplication on generalized
elements. -/
noncomputable def modelIsoMonModel (m : (semimoduleTheory R).ModelCat C)
    {q : ∀ {Y : C}, R → (Y ⟶ m.Carrier ⟨⟩) → (Y ⟶ m.Carrier ⟨⟩)}
    (hq : ∀ {Y : C} (r : R) (a : Y ⟶ m.Carrier ⟨⟩), opSmul R m.Carrier r a = q r a)
    (h : letI := modelMonObj m; IsSmulOn (m.Carrier ⟨⟩) q) :
    letI := modelMonObj m
    letI := modelIsCommMonObj m
    m ≅ monModel R (m.Carrier ⟨⟩) q h where
  hom := ⟨fun _ => 𝟙 _, fun op => funMap_comp_id_of_eq (model_funMap_eq_monStructure m hq op)⟩
  inv := ⟨fun _ => 𝟙 _, fun op =>
    funMap_comp_id_of_eq (model_funMap_eq_monStructure m hq op).symm⟩
  hom_inv_id := Hom.ext (funext fun _ => Category.comp_id _)
  inv_hom_id := Hom.ext (funext fun _ => Category.comp_id _)

end MonModel

/-! ## The equivalence for `ℕ` -/

section Nat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- On a commutative monoid object, `n • a := a ^ n` is a scalar multiplication of `ℕ` on
generalized elements. -/
lemma isSmulOn_pow (X : C) [MonObj X] [IsCommMonObj X] :
    IsSmulOn X (fun {_} (n : ℕ) a => a ^ n) where
  comp_smul g n a := MonObj.comp_pow a n g
  one_smul := pow_one
  zero_smul := pow_zero
  add_smul n k a := pow_add a n k
  mul_smul n k a := pow_mul' a n k
  smul_one := one_pow
  smul_mul n a b := mul_pow a b n

/-- Commutative monoid objects to models of `semimoduleTheory ℕ`, with `n • a := a ^ n`. -/
noncomputable def commMonToNatModel : CommMon C ⥤ (semimoduleTheory ℕ).ModelCat C where
  obj A := monModel ℕ A.X _ (isSmulOn_pow A.X)
  map {A B} f :=
    haveI : IsMonHom (M := A.X) (N := B.X) f.hom.hom := f.hom.isMonHom_hom
    monModelHom (isSmulOn_pow _) (isSmulOn_pow _) f.hom.hom (fun n a => MonObj.pow_comp a n _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A model of `semimoduleTheory ℕ` is isomorphic to the model of its commutative monoid
object, by identity morphisms. -/
noncomputable def natUnitIso (m : (semimoduleTheory ℕ).ModelCat C) :
    m ≅ commMonToNatModel.obj ((modelToCommMon ℕ).obj m) :=
  letI := modelMonObj m
  letI := modelIsCommMonObj m
  modelIsoMonModel m (q := fun n a => a ^ n) (fun n a => model_natCast_opSmul m a n)
    (isSmulOn_pow _)

/-- A commutative monoid object is isomorphic to the commutative monoid object of its model of
`semimoduleTheory ℕ`, by identity morphisms. -/
noncomputable def natCounitIso (A : CommMon C) :
    (modelToCommMon ℕ).obj (commMonToNatModel.obj A) ≅ A :=
  CommMon.mkIso (Iso.refl A.X)
    ((Category.comp_id _).trans
      (opZero_monStructure_unit (R := ℕ) (X := A.X) (p := fun n a => a ^ n)))
    ((Category.comp_id _).trans ((opAdd_monStructure_fst_snd (R := ℕ) (X := A.X)
      (p := fun n a => a ^ n)).trans
      ((Category.id_comp _).symm.trans (id_tensorHom_id _ _ =≫ _).symm)))

variable (C) in
/-- **Models of the theory of `ℕ`-semimodules in a cartesian monoidal category `C` are the
commutative monoid objects of `C`**: `(semimoduleTheory ℕ).ModelCat C ≌ CommMon C`. -/
noncomputable def natSemimoduleModelEquivCommMon :
    (semimoduleTheory ℕ).ModelCat C ≌ CommMon C :=
  CategoryTheory.Equivalence.mk (modelToCommMon ℕ) commMonToNatModel
    (NatIso.ofComponents natUnitIso
      (fun f => Hom.ext (funext fun _ =>
        (Category.comp_id (f.toFun ⟨⟩)).trans (Category.id_comp (f.toFun ⟨⟩)).symm)))
    (NatIso.ofComponents natCounitIso
      (fun f => CommMon.hom_ext _ _
        ((Category.comp_id f.hom.hom).trans (Category.id_comp f.hom.hom).symm)))

variable (C) in
/-- The equivalence `natSemimoduleModelEquivCommMon C` commutes with the forgetful functors
to `C`. -/
noncomputable def natSemimoduleModelEquivCommMonForgetIso :
    (natSemimoduleModelEquivCommMon C).functor ⋙ CommMon.forget C ≅
      forgetOne (semimoduleTheory ℕ) C :=
  NatIso.ofComponents (fun m => Iso.refl (m.Carrier ⟨⟩))
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end Nat

/-! ## The equivalence for `ℤ` -/

section Int

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- `(-1) • a + a = 0` for generalized elements of a model of `semimoduleTheory ℤ`. -/
lemma model_neg_one_opSmul_add (m : (semimoduleTheory ℤ).ModelCat C) {Y : C}
    (a : Y ⟶ m.Carrier ⟨⟩) :
    opAdd ℤ m.Carrier (opSmul ℤ m.Carrier (-1) a) a = opZero ℤ m.Carrier Y :=
  calc _ = opAdd ℤ m.Carrier (opSmul ℤ m.Carrier (-1) a) (opSmul ℤ m.Carrier 1 a) := by
          rw [model_opSmul_one]
    _ = opSmul ℤ m.Carrier (-1 + 1) a := (model_add_opSmul m _ _ a).symm
    _ = opZero ℤ m.Carrier Y := by rw [neg_add_cancel, model_zero_opSmul]

/-- The group object structure on the carrier of a model of `semimoduleTheory ℤ`: the monoid
object `modelMonObj m` with inverse `(-1) • -`. -/
@[instance_reducible]
noncomputable def modelGrpObj (m : (semimoduleTheory ℤ).ModelCat C) : GrpObj (m.Carrier ⟨⟩) where
  toMonObj := modelMonObj m
  inv := opSmul ℤ m.Carrier (-1) (𝟙 _)
  left_inv := (comp_opAdd _ _ _).trans
    ((congrArg₂ (opAdd ℤ m.Carrier) (lift_fst _ _) (lift_snd _ _)).trans
      ((model_neg_one_opSmul_add m _).trans (comp_opZero _).symm))
  right_inv := (comp_opAdd _ _ _).trans
    ((congrArg₂ (opAdd ℤ m.Carrier) (lift_fst _ _) (lift_snd _ _)).trans
      (((model_opAdd_comm m _ _).trans (model_neg_one_opSmul_add m _)).trans
        (comp_opZero _).symm))

/-- In the group of generalized elements of `modelGrpObj m`, the inverse is `(-1) • -`. -/
lemma modelGrpObj_inv_eq (m : (semimoduleTheory ℤ).ModelCat C) {Y : C} (a : Y ⟶ m.Carrier ⟨⟩) :
    letI := modelGrpObj m
    a⁻¹ = opSmul ℤ m.Carrier (-1) a := by
  let := modelGrpObj m
  refine (comp_opSmul (-1 : ℤ) a (𝟙 _)).trans ?_
  rw [Category.comp_id]

/-- In the group of generalized elements of `modelGrpObj m`, the scalar multiple by `z : ℤ` is
the `z`-th power. -/
lemma model_opSmul_eq_zpow (m : (semimoduleTheory ℤ).ModelCat C) {Y : C} (z : ℤ)
    (a : Y ⟶ m.Carrier ⟨⟩) :
    letI := modelGrpObj m
    opSmul ℤ m.Carrier z a = a ^ z := by
  let := modelGrpObj m
  cases z with
  | ofNat n => exact (model_natCast_opSmul m a n).trans (zpow_natCast a n).symm
  | negSucc n =>
    calc opSmul ℤ m.Carrier (Int.negSucc n) a
        = opSmul ℤ m.Carrier (-1 * ((n + 1 : ℕ) : ℤ)) a := by
          rw [Int.negSucc_eq, neg_one_mul, Nat.cast_succ]
      _ = (a ^ (n + 1))⁻¹ := by
          rw [model_mul_opSmul, model_natCast_opSmul, modelGrpObj_inv_eq]
      _ = a ^ Int.negSucc n := (zpow_negSucc a n).symm

variable [BraidedCategory C]

/-- On a commutative group object, `z • a := a ^ z` is a scalar multiplication of `ℤ` on
generalized elements. -/
lemma isSmulOn_zpow (G : C) [GrpObj G] [IsCommMonObj G] :
    IsSmulOn G (fun {_} (z : ℤ) a => a ^ z) where
  comp_smul g z a := GrpObj.comp_zpow g a z
  one_smul := zpow_one
  zero_smul := zpow_zero
  add_smul z w a := zpow_add a z w
  mul_smul z w a := zpow_mul' a z w
  smul_one := one_zpow
  smul_mul z a b := mul_zpow a b z

/-- **Models of `semimoduleTheory ℤ` to commutative group objects**: the unit is the zero, the
multiplication is the addition and the inverse is `(-1) • -`. -/
noncomputable def modelToCommGrp : (semimoduleTheory ℤ).ModelCat C ⥤ CommGrp C where
  obj m := @CommGrp.mk C _ _ _ (m.Carrier ⟨⟩) (modelGrpObj m) (modelIsCommMonObj m)
  map h := InducedCategory.homMk (Grp.homMk' { hom := h.toFun ⟨⟩, isMonHom_hom := modelIsMonHom h })
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Commutative group objects to models of `semimoduleTheory ℤ`, with `z • a := a ^ z`. -/
noncomputable def commGrpToIntModel : CommGrp C ⥤ (semimoduleTheory ℤ).ModelCat C where
  obj A := monModel ℤ A.X _ (isSmulOn_zpow A.X)
  map {A B} f :=
    haveI : IsMonHom (M := A.X) (N := B.X) f.hom.hom.hom := f.hom.hom.isMonHom_hom
    monModelHom (isSmulOn_zpow _) (isSmulOn_zpow _) f.hom.hom.hom
      (fun z a => GrpObj.zpow_comp a z _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A model of `semimoduleTheory ℤ` is isomorphic to the model of its commutative group object,
by identity morphisms. -/
noncomputable def intUnitIso (m : (semimoduleTheory ℤ).ModelCat C) :
    m ≅ commGrpToIntModel.obj (modelToCommGrp.obj m) :=
  letI := modelGrpObj m
  letI := modelIsCommMonObj m
  modelIsoMonModel m (q := fun z a => a ^ z) (fun z a => model_opSmul_eq_zpow m z a)
    (isSmulOn_zpow _)

/-- A commutative group object is isomorphic to the commutative group object of its model of
`semimoduleTheory ℤ`, by identity morphisms. -/
noncomputable def intCounitIso (A : CommGrp C) :
    modelToCommGrp.obj (commGrpToIntModel.obj A) ≅ A :=
  CommGrp.mkIso (Iso.refl A.X)
    ((Category.comp_id _).trans
      (opZero_monStructure_unit (R := ℤ) (X := A.X) (p := fun z a => a ^ z)))
    ((Category.comp_id _).trans ((opAdd_monStructure_fst_snd (R := ℤ) (X := A.X)
      (p := fun z a => a ^ z)).trans
      ((Category.id_comp _).symm.trans (id_tensorHom_id _ _ =≫ _).symm)))

variable (C) in
/-- **Models of the theory of `ℤ`-semimodules in a cartesian monoidal category `C` are the
commutative group objects of `C`**: `(semimoduleTheory ℤ).ModelCat C ≌ CommGrp C`. -/
noncomputable def intSemimoduleModelEquivCommGrp :
    (semimoduleTheory ℤ).ModelCat C ≌ CommGrp C :=
  CategoryTheory.Equivalence.mk modelToCommGrp commGrpToIntModel
    (NatIso.ofComponents intUnitIso
      (fun f => Hom.ext (funext fun _ =>
        (Category.comp_id (f.toFun ⟨⟩)).trans (Category.id_comp (f.toFun ⟨⟩)).symm)))
    (NatIso.ofComponents intCounitIso
      (fun f => CommGrp.hom_ext _ _
        ((Category.comp_id f.hom.hom.hom).trans (Category.id_comp f.hom.hom.hom).symm)))

variable (C) in
/-- The equivalence `intSemimoduleModelEquivCommGrp C` commutes with the forgetful functors
to `C`. -/
noncomputable def intSemimoduleModelEquivCommGrpForgetIso :
    (intSemimoduleModelEquivCommGrp C).functor ⋙ CommGrp.forget C ≅
      forgetOne (semimoduleTheory ℤ) C :=
  NatIso.ofComponents (fun m => Iso.refl (m.Carrier ⟨⟩))
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end Int

end UlmerBialgebras
