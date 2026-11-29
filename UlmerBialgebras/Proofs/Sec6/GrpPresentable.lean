module

public import UlmerBialgebras.Proofs.Sec6.ClassicalModelsCMonGrp
public import UlmerBialgebras.Proofs.Sec6.HopfCommPresentable
public import UlmerBialgebras.Proofs.Sec6.HopfThyProducts
public import UlmerBialgebras.Proofs.Sec6.ModelCardinalMonadicityUniv
public import UlmerBialgebras.Proofs.Sec6.SMonComonPresentable
public import UlmerBialgebras.Proofs.Sec5.UniversalAlgebra.Monadicity
public import UlmerBialgebras.Proofs.Sec6.UniversalAlgebra.Relabel
public import Foundations.CategoryTheory.Presentable.PIE
public import Foundations.CategoryTheory.Presentable.Complete

/-!
# Local presentability of internal groups and cocommutative Hopf algebras

Let `C` be a cartesian monoidal category that is locally `κ`-presentable for a regular cardinal
`κ`, and suppose that `X × -` (`tensorLeft X`) is `κ`-accessible for every `X : C`. Then:

* for every multi-sorted equational theory `T` over a language `L : MSLanguage.{s, s}`, with `C`
  having hom-sets in `Type (max s v)` and `κ : Cardinal.{max s v}`, the categories
  `T.cartThy C` and `T.ModelCat C` are locally `κ`-presentable (Corollary 5.8 at the fixed
  regular cardinal `κ`, `ModelDatumMonadicity.isCardinalLocallyPresentable_thyObj_univ`);
* in particular, Mathlib's categories `Grp C` and `CommGrp C` of internal groups and commutative
  internal groups are locally `κ`-presentable (hence locally presentable when `C` is locally
  presentable with componentwise `κ`-accessible binary product).

Combined with the local presentability of `CommComon A` and accessibility of its product
(`UlmerBialgebras/Proofs/Sec6/SMonComonPresentable.lean`), for any locally presentable symmetric
monoidal category `A` whose functors `X ⊗ -` are `κ`-accessible for one regular cardinal `κ`:

* `Grp (CommComon A)` and `CommGrp (CommComon A)` are locally presentable;
* through the strict isomorphisms `Grp (CommComon A) ≅ CocommHopf A ≅ M^{T_cocHopf}` and
  `CommGrp (CommComon A) ≅ CommCocommHopf A ≅ M^{T_coccomHopf}`, all four categories of
  cocommutative and commutative cocommutative Hopf algebras are locally presentable.

## Main results

* `UlmerBialgebras.Paper.GrpPresentable.isCardinalLocallyPresentable_cartThy`,
  `isCardinalLocallyPresentable_modelCat`: models of a multi-sorted equational theory in a
  locally `κ`-presentable cartesian category with `κ`-accessible binary product are locally
  `κ`-presentable.
* `UlmerBialgebras.Paper.GrpPresentable.isCardinalLocallyPresentable_grp`,
  `isCardinalLocallyPresentable_commGrp`: `Grp C` and `CommGrp C` are locally `κ`-presentable.
* `UlmerBialgebras.Paper.GrpPresentable.isLocallyPresentable_grp`,
  `isLocallyPresentable_commGrp`: the cardinal-free versions.
* `UlmerBialgebras.Paper.GrpPresentable.isLocallyPresentable_cocommHopf`,
  `isLocallyPresentable_commCocommHopf`, `isLocallyPresentable_thyObj_cocHopf`,
  `isLocallyPresentable_thyObj_coccomHopf`: cocommutative and commutative cocommutative Hopf
  algebras in `A` form locally presentable categories.
* `UlmerBialgebras.Paper.GrpPresentable.isLocallyPresentable_modelCat_commComon_moduleCat`: models
  of a theory over a language with `u`-small sorts and function symbols in `Comon^coc(Mod_R)`
  form a locally presentable category (through `MSLanguage.shrinkEquiv`).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 5.8 and Section 6.3
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
* [H.-E. Porst, *The formal theory of Hopf algebras Part I*][PorstHopfLocallyPresentable]
-/

@[expose] public section

universe v u s w u₁ u₂

namespace UlmerBialgebras.Paper.GrpPresentable

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MSLanguage

/-! ## Equational theories in a locally `κ`-presentable cartesian category -/

section CartPresentable

/-- If every `X × -` is `κ`-accessible in a cartesian monoidal category `C`, then every functor
symbol of `Σ_Cart` is interpreted in `cartModel C` by a componentwise `κ`-accessible functor. -/
lemma cartModel_fn_isCardinalAccessible (C : Type (max u v)) [Category.{v} C]
    [CartesianMonoidalCategory C] (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ)
    (B : Cart.sigCart.Fun) (i : Fin (Cart.sigCart.arn B))
    (x : ∀ j, ((Cart.cartModel C).obj (Cart.sigCart.art B j) : Type (max u v))) :
    (updateFunctor x i ⋙ ((Cart.cartModel C).fn B).toFunctor).IsCardinalAccessible κ := by
  let : BraidedCategory C := BraidedCategory.ofCartesianMonoidalCategory
  cases B with
  | tens =>
    fin_cases i
    · have := hC (x 1)
      exact Functor.isCardinalAccessible_of_natIso
        (BraidedCategory.tensorLeftIsoTensorRight (C := C) (x 1) ≪≫ (MonEx.updateTensZero x).symm)
        κ
    · have := hC (x 0)
      exact Functor.isCardinalAccessible_of_natIso (MonEx.updateTensOne x).symm κ
  | unit => exact i.elim0

variable (C : Type (max s v w)) [Category.{max s v} C] [CartesianMonoidalCategory C]

/-- **Models of an equational theory in `Σ_Cart` are locally `κ`-presentable** when `C` is locally
`κ`-presentable and `X × -` is `κ`-accessible for every `X : C` (Corollary 5.8 at a fixed regular
cardinal `κ`), for a language `L` in `Type s`, `C` with hom-sets in `Type (max s v)` and
`κ : Cardinal.{max s v}`. -/
theorem isCardinalLocallyPresentable_cartThy (κ : Cardinal.{max s v}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ)
    {L : MSLanguage.{s, s}} (T : L.Theory) :
    IsCardinalLocallyPresentable (MSLanguage.Theory.cartThy.{v, w, s} C T) κ :=
  have : ∀ c : Cart.sigCart.Cat,
      IsCardinalLocallyPresentable ((Cart.cartModel C).obj c : Type (max s v w)) κ :=
    fun _ => inferInstanceAs (IsCardinalLocallyPresentable C κ)
  (ModelDatumMonadicity.isCardinalLocallyPresentable_thyObj_univ.{v, w, s} L.toCartSig
    (Cart.cartModel C) κ T.toCartTheory (UniversalAlgebra.toCartTheory_isAlgebraic T)
    (cartModel_fn_isCardinalAccessible.{max s v, w} C κ hC)).1

/-- **Models of a multi-sorted equational theory are locally `κ`-presentable** when `C` is locally
`κ`-presentable and `X × -` is `κ`-accessible for every `X : C`, for a language `L` in `Type s`,
`C` with hom-sets in `Type (max s v)` and `κ : Cardinal.{max s v}`. -/
theorem isCardinalLocallyPresentable_modelCat (κ : Cardinal.{max s v}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ)
    {L : MSLanguage.{s, s}} (T : L.Theory) :
    IsCardinalLocallyPresentable (T.ModelCat C) κ :=
  have := isCardinalLocallyPresentable_cartThy C κ hC T
  (UniversalAlgebra.modelCatEquivCartThy.{v, w, s} C T).symm.isCardinalLocallyPresentable κ

end CartPresentable

/-! ## Commutative groups as models of an equational theory -/

section CommGrpTheory

/-- The commutativity axiom `y * x = x * y` in the single-sorted language of groups. -/
def grpMulCommEquation : (grpLanguage Unit).Equation :=
  ⟨2, fun _ => (), (), grpMul () (.var 1) (.var 0), grpMul () (.var 0) (.var 1)⟩

/-- **The single-sorted equational theory of commutative groups**: the theory of groups together
with `y * x = x * y`. -/
def commGrpEqTheory : (grpLanguage Unit).Theory :=
  insert grpMulCommEquation (grpEqTheory Unit)

/-- The inclusion of the theory of groups into the theory of commutative groups. -/
def grpCommGrpMorphism : TheoryMorphism (grpEqTheory Unit) commGrpEqTheory :=
  TheoryMorphism.ofLE (Set.subset_insert _ _)

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

open scoped MonObj

attribute [local instance] ClassicalModels.grpStructure BraidedCategory.ofCartesianMonoidalCategory

/-- The model of the theory of groups underlying a model of the theory of commutative groups. -/
noncomputable abbrev commGrpReduct :
    commGrpEqTheory.ModelCat C ⥤ (grpEqTheory Unit).ModelCat C :=
  grpCommGrpMorphism.modelFunctor C

/-- The multiplication of the group reduct is that of the model of commutative groups. -/
lemma commGrpReduct_homMul (A : commGrpEqTheory.ModelCat C) {Y : C}
    (f g : Y ⟶ A.Carrier ClassicalModels.gpt) :
    ClassicalModels.homMul (A := (ClassicalModels.grpReduct C).obj ((commGrpReduct C).obj A)) f g =
      Pi.lift (C := C) (f := fun _ : Fin 2 => A.Carrier ClassicalModels.gpt) ![f, g] ≫
        funMap (M := A.Carrier) ClassicalModels.gMul := by
  refine (ClassicalModels.grpReduct_homMul ((commGrpReduct C).obj A) f g).trans ?_
  exact Pi.lift _ ≫= ((Pi.lift_π =≫ funMap (M := A.Carrier) ClassicalModels.gMul).trans
    (Category.id_comp _))

/-- The multiplication of a model of the theory of commutative groups commutes. -/
lemma commGrp_comm (A : commGrpEqTheory.ModelCat C) {Y : C}
    (f g : Y ⟶ A.Carrier ClassicalModels.gpt) :
    Pi.lift (C := C) (f := fun _ : Fin 2 => A.Carrier ClassicalModels.gpt) ![g, f] ≫
        funMap (M := A.Carrier) ClassicalModels.gMul =
      Pi.lift (C := C) (f := fun _ : Fin 2 => A.Carrier ClassicalModels.gpt) ![f, g] ≫
        funMap (M := A.Carrier) ClassicalModels.gMul := by
  have h := ClassicalModels.ev_eq_of_realize A.Carrier
    (A.is_model.realize_of_mem _ (Set.mem_insert _ _))
    (![f, g] : ∀ _ : Fin 2, Y ⟶ A.Carrier ClassicalModels.gpt)
  simp only [grpMulCommEquation, ClassicalModels.ev_grpMul] at h
  exact h

/-- The group object of a model of the theory of commutative groups is commutative. -/
lemma isCommMonObj_of_commGrp (A : commGrpEqTheory.ModelCat C) :
    @IsCommMonObj C _ _ _
      (ClassicalModels.X ((ClassicalModels.grpReduct C).obj ((commGrpReduct C).obj A)))
      (ClassicalModels.grpObj C ((commGrpReduct C).obj A)).toMonObj := by
  let := ClassicalModels.grpObj C ((commGrpReduct C).obj A)
  refine (isCommMonObj_iff_isMulCommutative _).mpr fun Y => ⟨⟨fun f g => ?_⟩⟩
  rw [Hom.mul_def, Hom.mul_def, ClassicalModels.monObj_lift_mul, ClassicalModels.monObj_lift_mul]
  exact (commGrpReduct_homMul C A f g).trans
    ((commGrp_comm C A g f).trans (commGrpReduct_homMul C A g f).symm)

/-- A commutative group object realizes the commutativity equation. -/
lemma commGrp_realize_mulComm (M : CommGrp C) :
    grpMulCommEquation.Realize
      ((ClassicalModels.grpToModel C).obj ((CommGrp.forget₂Grp C).obj M)).Carrier := by
  have h : grpMulCommEquation.Realize (fun _ : (grpLanguage Unit).Sorts => M.X) := by
    rw [Equation.Realize, ClassicalModels.realize_eq_ev, ClassicalModels.realize_eq_ev]
    simp only [grpMulCommEquation, ClassicalModels.ev_grpMul_of]
    exact ((isCommMonObj_iff_isMulCommutative M.X).mp inferInstance _).is_comm.comm _ _
  exact h

/-- Models of the theory of commutative groups to commutative group objects. -/
noncomputable def modelToCommGrp : commGrpEqTheory.ModelCat C ⥤ CommGrp C :=
  ClassicalModels.insertEqToSub (ClassicalModels.modelToGrp C) (CommGrp.forget₂Grp C)
    (fun M => IsCommMonObj M.X) (fun M h => @CommGrp.mk C _ _ _ M.X M.grp h)
    (fun (@Grp.mk _ _ _ _ _) _ => rfl) (fun _ _ f => InducedCategory.homMk f)
    (fun {M N} _ _ _ => match M, N with
      | @Grp.mk _ _ _ _ _, @Grp.mk _ _ _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun h => InducedCategory.hom_ext h) (isCommMonObj_of_commGrp C)

/-- Commutative group objects to models of the theory of commutative groups. -/
noncomputable def commGrpToModel : CommGrp C ⥤ commGrpEqTheory.ModelCat C :=
  ClassicalModels.subToInsertEq (ClassicalModels.grpToModel C) (CommGrp.forget₂Grp C)
    (commGrp_realize_mulComm C)

/-- Passing from models of the theory of commutative groups to commutative group objects and back
is the identity functor. -/
lemma modelToCommGrp_commGrpToModel : modelToCommGrp C ⋙ commGrpToModel C = 𝟭 _ :=
  ClassicalModels.insertEqToSub_comp_subToInsertEq (ClassicalModels.modelToGrp C)
    (ClassicalModels.grpToModel C) (CommGrp.forget₂Grp C) (fun M => IsCommMonObj M.X)
    (fun M h => @CommGrp.mk C _ _ _ M.X M.grp h) (fun (@Grp.mk _ _ _ _ _) _ => rfl)
    (fun _ _ f => InducedCategory.homMk f)
    (fun {M N} _ _ _ => match M, N with
      | @Grp.mk _ _ _ _ _, @Grp.mk _ _ _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun h => InducedCategory.hom_ext h) (isCommMonObj_of_commGrp C)
    (commGrp_realize_mulComm C) (ClassicalModels.modelToGrp_grpToModel C)

/-- Passing from commutative group objects to models of the theory of commutative groups and back
is the identity functor. -/
lemma commGrpToModel_modelToCommGrp : commGrpToModel C ⋙ modelToCommGrp C = 𝟭 _ :=
  ClassicalModels.subToInsertEq_comp_insertEqToSub (ClassicalModels.modelToGrp C)
    (ClassicalModels.grpToModel C) (CommGrp.forget₂Grp C) (fun M => IsCommMonObj M.X)
    (fun M h => @CommGrp.mk C _ _ _ M.X M.grp h) (fun (@Grp.mk _ _ _ _ _) _ => rfl)
    (fun _ _ f => InducedCategory.homMk f)
    (fun {M N} _ _ _ => match M, N with
      | @Grp.mk _ _ _ _ _, @Grp.mk _ _ _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun h => InducedCategory.hom_ext h) (isCommMonObj_of_commGrp C)
    (commGrp_realize_mulComm C)
    (fun {M N} h => match M, N, h with
      | @CommGrp.mk _ _ _ _ _ _ _, @CommGrp.mk _ _ _ _ _ _ _, rfl => rfl)
    (ClassicalModels.grpToModel_modelToGrp C)

/-- **Models of the theory of commutative groups are Mathlib's internal commutative groups**:
`Mod_C(T_CommGrp) ≅ CommGrp C` over `C`. -/
theorem commGrpTheory_modelCat_iso :
    ∃ (F : commGrpEqTheory.ModelCat C ⥤ CommGrp C) (G : CommGrp C ⥤ commGrpEqTheory.ModelCat C),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧
        F ⋙ CommGrp.forget₂Grp C ⋙ Grp.forget C =
          Theory.ModelCat.forget C commGrpEqTheory ⋙ Pi.eval (fun _ => C) () :=
  ⟨modelToCommGrp C, commGrpToModel C, modelToCommGrp_commGrpToModel C,
    commGrpToModel_modelToCommGrp C, rfl⟩

end CommGrpTheory

/-! ## Local presentability of `Grp C` and `CommGrp C` -/

section GrpLP

variable (C : Type (max u v)) [Category.{v} C] [CartesianMonoidalCategory C]

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory in
/-- **The `Σ_Cart`-models of the theory of commutative groups are Mathlib's internal commutative
groups**: `C^{T_CommGrp'} ≅ CommGrp C` over `C`. -/
theorem commGrpTheory_cartThy_iso :
    ∃ (F : Theory.cartThy.{v, u, 0} C commGrpEqTheory ⥤ CommGrp C)
      (G : CommGrp C ⥤ Theory.cartThy.{v, u, 0} C commGrpEqTheory),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧
        F ⋙ CommGrp.forget₂Grp C ⋙ Grp.forget C =
          Theory.cartThyForget.{v, u, 0} C commGrpEqTheory ⋙ Pi.eval (fun _ => C) () := by
  obtain ⟨F, G, h₁, h₂, h₃⟩ := commGrpTheory_modelCat_iso C
  exact ClassicalModels.cartThy_iso_of C (CommGrp.forget₂Grp C ⋙ Grp.forget C) commGrpEqTheory ()
    F G h₁ h₂ h₃

/-- The isomorphism `(grpEqTheory Unit).ModelCat C ≅ Grp C`, as an equivalence. -/
noncomputable def grpEquiv : (grpEqTheory Unit).ModelCat C ≌ Grp C :=
  equivOfInverse (ClassicalModels.modelToGrp C) (ClassicalModels.grpToModel C)
    (ClassicalModels.modelToGrp_grpToModel C) (ClassicalModels.grpToModel_modelToGrp C)

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory in
/-- The isomorphism `commGrpEqTheory.ModelCat C ≅ CommGrp C` (for the canonical cartesian
braiding), as an equivalence. -/
noncomputable def commGrpEquiv : commGrpEqTheory.ModelCat C ≌ CommGrp C :=
  equivOfInverse (modelToCommGrp C) (commGrpToModel C)
    (modelToCommGrp_commGrpToModel C) (commGrpToModel_modelToCommGrp C)

/-- **Internal groups in a locally `κ`-presentable cartesian category with `κ`-accessible binary
product form a locally `κ`-presentable category.** -/
theorem isCardinalLocallyPresentable_grp (κ : Cardinal.{v}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ) :
    IsCardinalLocallyPresentable (Grp C) κ :=
  have := isCardinalLocallyPresentable_modelCat.{v, 0, u} C κ hC (grpEqTheory Unit)
  (grpEquiv C).isCardinalLocallyPresentable κ

/-- **Commutative internal groups in a locally `κ`-presentable cartesian category with
`κ`-accessible binary product form a locally `κ`-presentable category.** -/
theorem isCardinalLocallyPresentable_commGrp [BraidedCategory C] (κ : Cardinal.{v})
    [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
    (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ) :
    IsCardinalLocallyPresentable (CommGrp C) κ := by
  have hbraid : (inferInstance : BraidedCategory C) =
      BraidedCategory.ofCartesianMonoidalCategory := Subsingleton.elim _ _
  subst hbraid
  have := isCardinalLocallyPresentable_modelCat.{v, 0, u} C κ hC commGrpEqTheory
  exact (commGrpEquiv C).isCardinalLocallyPresentable κ

/-- Given a locally presentable cartesian category `C` with `κ`-accessible binary product, there
is a regular cardinal `κ'` at which `C` is locally `κ'`-presentable and `X × -` is
`κ'`-accessible for every `X`. -/
lemma exists_common_cardinal_lp [IsLocallyPresentable.{v} C] (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ) :
    ∃ (κ' : Cardinal.{v}) (_ : Fact κ'.IsRegular),
      IsCardinalLocallyPresentable C κ' ∧ ∀ X : C, (tensorLeft X).IsCardinalAccessible κ' := by
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  obtain ⟨κ', hreg, h₁, h₂⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ
  have := h₁.isCardinalAccessibleCategory C
  exact ⟨κ', hreg, IsCardinalAccessibleCategory.isCardinalLocallyPresentable C κ',
    fun X => have := hC X; Functor.isCardinalAccessible_of_le (tensorLeft X) h₂.le⟩

/-- **Internal groups in a locally presentable cartesian category with accessible binary product
form a locally presentable category.** -/
theorem isLocallyPresentable_grp [IsLocallyPresentable.{v} C] (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ) :
    IsLocallyPresentable.{v} (Grp C) := by
  obtain ⟨κ', _, _, hC'⟩ := exists_common_cardinal_lp C κ hC
  exact ⟨κ', inferInstance, isCardinalLocallyPresentable_grp C κ' hC'⟩

/-- **Commutative internal groups in a locally presentable cartesian category with accessible
binary product form a locally presentable category.** -/
theorem isLocallyPresentable_commGrp [BraidedCategory C] [IsLocallyPresentable.{v} C]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ) :
    IsLocallyPresentable.{v} (CommGrp C) := by
  obtain ⟨κ', _, _, hC'⟩ := exists_common_cardinal_lp C κ hC
  exact ⟨κ', inferInstance, isCardinalLocallyPresentable_commGrp C κ' hC'⟩

end GrpLP

/-! ## Cocommutative Hopf algebras in a locally presentable symmetric monoidal category -/

section HopfLP

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

variable (A : Type (max u v)) [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A]

variable [IsLocallyPresentable.{v} A] (κ : Cardinal.{v}) [Fact κ.IsRegular]
  (hA : ∀ X : A, (tensorLeft X).IsCardinalAccessible κ)

include hA

/-- **Group objects of `CommComon A` form a locally presentable category** for any locally
presentable symmetric monoidal category `A` with componentwise `κ`-accessible tensor product. -/
theorem isLocallyPresentable_grp_commComon : IsLocallyPresentable.{v} (Grp (CommComon A)) :=
  have := ComonPresentable.isLocallyPresentable_commComon A κ hA
  isLocallyPresentable_grp (CommComon A) κ
    (ComonPresentable.commComon_tensorLeft_isCardinalAccessible A κ hA)

/-- **Commutative group objects of `CommComon A` form a locally presentable category** for any
locally presentable symmetric monoidal category `A` with componentwise `κ`-accessible tensor
product. -/
theorem isLocallyPresentable_commGrp_commComon :
    IsLocallyPresentable.{v} (CommGrp (CommComon A)) :=
  have := ComonPresentable.isLocallyPresentable_commComon A κ hA
  isLocallyPresentable_commGrp (CommComon A) κ
    (ComonPresentable.commComon_tensorLeft_isCardinalAccessible A κ hA)

/-- **Cocommutative Hopf algebras in `A` form a locally presentable category**, for any locally
presentable symmetric monoidal category `A` with componentwise `κ`-accessible tensor product. -/
theorem isLocallyPresentable_cocommHopf : IsLocallyPresentable.{v} (GrpHopf.CocommHopf A) :=
  have := isLocallyPresentable_grp_commComon A κ hA
  (GrpHopf.ofCocommHopf (V := A)).asEquivalence.symm.isLocallyPresentable

/-- **Commutative and cocommutative Hopf algebras in `A` form a locally presentable category**, for
any locally presentable symmetric monoidal category `A` with componentwise `κ`-accessible tensor
product. -/
theorem isLocallyPresentable_commCocommHopf :
    IsLocallyPresentable.{v} (GrpHopf.CommCocommHopf A) :=
  have := isLocallyPresentable_commGrp_commComon A κ hA
  (HopfPresentable.commCocommHopfEquiv A).symm.isLocallyPresentable

/-- **Models of `T_cocHopf` in `A` form a locally presentable category**, for any locally
presentable symmetric monoidal category `A` with componentwise `κ`-accessible tensor product. -/
theorem isLocallyPresentable_thyObj_cocHopf :
    IsLocallyPresentable.{v} (SMonHopfModel.ThyObj.{v, u} A (· ≠ .mulComm)) :=
  have := isLocallyPresentable_grp_commComon A κ hA
  (SMonHopfModel.thyGrpEquiv.{v, u} A).symm.isLocallyPresentable

/-- **Models of `T_coccomHopf` in `A` form a locally presentable category**, for any locally
presentable symmetric monoidal category `A` with componentwise `κ`-accessible tensor product. -/
theorem isLocallyPresentable_thyObj_coccomHopf :
    IsLocallyPresentable.{v} (SMonHopfModel.ThyObj.{v, u} A fun _ => True) :=
  have := isLocallyPresentable_commCocommHopf A κ hA
  (HopfPresentable.coccomEquiv.{v, u} A).symm.isLocallyPresentable

end HopfLP

section ModuleCatLP

open Cardinal

attribute [local instance] fact_isRegular_aleph0 BraidedCategory.ofCartesianMonoidalCategory

variable (R : Type u) [CommRing R]

/-- **Commutative group objects of `Comon^coc(Mod_R)` form a locally presentable category** for
every commutative ring `R`. -/
theorem isLocallyPresentable_commGrp_commComon_moduleCat :
    IsLocallyPresentable.{u} (CommGrp (CommComon (ModuleCat.{u} R))) :=
  isLocallyPresentable_commGrp_commComon.{u, u + 1} (ModuleCat.{u} R) ℵ₀
    (HopfPresentable.modCat_tensorLeft_isCardinalAccessible R)

/-- **Commutative and cocommutative Hopf algebras over `R` form a locally presentable category**
for every commutative ring `R`. -/
theorem isLocallyPresentable_commCocommHopf_moduleCat :
    IsLocallyPresentable.{u} (GrpHopf.CommCocommHopf (ModuleCat.{u} R)) :=
  isLocallyPresentable_commCocommHopf.{u, u + 1} (ModuleCat.{u} R) ℵ₀
    (HopfPresentable.modCat_tensorLeft_isCardinalAccessible R)

/-- **Models of `T_coccomHopf` in `Mod_R` form a locally presentable category** for every
commutative ring `R`. -/
theorem isLocallyPresentable_thyObj_coccomHopf_moduleCat :
    IsLocallyPresentable.{u} (SMonHopfModel.ThyObj.{u, u + 1} (ModuleCat.{u} R) fun _ => True) :=
  isLocallyPresentable_thyObj_coccomHopf.{u, u + 1} (ModuleCat.{u} R) ℵ₀
    (HopfPresentable.modCat_tensorLeft_isCardinalAccessible R)

/-- **Models of a multi-sorted equational theory in cocommutative coalgebras over `R` form a
locally presentable category**, for every commutative ring `R` and every theory `T` over a
language whose sorts and function symbols are `u`-small (`[Small.{u} L.Sorts]`,
`[Small.{u} L.Functions]`). `CommComon (ModuleCat R)` is locally presentable with accessible
product (`ComonPresentable.isLocallyPresentable_commComon`,
`ComonPresentable.commComon_tensorLeft_isCardinalAccessible`), so
`isCardinalLocallyPresentable_modelCat` applies at a common cardinal to the theory `T.shrink` over
the shrunk language in `Type u`, whose models are those of `T` (`MSLanguage.shrinkEquiv`). -/
theorem isLocallyPresentable_modelCat_commComon_moduleCat {L : MSLanguage.{u₁, u₂}}
    [Small.{u} L.Sorts] [Small.{u} L.Functions] (T : L.Theory) :
    IsLocallyPresentable.{u} (T.ModelCat (CommComon (ModuleCat.{u} R))) := by
  have hA := HopfPresentable.modCat_tensorLeft_isCardinalAccessible R
  have := ComonPresentable.isLocallyPresentable_commComon.{u, u + 1} (ModuleCat.{u} R) ℵ₀ hA
  obtain ⟨κ, _, _, hC⟩ := exists_common_cardinal_lp.{u, u + 1} (CommComon (ModuleCat.{u} R)) ℵ₀
    (ComonPresentable.commComon_tensorLeft_isCardinalAccessible.{u, u + 1} (ModuleCat.{u} R) ℵ₀ hA)
  have : IsLocallyPresentable.{u} (T.shrink.ModelCat (CommComon (ModuleCat.{u} R))) :=
    ⟨κ, inferInstance, isCardinalLocallyPresentable_modelCat.{u, u, u + 1} _ κ hC T.shrink⟩
  exact (shrinkEquiv (CommComon (ModuleCat.{u} R)) T).isLocallyPresentable

end ModuleCatLP

end UlmerBialgebras.Paper.GrpPresentable
