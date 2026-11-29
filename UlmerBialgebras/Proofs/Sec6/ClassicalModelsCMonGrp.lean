module

public import UlmerBialgebras.Proofs.Sec6.ClassicalModels

/-!
# Classical models: commutative monoids and groups

The isomorphisms between the models of the theories of commutative monoids and of groups in a
cartesian monoidal category and its commutative monoid and group objects, continuing
`UlmerBialgebras/Proofs/Sec6/ClassicalModels.lean`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic]
-/

@[expose] public section

universe v u w u₁ u₂

namespace UlmerBialgebras.Paper.ClassicalModels

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MSLanguage

/-! ## Single-equation extensions of equational theories -/

section InsertEq

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {L : MSLanguage.{0, 0}} {T₀ : L.Theory} {φ : L.Equation}

/-- Restricting a model of `insert φ T₀` to a model of `T₀` along `T₀ ⊆ insert φ T₀`. -/
noncomputable abbrev insertEqReduct (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    {L : MSLanguage.{0, 0}} (T₀ : L.Theory) (φ : L.Equation) :
    (insert φ T₀).ModelCat C ⥤ T₀.ModelCat C :=
  (TheoryMorphism.ofLE (Set.subset_insert φ T₀)).modelFunctor C

/-- Two models of `T₂` whose underlying `T₁`-models are equal are equal. -/
lemma modelCat_eq_of_eq {T₁ T₂ : L.Theory} {A B : T₂.ModelCat C}
    [A.Carrier ⊨ T₁] [B.Carrier ⊨ T₁]
    (h : (⟨A.Carrier⟩ : T₁.ModelCat C) = ⟨B.Carrier⟩) : A = B := by
  cases A; cases B; cases h; exact Eq.refl _

/-- Restricting a model of `insert φ T₀` to `T₀` along `T₀ ⊆ insert φ T₀` leaves the carrier and
structure unchanged. -/
lemma insertEqReduct_obj_eq (A : (insert φ T₀).ModelCat C) [A.Carrier ⊨ T₀] :
    (insertEqReduct C T₀ φ).obj A = ⟨A.Carrier⟩ :=
  MSLanguage.modelCat_mk_eq _ _ (fun f =>
    (Pi.lift_π =≫ funMap (M := A.Carrier) f).trans (Category.id_comp _)) _ _

/-- Restricting a morphism of models of `insert φ T₀` to `T₀` keeps the underlying family of
maps. -/
lemma insertEqReduct_map_toFun {A B : (insert φ T₀).ModelCat C} (g : A ⟶ B) (s : L.Sorts) :
    ((insertEqReduct C T₀ φ).map g).toFun s = g.toFun s := rfl

/-- If `g : A ⟶ B` and `g' : ⟨A.Carrier⟩ ⟶ ⟨B.Carrier⟩` have the same underlying family of maps,
then `(insertEqReduct C T₀ φ).map g` is `g'` conjugated by `eqToHom`. -/
lemma insertEqReduct_map_eq {A B : (insert φ T₀).ModelCat C} [A.Carrier ⊨ T₀] [B.Carrier ⊨ T₀]
    (hA : (insertEqReduct C T₀ φ).obj A = ⟨A.Carrier⟩)
    (hB : (insertEqReduct C T₀ φ).obj B = ⟨B.Carrier⟩)
    (g : A ⟶ B) (g' : (⟨A.Carrier⟩ : T₀.ModelCat C) ⟶ ⟨B.Carrier⟩)
    (hg : ∀ s, g.toFun s = g'.toFun s) :
    (insertEqReduct C T₀ φ).map g = eqToHom hA ≫ g' ≫ eqToHom hB.symm := by
  refine MSLanguage.Hom.ext (funext fun s => ?_)
  rw [MSLanguage.comp_toFun, MSLanguage.comp_toFun,
    MSLanguage.modelCat_eqToHom_toFun, MSLanguage.modelCat_eqToHom_toFun]
  exact (hg s).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

section Sub

variable {D : Type*} [Category D] {D' : Type*} [Category D']
  (F₀ : T₀.ModelCat C ⥤ D) (G₀ : D ⥤ T₀.ModelCat C)
  (U : D' ⥤ D) (P : D → Prop)
  (mk : ∀ M : D, P M → D')
  (hU_mk : ∀ (M : D) (h : P M), U.obj (mk M h) = M)
  (mapMk : ∀ {M N : D} (hM : P M) (hN : P N), (M ⟶ N) → (mk M hM ⟶ mk N hN))
  (hU_mapMk : ∀ {M N : D} (hM : P M) (hN : P N) (f : M ⟶ N),
    U.map (mapMk hM hN f) = eqToHom (hU_mk M hM) ≫ f ≫ eqToHom (hU_mk N hN).symm)
  (hU_faithful : ∀ {M' N' : D'} {f g : M' ⟶ N'}, U.map f = U.map g → f = g)
  (hP : ∀ A : (insert φ T₀).ModelCat C, P (F₀.obj ((insertEqReduct C T₀ φ).obj A)))
  (hRealize : ∀ M' : D', φ.Realize (G₀.obj (U.obj M')).Carrier)

include U hU_mk hU_mapMk hU_faithful in
/-- Functoriality on identities for `insertEqToSub`. -/
lemma insertEqToSub_map_id (A : (insert φ T₀).ModelCat C) :
    mapMk (hP A) (hP A) (F₀.map ((insertEqReduct C T₀ φ).map (𝟙 A))) =
      𝟙 (mk (F₀.obj ((insertEqReduct C T₀ φ).obj A)) (hP A)) := by
  apply hU_faithful
  rw [hU_mapMk, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  simp

include U hU_mk hU_mapMk hU_faithful in
/-- Functoriality on compositions for `insertEqToSub`. -/
lemma insertEqToSub_map_comp {A B E : (insert φ T₀).ModelCat C} (f : A ⟶ B) (g : B ⟶ E) :
    mapMk (hP A) (hP E) (F₀.map ((insertEqReduct C T₀ φ).map (f ≫ g))) =
      mapMk (hP A) (hP B) (F₀.map ((insertEqReduct C T₀ φ).map f)) ≫
        mapMk (hP B) (hP E) (F₀.map ((insertEqReduct C T₀ φ).map g)) := by
  apply hU_faithful
  rw [hU_mapMk, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, hU_mapMk, hU_mapMk]
  simp

/-- Forward functor `(insert φ T₀).ModelCat C ⥤ D'` restricting `F₀ : T₀.ModelCat C ⥤ D` to a full
subcategory `U : D' ⥤ D` carved out by `P`. -/
noncomputable def insertEqToSub : (insert φ T₀).ModelCat C ⥤ D' where
  obj A := mk (F₀.obj ((insertEqReduct C T₀ φ).obj A)) (hP A)
  map g := mapMk _ _ (F₀.map ((insertEqReduct C T₀ φ).map g))
  map_id A := insertEqToSub_map_id F₀ U P mk hU_mk mapMk hU_mapMk hU_faithful hP A
  map_comp f g := insertEqToSub_map_comp F₀ U P mk hU_mk mapMk hU_mapMk hU_faithful hP f g

/-- Inverse functor `D' ⥤ (insert φ T₀).ModelCat C` restricting `G₀ : D ⥤ T₀.ModelCat C` to
`D'`. -/
noncomputable def subToInsertEq : D' ⥤ (insert φ T₀).ModelCat C where
  obj M' :=
    haveI : (G₀.obj (U.obj M')).Carrier ⊨ insert φ T₀ :=
      ⟨fun ψ hψ => hψ.elim (fun h => h ▸ hRealize M')
        (fun h => (G₀.obj (U.obj M')).is_model.realize_of_mem ψ h)⟩
    ⟨(G₀.obj (U.obj M')).Carrier⟩
  map f := G₀.map (U.map f)
  map_id _ := congr(G₀.map $(CategoryTheory.Functor.map_id U _)).trans
    (CategoryTheory.Functor.map_id G₀ _)
  map_comp _ _ := congr(G₀.map $(CategoryTheory.Functor.map_comp U _ _)).trans
    (CategoryTheory.Functor.map_comp G₀ _ _)

include hU_mapMk in
private lemma insertEqToSub_map_eq (hFG₀ : F₀ ⋙ G₀ = 𝟭 _)
    {A B : (insert φ T₀).ModelCat C} (g : A ⟶ B) :
    G₀.map (U.map (mapMk (hP A) (hP B) (F₀.map ((insertEqReduct C T₀ φ).map g)))) =
      eqToHom (congr(G₀.obj $(hU_mk _ _)).trans (CategoryTheory.Functor.congr_obj hFG₀ _)) ≫
        (insertEqReduct C T₀ φ).map g ≫
        eqToHom
          (congr(G₀.obj $(hU_mk _ _)).trans (CategoryTheory.Functor.congr_obj hFG₀ _)).symm := by
  rw [hU_mapMk, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.comp_map F₀ G₀, CategoryTheory.Functor.congr_hom hFG₀]
  simp only [eqToHom_map, eqToHom_trans_assoc, Category.assoc, eqToHom_trans,
    CategoryTheory.Functor.id_map]
  exact Eq.refl _

/-- `insertEqToSub ⋙ subToInsertEq = 𝟭 _` whenever `F₀ ⋙ G₀ = 𝟭 _`. -/
lemma insertEqToSub_comp_subToInsertEq (hFG₀ : F₀ ⋙ G₀ = 𝟭 _) :
    insertEqToSub F₀ U P mk hU_mk mapMk hU_mapMk hU_faithful hP ⋙
      subToInsertEq G₀ U hRealize = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => ?_)
    (fun A B g => MSLanguage.Hom.ext (funext fun s => ?_))
  · obtain ⟨M⟩ := A
    have : M ⊨ T₀ :=
      ⟨fun ψ hψ => (inferInstance : M ⊨ insert φ T₀).realize_of_mem ψ
        (Set.mem_insert_of_mem φ hψ)⟩
    have : ((insertEqToSub F₀ U P mk hU_mk mapMk hU_mapMk hU_faithful hP ⋙
        subToInsertEq G₀ U hRealize).obj ⟨M⟩).Carrier ⊨ T₀ := (G₀.obj _).is_model
    have h1 : G₀.obj (U.obj (mk (F₀.obj ((insertEqReduct C T₀ φ).obj ⟨M⟩)) (hP ⟨M⟩))) = ⟨M⟩ :=
      congr(G₀.obj $(hU_mk _ _)).trans
        ((CategoryTheory.Functor.congr_obj hFG₀ _).trans (insertEqReduct_obj_eq ⟨M⟩))
    exact modelCat_eq_of_eq (T₁ := T₀) (B := ⟨M⟩) h1
  · have hfun :=
      congr(($(insertEqToSub_map_eq F₀ G₀ U P mk hU_mk mapMk hU_mapMk hP hFG₀ g)).toFun s)
    rw [MSLanguage.comp_toFun, MSLanguage.comp_toFun,
      MSLanguage.modelCat_eqToHom_toFun, MSLanguage.modelCat_eqToHom_toFun]
    exact hfun.trans ((MSLanguage.comp_toFun _ _ s).trans
      (((MSLanguage.modelCat_eqToHom_toFun _ s) =≫ _).trans
        (_ ≫= ((MSLanguage.comp_toFun _ _ s).trans
          (_ ≫= MSLanguage.modelCat_eqToHom_toFun _ s)))))

/-- `subToInsertEq ⋙ insertEqToSub = 𝟭 _` whenever `G₀ ⋙ F₀ = 𝟭 _`. -/
lemma subToInsertEq_comp_insertEqToSub
    (hU_obj_inj : ∀ {M' N' : D'}, U.obj M' = U.obj N' → M' = N')
    (hGF₀ : G₀ ⋙ F₀ = 𝟭 _) :
    subToInsertEq G₀ U hRealize ⋙
      insertEqToSub F₀ U P mk hU_mk mapMk hU_mapMk hU_faithful hP = 𝟭 _ := by
  have hred : ∀ M' : D',
      (insertEqReduct C T₀ φ).obj ((subToInsertEq G₀ U hRealize).obj M') =
        G₀.obj (U.obj M') := fun M' =>
    have : ((subToInsertEq G₀ U hRealize).obj M').Carrier ⊨ T₀ := (G₀.obj (U.obj M')).is_model
    insertEqReduct_obj_eq ((subToInsertEq G₀ U hRealize).obj M')
  have hobj : ∀ M' : D',
      (subToInsertEq G₀ U hRealize ⋙
        insertEqToSub F₀ U P mk hU_mk mapMk hU_mapMk hU_faithful hP).obj M' = M' := fun M' =>
    hU_obj_inj ((hU_mk _ _).trans (congr(F₀.obj $(hred M')).trans
      (CategoryTheory.Functor.congr_obj hGF₀ (U.obj M'))))
  refine CategoryTheory.Functor.ext hobj (fun M' N' f => hU_faithful ?_)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    eqToHom_map, eqToHom_map]
  have hmap : (insertEqReduct C T₀ φ).map ((subToInsertEq G₀ U hRealize).map f) =
      eqToHom (hred M') ≫ G₀.map (U.map f) ≫ eqToHom (hred N').symm :=
    have : ((subToInsertEq G₀ U hRealize).obj M').Carrier ⊨ T₀ := (G₀.obj (U.obj M')).is_model
    have : ((subToInsertEq G₀ U hRealize).obj N').Carrier ⊨ T₀ := (G₀.obj (U.obj N')).is_model
    insertEqReduct_map_eq (hred M') (hred N') _ (G₀.map (U.map f)) (fun _ => rfl)
  have hLHS : U.map ((subToInsertEq G₀ U hRealize ⋙
      insertEqToSub F₀ U P mk hU_mk mapMk hU_mapMk hU_faithful hP).map f) =
      eqToHom (hU_mk _ _) ≫ F₀.map ((insertEqReduct C T₀ φ).map
        ((subToInsertEq G₀ U hRealize).map f)) ≫ eqToHom (hU_mk _ _).symm := hU_mapMk _ _ _
  rw [hLHS, hmap, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.comp_map G₀ F₀, CategoryTheory.Functor.congr_hom hGF₀]
  simp only [eqToHom_map, eqToHom_trans_assoc, Category.assoc, eqToHom_trans,
    CategoryTheory.Functor.id_map]
  exact Eq.refl _

end Sub

end InsertEq

/-! ## Commutative monoids -/

section CMon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

open scoped MonObj

attribute [local instance] monStructure BraidedCategory.ofCartesianMonoidalCategory

/-- Evaluating `x * y` in any structure for the language of monoids. -/
lemma ev_monMul_gen (M : monLanguage.Sorts → C) [monLanguage.Structure M] {Y : C} {n : ℕ}
    (x : ∀ _ : Fin n, Y ⟶ M pt) (a b : monLanguage.Term (fun _ : Fin n => ()) ()) :
    ev M x (monMul a b) =
      Pi.lift (C := C) (f := fun _ : Fin 2 => M pt) ![ev M x a, ev M x b] ≫
        funMap (M := M) mulSym :=
  (congr(Pi.lift $(funext fun j => by fin_cases j <;> rfl)) =≫ funMap (M := M) mulSym)

variable (C) in
/-- The model of the theory of monoids underlying a model of the theory of commutative
monoids. -/
noncomputable abbrev cmonReduct : cmonTheory.ModelCat C ⥤ monTheory.ModelCat C :=
  monCMonMorphism.modelFunctor C

/-- The multiplication of the reduct is that of the model. -/
lemma reduct_homMul (A : cmonTheory.ModelCat C) {Y : C} (f g : Y ⟶ A.Carrier pt) :
    homMul (A := (cmonReduct C).obj A) f g =
      Pi.lift (C := C) (f := fun _ : Fin 2 => A.Carrier pt) ![f, g] ≫
          funMap (M := A.Carrier) mulSym :=
  (Pi.lift _ ≫= ((Pi.lift_π =≫ funMap (M := A.Carrier) mulSym).trans
    (Category.id_comp _)))

/-- The multiplication of a model of the theory of commutative monoids commutes. -/
lemma cmon_comm (A : cmonTheory.ModelCat C) {Y : C} (f g : Y ⟶ A.Carrier pt) :
    Pi.lift (C := C) (f := fun _ : Fin 2 => A.Carrier pt) ![g, f] ≫ funMap (M := A.Carrier) mulSym =
      Pi.lift (C := C) (f := fun _ : Fin 2 => A.Carrier pt) ![f, g] ≫
        funMap (M := A.Carrier) mulSym := by
  have h := ev_eq_of_realize A.Carrier (A.is_model.realize_of_mem _ (Set.mem_insert _ _))
    (![f, g] : ∀ _ : Fin 2, Y ⟶ A.Carrier pt)
  simp only [mulCommEquation, ev_monMul_gen] at h
  exact h

/-- The monoid object of a model of the theory of commutative monoids is commutative. -/
lemma isCommMonObj (A : cmonTheory.ModelCat C) :
    @IsCommMonObj C _ _ _ (X ((cmonReduct C).obj A)) (monObj ((cmonReduct C).obj A)) := by
  let := monObj ((cmonReduct C).obj A)
  refine (isCommMonObj_iff_isMulCommutative _).mpr fun Y => ⟨⟨fun f g => ?_⟩⟩
  rw [Hom.mul_def, Hom.mul_def, monObj_lift_mul, monObj_lift_mul]
  exact (reduct_homMul A f g).trans ((cmon_comm A g f).trans (reduct_homMul A g f).symm)

/-- A commutative monoid object realizes the commutativity equation. -/
lemma cmon_realize_mulComm (M : CommMon C) :
    mulCommEquation.Realize ((monToModel C).obj ((CommMon.forget₂Mon C).obj M)).Carrier := by
  have h : mulCommEquation.Realize (fun _ : monLanguage.Sorts => M.X) := by
    rw [Equation.Realize, realize_eq_ev, realize_eq_ev]
    simp only [mulCommEquation, ev_monMul_ofMon]
    exact ((isCommMonObj_iff_isMulCommutative M.X).mp inferInstance _).is_comm.comm _ _
  exact h

variable (C) in
/-- Models of the theory of commutative monoids to commutative monoid objects. -/
noncomputable def modelToCMon : cmonTheory.ModelCat C ⥤ CommMon C :=
  insertEqToSub (modelToMon C) (CommMon.forget₂Mon C) (fun M => IsCommMonObj M.X)
    (fun M h => @CommMon.mk C _ _ _ M.X M.mon h) (fun (@Mon.mk _ _ _ _ _) _ => rfl)
    (fun _ _ f => InducedCategory.homMk f)
    (fun {M N} _ _ _ => match M, N with
      | @Mon.mk _ _ _ _ _, @Mon.mk _ _ _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun h => InducedCategory.hom_ext h) isCommMonObj

variable (C) in
/-- Commutative monoid objects to models of the theory of commutative monoids. -/
noncomputable def cmonToModel : CommMon C ⥤ cmonTheory.ModelCat C :=
  subToInsertEq (monToModel C) (CommMon.forget₂Mon C) cmon_realize_mulComm

variable (C) in
/-- Passing from models of the theory of commutative monoids to commutative monoid objects and back
is the identity functor. -/
lemma modelToCMon_cmonToModel : modelToCMon C ⋙ cmonToModel C = 𝟭 _ :=
  insertEqToSub_comp_subToInsertEq (modelToMon C) (monToModel C) (CommMon.forget₂Mon C)
    (fun M => IsCommMonObj M.X) (fun M h => @CommMon.mk C _ _ _ M.X M.mon h)
    (fun (@Mon.mk _ _ _ _ _) _ => rfl) (fun _ _ f => InducedCategory.homMk f)
    (fun {M N} _ _ _ => match M, N with
      | @Mon.mk _ _ _ _ _, @Mon.mk _ _ _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun h => InducedCategory.hom_ext h) isCommMonObj cmon_realize_mulComm
    (modelToMon_monToModel C)

variable (C) in
/-- Passing from commutative monoid objects to models of the theory of commutative monoids and back
is the identity functor. -/
lemma cmonToModel_modelToCMon : cmonToModel C ⋙ modelToCMon C = 𝟭 _ :=
  subToInsertEq_comp_insertEqToSub (modelToMon C) (monToModel C) (CommMon.forget₂Mon C)
    (fun M => IsCommMonObj M.X) (fun M h => @CommMon.mk C _ _ _ M.X M.mon h)
    (fun (@Mon.mk _ _ _ _ _) _ => rfl) (fun _ _ f => InducedCategory.homMk f)
    (fun {M N} _ _ _ => match M, N with
      | @Mon.mk _ _ _ _ _, @Mon.mk _ _ _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun h => InducedCategory.hom_ext h) isCommMonObj cmon_realize_mulComm
    (fun {M N} h => match M, N, h with
      | @CommMon.mk _ _ _ _ _ _ _, @CommMon.mk _ _ _ _ _ _ _, rfl => rfl)
    (monToModel_modelToMon C)

end CMon

/-! ## Groups -/

section Grp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

open scoped MonObj

attribute [local instance] monStructure

/-- The symbol `mul` of the language of groups. -/
abbrev gMul : (grpLanguage Unit).Functions := ((), .mul)

/-- The symbol `one` of the language of groups. -/
abbrev gOne : (grpLanguage Unit).Functions := ((), .one)

/-- The symbol `inv` of the language of groups. -/
abbrev gInv : (grpLanguage Unit).Functions := ((), .inv)

/-- The sort of the language of groups at `Unit`. -/
abbrev gpt : (grpLanguage Unit).Sorts := ()

variable (C) in
/-- The model of the theory of monoids underlying a model of the theory of groups. -/
noncomputable abbrev grpReduct : (grpEqTheory Unit).ModelCat C ⥤ monTheory.ModelCat C :=
  monGrpMorphism.modelFunctor C

/-- The multiplication of the monoid reduct of a model of the theory of groups is that of the
model. -/
lemma grpReduct_homMul (A : (grpEqTheory Unit).ModelCat C) {Y : C} (f g : Y ⟶ A.Carrier gpt) :
    homMul (A := (grpReduct C).obj A) f g =
      Pi.lift (C := C) (f := fun _ : Fin 2 => A.Carrier gpt) ![f, g] ≫
          funMap (M := A.Carrier) gMul :=
  (Pi.lift _ ≫= ((Pi.lift_π =≫ funMap (M := A.Carrier) gMul).trans
    (Category.id_comp _)))

/-- The unit of the monoid reduct of a model of the theory of groups is that of the model. -/
lemma grpReduct_homOne (A : (grpEqTheory Unit).ModelCat C) (Y : C) :
    homOne (A := (grpReduct C).obj A) Y =
      Pi.lift (C := C) (f := fun _ : Fin 0 => A.Carrier gpt) (fun i => i.elim0) ≫
        funMap (M := A.Carrier) gOne :=
  (Pi.lift _ ≫= ((Pi.lift_π =≫ funMap (M := A.Carrier) gOne).trans
    (Category.id_comp _)))

/-- The inverse of a model of the theory of groups. -/
noncomputable def gInvMap (A : (grpEqTheory Unit).ModelCat C) : A.Carrier gpt ⟶ A.Carrier gpt :=
  Pi.lift (C := C) (f := fun _ : Fin 1 => A.Carrier gpt) ![𝟙 _] ≫ funMap (M := A.Carrier) gInv

/-- Each defining equation of the theory of groups holds in a model, evaluated at any generalized
elements. -/
lemma grp_eq (A : (grpEqTheory Unit).ModelCat C) (e : Cart.GrpEqn) {Y : C}
    (x : ∀ _ : Fin (grpEquation Unit ((), e)).ctxLen, Y ⟶ A.Carrier gpt) :
    ev A.Carrier x (grpEquation Unit ((), e)).lhs = ev A.Carrier x (grpEquation Unit ((), e)).rhs :=
  ev_eq_of_realize A.Carrier (A.is_model.realize_of_mem _ ⟨((), e), rfl⟩) x

/-- Evaluating `a * b` in any structure for the language of groups: the pair of the evaluations
followed by the multiplication symbol. -/
lemma ev_grpMul (M : (grpLanguage Unit).Sorts → C) [(grpLanguage Unit).Structure M] {Y : C}
    {n : ℕ} (x : ∀ _ : Fin n, Y ⟶ M gpt) (a b : (grpLanguage Unit).Term (fun _ : Fin n => ()) ()) :
    ev M x (grpMul () a b) =
      Pi.lift (C := C) (f := fun _ : Fin 2 => M gpt) ![ev M x a, ev M x b] ≫ funMap (M := M) gMul :=
  (congr(Pi.lift $(funext fun j => by fin_cases j <;> rfl)) =≫ funMap (M := M) gMul)

/-- Evaluating `1` in any structure for the language of groups: the empty tuple followed by the unit
symbol. -/
lemma ev_grpOne (M : (grpLanguage Unit).Sorts → C) [(grpLanguage Unit).Structure M] {Y : C}
    {n : ℕ} (x : ∀ _ : Fin n, Y ⟶ M gpt) :
    ev M x (grpOne (Γ := fun _ : Fin n => ()) ()) =
      Pi.lift (C := C) (f := fun _ : Fin 0 => M gpt) (fun i => i.elim0) ≫ funMap (M := M) gOne :=
  (congr(Pi.lift $(funext fun j => j.elim0)) =≫ funMap (M := M) gOne)

/-- Evaluating `a⁻¹` in any structure for the language of groups: the evaluation of `a` followed by
the inverse symbol. -/
lemma ev_grpInv (M : (grpLanguage Unit).Sorts → C) [(grpLanguage Unit).Structure M] {Y : C}
    {n : ℕ} (x : ∀ _ : Fin n, Y ⟶ M gpt) (a : (grpLanguage Unit).Term (fun _ : Fin n => ()) ()) :
    ev M x (grpInv () a) =
      Pi.lift (C := C) (f := fun _ : Fin 1 => M gpt) ![ev M x a] ≫ funMap (M := M) gInv :=
  (congr(Pi.lift $(funext fun j => by fin_cases j; rfl)) =≫ funMap (M := M) gInv)

variable (C) in
/-- **The group object of a model of the theory of groups.** -/
@[implicit_reducible]
noncomputable def grpObj (A : (grpEqTheory Unit).ModelCat C) : GrpObj (X ((grpReduct C).obj A)) :=
  { monObj ((grpReduct C).obj A) with
    inv := gInvMap A
    left_inv := by
      refine (monObj_lift_mul (A := (grpReduct C).obj A) _ _).trans
        ((grpReduct_homMul A _ _).trans ?_)
      refine Eq.trans ?_ ((monObj_toUnit_one (A := (grpReduct C).obj A) _).trans
        (grpReduct_homOne A _)).symm
      have h := grp_eq A Cart.GrpEqn.invMul (![𝟙 _] : ∀ _ : Fin 1, A.Carrier gpt ⟶ A.Carrier gpt)
      simp only [grpEquation, ev_grpMul, ev_grpInv, ev_grpOne] at h
      exact h
    right_inv := by
      refine (monObj_lift_mul (A := (grpReduct C).obj A) _ _).trans
        ((grpReduct_homMul A _ _).trans ?_)
      refine Eq.trans ?_ ((monObj_toUnit_one (A := (grpReduct C).obj A) _).trans
        (grpReduct_homOne A _)).symm
      have h := grp_eq A Cart.GrpEqn.mulInv (![𝟙 _] : ∀ _ : Fin 1, A.Carrier gpt ⟶ A.Carrier gpt)
      simp only [grpEquation, ev_grpMul, ev_grpInv, ev_grpOne] at h
      exact h }

end Grp

section GrpOf

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

open scoped MonObj

/-- The interpretation of the language of groups by a group object. -/
@[implicit_reducible]
noncomputable def grpStructure (M : C) [GrpObj M] :
    (grpLanguage Unit).Structure (C := C) fun _ => M where
  funMap
    | ((), .mul) => show (∏ᶜ fun _ : Fin 2 => M) ⟶ M from
        lift (Pi.π (fun _ : Fin 2 => M) 0) (Pi.π (fun _ : Fin 2 => M) 1) ≫ μ
    | ((), .one) => toUnit _ ≫ η
    | ((), .inv) => show (∏ᶜ fun _ : Fin 1 => M) ⟶ M from Pi.π (fun _ : Fin 1 => M) 0 ≫ ι

attribute [local instance] grpStructure

/-- In the structure of a group object `M`, the multiplication symbol is
`lift (π 0) (π 1) ≫ μ[M]` on the product of two copies of `M`. -/
lemma grpStructure_mul (M : C) [GrpObj M] :
    funMap (M := fun _ => M) gMul =
      lift (Pi.π (fun _ : Fin 2 => M) 0) (Pi.π (fun _ : Fin 2 => M) 1) ≫ μ[M] := rfl

/-- In the structure of a group object `M`, the inverse symbol is `π 0 ≫ ι[M]` on the product of
one copy of `M`. -/
lemma grpStructure_inv (M : C) [GrpObj M] :
    funMap (M := fun _ => M) gInv = Pi.π (fun _ : Fin 1 => M) 0 ≫ ι[M] := rfl

/-- In the structure of a group object, `a * b` evaluates to the product of the evaluations. -/
lemma ev_grpMul_of (M : C) [GrpObj M] {Y : C} {n : ℕ} (x : ∀ _ : Fin n, Y ⟶ M)
    (a b : (grpLanguage Unit).Term (fun _ : Fin n => ()) ()) :
    ev (fun _ => M) x (grpMul () a b) = ev (fun _ => M) x a * ev (fun _ => M) x b := by
  rw [ev_grpMul, grpStructure_mul, ← Category.assoc, piLift_two_lift, Hom.mul_def]

/-- In the structure of a group object, `1` evaluates to the unit `1`. -/
lemma ev_grpOne_of (M : C) [GrpObj M] {Y : C} {n : ℕ} (x : ∀ _ : Fin n, Y ⟶ M) :
    ev (fun _ => M) x (grpOne (Γ := fun _ : Fin n => ()) ()) = 1 := by
  rw [ev_grpOne, Hom.one_def]
  exact comp_toUnit_assoc _ η[M]

/-- In the structure of a group object, `a⁻¹` evaluates to the inverse of the evaluation of `a`. -/
lemma ev_grpInv_of (M : C) [GrpObj M] {Y : C} {n : ℕ} (x : ∀ _ : Fin n, Y ⟶ M)
    (a : (grpLanguage Unit).Term (fun _ : Fin n => ()) ()) :
    ev (fun _ => M) x (grpInv () a) = (ev (fun _ => M) x a)⁻¹ := by
  rw [ev_grpInv, grpStructure_inv, ← Category.assoc, Pi.lift_comp_π]
  rfl

/-- A group object is a model of the theory of groups. -/
lemma grpStructure_model (M : C) [GrpObj M] :
    (fun _ : (grpLanguage Unit).Sorts => M) ⊨ grpEqTheory Unit := by
  refine ⟨?_⟩
  rintro _ ⟨⟨⟨⟩, e⟩, rfl⟩
  rw [Equation.Realize, realize_eq_ev, realize_eq_ev]
  cases e <;> simp only [grpEquation, ev_grpMul_of, ev_grpOne_of, ev_grpInv_of]
  · exact mul_assoc _ _ _
  · exact mul_one _
  · exact one_mul _
  · exact inv_mul_cancel _
  · exact mul_inv_cancel _

variable (C) in
/-- The model of the theory of groups of a group object. -/
noncomputable def ofGrp (M : Grp C) : (grpEqTheory Unit).ModelCat C :=
  haveI := grpStructure_model M.X
  ⟨fun _ : (grpLanguage Unit).Sorts => M.X⟩

/-- A homomorphism of group objects is a homomorphism of the models. -/
noncomputable def homOfGrp {M N : Grp C} (f : M ⟶ N) : ofGrp C M ⟶ ofGrp C N where
  toFun _ := f.hom.hom
  map_fun'
    | ((), .mul) => by
      change (lift (Pi.π (fun _ : Fin 2 => M.X) 0) (Pi.π (fun _ : Fin 2 => M.X) 1) ≫ μ)
          ≫ f.hom.hom =
        Limits.Pi.map (fun _ => f.hom.hom) ≫
          lift (Pi.π (fun _ : Fin 2 => N.X) 0) (Pi.π (fun _ : Fin 2 => N.X) 1) ≫ μ
      rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, ← Category.assoc, lift_map,
        comp_lift, Limits.Pi.map_π, Limits.Pi.map_π]
    | ((), .one) =>
      (Category.assoc _ _ _).trans ((toUnit _ ≫= IsMonHom.one_hom f.hom.hom).trans
        (comp_toUnit_assoc _ _).symm)
    | ((), .inv) => by
      change (Pi.π (fun _ : Fin 1 => M.X) 0 ≫ ι) ≫ f.hom.hom =
        Limits.Pi.map (fun _ => f.hom.hom) ≫ Pi.π (fun _ : Fin 1 => N.X) 0 ≫ ι
      rw [Category.assoc, GrpObj.inv_hom, ← Category.assoc, ← Category.assoc, Limits.Pi.map_π]

variable (C) in
/-- Models of the theory of groups to group objects. -/
noncomputable def modelToGrp : (grpEqTheory Unit).ModelCat C ⥤ Grp C where
  obj A := @Grp.mk C _ _ (X ((grpReduct C).obj A)) (grpObj C A)
  map g := InducedCategory.homMk ((modelToMon C).map ((grpReduct C).map g))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The group object of a model `A` is the reduct's object, with the group structure
`grpObj C A`. -/
lemma modelToGrp_obj (A : (grpEqTheory Unit).ModelCat C) :
    (modelToGrp C).obj A = @Grp.mk C _ _ (X ((grpReduct C).obj A)) (grpObj C A) := rfl

variable (C) in
/-- Group objects to models of the theory of groups. -/
noncomputable def grpToModel : Grp C ⥤ (grpEqTheory Unit).ModelCat C where
  obj M := ofGrp C M
  map f := homOfGrp f
  map_id _ := rfl
  map_comp _ _ := rfl

end GrpOf

section GrpLaws

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

open scoped MonObj

attribute [local instance] grpStructure

/-- The underlying morphism of an `eqToHom` between group objects is the `eqToHom` of the underlying
objects. -/
lemma grp_eqToHom_hom {M N : Grp C} (h : M = N) :
    (eqToHom h).hom.hom = eqToHom (congrArg Grp.X h) := by
  subst h
  rfl

/-- The underlying morphism of a composite of morphisms of group objects is the composite of the
underlying morphisms. -/
lemma grp_comp_hom {M N P : Grp C} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom.hom = f.hom.hom ≫ g.hom.hom := rfl

omit [CartesianMonoidalCategory C] in
/-- For a product over `Fin 1`, the projection followed by the lift of `𝟙 Z` is the identity. -/
lemma piLift_one_π (Z : C) :
    Pi.π (C := C) (fun _ : Fin 1 => Z) 0 ≫
        Pi.lift (C := C) (f := fun _ : Fin 1 => Z) ![𝟙 Z] = 𝟙 _ :=
  Pi.hom_ext _ _ fun j => by fin_cases j; simp

/-- A model of the theory of groups is recovered from its group object. -/
lemma ofGrp_modelToGrp (M : (grpLanguage Unit).Sorts → C) [(grpLanguage Unit).Structure M]
    [M ⊨ grpEqTheory Unit] : ofGrp C ((modelToGrp C).obj ⟨M⟩) = ⟨M⟩ := by
  refine MSLanguage.modelCat_mk_eq _ _ (fun f => ?_) _ _
  obtain ⟨⟨⟩, op⟩ := f
  cases op with
  | mul =>
    refine (monObj_lift_mul (A := (grpReduct C).obj ⟨M⟩) (Pi.π (fun _ : Fin 2 => M gpt) 0)
      (Pi.π (fun _ : Fin 2 => M gpt) 1)).trans ((grpReduct_homMul ⟨M⟩ _ _).trans ?_)
    exact ((piLift_two_π (M gpt)) =≫ funMap (M := M) gMul).trans (Category.id_comp _)
  | one =>
    refine (monObj_toUnit_one (A := (grpReduct C).obj ⟨M⟩) _).trans
      ((grpReduct_homOne ⟨M⟩ _).trans ?_)
    exact (congrArg (· ≫ funMap (M := M) gOne) (piLift_zero_eq _ (𝟙 _))).trans
      (Category.id_comp _)
  | inv =>
    exact (Category.assoc _ _ _).symm.trans
      (((piLift_one_π (M gpt)) =≫ funMap (M := M) gInv).trans (Category.id_comp _))

variable (C) in
/-- Passing from models of the theory of groups to group objects and back is the identity
functor. -/
lemma modelToGrp_grpToModel : modelToGrp C ⋙ grpToModel C = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun A => by
    obtain ⟨M⟩ := A
    exact ofGrp_modelToGrp M)
  (fun A B g => MSLanguage.Hom.ext (funext fun s => by
    refine Eq.trans ?_ (MSLanguage.comp_toFun _ _ s).symm
    refine Eq.trans ?_ (((MSLanguage.modelCat_eqToHom_toFun _ s) =≫ _).symm)
    refine Eq.trans ?_ ((_ ≫= (MSLanguage.comp_toFun _ _ s)).symm)
    refine Eq.trans ?_ (congr(_ ≫ _ ≫ $((MSLanguage.modelCat_eqToHom_toFun _ s).symm)))
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- A group object is recovered from its model of the theory of groups. -/
lemma modelToGrp_ofGrp (M : C) [GrpObj M] :
    (modelToGrp C).obj (ofGrp C (Grp.mk M)) = Grp.mk M := by
  rw [modelToGrp_obj]
  congr 1
  refine GrpObj.ext _ _ (MonObj.ext _ _ ?_)
  refine (Category.id_comp _).symm.trans ?_
  refine (((lift_fst_snd (X := M) (Y := M)) =≫
    (monObj ((grpReduct C).obj (ofGrp C (Grp.mk M)))).mul).symm).trans ?_
  refine (monObj_lift_mul (A := (grpReduct C).obj (ofGrp C (Grp.mk M))) (fst M M)
    (snd M M)).trans ((grpReduct_homMul (ofGrp C (Grp.mk M)) _ _).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (((piLift_two_lift _ _).trans lift_fst_snd) =≫ μ[M]).trans (Category.id_comp _)

variable (C) in
/-- Passing from group objects to models of the theory of groups and back is the identity
functor. -/
lemma grpToModel_modelToGrp : grpToModel C ⋙ modelToGrp C = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun M => by
    obtain ⟨M⟩ := M
    exact modelToGrp_ofGrp M)
  (fun M N f => InducedCategory.hom_ext (Mon.Hom.ext (by
    refine Eq.trans ?_ (grp_comp_hom _ _).symm
    refine Eq.trans ?_ (((grp_eqToHom_hom _) =≫ _).symm)
    refine Eq.trans ?_ ((_ ≫= (grp_comp_hom _ _)).symm)
    refine Eq.trans ?_ (congr(_ ≫ _ ≫ $((grp_eqToHom_hom _).symm)))
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm)))

end GrpLaws

end UlmerBialgebras.Paper.ClassicalModels
