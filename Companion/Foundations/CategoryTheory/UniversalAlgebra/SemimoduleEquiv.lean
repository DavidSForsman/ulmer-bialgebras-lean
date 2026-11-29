module

public import Companion.Foundations.CategoryTheory.UniversalAlgebra.Semimodule
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.Algebra.Module.NatInt

/-!
# Equivalences for `Type u`-models of `R`-semimodules

For a semiring `R`, this file constructs the equivalence
`(semimoduleTheory R).ModelCat (Type u) ≌ SemimoduleCat.{u, s} R`, compatible strictly with the
forgetful functors to `Type u`, and specializes it to `R = ℕ` (`AddCommMonCat`), any ring `R`
(`ModuleCat R`), and `R = ℤ` (`ModuleCat ℤ` and `AddCommGrpCat`).

## Main definitions and results

* `UlmerBialgebras.semimoduleModelCatEquiv`: `(semimoduleTheory R).ModelCat (Type u) ≌
  SemimoduleCat.{u, s} R`, commuting strictly with the forgetful functors to `Type u`
  (`semimoduleModelCatForgetIso`).
* `UlmerBialgebras.semimoduleCatNatEquivAddCommMonCat`:
  `SemimoduleCat.{u, 0} ℕ ≌ AddCommMonCat.{u}`.
* `UlmerBialgebras.semimoduleCatEquivModuleCat`: for any ring `R`,
  `SemimoduleCat.{u, s} R ≌ ModuleCat.{u} R` (in particular for `R = ℤ`).
* `UlmerBialgebras.semimoduleCatIntEquivAddCommGrpCat`:
  `SemimoduleCat.{u, 0} ℤ ≌ AddCommGrpCat.{u}`.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe s u

namespace UlmerBialgebras

open CategoryTheory Limits UlmerBialgebras.Paper UlmerBialgebras.Paper.MSLanguage

section TypeModels

variable {R : Type s} [Semiring R]

/-! ## Equivalence `(semimoduleTheory R).ModelCat (Type u) ≌ SemimoduleCat.{u, s} R` -/

/-- Turn an `R`-semimodule into a `(semimoduleLang R)`-structure in `Type u`. -/
@[instance_reducible]
noncomputable def semimoduleStructure (M : SemimoduleCat.{u, s} R) :
    (semimoduleLang R).Structure (fun _ : PUnit.{s + 1} => M.carrier) where
  funMap
    | .zero => TypeCat.ofHom fun _ => (0 : M)
    | .add => TypeCat.ofHom fun p =>
        Pi.π (fun _ : Fin 2 => M.carrier) 0 p + Pi.π (fun _ : Fin 2 => M.carrier) 1 p
    | .smul r => TypeCat.ofHom fun p => r • Pi.π (fun _ : Fin 1 => M.carrier) 0 p

/-- Evaluating `strZero` on `semimoduleStructure M` gives `0`. -/
lemma strZero_semimoduleStructure (M : SemimoduleCat.{u, s} R) :
    @strZero R (fun _ => M.carrier) (semimoduleStructure M) = 0 := rfl

/-- Evaluating `strAdd` on `semimoduleStructure M` gives `+`. -/
lemma strAdd_semimoduleStructure (M : SemimoduleCat.{u, s} R) (x y : M) :
    @strAdd R (fun _ => M.carrier) (semimoduleStructure M) x y = x + y := by
  dsimp only [strAdd, funMap, semimoduleStructure, TypeCat.ofHom]
  change Pi.π (fun _ : Fin 2 => M.carrier) 0 (packFin ![x, y]) +
      Pi.π (fun _ : Fin 2 => M.carrier) 1 (packFin ![x, y]) = x + y
  simp only [pi_π_packFin, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Evaluating `strSmul` on `semimoduleStructure M` gives `•`. -/
lemma strSmul_semimoduleStructure (M : SemimoduleCat.{u, s} R) (r : R) (x : M) :
    @strSmul R (fun _ => M.carrier) (semimoduleStructure M) r x = r • x := by
  dsimp only [strSmul, funMap, semimoduleStructure, TypeCat.ofHom]
  change r • Pi.π (fun _ : Fin 1 => M.carrier) 0 (packFin ![x]) = r • x
  simp only [pi_π_packFin, Matrix.cons_val_zero]

/-- Every `R`-semimodule models `semimoduleTheory R`. -/
lemma semimoduleModel (M : SemimoduleCat.{u, s} R) :
    letI := semimoduleStructure M
    (fun _ : PUnit.{s + 1} => M.carrier) ⊨ semimoduleTheory R := by
  let _ := semimoduleStructure M
  have hz : strZero R (fun _ => M.carrier) = 0 := strZero_semimoduleStructure M
  have ha : ∀ x y : M, strAdd R (fun _ => M.carrier) x y = x + y :=
    strAdd_semimoduleStructure M
  have hs : ∀ (r : R) (x : M), strSmul R (fun _ => M.carrier) r x = r • x :=
    strSmul_semimoduleStructure M
  refine ⟨fun φ hφ => ?_⟩
  simp only [semimoduleTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, Set.mem_ofPred_eq] at hφ
  -- Check the 9 axiom families of `semimoduleTheory R`.
  rcases hφ with ((((h | h | h | h | h) | ⟨r, rfl⟩) | ⟨r, rfl⟩) | ⟨r, s, rfl⟩) | ⟨r, s, rfl⟩
  · -- Additive associativity
    subst h
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqAddAssoc, SemimoduleTheory.mkEq,
      realize_tAdd, realize_tVar, ha, add_assoc]
  · subst h
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqZeroAdd, SemimoduleTheory.mkEq,
      realize_tAdd, realize_tZero, realize_tVar, ha, hz, zero_add]
  · subst h
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqAddComm, SemimoduleTheory.mkEq,
      realize_tAdd, realize_tVar, ha, add_comm]
  · -- Scalar multiplication axioms
    subst h
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqOneSmul, SemimoduleTheory.mkEq,
      realize_tSmul, realize_tVar, hs, one_smul]
  · subst h
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqZeroSmul, SemimoduleTheory.mkEq,
      realize_tSmul, realize_tZero, realize_tVar, hs, hz, zero_smul]
  · refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqSmulZero, SemimoduleTheory.mkEq,
      realize_tSmul, realize_tZero, hs, hz, smul_zero]
  · refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqSmulAdd, SemimoduleTheory.mkEq,
      realize_tSmul, realize_tAdd, realize_tVar, hs, ha, smul_add]
  · refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqMulSmul, SemimoduleTheory.mkEq,
      realize_tSmul, realize_tVar, hs, mul_smul]
  · refine ConcreteCategory.hom_ext _ _ fun p => ?_
    rw [← packFin_pi_π p]
    simp only [SemimoduleTheory.eqAddSmul, SemimoduleTheory.mkEq,
      realize_tSmul, realize_tAdd, realize_tVar, hs, ha, add_smul]

/-- A model homomorphism of `T_R` preserves `strAdd`. -/
lemma modelHom_map_add {m n : (semimoduleTheory R).ModelCat (Type u)} (f : m ⟶ n)
    (x y : m.Carrier ⟨⟩) :
    f.toFun ⟨⟩ (strAdd R m.Carrier x y) = strAdd R n.Carrier (f.toFun ⟨⟩ x) (f.toFun ⟨⟩ y) := by
  have h := ConcreteCategory.congr_hom (f.map_fun' SemimoduleOp.add) (packFin ![x, y])
  simp only [types_comp_apply, pi_map_packFin] at h
  rw [strAdd, h, strAdd]
  congr 2
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- A model homomorphism of `T_R` preserves `strSmul`. -/
lemma modelHom_map_smul {m n : (semimoduleTheory R).ModelCat (Type u)} (f : m ⟶ n)
    (r : R) (x : m.Carrier ⟨⟩) :
    f.toFun ⟨⟩ (strSmul R m.Carrier r x) = strSmul R n.Carrier r (f.toFun ⟨⟩ x) := by
  have h := ConcreteCategory.congr_hom (f.map_fun' (SemimoduleOp.smul r)) (packFin ![x])
  simp only [types_comp_apply, pi_map_packFin] at h
  rw [strSmul, h, strSmul]
  congr 2
  funext i
  match i with
  | ⟨0, _⟩ => rfl

/-- Forward functor `(semimoduleTheory R).ModelCat (Type u) ⥤ SemimoduleCat.{u, s} R`. -/
noncomputable def semimoduleModelCatToSemimoduleCat :
    (semimoduleTheory R).ModelCat (Type u) ⥤ SemimoduleCat.{u, s} R where
  obj m :=
    letI := modelAddCommMonoid m
    letI := modelModule m
    SemimoduleCat.of R (m.Carrier ⟨⟩)
  map {m n} f :=
    letI := modelAddCommMonoid m
    letI := modelModule m
    letI := modelAddCommMonoid n
    letI := modelModule n
    SemimoduleCat.ofHom
      { toFun := f.toFun ⟨⟩
        map_add' := modelHom_map_add f
        map_smul' := modelHom_map_smul f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An `R`-linear map preserves all operations of `semimoduleStructure`. -/
lemma semimoduleHom_map_fun {M N : SemimoduleCat.{u, s} R} (f : M ⟶ N)
    (op : SemimoduleOp R) :
    letI := semimoduleStructure M
    letI := semimoduleStructure N
    funMap (L := semimoduleLang R) (M := fun _ => M.carrier) op ≫ TypeCat.ofHom f.hom =
      Limits.Pi.map (fun _ => TypeCat.ofHom f.hom) ≫
        funMap (L := semimoduleLang R) (M := fun _ => N.carrier) op := by
  let _ := semimoduleStructure M
  let _ := semimoduleStructure N
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  cases op with
  | zero =>
    simp only [types_comp_apply]
    exact map_zero f.hom
  | add =>
    rw [← packFin_pi_π p]
    simp only [types_comp_apply, pi_map_packFin]
    have h0 := pi_π_packFin (fun i : Fin 2 => Pi.π (fun _ : Fin 2 => M.carrier) i p) 0
    have h1 := pi_π_packFin (fun i : Fin 2 => Pi.π (fun _ : Fin 2 => M.carrier) i p) 1
    have h0' := pi_π_packFin (fun i : Fin 2 => f.hom (Pi.π (fun _ : Fin 2 => M.carrier) i p)) 0
    have h1' := pi_π_packFin (fun i : Fin 2 => f.hom (Pi.π (fun _ : Fin 2 => M.carrier) i p)) 1
    simpa only [funMap, semimoduleStructure, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
      h0, h1, h0', h1'] using map_add f.hom (Pi.π (fun _ : Fin 2 => M.carrier) 0 p)
        (Pi.π (fun _ : Fin 2 => M.carrier) 1 p)
  | smul r =>
    rw [← packFin_pi_π p]
    simp only [types_comp_apply, pi_map_packFin]
    have h0 := pi_π_packFin (fun i : Fin 1 => Pi.π (fun _ : Fin 1 => M.carrier) i p) 0
    have h0' := pi_π_packFin (fun i : Fin 1 => f.hom (Pi.π (fun _ : Fin 1 => M.carrier) i p)) 0
    simpa only [funMap, semimoduleStructure, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
      h0, h0'] using map_smul f.hom r (Pi.π (fun _ : Fin 1 => M.carrier) 0 p)

/-- Inverse functor `SemimoduleCat.{u, s} R ⥤ (semimoduleTheory R).ModelCat (Type u)`. -/
noncomputable def semimoduleCatToModelCat :
    SemimoduleCat.{u, s} R ⥤ (semimoduleTheory R).ModelCat (Type u) where
  obj M :=
    letI := semimoduleStructure M
    haveI := semimoduleModel M
    ⟨fun _ => M.carrier⟩
  map {M N} f :=
    letI := semimoduleStructure M
    letI := semimoduleStructure N
    { toFun := fun _ => TypeCat.ofHom f.hom
      map_fun' := semimoduleHom_map_fun f }
  map_id _ := Hom.ext (funext fun _ => rfl)
  map_comp _ _ := Hom.ext (funext fun _ => rfl)

/-- The identity function on a model carrier commutes with operations after round-tripping
through `SemimoduleCat R`. -/
lemma unitIso_map_fun (m : (semimoduleTheory R).ModelCat (Type u)) (op : SemimoduleOp R) :
    funMap (L := semimoduleLang R) (M := m.Carrier) op ≫ 𝟙 (m.Carrier ⟨⟩) =
      Limits.Pi.map (fun _ => 𝟙 (m.Carrier ⟨⟩)) ≫
        funMap (L := semimoduleLang R)
          (M := (semimoduleCatToModelCat.obj (semimoduleModelCatToSemimoduleCat.obj m)).Carrier)
          op := by
  dsimp only [semimoduleCatToModelCat, semimoduleModelCatToSemimoduleCat]
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  cases op with
  | zero =>
    rw [← packFin_pi_π p]
    simp only [types_comp_apply, types_id_apply, pi_map_packFin]
    have hv : (fun i : Fin 0 => Pi.π (fun _ : Fin 0 => m.Carrier ⟨⟩) i p) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [hv]
    rfl
  | add =>
    rw [← packFin_pi_π p]
    simp only [types_comp_apply, types_id_apply, pi_map_packFin]
    have h0 := pi_π_packFin (fun i : Fin 2 => Pi.π (fun _ : Fin 2 => m.Carrier ⟨⟩) i p) 0
    have h1 := pi_π_packFin (fun i : Fin 2 => Pi.π (fun _ : Fin 2 => m.Carrier ⟨⟩) i p) 1
    have hv : (fun i : Fin 2 => Pi.π (fun _ : Fin 2 => m.Carrier ⟨⟩) i p) =
        ![Pi.π (fun _ : Fin 2 => m.Carrier ⟨⟩) 0 p, Pi.π (fun _ : Fin 2 => m.Carrier ⟨⟩) 1 p] :=
      funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [← h0, ← h1] at hv
    exact congrArg (fun v => funMap (L := semimoduleLang R) (M := m.Carrier) SemimoduleOp.add
      (packFin v)) hv
  | smul r =>
    rw [← packFin_pi_π p]
    simp only [types_comp_apply, types_id_apply, pi_map_packFin]
    have h0 := pi_π_packFin (fun i : Fin 1 => Pi.π (fun _ : Fin 1 => m.Carrier ⟨⟩) i p) 0
    have hv : (fun i : Fin 1 => Pi.π (fun _ : Fin 1 => m.Carrier ⟨⟩) i p) =
        ![Pi.π (fun _ : Fin 1 => m.Carrier ⟨⟩) 0 p] :=
      funext fun i => match i with | ⟨0, _⟩ => rfl
    rw [← h0] at hv
    exact congrArg (fun v => funMap (L := semimoduleLang R) (M := m.Carrier) (SemimoduleOp.smul r)
      (packFin v)) hv

/-- Inverse direction of `unitIso_map_fun`. -/
lemma unitIso_inv_map_fun (m : (semimoduleTheory R).ModelCat (Type u))
    (op : SemimoduleOp R) :
    funMap (L := semimoduleLang R)
      (M := (semimoduleCatToModelCat.obj (semimoduleModelCatToSemimoduleCat.obj m)).Carrier) op ≫
        𝟙 (m.Carrier ⟨⟩) =
      Limits.Pi.map (fun _ => 𝟙 (m.Carrier ⟨⟩)) ≫
        funMap (L := semimoduleLang R) (M := m.Carrier) op := by
  have h := unitIso_map_fun m op
  dsimp only [semimoduleCatToModelCat, semimoduleModelCatToSemimoduleCat] at h ⊢
  rw [Category.comp_id, Limits.Pi.map_id, Category.id_comp] at h ⊢
  exact h.symm

/-- Canonical isomorphism `m ≅ semimoduleCatToModelCat (semimoduleModelCatToSemimoduleCat m)`
(the identity on underlying types and functions). -/
noncomputable def semimoduleModelCatUnitIso (m : (semimoduleTheory R).ModelCat (Type u)) :
    m ≅ semimoduleCatToModelCat.obj (semimoduleModelCatToSemimoduleCat.obj m) where
  hom := { toFun := fun _ => 𝟙 _, map_fun' := unitIso_map_fun m }
  inv := { toFun := fun _ => 𝟙 _, map_fun' := unitIso_inv_map_fun m }
  hom_inv_id := Hom.ext (funext fun _ => Category.comp_id _)
  inv_hom_id := Hom.ext (funext fun _ => Category.comp_id _)

/-- Canonical isomorphism `semimoduleModelCatToSemimoduleCat (semimoduleCatToModelCat M) ≅ M`
(the identity on underlying types and functions). -/
noncomputable def semimoduleModelCatCounitIso (M : SemimoduleCat.{u, s} R) :
    semimoduleModelCatToSemimoduleCat.obj (semimoduleCatToModelCat.obj M) ≅ M where
  hom := SemimoduleCat.Hom.mk
    { toFun := id
      map_add' := strAdd_semimoduleStructure M
      map_smul' := strSmul_semimoduleStructure M }
  inv := SemimoduleCat.Hom.mk
    { toFun := id
      map_add' := fun x y => (strAdd_semimoduleStructure M x y).symm
      map_smul' := fun r x => (strSmul_semimoduleStructure M r x).symm }
  hom_inv_id := SemimoduleCat.hom_ext (LinearMap.ext fun _ => rfl)
  inv_hom_id := SemimoduleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- **Equivalence between `Type u`-models of `T_R` and `R`-semimodules**:
`(semimoduleTheory R).ModelCat (Type u) ≌ SemimoduleCat.{u, s} R`. -/
noncomputable def semimoduleModelCatEquiv (R : Type s) [Semiring R] :
    (semimoduleTheory R).ModelCat (Type u) ≌ SemimoduleCat.{u, s} R :=
  CategoryTheory.Equivalence.mk
    semimoduleModelCatToSemimoduleCat
    semimoduleCatToModelCat
    (NatIso.ofComponents semimoduleModelCatUnitIso
      (fun _ => Hom.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))
    (NatIso.ofComponents semimoduleModelCatCounitIso
      (fun _ => SemimoduleCat.hom_ext (LinearMap.ext fun _ => rfl)))

/-- `semimoduleModelCatToSemimoduleCat` commutes strictly with the forgetful functors to
`Type u`. -/
noncomputable def semimoduleModelCatForgetIso (R : Type s) [Semiring R] :
    semimoduleModelCatToSemimoduleCat (R := R) ⋙ forget (SemimoduleCat.{u, s} R) ≅
      Theory.ModelCat.forget (T := semimoduleTheory R) (C := Type u) ⋙
        (Pi.eval (fun _ : PUnit.{s + 1} => Type u) ⟨⟩) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

end TypeModels

/-! ## Specializations: `R = ℕ` (`AddCommMonCat`) and rings / `R = ℤ` (`ModuleCat`) -/

section NatSpecialization

/-- Forward functor `SemimoduleCat.{u, 0} ℕ ⥤ AddCommMonCat.{u}`. -/
def semimoduleCatNatToAddCommMonCat : SemimoduleCat.{u, 0} ℕ ⥤ AddCommMonCat.{u} where
  obj M := AddCommMonCat.of M.carrier
  map f := AddCommMonCat.ofHom f.hom.toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inverse functor `AddCommMonCat.{u} ⥤ SemimoduleCat.{u, 0} ℕ`. -/
def addCommMonCatToSemimoduleCatNat : AddCommMonCat.{u} ⥤ SemimoduleCat.{u, 0} ℕ where
  obj M := SemimoduleCat.of ℕ M
  map f := SemimoduleCat.ofHom f.hom.toNatLinearMap
  map_id _ := SemimoduleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := SemimoduleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The identity `ℕ`-linear map between any two `Module ℕ` instances on an `AddCommMonoid`. -/
def natModuleIdHom {M : Type u} [AddCommMonoid M] (h₁ h₂ : Module ℕ M) :
    @LinearMap ℕ ℕ _ _ (RingHom.id ℕ) M M _ _ h₁ h₂ := by
  obtain rfl : h₁ = h₂ := Subsingleton.elim h₁ h₂
  exact @LinearMap.id ℕ M _ _ h₁

/-- `natModuleIdHom` acts as the identity function. -/
lemma natModuleIdHom_apply {M : Type u} [AddCommMonoid M] (h₁ h₂ : Module ℕ M) (x : M) :
    natModuleIdHom h₁ h₂ x = x := by
  obtain rfl : h₁ = h₂ := Subsingleton.elim h₁ h₂
  rfl

/-- Composing `natModuleIdHom` with its inverse gives the identity linear map. -/
lemma natModuleIdHom_comp {M : Type u} [AddCommMonoid M] (h₁ h₂ : Module ℕ M) :
    (natModuleIdHom h₂ h₁).comp (natModuleIdHom h₁ h₂) = @LinearMap.id ℕ M _ _ h₁ := by
  obtain rfl : h₁ = h₂ := Subsingleton.elim h₁ h₂
  rfl

/-- Naturality of `natModuleIdHom` for any `ℕ`-linear map. -/
lemma natModuleIdHom_naturality {M N : SemimoduleCat.{u, 0} ℕ} (f : M ⟶ N) :
    (natModuleIdHom N.isModule AddCommMonoid.toNatModule).comp f.hom =
      f.hom.toAddMonoidHom.toNatLinearMap.comp
        (natModuleIdHom M.isModule AddCommMonoid.toNatModule) :=
  DFunLike.ext _ _ fun x => by
    have hN := natModuleIdHom_apply N.isModule AddCommMonoid.toNatModule (f.hom x)
    have hM := natModuleIdHom_apply M.isModule AddCommMonoid.toNatModule x
    dsimp only [LinearMap.comp_apply, AddMonoidHom.coe_toNatLinearMap]
    rw [hN, hM]
    rfl

/-- **Equivalence `SemimoduleCat.{u, 0} ℕ ≌ AddCommMonCat.{u}`**: `ℕ`-semimodules are additive
commutative monoids. -/
def semimoduleCatNatEquivAddCommMonCat : SemimoduleCat.{u, 0} ℕ ≌ AddCommMonCat.{u} :=
  CategoryTheory.Equivalence.mk
    semimoduleCatNatToAddCommMonCat
    addCommMonCatToSemimoduleCatNat
    (NatIso.ofComponents
      (fun M =>
        { hom := SemimoduleCat.Hom.mk (natModuleIdHom M.isModule AddCommMonoid.toNatModule)
          inv := SemimoduleCat.Hom.mk (natModuleIdHom AddCommMonoid.toNatModule M.isModule)
          hom_inv_id := SemimoduleCat.hom_ext (natModuleIdHom_comp M.isModule _)
          inv_hom_id := SemimoduleCat.hom_ext (natModuleIdHom_comp _ M.isModule) })
      (fun f => SemimoduleCat.hom_ext (natModuleIdHom_naturality f)))
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))

/-- `(semimoduleTheory ℕ).ModelCat (Type u) ≌ AddCommMonCat.{u}`: models of `T_ℕ` in `Type u`
are additive commutative monoids. -/
noncomputable def semimoduleModelCatNatEquivAddCommMonCat :
    (semimoduleTheory ℕ).ModelCat (Type u) ≌ AddCommMonCat.{u} :=
  (semimoduleModelCatEquiv ℕ).trans semimoduleCatNatEquivAddCommMonCat

end NatSpecialization

section RingAndIntSpecialization

variable (R : Type s) [Ring R]

/-- Forward functor `SemimoduleCat.{u, s} R ⥤ ModuleCat.{u} R` for a ring `R`. -/
def semimoduleCatToModuleCat : SemimoduleCat.{u, s} R ⥤ ModuleCat.{u} R where
  obj M :=
    letI : AddCommGroup M.carrier := Module.addCommMonoidToAddCommGroup R
    ModuleCat.of R M.carrier
  map {M N} f :=
    letI : AddCommGroup M.carrier := Module.addCommMonoidToAddCommGroup R
    letI : AddCommGroup N.carrier := Module.addCommMonoidToAddCommGroup R
    ModuleCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inverse functor `ModuleCat.{u} R ⥤ SemimoduleCat.{u, s} R` for a ring `R`. -/
def moduleCatToSemimoduleCat : ModuleCat.{u} R ⥤ SemimoduleCat.{u, s} R where
  obj M := SemimoduleCat.of R M
  map f := SemimoduleCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Equivalence `SemimoduleCat.{u, s} R ≌ ModuleCat.{u} R`** for any ring `R`. -/
def semimoduleCatEquivModuleCat : SemimoduleCat.{u, s} R ≌ ModuleCat.{u} R :=
  CategoryTheory.Equivalence.mk
    (semimoduleCatToModuleCat R)
    (moduleCatToSemimoduleCat R)
    (NatIso.ofComponents
      (fun _ =>
        { hom := SemimoduleCat.ofHom
            { toFun := id
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          inv := SemimoduleCat.ofHom
            { toFun := id
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          hom_inv_id := SemimoduleCat.hom_ext (LinearMap.ext fun _ => rfl)
          inv_hom_id := SemimoduleCat.hom_ext (LinearMap.ext fun _ => rfl) })
      (fun _ => SemimoduleCat.hom_ext (LinearMap.ext fun _ => rfl)))
    (NatIso.ofComponents
      (fun M =>
        { hom := ModuleCat.ofHom (X := (semimoduleCatToModuleCat R).obj
              ((moduleCatToSemimoduleCat R).obj M)) (Y := M)
            { toFun := id
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom (X := M) (Y := (semimoduleCatToModuleCat R).obj
              ((moduleCatToSemimoduleCat R).obj M))
            { toFun := id
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
          inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) })
      (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

/-- **`SemimoduleCat.{u, 0} ℤ ≌ ModuleCat.{u} ℤ`**: `ℤ`-semimodules are `ℤ`-modules. -/
def semimoduleCatIntEquivModuleCat : SemimoduleCat.{u, 0} ℤ ≌ ModuleCat.{u} ℤ :=
  semimoduleCatEquivModuleCat ℤ

/-- **`SemimoduleCat.{u, 0} ℤ ≌ AddCommGrpCat.{u}`**: `ℤ`-semimodules are abelian groups, via
Mathlib's equivalence `ModuleCat ℤ ≌ AddCommGrpCat`. -/
noncomputable def semimoduleCatIntEquivAddCommGrpCat :
    SemimoduleCat.{u, 0} ℤ ≌ AddCommGrpCat.{u} :=
  semimoduleCatIntEquivModuleCat.trans (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence

/-- `(semimoduleTheory ℤ).ModelCat (Type u) ≌ ModuleCat.{u} ℤ`. -/
noncomputable def semimoduleModelCatIntEquivModuleCat :
    (semimoduleTheory ℤ).ModelCat (Type u) ≌ ModuleCat.{u} ℤ :=
  (semimoduleModelCatEquiv ℤ).trans semimoduleCatIntEquivModuleCat

/-- `(semimoduleTheory ℤ).ModelCat (Type u) ≌ AddCommGrpCat.{u}`: models of `T_ℤ` in `Type u`
are abelian groups. -/
noncomputable def semimoduleModelCatIntEquivAddCommGrpCat :
    (semimoduleTheory ℤ).ModelCat (Type u) ≌ AddCommGrpCat.{u} :=
  (semimoduleModelCatEquiv ℤ).trans semimoduleCatIntEquivAddCommGrpCat

end RingAndIntSpecialization

end UlmerBialgebras
