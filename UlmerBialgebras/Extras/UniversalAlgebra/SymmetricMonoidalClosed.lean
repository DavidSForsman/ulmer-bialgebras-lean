module

public import Foundations.CategoryTheory.Presentable.Complete
public import Foundations.CategoryTheory.UniversalAlgebra.FreeMonoidal
public import Foundations.CategoryTheory.UniversalAlgebra.SemimoduleEquiv
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Presentable.Type
public import UlmerBialgebras.Extras.UniversalAlgebra.LocallyPresentable

/-!
# Locally presentable symmetric monoidal closed categories of models of commutative theories

Let `C` be a braided locally presentable cartesian closed category and `T` a commutative
single-sorted algebraic theory over `MSLanguage.single Fn arity` with `Fn : Type` (universe `0`,
inherited from Corollary 5.8's signatures in
`UlmerBialgebras/Extras/UniversalAlgebra/LocallyPresentable.lean`).

This file assembles the commutative-theory theorem:
1. **Local presentability, colimits, and free models** (in this file, from the results of
   `UlmerBialgebras/Extras/UniversalAlgebra/LocallyPresentable.lean`):
   `T.ModelCat C` is locally presentable (`singleSorted_isLocallyPresentable`), hence cocomplete,
   and the single-sorted forgetful functor `forgetOne T C : T.ModelCat C ⥤ C` has a left adjoint
   `freeModelFunctor C T` (`freeModelAdjunction`).
2. **Symmetric monoidal closed structure on `T.ModelCat C`** (from
   `Foundations/CategoryTheory/UniversalAlgebra/Monoidal.lean`):
   `T.ModelCat C` carries a symmetric monoidal closed structure (`modelCatMonoidalCategory`,
   `modelCatSymmetricCategory`, `modelCatMonoidalClosed`) whose forgetful functor is lax braided
   (`modelCatForgetLaxBraided`), packaged in
   `commTheory_locallyPresentable_symmetricMonoidalClosed`.
3. **Transport of symmetric monoidal closed structures along equivalences** (via Mathlib's
   `Monoidal.transport`, `Monoidal.Transported.instSymmetricCategory`, and
   `MonoidalClosed.ofEquiv`): given any symmetric monoidal closed structure on `A` and an
   equivalence `e : A ≌ B`, `B` inherits `MonoidalCategory`, `SymmetricCategory`, and
   `MonoidalClosed` instances.
4. **Semimodules, commutative monoids, and abelian groups** (for `R : Type` in universe `0` and
   `C = Type u`): `SemimoduleCat.{u} R` is locally presentable for a semiring `R`
   (`semimoduleCat_isLocallyPresentable`), and for a commutative semiring `R` it carries a
   symmetric monoidal closed structure transported from `(semimoduleTheory R).ModelCat (Type u)`;
   so do `AddCommMonCat.{u}` (`R = ℕ`), `ModuleCat.{u} ℤ` and `AddCommGrpCat.{u}` (`R = ℤ`), for
   the transported tensor product, not Mathlib's. Their local presentability is proved in
   `UlmerBialgebras/Extras/UniversalAlgebra/Examples.lean`.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.singleSorted_isLocallyPresentable`: `T.ModelCat C` is
  locally presentable for `Fn : Type` and `C` locally presentable cartesian closed.
* `UlmerBialgebras.Paper.UniversalAlgebra.freeModelAdjunction`: the free-forgetful adjunction
  `freeModelFunctor C T ⊣ MSLanguage.forgetOne T C`.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCatMonoidalCategory`,
  `UlmerBialgebras.Paper.UniversalAlgebra.modelCatSymmetricCategory`,
  `UlmerBialgebras.Paper.UniversalAlgebra.modelCatMonoidalClosed`,
  `UlmerBialgebras.Paper.UniversalAlgebra.commTheory_locallyPresentable_symmetricMonoidalClosed`:
  for a commutative single-sorted theory `T` with `Fn : Type` and `C` braided locally presentable
  cartesian closed, `T.ModelCat C` is locally presentable and symmetric monoidal closed.
* `UlmerBialgebras.Paper.UniversalAlgebra.semimoduleCatMonoidalCategory`,
  `UlmerBialgebras.Paper.UniversalAlgebra.semimoduleCatSymmetricCategory`,
  `UlmerBialgebras.Paper.UniversalAlgebra.semimoduleCatMonoidalClosed`: transported symmetric
  monoidal closed structure on `SemimoduleCat.{u} R` for any commutative semiring `R : Type`,
  together with the specializations to `AddCommMonCat.{u}`, `AddCommGrpCat.{u}`, and
  `ModuleCat.{u} ℤ`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Corollary 5.8
* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale], Chapter 1
-/

@[expose] public section

universe v u w

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open UlmerBialgebras UlmerBialgebras.Paper UlmerBialgebras.Paper.MSLanguage

/-! ## Local presentability, free models, and symmetric monoidal closed structure -/

section SingleSortedSMC

variable {Fn : Type} {arity : Fn → ℕ}
variable (C : Type (max v w)) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [IsLocallyPresentable.{v} C]

/-- Equivalence between `PUnit → C` and `C`, identifying the multi-sorted carrier family of a
single-sorted language with its single underlying object in `C`. -/
def punitFunEquiv : (PUnit.{1} → C) ≌ C where
  functor := Pi.eval (fun _ : PUnit.{1} => C) ⟨⟩
  inverse :=
    { obj := fun X _ => X
      map := fun f _ => f }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by funext ⟨⟩; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := Category.comp_id _

/-- For a single-sorted theory `T` with `Fn : Type` in a locally presentable cartesian closed
category `C`, the category `T.ModelCat C` is locally presentable. -/
theorem singleSorted_isLocallyPresentable (T : (MSLanguage.single Fn arity).Theory) :
    IsLocallyPresentable.{v} (T.ModelCat C) :=
  (modelCat_isLocallyPresentable C T).1

/-- The single-sorted forgetful functor `forgetOne T C` is isomorphic to
`Theory.ModelCat.forget C T ⋙ (punitFunEquiv C).functor`. -/
noncomputable def forgetOneIsoForgetCompEval (T : (MSLanguage.single Fn arity).Theory) :
    MSLanguage.forgetOne T C ≅ Theory.ModelCat.forget C T ⋙ (punitFunEquiv C).functor :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- For a single-sorted theory `T` with `Fn : Type` in a locally presentable cartesian closed
category `C`, the forgetful functor `MSLanguage.forgetOne T C : T.ModelCat C ⥤ C` is a right
adjoint. -/
theorem singleSorted_forgetOne_isRightAdjoint (T : (MSLanguage.single Fn arity).Theory) :
    (MSLanguage.forgetOne T C).IsRightAdjoint := by
  obtain ⟨hmon⟩ := (modelCat_isLocallyPresentable C T).2.1
  have : MonadicRightAdjoint (Theory.ModelCat.forget C T) := hmon
  have : (Theory.ModelCat.forget C T ⋙ (punitFunEquiv C).functor).IsRightAdjoint :=
    inferInstance
  exact Functor.isRightAdjoint_of_iso (forgetOneIsoForgetCompEval C T).symm

/-- The free model functor `C ⥤ T.ModelCat C` left adjoint to `MSLanguage.forgetOne T C`, for
`Fn : Type` and `C` locally presentable cartesian closed. -/
noncomputable def freeModelFunctor (T : (MSLanguage.single Fn arity).Theory) :
    C ⥤ T.ModelCat C :=
  letI := singleSorted_forgetOne_isRightAdjoint C T
  (MSLanguage.forgetOne T C).leftAdjoint

/-- The free-forgetful adjunction `freeModelFunctor C T ⊣ MSLanguage.forgetOne T C`. -/
noncomputable def freeModelAdjunction (T : (MSLanguage.single Fn arity).Theory) :
    freeModelFunctor C T ⊣ MSLanguage.forgetOne T C :=
  letI := singleSorted_forgetOne_isRightAdjoint C T
  Adjunction.ofIsRightAdjoint (MSLanguage.forgetOne T C)

variable [BraidedCategory C]

/-- The monoidal category structure on `T.ModelCat C`, for a commutative single-sorted theory `T`
with `Fn : Type` in a braided locally presentable cartesian closed category `C`. -/
@[instance_reducible]
noncomputable def modelCatMonoidalCategory {T : (MSLanguage.single Fn arity).Theory}
    (hT : T.IsCommutativeIn C) : MonoidalCategory.{v} (T.ModelCat C) :=
  letI : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  letI : HasLimitsOfSize.{v, v} C := IsLocallyPresentable.hasLimitsOfSize C
  MSLanguage.ModelCat.monoidalCategory hT (freeModelAdjunction C T)

/-- The symmetric monoidal structure on `T.ModelCat C`, over `modelCatMonoidalCategory`. -/
@[instance_reducible]
noncomputable def modelCatSymmetricCategory {T : (MSLanguage.single Fn arity).Theory}
    (hT : T.IsCommutativeIn C) :
    @SymmetricCategory (T.ModelCat C) _ (modelCatMonoidalCategory C hT) :=
  letI : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  letI : HasLimitsOfSize.{v, v} C := IsLocallyPresentable.hasLimitsOfSize C
  MSLanguage.ModelCat.symmetricCategory hT (freeModelAdjunction C T)

/-- The monoidal closed structure on `T.ModelCat C`, over `modelCatMonoidalCategory`. -/
@[instance_reducible]
noncomputable def modelCatMonoidalClosed {T : (MSLanguage.single Fn arity).Theory}
    (hT : T.IsCommutativeIn C) :
    @MonoidalClosed (T.ModelCat C) _ (modelCatMonoidalCategory C hT) :=
  letI : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  letI : HasLimitsOfSize.{v, v} C := IsLocallyPresentable.hasLimitsOfSize C
  MSLanguage.ModelCat.monoidalClosed hT (freeModelAdjunction C T)

/-- The forgetful functor `MSLanguage.forgetOne T C` is lax braided for the symmetric monoidal
structure `modelCatMonoidalCategory`. -/
@[instance_reducible]
noncomputable def modelCatForgetLaxBraided {T : (MSLanguage.single Fn arity).Theory}
    (hT : T.IsCommutativeIn C) :
    letI := modelCatMonoidalCategory C hT
    letI := modelCatSymmetricCategory C hT
    (MSLanguage.forgetOne T C).LaxBraided :=
  letI : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  letI : HasLimitsOfSize.{v, v} C := IsLocallyPresentable.hasLimitsOfSize C
  MSLanguage.ModelCat.forgetLaxBraided hT (freeModelAdjunction C T)

/-- The free model functor `freeModelFunctor C T : C ⥤ T.ModelCat C` is strong monoidal from the
cartesian structure of `C` to `modelCatMonoidalCategory`. -/
@[instance_reducible]
noncomputable def freeModelMonoidal {T : (MSLanguage.single Fn arity).Theory}
    (hT : T.IsCommutativeIn C) :
    letI := modelCatMonoidalCategory C hT
    (freeModelFunctor C T).Monoidal :=
  letI : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  letI : HasLimitsOfSize.{v, v} C := IsLocallyPresentable.hasLimitsOfSize C
  MSLanguage.freeMonoidal hT (freeModelAdjunction C T)

/-- The free model functor `freeModelFunctor C T : C ⥤ T.ModelCat C` is strong symmetric monoidal
(braided) from the cartesian structure of `C` to `modelCatSymmetricCategory`. -/
@[instance_reducible]
noncomputable def freeModelBraided {T : (MSLanguage.single Fn arity).Theory}
    (hT : T.IsCommutativeIn C) :
    letI := modelCatMonoidalCategory C hT
    letI := modelCatSymmetricCategory C hT
    (freeModelFunctor C T).Braided :=
  letI : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  letI : HasLimitsOfSize.{v, v} C := IsLocallyPresentable.hasLimitsOfSize C
  MSLanguage.freeBraided hT (freeModelAdjunction C T)

/-- **Models of a commutative single-sorted theory form a locally presentable symmetric monoidal
closed category**, and the free model functor `C ⥤ T.ModelCat C` is strong symmetric monoidal.
Let `C` be a braided locally presentable cartesian closed category and `T` a commutative
single-sorted theory with `Fn : Type`. Then `T.ModelCat C` is locally presentable and carries a
symmetric monoidal closed structure for which `freeModelFunctor C T` is strong braided. -/
theorem commTheory_locallyPresentable_symmetricMonoidalClosed
    {T : (MSLanguage.single Fn arity).Theory} (hT : T.IsCommutativeIn C) :
    IsLocallyPresentable.{v} (T.ModelCat C) ∧
      ∃ (M : MonoidalCategory.{v} (T.ModelCat C))
        (S : @SymmetricCategory (T.ModelCat C) _ M),
        Nonempty (@MonoidalClosed (T.ModelCat C) _ M) ∧
        Nonempty (@Functor.Braided C _ _ _ (T.ModelCat C) _ M S.toBraidedCategory
          (freeModelFunctor C T)) :=
  ⟨singleSorted_isLocallyPresentable C T, modelCatMonoidalCategory C hT,
    modelCatSymmetricCategory C hT, ⟨modelCatMonoidalClosed C hT⟩,
    ⟨freeModelBraided C hT⟩⟩

end SingleSortedSMC

/-! ## Transport of symmetric monoidal closed structures along equivalences -/

section TransportSMC

variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{v} B]

/-- Transport a `MonoidalCategory` structure along an equivalence `e : A ≌ B`. -/
@[instance_reducible]
noncomputable def transportMonoidal [MonoidalCategory A] (e : A ≌ B) :
    MonoidalCategory.{v} B :=
  Monoidal.transport e

/-- Transport a `BraidedCategory` structure along an equivalence `e : A ≌ B`, over
`transportMonoidal e`. -/
@[instance_reducible]
noncomputable def transportBraided [MonoidalCategory A] [BraidedCategory A] (e : A ≌ B) :
    @BraidedCategory B _ (transportMonoidal e) :=
  Monoidal.Transported.instBraidedCategory e

/-- Transport a `SymmetricCategory` structure along an equivalence `e : A ≌ B`, over
`transportMonoidal e`. -/
@[instance_reducible]
noncomputable def transportSymmetric [MonoidalCategory A] [SymmetricCategory A] (e : A ≌ B) :
    @SymmetricCategory B _ (transportMonoidal e) :=
  Monoidal.Transported.instSymmetricCategory e

/-- Transport a `MonoidalClosed` structure along an equivalence `e : A ≌ B`, over
`transportMonoidal e`. -/
@[instance_reducible]
noncomputable def transportMonoidalClosed [MonoidalCategory A] [MonoidalClosed A] (e : A ≌ B) :
    @MonoidalClosed B _ (transportMonoidal e) :=
  MonoidalClosed.ofEquiv (C := Monoidal.Transported e)
    (Monoidal.equivalenceTransported e).inverse
    (Monoidal.equivalenceTransported e).symm.toAdjunction

end TransportSMC

/-! ## Semimodules, commutative monoids, and abelian groups (`R : Type`) -/

section SemimoduleExamples

/-- For any commutative semiring `R : Type`, the theory `semimoduleTheory R` is commutative in
every category `C` with finite products (by transfer from `Type v`). -/
theorem semimoduleTheory_isCommutativeIn {R : Type} [CommSemiring R]
    {C : Type u} [Category.{v} C] [HasFiniteProducts C] :
    (semimoduleTheory R).IsCommutativeIn C :=
  Theory.IsCommutativeIn.of_type semimoduleTheory_isCommutativeIn_type

/-- For any semiring `R : Type`, the category `SemimoduleCat.{u} R` is locally presentable. -/
theorem semimoduleCat_isLocallyPresentable (R : Type) [Semiring R] :
    IsLocallyPresentable.{u} (SemimoduleCat.{u} R) := by
  have : IsLocallyPresentable.{u} ((semimoduleTheory R).ModelCat (Type u)) :=
    singleSorted_isLocallyPresentable.{u, u + 1} (Type u) (semimoduleTheory R)
  obtain ⟨κ, hκ, hlp⟩ :=
    IsLocallyPresentable.exists_cardinal.{u} ((semimoduleTheory R).ModelCat (Type u))
  exact ⟨κ, hκ, (semimoduleModelCatEquiv.{0, u} R).isCardinalLocallyPresentable κ⟩

/-- The `MonoidalCategory` structure on `SemimoduleCat.{u} R` for a commutative semiring
`R : Type`, transported from `(semimoduleTheory R).ModelCat (Type u)`. -/
@[instance_reducible]
noncomputable def semimoduleCatMonoidalCategory (R : Type) [CommSemiring R] :
    MonoidalCategory.{u} (SemimoduleCat.{u} R) :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := R))
  transportMonoidal (semimoduleModelCatEquiv.{0, u} R)

/-- The `SymmetricCategory` structure on `SemimoduleCat.{u} R` for a commutative semiring
`R : Type`, over `semimoduleCatMonoidalCategory R`. -/
@[instance_reducible]
noncomputable def semimoduleCatSymmetricCategory (R : Type) [CommSemiring R] :
    @SymmetricCategory (SemimoduleCat.{u} R) _ (semimoduleCatMonoidalCategory R) :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := R))
  letI := modelCatSymmetricCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := R))
  transportSymmetric (semimoduleModelCatEquiv.{0, u} R)

/-- The `MonoidalClosed` structure on `SemimoduleCat.{u} R` for a commutative semiring
`R : Type`, over `semimoduleCatMonoidalCategory R`. -/
@[instance_reducible]
noncomputable def semimoduleCatMonoidalClosed (R : Type) [CommSemiring R] :
    @MonoidalClosed (SemimoduleCat.{u} R) _ (semimoduleCatMonoidalCategory R) :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := R))
  letI := modelCatMonoidalClosed.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := R))
  transportMonoidalClosed (semimoduleModelCatEquiv.{0, u} R)

/-- The `MonoidalCategory` structure on `AddCommMonCat.{u}`, transported from
`(semimoduleTheory ℕ).ModelCat (Type u)`. -/
@[instance_reducible]
noncomputable def addCommMonCatMonoidalCategory : MonoidalCategory.{u} AddCommMonCat.{u} :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℕ))
  transportMonoidal semimoduleModelCatNatEquivAddCommMonCat.{u}

/-- The `SymmetricCategory` structure on `AddCommMonCat.{u}`, over
`addCommMonCatMonoidalCategory`. -/
@[instance_reducible]
noncomputable def addCommMonCatSymmetricCategory :
    @SymmetricCategory AddCommMonCat.{u} _ addCommMonCatMonoidalCategory :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℕ))
  letI := modelCatSymmetricCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℕ))
  transportSymmetric semimoduleModelCatNatEquivAddCommMonCat.{u}

/-- The `MonoidalClosed` structure on `AddCommMonCat.{u}`, over
`addCommMonCatMonoidalCategory`. -/
@[instance_reducible]
noncomputable def addCommMonCatMonoidalClosed :
    @MonoidalClosed AddCommMonCat.{u} _ addCommMonCatMonoidalCategory :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℕ))
  letI := modelCatMonoidalClosed.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℕ))
  transportMonoidalClosed semimoduleModelCatNatEquivAddCommMonCat.{u}

/-- The `MonoidalCategory` structure on `AddCommGrpCat.{u}`, transported from
`(semimoduleTheory ℤ).ModelCat (Type u)`. -/
@[instance_reducible]
noncomputable def addCommGrpCatMonoidalCategory : MonoidalCategory.{u} AddCommGrpCat.{u} :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  transportMonoidal semimoduleModelCatIntEquivAddCommGrpCat.{u}

/-- The `SymmetricCategory` structure on `AddCommGrpCat.{u}`, over
`addCommGrpCatMonoidalCategory`. -/
@[instance_reducible]
noncomputable def addCommGrpCatSymmetricCategory :
    @SymmetricCategory AddCommGrpCat.{u} _ addCommGrpCatMonoidalCategory :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  letI := modelCatSymmetricCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  transportSymmetric semimoduleModelCatIntEquivAddCommGrpCat.{u}

/-- The `MonoidalClosed` structure on `AddCommGrpCat.{u}`, over
`addCommGrpCatMonoidalCategory`. -/
@[instance_reducible]
noncomputable def addCommGrpCatMonoidalClosed :
    @MonoidalClosed AddCommGrpCat.{u} _ addCommGrpCatMonoidalCategory :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  letI := modelCatMonoidalClosed.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  transportMonoidalClosed semimoduleModelCatIntEquivAddCommGrpCat.{u}

/-- The `MonoidalCategory` structure on `ModuleCat.{u} ℤ`, transported from
`(semimoduleTheory ℤ).ModelCat (Type u)`. -/
@[instance_reducible]
noncomputable def moduleCatIntMonoidalCategory : MonoidalCategory.{u} (ModuleCat.{u} ℤ) :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  transportMonoidal semimoduleModelCatIntEquivModuleCat.{u}

/-- The `SymmetricCategory` structure on `ModuleCat.{u} ℤ`, over
`moduleCatIntMonoidalCategory`. -/
@[instance_reducible]
noncomputable def moduleCatIntSymmetricCategory :
    @SymmetricCategory (ModuleCat.{u} ℤ) _ moduleCatIntMonoidalCategory :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  letI := modelCatSymmetricCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  transportSymmetric semimoduleModelCatIntEquivModuleCat.{u}

/-- The `MonoidalClosed` structure on `ModuleCat.{u} ℤ`, over
`moduleCatIntMonoidalCategory`. -/
@[instance_reducible]
noncomputable def moduleCatIntMonoidalClosed :
    @MonoidalClosed (ModuleCat.{u} ℤ) _ moduleCatIntMonoidalCategory :=
  letI := modelCatMonoidalCategory.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  letI := modelCatMonoidalClosed.{u, u + 1} (Type u)
    (semimoduleTheory_isCommutativeIn_type (R := ℤ))
  transportMonoidalClosed semimoduleModelCatIntEquivModuleCat.{u}

end SemimoduleExamples

end UlmerBialgebras.Paper.UniversalAlgebra
