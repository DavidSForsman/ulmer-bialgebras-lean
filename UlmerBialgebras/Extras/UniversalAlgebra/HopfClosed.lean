module

public import UlmerBialgebras.Extras.UniversalAlgebra.Examples
public import Foundations.CategoryTheory.Presentable.ModuleCat
public import Foundations.CategoryTheory.UniversalAlgebra.SemimoduleCommGrp
public import UlmerBialgebras.Implicit.Lemmas.GrpPresentable
public import UlmerBialgebras.Extras.UniversalAlgebra.HopfRings

/-!
# Models of a commutative theory in cocommutative comonoids

Let `A` be a locally presentable symmetric monoidal closed category. The category `CommComon A` of
cocommutative comonoids in `A` is cartesian monoidal, with the tensor product of `A` as product
(Fox's theorem, `Foundations/CategoryTheory/Monoidal/CocommProducts.lean`). It is cartesian closed
and locally presentable (`UlmerBialgebras/Extras/UniversalAlgebra/Examples.lean`). So for a
commutative single-sorted theory `T` with `Fn : Type`, the category `T.ModelCat (CommComon A)` is
locally presentable and symmetric monoidal closed under the tensor product `⊠` of models
(`UlmerBialgebras/Extras/UniversalAlgebra/SymmetricMonoidalClosed.lean`).

For `T` the theory of abelian groups, the models are the commutative group objects of
`CommComon A` (`UlmerBialgebras.intSemimoduleModelEquivCommGrp`), which are the commutative and
cocommutative Hopf monoids in `A` (`UlmerBialgebras.Paper.HopfPresentable.commCocommHopfEquiv`).
Transporting along this equivalence, `GrpHopf.CommCocommHopf A` is locally presentable and
symmetric monoidal closed, and its monoids form a locally presentable category
(Theorem 5.11 (1), as in `UlmerBialgebras/Extras/UniversalAlgebra/HopfRings.lean`).

**Remark (Hopf rings).** For `A = ModuleCat k`, the monoids in `GrpHopf.CommCocommHopf A` for
the transported tensor product are the (ungraded) Hopf rings of Ravenel and Wilson (D. C. Ravenel,
W. S. Wilson, The Hopf ring for complex cobordism, J. Pure Appl. Algebra 9 (1977)). This file
does not formalize that identification.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.commComonCartesianClosed`,
  `UlmerBialgebras.Paper.UniversalAlgebra.commComon_isLocallyPresentable`: the hypotheses on
  `C = CommComon A`.
* `UlmerBialgebras.Paper.UniversalAlgebra.commComonModel_symmetricMonoidalClosed`:
  `T.ModelCat (CommComon A)` is locally presentable and symmetric monoidal closed.
* `UlmerBialgebras.Paper.UniversalAlgebra.moduleCat_commComonModel_symmetricMonoidalClosed`: the
  same over `ModuleCat k`, for a commutative ring `k`.
* `UlmerBialgebras.Paper.UniversalAlgebra.commCocommHopfEquivIntModel`:
  `GrpHopf.CommCocommHopf A ≌ (semimoduleTheory ℤ).ModelCat (CommComon A)`.
* `UlmerBialgebras.Paper.UniversalAlgebra.isLocallyPresentable_commCocommHopf_of_monoidalClosed`
  and `commCocommHopf_locallyPresentable_symmetricMonoidalClosed` (same namespace): the Hopf
  monoids in `A` form a locally presentable symmetric monoidal closed category, for
  `commCocommHopfMonoidalCategory`, `commCocommHopfSymmetricCategory` and
  `commCocommHopfMonoidalClosed`.
* `UlmerBialgebras.Paper.UniversalAlgebra.isLocallyPresentable_mon_commCocommHopf`: their monoids
  form a locally presentable category.
* `UlmerBialgebras.Paper.UniversalAlgebra.commCocommHopfFreeFunctor`,
  `commCocommHopfFreeAdjunction`, `commCocommHopfFreeBraided` (same namespace): the free Hopf
  monoid functor `CommComon A ⥤ GrpHopf.CommCocommHopf A`, left adjoint to the underlying
  cocommutative comonoid functor and strong symmetric monoidal from the cartesian product.
* `UlmerBialgebras.Paper.UniversalAlgebra.commCocommHopf_free_symmetricMonoidalClosed`: all of
  this together.
* `UlmerBialgebras.Paper.UniversalAlgebra.commCocommHopf_moduleCat_symmetricMonoidalClosed`,
  `UlmerBialgebras.Paper.UniversalAlgebra.isLocallyPresentable_mon_commCocommHopf_moduleCat`: the
  same over `ModuleCat k`, for a commutative ring `k`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 5.11,
  Section 6.3
* [T. F. Fox, *Coalgebras and cartesian categories*][foxCoalgebrasCartesianCategories1976]
-/

@[expose] public section

universe u

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open UlmerBialgebras UlmerBialgebras.Paper UlmerBialgebras.Paper.MSLanguage

section General

variable (A : Type (u + 1)) [Category.{u} A] [MonoidalCategory.{u} A] [SymmetricCategory A]
  [MonoidalClosed A] [IsLocallyPresentable.{u} A]

/-- **Cocommutative comonoids in `A` form a cartesian closed category**, for the product of Fox's
theorem (`commComonMonoidalClosedOfLocallyPresentable`). -/
@[instance_reducible]
noncomputable def commComonCartesianClosed : MonoidalClosed (CommComon A) :=
  commComonMonoidalClosedOfLocallyPresentable.{u, u + 1} A

/-- Cocommutative comonoids in `A` form a locally presentable category. -/
theorem commComon_isLocallyPresentable : IsLocallyPresentable.{u} (CommComon A) :=
  isLocallyPresentable_commComon_of_monoidalClosed.{u, u + 1} A

variable {Fn : Type} {arity : Fn → ℕ} {T : (MSLanguage.single Fn arity).Theory}

/-- **Models of a commutative theory in cocommutative comonoids.** For a locally presentable
symmetric monoidal closed category `A` and a commutative single-sorted theory `T` with `Fn : Type`,
`T.ModelCat (CommComon A)` is locally presentable and carries a symmetric monoidal closed structure,
for which the free model functor `CommComon A ⥤ T.ModelCat (CommComon A)` is strong braided. -/
theorem commComonModel_symmetricMonoidalClosed
    (hT : letI := BraidedCategory.ofCartesianMonoidalCategory (C := CommComon A)
      T.IsCommutativeIn (CommComon A)) :
    letI := BraidedCategory.ofCartesianMonoidalCategory (C := CommComon A)
    letI := commComonCartesianClosed A
    letI := commComon_isLocallyPresentable A
    IsLocallyPresentable.{u} (T.ModelCat (CommComon A)) ∧
      ∃ (M : MonoidalCategory.{u} (T.ModelCat (CommComon A)))
        (S : @SymmetricCategory (T.ModelCat (CommComon A)) _ M),
        Nonempty (@MonoidalClosed (T.ModelCat (CommComon A)) _ M) ∧
        Nonempty (@Functor.Braided (CommComon A) _ _ _ (T.ModelCat (CommComon A)) _ M
          S.toBraidedCategory (freeModelFunctor.{u, u + 1} (CommComon A) T)) :=
  letI := BraidedCategory.ofCartesianMonoidalCategory (C := CommComon A)
  letI := commComonCartesianClosed A
  letI := commComon_isLocallyPresentable A
  commTheory_locallyPresentable_symmetricMonoidalClosed.{u, u + 1} (CommComon A) hT

end General

section Field

variable (k : Type u) [CommRing k]

/-- **Abelian-group models in cocommutative coalgebras.** For a commutative ring `k`, the models of
the theory of `ℤ`-semimodules in `CommComon (ModuleCat k)` form a locally presentable symmetric
monoidal closed category. -/
theorem moduleCat_commComonModel_symmetricMonoidalClosed :
    letI := BraidedCategory.ofCartesianMonoidalCategory (C := CommComon (ModuleCat.{u} k))
    letI := commComonCartesianClosed (ModuleCat.{u} k)
    letI := commComon_isLocallyPresentable (ModuleCat.{u} k)
    IsLocallyPresentable.{u} ((semimoduleTheory ℤ).ModelCat (CommComon (ModuleCat.{u} k))) ∧
      ∃ (M : MonoidalCategory.{u}
          ((semimoduleTheory ℤ).ModelCat (CommComon (ModuleCat.{u} k))))
        (_ : @SymmetricCategory
          ((semimoduleTheory ℤ).ModelCat (CommComon (ModuleCat.{u} k))) _ M),
        Nonempty (@MonoidalClosed
          ((semimoduleTheory ℤ).ModelCat (CommComon (ModuleCat.{u} k))) _ M) := by
  let _ := BraidedCategory.ofCartesianMonoidalCategory (C := CommComon (ModuleCat.{u} k))
  obtain ⟨hlp, M, S, hc, -⟩ := commComonModel_symmetricMonoidalClosed
    (ModuleCat.{u} k) (T := semimoduleTheory ℤ) semimoduleTheory_isCommutativeIn
  exact ⟨hlp, M, S, hc⟩

end Field

/-! ## Commutative and cocommutative Hopf monoids -/

section Hopf

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

variable (A : Type (u + 1)) [Category.{u} A] [MonoidalCategory.{u} A] [SymmetricCategory A]
  [MonoidalClosed A] [IsLocallyPresentable.{u} A]

/-- **Hopf monoids as abelian-group models.** The commutative and cocommutative Hopf monoids in
`A` are equivalent to the models of the theory of `ℤ`-semimodules in `CommComon A`: the
equivalence `HopfPresentable.commCocommHopfEquiv A` with `CommGrp (CommComon A)`, followed by the
inverse of `intSemimoduleModelEquivCommGrp (CommComon A)`. -/
noncomputable def commCocommHopfEquivIntModel :
    GrpHopf.CommCocommHopf A ≌ (semimoduleTheory ℤ).ModelCat (CommComon A) :=
  (HopfPresentable.commCocommHopfEquiv A).trans
    (intSemimoduleModelEquivCommGrp (CommComon A)).symm

/-- The commutative and cocommutative Hopf monoids in `A` form a locally presentable category: the
closed case of `GrpPresentable.isLocallyPresentable_commCocommHopf`, as `X ⊗ -` is a left
adjoint. -/
theorem isLocallyPresentable_commCocommHopf_of_monoidalClosed :
    IsLocallyPresentable.{u} (GrpHopf.CommCocommHopf A) :=
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  GrpPresentable.isLocallyPresentable_commCocommHopf.{u, u + 1} A Cardinal.aleph0
    (tensorLeft_isCardinalAccessible_of_monoidalClosed.{u, u + 1} A Cardinal.aleph0)

/-- The monoidal structure on `GrpHopf.CommCocommHopf A` transported along
`commCocommHopfEquivIntModel A` from the tensor product `⊠` of models
(`modelCatMonoidalCategory`). -/
@[instance_reducible]
noncomputable def commCocommHopfMonoidalCategory :
    MonoidalCategory.{u} (GrpHopf.CommCocommHopf A) :=
  letI := commComonCartesianClosed A
  letI := commComon_isLocallyPresentable A
  letI := modelCatMonoidalCategory.{u, u + 1} (CommComon A) (T := semimoduleTheory ℤ)
    semimoduleTheory_isCommutativeIn
  transportMonoidal (commCocommHopfEquivIntModel A).symm

/-- The symmetric structure on `GrpHopf.CommCocommHopf A` over
`commCocommHopfMonoidalCategory A`, transported from `modelCatSymmetricCategory`. -/
@[instance_reducible]
noncomputable def commCocommHopfSymmetricCategory :
    @SymmetricCategory (GrpHopf.CommCocommHopf A) _ (commCocommHopfMonoidalCategory A) :=
  letI := commComonCartesianClosed A
  letI := commComon_isLocallyPresentable A
  letI := modelCatMonoidalCategory.{u, u + 1} (CommComon A) (T := semimoduleTheory ℤ)
    semimoduleTheory_isCommutativeIn
  letI := modelCatSymmetricCategory.{u, u + 1} (CommComon A) (T := semimoduleTheory ℤ)
    semimoduleTheory_isCommutativeIn
  transportSymmetric (commCocommHopfEquivIntModel A).symm

/-- The monoidal closed structure on `GrpHopf.CommCocommHopf A` over
`commCocommHopfMonoidalCategory A`, transported from `modelCatMonoidalClosed`. -/
@[instance_reducible]
noncomputable def commCocommHopfMonoidalClosed :
    @MonoidalClosed (GrpHopf.CommCocommHopf A) _ (commCocommHopfMonoidalCategory A) :=
  letI := commComonCartesianClosed A
  letI := commComon_isLocallyPresentable A
  letI := modelCatMonoidalCategory.{u, u + 1} (CommComon A) (T := semimoduleTheory ℤ)
    semimoduleTheory_isCommutativeIn
  letI := modelCatMonoidalClosed.{u, u + 1} (CommComon A) (T := semimoduleTheory ℤ)
    semimoduleTheory_isCommutativeIn
  transportMonoidalClosed (commCocommHopfEquivIntModel A).symm

/-- **Hopf monoids form a locally presentable symmetric monoidal closed category.** For a locally
presentable symmetric monoidal closed category `A`, the commutative and cocommutative Hopf monoids
in `A` form a locally presentable category with a symmetric monoidal closed structure. -/
theorem commCocommHopf_locallyPresentable_symmetricMonoidalClosed :
    IsLocallyPresentable.{u} (GrpHopf.CommCocommHopf A) ∧
      ∃ (M : MonoidalCategory.{u} (GrpHopf.CommCocommHopf A))
        (_ : @SymmetricCategory (GrpHopf.CommCocommHopf A) _ M),
        Nonempty (@MonoidalClosed (GrpHopf.CommCocommHopf A) _ M) :=
  ⟨isLocallyPresentable_commCocommHopf_of_monoidalClosed A, commCocommHopfMonoidalCategory A,
    commCocommHopfSymmetricCategory A, ⟨commCocommHopfMonoidalClosed A⟩⟩

/-- **Monoids in Hopf monoids form a locally presentable category.** For the monoidal structure
`commCocommHopfMonoidalCategory A`, Mathlib's category of monoids in the commutative and
cocommutative Hopf monoids in `A` is locally presentable (Theorem 5.11 (1) with `ex_3_20_1`). -/
theorem isLocallyPresentable_mon_commCocommHopf :
    letI := commCocommHopfMonoidalCategory A
    IsLocallyPresentable.{u} (Mon (GrpHopf.CommCocommHopf A)) := by
  let _ := commCocommHopfMonoidalCategory A
  let _ := commCocommHopfSymmetricCategory A
  let _ := commCocommHopfMonoidalClosed A
  let _ := isLocallyPresentable_commCocommHopf_of_monoidalClosed A
  let _ := preservesColimits_tensorLeft_of_closed (GrpHopf.CommCocommHopf A)
  let _ := preservesColimits_tensorRight_of_closed (GrpHopf.CommCocommHopf A)
  obtain ⟨F, G, hFG, hGF, -⟩ := ex_3_20_1.{u + 1, u} (GrpHopf.CommCocommHopf A)
  have : IsLocallyPresentable.{u} (MonEx.ThyObj.{u, u + 1} (GrpHopf.CommCocommHopf A)) :=
    (MonoidsPresentable.monEquifier_isLocallyPresentable (GrpHopf.CommCocommHopf A)).2.1
  exact (CategoryTheory.Equivalence.mk F G (eqToIso hFG.symm) (eqToIso hGF)).isLocallyPresentable

/-- The free commutative and cocommutative Hopf monoid functor `CommComon A ⥤ CommCocommHopf A`:
the free model functor of the theory of `ℤ`-semimodules (`freeModelFunctor`), followed by the
inverse of `commCocommHopfEquivIntModel A`. -/
noncomputable def commCocommHopfFreeFunctor : CommComon A ⥤ GrpHopf.CommCocommHopf A :=
  letI := commComonCartesianClosed A
  letI := commComon_isLocallyPresentable A
  freeModelFunctor.{u, u + 1} (CommComon A) (semimoduleTheory ℤ) ⋙
    (commCocommHopfEquivIntModel A).inverse

/-- The functor `(intSemimoduleModelEquivCommGrp C).inverse` commutes with the forgetful functors
to `C`: the inverse-side form of `intSemimoduleModelEquivCommGrpForgetIso`. -/
noncomputable def intSemimoduleModelEquivCommGrpInverseForgetIso (C : Type (u + 1))
    [Category.{u} C] [CartesianMonoidalCategory C] :
    (intSemimoduleModelEquivCommGrp C).inverse ⋙ forgetOne (semimoduleTheory ℤ) C ≅
      CommGrp.forget C :=
  Functor.isoWhiskerLeft _ (intSemimoduleModelEquivCommGrpForgetIso C).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (intSemimoduleModelEquivCommGrp C).counitIso _ ≪≫
    Functor.leftUnitor _

/-- The underlying cocommutative comonoid functor of `GrpHopf.CommCocommHopf A`, read through
`commCocommHopfEquivIntModel A`, is the composite `commCocommHopfToCommGrp A ⋙ CommGrp.forget`. -/
noncomputable def commCocommHopfEquivIntModelForgetIso :
    (commCocommHopfEquivIntModel A).functor ⋙ forgetOne (semimoduleTheory ℤ) (CommComon A) ≅
      GrpHopf.commCocommHopfToCommGrp A ⋙ CommGrp.forget (CommComon A) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (GrpHopf.commCocommHopfToCommGrp A)
      (intSemimoduleModelEquivCommGrpInverseForgetIso (CommComon A))

/-- **The free Hopf monoid adjunction.** `commCocommHopfFreeFunctor A` is left adjoint to the
underlying cocommutative comonoid functor `commCocommHopfToCommGrp A ⋙ CommGrp.forget`: the
free-forgetful adjunction of models (`freeModelAdjunction`) composed with
`commCocommHopfEquivIntModel A`. -/
noncomputable def commCocommHopfFreeAdjunction :
    commCocommHopfFreeFunctor A ⊣
      GrpHopf.commCocommHopfToCommGrp A ⋙ CommGrp.forget (CommComon A) :=
  letI := commComonCartesianClosed A
  letI := commComon_isLocallyPresentable A
  ((freeModelAdjunction.{u, u + 1} (CommComon A) (semimoduleTheory ℤ)).comp
    (commCocommHopfEquivIntModel A).symm.toAdjunction).ofNatIsoRight
    (commCocommHopfEquivIntModelForgetIso A)

/-- **The free Hopf monoid functor is strong symmetric monoidal.** `commCocommHopfFreeFunctor A`
is braided from the cartesian structure of `CommComon A` to `commCocommHopfSymmetricCategory A`:
the free model functor is braided (`freeModelBraided`), and so is the inverse of
`commCocommHopfEquivIntModel A` for the transported structure. -/
@[instance_reducible]
noncomputable def commCocommHopfFreeBraided :
    letI := commCocommHopfMonoidalCategory A
    letI := commCocommHopfSymmetricCategory A
    (commCocommHopfFreeFunctor A).Braided :=
  letI := commComonCartesianClosed A
  letI := commComon_isLocallyPresentable A
  letI := modelCatMonoidalCategory.{u, u + 1} (CommComon A) (T := semimoduleTheory ℤ)
    semimoduleTheory_isCommutativeIn
  letI := modelCatSymmetricCategory.{u, u + 1} (CommComon A) (T := semimoduleTheory ℤ)
    semimoduleTheory_isCommutativeIn
  letI := freeModelBraided.{u, u + 1} (CommComon A) (T := semimoduleTheory ℤ)
    semimoduleTheory_isCommutativeIn
  (inferInstance :
    (freeModelFunctor.{u, u + 1} (CommComon A) (semimoduleTheory ℤ) ⋙
      (Monoidal.equivalenceTransported (commCocommHopfEquivIntModel A).symm).functor).Braided)

/-- **Hopf monoids form a locally presentable symmetric monoidal closed category, with the free
functor strong symmetric monoidal.** For a locally presentable symmetric monoidal closed category
`A`, the commutative and cocommutative Hopf monoids in `A` form a locally presentable category with
a symmetric monoidal closed structure whose monoids form a locally presentable category, and the
free functor `commCocommHopfFreeFunctor A`, left adjoint to the underlying cocommutative comonoid
functor, is braided from the cartesian structure of `CommComon A`. -/
theorem commCocommHopf_free_symmetricMonoidalClosed :
    IsLocallyPresentable.{u} (GrpHopf.CommCocommHopf A) ∧
      ∃ (M : MonoidalCategory.{u} (GrpHopf.CommCocommHopf A))
        (S : @SymmetricCategory (GrpHopf.CommCocommHopf A) _ M)
        (F : CommComon A ⥤ GrpHopf.CommCocommHopf A),
        Nonempty (@MonoidalClosed (GrpHopf.CommCocommHopf A) _ M) ∧
        IsLocallyPresentable.{u} (@Mon (GrpHopf.CommCocommHopf A) _ M) ∧
        Nonempty (F ⊣ GrpHopf.commCocommHopfToCommGrp A ⋙ CommGrp.forget (CommComon A)) ∧
        Nonempty (@Functor.Braided (CommComon A) _ _ _ (GrpHopf.CommCocommHopf A) _ M
          S.toBraidedCategory F) :=
  ⟨isLocallyPresentable_commCocommHopf_of_monoidalClosed A, commCocommHopfMonoidalCategory A,
    commCocommHopfSymmetricCategory A, commCocommHopfFreeFunctor A,
    ⟨commCocommHopfMonoidalClosed A⟩, isLocallyPresentable_mon_commCocommHopf A,
    ⟨commCocommHopfFreeAdjunction A⟩, ⟨commCocommHopfFreeBraided A⟩⟩

end Hopf

section HopfField

variable (k : Type u) [CommRing k]

/-- **Commutative and cocommutative Hopf algebras form a locally presentable symmetric monoidal
closed category.**
For a commutative ring `k`, the commutative and cocommutative Hopf algebras over `k` form a locally
presentable category with a symmetric monoidal closed structure. -/
theorem commCocommHopf_moduleCat_symmetricMonoidalClosed :
    IsLocallyPresentable.{u} (GrpHopf.CommCocommHopf (ModuleCat.{u} k)) ∧
      ∃ (M : MonoidalCategory.{u} (GrpHopf.CommCocommHopf (ModuleCat.{u} k)))
        (_ : @SymmetricCategory (GrpHopf.CommCocommHopf (ModuleCat.{u} k)) _ M),
        Nonempty (@MonoidalClosed (GrpHopf.CommCocommHopf (ModuleCat.{u} k)) _ M) :=
  commCocommHopf_locallyPresentable_symmetricMonoidalClosed (ModuleCat.{u} k)

/-- **Monoids in commutative and cocommutative Hopf algebras form a locally presentable
category.** For a commutative ring `k` and the transported tensor product
`commCocommHopfMonoidalCategory (ModuleCat k)`, the monoids in the commutative and cocommutative
Hopf algebras over `k` form a locally presentable category. By the remark in the module doc, these
monoids are the (ungraded) Hopf rings of Ravenel and Wilson; that identification is not
formalized. -/
theorem isLocallyPresentable_mon_commCocommHopf_moduleCat :
    letI := commCocommHopfMonoidalCategory (ModuleCat.{u} k)
    IsLocallyPresentable.{u} (Mon (GrpHopf.CommCocommHopf (ModuleCat.{u} k))) :=
  isLocallyPresentable_mon_commCocommHopf (ModuleCat.{u} k)

end HopfField

end UlmerBialgebras.Paper.UniversalAlgebra
