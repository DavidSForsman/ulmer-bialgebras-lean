module

public import Foundations.CategoryTheory.Monoidal.CommComonClosed
public import UlmerBialgebras.Implicit.Lemmas.SMonComonPresentable
public import UlmerBialgebras.Extras.UniversalAlgebra.SymmetricMonoidalClosed
public import Foundations.CategoryTheory.Presentable.CoWellPowered

/-!
# Coalgebraic examples from models of commutative theories

For a locally presentable symmetric monoidal closed category `V` (in particular, `V = T.ModelCat C`
for a commutative single-sorted algebraic theory `T` with `Fn : Type` in a braided locally
presentable cartesian closed category `C`, from
`UlmerBialgebras/Extras/UniversalAlgebra/SymmetricMonoidalClosed.lean`),
this file plugs `V` into the paper's coalgebraic local presentability results
(`UlmerBialgebras/Implicit/Lemmas/SMonComonPresentable.lean`) and the cartesian closedness of
cocommutative comonoids (`Foundations/CategoryTheory/Monoidal/CommComonClosed.lean`):

1. **Accessibility of `X ⊗ -`:** in any monoidal closed category `V`, `tensorLeft X` is a left
   adjoint, hence preserves all colimits and is `κ`-accessible for every regular cardinal `κ`
   (`tensorLeft_isCardinalAccessible_of_monoidalClosed`).
2. **Comonoids are locally presentable:** `Comon V` and `CommComon V` are locally presentable
   (`isLocallyPresentable_comon_of_monoidalClosed`,
   `isLocallyPresentable_commComon_of_monoidalClosed`), specializing to `V = T.ModelCat C`.
3. **Cocommutative comonoids are cartesian closed:** `CommComon V` carries a `MonoidalClosed`
   structure (`commComonMonoidalClosedOfLocallyPresentable`), specializing to `V = T.ModelCat C`.
4. **Named instances (`R : Type`, a commutative semiring):** for `SemimoduleCat.{u} R`,
   `AddCommMonCat.{u}` (`R = ℕ`), `AddCommGrpCat.{u}` (`R = ℤ`), and `ModuleCat.{u} ℤ`, with the
   tensor products transported from the models of `semimoduleTheory R`
   (`UlmerBialgebras/Extras/UniversalAlgebra/SymmetricMonoidalClosed.lean`), not Mathlib's, both
   `Comon V` and `CommComon V` are locally presentable and `CommComon V` is cartesian closed.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.tensorLeft_isCardinalAccessible_of_monoidalClosed`:
  `(tensorLeft X).IsCardinalAccessible κ` in any monoidal closed category.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_comon_isLocallyPresentable`,
  `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_commComon_isLocallyPresentable`:
  `Comon (T.ModelCat C)` and `CommComon (T.ModelCat C)` are locally presentable.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCatCommComonMonoidalClosed`:
  `CommComon (T.ModelCat C)` is cartesian closed.
* `UlmerBialgebras.Paper.UniversalAlgebra.semimoduleCat_comon_isLocallyPresentable`,
  `UlmerBialgebras.Paper.UniversalAlgebra.semimoduleCat_commComon_isLocallyPresentable`,
  `UlmerBialgebras.Paper.UniversalAlgebra.semimoduleCatCommComonMonoidalClosed`:
  named instances for `SemimoduleCat.{u} R` (`R : Type`), with specializations to
  `AddCommMonCat.{u}`, `AddCommGrpCat.{u}`, and `ModuleCat.{u} ℤ`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Theorem 5.11, Corollary 5.8
* [H.-E. Porst, *On categories of monoids, comonoids, and bimonoids*][Porst01062008]
-/

@[expose] public section

universe v u w

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open UlmerBialgebras UlmerBialgebras.Paper UlmerBialgebras.Paper.MSLanguage

/-! ## General results for any locally presentable symmetric monoidal closed category -/

section GeneralV

variable (V : Type (max u v)) [Category.{v} V] [MonoidalCategory.{v} V] [SymmetricCategory V]

omit [SymmetricCategory V] in
/-- In any monoidal closed category, `tensorLeft X` is a left adjoint and therefore `κ`-accessible
for every regular cardinal `κ`. -/
theorem tensorLeft_isCardinalAccessible_of_monoidalClosed [MonoidalClosed V]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (X : V) :
    (tensorLeft X).IsCardinalAccessible κ := by
  have : (tensorLeft X).IsLeftAdjoint := ⟨ihom X, ⟨ihom.adjunction X⟩⟩
  exact ⟨fun J _ _ => inferInstance⟩

/-- Comonoids in any locally presentable symmetric monoidal closed category form a locally
presentable category. -/
theorem isLocallyPresentable_comon_of_monoidalClosed [IsLocallyPresentable.{v} V]
    [MonoidalClosed V] : IsLocallyPresentable.{v} (Comon V) :=
  have : Fact Cardinal.aleph0.{v}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  ComonPresentable.isLocallyPresentable_comon V Cardinal.aleph0.{v}
    (tensorLeft_isCardinalAccessible_of_monoidalClosed V Cardinal.aleph0.{v})

/-- Cocommutative comonoids in any locally presentable symmetric monoidal closed category form a
locally presentable category. -/
theorem isLocallyPresentable_commComon_of_monoidalClosed [IsLocallyPresentable.{v} V]
    [MonoidalClosed V] : IsLocallyPresentable.{v} (CommComon V) :=
  have : Fact Cardinal.aleph0.{v}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  ComonPresentable.isLocallyPresentable_commComon V Cardinal.aleph0.{v}
    (tensorLeft_isCardinalAccessible_of_monoidalClosed V Cardinal.aleph0.{v})

/-- **Cocommutative comonoids in any locally presentable symmetric monoidal closed category form a
cartesian closed category.** The underlying monoidal structure on `CommComon V` is the cartesian
one (`CommComon.cartesianMonoidalCategory`), so `MonoidalClosed (CommComon V)` is
cartesian closedness. Because the strong generator is extracted via `Exists.choose` from local
presentability, the definitional unfolding of this instance is opaque; use it through `ihom`. -/
@[instance_reducible]
noncomputable def commComonMonoidalClosedOfLocallyPresentable [IsLocallyPresentable.{v} V]
    [MonoidalClosed V] : MonoidalClosed (CommComon V) :=
  haveI : IsLocallyPresentable.{v} (CommComon V) :=
    isLocallyPresentable_commComon_of_monoidalClosed V
  haveI : ∀ Z : V, PreservesColimitsOfSize.{v, v} (tensorLeft Z) := fun Z =>
    haveI : (tensorLeft Z).IsLeftAdjoint := ⟨ihom Z, ⟨ihom.adjunction Z⟩⟩
    inferInstance
  haveI : WellPowered.{v} (CommComon V)ᵒᵖ :=
    IsLocallyPresentable.wellPowered_op (CommComon V)
  let h := IsLocallyPresentable.exists_cardinal.{v} (CommComon V)
  haveI : Fact h.choose.IsRegular := h.choose_spec.1
  let hG := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (CommComon V) h.choose).1
    h.choose_spec.2
  haveI : ObjectProperty.Small.{v} hG.choose := hG.choose_spec.1
  UlmerBialgebras.CommComon.monoidalClosed hG.choose_spec.2.1.1

end GeneralV

/-! ## Specialization to models of a commutative single-sorted theory (`Fn : Type`) -/

section ModelCatExamples

variable {Fn : Type} {arity : Fn → ℕ}
variable (C : Type (max v w)) [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [IsLocallyPresentable.{v} C]
variable {T : (MSLanguage.single Fn arity).Theory} (hT : T.IsCommutativeIn C)

/-- For a commutative single-sorted theory `T` (`Fn : Type`) in a braided locally presentable
cartesian closed category `C`, tensoring on the left in `T.ModelCat C` is `κ`-accessible for every
regular cardinal `κ`. -/
theorem modelCat_tensorLeft_isCardinalAccessible (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (X : T.ModelCat C) :
    letI := modelCatMonoidalCategory C hT
    (tensorLeft X).IsCardinalAccessible κ := by
  let _ := modelCatMonoidalCategory C hT
  let _ := modelCatSymmetricCategory C hT
  let _ := modelCatMonoidalClosed C hT
  exact tensorLeft_isCardinalAccessible_of_monoidalClosed (T.ModelCat C) κ X

/-- Comonoids in `T.ModelCat C` form a locally presentable category. -/
theorem modelCat_comon_isLocallyPresentable :
    letI := modelCatMonoidalCategory C hT
    IsLocallyPresentable.{v} (Comon (T.ModelCat C)) := by
  let _ : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  let _ := modelCatMonoidalCategory C hT
  let _ := modelCatSymmetricCategory C hT
  let _ := modelCatMonoidalClosed C hT
  exact isLocallyPresentable_comon_of_monoidalClosed (T.ModelCat C)

/-- Cocommutative comonoids in `T.ModelCat C` form a locally presentable category. -/
theorem modelCat_commComon_isLocallyPresentable :
    letI := modelCatMonoidalCategory C hT
    letI := modelCatSymmetricCategory C hT
    IsLocallyPresentable.{v} (CommComon (T.ModelCat C)) := by
  let _ : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  let _ := modelCatMonoidalCategory C hT
  let _ := modelCatSymmetricCategory C hT
  let _ := modelCatMonoidalClosed C hT
  exact isLocallyPresentable_commComon_of_monoidalClosed (T.ModelCat C)

/-- **Cocommutative comonoids in `T.ModelCat C` form a cartesian closed category.** The underlying
monoidal structure on `CommComon (T.ModelCat C)` is the cartesian one
(`CommComon.cartesianMonoidalCategory`), so `MonoidalClosed` here is cartesian
closedness. -/
@[instance_reducible]
noncomputable def modelCatCommComonMonoidalClosed :
    letI := modelCatMonoidalCategory C hT
    letI := modelCatSymmetricCategory C hT
    MonoidalClosed (CommComon (T.ModelCat C)) :=
  letI : IsLocallyPresentable.{v} (T.ModelCat C) := singleSorted_isLocallyPresentable C T
  letI := modelCatMonoidalCategory C hT
  letI := modelCatSymmetricCategory C hT
  letI := modelCatMonoidalClosed C hT
  commComonMonoidalClosedOfLocallyPresentable (T.ModelCat C)

end ModelCatExamples

section ModelCatCartesianExamples

variable {Fn : Type} {arity : Fn → ℕ}
variable (C : Type (max v w)) [Category.{v} C] [CartesianMonoidalCategory C]
  [MonoidalClosed C] [IsLocallyPresentable.{v} C]
variable {T : (MSLanguage.single Fn arity).Theory} (hT : T.IsCommutativeIn C)

/-- Corollary of `modelCat_commComon_isLocallyPresentable` and `modelCatCommComonMonoidalClosed`
using the canonical braiding `BraidedCategory.ofCartesianMonoidalCategory` on `C` (dropping the
separate `[BraidedCategory C]` hypothesis). -/
theorem modelCat_commComon_locallyPresentable_and_cartesianClosed :
    letI := BraidedCategory.ofCartesianMonoidalCategory (C := C)
    letI := modelCatMonoidalCategory C hT
    letI := modelCatSymmetricCategory C hT
    IsLocallyPresentable.{v} (CommComon (T.ModelCat C)) ∧
      Nonempty (MonoidalClosed (CommComon (T.ModelCat C))) :=
  letI := BraidedCategory.ofCartesianMonoidalCategory (C := C)
  ⟨modelCat_commComon_isLocallyPresentable C hT, ⟨modelCatCommComonMonoidalClosed C hT⟩⟩

end ModelCatCartesianExamples

/-! ## Named instances: `SemimoduleCat R`, `AddCommMonCat`, `AddCommGrpCat`, `ModuleCat ℤ` -/

section NamedInstances

/-- Comonoids in `SemimoduleCat.{u} R` (for a commutative semiring `R : Type`) form a locally
presentable category. -/
theorem semimoduleCat_comon_isLocallyPresentable (R : Type) [CommSemiring R] :
    letI := semimoduleCatMonoidalCategory.{u} R
    IsLocallyPresentable.{u} (Comon (SemimoduleCat.{u} R)) := by
  let _ := semimoduleCat_isLocallyPresentable.{u} R
  let _ := semimoduleCatMonoidalCategory.{u} R
  let _ := semimoduleCatSymmetricCategory.{u} R
  let _ := semimoduleCatMonoidalClosed.{u} R
  exact isLocallyPresentable_comon_of_monoidalClosed.{u, u + 1} (SemimoduleCat.{u} R)

/-- Cocommutative comonoids in `SemimoduleCat.{u} R` (`R : Type`) form a locally presentable
category. -/
theorem semimoduleCat_commComon_isLocallyPresentable (R : Type) [CommSemiring R] :
    letI := semimoduleCatMonoidalCategory.{u} R
    letI := semimoduleCatSymmetricCategory.{u} R
    IsLocallyPresentable.{u} (CommComon (SemimoduleCat.{u} R)) := by
  let _ := semimoduleCat_isLocallyPresentable.{u} R
  let _ := semimoduleCatMonoidalCategory.{u} R
  let _ := semimoduleCatSymmetricCategory.{u} R
  let _ := semimoduleCatMonoidalClosed.{u} R
  exact isLocallyPresentable_commComon_of_monoidalClosed.{u, u + 1} (SemimoduleCat.{u} R)

/-- **Cocommutative comonoids in `SemimoduleCat.{u} R` (`R : Type`) form a cartesian closed
category.** -/
@[instance_reducible]
noncomputable def semimoduleCatCommComonMonoidalClosed (R : Type) [CommSemiring R] :
    letI := semimoduleCatMonoidalCategory.{u} R
    letI := semimoduleCatSymmetricCategory.{u} R
    MonoidalClosed (CommComon (SemimoduleCat.{u} R)) :=
  letI := semimoduleCat_isLocallyPresentable.{u} R
  letI := semimoduleCatMonoidalCategory.{u} R
  letI := semimoduleCatSymmetricCategory.{u} R
  letI := semimoduleCatMonoidalClosed.{u} R
  commComonMonoidalClosedOfLocallyPresentable.{u, u + 1} (SemimoduleCat.{u} R)

/-- `AddCommMonCat.{u}` is locally presentable (transported from `T_ℕ`-models in `Type u`). -/
theorem addCommMonCat_isLocallyPresentable : IsLocallyPresentable.{u} AddCommMonCat.{u} := by
  have : IsLocallyPresentable.{u} ((semimoduleTheory ℕ).ModelCat (Type u)) :=
    singleSorted_isLocallyPresentable.{u, u + 1} (Type u) (semimoduleTheory ℕ)
  obtain ⟨κ, hκ, hlp⟩ :=
    IsLocallyPresentable.exists_cardinal.{u} ((semimoduleTheory ℕ).ModelCat (Type u))
  exact ⟨κ, hκ, semimoduleModelCatNatEquivAddCommMonCat.{u}.isCardinalLocallyPresentable κ⟩

/-- Comonoids in `AddCommMonCat.{u}` form a locally presentable category. -/
theorem addCommMonCat_comon_isLocallyPresentable :
    letI := addCommMonCatMonoidalCategory.{u}
    IsLocallyPresentable.{u} (Comon AddCommMonCat.{u}) := by
  let _ := addCommMonCat_isLocallyPresentable.{u}
  let _ := addCommMonCatMonoidalCategory.{u}
  let _ := addCommMonCatSymmetricCategory.{u}
  let _ := addCommMonCatMonoidalClosed.{u}
  exact isLocallyPresentable_comon_of_monoidalClosed.{u, u + 1} AddCommMonCat.{u}

/-- Cocommutative comonoids in `AddCommMonCat.{u}` form a locally presentable category. -/
theorem addCommMonCat_commComon_isLocallyPresentable :
    letI := addCommMonCatMonoidalCategory.{u}
    letI := addCommMonCatSymmetricCategory.{u}
    IsLocallyPresentable.{u} (CommComon AddCommMonCat.{u}) := by
  let _ := addCommMonCat_isLocallyPresentable.{u}
  let _ := addCommMonCatMonoidalCategory.{u}
  let _ := addCommMonCatSymmetricCategory.{u}
  let _ := addCommMonCatMonoidalClosed.{u}
  exact isLocallyPresentable_commComon_of_monoidalClosed.{u, u + 1} AddCommMonCat.{u}

/-- **Cocommutative comonoids in `AddCommMonCat.{u}` form a cartesian closed category.** -/
@[instance_reducible]
noncomputable def addCommMonCatCommComonMonoidalClosed :
    letI := addCommMonCatMonoidalCategory.{u}
    letI := addCommMonCatSymmetricCategory.{u}
    MonoidalClosed (CommComon AddCommMonCat.{u}) :=
  letI := addCommMonCat_isLocallyPresentable.{u}
  letI := addCommMonCatMonoidalCategory.{u}
  letI := addCommMonCatSymmetricCategory.{u}
  letI := addCommMonCatMonoidalClosed.{u}
  commComonMonoidalClosedOfLocallyPresentable.{u, u + 1} AddCommMonCat.{u}

/-- `AddCommGrpCat.{u}` is locally presentable (transported from `T_ℤ`-models in `Type u`). -/
theorem addCommGrpCat_isLocallyPresentable : IsLocallyPresentable.{u} AddCommGrpCat.{u} := by
  have : IsLocallyPresentable.{u} ((semimoduleTheory ℤ).ModelCat (Type u)) :=
    singleSorted_isLocallyPresentable.{u, u + 1} (Type u) (semimoduleTheory ℤ)
  obtain ⟨κ, hκ, hlp⟩ :=
    IsLocallyPresentable.exists_cardinal.{u} ((semimoduleTheory ℤ).ModelCat (Type u))
  exact ⟨κ, hκ, semimoduleModelCatIntEquivAddCommGrpCat.{u}.isCardinalLocallyPresentable κ⟩

/-- Comonoids in `AddCommGrpCat.{u}` form a locally presentable category. -/
theorem addCommGrpCat_comon_isLocallyPresentable :
    letI := addCommGrpCatMonoidalCategory.{u}
    IsLocallyPresentable.{u} (Comon AddCommGrpCat.{u}) := by
  let _ := addCommGrpCat_isLocallyPresentable.{u}
  let _ := addCommGrpCatMonoidalCategory.{u}
  let _ := addCommGrpCatSymmetricCategory.{u}
  let _ := addCommGrpCatMonoidalClosed.{u}
  exact isLocallyPresentable_comon_of_monoidalClosed.{u, u + 1} AddCommGrpCat.{u}

/-- Cocommutative comonoids in `AddCommGrpCat.{u}` form a locally presentable category. -/
theorem addCommGrpCat_commComon_isLocallyPresentable :
    letI := addCommGrpCatMonoidalCategory.{u}
    letI := addCommGrpCatSymmetricCategory.{u}
    IsLocallyPresentable.{u} (CommComon AddCommGrpCat.{u}) := by
  let _ := addCommGrpCat_isLocallyPresentable.{u}
  let _ := addCommGrpCatMonoidalCategory.{u}
  let _ := addCommGrpCatSymmetricCategory.{u}
  let _ := addCommGrpCatMonoidalClosed.{u}
  exact isLocallyPresentable_commComon_of_monoidalClosed.{u, u + 1} AddCommGrpCat.{u}

/-- **Cocommutative comonoids in `AddCommGrpCat.{u}` form a cartesian closed category.** -/
@[instance_reducible]
noncomputable def addCommGrpCatCommComonMonoidalClosed :
    letI := addCommGrpCatMonoidalCategory.{u}
    letI := addCommGrpCatSymmetricCategory.{u}
    MonoidalClosed (CommComon AddCommGrpCat.{u}) :=
  letI := addCommGrpCat_isLocallyPresentable.{u}
  letI := addCommGrpCatMonoidalCategory.{u}
  letI := addCommGrpCatSymmetricCategory.{u}
  letI := addCommGrpCatMonoidalClosed.{u}
  commComonMonoidalClosedOfLocallyPresentable.{u, u + 1} AddCommGrpCat.{u}

/-- `ModuleCat.{u} ℤ` is locally presentable (transported from `T_ℤ`-models in `Type u`). -/
theorem moduleCatInt_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} ℤ) := by
  have : IsLocallyPresentable.{u} ((semimoduleTheory ℤ).ModelCat (Type u)) :=
    singleSorted_isLocallyPresentable.{u, u + 1} (Type u) (semimoduleTheory ℤ)
  obtain ⟨κ, hκ, hlp⟩ :=
    IsLocallyPresentable.exists_cardinal.{u} ((semimoduleTheory ℤ).ModelCat (Type u))
  exact ⟨κ, hκ, semimoduleModelCatIntEquivModuleCat.{u}.isCardinalLocallyPresentable κ⟩

/-- Comonoids in `ModuleCat.{u} ℤ` (with the `T_ℤ` monoidal structure) form a locally presentable
category. -/
theorem moduleCatInt_comon_isLocallyPresentable :
    letI := moduleCatIntMonoidalCategory.{u}
    IsLocallyPresentable.{u} (Comon (ModuleCat.{u} ℤ)) := by
  let _ := moduleCatInt_isLocallyPresentable.{u}
  let _ := moduleCatIntMonoidalCategory.{u}
  let _ := moduleCatIntSymmetricCategory.{u}
  let _ := moduleCatIntMonoidalClosed.{u}
  exact isLocallyPresentable_comon_of_monoidalClosed.{u, u + 1} (ModuleCat.{u} ℤ)

/-- Cocommutative comonoids in `ModuleCat.{u} ℤ` (with the `T_ℤ` symmetric monoidal structure) form
a locally presentable category. -/
theorem moduleCatInt_commComon_isLocallyPresentable :
    letI := moduleCatIntMonoidalCategory.{u}
    letI := moduleCatIntSymmetricCategory.{u}
    IsLocallyPresentable.{u} (CommComon (ModuleCat.{u} ℤ)) := by
  let _ := moduleCatInt_isLocallyPresentable.{u}
  let _ := moduleCatIntMonoidalCategory.{u}
  let _ := moduleCatIntSymmetricCategory.{u}
  let _ := moduleCatIntMonoidalClosed.{u}
  exact isLocallyPresentable_commComon_of_monoidalClosed.{u, u + 1} (ModuleCat.{u} ℤ)

/-- **Cocommutative comonoids in `ModuleCat.{u} ℤ` (with the `T_ℤ` symmetric monoidal structure)
form a cartesian closed category.** -/
@[instance_reducible]
noncomputable def moduleCatIntCommComonMonoidalClosed :
    letI := moduleCatIntMonoidalCategory.{u}
    letI := moduleCatIntSymmetricCategory.{u}
    MonoidalClosed (CommComon (ModuleCat.{u} ℤ)) :=
  letI := moduleCatInt_isLocallyPresentable.{u}
  letI := moduleCatIntMonoidalCategory.{u}
  letI := moduleCatIntSymmetricCategory.{u}
  letI := moduleCatIntMonoidalClosed.{u}
  commComonMonoidalClosedOfLocallyPresentable.{u, u + 1} (ModuleCat.{u} ℤ)

end NamedInstances

end UlmerBialgebras.Paper.UniversalAlgebra
