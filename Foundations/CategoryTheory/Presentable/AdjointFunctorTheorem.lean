module

public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Foundations.CategoryTheory.Presentable.CoWellPowered

/-!
# Adjoint functor theorems for accessible and locally presentable categories

Two adjoint functor theorems hold without any solution set or generator hypothesis. First, an
accessible functor between accessible categories which preserves limits, out of a complete
category, is a right adjoint: by Mathlib's `SolutionSetCondition.of_isCardinalAccessible`, an
accessible functor between accessible categories satisfies the solution set condition, and the
general adjoint functor theorem applies. Second, a functor out of a locally presentable category
into a locally small category which preserves colimits is a left adjoint: a locally presentable
category is cocomplete, co-well-powered (`CategoryTheory.IsLocallyPresentable.wellPowered_op`) and
has a small strong generator, so the special adjoint functor theorem applies. Both hold for any
universes of morphisms, and each comes with its form at explicit cardinals.

## Main results

* `CategoryTheory.Functor.isRightAdjoint_of_isAccessible_of_preservesLimits`,
  `CategoryTheory.Functor.isRightAdjoint_of_isCardinalAccessible_of_preservesLimits`: the
  adjoint functor theorem for accessible functors between accessible categories;
* `CategoryTheory.Functor.isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable`,
  `CategoryTheory.Functor.isLeftAdjoint_of_preservesColimits_of_isCardinalLocallyPresentable`:
  the adjoint functor theorem for functors out of locally presentable categories.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]: the
  accessible form is Corollary 2.45 (the solution set condition) with Remark 2.46(2), and the
  converse, that adjoints between accessible categories are accessible, is Proposition 2.23.
  Theorem 1.66 is the right-adjoint criterion between locally presentable categories; the
  left-adjoint form here comes from the special adjoint functor theorem with Theorem 1.58
* [S. Mac Lane, *Categories for the Working Mathematician*][MacLane1998]
-/

@[expose] public section

universe w v v' u u'

namespace CategoryTheory.Functor

open Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An accessible functor between accessible categories which preserves limits, out of a complete
category, is a right adjoint. -/
theorem isRightAdjoint_of_isAccessible_of_preservesLimits [IsAccessibleCategory.{w} C]
    [IsAccessibleCategory.{w} D] [HasLimitsOfSize.{w, w} C] (F : C ⥤ D) [IsAccessible.{w} F]
    [PreservesLimitsOfSize.{w, w} F] : F.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition F
    (SolutionSetCondition.of_isCardinalAccessible F)

/-- A `κ''`-accessible functor from a complete `κ`-accessible category to a `κ'`-accessible
category which preserves limits is a right adjoint. -/
theorem isRightAdjoint_of_isCardinalAccessible_of_preservesLimits
    (κ κ' κ'' : Cardinal.{w}) [Fact κ.IsRegular] [Fact κ'.IsRegular] [Fact κ''.IsRegular]
    [IsCardinalAccessibleCategory C κ] [IsCardinalAccessibleCategory D κ']
    [HasLimitsOfSize.{w, w} C] (F : C ⥤ D) [F.IsCardinalAccessible κ'']
    [PreservesLimitsOfSize.{w, w} F] : F.IsRightAdjoint :=
  have : IsAccessibleCategory.{w} C := ⟨κ, inferInstance, inferInstance⟩
  have : IsAccessibleCategory.{w} D := ⟨κ', inferInstance, inferInstance⟩
  have : IsAccessible.{w} F := isAccessible_of_isCardinalAccessible F κ''
  isRightAdjoint_of_isAccessible_of_preservesLimits F

/-- A functor out of a locally presentable category into a locally small category which preserves
colimits is a left adjoint. -/
theorem isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable [IsLocallyPresentable.{w} C]
    [LocallySmall.{w} D] (F : C ⥤ D) [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint := by
  obtain ⟨κ, _, hC⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨P, _, hP, -⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).1 hC
  exact isLeftAdjoint_of_preservesColimits_of_isSeparating hP.1 F

/-- A functor out of a locally `κ`-presentable category into a locally small category which
preserves colimits is a left adjoint. -/
theorem isLeftAdjoint_of_preservesColimits_of_isCardinalLocallyPresentable (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ] [LocallySmall.{w} D] (F : C ⥤ D)
    [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint :=
  have : IsLocallyPresentable.{w} C := ⟨κ, inferInstance, inferInstance⟩
  isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable F

end CategoryTheory.Functor
