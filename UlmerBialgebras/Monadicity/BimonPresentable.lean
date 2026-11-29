module

public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import Mathlib.CategoryTheory.Monoidal.Internal.Limits
public import UlmerBialgebras.Kan.Sifted
public import Foundations.CategoryTheory.Limits.SiftedShapes
public import Foundations.CategoryTheory.Presentable.Equivalence
public import Foundations.CategoryTheory.Presentable.PIE
public import UlmerBialgebras.Basic.InsEqCat
public import Foundations.CategoryTheory.Presentable.Complete

/-!
# Local presentability of bimonoids

`Bimon V` is defined in Mathlib as `Comon (Mon V)`, and is equivalent to `Mon (Comon V)`
(`CategoryTheory.Bimon.equivMonComon`).  The intended argument uses the second description:
`Comon V` is locally presentable and has an accessible tensor product, hence `Mon (Comon V)`
is locally presentable, hence so is `Bimon V`.

This file only records the transfer step:

* `UlmerBialgebras.isLocallyPresentable_of_equivalence` — local presentability transfers along an
  equivalence of categories.

The local presentability of `Comon V`, `Mon (Comon V)` and `Bimon V` is not formalized in
this file.

## Main results

* `UlmerBialgebras.isLocallyPresentable_of_equivalence`: local presentability transfers along an
  equivalence of categories.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 5.11
* [H.-E. Porst, *On categories of monoids, comonoids, and bimonoids*][Porst01062008]
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
-/

@[expose] public section

universe w u u'

namespace UlmerBialgebras

open CategoryTheory Limits MonoidalCategory

/-- Local presentability transfers along an equivalence of categories. -/
theorem isLocallyPresentable_of_equivalence {A : Type u} [Category.{w} A] {B : Type u'}
    [Category.{w} B] (F : A ⥤ B) [F.IsEquivalence] [IsLocallyPresentable.{w} B] :
    IsLocallyPresentable.{w} A := by
  have : IsAccessibleCategory.{w} A := F.asEquivalence.symm.isAccessibleCategory
  have : HasColimitsOfSize.{w, w} B := inferInstance
  have : HasColimitsOfSize.{w, w} A := Adjunction.has_colimits_of_equivalence F
  exact IsAccessibleCategory.isLocallyPresentable_of_hasColimits A

namespace Bimon

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

end Bimon

end UlmerBialgebras
