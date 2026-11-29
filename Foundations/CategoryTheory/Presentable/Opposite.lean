module

public import Foundations.CategoryTheory.Presentable.PIE
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Opposites of inserters and equifiers of accessible data

The opposite of an inserter is an inserter of the opposite functors, in the reverse order:
`(Inserter F G)ᵒᵖ ≌ Inserter G.op F.op`, both sides having the same objects and the structure
morphisms reversed. The opposite of an equifier of `η θ : F ⟶ G` is the equifier of
`η.op θ.op : G.op ⟶ F.op` (`ObjectProperty.opEquivalence`). Hence the opposite of an inserter or
of an equifier is accessible when the opposites of the categories and functors involved are
accessible. A functor preserving all small limits has an opposite preserving all small colimits,
hence accessible: this is how these results apply to the categories of comodels, the opposites of
categories of models in categories whose opposites are locally presentable.

## Main results

* `CategoryTheory.Inserter.opEquiv`: the equivalence `(Inserter F G)ᵒᵖ ≌ Inserter G.op F.op`;
* `CategoryTheory.Inserter.isAccessibleCategory_op`,
  `CategoryTheory.Equifier.isAccessibleCategory_op`: the opposites of an inserter and of an
  equifier of data with accessible opposites are accessible;
* `CategoryTheory.Functor.isAccessible_op`: the opposite of a functor preserving all small limits
  is accessible.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC],
  2.72 (inserters, p. 118) and 2.76 (equifiers, p. 122)
-/

@[expose] public section

universe w v v' u u'

namespace CategoryTheory

open Opposite Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **The opposite of a functor preserving all small limits is accessible**: it preserves all
small colimits, so it is `ℵ₀`-accessible. -/
theorem Functor.isAccessible_op (F : C ⥤ D) [PreservesLimitsOfSize.{w, w} F] :
    Functor.IsAccessible.{w} F.op := by
  have : PreservesColimitsOfSize.{w, w} F.op := preservesColimitsOfSize_op F
  have : Fact Cardinal.aleph0.{w}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  exact Functor.isAccessible_of_isCardinalAccessible _ Cardinal.aleph0.{w}

namespace Inserter

variable (F G : C ⥤ D)

/-- The functor `(Inserter F G)ᵒᵖ ⥤ Inserter G.op F.op`: the same objects, with the structure
morphisms reversed. -/
@[simps]
def opFunctor : (Inserter F G)ᵒᵖ ⥤ Inserter G.op F.op where
  obj X := { obj := op X.unop.obj, hom := X.unop.hom.op }
  map f :=
    { hom := f.unop.hom.op
      comm := Quiver.Hom.unop_inj (by simp) }

/-- The functor `Inserter G.op F.op ⥤ (Inserter F G)ᵒᵖ`, inverse to `opFunctor`. -/
@[simps]
def unopFunctor : Inserter G.op F.op ⥤ (Inserter F G)ᵒᵖ where
  obj X := op { obj := X.obj.unop, hom := X.hom.unop }
  map f := Quiver.Hom.op
    { hom := f.hom.unop
      comm := Quiver.Hom.op_inj (by simpa using f.comm.symm) }

/-- **The opposite of an inserter is an inserter**:
`(Inserter F G)ᵒᵖ ≌ Inserter G.op F.op`. -/
def opEquiv : (Inserter F G)ᵒᵖ ≌ Inserter G.op F.op where
  functor := opFunctor F G
  inverse := unopFunctor F G
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := (Category.comp_id _).trans ((opFunctor F G).map_id X)

/-- **The opposite of an inserter of functors with accessible opposites, between categories with
accessible opposites, is accessible.** -/
theorem isAccessibleCategory_op [IsAccessibleCategory.{w} Cᵒᵖ]
    [IsAccessibleCategory.{w} Dᵒᵖ]
    [Functor.IsAccessible.{w} F.op] [Functor.IsAccessible.{w} G.op] :
    IsAccessibleCategory.{w} (Inserter F G)ᵒᵖ :=
  (opEquiv F G).symm.isAccessibleCategory

end Inserter

namespace Equifier

variable {F G : C ⥤ D} (η θ : F ⟶ G)

/-- The opposite of the property defining the equifier of `η, θ` defines the equifier of
`η.op, θ.op`. -/
lemma objectProperty_op :
    (objectProperty η θ).op = objectProperty (NatTrans.op η) (NatTrans.op θ) := by
  funext X
  exact propext Quiver.Hom.op_inj.eq_iff.symm

/-- **The opposite of an equifier of natural transformations between functors with accessible
opposites, between categories with accessible opposites, is accessible.** -/
theorem isAccessibleCategory_op [IsAccessibleCategory.{w} Cᵒᵖ]
    [IsAccessibleCategory.{w} Dᵒᵖ]
    [Functor.IsAccessible.{w} F.op] [Functor.IsAccessible.{w} G.op] :
    IsAccessibleCategory.{w} (Equifier η θ)ᵒᵖ := by
  have : IsAccessibleCategory.{w} (objectProperty η θ).op.FullSubcategory := by
    rw [objectProperty_op]
    infer_instance
  exact (objectProperty η θ).opEquivalence.isAccessibleCategory

end Equifier

end CategoryTheory
