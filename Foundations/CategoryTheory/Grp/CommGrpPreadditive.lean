module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Algebra.Group.TransferInstance

/-!
# Commutative group objects form a preadditive category

Let `C` be a cartesian monoidal category with a braiding. For commutative group objects `G` and
`H` of `C`, the morphisms `G ⟶ H` form a commutative group under the pointwise multiplication,
which uses the multiplication of `H`: Mathlib makes `H` a commutative group object of `Grp C`
(an instance in `Mathlib/CategoryTheory/Monoidal/Cartesian/Grp.lean`), so that `G ⟶ H` is a
commutative group (`CategoryTheory.Hom.commGroup`). Composition is bilinear: on the right because
any morphism `H ⟶ K` of commutative group objects is a morphism of group objects of `Grp C`, and
on the left for any morphism. So `CommGrp C` is preadditive, with the group law written additively.

## Main definitions

* `CategoryTheory.CommGrp.preadditive`: the commutative group objects of `C` form a preadditive
  category.

## Main results

* `CategoryTheory.CommGrp.hom_add`, `CategoryTheory.CommGrp.hom_zero`,
  `CategoryTheory.CommGrp.hom_neg`, `CategoryTheory.CommGrp.hom_sub`: the operations, as
  morphisms of group objects.
* `CategoryTheory.CommGrp.hom_hom_hom_add`: the sum of two morphisms, as a morphism of `C`, is the
  pointwise product.

## References

* [S. Mac Lane, *Categories for the Working Mathematician*][MacLane1998], Section VIII.2
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

namespace CommGrp

/-- **The commutative group objects of a cartesian monoidal category form a preadditive
category**: `f + g` is the pointwise product of `f` and `g`. -/
instance preadditive : Preadditive (CommGrp C) where
  homGroup _ _ := (InducedCategory.homEquiv.trans Additive.ofMul).addCommGroup
  add_comp _ _ _ f f' g := InducedCategory.hom_ext (MonObj.mul_comp f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := InducedCategory.hom_ext (MonObj.comp_mul f.hom g.hom g'.hom)

variable {G H : CommGrp C}

/-- The sum of two morphisms is their pointwise product. -/
lemma hom_add (f g : G ⟶ H) : (f + g).hom = f.hom * g.hom := rfl

/-- The zero morphism is the unit of the hom-group. -/
lemma hom_zero : (0 : G ⟶ H).hom = 1 := rfl

/-- The negative of a morphism is its pointwise inverse. -/
lemma hom_neg (f : G ⟶ H) : (-f).hom = f.hom⁻¹ := rfl

/-- The difference of two morphisms is their pointwise quotient. -/
lemma hom_sub (f g : G ⟶ H) : (f - g).hom = f.hom / g.hom := rfl

/-- The sum of two morphisms of commutative group objects, as a morphism of `C`, is their
pointwise product. -/
lemma hom_hom_hom_add (f g : G ⟶ H) :
    (f + g).hom.hom.hom = f.hom.hom.hom * g.hom.hom.hom := rfl

/-- The zero morphism of commutative group objects, as a morphism of `C`, is the unit. -/
lemma hom_hom_hom_zero : (0 : G ⟶ H).hom.hom.hom = 1 := rfl

end CommGrp

end CategoryTheory
