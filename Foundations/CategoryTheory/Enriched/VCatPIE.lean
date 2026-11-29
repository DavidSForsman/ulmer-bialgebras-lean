module

public import Foundations.CategoryTheory.Enriched.VCatProduct
public import Foundations.CategoryTheory.Enriched.VCatInserter
public import Foundations.CategoryTheory.Enriched.VCatEquifier

/-!
# `V`-CAT is PIE-complete

For a monoidal category `V` with products and equalizers of size `w`, the 2-category
`CAT_V` (`UlmerBialgebras.VCat`) of `V`-enriched categories has PIE limits of size `w`:
products (`vCatProduct`), inserters (`vCatInserter`) and equifiers (`vCatEquifier`).  No
closedness and no braiding of `V` are needed.  This is the PIE completeness result of the appendix
(Definition A.1); taking `V = Type` recovers `CAT`, and `V = Cat` gives the 2-categories.

The size is the one of `HasChosenProductsOfSize`: products are indexed by a type in the universe `w`
of the hom-sets of `V`, so that the hom-sets of the product `V`-category stay in `w`.

## Main results

* `UlmerBialgebras.vCatHasChosenProductsOfSize`: `CAT_V` has PIE limits of size `w`.
* `UlmerBialgebras.vCatPIEComplete`: consequently `CAT_V` is `PIEComplete`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Appendix A
* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched]
-/

@[expose] public section

universe w v u

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory Limits

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-- **`CAT_V` has PIE limits of size `w`**: products of a family indexed by a type in the
universe `w` of the hom-sets, inserters of parallel pairs of `V`-functors and equifiers of
parallel pairs of `V`-natural transformations. -/
noncomputable instance vCatHasChosenProductsOfSize [HasProducts.{w} V] :
    HasChosenProductsOfSize.{w} (VCat.{w, v, max u w} V) where
  prod C := vCatProduct C

/-- Products of size `0` in `CAT_V`, obtained from the products of size `w` by reindexing
along `ULift`. -/
@[implicit_reducible]
noncomputable def vCatProductDown {ι : Type} (C : ι → VCat.{w, v, max u w} V)
    [HasProducts.{w} V] : Product C :=
  Product.ofULift (vCatProduct (C := fun j : ULift.{w, 0} ι => C j.down))

/-- **`CAT_V` is PIE-complete_0**: it has products indexed by `Type`, inserters and equifiers.
The products are obtained from the products of size `w` by the `ULift` reindexing above. -/
noncomputable instance vCatPIEComplete [HasProducts.{w} V] [HasEqualizers V] :
    PIEComplete.{0} (VCat.{w, v, max u w} V) where
  prod C := vCatProductDown C
  finProd C := vCatProductDown C
  ins F G := vCatInserter F G
  equif η θ := vCatEquifier η θ

end UlmerBialgebras
