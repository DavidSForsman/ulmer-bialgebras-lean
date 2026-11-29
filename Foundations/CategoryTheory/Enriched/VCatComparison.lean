module

public import Foundations.CategoryTheory.Enriched.VCat
public import Mathlib.CategoryTheory.Enriched.EnrichedCat

/-!
# Comparison with Mathlib's `EnrichedCat`

Mathlib's bicategory `EnrichedCat V` of `V`-enriched categories has as 2-cells
`EnrichedNatTrans`, which only records naturality on global elements (`out : F.forget ⟶
G.forget`).  These are *not* Kelly's `V`-natural transformations in general, which is why
`CAT_V` (`UlmerBialgebras.VCat`) is built on the stricter `VNatTrans`.

* `UlmerBialgebras.VFunctor.toEnrichedFunctor` — every `V`-functor is a Mathlib enriched
  functor.
* `UlmerBialgebras.VNatTrans.toNatTrans` — every `V`-natural transformation is an ordinary
  natural transformation of the underlying functors.  Mathlib's `EnrichedNatTrans` records
  exactly this weaker data.
The comparison is one-directional in general: a `V`-natural transformation forgets to an
ordinary natural transformation, which is exactly the data of an `EnrichedNatTrans`.  The
converse (every ordinary natural transformation is `V`-natural) is what fails in general;
Kelly's `V`-naturality is strictly stronger because it constrains all generalized elements,
not only the global ones.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Appendix A
* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched]
-/

@[expose] public section

universe w v u₁ u₂

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {A : Type u₁} [Category.{w} A] [EnrichedOrdinaryCategory V A]
  {B : Type u₂} [Category.{w} B] [EnrichedOrdinaryCategory V B]

/-- The Mathlib `V`-enriched functor underlying a `V`-functor. -/
@[simps]
def VFunctor.toEnrichedFunctor (F : VFunctor V A B) : EnrichedFunctor V A B where
  obj := F.obj
  map := F.emap
  map_id := F.emap_id
  map_comp := F.emap_comp

/-- The ordinary natural transformation underlying a `V`-natural transformation. -/
@[simps!]
def VNatTrans.toNatTrans {F G : VFunctor V A B} (α : VNatTrans F G) :
    F.toFunctor ⟶ G.toFunctor where
  app := α.app
  naturality := fun {X Y} f => α.naturality (X := X) (Y := Y) f

end UlmerBialgebras
