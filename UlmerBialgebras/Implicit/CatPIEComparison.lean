module

public import UlmerBialgebras.Sec3.Models.CatPIE
public import Foundations.CategoryTheory.Enriched.CatPIE

/-!
# Comparison of the ordinary and enriched constructions of PIE limits in `CAT`

The directly chosen PIE data agree with the choices induced from enrichment in `Type`.

## Main results

* `catProduct_eq_catProductOfVCat`, `catInserter_eq_catInserterOfVCat`,
  `catEquifier_eq_catEquifierOfVCat`: the equalities of choices.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Remark 2.2 and Example 2.3 (1)
-/

@[expose] public section

universe u v s

open CategoryTheory

namespace UlmerBialgebras

/-- **`catProduct` is the product of `V`-CAT** for `V = Type (max s v)`, transported to `CAT`. -/
theorem catProduct_eq_catProductOfVCat {ι : Type s} (c : ι → Cat.{max s v, max s u}) :
    catProduct c = catProductOfVCat c := rfl

/-- **`catInserter` is the inserter of `V`-CAT** for `V = Type v`, transported to `CAT`. -/
theorem catInserter_eq_catInserterOfVCat {a b : Cat.{v, max u v}} (F G : a ⟶ b) :
    catInserter F G = catInserterOfVCat F G := rfl

/-- **`catEquifier` is the equifier of `V`-CAT** for `V = Type v`, transported to `CAT`. -/
theorem catEquifier_eq_catEquifierOfVCat {a b : Cat.{v, max u v}} {F G : a ⟶ b}
    (η θ : F ⟶ G) : catEquifier η θ = catEquifierOfVCat η θ := rfl

end UlmerBialgebras
