module

public import Foundations.CategoryTheory.Bicategory.ProductEquiv
public import UlmerBialgebras.Sec3.Models.CatPIE

/-!
# Small products in `CAT` under `UnivLE`

Shows that `Cat.{v, max u v}` has strict products of every size `s` satisfying `UnivLE.{s, v}`
(in particular `Cat.{u, u + 1}` has strict products of every size `s ≤ u`), by shrinking the index
type into `Type v` via `HasChosenProductsOfSize.ofUnivLE` and `catHasChosenProductsOfSizeHom`.

## Main results

* `UlmerBialgebras.catHasChosenProductsOfSizeOfUnivLE`: `HasChosenProductsOfSize.{s}
  Cat.{v, max u v}` whenever `UnivLE.{s, v}`.
* `UlmerBialgebras.catHasChosenProductsOfSizeSucc`: `HasChosenProductsOfSize.{s}
  Cat.{u, u + 1}` whenever `UnivLE.{s, u}`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Remark 2.2
  and Lemma 6.10
-/

@[expose] public section

universe u v s

namespace UlmerBialgebras

open CategoryTheory

/-- **`CAT` has products of every size `s ≤ v`**: whenever `UnivLE.{s, v}`, `Cat.{v, max u v}`
has strict products indexed by `Type s` (via `Shrink.{v}`). Not an instance: an instance at a
second size would compete with `catPIEComplete` during instance search. -/
@[implicit_reducible]
noncomputable def catHasChosenProductsOfSizeOfUnivLE [UnivLE.{s, v}] :
    HasChosenProductsOfSize.{s} Cat.{v, max u v} :=
  @HasChosenProductsOfSize.ofUnivLE.{_, _, _, s, v} Cat.{v, max u v} _ _ _
    catHasChosenProductsOfSizeHom.{u, v}

/-- **`Cat.{u, u + 1}` has products of every size `s ≤ u`**: specialization of
`catHasChosenProductsOfSizeOfUnivLE` to `Cat.{u, u + 1}` (for example `ModuleCat.{u} R` or
`Type u`). Not an instance. -/
@[implicit_reducible]
noncomputable def catHasChosenProductsOfSizeSucc [UnivLE.{s, u}] :
    HasChosenProductsOfSize.{s} Cat.{u, u + 1} :=
  catHasChosenProductsOfSizeOfUnivLE.{u + 1, u, s}

end UlmerBialgebras
