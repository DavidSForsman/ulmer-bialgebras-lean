module

public import Foundations.CategoryTheory.Factorization.ExactCategory
public import UlmerBialgebras.Proofs.Sec5.ExactBridge
public import UlmerBialgebras.Proofs.Sec6.RegularTransfer
public import Foundations.CategoryTheory.Factorization.RegularMathlib

/-!
# Regularity and exactness: the characterizations through orthogonal factorization systems

The checked statements use Mathlib's regular categories `CategoryTheory.Regular`, Mathlib's
equivalence relations `CategoryTheory.IsEquivalenceRelation`, and the Barr-exact categories
`CategoryTheory.BarrExact` of `Foundations/CategoryTheory/Factorization/ExactCategory.lean`. The
development
works with the paper's Definition 6.4, through an orthogonal factorization system and
`UlmerBialgebras.IsEquivRel`. This
file and `Foundations/CategoryTheory/Factorization/RegularMathlib.lean` prove that the two sets of
notions agree, so that the existing proofs carry over unchanged.

## Main results

* `UlmerBialgebras.extremalEpi_iff_strongEpi`: with equalizers, a morphism is left orthogonal to all
  monomorphisms (`UlmerBialgebras.extremalEpi`) iff it is a strong epimorphism.
* `UlmerBialgebras.extremalEpi_iff_extremalEpi`: with pullbacks and equalizers as well, iff it is an
  extremal epimorphism in Mathlib's sense.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 6.4 and the paragraph after it
* [G. M. Kelly, *A note on relations relative to a factorization system*][Kelly1991],
  Proposition 2.2(b)
* [M. Barr, *Exact categories*][Ba]
-/

@[expose] public section

universe v u

namespace UlmerBialgebras

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C]

/-- With equalizers, a morphism is left orthogonal to all monomorphisms exactly when it is a
strong epimorphism. -/
lemma extremalEpi_iff_strongEpi [HasEqualizers C] {X Y : C} (f : X ⟶ Y) :
    extremalEpi C f ↔ StrongEpi f :=
  ⟨strongEpi_of_leftOrth_monomorphisms, fun _ _ _ m hm => by
    have : Mono m := hm
    exact OFS.orthogonal_of_strongEpi_of_mono f m⟩

/-- With pullbacks and equalizers, a morphism is left orthogonal to all monomorphisms exactly when
it is an extremal epimorphism in Mathlib's sense (`CategoryTheory.ExtremalEpi`). -/
lemma extremalEpi_iff_extremalEpi [HasPullbacks C] [HasEqualizers C] {X Y : C} (f : X ⟶ Y) :
    extremalEpi C f ↔ ExtremalEpi f :=
  (extremalEpi_iff_strongEpi f).trans (extremalEpi_iff_strongEpi_of_hasPullbacks f).symm

end UlmerBialgebras
