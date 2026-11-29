module

public import UlmerBialgebras.Factorization.LPMonoFactorization
public import Foundations.CategoryTheory.Factorization.Malcev
public import Foundations.CategoryTheory.Factorization.RegularMathlib
public import AffineGroupSchemes.CoexactTheorem

/-!
# From Barr-exactness to Ulmer's notion of an exact category

Two notions of exactness occur in this development:

* `CategoryTheory.BarrExact`, which extends Mathlib's `CategoryTheory.Regular` and asks that every
  equivalence relation be effective;
* the paper's form (Definition 6.4): an orthogonal factorization system whose right class is the
  class of monomorphisms, stability of the left class under base change, and effectiveness of
  every internal equivalence relation (`CategoryTheory.BarrExact.of_effective`).

This file bridges the two.

## Main results

* `UlmerBialgebras.ofsMonoOfStrongEpiMono`: the (extremal epi, mono) factorization system of a
  category with strong epi-mono factorizations.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definition 6.4
* [M. Barr, *Exact categories*][Ba]
* [G. M. Kelly, *A note on relations relative to a factorization system*][Kelly1991],
  Proposition 2.2(b)
-/

@[expose] public section

universe v u

namespace UlmerBialgebras

open CategoryTheory Limits

variable (D : Type u) [Category.{v} D]

/-- **The (extremal epi, mono) factorization system of a category with strong epi-mono
factorizations.**  The right class is the class of monomorphisms and the left class is its
left orthogonal, the class of extremal epimorphisms. -/
def ofsMonoOfStrongEpiMono [HasStrongEpiMonoFactorisations D] : OFS D :=
  OFS.mk' (leftOrth (MorphismProperty.monomorphisms D)) (MorphismProperty.monomorphisms D)
    (by
      intro X Y f
      obtain ⟨F⟩ := HasStrongEpiMonoFactorisations.has_fac f
      refine ⟨F.I, F.e, F.m, ?_, ?_, F.fac⟩
      · intro c d m' hm'
        have : Mono m' := hm'
        exact OFS.orthogonal_of_strongEpi_of_mono F.e m'
      · rw [MorphismProperty.monomorphisms.iff]; infer_instance)
    (fun _ _ _ _ _ _ he hm => he _ hm)
    (leftOrth_isStableUnderRetracts _)
    MorphismProperty.IsStableUnderRetracts.monomorphisms

end UlmerBialgebras

namespace CategoryTheory
open CategoryTheory

open CategoryTheory Limits UlmerBialgebras

variable {C : Type u} [Category.{v} C]

/-- In a regular category (in the sense of Mathlib) an extremal epimorphism, i.e. a morphism
left orthogonal to all monomorphisms, is a regular epimorphism. -/
lemma isRegularEpi_of_extremalEpi [Regular C] {X Y : C} {f : X ⟶ Y} (hf : extremalEpi C f) :
    IsRegularEpi f := by
  have : StrongEpi f := strongEpi_of_leftOrth_monomorphisms hf
  infer_instance

/-- In a regular category (in the sense of Mathlib) a regular epimorphism is left orthogonal
to all monomorphisms. -/
lemma extremalEpi_of_isRegularEpi {X Y : C} (f : X ⟶ Y) [IsRegularEpi f] :
    extremalEpi C f := by
  intro c d m hm
  have : Mono m := hm
  exact OFS.orthogonal_of_strongEpi_of_mono f m

/-- In a regular category the extremal epimorphisms are exactly the regular epimorphisms. -/
lemma extremalEpi_eq_regularEpi [Regular C] :
    extremalEpi C = MorphismProperty.regularEpi C := by
  ext X Y f
  rw [MorphismProperty.regularEpi_iff]
  exact ⟨fun h => isRegularEpi_of_extremalEpi h, fun h => extremalEpi_of_isRegularEpi f⟩

end CategoryTheory
