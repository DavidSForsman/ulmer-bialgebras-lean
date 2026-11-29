module

public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
public import Mathlib.CategoryTheory.Monad.Adjunction
public import UlmerBialgebras.Paper.Sec3Defs
public import UlmerBialgebras.Paper.Sec7Defs
public import UlmerBialgebras.Kan.ColimKan
public import Foundations.CategoryTheory.Limits.PiColimits
public import UlmerBialgebras.Kan.SiftedModel
public import UlmerBialgebras.Examples.MonEquiv
public import UlmerBialgebras.Examples.FieldEquiv
public import UlmerBialgebras.Density.AAdjointRep

/-!
# Section 4: supplementary definitions

Definitions used in the Section 4 statements: preservation of wide pushouts of regular
epimorphisms, categories where regular epimorphisms are reflexive coequalizers, and the
units of a field.

## Main results

* `UlmerBialgebras.Paper.PreservesWidePushoutsOfRegEpis`
* `UlmerBialgebras.Paper.RegEpisAreReflexiveCoequalizers`
* `UlmerBialgebras.Paper.fieldUnits`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 4
-/

@[expose] public section

universe u v w u' v' uu₁ uu₂ uu₃ s s₁ s₂ s₃

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-- A functor **preserves `K`-indexed wide pushouts of regular epimorphisms**
(Corollary 4.18 and Theorem 4.19 of [forsman2026syntactic]). -/
def PreservesWidePushoutsOfRegEpis (K : Type w) {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (F : C ⥤ D) : Prop :=
  ∀ dg : WidePushoutShape K ⥤ C,
    (∀ j, Nonempty (RegularEpi (dg.map (WidePushoutShape.Hom.init j)))) → PreservesColimit dg F

/-- Every regular epimorphism is the coequalizer of a reflexive pair. -/
def RegEpisAreReflexiveCoequalizers (C : Type u) [Category.{v} C] : Prop :=
  ∀ ⦃a b : C⦄ (f : a ⟶ b), Nonempty (RegularEpi f) →
    ∃ (r : C) (g h : r ⟶ a) (_ : IsReflexivePair g h) (w : g ≫ f = h ≫ f),
      Nonempty (IsColimit (Cofork.ofπ f w))

/-- The functor `Field → Set`, `k ↦ k*` (Corollary 4.21 of [forsman2026syntactic]). -/
def fieldUnits : FieldEx.FieldCat.{u} ⥤ Type u where
  obj k := (k.carrier)ˣ
  map f := TypeCat.ofHom (Units.map (FieldEx.FieldCat.homFn f).toMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

end UlmerBialgebras.Paper

/-! ## Corollary 6.9: sub-1-signatures and sub-theories

([forsman2026syntactic], Corollary 6.9.) -/

namespace UlmerBialgebras

end UlmerBialgebras
