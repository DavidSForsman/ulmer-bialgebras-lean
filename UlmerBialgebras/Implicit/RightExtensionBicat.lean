module

public import UlmerBialgebras.Sec3.Defs
public import UlmerBialgebras.Sec7.Defs
public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Right extensions in the Mathlib bicategory

`UlmerBialgebras.RightExt k d` is an abbreviation of Mathlib's `Bicategory.RightExtension k d`, so
the comparison functors of this file are identities. The file restates the project's notions of
Kan extension in Mathlib's terms.

## Main results

* `UlmerBialgebras.RightExt.bicatEquiv`: the identity equivalence between `RightExt k d` and
  Mathlib's `Bicategory.RightExtension k d`.
* `UlmerBialgebras.RightExt.isTerminal_iff_isKan`: a right extension is terminal iff its image is a
  Kan extension in Mathlib's sense.
* `UlmerBialgebras.RightExt.isAbsoluteRightKan_iff`: terminality of an extension and all its
  post-compositions agrees with Mathlib's `Bicategory.RightExtension.IsAbsKan`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 4.2 and Corollary 4.10
-/

@[expose] public section

universe u v w

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]
variable {I X c : AsBicat Obj} (k : I ⟶ X) (d : I ⟶ c)

/-- Regard a local right extension as Mathlib's bicategorical right extension. -/
def RightExt.toBicat : RightExt (Obj := Obj) k d ⥤ Bicategory.RightExtension k d where
  obj R := Bicategory.RightExtension.mk R.ext R.counit
  map α := Bicategory.RightExtension.homMk (RightExt.homCell α) (RightExt.w α)

/-- Regard a Mathlib bicategorical right extension as a local right extension. -/
def RightExt.ofBicat : Bicategory.RightExtension k d ⥤ RightExt (Obj := Obj) k d where
  obj R := RightExt.mk R.extension R.counit
  map α := RightExt.homMk α.left (Bicategory.RightExtension.w α)

/-- The comparison `toBicat` is the identity on objects: `RightExt k d` is Mathlib's
`Bicategory.RightExtension k d`, and an extension has the same 1-cell and 2-cell on both sides. -/
theorem RightExt.toBicat_obj (R : RightExt (Obj := Obj) k d) :
    (RightExt.toBicat k d).obj R = R := rfl

/-- The comparison `toBicat` is the identity on morphisms. -/
theorem RightExt.toBicat_map {R R' : RightExt (Obj := Obj) k d} (α : R ⟶ R') :
    (RightExt.toBicat k d).map α = α :=
  RightExt.hom_ext rfl

instance : (RightExt.toBicat k d).Faithful where
  map_injective h := RightExt.hom_ext (congrArg CostructuredArrow.Hom.left h)

instance : (RightExt.toBicat k d).Full where
  map_surjective α := ⟨RightExt.homMk α.left (Bicategory.RightExtension.w α), rfl⟩

instance : (RightExt.toBicat k d).EssSurj where
  mem_essImage R := ⟨(RightExt.ofBicat k d).obj R, ⟨eqToIso rfl⟩⟩

instance : (RightExt.toBicat k d).IsEquivalence where

/-- The local and Mathlib categories of right extensions are equivalent. -/
noncomputable def RightExt.bicatEquiv : RightExt (Obj := Obj) k d ≌ Bicategory.RightExtension k d :=
  (RightExt.toBicat k d).asEquivalence

/-- Terminality of a local right extension is equivalent to Mathlib's Kan property. -/
theorem RightExt.isTerminal_iff_isKan (R : RightExt (Obj := Obj) k d) :
    Nonempty (Limits.IsTerminal R) ↔
      Nonempty (Bicategory.RightExtension.IsKan ((RightExt.toBicat k d).obj R)) :=
  (Limits.IsTerminal.isTerminalIffObj (RightExt.toBicat k d) R).nonempty_congr

/-- Translating a whiskered right extension agrees with bicategorical whiskering. -/
lemma RightExt.toBicat_push (R : RightExt (Obj := Obj) k d) {c' : Obj} (f : c ⟶ c') :
    (RightExt.toBicat k (d ≫ f)).obj (R.whisker f) =
      ((RightExt.toBicat k d).obj R).whisker f := rfl

/-- Terminality of `R` and all its post-whiskerings agrees with Mathlib's bicategorical
`Bicategory.RightExtension.IsAbsKan`. -/
theorem RightExt.isAbsoluteRightKan_iff (R : RightExt (Obj := Obj) k d) :
    (Nonempty (Limits.IsTerminal R) ∧ ∀ ⦃c' : Obj⦄ (f : c ⟶ c'),
        Nonempty (Limits.IsTerminal (R.whisker f))) ↔
      Nonempty (Bicategory.RightExtension.IsAbsKan ((RightExt.toBicat k d).obj R)) := by
  constructor
  · intro h
    classical
    refine ⟨fun f => ?_⟩
    rw [← RightExt.toBicat_push]
    exact ((RightExt.isTerminal_iff_isKan k (d ≫ f) (R.whisker f)).mp (h.2 f)).some
  · rintro ⟨h⟩
    refine ⟨(RightExt.isTerminal_iff_isKan k d R).mpr ⟨h.isKan⟩, ?_⟩
    intro c' f
    exact (RightExt.isTerminal_iff_isKan k (d ≫ f) (R.whisker f)).mpr
      ⟨by simpa only [RightExt.toBicat_push] using h f⟩

end UlmerBialgebras
