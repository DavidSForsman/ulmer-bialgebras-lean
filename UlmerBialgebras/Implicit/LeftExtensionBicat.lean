module

public import UlmerBialgebras.Sec3.Defs
public import UlmerBialgebras.Sec7.Defs
public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan

/-!
# Left extensions in the Mathlib bicategory

`UlmerBialgebras.LeftExt k d` is an abbreviation of Mathlib's `Bicategory.LeftExtension k d`, so
the comparison functors of this file are identities (`LeftExt.toBicat_obj`, `LeftExt.toBicat_map`).
The file restates the project's notions of Kan extension in Mathlib's terms.

## Main results

* `UlmerBialgebras.LeftExt.bicatEquiv`: the identity equivalence between `LeftExt k d` and
  Mathlib's `Bicategory.LeftExtension k d`.
* `UlmerBialgebras.LeftExt.isInitial_iff_isKan`: a left extension is initial iff its image is a Kan
  extension in Mathlib's sense.
* `UlmerBialgebras.LeftExt.isAbsoluteLeftKan_iff`: initiality of an extension and all its
  post-compositions agrees with Mathlib's `Bicategory.LeftExtension.IsAbsKan`.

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

/-- Regard a local left extension as Mathlib's bicategorical left extension. -/
def LeftExt.toBicat : LeftExt (Obj := Obj) k d ⥤ Bicategory.LeftExtension k d where
  obj L := Bicategory.LeftExtension.mk L.ext L.unit
  map α := Bicategory.LeftExtension.homMk (LeftExt.homCell α) (LeftExt.w α)

/-- Regard a Mathlib bicategorical left extension as a local left extension. -/
def LeftExt.ofBicat : Bicategory.LeftExtension k d ⥤ LeftExt (Obj := Obj) k d where
  obj L := LeftExt.mk L.extension L.unit
  map α := LeftExt.homMk α.right (Bicategory.LeftExtension.w α)

/-- The comparison `toBicat` is the identity on objects: `LeftExt k d` is Mathlib's
`Bicategory.LeftExtension k d`, and an extension has the same 1-cell and 2-cell on both sides. -/
theorem LeftExt.toBicat_obj (L : LeftExt (Obj := Obj) k d) :
    (LeftExt.toBicat k d).obj L = L := rfl

/-- The comparison `toBicat` is the identity on morphisms. -/
theorem LeftExt.toBicat_map {L L' : LeftExt (Obj := Obj) k d} (α : L ⟶ L') :
    (LeftExt.toBicat k d).map α = α :=
  LeftExt.hom_ext rfl

instance : (LeftExt.toBicat k d).Faithful where
  map_injective h := LeftExt.hom_ext (congrArg StructuredArrow.Hom.right h)

instance : (LeftExt.toBicat k d).Full where
  map_surjective α := ⟨LeftExt.homMk α.right (Bicategory.LeftExtension.w α), rfl⟩

instance : (LeftExt.toBicat k d).EssSurj where
  mem_essImage L := ⟨(LeftExt.ofBicat k d).obj L, ⟨eqToIso rfl⟩⟩

instance : (LeftExt.toBicat k d).IsEquivalence where

/-- The local and Mathlib categories of left extensions are equivalent. -/
noncomputable def LeftExt.bicatEquiv : LeftExt (Obj := Obj) k d ≌ Bicategory.LeftExtension k d :=
  (LeftExt.toBicat k d).asEquivalence

/-- Initiality of a local left extension is equivalent to Mathlib's Kan property. -/
theorem LeftExt.isInitial_iff_isKan (L : LeftExt (Obj := Obj) k d) :
    Nonempty (Limits.IsInitial L) ↔
      Nonempty (Bicategory.LeftExtension.IsKan ((LeftExt.toBicat k d).obj L)) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨isInitialObjOfFullyFaithful (LeftExt.toBicat k d)
      (fun L => ⟨(LeftExt.ofBicat k d).obj L, rfl⟩) h⟩
  · rintro ⟨h⟩
    exact ⟨isInitialOfFullyFaithful (LeftExt.toBicat k d) h⟩

/-- Translating a whiskered left extension agrees with bicategorical whiskering. -/
lemma LeftExt.toBicat_push (L : LeftExt (Obj := Obj) k d) {c' : Obj} (f : c ⟶ c') :
    (LeftExt.toBicat k (d ≫ f)).obj (L.whisker f) =
      ((LeftExt.toBicat k d).obj L).whisker f := rfl

/-- Initiality of `L` and all its post-whiskerings agrees with Mathlib's bicategorical
`Bicategory.LeftExtension.IsAbsKan`. -/
theorem LeftExt.isAbsoluteLeftKan_iff (L : LeftExt (Obj := Obj) k d) :
    (Nonempty (Limits.IsInitial L) ∧ ∀ ⦃c' : Obj⦄ (f : c ⟶ c'),
        Nonempty (Limits.IsInitial (L.whisker f))) ↔
      Nonempty (Bicategory.LeftExtension.IsAbsKan ((LeftExt.toBicat k d).obj L)) := by
  constructor
  · intro h
    classical
    refine ⟨fun f => ?_⟩
    rw [← LeftExt.toBicat_push]
    exact ((LeftExt.isInitial_iff_isKan k (d ≫ f) (L.whisker f)).mp (h.2 f)).some
  · rintro ⟨h⟩
    refine ⟨(LeftExt.isInitial_iff_isKan k d L).mpr ⟨h.isKan⟩, ?_⟩
    intro c' f
    exact (LeftExt.isInitial_iff_isKan k (d ≫ f) (L.whisker f)).mpr
      ⟨by simpa only [LeftExt.toBicat_push] using h f⟩

end UlmerBialgebras
