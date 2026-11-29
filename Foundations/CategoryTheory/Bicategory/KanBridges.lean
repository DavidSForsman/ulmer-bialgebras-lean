module

public import Mathlib.CategoryTheory.Bicategory.Kan.HasKan
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Foundations.CategoryTheory.Limits.EmptyPreserves

/-!
# Bicategorical Kan extension bridges

Relates Mathlib's `Bicategory.LeftExtension.IsAbsKan`, `Bicategory.RightExtension.IsAbsKan`,
`Bicategory.HasLeftKanExtension`, `Limits.HasTerminal (Bicategory.RightExtension k d)`, and
`LeftExtension.whisker` / `RightExtension.whisker` to elementary initiality/terminality
formulations, and records the strict-bicategory equations rewriting associators to `eqToHom`.

## Main results

* `CategoryTheory.Bicategory.nonempty_leftExtension_isAbsKan_iff`
* `CategoryTheory.Bicategory.nonempty_rightExtension_isAbsKan_iff`
* `CategoryTheory.Bicategory.hasLeftKanExtension_iff_exists_isInitial`
* `CategoryTheory.Bicategory.hasTerminal_rightExtension_iff_exists_isTerminal`
* `CategoryTheory.Bicategory.leftExtension_whisker_unit_strict`
* `CategoryTheory.Bicategory.rightExtension_whisker_counit_strict`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions 4.2, 4.4 and Corollary 4.10
-/

@[expose] public section

universe w v u

open CategoryTheory
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

section AnyBicat

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f : a ⟶ b} {g : a ⟶ c}

/-- A left extension `t` is absolute Kan iff `t` and every post-whiskering `t.whisker h` are
initial in their left-extension categories. -/
theorem nonempty_leftExtension_isAbsKan_iff (t : LeftExtension f g) :
    Nonempty t.IsAbsKan ↔
      Nonempty (Limits.IsInitial t) ∧
        ∀ ⦃x : B⦄ (h : c ⟶ x), Nonempty (Limits.IsInitial (t.whisker h)) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨⟨H.isKan⟩, fun _ h => ⟨H h⟩⟩
  · rintro ⟨_, h⟩
    exact ⟨fun {_} k => (h k).some⟩

/-- A right extension `t` is absolute Kan iff `t` and every post-whiskering `t.whisker h` are
terminal in their right-extension categories. -/
theorem nonempty_rightExtension_isAbsKan_iff (t : RightExtension f g) :
    Nonempty t.IsAbsKan ↔
      Nonempty (Limits.IsTerminal t) ∧
        ∀ ⦃x : B⦄ (h : c ⟶ x), Nonempty (Limits.IsTerminal (t.whisker h)) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨⟨H.isKan⟩, fun _ h => ⟨H h⟩⟩
  · rintro ⟨_, h⟩
    exact ⟨fun {_} k => (h k).some⟩

/-- `HasLeftKanExtension f g` holds iff `LeftExtension f g` has an initial object. -/
theorem hasLeftKanExtension_iff_exists_isInitial (f : a ⟶ b) (g : a ⟶ c) :
    HasLeftKanExtension f g ↔ ∃ t : LeftExtension f g, Nonempty (Limits.IsInitial t) := by
  constructor
  · intro _
    exact (Limits.hasInitial_iff_exists_isInitial (LeftExtension f g)).mp inferInstance
  · intro h
    exact ⟨(Limits.hasInitial_iff_exists_isInitial (LeftExtension f g)).mpr h⟩

/-- `HasTerminal (RightExtension f g)` holds iff `RightExtension f g` has a terminal object. -/
theorem hasTerminal_rightExtension_iff_exists_isTerminal (f : a ⟶ b) (g : a ⟶ c) :
    Limits.HasTerminal (RightExtension f g) ↔
      ∃ t : RightExtension f g, Nonempty (Limits.IsTerminal t) :=
  Limits.hasTerminal_iff_exists_isTerminal (RightExtension f g)

end AnyBicat

section StrictBicat

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
variable {a b c x : B} {f : a ⟶ b} {g : a ⟶ c}

/-- In a strict bicategory, the unit of `t.whisker h` is `(t.unit ▷ h) ≫ eqToHom _`. -/
theorem leftExtension_whisker_unit_strict (t : LeftExtension f g) (h : c ⟶ x) :
    (t.whisker h).unit = (t.unit ▷ h) ≫ eqToHom (Category.assoc f t.extension h) := by
  rw [LeftExtension.whisker_unit, Bicategory.Strict.associator_eqToIso]
  rfl

/-- In a strict bicategory, the counit of `t.whisker h` is `eqToHom _ ≫ (t.counit ▷ h)`. -/
theorem rightExtension_whisker_counit_strict (t : RightExtension f g) (h : c ⟶ x) :
    (t.whisker h).counit = eqToHom (Category.assoc f t.extension h).symm ≫ (t.counit ▷ h) := by
  rw [RightExtension.whisker_counit, Bicategory.Strict.associator_eqToIso]
  rfl

end StrictBicat

end CategoryTheory.Bicategory
