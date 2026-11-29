module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Preserving, reflecting, and having initial and terminal objects

Characterizes Mathlib's `PreservesColimit (Functor.empty.{0} A) F`,
`ReflectsColimit (Functor.empty.{0} A) F`, `PreservesLimit (Functor.empty.{0} A) F`,
`ReflectsLimit (Functor.empty.{0} A) F`, `HasInitial C`, and `HasTerminal C` directly in terms
of `Limits.IsInitial` and `Limits.IsTerminal`.

## Main results

* `CategoryTheory.Limits.preservesColimit_empty_iff`
* `CategoryTheory.Limits.preservesLimit_empty_iff`
* `CategoryTheory.Limits.reflectsColimit_empty_iff`
* `CategoryTheory.Limits.reflectsLimit_empty_iff`
* `CategoryTheory.Limits.hasInitial_iff_exists_isInitial`
* `CategoryTheory.Limits.hasTerminal_iff_exists_isTerminal`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definition 4.3
-/

@[expose] public section

namespace CategoryTheory.Limits

variable {A : Type*} [Category A] {B : Type*} [Category B]

/-- A functor preserves the colimit of the empty diagram iff it sends every initial object to an
initial object. -/
theorem preservesColimit_empty_iff (F : A ⥤ B) :
    PreservesColimit (Functor.empty.{0} A) F ↔
      ∀ a : A, Nonempty (IsInitial a) → Nonempty (IsInitial (F.obj a)) := by
  constructor
  · intro _ a ⟨ha⟩
    exact ⟨ha.isInitialObj F a⟩
  · intro h
    refine ⟨fun {c} hc => ?_⟩
    have hi : IsInitial c.pt := isColimitEmptyCoconeEquiv A c (asEmptyCocone c.pt) (Iso.refl _) hc
    exact (h c.pt ⟨hi⟩).map fun hi' =>
      isColimitEmptyCoconeEquiv B (asEmptyCocone (F.obj c.pt)) (F.mapCocone c) (Iso.refl _) hi'

/-- A functor preserves the limit of the empty diagram iff it sends every terminal object to a
terminal object. -/
theorem preservesLimit_empty_iff (F : A ⥤ B) :
    PreservesLimit (Functor.empty.{0} A) F ↔
      ∀ a : A, Nonempty (IsTerminal a) → Nonempty (IsTerminal (F.obj a)) := by
  constructor
  · intro _ a ⟨ha⟩
    exact ⟨ha.isTerminalObj F a⟩
  · intro h
    refine ⟨fun {c} hc => ?_⟩
    have ht : IsTerminal c.pt := isLimitEmptyConeEquiv A c (asEmptyCone c.pt) (Iso.refl _) hc
    exact (h c.pt ⟨ht⟩).map fun ht' =>
      isLimitEmptyConeEquiv B (asEmptyCone (F.obj c.pt)) (F.mapCone c) (Iso.refl _) ht'

/-- A functor reflects the colimit of the empty diagram iff an object is initial whenever its
image is initial. -/
theorem reflectsColimit_empty_iff (F : A ⥤ B) :
    ReflectsColimit (Functor.empty.{0} A) F ↔
      ∀ a : A, Nonempty (IsInitial (F.obj a)) → Nonempty (IsInitial a) := by
  constructor
  · intro _ a ⟨ha⟩
    exact ⟨IsInitial.isInitialOfObj F a ha⟩
  · intro h
    refine ⟨fun {c} hFc => ?_⟩
    have hi' : IsInitial (F.obj c.pt) :=
      isColimitEmptyCoconeEquiv B (F.mapCocone c) (asEmptyCocone (F.obj c.pt)) (Iso.refl _) hFc
    exact (h c.pt ⟨hi'⟩).map fun hi =>
      isColimitEmptyCoconeEquiv A (asEmptyCocone c.pt) c (Iso.refl _) hi

/-- A functor reflects the limit of the empty diagram iff an object is terminal whenever its
image is terminal. -/
theorem reflectsLimit_empty_iff (F : A ⥤ B) :
    ReflectsLimit (Functor.empty.{0} A) F ↔
      ∀ a : A, Nonempty (IsTerminal (F.obj a)) → Nonempty (IsTerminal a) := by
  constructor
  · intro _ a ⟨ha⟩
    exact ⟨IsTerminal.isTerminalOfObj F a ha⟩
  · intro h
    refine ⟨fun {c} hFc => ?_⟩
    have ht' : IsTerminal (F.obj c.pt) :=
      isLimitEmptyConeEquiv B (F.mapCone c) (asEmptyCone (F.obj c.pt)) (Iso.refl _) hFc
    exact (h c.pt ⟨ht'⟩).map fun ht =>
      isLimitEmptyConeEquiv A (asEmptyCone c.pt) c (Iso.refl _) ht

/-- A category has an initial object iff there exists an object with an `IsInitial` witness. -/
theorem hasInitial_iff_exists_isInitial (C : Type*) [Category C] :
    HasInitial C ↔ ∃ a : C, Nonempty (IsInitial a) := by
  constructor
  · intro _
    exact ⟨⊥_ C, ⟨initialIsInitial⟩⟩
  · rintro ⟨_, ⟨h⟩⟩
    exact h.hasInitial

/-- A category has a terminal object iff there exists an object with an `IsTerminal` witness. -/
theorem hasTerminal_iff_exists_isTerminal (C : Type*) [Category C] :
    HasTerminal C ↔ ∃ a : C, Nonempty (IsTerminal a) := by
  constructor
  · intro _
    exact ⟨⊤_ C, ⟨terminalIsTerminal⟩⟩
  · rintro ⟨_, ⟨h⟩⟩
    exact h.hasTerminal

end CategoryTheory.Limits
