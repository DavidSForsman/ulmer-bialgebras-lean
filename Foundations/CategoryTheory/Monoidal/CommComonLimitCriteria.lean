module

public import Foundations.CategoryTheory.Monoidal.CommComonReflexive
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Binary products and terminal objects of cocommutative comonoids

In the cartesian monoidal category `CommComon V` of cocommutative comonoids (Fox's theorem,
`UlmerBialgebras.CommComon.binaryFanIsLimit`), the product of `X` and `Y` is `X ⊗ Y`, with the
pairing `Δ ≫ (f ⊗ g)`, and the terminal object is the unit. Hence:

* a binary fan `c` of `X` and `Y` is a product if and only if its comparison
  `Δ[c.pt.X] ≫ (c.fst ⊗ c.snd)` with `X ⊗ Y` is an isomorphism;
* a cocommutative comonoid is terminal if and only if its counit is an isomorphism.

## Main results

* `UlmerBialgebras.CommComon.isLimitOfIsIsoLift`, `UlmerBialgebras.CommComon.isIso_lift_of_isLimit`,
  `UlmerBialgebras.CommComon.nonempty_isLimit_iff`: the criterion for binary products.
* `UlmerBialgebras.CommComon.grp_nonempty_isLimit_iff`,
  `UlmerBialgebras.CommComon.grp_nonempty_isTerminal_iff`: the same criteria for group objects of
  `CommComon C`.
* `UlmerBialgebras.CommComon.isTerminalOfIsIsoCounit`,
  `UlmerBialgebras.CommComon.isIso_counit_of_isTerminal`,
  `UlmerBialgebras.CommComon.nonempty_isTerminal_iff`: the criterion for terminal objects.

## References

* [T. F. Fox, *Coalgebras and cartesian categories*][foxCoalgebrasCartesianCategories1976]
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.CommComon

open CategoryTheory Limits MonoidalCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-! ## Terminal objects -/

/-- The counit of a cocommutative comonoid is the underlying morphism of its unique morphism to
the trivial comonoid. -/
lemma counit_eq_toTrivial_hom (T : CategoryTheory.CommComon C) :
    ε[T.X] = (trivialIsTerminal.from T).hom.hom :=
  (IsComonHom.hom_counit (f := (trivialIsTerminal.from T).hom.hom)).symm.trans
    (Category.comp_id _)

/-- A cocommutative comonoid whose counit is invertible is terminal. -/
noncomputable def isTerminalOfIsIsoCounit (T : CategoryTheory.CommComon C)
    [IsIso ε[T.X]] : IsTerminal T := by
  let f : T ⟶ CategoryTheory.CommComon.trivial C := trivialIsTerminal.from T
  haveI : IsIso ((forgetV C).map f) := by
    change IsIso f.hom.hom
    rw [← counit_eq_toTrivial_hom]
    exact ‹IsIso ε[T.X]›
  haveI : IsIso f := isIso_of_reflects_iso f (forgetV C)
  exact trivialIsTerminal.ofIso (asIso f).symm

/-- The counit of a terminal cocommutative comonoid is invertible. -/
lemma isIso_counit_of_isTerminal {T : CategoryTheory.CommComon C} (h : IsTerminal T) :
    IsIso ε[T.X] := by
  rw [counit_eq_toTrivial_hom]
  exact Functor.map_isIso (forgetV C) (h.uniqueUpToIso trivialIsTerminal).hom

/-- **A cocommutative comonoid is terminal if and only if its counit is invertible.** -/
theorem nonempty_isTerminal_iff (T : CategoryTheory.CommComon C) :
    Nonempty (IsTerminal T) ↔ IsIso ε[T.X] :=
  ⟨fun ⟨h⟩ => isIso_counit_of_isTerminal h, fun _ => ⟨isTerminalOfIsIsoCounit T⟩⟩

/-! ## Binary products -/

variable {X Y : CategoryTheory.CommComon C}

/-- The comparison of a binary fan with `X ⊗ Y` is the underlying morphism of the lift into
`binaryFan X Y`. -/
lemma lift_hom_hom (c : BinaryFan X Y) :
    ((binaryFanIsLimit X Y).lift c).hom.hom = Δ[c.pt.X] ≫ (c.fst.hom.hom ⊗ₘ c.snd.hom.hom) :=
  rfl

/-- A binary fan of cocommutative comonoids is a product as soon as its comparison
`Δ ≫ (p ⊗ q)` with the tensor product is invertible. -/
noncomputable def isLimitOfIsIsoLift (c : BinaryFan X Y)
    (hiso : IsIso (Δ[c.pt.X] ≫ (c.fst.hom.hom ⊗ₘ c.snd.hom.hom))) : IsLimit c := by
  let lim := binaryFanIsLimit X Y
  let ℓ : c.pt ⟶ (binaryFan X Y).pt := lim.lift c
  haveI : IsIso ((forgetV C).map ℓ) := hiso
  haveI : IsIso ℓ := isIso_of_reflects_iso ℓ (forgetV C)
  exact IsLimit.ofPointIso lim

/-- The comparison of a product of cocommutative comonoids with the tensor product is
invertible. -/
lemma isIso_lift_of_isLimit {c : BinaryFan X Y} (h : IsLimit c) :
    IsIso (Δ[c.pt.X] ≫ (c.fst.hom.hom ⊗ₘ c.snd.hom.hom)) := by
  rw [← lift_hom_hom]
  have : IsIso ((binaryFanIsLimit X Y).lift c) :=
    (IsLimit.conePointUniqueUpToIso h (binaryFanIsLimit X Y)).isIso_hom
  exact Functor.map_isIso (forgetV C) ((binaryFanIsLimit X Y).lift c)

/-- **A binary fan of cocommutative comonoids is a product if and only if its comparison
`Δ ≫ (p ⊗ q)` with the tensor product is invertible.** -/
theorem nonempty_isLimit_iff (c : BinaryFan X Y) :
    Nonempty (IsLimit c) ↔ IsIso (Δ[c.pt.X] ≫ (c.fst.hom.hom ⊗ₘ c.snd.hom.hom)) :=
  ⟨fun ⟨h⟩ => isIso_lift_of_isLimit h, fun h => ⟨isLimitOfIsIsoLift c h⟩⟩

/-! ## In group objects of cocommutative comonoids -/

section Grp

variable {G H : Grp (CategoryTheory.CommComon C)}

/-- **A binary fan of group objects of `CommComon C` is a product if and only if the comparison
`Δ ≫ (p ⊗ q)` of the underlying comonoids is invertible**: `Grp.forget` creates the limits that
`CommComon C` has. -/
theorem grp_nonempty_isLimit_iff (c : BinaryFan G H) :
    Nonempty (IsLimit c) ↔
      IsIso (Δ[c.pt.X.X] ≫ (c.fst.hom.hom.hom.hom ⊗ₘ c.snd.hom.hom.hom.hom)) := by
  constructor
  · rintro ⟨h⟩
    exact isIso_lift_of_isLimit ((isLimitMapConeBinaryFanEquiv (Grp.forget _) _ _)
      (isLimitOfPreserves (Grp.forget _) (h.ofIsoLimit (isoBinaryFanMk c))))
  · intro hi
    exact ⟨(isLimitOfReflects (Grp.forget _) ((isLimitMapConeBinaryFanEquiv _ _ _).symm
      (isLimitOfIsIsoLift _ hi))).ofIsoLimit (isoBinaryFanMk c).symm⟩

/-- **A group object of `CommComon C` is terminal if and only if the counit of its underlying
comonoid is invertible.** -/
theorem grp_nonempty_isTerminal_iff (G : Grp (CategoryTheory.CommComon C)) :
    Nonempty (IsTerminal G) ↔ IsIso ε[G.X.X] := by
  constructor
  · rintro ⟨h⟩
    exact isIso_counit_of_isTerminal (h.isTerminalObj (Grp.forget _))
  · intro hi
    have : IsIso ε[((Grp.forget (CategoryTheory.CommComon C)).obj G).X] := hi
    exact ⟨IsTerminal.isTerminalOfObj (Grp.forget _) G (isTerminalOfIsIsoCounit _)⟩

end Grp

end UlmerBialgebras.CommComon
