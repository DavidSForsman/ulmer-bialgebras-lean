module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Isomorphisms over an object and `eqToHom` in a strict bicategory

In a strict bicategory `B` viewed as a category (`StrictBicategory.category`), an isomorphism
between `Over.mk up` and `Over.mk uq` in `Over c` is a pair of mutually inverse 1-cells commuting
over `c`, and `eqToHom h` is the transport `h ▸ 𝟙 a` of the identity 1-cell along `h : a = b`.

## Main results

* `CategoryTheory.Bicategory.Strict.nonempty_over_iso_iff`: characterization of
  `Nonempty (Over.mk up ≅ Over.mk uq)` in a strict bicategory.
* `CategoryTheory.Bicategory.Strict.eqToHom_eq_rec`: `eqToHom h = h ▸ 𝟙 a`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Remark 3.2 and Corollary 5.3
-/

@[expose] public section

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Strict

variable {B : Type u} [Bicategory.{w, v} B]

/-- `eqToHom h` agrees with transporting the identity 1-cell along `h : a = b`. -/
theorem eqToHom_eq_rec {a b : B} (h : a = b) :
    (eqToHom h : a ⟶ b) = h ▸ 𝟙 a := by
  subst h
  rfl

variable [Strict B]

/-- An isomorphism in `Over c` (with `B` viewed as a category via `StrictBicategory.category`)
is a pair of mutually inverse 1-cells commuting over `c`. -/
theorem nonempty_over_iso_iff {p q c : B} (up : p ⟶ c) (uq : q ⟶ c) :
    Nonempty (Over.mk up ≅ Over.mk uq) ↔
      ∃ (φ : p ⟶ q) (ψ : q ⟶ p), φ ≫ ψ = 𝟙 p ∧ ψ ≫ φ = 𝟙 q ∧ φ ≫ uq = up := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.left, e.inv.left, congr($(e.hom_inv_id).left),
      congr($(e.inv_hom_id).left), Over.w e.hom⟩
  · rintro ⟨φ, ψ, h₁, h₂, h₃⟩
    exact ⟨Over.isoMk ⟨φ, ψ, h₁, h₂⟩ h₃⟩

end CategoryTheory.Bicategory.Strict
