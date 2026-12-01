module

public import UlmerBialgebras.Sec4.Kan.Kan
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Definition 4.1 against Mathlib

The paper's subterminal and quotient initial objects (Definition 4.1) are Mathlib's subterminal
objects (`CategoryTheory.IsSubterminal`) in `C` and in `Cᵒᵖ`. `Subterminal` is an abbreviation for
`IsSubterminal`; `quotientInitial_iff` bridges `QuotientInitial` to `IsSubterminal (op a)`. The
bridges for Definition 4.3 live in `Foundations.CategoryTheory.Limits.EmptyPreserves`.

## Main results

* `UlmerBialgebras.subterminal_iff_isSubterminal`, `UlmerBialgebras.quotientInitial_iff`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 4.1
-/

@[expose] public section

namespace UlmerBialgebras

open CategoryTheory Limits Opposite

variable {A : Type*} [Category A]

/-- **Definition 4.1 against Mathlib:** subterminality is Mathlib's `IsSubterminal` (by
definition, since `Subterminal` is an abbreviation for it). -/
theorem subterminal_iff_isSubterminal (a : A) : Subterminal a ↔ IsSubterminal a :=
  Iff.rfl

/-- **Definition 4.1 against Mathlib:** a quotient initial object is a subterminal object of the
opposite category. -/
theorem quotientInitial_iff (a : A) : QuotientInitial a ↔ IsSubterminal (op a) :=
  ⟨fun h _ f g => Quiver.Hom.unop_inj ((h _).elim f.unop g.unop),
    fun h _ => ⟨fun f g => Quiver.Hom.op_inj (h f.op g.op)⟩⟩

end UlmerBialgebras
