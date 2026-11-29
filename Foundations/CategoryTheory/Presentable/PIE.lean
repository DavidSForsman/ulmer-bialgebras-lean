module

public import Foundations.CategoryTheory.Presentable.Pi
public import Foundations.CategoryTheory.Presentable.Inserter
public import Foundations.CategoryTheory.Presentable.Equifier

/-!
# Accessible categories are closed under PIE limits

The PIE limits of the 2-category of categories are the limits built from products, inserters and
equifiers. Accessible categories, accessible functors and natural transformations are closed under
them inside the 2-category of categories: a small product of accessible categories, the inserter
of two accessible functors between accessible categories, and the equifier of two natural
transformations between such functors are accessible; the projections are accessible functors, and
the functors induced by the universal properties are accessible as soon as the given functors are.
Each result comes in two forms side by side: with an explicit cardinal, and without a cardinal.
For products the cardinal does not change when the index type has fewer than `κ` elements. For
inserters and equifiers, `λ`-accessible data with `F` preserving `λ`-presentable objects give a
`κ`-accessible category for every `λ ⊲ κ`. The proof for inserters and equifiers is a direct
witness argument: write an object as a `λ`-directed colimit of `λ`-presentable objects, repair
the structure cell (for inserters) or the agreement of `η` and `θ` (for equifiers) at a later
stage of the diagram, close `κ`-small `λ`-directed subsets of the index poset under these
witnesses (`Cardinal.SharplyLT.exists_isCardinalFiltered_set_closed₂`), and recover the object
as the `κ`-directed colimit of the colimits over these subsets
(`CategoryTheory.Limits.DirectedCover.isColimitCocone`). This is closest to Adámek–Rosický's
proof for inserters (2.72), without its use of `λ`-pure morphisms and with an explicit cardinal.
Adámek–Rosický deduce their Limit Theorem (2.77) from products, an inserter and joint
equifiers.
Makkai–Paré prove the more general closure of accessible categories under all small weighted
bilimits (Theorem 5.1.6, Corollary 5.1.8), through sketches and without control of the cardinal.

This file imports the three parts.

## Main results

* `CategoryTheory.Pi.isCardinalAccessibleCategory`, `CategoryTheory.Pi.isAccessibleCategory`:
  products;
* `CategoryTheory.Inserter.isCardinalAccessibleCategory`,
  `CategoryTheory.Inserter.isAccessibleCategory`: inserters;
* `CategoryTheory.Equifier.isCardinalAccessibleCategory`,
  `CategoryTheory.Equifier.isAccessibleCategory`: equifiers;
* the accessibility of the projections `Pi.eval`, `Inserter.proj`, `Equifier.proj` and of the
  induced functors `Functor.pi'`, `Inserter.lift`, `Equifier.lift`, in both forms.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC],
  2.67 (products, p. 116), 2.72 (inserters, p. 118), 2.76 (equifiers, p. 122) and
  2.77 (Limit Theorem, p. 122)
* [M. Makkai, R. Paré, *Accessible Categories: The Foundations of Categorical Model
  Theory*][MakkaiPare1989AccessibleCategories], Theorem 5.1.6 and Corollary 5.1.8
-/
