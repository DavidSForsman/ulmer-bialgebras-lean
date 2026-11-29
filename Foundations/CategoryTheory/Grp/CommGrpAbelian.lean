module

public import Foundations.CategoryTheory.Exact.AbelianOfBarrExact
public import Foundations.CategoryTheory.Grp.CommGrpExact
public import Foundations.CategoryTheory.Grp.CommGrpPreadditive

/-!
# A Barr-exact category of abelian group objects is abelian

For a cartesian monoidal category `C` with a braiding, the commutative group objects `CommGrp C`
(the internal abelian groups `Ab(C)`) form a preadditive category with finite products, hence
with finite biproducts. By Tierney's theorem (`CategoryTheory.Abelian.ofBarrExact`), it is abelian
as soon as it is Barr-exact; and conversely every abelian category is Barr-exact.

## Main results

* `CategoryTheory.CommGrp.abelianOfBarrExact`: if `CommGrp C` is Barr-exact, it is abelian.
* `CategoryTheory.CommGrp.nonempty_abelian_iff_barrExact`: `CommGrp C` is abelian if and only if
  it is Barr-exact.

## References

* [M. Barr, *Exact categories*][Ba]
* [F. Borceux, *Handbook of Categorical Algebra 2*][Borceux:Cats2], Section 2.6
-/

@[expose] public section

universe v u

namespace CategoryTheory.CommGrp

open Limits

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- **If the abelian group objects of a cartesian monoidal category form a Barr-exact category,
it is abelian**: `CommGrp C` is preadditive with finite products, hence with finite biproducts,
and Tierney's theorem applies. -/
@[instance_reducible]
noncomputable def abelianOfBarrExact [BarrExact (CommGrp C)] : Abelian (CommGrp C) :=
  haveI : HasFiniteBiproducts (CommGrp C) := HasFiniteBiproducts.of_hasFiniteProducts
  Abelian.ofBarrExact

/-- The abelian group objects of a cartesian monoidal category form an abelian category if and
only if they form a Barr-exact category. -/
theorem nonempty_abelian_iff_barrExact :
    Nonempty (Abelian (CommGrp C)) ↔ BarrExact (CommGrp C) :=
  ⟨fun ⟨_⟩ => Abelian.barrExact, fun _ => ⟨abelianOfBarrExact⟩⟩

end CategoryTheory.CommGrp
