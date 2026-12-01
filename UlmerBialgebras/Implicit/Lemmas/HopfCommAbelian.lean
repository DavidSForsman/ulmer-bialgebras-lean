module

public import Foundations.CategoryTheory.Grp.CommGrpAbelian
public import Foundations.CategoryTheory.Factorization.ExactCategory
public import UlmerBialgebras.Sec6.Factorization.LPMonoFactorization
public import Foundations.CategoryTheory.Factorization.Malcev
public import Foundations.CategoryTheory.Factorization.RegularMathlib
public import AffineGroupSchemes.CoexactTheorem
public import UlmerBialgebras.Sec6.Lemmas.RegularTransfer
public import UlmerBialgebras.Sec6.Lemmas.SubgroupCorrespondenceCategorical
public import Hopf.Cocommutative.BiIdealDictionary
public import UlmerBialgebras.Sec6.Lemmas.SubgroupCorrespondenceBiIdeal
public import InternalGroups.GrpObjSubgroupCorrespondenceExactCocomm
public import UlmerBialgebras.Sec6.Lemmas.HopfExactness
public import UlmerBialgebras.Sec6.Lemmas.HopfLocModuleCat

/-!
# Commutative and cocommutative Hopf algebras over a von Neumann regular ring

Not a result of the paper. For a commutative von Neumann regular ring `R`, the commutative group
objects of `Comon^coc(Mod_R)`, that is the commutative and cocommutative Hopf algebras over `R`,
form an abelian category.

* **Barr-exactness.** `Hopf^coc_R = Grp (CommComon (ModuleCat R))` is Barr-exact
  (`UlmerBialgebras.Paper.Loc.isBarrExact_grp_commComon_moduleCat`, Corollary 6.11 by Lemmas
  6.10 and 6.5 (3)). The full subcategory of commutative group objects is closed under finite
  limits and reflexive coequalizers (`CategoryTheory.CommGrp.isBarrExact`), so it is Barr-exact
  too.
* **Additivity.** The commutative group objects of a cartesian monoidal category form a
  preadditive category (`CategoryTheory.CommGrp.preadditive`) with finite products, hence with
  finite biproducts.
* **Abelian.** A preadditive category with finite biproducts that is Barr-exact is abelian
  (`CategoryTheory.Abelian.ofBarrExact`, Tierney's theorem).

The braiding of the cartesian monoidal category `CommComon (ModuleCat R)` is Mathlib's
`BraidedCategory.ofCartesianMonoidalCategory`, a local instance (Mathlib makes it a `def`; any two
braidings agree, `Subsingleton (BraidedCategory C)`).

## Main results

* `CategoryTheory.CommGrp.abelianOfBarrExactGrp`: if `C` has finite limits and reflexive
  coequalizers preserved by the product in each variable, and `Grp C` is Barr-exact, then
  `CommGrp C` is abelian.
* `UlmerBialgebras.Paper.Loc.isBarrExact_commGrp_commComon_moduleCat`
* `UlmerBialgebras.Paper.Loc.nonempty_abelian_commGrp_commComon_moduleCat`

## References

* [M. Barr, *Exact categories*][Ba]
* [F. Borceux, *Handbook of Categorical Algebra 2*][Borceux:Cats2], Section 2.6
-/

@[expose] public section

universe u

namespace CategoryTheory.CommGrp

open Limits MonoidalCategory

variable (C : Type*) [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [HasFiniteLimits C] [HasReflexiveCoequalizers C]
  [∀ Z : C, PreservesReflexiveCoeq (tensorLeft Z)]
  [∀ Z : C, PreservesReflexiveCoeq (tensorRight Z)]

/-- **If the group objects of `C` form a Barr-exact category, the abelian group objects form an
abelian category**, for `C` with finite limits and reflexive coequalizers preserved by the
product in each variable: `CommGrp C` is then Barr-exact (`CategoryTheory.CommGrp.isBarrExact`),
hence abelian (`CategoryTheory.CommGrp.abelianOfBarrExact`). -/
@[instance_reducible]
noncomputable def abelianOfBarrExactGrp [BarrExact (Grp C)] : Abelian (CommGrp C) :=
  haveI : BarrExact (CommGrp C) := CommGrp.isBarrExact C
  abelianOfBarrExact

end CategoryTheory.CommGrp

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory Limits MonoidalCategory

variable (R : Type u) [CommRing R]

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

/-- **The commutative and cocommutative Hopf algebras over a von Neumann regular ring form a
Barr-exact category** (addition beyond [forsman2026syntactic]): the commutative group objects of
`Comon^coc(Mod_R)` are closed in `Hopf^coc_R` under finite limits and reflexive coequalizers. -/
theorem isBarrExact_commGrp_commComon_moduleCat (hR : IsVonNeumannRegularRing R) :
    BarrExact (CommGrp (CategoryTheory.CommComon (ModuleCat.{u} R))) := by
  have := moduleCat_preservesCoreflexiveEq_tensorLeft R hR
  have := moduleCat_preservesCoreflexiveEq_tensorRight R hR
  have : HasFiniteLimits (CategoryTheory.CommComon (ModuleCat.{u} R)) :=
    Cor611.cocomm_hasFiniteLimits (ModuleCat.{u} R)
  have : BarrExact (Grp (CategoryTheory.CommComon (ModuleCat.{u} R))) :=
    isBarrExact_grp_commComon_moduleCat R hR
  exact CommGrp.isBarrExact _

/-- **The commutative and cocommutative Hopf algebras over a von Neumann regular ring form an
abelian category** (addition beyond [forsman2026syntactic]): the commutative group objects of
`Comon^coc(Mod_R)` form a Barr-exact category, hence an abelian one
(`CategoryTheory.CommGrp.abelianOfBarrExact`). -/
theorem nonempty_abelian_commGrp_commComon_moduleCat (hR : IsVonNeumannRegularRing R) :
    Nonempty (Abelian (CommGrp (CategoryTheory.CommComon (ModuleCat.{u} R)))) := by
  have : BarrExact (CommGrp (CategoryTheory.CommComon (ModuleCat.{u} R))) :=
    isBarrExact_commGrp_commComon_moduleCat R hR
  exact ⟨CommGrp.abelianOfBarrExact⟩

end UlmerBialgebras.Paper.Loc
