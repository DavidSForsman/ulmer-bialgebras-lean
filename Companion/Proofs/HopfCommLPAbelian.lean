module

public import UlmerBialgebras.Proofs.Sec6.GrpPresentable

/-!
# Abelian group objects form a locally presentable abelian category

Let `C` be a cartesian monoidal category that satisfies (H): it has finite limits and reflexive
coequalizers, and `Z × -` and `- × Z` preserve reflexive coequalizers. Suppose that `C` is locally
presentable, that `X × -` is `κ`-accessible for every `X : C` and one regular cardinal `κ`, and
that the group objects of `C` form a Barr-exact category. Then the abelian group objects of `C`,
`Ab(C) = CommGrp C`, form a locally presentable abelian category:
* `CommGrp C` is locally presentable (`GrpPresentable.isLocallyPresentable_commGrp`);
* `CommGrp C` is Barr-exact and additive, hence abelian (`CommGrp.abelianOfBarrExactGrp`).

For a locally presentable symmetric monoidal category `A` with `κ`-accessible `X ⊗ -`, the
cocommutative comonoids `CommComon A` form such a `C` as soon as they satisfy (H) and their group
objects form a Barr-exact category. Their abelian group objects are the commutative and
cocommutative Hopf monoids of `A`. Over a von Neumann regular ring `R`, Corollary 6.11 gives the
Barr-exactness for `A = Mod_R`, so `Hopf^{com,coc}_R` is a locally presentable abelian category
(the specialization test of `comm_cocomm_hopf_locally_presentable_abelian`).

These are additions beyond [forsman2026syntactic].

## Main results

* `UlmerBialgebras.Paper.GrpPresentable.isLocallyPresentable_abelian_commGrp`: `Ab(C)` is a
  locally presentable abelian category.
* `UlmerBialgebras.Paper.GrpPresentable.isLocallyPresentable_abelian_commGrp_commComon`: the
  abelian group objects of `CommComon A` form a locally presentable abelian category.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Section 6
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
* [M. Barr, *Exact categories*][Ba]: an additive Barr-exact category is abelian
-/

@[expose] public section

universe v u

open CategoryTheory Limits MonoidalCategory

namespace UlmerBialgebras.Paper.GrpPresentable

/-- **The abelian group objects `Ab(C)` of a locally presentable cartesian category form a locally
presentable abelian category** when `C` satisfies (H), `X × -` is `κ`-accessible, and the group
objects of `C` form a Barr-exact category. -/
theorem isLocallyPresentable_abelian_commGrp (C : Type (max u v)) [Category.{v} C]
    [CartesianMonoidalCategory C] [BraidedCategory C] [IsLocallyPresentable.{v} C]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (hC : ∀ X : C, (tensorLeft X).IsCardinalAccessible κ)
    [HasFiniteLimits C] [HasReflexiveCoequalizers C]
    [∀ Z : C, PreservesReflexiveCoeq (tensorLeft Z)]
    [∀ Z : C, PreservesReflexiveCoeq (tensorRight Z)] [BarrExact (Grp C)] :
    IsLocallyPresentable.{v} (CommGrp C) ∧ Nonempty (Abelian (CommGrp C)) :=
  ⟨isLocallyPresentable_commGrp C κ hC, ⟨CommGrp.abelianOfBarrExactGrp C⟩⟩

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory in
/-- **The commutative and cocommutative Hopf monoids of a locally presentable symmetric monoidal
category form a locally presentable abelian category** when `X ⊗ -` is `κ`-accessible, the
cocommutative comonoids satisfy (H), and their group objects form a Barr-exact category. -/
theorem isLocallyPresentable_abelian_commGrp_commComon (A : Type (max u v)) [Category.{v} A]
    [MonoidalCategory A] [SymmetricCategory A] [IsLocallyPresentable.{v} A]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (hA : ∀ X : A, (tensorLeft X).IsCardinalAccessible κ)
    [HasFiniteLimits (CommComon A)] [HasReflexiveCoequalizers (CommComon A)]
    [∀ Z : CommComon A, PreservesReflexiveCoeq (tensorLeft Z)]
    [∀ Z : CommComon A, PreservesReflexiveCoeq (tensorRight Z)]
    [BarrExact (Grp (CommComon A))] :
    IsLocallyPresentable.{v} (CommGrp (CommComon A)) ∧
      Nonempty (Abelian (CommGrp (CommComon A))) :=
  have := ComonPresentable.isLocallyPresentable_commComon A κ hA
  isLocallyPresentable_abelian_commGrp (CommComon A) κ
    (ComonPresentable.commComon_tensorLeft_isCardinalAccessible A κ hA)

end UlmerBialgebras.Paper.GrpPresentable
