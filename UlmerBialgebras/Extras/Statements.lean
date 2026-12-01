module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Hopf.Cocommutative.GrpCommComonHopfIso
public import AffineGroupSchemes.VonNeumannRegular

/-!
# Hopf algebras over a von Neumann regular ring (statement)

For a commutative von Neumann regular ring `R`, the commutative and cocommutative Hopf algebras over
`R` form a locally presentable abelian category with a symmetric monoidal closed structure, for
which the free functor from cocommutative coalgebras is strong symmetric monoidal. Only *abelian*
uses von Neumann regularity.

## Main results

* `UlmerBialgebras.Paper.comm_cocomm_hopf_vnr_abelian_symmetric_monoidal_closed`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic]
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
-/

@[expose] public section

universe u

namespace UlmerBialgebras.Paper

open CategoryTheory

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory in
/-- **Hopf algebras over a von Neumann regular ring** (addition beyond [forsman2026syntactic]).
Let `R` be a commutative von Neumann regular ring. Then the category `Hopf_R^{coc,com}` of
commutative and cocommutative Hopf algebras over `R`:
* is locally presentable;
* is abelian;
* carries a symmetric monoidal closed structure `M`;
* for which the free functor `F : Comon_R^coc ⥤ Hopf_R^{coc,com}`, left adjoint to the underlying
  coalgebra functor, is strong symmetric monoidal from the cartesian product of `Comon_R^coc`.

Only *abelian* uses von Neumann regularity. The paper does not state this result; it is declared in
the namespace `UlmerBialgebras.Paper` of the paper's results.

**Reading.**
* "locally presentable" ↦ `IsLocallyPresentable`; "abelian" ↦ `Abelian`.
* "a symmetric monoidal closed structure" ↦ `M`, `S` and `MonoidalClosed`.
* "the free functor ... is strong symmetric monoidal" ↦ an `F` with $F \dashv U$, $U$ the composite
  `Hopf ≅ CommGrp (Comon^coc) ⥤ Comon^coc`, and `F.Braided` from the cartesian braiding of
  `CommComon (ModuleCat R)` (a local instance) to `S`. So $F(A \times B) \cong F A \otimes F B$ and
  `𝟙_ ≅ F (𝟙_)`, compatibly with the braidings.

**Deviations.** not applicable: the paper does not state this result.
-/
theorem comm_cocomm_hopf_vnr_abelian_symmetric_monoidal_closed (R : Type u) [CommRing R]
    (hR : IsVonNeumannRegularRing R) :
    IsLocallyPresentable.{u} (GrpHopf.CommCocommHopf (ModuleCat.{u} R)) ∧
      Nonempty (Abelian (GrpHopf.CommCocommHopf (ModuleCat.{u} R))) ∧
      ∃ (M : MonoidalCategory.{u} (GrpHopf.CommCocommHopf (ModuleCat.{u} R)))
        (S : @SymmetricCategory (GrpHopf.CommCocommHopf (ModuleCat.{u} R)) _ M)
        (F : CommComon (ModuleCat.{u} R) ⥤ GrpHopf.CommCocommHopf (ModuleCat.{u} R)),
        Nonempty (@MonoidalClosed (GrpHopf.CommCocommHopf (ModuleCat.{u} R)) _ M) ∧
        Nonempty (F ⊣ GrpHopf.commCocommHopfToCommGrp (ModuleCat.{u} R) ⋙
          CommGrp.forget (CommComon (ModuleCat.{u} R))) ∧
        Nonempty (@Functor.Braided (CommComon (ModuleCat.{u} R)) _ _ _
          (GrpHopf.CommCocommHopf (ModuleCat.{u} R)) _ M S.toBraidedCategory F) :=
  sorry

end UlmerBialgebras.Paper
