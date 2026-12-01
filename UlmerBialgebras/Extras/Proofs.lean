module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Hopf.Cocommutative.GrpCommComonHopf
public import Hopf.Cocommutative.GrpCommComonHopfIso
public import AffineGroupSchemes.VonNeumannRegular

public import UlmerBialgebras.Extras.UniversalAlgebra.HopfClosed
public import UlmerBialgebras.Implicit.Lemmas.HopfCommPresentable

/-!
# Hopf algebras over a von Neumann regular ring (proof)

For a commutative von Neumann regular ring `R`, the commutative and cocommutative Hopf algebras over
`R` form a locally presentable abelian category with a symmetric monoidal closed structure, for
which the free functor from cocommutative coalgebras is strong symmetric monoidal
(`comm_cocomm_hopf_vnr_abelian_symmetric_monoidal_closed`). Everything but *abelian* holds over any
commutative ring (`UniversalAlgebra.commCocommHopf_free_symmetricMonoidalClosed`); *abelian* is
`HopfPresentable.nonempty_abelian_commCocommHopf`, from Corollary 6.11 and Lemma 6.10.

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
For a commutative von Neumann regular ring `R`, the commutative and cocommutative Hopf algebras
over `R` form a locally presentable abelian category with a symmetric monoidal closed structure,
for which the free functor from cocommutative coalgebras is strong symmetric monoidal. Only
*abelian* uses von Neumann regularity (`HopfPresentable.nonempty_abelian_commCocommHopf`); the rest
is `UniversalAlgebra.commCocommHopf_free_symmetricMonoidalClosed` at `ModuleCat R`. -/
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
          (GrpHopf.CommCocommHopf (ModuleCat.{u} R)) _ M S.toBraidedCategory F) := by
  obtain ⟨hlp, M, S, F, hcl, -, hadj, hbr⟩ :=
    UniversalAlgebra.commCocommHopf_free_symmetricMonoidalClosed (ModuleCat.{u} R)
  exact ⟨hlp, HopfPresentable.nonempty_abelian_commCocommHopf hR, M, S, F, hcl, hadj, hbr⟩

end UlmerBialgebras.Paper
