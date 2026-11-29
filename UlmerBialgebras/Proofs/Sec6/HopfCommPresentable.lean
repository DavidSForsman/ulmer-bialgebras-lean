module

public import Foundations.CategoryTheory.EqToHom
public import Foundations.CategoryTheory.Presentable.ModuleCat
public import Hopf.Cocommutative.GrpCommComonHopfIso
public import UlmerBialgebras.Proofs.Sec6.HopfCommAbelian
public import UlmerBialgebras.Proofs.Sec6.LocModel
public import UlmerBialgebras.Proofs.Sec6.SMonHopfModelEquiv
public import UlmerBialgebras.Proofs.Sec6.SMonPresentable

/-!
# Commutative and cocommutative Hopf algebras over a von Neumann regular ring

Not a result of the paper. Let `R` be a commutative ring and `M = Mod_R` the `Σ_SMon`-model of
`ModuleCat R` (`UlmerBialgebras.Paper.Loc.modCatModel`). For the theories `T = theoryOn P` of
`UlmerBialgebras.SMonHopfEx`, among them `T_Hopf`, `T_cocHopf` and `T_coccomHopf`, the category
`M^T` is accessible and has filtered colimits (`UlmerBialgebras/Proofs/Sec6/SMonPresentable.lean`:
`X ⊗ -` is a left adjoint, so it preserves all colimits).

For a von Neumann regular ring `R`, the category `M^{T_coccomHopf}` is isomorphic to
`CommGrp (Comon^coc(Mod_R))`, which is abelian
(`UlmerBialgebras.Paper.Loc.nonempty_abelian_commGrp_commComon_moduleCat`). Hence the three
isomorphic categories `M^{T_coccomHopf}`, `CommCocommHopf (ModuleCat R)` and
`CommGrp (Comon^coc(Mod_R))` of commutative and cocommutative Hopf algebras over `R` are abelian
categories. Local presentability holds for *every* commutative ring `R` (without the von Neumann
regularity hypothesis) and is proved in `UlmerBialgebras/Proofs/Sec6/GrpPresentable.lean`.

## Main definitions

* `UlmerBialgebras.Paper.HopfPresentable.coccomEquiv`: the isomorphism
  `M^{T_coccomHopf} ≅ CommCocommHopf C` of `UlmerBialgebras.Paper.SMonHopfModel`, as an equivalence.
* `UlmerBialgebras.Paper.HopfPresentable.commCocommHopfEquiv`: the isomorphism
  `CommCocommHopf V ≅ CommGrp (Comon^coc V)` of `UlmerBialgebras.GrpHopf`, as an equivalence.

## Main results

* `UlmerBialgebras.Paper.HopfPresentable.isAccessibleCategory_thyObj`,
  `hasFilteredColimits_thyObj`: `M^{theoryOn P}` is accessible and has filtered colimits.
* `UlmerBialgebras.Paper.HopfPresentable.nonempty_abelian_thyObj`,
  `nonempty_abelian_commCocommHopf`: for a von Neumann regular `R`, they are abelian (the third is
  `UlmerBialgebras.Paper.Loc.nonempty_abelian_commGrp_commComon_moduleCat`).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 4.17 and Theorem 5.11
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
* [H.-E. Porst, *The formal theory of Hopf algebras Part I*][PorstHopfLocallyPresentable]
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.HopfPresentable

open CategoryTheory Limits MonoidalCategory SMonHopfEx Cardinal

attribute [local instance] fact_isRegular_aleph0 BraidedCategory.ofCartesianMonoidalCategory

/-! ## The isomorphisms of categories as equivalences -/

section Equivalences

variable (C : Type (max u v)) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The isomorphism of categories `M^{T_coccomHopf} ≅ CommCocommHopf C`
(`SMonHopfModel.coccomComparison`, `SMonHopfModel.coccomInverse`), as an equivalence. -/
noncomputable def coccomEquiv :
    SMonHopfModel.ThyObj.{v, u} C (fun _ => True) ≌ GrpHopf.CommCocommHopf C :=
  equivOfInverse (SMonHopfModel.coccomComparison.{v, u} C)
    (SMonHopfModel.coccomInverse.{v, u} C)
    (SMonHopfModel.coccomComparison_comp_coccomInverse.{v, u} C)
    (SMonHopfModel.coccomInverse_comp_coccomComparison.{v, u} C)

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The isomorphism of categories `CommCocommHopf V ≅ CommGrp (Comon^coc V)`
(`GrpHopf.commCocommHopfToCommGrp`, `GrpHopf.commGrpToCommCocommHopf`), as an equivalence. -/
noncomputable def commCocommHopfEquiv :
    GrpHopf.CommCocommHopf V ≌ CommGrp (CommComon V) :=
  equivOfInverse (GrpHopf.commCocommHopfToCommGrp V) (GrpHopf.commGrpToCommCocommHopf V)
    (GrpHopf.commCocommHopfToCommGrp_comp_commGrpToCommCocommHopf V)
    (GrpHopf.commGrpToCommCocommHopf_comp_commCocommHopfToCommGrp V)

end Equivalences

/-! ## The model `Mod_R` -/

variable (R : Type u) [CommRing R]

/-- The structural functors `⊗` and `I` of `Mod_R` preserve every shape of colimits
componentwise: `X ⊗ -` is a left adjoint, `ModuleCat R` being monoidal closed. -/
theorem modCat_colimitsComponentwise (J : Type*) [Category J] :
    ∀ B, PreservesColimitsComponentwise (Loc.modCatModel R) J B :=
  Loc.smon_colimitsComponentwise J fun _ => inferInstance

/-- The functors `X ⊗ -` of `Mod_R` are finitely accessible: they are left adjoints. -/
theorem modCat_tensorLeft_isCardinalAccessible (X : ModuleCat.{u} R) :
    (tensorLeft X).IsCardinalAccessible ℵ₀ :=
  ⟨fun _ _ _ => inferInstance⟩

/-- **`M^T` is accessible** for `M = Mod_R` and every theory `T = theoryOn P` over `σ_Hopf`
(`UlmerBialgebras.Paper.Loc.smon_isAccessibleCategory_thyObj`). -/
theorem isAccessibleCategory_thyObj (P : EqnSym → Prop) :
    IsAccessibleCategory.{u} ((Loc.modCatModel R).thyObj oneSig (theoryOn P) : Type (u + 1)) :=
  Loc.smon_isAccessibleCategory_thyObj_of_preservesFilteredColimits.{u, u + 1}
    (ModuleCat.{u} R) (fun _ => inferInstance) oneSig (theoryOn P)

/-- **`M^T` has filtered colimits** for `M = Mod_R` and every theory `T = theoryOn P` over
`σ_Hopf` (`UlmerBialgebras.Paper.Loc.smon_hasFilteredColimits_thyObj`). -/
theorem hasFilteredColimits_thyObj (P : EqnSym → Prop) :
    HasFilteredColimitsOfSize.{u, u}
      ((Loc.modCatModel R).thyObj oneSig (theoryOn P) : Type (u + 1)) :=
  Loc.smon_hasFilteredColimits_thyObj.{u, u + 1} (ModuleCat.{u} R) (fun _ => inferInstance)
    oneSig (theoryOn P)

/-! ## Von Neumann regular rings -/

/-- The isomorphism of categories `M^{T_coccomHopf} ≅ CommGrp (Comon^coc(Mod_R))`, as an
equivalence. -/
noncomputable def thyEquivCommGrp :
    SMonHopfModel.ThyObj.{u, u + 1} (ModuleCat.{u} R) (fun _ => True) ≌
      CommGrp (CommComon (ModuleCat.{u} R)) :=
  (coccomEquiv.{u, u + 1} (ModuleCat.{u} R)).trans (commCocommHopfEquiv (ModuleCat.{u} R))

variable {R}

/-- A category equivalent to an abelian category is abelian, for the preadditive structure
transported along the equivalence. -/
theorem nonempty_abelian_of_equivalence {C : Type*} [Category C] {D : Type*} [Category D]
    (e : C ≌ D) (hD : Nonempty (Abelian D)) : Nonempty (Abelian C) := by
  obtain ⟨_⟩ := hD
  let : Preadditive C := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  have : HasFiniteProducts C :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact ⟨abelianOfEquivalence e.functor⟩

/-- **For a von Neumann regular ring `R`, the category `M^{T_coccomHopf}` is abelian.** -/
theorem nonempty_abelian_thyObj (hR : IsVonNeumannRegularRing R) :
    Nonempty (Abelian (SMonHopfModel.ThyObj.{u, u + 1} (ModuleCat.{u} R) fun _ => True)) :=
  nonempty_abelian_of_equivalence (thyEquivCommGrp R)
    (Loc.nonempty_abelian_commGrp_commComon_moduleCat R hR)

/-- **For a von Neumann regular ring `R`, the commutative and cocommutative Hopf algebras over `R`
form an abelian category.** -/
theorem nonempty_abelian_commCocommHopf (hR : IsVonNeumannRegularRing R) :
    Nonempty (Abelian (GrpHopf.CommCocommHopf (ModuleCat.{u} R))) :=
  nonempty_abelian_of_equivalence (commCocommHopfEquiv (ModuleCat.{u} R))
    (Loc.nonempty_abelian_commGrp_commComon_moduleCat R hR)

end UlmerBialgebras.Paper.HopfPresentable
