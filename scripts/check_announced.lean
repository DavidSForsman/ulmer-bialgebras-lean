module

meta import Lean
meta import Foundations.CategoryTheory.Factorization.RegularCharacterization
meta import Foundations.CategoryTheory.Factorization.RegularSectionExtremal
meta import Foundations.CategoryTheory.Limits.KernelPairComparison
meta import InternalGroups.GrpObjSubgroupCorrespondence
meta import InternalGroups.GrpObjSubgroupCorrespondenceExactCocomm
meta import InternalGroups.GrpObjSubgroupCorrespondenceStabilizer
meta import InternalGroups.GrpRegularStabilizer
meta import UlmerBialgebras.Proofs.Sec6.HopfCocExactness

/-!
# The axioms of the announced theorems

The announced theorems that `README.md` lists under *Announced results* are in no checked list, so
neither `check_axioms.py` nor the Comparator covers them. This file prints the axioms of each and
fails unless they are among `propext`, `Quot.sound` and `Classical.choice`. Run it after `lake
build`: `lake env lean scripts/check_announced.lean`.
-/

#print axioms UlmerBialgebras.KernelPairComparison.isPullback_comparison
#print axioms UlmerBialgebras.KernelPairComparison.isExtremalEpi_comparison_of_isExtremalEpi
#print axioms UlmerBialgebras.SectionEpi.mono_of_stablySEpi_of_comp_of_isPullback
#print axioms UlmerBialgebras.SectionEpi.isRegularEpi_of_isExtremalEpi
#print axioms UlmerBialgebras.regular_iff_classEpi
#print axioms InternalGroups.regularEpiStablySEpi_stabilizers
#print axioms InternalGroups.regular_grp_of_monos_are_stabilizers
#print axioms InternalGroups.isBarrExact_grp_of_regularEpiCosetCompHom_of_monos
#print axioms InternalGroups.subgroupCorrespondence_iff_monos_are_stabilizers
#print axioms InternalGroups.isBarrExact_grp_of_subgroupCorrespondence
#print axioms InternalGroups.subgroupCorrespondence_commComon_iff_monos_are_stabilizers
#print axioms InternalGroups.forall_biIdealMap_bijective_iff_monos_are_stabilizers
#print axioms InternalGroups.isBarrExact_grp_commComon
#print axioms InternalGroups.isBarrExact_grp_commComon_of_biIdeal
#print axioms UlmerBialgebras.CocommComon.isBarrExact_grp_of_field
#print axioms InternalGroups.galoisConnection_quot_stab
#print axioms InternalGroups.isEffectiveCoset_of_stab_quot_le

open Lean in
#eval show CoreM Unit from do
  let names : Array Name := #[
    `UlmerBialgebras.KernelPairComparison.isPullback_comparison,
    `UlmerBialgebras.KernelPairComparison.isExtremalEpi_comparison_of_isExtremalEpi,
    `UlmerBialgebras.SectionEpi.mono_of_stablySEpi_of_comp_of_isPullback,
    `UlmerBialgebras.SectionEpi.isRegularEpi_of_isExtremalEpi,
    `UlmerBialgebras.regular_iff_classEpi,
    `InternalGroups.regularEpiStablySEpi_stabilizers,
    `InternalGroups.regular_grp_of_monos_are_stabilizers,
    `InternalGroups.isBarrExact_grp_of_regularEpiCosetCompHom_of_monos,
    `InternalGroups.subgroupCorrespondence_iff_monos_are_stabilizers,
    `InternalGroups.isBarrExact_grp_of_subgroupCorrespondence,
    `InternalGroups.subgroupCorrespondence_commComon_iff_monos_are_stabilizers,
    `InternalGroups.forall_biIdealMap_bijective_iff_monos_are_stabilizers,
    `InternalGroups.isBarrExact_grp_commComon,
    `InternalGroups.isBarrExact_grp_commComon_of_biIdeal,
    `UlmerBialgebras.CocommComon.isBarrExact_grp_of_field,
    `InternalGroups.galoisConnection_quot_stab,
    `InternalGroups.isEffectiveCoset_of_stab_quot_le]
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  for n in names do
    unless (← getEnv).contains n do throwError "missing announced theorem {n}"
    for a in ← collectAxioms n do
      unless allowed.contains a do throwError "{n} uses the axiom {a}"
  IO.println (s!"all {names.size} announced theorems use only propext, Quot.sound and " ++
    "Classical.choice")
