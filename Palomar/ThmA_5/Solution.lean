module

public import Foundations.CategoryTheory.Bicategory.TwoCategoryData
public import Foundations.CategoryTheory.Enriched.VCat
public import UlmerBialgebras.AppendixA.Proofs
public import UlmerBialgebras.AppendixA.VCat.ThreeObj
public import UlmerBialgebras.AppendixA.VCat.VCatArrow
public import UlmerBialgebras.AppendixA.VCat.VCatUnit

/-!
# The solution of the Palomar entry for Theorem A.5

The statements of `Palomar/ThmA_5/Challenge.lean` are proved in the library of this repository,
under the same names; this file imports the modules that prove them. Lean's Comparator checks that
it proves exactly the statements of the challenge (`Palomar/ThmA_5/comparator.json`).
`Palomar/ThmA_5/README.md` links each proof.

## The results

* `UlmerBialgebras.Paper.appendix_biDense`: `UlmerBialgebras/AppendixA/Proofs.lean`, line 46

## The lemmas that the challenge's definitions need

* `UlmerBialgebras.twoCategoryData_eq_of_heq_hom`:
  `Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean`, line 29
* `UlmerBialgebras.TwoCategoryData.toBicategory_pentagon`:
  `Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean`, line 112
* `UlmerBialgebras.TwoCategoryData.toBicategory_triangle`:
  `Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean`, line 120
* `UlmerBialgebras.VFunctor.id_emap_comp`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 174
* `UlmerBialgebras.VFunctor.id_emap_hom`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 181
* `UlmerBialgebras.VFunctor.comp_emap_comp`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 194
* `UlmerBialgebras.VFunctor.comp_emap_hom`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 202
* `UlmerBialgebras.VFunctor.id_comp`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 216
* `UlmerBialgebras.VFunctor.comp_id`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 223
* `UlmerBialgebras.VFunctor.comp_assoc`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 240
* `UlmerBialgebras.VNatTrans.id_vnaturality`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 272
* `UlmerBialgebras.VNatTrans.vcomp_vnaturality`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 284
* `UlmerBialgebras.VNatTrans.whiskerL_vnaturality`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 316
* `UlmerBialgebras.VNatTrans.whiskerR_vnaturality`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 330
* `UlmerBialgebras.VNatTrans.id_vcomp`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 345
* `UlmerBialgebras.VNatTrans.vcomp_id`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 350
* `UlmerBialgebras.VNatTrans.vcomp_assoc`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 355
* `UlmerBialgebras.VNatTrans.whiskerR_id`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 362
* `UlmerBialgebras.VNatTrans.whiskerL_vcomp`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 368
* `UlmerBialgebras.VNatTrans.whiskerR_vcomp`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 375
* `UlmerBialgebras.VNatTrans.interchange`: `Foundations/CategoryTheory/Enriched/VCat.lean`, line 381
* `UlmerBialgebras.VNatTrans.whiskerL_id_functor`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 388
* `UlmerBialgebras.VNatTrans.whiskerR_id_functor`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 393
* `UlmerBialgebras.VNatTrans.whiskerL_comp_functor`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 400
* `UlmerBialgebras.VNatTrans.whiskerR_comp_functor`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 406
* `UlmerBialgebras.VNatTrans.whisker_left_right`:
  `Foundations/CategoryTheory/Enriched/VCat.lean`, line 413
* `UlmerBialgebras.UnitVCat.tensor_endo_unit`:
  `UlmerBialgebras/AppendixA/VCat/VCatUnit.lean`, line 81
* `UlmerBialgebras.ArrowObj.ecomp_id_comp`:
  `UlmerBialgebras/AppendixA/VCat/VCatArrow.lean`, line 125
* `UlmerBialgebras.ArrowObj.ecomp_comp_id`:
  `UlmerBialgebras/AppendixA/VCat/VCatArrow.lean`, line 133
* `UlmerBialgebras.ArrowObj.ecomp_assoc`: `UlmerBialgebras/AppendixA/VCat/VCatArrow.lean`, line 141
* `UlmerBialgebras.Paper.Appendix.ThreeObj.ecomp_id_comp`:
  `UlmerBialgebras/AppendixA/VCat/ThreeObj.lean`, line 88
* `UlmerBialgebras.Paper.Appendix.ThreeObj.ecomp_comp_id`:
  `UlmerBialgebras/AppendixA/VCat/ThreeObj.lean`, line 96
* `UlmerBialgebras.Paper.Appendix.ThreeObj.ecomp_assoc`:
  `UlmerBialgebras/AppendixA/VCat/ThreeObj.lean`, line 104
-/
