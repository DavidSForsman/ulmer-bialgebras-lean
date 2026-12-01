# Palomar entry: Theorem A.5

Theorem A.5 of the paper (*Bi-Density of 𝒜 in V-CAT*), stated with Mathlib alone, for the Palomar Registry.

This entry states Theorem A.5 as the paper does. The repository's
[`comparator.json`](../../comparator.json) also checks a refinement that this entry leaves out:
`appendix_linear_biDense`.

| File | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it needs, with `sorry` in place of the proofs. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the modules of this repository that prove the same statements, under the same names. |
| [`comparator.json`](comparator.json) | The configuration of Lean's Comparator: the checked statements and the three permitted axioms. |

## Where the proofs are

| Statement | Proof |
|---|---|
| `UlmerBialgebras.Paper.appendix_biDense` | [`UlmerBialgebras/AppendixA/Proofs.lean`](../../UlmerBialgebras/AppendixA/Proofs.lean#L46) |

The challenge also states the lemmas that its definitions need (proof fields of structures, casts), with `sorry`. They are proved in the library, and the Comparator checks those proofs:

| Lemma | Proof |
|---|---|
| `UlmerBialgebras.twoCategoryData_eq_of_heq_hom` | [`Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean`](../../Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean#L29) |
| `UlmerBialgebras.TwoCategoryData.toBicategory_pentagon` | [`Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean`](../../Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean#L112) |
| `UlmerBialgebras.TwoCategoryData.toBicategory_triangle` | [`Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean`](../../Foundations/CategoryTheory/Bicategory/TwoCategoryData.lean#L120) |
| `UlmerBialgebras.VFunctor.id_emap_comp` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L174) |
| `UlmerBialgebras.VFunctor.id_emap_hom` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L181) |
| `UlmerBialgebras.VFunctor.comp_emap_comp` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L194) |
| `UlmerBialgebras.VFunctor.comp_emap_hom` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L202) |
| `UlmerBialgebras.VFunctor.id_comp` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L216) |
| `UlmerBialgebras.VFunctor.comp_id` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L223) |
| `UlmerBialgebras.VFunctor.comp_assoc` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L240) |
| `UlmerBialgebras.VNatTrans.id_vnaturality` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L272) |
| `UlmerBialgebras.VNatTrans.vcomp_vnaturality` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L284) |
| `UlmerBialgebras.VNatTrans.whiskerL_vnaturality` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L316) |
| `UlmerBialgebras.VNatTrans.whiskerR_vnaturality` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L330) |
| `UlmerBialgebras.VNatTrans.id_vcomp` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L345) |
| `UlmerBialgebras.VNatTrans.vcomp_id` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L350) |
| `UlmerBialgebras.VNatTrans.vcomp_assoc` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L355) |
| `UlmerBialgebras.VNatTrans.whiskerR_id` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L362) |
| `UlmerBialgebras.VNatTrans.whiskerL_vcomp` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L368) |
| `UlmerBialgebras.VNatTrans.whiskerR_vcomp` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L375) |
| `UlmerBialgebras.VNatTrans.interchange` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L381) |
| `UlmerBialgebras.VNatTrans.whiskerL_id_functor` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L388) |
| `UlmerBialgebras.VNatTrans.whiskerR_id_functor` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L393) |
| `UlmerBialgebras.VNatTrans.whiskerL_comp_functor` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L400) |
| `UlmerBialgebras.VNatTrans.whiskerR_comp_functor` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L406) |
| `UlmerBialgebras.VNatTrans.whisker_left_right` | [`Foundations/CategoryTheory/Enriched/VCat.lean`](../../Foundations/CategoryTheory/Enriched/VCat.lean#L413) |
| `UlmerBialgebras.UnitVCat.tensor_endo_unit` | [`UlmerBialgebras/AppendixA/VCat/VCatUnit.lean`](../../UlmerBialgebras/AppendixA/VCat/VCatUnit.lean#L81) |
| `UlmerBialgebras.ArrowObj.ecomp_id_comp` | [`UlmerBialgebras/AppendixA/VCat/VCatArrow.lean`](../../UlmerBialgebras/AppendixA/VCat/VCatArrow.lean#L125) |
| `UlmerBialgebras.ArrowObj.ecomp_comp_id` | [`UlmerBialgebras/AppendixA/VCat/VCatArrow.lean`](../../UlmerBialgebras/AppendixA/VCat/VCatArrow.lean#L133) |
| `UlmerBialgebras.ArrowObj.ecomp_assoc` | [`UlmerBialgebras/AppendixA/VCat/VCatArrow.lean`](../../UlmerBialgebras/AppendixA/VCat/VCatArrow.lean#L141) |
| `UlmerBialgebras.Paper.Appendix.ThreeObj.ecomp_id_comp` | [`UlmerBialgebras/AppendixA/VCat/ThreeObj.lean`](../../UlmerBialgebras/AppendixA/VCat/ThreeObj.lean#L88) |
| `UlmerBialgebras.Paper.Appendix.ThreeObj.ecomp_comp_id` | [`UlmerBialgebras/AppendixA/VCat/ThreeObj.lean`](../../UlmerBialgebras/AppendixA/VCat/ThreeObj.lean#L96) |
| `UlmerBialgebras.Paper.Appendix.ThreeObj.ecomp_assoc` | [`UlmerBialgebras/AppendixA/VCat/ThreeObj.lean`](../../UlmerBialgebras/AppendixA/VCat/ThreeObj.lean#L104) |

## Check it

From the root of the repository, after `lake build` (see [*Check it yourself*](../../README.md#check-it-yourself)). The Comparator needs the Linux sandbox `bubblewrap` (on Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) and the toolchain's own tools on the `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config Palomar/ThmA_5/comparator.json
```

It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.
