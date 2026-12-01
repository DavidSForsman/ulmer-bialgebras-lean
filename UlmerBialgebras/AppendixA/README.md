# Appendix A: Bi-Density of Small V-Categories in V-CAT

The Lean version of Appendix A of the paper. Each result is stated in a `Statements*.lean` file, with `sorry` in place of the proof, and proved under the same name in the `Proofs*.lean` file with the same ending (`StatementsA3A5.lean` in `ProofsA3A5.lean`). Lean's Comparator checks that each proof proves exactly its statement. Below, a result links to its **proof**, and *statement* to its statement.

| Paper | Lean | Compared with the paper |
|---|---|---|
| Definition A.1 | [`Quiver`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Quiver/Basic.lean#L26) **M**<br>[`Appendix.IsForest`](Defs.lean#L44) **P**<br>[`Quiver.Path`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Quiver/Path.lean#L34) **M** | exact |
| Definition A.2 | [`Appendix.Labelling`](Defs.lean#L53) **P**<br>[`Appendix.pathLabel`](DefsForest.lean#L42) **P** | exact |
| Lemma A.3 | [`lem_A_3`](Proofs.lean#L58) · [statement](Statements.lean#L74)<br>[`appendix_arrow_classification`](ProofsA3A5.lean#L41) · [statement](StatementsA3A5.lean#L38)<br>[`appendix_three_classification`](ProofsA3A5.lean#L60) · [statement](StatementsA3A5.lean#L86) | exact<br>formal; fills in: existence of a degree-1 leaf vertex in any finite nonempty forest and enriched colimit gluing (`exists_paperVCat_free_of_isForest` in `UlmerBialgebras/AppendixA/Lemmas/Forest.lean`) |
| Definition A.4 | [`Appendix.LinearGraph`](DefsForest.lean#L62) **P**<br>[`Appendix.paperThreeVCat`](DefsReverse.lean#L56) **P**<br>[`Appendix.threeVCat`](DefsThree.lean#L46) **P**<br>[`arrowVCat`](VCat/VCatArrow.lean#L193) **P**<br>[`unitVCat`](VCat/VCatUnit.lean#L128) **P**<br>[`def_A_4_isForest`](Proofs.lean#L92) · [statement](Statements.lean#L131) | stronger |
| Theorem A.5: *Bi-Density of 𝒜 in V-CAT* | [`appendix_biDense`](Proofs.lean#L46) · [statement](Statements.lean#L42)<br>[`appendix_linear_biDense`](ProofsA3A5.lean#L50) · [statement](StatementsA3A5.lean#L58) | exact<br>formal; fills in: Yoneda factorization reconstructing $F(c, c')$ from probe evaluations and pseudonaturality coherence (`isACellDense_of_probes` in `UlmerBialgebras/AppendixA/VCat/VCatCellDense.lean`, `isBiDense_paperLinear` in `UlmerBialgebras/AppendixA/Lemmas/LinearDensity.lean`) |

## The files

| File | Contents |
|---|---|
| [`Statements.lean`](Statements.lean) | Appendix A: Lemma A.3, Definition A.4 and Theorem A.5 (statements) |
| [`StatementsA3A5.lean`](StatementsA3A5.lean) | Appendix A: the arrow and three-object probes, and Theorem A.5 in any universe (statements) |
| [`Defs.lean`](Defs.lean) | Definitions for the appendix |
| [`DefsForest.lean`](DefsForest.lean) | Definitions for Lemma A.3 and Definition A.4 |
| [`DefsReverse.lean`](DefsReverse.lean) | Translating the appendix's tensor order |
| [`DefsThree.lean`](DefsThree.lean) | The linear three-object enriched category |
| [`Proofs.lean`](Proofs.lean) | Appendix A: Lemma A.3, Definition A.4 and Theorem A.5 (proofs) |
| [`ProofsA3A5.lean`](ProofsA3A5.lean) | Appendix A: the arrow and three-object probes, and Theorem A.5 in any universe (proofs) |

## The folders

- [`Lemmas/`](Lemmas/): Lemmas for the proofs of Appendix A (some of them are used in `UlmerBialgebras/Implicit/` too).
- [`VCat/`](VCat/): `CAT_V`, the 2-category of `V`-enriched categories, and the density of its small objects.

<details><summary><code>Lemmas/</code>: the files</summary>

| File | Contents |
|---|---|
| [`Forest.lean`](Lemmas/Forest.lean) | Lemma A.3: the free enriched category on a labelled forest |
| [`Linear.lean`](Lemmas/Linear.lean) | Definition A.4: linear graphs are forests |
| [`LinearDensity.lean`](Lemmas/LinearDensity.lean) | Reconstruction from the linear probes |
| [`Probes.lean`](Lemmas/Probes.lean) | The point and arrow probes of Appendix A |
| [`Reverse.lean`](Lemmas/Reverse.lean) | Functors out of the three-object probe in the paper's convention |
| [`Three.lean`](Lemmas/Three.lean) | Functors out of the three-object probe |

</details>

<details><summary><code>VCat/</code>: the files</summary>

| File | Contents |
|---|---|
| [`RepVAcc.lean`](VCat/RepVAcc.lean) | Representably accessible `V`-categories |
| [`ThreeObj.lean`](VCat/ThreeObj.lean) | The carrier of the linear three-object enriched category |
| [`VCat.lean`](VCat/VCat.lean) | `CAT_V`, the strict 2-category of `V`-enriched categories |
| [`VCatArrow.lean`](VCat/VCatArrow.lean) | The free `V`-category on an arrow |
| [`VCatCellDense.lean`](VCat/VCatCellDense.lean) | Small `V`-categories are locally dense in `CAT_V` |
| [`VCatConj.lean`](VCat/VCatConj.lean) | Conjugating hom-objects by two isomorphisms |
| [`VCatDense.lean`](VCat/VCatDense.lean) | Small `V`-categories are dense in `CAT_V` |
| [`VCatEssSmall.lean`](VCat/VCatEssSmall.lean) | Choosing `A` in `CAT_V`, and choosing it as small as possible |
| [`VCatHomDense.lean`](VCat/VCatHomDense.lean) | Reconstructing a `V`-functor from a pseudonatural family on the small probes |
| [`VCatHomDenseFunctor.lean`](VCat/VCatHomDenseFunctor.lean) | The `V`-functor reconstructed from a pseudonatural family on the small probes |
| [`VCatHomDenseIso.lean`](VCat/VCatHomDenseIso.lean) | The reconstructed `V`-functor induces the family |
| [`VCatHomDenseNat.lean`](VCat/VCatHomDenseNat.lean) | Naturality of the comparison isomorphism |
| [`VCatHomDenseNatIso.lean`](VCat/VCatHomDenseNatIso.lean) | The comparison isomorphism is compatible with pseudonaturality |
| [`VCatHomDenseUnit.lean`](VCat/VCatHomDenseUnit.lean) | Naturality of the comparison isomorphism at the unit probe |
| [`VCatIso.lean`](VCat/VCatIso.lean) | Isomorphisms in the hom-categories of `CAT_V` |
| [`VCatOfEnriched.lean`](VCat/VCatOfEnriched.lean) | Bundling enriched functors |
| [`VCatProbe.lean`](VCat/VCatProbe.lean) | Induced probes in `CAT_V` |
| [`VCatTinyDense.lean`](VCat/VCatTinyDense.lean) | A minimal dense class in `CAT_V`: the `V`-categories with at most three objects |
| [`VCatUnit.lean`](VCat/VCatUnit.lean) | The unit `V`-category |
| [`VProbeSystem.lean`](VCat/VProbeSystem.lean) | Which probes does the density argument actually use? |

</details>
