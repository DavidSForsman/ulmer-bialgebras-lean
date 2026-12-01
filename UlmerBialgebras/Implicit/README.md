# Results that the paper uses without numbering them

The paper states these results in passing, uses them, or cites them as known, without a numbered statement of their own. Other files here compare the paper's notions with independent definitions: for example, the categories of models of the theories of monoids, commutative monoids and groups in a cartesian monoidal category `C` are isomorphic to Mathlib's `Mon C`, `CommMon C` and `Grp C` ([`ClassicalTheories.lean`](ClassicalTheories.lean)). Some proofs of the numbered results use these files. They are proved, and built with the rest, but no checker config lists them.

| File | Contents |
|---|---|
| [`AlgTheory.lean`](AlgTheory.lean) | Equational theories as `Σ_Cart`-theories |
| [`AlgTheoryFO.lean`](AlgTheoryFO.lean) | Single-sorted languages: the Mathlib bridge |
| [`AlgTranslations.lean`](AlgTranslations.lean) | `Σ_Cart`-theories are universal algebra; single-sorted universal algebra is FO logic |
| [`AlgTranslationsFO.lean`](AlgTranslationsFO.lean) | Single-sorted equational theories as first-order theories |
| [`CartToAlgIso.lean`](CartToAlgIso.lean) | `Σ_Cart`-theories as equational theories |
| [`CatPIEComparison.lean`](CatPIEComparison.lean) | Comparison of the ordinary and enriched constructions of PIE limits in `CAT` |
| [`CatSmallProducts.lean`](CatSmallProducts.lean) | Small products in `CAT` under `UnivLE` |
| [`ClassicalTheories.lean`](ClassicalTheories.lean) | Classical theories against Mathlib's internal monoids and groups |
| [`DefsAlgTranslations.lean`](DefsAlgTranslations.lean) | `Σ_Cart`-theories as universal algebra |
| [`DefsClassical.lean`](DefsClassical.lean) | The single-sorted theories of monoids, commutative monoids and groups |
| [`DefsDoctrinal.lean`](DefsDoctrinal.lean) | Doctrinal adjunction for Σ-models: definitions |
| [`Doctrinal.lean`](Doctrinal.lean) | Doctrinal adjunction for Σ-models |
| [`DoctrinalBicat.lean`](DoctrinalBicat.lean) | Doctrinal adjunction for transformations between pseudofunctors |
| [`Example3_12.lean`](Example3_12.lean) | Example 3.12 for strict 2-functors |
| [`FirstOrder.lean`](FirstOrder.lean) | Single-sorted universal algebra as first-order logic |
| [`FirstOrderSemantics.lean`](FirstOrderSemantics.lean) | Single-sorted equational theories and Mathlib's first-order semantics |
| [`LanguageIso.lean`](LanguageIso.lean) | Mathlib's single-sorted languages: the isomorphism of categories of models |
| [`LeftExtensionBicat.lean`](LeftExtensionBicat.lean) | Left extensions in the Mathlib bicategory |
| [`ModelEvalOplax.lean`](ModelEvalOplax.lean) | Evaluation lemmas for oplax data in `CAT` |
| [`MonoidsPresentable.lean`](MonoidsPresentable.lean) | Monoids in a locally presentable monoidal category, by Theorems 5.11 and 7.7 |
| [`RepresentablesAndProbes.lean`](RepresentablesAndProbes.lean) | Representables and appendix probes |
| [`RightExtensionBicat.lean`](RightExtensionBicat.lean) | Right extensions in the Mathlib bicategory |
| [`SMonCells.lean`](SMonCells.lean) | Transformations of `Σ_SMon`-model morphisms are monoidal natural transformations |
| [`SMonInverses.lean`](SMonInverses.lean) | The morphisms of `Σ_SMon`-models need only four compatibilities |
| [`SMonMorphisms.lean`](SMonMorphisms.lean) | Morphisms of `Σ_SMon`-models are symmetric monoidal functors |
| [`SubterminalMathlib.lean`](SubterminalMathlib.lean) | Definition 4.1 against Mathlib |
| [`TheoryMorphism.lean`](TheoryMorphism.lean) | Morphisms of theories induce functors between categories of models |
| [`TwoFunBridge.lean`](TwoFunBridge.lean) | Strict 2-functors as pseudofunctors (Example 3.12) |
| [`WithInverses.lean`](WithInverses.lean) | Formal inverses of transformation symbols |
