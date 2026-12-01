# Results beyond the paper

Results that are not in the paper, proved with its methods. No proof of a result of the paper imports these files.

## The checked result

Commutative cocommutative Hopf algebras over a von Neumann regular ring form a locally presentable abelian category with a symmetric monoidal closed structure: [`comm_cocomm_hopf_vnr_abelian_symmetric_monoidal_closed`](Proofs.lean#L44) · [statement](Statements.lean#L36). Lean's Comparator checks the proof against the statement with [`comparator.json`](comparator.json), as it checks the paper's results with the root [`comparator.json`](../../comparator.json).

## The other results

The other results here are proved and built with the rest, but no checker config lists them. Among them are Takeuchi's faithful flatness theorem and Takeuchi's and Newman's correspondences for the sub-Hopf algebras of a Hopf algebra over a field ([`HopfCorrespondences.lean`](HopfCorrespondences.lean)), and commutative von Neumann regular rings against Mathlib ([`VonNeumannRegular.lean`](VonNeumannRegular.lean)). The proof of Corollary 6.11 imports the library forms of Takeuchi's faithful flatness theorem and of Newman's correspondence, from [`Hopf/`](../../Hopf/), not these files.

## The files

| File | Contents |
|---|---|
| [`Statements.lean`](Statements.lean) | Hopf algebras over a von Neumann regular ring (statement) |
| [`Proofs.lean`](Proofs.lean) | Hopf algebras over a von Neumann regular ring (proof) |
| [`AbelianGroupObjects.lean`](AbelianGroupObjects.lean) | Abelian group objects form a locally presentable abelian category |
| [`ComonModulePresentable.lean`](ComonModulePresentable.lean) | Coalgebras over a field form a locally finitely presentable category |
| [`HopfCorrespondences.lean`](HopfCorrespondences.lean) | Takeuchi's and Newman's correspondences |
| [`VonNeumannRegular.lean`](VonNeumannRegular.lean) | Commutative von Neumann regular rings against Mathlib |
| [`WorkedExample.lean`](WorkedExample.lean) | A worked example: algebras over a field form a locally presentable category |

[`UniversalAlgebra/`](UniversalAlgebra/): models of commutative theories in cocommutative comonoids, their tensor product, and more examples. (Monoids for this tensor product are related to Hopf rings; that identification is not formalized.)

| File | Contents |
|---|---|
| [`Examples.lean`](UniversalAlgebra/Examples.lean) | Coalgebraic examples from models of commutative theories |
| [`HopfClosed.lean`](UniversalAlgebra/HopfClosed.lean) | Models of a commutative theory in cocommutative comonoids |
| [`HopfRings.lean`](UniversalAlgebra/HopfRings.lean) | Monoids for the tensor product of models of a commutative theory |
| [`LocallyPresentable.lean`](UniversalAlgebra/LocallyPresentable.lean) | Models of a theory in a locally presentable cartesian closed category |
| [`SymmetricMonoidalClosed.lean`](UniversalAlgebra/SymmetricMonoidalClosed.lean) | Locally presentable symmetric monoidal closed categories of models of commutative theories |
| [`UnitsHopfFree.lean`](UniversalAlgebra/UnitsHopfFree.lean) | `UnitsHopf k C` is the free bicommutative Hopf algebra on a cocommutative coalgebra `C` |
