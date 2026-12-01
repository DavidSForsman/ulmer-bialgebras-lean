# Palomar entry: Corollary 6.11

Corollary 6.11 of the paper (Barr-exactness of the models of universal algebra in cocommutative comonoids), stated with Mathlib alone, for the Palomar Registry.

| File | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it needs, with `sorry` in place of the proofs. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the modules of this repository that prove the same statements, under the same names. |
| [`comparator.json`](comparator.json) | The configuration of Lean's Comparator: the checked statements and the three permitted axioms. |

## Where the proofs are

| Statement | Proof |
|---|---|
| `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_barrExact_moduleCat` | [`UlmerBialgebras/Sec6/ProofsHopf.lean`](../../UlmerBialgebras/Sec6/ProofsHopf.lean#L65) |

The challenge also states the lemmas that its definitions need (proof fields of structures, casts), with `sorry` except those marked *proved in the challenge too*. They are proved in the library, and the Comparator checks those proofs:

| Lemma | Proof |
|---|---|
| `UlmerBialgebras.CocommComon.isComonHom_fst` (*proved in the challenge too*) | [`Foundations/CategoryTheory/Monoidal/CocommProducts.lean`](../../Foundations/CategoryTheory/Monoidal/CocommProducts.lean#L136) |
| `UlmerBialgebras.CocommComon.isComonHom_lift` (*proved in the challenge too*) | [`Foundations/CategoryTheory/Monoidal/CocommProducts.lean`](../../Foundations/CategoryTheory/Monoidal/CocommProducts.lean#L199) |
| `UlmerBialgebras.Paper.grpEquation_neZero_one` | [`UlmerBialgebras/Sec6/DefsAlgTheory.lean`](../../UlmerBialgebras/Sec6/DefsAlgTheory.lean#L186) |
| `UlmerBialgebras.CocommComon.lift_fst` | [`Foundations/CategoryTheory/Monoidal/CocommProducts.lean`](../../Foundations/CategoryTheory/Monoidal/CocommProducts.lean#L94) |
| `UlmerBialgebras.CocommComon.lift_snd` | [`Foundations/CategoryTheory/Monoidal/CocommProducts.lean`](../../Foundations/CategoryTheory/Monoidal/CocommProducts.lean#L103) |
| `UlmerBialgebras.CocommComon.comul_tensorμ` | [`Foundations/CategoryTheory/Monoidal/CocommProducts.lean`](../../Foundations/CategoryTheory/Monoidal/CocommProducts.lean#L116) |
| `UlmerBialgebras.CocommComon.hom_ext` | [`Foundations/CategoryTheory/Monoidal/CocommProducts.lean`](../../Foundations/CategoryTheory/Monoidal/CocommProducts.lean#L215) |

## Check it

From the root of the repository, after `lake build` (see [*Check it yourself*](../../README.md#check-it-yourself)). The Comparator needs the Linux sandbox `bubblewrap` (on Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) and the toolchain's own tools on the `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config Palomar/Cor6_11/comparator.json
```

It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.
