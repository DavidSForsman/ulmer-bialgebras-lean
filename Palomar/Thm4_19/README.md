# Palomar entry: Theorem 4.19

Theorem 4.19 of the paper (lifting wide pushouts of regular epimorphisms to models of a theory), stated with Mathlib alone, for the Palomar Registry.

| File | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it needs, with `sorry` in place of the proofs. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the modules of this repository that prove the same statements, under the same names. |
| [`comparator.json`](comparator.json) | The configuration of Lean's Comparator: the checked statements and the three permitted axioms. |

## Where the proofs are

| Statement | Proof |
|---|---|
| `UlmerBialgebras.Paper.thm_4_19` | [`UlmerBialgebras/Sec4/Proofs.lean`](../../UlmerBialgebras/Sec4/Proofs.lean#L473) |

The challenge also states the lemmas that its definitions need (proof fields of structures, casts), with `sorry` except those marked *proved in the challenge too*. They are proved in the library, and the Comparator checks those proofs:

| Lemma | Proof |
|---|---|
| `UlmerBialgebras.PreModel.interp_comp` (*proved in the challenge too*) | [`UlmerBialgebras/Sec3/Models/Semantics.lean`](../../UlmerBialgebras/Sec3/Models/Semantics.lean#L89) |
| `UlmerBialgebras.Product.lift₂_comp` | [`Foundations/CategoryTheory/Bicategory/PIE.lean`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L81) |
| `UlmerBialgebras.Product.lift₂_id` | [`Foundations/CategoryTheory/Bicategory/PIE.lean`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L88) |
| `UlmerBialgebras.Product.comp_lift` | [`Foundations/CategoryTheory/Bicategory/PIE.lean`](../../Foundations/CategoryTheory/Bicategory/PIE.lean#L150) |
| `UlmerBialgebras.PreModel.interp_app` | [`UlmerBialgebras/Sec3/Models/Semantics.lean`](../../UlmerBialgebras/Sec3/Models/Semantics.lean#L74) |
| `UlmerBialgebras.PreModel.interp_subst` | [`UlmerBialgebras/Sec3/Models/Semantics.lean`](../../UlmerBialgebras/Sec3/Models/Semantics.lean#L101) |
| `UlmerBialgebras.Model.sigTm_subst` | [`UlmerBialgebras/Sec3/Models/Bialgebra.lean`](../../UlmerBialgebras/Sec3/Models/Bialgebra.lean#L321) |

## Check it

From the root of the repository, after `lake build` (see [*Check it yourself*](../../README.md#check-it-yourself)). The Comparator needs the Linux sandbox `bubblewrap` (on Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) and the toolchain's own tools on the `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config Palomar/Thm4_19/comparator.json
```

It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.
