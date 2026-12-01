# Palomar entry: Theorem 7.7

Theorem 7.7 of the paper (representable local presentability and (co)monadicity), stated with Mathlib alone, for the Palomar Registry.

| File | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it needs, with `sorry` in place of the proofs. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the modules of this repository that prove the same statements, under the same names. |
| [`comparator.json`](comparator.json) | The configuration of Lean's Comparator: the checked statements and the three permitted axioms. |

## Where the proofs are

| Statement | Proof |
|---|---|
| `UlmerBialgebras.Paper.thm_7_7` | [`UlmerBialgebras/Sec7/Proofs.lean`](../../UlmerBialgebras/Sec7/Proofs.lean#L147) |
| `UlmerBialgebras.Paper.thm_7_7_monadic` | [`UlmerBialgebras/Sec7/Proofs.lean`](../../UlmerBialgebras/Sec7/Proofs.lean#L170) |

The challenge also states the lemmas that its definitions need (proof fields of structures, casts), with `sorry`. They are proved in the library, and the Comparator checks those proofs:

| Lemma | Proof |
|---|---|
| `CategoryTheory.Bicategory.Adjunction.postcompUnit_naturality` | [`UlmerBialgebras/Sec7/Density/AAdjointRep.lean`](../../UlmerBialgebras/Sec7/Density/AAdjointRep.lean#L48) |
| `CategoryTheory.Bicategory.Adjunction.postcompCounit_naturality` | [`UlmerBialgebras/Sec7/Density/AAdjointRep.lean`](../../UlmerBialgebras/Sec7/Density/AAdjointRep.lean#L66) |
| `CategoryTheory.Bicategory.Adjunction.postcompAdj_left_triangle` | [`UlmerBialgebras/Sec7/Density/AAdjointRep.lean`](../../UlmerBialgebras/Sec7/Density/AAdjointRep.lean#L82) |
| `CategoryTheory.Bicategory.Adjunction.postcompAdj_right_triangle` | [`UlmerBialgebras/Sec7/Density/AAdjointRep.lean`](../../UlmerBialgebras/Sec7/Density/AAdjointRep.lean#L98) |

## Check it

From the root of the repository, after `lake build` (see [*Check it yourself*](../../README.md#check-it-yourself)). The Comparator needs the Linux sandbox `bubblewrap` (on Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) and the toolchain's own tools on the `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config Palomar/Thm7_7/comparator.json
```

It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.
