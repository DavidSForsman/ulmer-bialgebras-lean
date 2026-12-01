# Palomar entry: Theorem 5.10

Theorem 5.10 of the paper (*Accessible Adjoint Functor Theorem*), stated with Mathlib alone, for the Palomar Registry.

This entry states Theorem 5.10 as the paper does. The repository's
[`comparator.json`](../../comparator.json) also checks a refinement that this entry leaves out:
`thm_5_10_2_cardinal`.

| File | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it needs, with `sorry` in place of the proofs. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the modules of this repository that prove the same statements, under the same names. |
| [`comparator.json`](comparator.json) | The configuration of Lean's Comparator: the checked statements and the three permitted axioms. |

## Where the proofs are

| Statement | Proof |
|---|---|
| `UlmerBialgebras.Paper.thm_5_10_1` | [`UlmerBialgebras/Sec5/Proofs.lean`](../../UlmerBialgebras/Sec5/Proofs.lean#L345) |
| `UlmerBialgebras.Paper.thm_5_10_2` | [`UlmerBialgebras/Sec5/Proofs.lean`](../../UlmerBialgebras/Sec5/Proofs.lean#L356) |

## Check it

From the root of the repository, after `lake build` (see [*Check it yourself*](../../README.md#check-it-yourself)). The Comparator needs the Linux sandbox `bubblewrap` (on Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) and the toolchain's own tools on the `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config Palomar/Thm5_10/comparator.json
```

It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.
