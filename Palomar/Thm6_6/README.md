# Palomar entry: Theorem 6.6

Theorem 6.6 of the paper (factorization systems, regularity and Barr-exactness of bialgebras), stated with Mathlib alone, for the Palomar Registry.

| File | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it needs, with `sorry` in place of the proofs. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the modules of this repository that prove the same statements, under the same names. |
| [`comparator.json`](comparator.json) | The configuration of Lean's Comparator: the checked statements and the three permitted axioms. |

## Where the proofs are

| Statement | Proof |
|---|---|
| `UlmerBialgebras.Paper.thm_6_6_1` | [`UlmerBialgebras/Sec6/ProofsThm6_6.lean`](../../UlmerBialgebras/Sec6/ProofsThm6_6.lean#L35) |
| `UlmerBialgebras.Paper.thm_6_6_2` | [`UlmerBialgebras/Sec6/ProofsThm6_6.lean`](../../UlmerBialgebras/Sec6/ProofsThm6_6.lean#L59) |
| `UlmerBialgebras.Paper.thm_6_6_3` | [`UlmerBialgebras/Sec6/ProofsThm6_6.lean`](../../UlmerBialgebras/Sec6/ProofsThm6_6.lean#L119) |
| `UlmerBialgebras.Paper.thm_6_6_3_coeq` | [`UlmerBialgebras/Sec6/ProofsThm6_6.lean`](../../UlmerBialgebras/Sec6/ProofsThm6_6.lean#L178) |

## Check it

From the root of the repository, after `lake build` (see [*Check it yourself*](../../README.md#check-it-yourself)). The Comparator needs the Linux sandbox `bubblewrap` (on Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) and the toolchain's own tools on the `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config Palomar/Thm6_6/comparator.json
```

It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.
