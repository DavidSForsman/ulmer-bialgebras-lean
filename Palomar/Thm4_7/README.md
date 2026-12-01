# Palomar entry: Theorem 4.7

Theorem 4.7 of the paper (*Lifting Kan Extensions Along PIE Limits*), stated with Mathlib alone, for the Palomar Registry.

| File | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it needs, with `sorry` in place of the proofs. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the modules of this repository that prove the same statements, under the same names. |
| [`comparator.json`](comparator.json) | The configuration of Lean's Comparator: the checked statements and the three permitted axioms. |

## Where the proofs are

| Statement | Proof |
|---|---|
| `UlmerBialgebras.Paper.thm_4_7_1_creates` | [`UlmerBialgebras/Sec4/Proofs.lean`](../../UlmerBialgebras/Sec4/Proofs.lean#L126) |
| `UlmerBialgebras.Paper.thm_4_7_1_preserves` | [`UlmerBialgebras/Sec4/Proofs.lean`](../../UlmerBialgebras/Sec4/Proofs.lean#L119) |
| `UlmerBialgebras.Paper.thm_4_7_1_quotient` | [`UlmerBialgebras/Sec4/Proofs.lean`](../../UlmerBialgebras/Sec4/Proofs.lean#L138) |
| `UlmerBialgebras.Paper.thm_4_7_2_left` | [`UlmerBialgebras/Sec4/Proofs.lean`](../../UlmerBialgebras/Sec4/Proofs.lean#L160) |
| `UlmerBialgebras.Paper.thm_4_7_2_right` | [`UlmerBialgebras/Sec4/Proofs.lean`](../../UlmerBialgebras/Sec4/Proofs.lean#L169) |
| `UlmerBialgebras.Paper.thm_4_7_3_left` | [`UlmerBialgebras/Sec4/Proofs.lean`](../../UlmerBialgebras/Sec4/Proofs.lean#L180) |
| `UlmerBialgebras.Paper.thm_4_7_3_right` | [`UlmerBialgebras/Sec4/Proofs.lean`](../../UlmerBialgebras/Sec4/Proofs.lean#L190) |

## Check it

From the root of the repository, after `lake build` (see [*Check it yourself*](../../README.md#check-it-yourself)). The Comparator needs the Linux sandbox `bubblewrap` (on Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) and the toolchain's own tools on the `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config Palomar/Thm4_7/comparator.json
```

It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.
