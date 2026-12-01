# Palomar entry: Example 2.3 (2)

Example 2.3 (2) of the paper (the accessible categories are closed under products, inserters and equifiers), stated with Mathlib alone, for the Palomar Registry.

Example 2.3 (2) is formalized for the 2-category `ACC` of accessible categories; its enriched case
`V-ACC` is not formalized.

| File | Contents |
|---|---|
| [`Challenge.lean`](Challenge.lean) | The statement and the definitions it needs, with `sorry` in place of the proofs. It imports only Mathlib. |
| [`Solution.lean`](Solution.lean) | Imports the modules of this repository that prove the same statements, under the same names. |
| [`comparator.json`](comparator.json) | The configuration of Lean's Comparator: the checked statements and the three permitted axioms. |

## Where the proofs are

| Statement | Proof |
|---|---|
| `UlmerBialgebras.Paper.ex_2_3_2_equif` | [`UlmerBialgebras/Sec2/Proofs.lean`](../../UlmerBialgebras/Sec2/Proofs.lean#L121) |
| `UlmerBialgebras.Paper.ex_2_3_2_ins` | [`UlmerBialgebras/Sec2/Proofs.lean`](../../UlmerBialgebras/Sec2/Proofs.lean#L108) |
| `UlmerBialgebras.Paper.ex_2_3_2_prod` | [`UlmerBialgebras/Sec2/Proofs.lean`](../../UlmerBialgebras/Sec2/Proofs.lean#L87) |
| `UlmerBialgebras.Paper.ex_2_3_2_prod_lift` | [`UlmerBialgebras/Sec2/Proofs.lean`](../../UlmerBialgebras/Sec2/Proofs.lean#L95) |

## Check it

From the root of the repository, after `lake build` (see [*Check it yourself*](../../README.md#check-it-yourself)). The Comparator needs the Linux sandbox `bubblewrap` (on Debian or Ubuntu, `sudo apt-get install bubblewrap`, and from Ubuntu 24.04 also `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) and the toolchain's own tools on the `PATH`:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config Palomar/Ex2_3_2/comparator.json
```

It should end with `Lean default kernel accepts the solution` and `Your solution is okay!`.
