module

public import UlmerBialgebras.Sec4.DefsRelativelyAlgebraic

/-!
# The paragraph after Corollary 4.11: relatively (co)algebraic data and theories (statements)

The paper's unnumbered paragraph after Corollary 4.11, for the notions of Definition 4.9
(`UlmerBialgebras/Sec4/DefsRelativelyAlgebraic.lean`). Its creation statement for a theory in a
model is `UlmerBialgebras.Paper.after_4_11_creates`, in `UlmerBialgebras/Sec4/Statements.lean`.

## Main results

* `UlmerBialgebras.Paper.after_4_11_algebraic_datum`: for a relatively algebraic datum `B`, `u_B`
  strictly creates right Kan extensions.
* `UlmerBialgebras.Paper.after_4_11_coalgebraic_datum`: for a relatively coalgebraic datum `B`,
  `u_B` strictly creates left Kan extensions.
* `UlmerBialgebras.Paper.after_4_11_theories`: an algebraic (resp. coalgebraic) theory is relatively
  algebraic (resp. relatively coalgebraic) in the model `M`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Section 4,
  the paragraph after Corollary 4.11 (with Definition 4.9)
-/

@[expose] public section

universe u v w uu₁ uu₂ uu₃ s₁ s₂ s₃

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section Datum
variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

/-- **The paragraph after Corollary 4.11, relatively algebraic data** ([forsman2026syntactic], §4).

```latex
Theorem \ref{thm:pie_kan_creation}(1) shows that all (co)algebraic theories $T$ are
$M$-relatively (co)algebraic in any $\Sigma$-model $M$. Corollary
\ref{cor:strictCreationToBialgebraicDatumObjectsKan} shows, for any morphism $k$ in $\K$, that the
$k$-(co)limits of $\BialgB$ are strictly created via the canonical morphism, when $\B$ is relatively
(co)algebraic.
```

**Reading.**
* "$\B$ is relatively algebraic" ↦ `h : B.IsRelativelyAlgebraic` (Definition 4.9).
* "the $k$-limits of $\BialgB$ are strictly created via the canonical morphism" ↦
  `StrictlyCreatesRightKan k d (B.uB E)` for every `d : I ⟶ E.pt`: `E` is any equifier of `B.α`,
  `B.β` (the object $\mathrm{Bialg}(\B)$), and `B.uB E` is the canonical morphism $u_\B$.
* "for any morphism $k$ in $\K$" ↦ the argument `k : I ⟶ X`.

**Deviations.** none recorded.
-/
theorem after_4_11_algebraic_datum (B : BialgDatum (Obj := Obj))
    (h : B.IsRelativelyAlgebraic) (E : Equifier B.α B.β) {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ E.pt) : StrictlyCreatesRightKan k d (B.uB E) := sorry

/-- **The paragraph after Corollary 4.11, relatively coalgebraic data** ([forsman2026syntactic],
§4).

```latex
Theorem \ref{thm:pie_kan_creation}(1) shows that all (co)algebraic theories $T$ are
$M$-relatively (co)algebraic in any $\Sigma$-model $M$. Corollary
\ref{cor:strictCreationToBialgebraicDatumObjectsKan} shows, for any morphism $k$ in $\K$, that the
$k$-(co)limits of $\BialgB$ are strictly created via the canonical morphism, when $\B$ is relatively
(co)algebraic.
```

**Reading.**
* "$\B$ is relatively coalgebraic" ↦ `h : B.IsRelativelyCoalgebraic` (Definition 4.9).
* "the $k$-colimits of $\BialgB$ are strictly created via the canonical morphism" ↦
  `StrictlyCreatesLeftKan k d (B.uB E)` for every `d : I ⟶ E.pt`: `E` is any equifier of `B.α`,
  `B.β` (the object $\mathrm{Bialg}(\B)$), and `B.uB E` is the canonical morphism $u_\B$.
* "for any morphism $k$ in $\K$" ↦ the argument `k : I ⟶ X`.

**Deviations.** none recorded.
-/
theorem after_4_11_coalgebraic_datum (B : BialgDatum (Obj := Obj))
    (h : B.IsRelativelyCoalgebraic) (E : Equifier B.α B.β) {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ E.pt) : StrictlyCreatesLeftKan k d (B.uB E) := sorry

end Datum

section Theory
variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj] [HasChosenFinProducts.{u,
  v, w} Obj]
  [HasChosenInserters.{u, v, w} Obj]
variable {Sg : TwoSig.{uu₁, uu₂, uu₃}} (M : Model Sg Obj) (sg : OneSig.{uu₁, uu₂, uu₃, s₁, s₂} Sg)
  [HasChosenProductsOfSize.{s₁, u, v, w} Obj] [HasChosenProductsOfSize.{s₂, u, v, w} Obj]
  (T : Theory.{uu₁, uu₂, uu₃, s₁, s₂, s₃} sg) [HasChosenProductsOfSize.{s₃, u, v, w} Obj]

/-- **The paragraph after Corollary 4.11, (co)algebraic theories** ([forsman2026syntactic], §4).

```latex
Theorem \ref{thm:pie_kan_creation}(1) shows that all (co)algebraic theories $T$ are
$M$-relatively (co)algebraic in any $\Sigma$-model $M$. Corollary
\ref{cor:strictCreationToBialgebraicDatumObjectsKan} shows, for any morphism $k$ in $\K$, that the
$k$-(co)limits of $\BialgB$ are strictly created via the canonical morphism, when $\B$ is relatively
(co)algebraic.
```

**Reading.**
* "all (co)algebraic theories $T$ are $M$-relatively (co)algebraic in any $\Sigma$-model $M$" ↦
  `T.IsAlgebraic → Model.IsRelativelyAlgebraic M sg T` and
  `T.IsCoalgebraic → Model.IsRelativelyCoalgebraic M sg T`, for every model `M`.
* "$M$-relatively (co)algebraic" ↦ `Model.IsRelativelyAlgebraic M sg T`: the datum
  `modelDatum M sg T` of `T` in `M` is relatively algebraic (Definition 4.9); dually.

**Deviations.** none recorded.
-/
theorem after_4_11_theories :
    (T.IsAlgebraic → Model.IsRelativelyAlgebraic M sg T) ∧
      (T.IsCoalgebraic → Model.IsRelativelyCoalgebraic M sg T) := sorry

end Theory
end UlmerBialgebras.Paper
