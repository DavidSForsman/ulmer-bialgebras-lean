module

public import UlmerBialgebras.AppendixA.DefsForest

/-!
# Appendix A: Lemma A.3, Definition A.4 and Theorem A.5 (statements)

`UlmerBialgebras/AppendixA/StatementsA3A5.lean` states two cases of Lemma A.3, for the arrow and
the three-object probes (`appendix_arrow_classification`, `appendix_three_classification`), and
Theorem A.5 for carriers in any universe (`appendix_linear_biDense`). The classification of the
point probe, the transformations out of the arrow probe and the bi-density of two larger classes
are proved in `UlmerBialgebras/Implicit/RepresentablesAndProbes.lean`.

## Main results

* `UlmerBialgebras.Paper.lem_A_3`: a labelled forest has a free enriched category, with hom-objects
  the path labels (Lemma A.3).
* `UlmerBialgebras.Paper.def_A_4_isForest`: the linear graph `0 → 1 → ⋯ → n-1` is a forest
  (Definition A.4).
* `UlmerBialgebras.Paper.appendix_biDense`: the class of point, arrow and three-object linear probes
  is bi-dense (Theorem A.5).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Appendix A (Lemma A.3, Definition A.4, Theorem A.5)
* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal categories
  in particular*][hofstraInnerAutoequivalencesGeneral2024], Lemma 7.1
* [H. Wolff, *V-cat and V-graph*][wolffVcatVgraph1974]
-/

@[expose] public section

universe t w v u

namespace UlmerBialgebras.Paper

open CategoryTheory MonoidalCategory MonoidalOpposite

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-- **Theorem A.5** ([forsman2026syntactic], Appendix A;
[hofstraInnerAutoequivalencesGeneral2024], Lemma 7.1).

```latex
Let $\V$ be a monoidal category with an absorbing initial object. Then the class
$$
A \coloneqq \{\mathbf{1}, \mathbf{2}_x, \mathbf{3}_{x,y} \mid x,y \in \Obj(\V)\}
$$
is bi-dense in the $2$-category $\K \coloneqq \V\text{-}\CAT$.
```

**Reading.**
* $\V$ monoidal category with absorbing initial object ↦ `[MonoidalCategory V]`,
  `Z : MonoidalInitial V`.
* $\K \coloneqq \V\text{-}\CAT$ ↦ `Appendix.PaperVCat V` (in paper's tensor convention).
* class $A \coloneqq \{\mathbf{1}, \mathbf{2}_x, \mathbf{3}_{x,y}\}$ ↦
  `Appendix.IsPaperLinearProbe Z`.
* bi-dense in $\K$ ↦ `IsBiDense (Appendix.IsPaperLinearProbe Z)`.
* the carriers of the `V`-categories are in `Type (max u w)`. The bi-density statement
  `appendix_linear_biDense` takes carriers in any `Type u`.

**Deviations.**
- size: the 2-category `V-CAT` is that of the `V`-categories with objects in
  `Type (max u w)`, at least the universe `Type w` of `V`'s morphisms (the author's choice).
  `appendix_linear_biDense` lifts this restriction: it states the bi-density for carriers in any
  `Type u`, and this statement is its case `u := max u w`.
-/
theorem appendix_biDense (Z : MonoidalInitial V) :
    IsBiDense (Obj := Appendix.PaperVCat.{w, v, max u w} V)
      (Appendix.IsPaperLinearProbe.{w, v, max u w} Z) := sorry


/-- **Lemma A.3** ([forsman2026syntactic], Appendix A; Wolff [wolffVcatVgraph1974]).

```latex
Let $G$ be a forest with a $\V$-labelling $\ell$. Then the $\V$-graph $G_\ell$ has a free
$\V$-category $\overline{G}_\ell$, with objects $G_0$ and hom-objects
$$
\overline{G}_\ell(a,b)=\begin{cases}\ell(p), & \text{if } p\colon a\to b \text{ is a path},\\
0, & \text{otherwise}.\end{cases}
$$
The composition $\overline{G}_\ell(b,c)\otimes \overline{G}_\ell(a,b)\to \overline{G}_\ell(a,c)$
is either the unique morphism from the initial object or the canonical isomorphism
$\ell(q)\otimes \ell(p)\cong \ell(qp)$ induced by the monoidal structure, when paths
$p\colon a\to b$ and $q\colon b\to c$ exist.
```

**Reading.**
* $\V$ with absorbing initial object ↦ `[MonoidalCategory V]`, `Z : MonoidalInitial V`.
* forest $G$ with labelling $\ell$ ↦ a quiver `G : Type u`, `[Quiver.{t} G]`,
  `hG : Appendix.IsForest G`, `ℓ : Appendix.Labelling G V`.
* paths $p\colon a\to b$ ↦ Mathlib's `Quiver.Path a b`.
* free $\V$-category $\overline{G}_\ell$ ↦ `C : Appendix.PaperVCat V`.
* objects $G_0$ ↦ `ι : G ≃ C.carrier`.
* hom-objects $\overline{G}_\ell(a,b)$ ↦
  `θ : ∀ a b p, unmop (ι a ⟶[Vᴹᵒᵖ] ι b) ≅ Appendix.pathLabel ℓ p`
  and initial when no path.
* composition $\overline{G}_\ell(b,c)\otimes \overline{G}_\ell(a,b)\to \overline{G}_\ell(a,c)$ ↦
  `eComp` matches `Appendix.pathLabelCompIso ℓ p q` when paths exist,
  and initial morphism otherwise.
* universal property ↦ bijective correspondence of $\V$-functors `C ⟶ D` with vertex and edge maps,
  for every `D : Appendix.PaperVCat.{w, v, u} V`, whose objects live in the universe `Type u` of the
  vertices of `G`.

**Deviations.**
- size: the universal property is stated against the `V`-categories whose objects live in the
  universe of the forest's vertices (docs/CHALLENGE.md, *Size migration*).
-/
theorem lem_A_3 (Z : MonoidalInitial V) (G : Type u) [Quiver.{t} G] (hG : Appendix.IsForest G)
    (ℓ : Appendix.Labelling G V) :
    ∃ (C : Appendix.PaperVCat.{w, v, u} V) (ι : G ≃ C.carrier)
      (θ : ∀ (a b : G) (p : Quiver.Path a b),
        unmop (ι a ⟶[Vᴹᵒᵖ] ι b) ≅ Appendix.pathLabel ℓ p)
      (incl : ∀ ⦃a b : G⦄ (e : a ⟶ b), ℓ e ⟶ unmop (ι a ⟶[Vᴹᵒᵖ] ι b)),
      (∀ a b : G, IsEmpty (Quiver.Path a b) →
        Nonempty (Limits.IsInitial (unmop (ι a ⟶[Vᴹᵒᵖ] ι b)))) ∧
      (∀ a b c : G, IsEmpty (Quiver.Path a b) ∨ IsEmpty (Quiver.Path b c) →
        Nonempty (Limits.IsInitial (unmop (ι b ⟶[Vᴹᵒᵖ] ι c) ⊗ unmop (ι a ⟶[Vᴹᵒᵖ] ι b)))) ∧
      (∀ (a b c : G) (p : Quiver.Path a b) (q : Quiver.Path b c),
        (eComp Vᴹᵒᵖ (ι a) (ι b) (ι c)).unmop ≫ (θ a c (p.comp q)).hom =
          ((θ b c q).hom ⊗ₘ (θ a b p).hom) ≫ (Appendix.pathLabelCompIso ℓ p q).hom) ∧
      (∀ a : G, (eId Vᴹᵒᵖ (ι a)).unmop ≫ (θ a a Quiver.Path.nil).hom = 𝟙 (𝟙_ V)) ∧
      (∀ ⦃a b : G⦄ (e : a ⟶ b),
        incl e ≫ (θ a b ((Quiver.Path.nil : Quiver.Path a a).cons e)).hom = (ρ_ (ℓ e)).inv) ∧
      ∀ D : Appendix.PaperVCat.{w, v, u} V, Function.Bijective (fun F : C ⟶ D =>
        (⟨fun a => F.obj (ι a), fun a b e => incl e ≫ (F.emap (ι a) (ι b)).unmop⟩ :
          Σ f : G → D.carrier,
            ∀ ⦃a b : G⦄ (e : a ⟶ b), ℓ e ⟶ unmop (f a ⟶[Vᴹᵒᵖ] f b))) := sorry

/-- **Definition A.4** ([forsman2026syntactic], Appendix A).

```latex
For $n\geq1$ and $x_1,\ldots,x_{n-1}\in\V$, the \textbf{linear $\V$-category}
$\mathbf{n}_{x_1,\ldots,x_{n-1}}$ is $\overline{G}_\ell$ for the forest
$0\to1\to\cdots\to n-1$ whose edge $(i-1)\to i$ is labelled by $x_i$ for each $i\leq n-1$.
```

**Reading.**
* linear graph $0\to1\to\cdots\to n-1$ ↦ the quiver `Appendix.LinearGraph n`.
* is a forest ↦ `Appendix.IsForest (Appendix.LinearGraph n)`.

**Deviations.**
- stronger: also covers the linear graph with n = 0 (docs/CHALLENGE.md, *Stronger than the paper*).
-/
theorem def_A_4_isForest (n : ℕ) : Appendix.IsForest (Appendix.LinearGraph.{u} n) := sorry

end UlmerBialgebras.Paper
