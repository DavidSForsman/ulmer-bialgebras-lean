module

public import UlmerBialgebras.Sec3.DefsTransposedDatum

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Section 2: 2-categorical preliminaries and PIE limits (statements)

Checked statements for Section 2 of [forsman2026syntactic]: PIE limits in `CAT`
(Remark 2.2) and closure of `CAT` and `ACC` under PIE limits (Example 2.3). The `V-ACC` case of
Example 2.3 (2), which the paper cites, is not formalized.

## Main results

* `UlmerBialgebras.Paper.rem_2_2_prod`, `UlmerBialgebras.Paper.rem_2_2_ins`,
  `UlmerBialgebras.Paper.rem_2_2_equif`
* `UlmerBialgebras.Paper.ex_2_3_1`
* `UlmerBialgebras.Paper.ex_2_3_2_prod`, `UlmerBialgebras.Paper.ex_2_3_2_prod_lift`,
  `UlmerBialgebras.Paper.ex_2_3_2_ins`, `UlmerBialgebras.Paper.ex_2_3_2_equif`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 2 (Remark 2.2 and Example 2.3)
-/

universe u v w u' v' u'' v'' u₁ u₂ u₃ s₁ s₂ s₃ uᵥ u𝓌

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-! ## Section 2 -/

/-- **Example 2.3 (1)** ([forsman2026syntactic], §2).

```latex
We give some examples of $2$-categories with PIE limits:
```

```latex
\item The $2$-category $\CAT$ of locally small categories has all PIE limits.
```

**Reading.**
* "has all PIE limits" ↦ chosen strict products of families indexed by a type in `Type w`
  (`HasChosenProductsOfSize.{w}`), in `Cat.{max w v, max w u}` (for `w = 0` this stays in
  `Cat.{v, u}`); chosen strict inserters in `Cat.{v, max u v}`; chosen strict equifiers in
  `Cat.{v, u}`.

**Deviations.** none recorded.
-/
theorem ex_2_3_1 :
    Nonempty (HasChosenProductsOfSize.{w} Cat.{max w v, max w u}) ∧
      Nonempty (HasChosenInserters Cat.{v, max u v}) ∧
      Nonempty (HasChosenEquifiers Cat.{v, u}) := sorry

/-- **Remark 2.2, products** ([forsman2026syntactic], §2).

```latex
In the $2$-category $\CAT$, small products are standard cartesian products of categories, and
inserters and equifiers are computed explicitly:
```

**Reading.**
* "small products are standard cartesian products of categories" ↦ for a family `c : ι → Cat`
  indexed by `ι : Type w`, a product `P : Product c` whose apex is the category of families
  `∀ i, c i` and whose projections are the evaluation functors `Pi.eval`.
* `HEq` compares the projections, whose types agree only through the first equation.

**Deviations.** none recorded.
-/
theorem rem_2_2_prod {ι : Type w} (c : ι → Cat.{max w v, max w u}) :
    ∃ P : Product c, P.pt = Cat.of (∀ i, (c i : Type (max w u))) ∧
      HEq P.π (fun i => (Pi.eval (fun j => (c j : Type (max w u))) i).toCatHom) := sorry

/-- **Remark 2.2, inserters** ([forsman2026syntactic], §2).

```latex
In the $2$-category $\CAT$, small products are standard cartesian products of categories, and
inserters and equifiers are computed explicitly:
```

```latex
Let $F, G \colon \C \to \D$ be parallel functors. The \textbf{inserter category} $\Ins(F, G)$ has as
objects pairs $(c, \alpha\colon Fc\to Gc)$, where $c$ is an object of $\C$ and $\alpha$ is a
morphism in $\D$.
```

```latex
The universal functor $U \colon \Ins(F, G) \to \C$ is the forgetful functor $f\colon (c,\alpha)\to
(d,\beta)\mapsto f\colon c\to d$, and the universal natural transformation $\phi$ has components
$\phi_{(c,\alpha)} = \alpha$.
```

**Reading.**
* $\Ins(F, G)$ ↦ `CategoryTheory.Inserter F.toFunctor G.toFunctor`, the category of pairs
  $(c, \alpha\colon Fc \to Gc)$ (`Foundations/CategoryTheory/Limits/InsEqCat.lean`).
* $U$ and $\phi$ ↦ `CategoryTheory.Inserter.proj` and `CategoryTheory.Inserter.τ`: an inserter
  `I : Inserter F G` in $\CAT$ exists with this apex, 1-cell and 2-cell (`HEq`, as the types agree
  only through the first equation).

**Deviations.** none recorded.
-/
theorem rem_2_2_ins {C D : Cat.{v, max u v}} (F G : C ⟶ D) :
    ∃ I : Inserter F G, I.pt = Cat.of (CategoryTheory.Inserter F.toFunctor G.toFunctor) ∧
      HEq I.u ((CategoryTheory.Inserter.proj F.toFunctor G.toFunctor).toCatHom) ∧
      HEq I.φ ((CategoryTheory.Inserter.τ F.toFunctor G.toFunctor).toCatHom₂) := sorry

/-- **Remark 2.2, equifiers** ([forsman2026syntactic], §2).

```latex
In the $2$-category $\CAT$, small products are standard cartesian products of categories, and
inserters and equifiers are computed explicitly:
```

```latex
Let $\eta,\theta\colon F\Rightarrow G\colon \C\to \D$ be natural transformations. The
\textbf{equifier category} $\Eq(\eta, \theta)$ is the full subcategory of $\C$ consisting of those
objects $c$ for which $\eta_c = \theta_c$. The universal functor $E \colon \Eq(\eta, \theta) \to \C$
is the canonical fully faithful inclusion.
```

**Reading.**
* $\Eq(\eta, \theta)$ ↦ `CategoryTheory.Equifier η.toNatTrans θ.toNatTrans`, the full subcategory
  of objects $c$ with $\eta_c = \theta_c$ (`Foundations/CategoryTheory/Limits/InsEqCat.lean`).
* $E$ ↦ `CategoryTheory.Equifier.proj`: an equifier `E : Equifier η θ` in $\CAT$ exists with this
  apex and 1-cell (`HEq`, as the types agree only through the first equation).

**Deviations.** none recorded.
-/
theorem rem_2_2_equif {C D : Cat.{v, u}} {F G : C ⟶ D} (η θ : F ⟶ G) :
    ∃ E : Equifier η θ, E.pt = Cat.of (CategoryTheory.Equifier η.toNatTrans θ.toNatTrans) ∧
      HEq E.e ((CategoryTheory.Equifier.proj η.toNatTrans θ.toNatTrans).toCatHom) := sorry

section AccPIE

/-- **Example 2.3 (2), products** ([forsman2026syntactic], §2; [MakkaiPare1989AccessibleCategories],
[LPC]).

```latex
\item The $2$-category $\ACC$ of accessible categories, accessible functors and natural
transformations is closed under the PIE limits of $\CAT$ \cite{MakkaiPare1989AccessibleCategories,
LPC}.
```

**Reading.**
* "closed under the PIE limits of $\CAT$", products ↦ a small product of accessible categories is
  accessible, and the projections are accessible functors.
* "accessible functor" (in the paper's sense: between accessible categories) ↦
  `Functor.IsAccessible.{w}` plus `IsAccessibleCategory.{w}` on its domain and codomain;
  Mathlib's predicate does not include the latter.

**Deviations.**
- scope: part (2) is formalized for the ordinary `ACC` case only; its `V-ACC` case, which the paper
  cites ([LACK2023107196], Theorems 5.5 and 5.9), is not formalized (docs/CHALLENGE.md, *Parts left
  out*).
-/
theorem ex_2_3_2_prod {ι : Type w} (C : ι → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, IsAccessibleCategory.{w} (C i)] :
    IsAccessibleCategory.{w} (∀ i, C i) ∧
      ∀ i, Functor.IsAccessible.{w} (Pi.eval C i) := sorry

/-- **Example 2.3 (2), products, universal property in `ACC`** ([forsman2026syntactic], §2;
[MakkaiPare1989AccessibleCategories], [LPC]).

```latex
\item The $2$-category $\ACC$ of accessible categories, accessible functors and natural
transformations is closed under the PIE limits of $\CAT$ \cite{MakkaiPare1989AccessibleCategories,
LPC}.
```

**Reading.**
* "closed under the PIE limits of $\CAT$", universal property of products in $\ACC$ ↦ the functor
  `Functor.pi' g` into a product induced by accessible functors `g i : X ⥤ C i` is accessible.
* "accessible functor" (in the paper's sense: between accessible categories) ↦
  `Functor.IsAccessible.{w}`, without `IsAccessibleCategory.{w}` on its domain and codomain: the
  statement holds without it, and the proof does not use it.

**Deviations.**
- stronger: does not assume that the `C i` and `X` are accessible.
- scope: part (2) is formalized for the ordinary `ACC` case only; its `V-ACC` case, which the paper
  cites ([LACK2023107196], Theorems 5.5 and 5.9), is not formalized (docs/CHALLENGE.md, *Parts left
  out*).
-/
theorem ex_2_3_2_prod_lift {ι : Type w} (C : ι → Type u) [∀ i, Category.{v} (C i)]
    {X : Type u''} [Category.{v''} X] (g : ∀ i, X ⥤ C i) [∀ i, Functor.IsAccessible.{w} (g i)] :
    Functor.IsAccessible.{w} (Functor.pi' g) := sorry

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **Example 2.3 (2), inserters** ([forsman2026syntactic], §2;
[MakkaiPare1989AccessibleCategories], [LPC]).

```latex
\item The $2$-category $\ACC$ of accessible categories, accessible functors and natural
transformations is closed under the PIE limits of $\CAT$ \cite{MakkaiPare1989AccessibleCategories,
LPC}.
```

**Reading.**
* "closed under the PIE limits of $\CAT$", inserters ↦ the inserter of two accessible functors
  between accessible categories is accessible, its forgetful functor is accessible, and the functor
  into it induced by an accessible functor is accessible.
* "accessible functor" (in the paper's sense: between accessible categories) ↦
  `Functor.IsAccessible.{w}` plus `IsAccessibleCategory.{w}` on its domain and codomain;
  Mathlib's predicate does not include the latter.

**Deviations.**
- scope: part (2) is formalized for the ordinary `ACC` case only; its `V-ACC` case, which the paper
  cites ([LACK2023107196], Theorems 5.5 and 5.9), is not formalized (docs/CHALLENGE.md, *Parts left
  out*).
-/
theorem ex_2_3_2_ins [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    (F G : C ⥤ D) [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] :
    IsAccessibleCategory.{w} (CategoryTheory.Inserter F G) ∧
      Functor.IsAccessible.{w} (CategoryTheory.Inserter.proj F G) ∧
      ∀ {X : Type u''} [Category.{v''} X] [IsAccessibleCategory.{w} X] (h : X ⥤ C)
        (α : h ⋙ F ⟶ h ⋙ G), Functor.IsAccessible.{w} h →
          Functor.IsAccessible.{w} (CategoryTheory.Inserter.lift h α) := sorry

/-- **Example 2.3 (2), equifiers** ([forsman2026syntactic], §2;
[MakkaiPare1989AccessibleCategories], [LPC]).

```latex
\item The $2$-category $\ACC$ of accessible categories, accessible functors and natural
transformations is closed under the PIE limits of $\CAT$ \cite{MakkaiPare1989AccessibleCategories,
LPC}.
```

**Reading.**
* "closed under the PIE limits of $\CAT$", equifiers ↦ the equifier of two natural
  transformations between accessible functors between accessible categories is accessible, its
  forgetful functor is accessible, and the functor into it induced by an accessible functor is
  accessible.
* "accessible functor" (in the paper's sense: between accessible categories) ↦
  `Functor.IsAccessible.{w}` plus `IsAccessibleCategory.{w}` on its domain and codomain;
  Mathlib's predicate does not include the latter.

**Deviations.**
- scope: part (2) is formalized for the ordinary `ACC` case only; its `V-ACC` case, which the paper
  cites ([LACK2023107196], Theorems 5.5 and 5.9), is not formalized (docs/CHALLENGE.md, *Parts left
  out*).
-/
theorem ex_2_3_2_equif [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    {F G : C ⥤ D} [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] (η θ : F ⟶ G) :
    IsAccessibleCategory.{w} (CategoryTheory.Equifier η θ) ∧
      Functor.IsAccessible.{w} (CategoryTheory.Equifier.proj η θ) ∧
      ∀ {X : Type u''} [Category.{v''} X] [IsAccessibleCategory.{w} X] (h : X ⥤ C)
        (H : Functor.whiskerLeft h η = Functor.whiskerLeft h θ), Functor.IsAccessible.{w} h →
          Functor.IsAccessible.{w} (CategoryTheory.Equifier.lift h H) := sorry

end AccPIE

end UlmerBialgebras.Paper
