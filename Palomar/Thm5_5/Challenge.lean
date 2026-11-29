module

-- The Mathlib modules that this file uses. A module that another import already brings in
-- is left out.
public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# A Syntactic Approach to Ulmer's Bialgebras: Theorem 5.5

This file states results from D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*.
The numbering is that of the arXiv version of the paper, arXiv:2607.19587v2.

## What this file checks

* Theorem 5.5: `UlmerBialgebras.Paper.thm_5_5_1`, `UlmerBialgebras.Paper.thm_5_5_2`.

## How to read it

* The definitions come first, in the order that Lean needs them. They are grouped by
  topic, and each section heading names the topic. The statements come last, under the
  heading *The statements*.
* Each statement is proved by `sorry`, because this file is a challenge. The matching
  solution file proves the same statements. Lean's Comparator checks that it proves
  exactly these statements, using only the axioms `propext`, `Quot.sound` and
  `Classical.choice`.
* The docstring of each statement states or quotes the paper's result. Its *Reading*
  part, when present, says how the paper's notions are expressed in Lean, and its
  *Deviations* part, when present, lists where the Lean statement differs from the paper.
* A key in brackets, such as [forsman2026syntactic] or [LPC], is a key of the file
  `references.bib` at the root of this repository.
* Every notion that this file uses but does not define comes from Mathlib.

## Notation and Lean conventions

* Composition is written in diagram order: `f ≫ g` is g ∘ f, and `F ⋙ G` is G ∘ F.
* Some Mathlib classes hold data (they are `Type`-valued). `Nonempty (IsInitial L)`, `Nonempty
  (RegularEpi f)`, `Nonempty (MonadicRightAdjoint U)` and similar forms turn them into propositions.
  This does not weaken the claim.
* `κ.ord.ToType` is the initial ordinal of the cardinal `κ`, seen as a well-ordered type. A
  `κ`-chain is a functor out of it.
* Universes: `[Category.{v} C]` on `C : Type u` has objects in `u` and morphisms in `v`.
-/

set_option autoImplicit false

@[expose] public section

/-! The files of the formalization that the following sections come from do not import
`CategoryTheory.ReflQuiver.toQuiver` (Mathlib), so it is switched off here, and they elaborate
exactly as there. (It matters in 2-categories: with it, `⟶` between objects of a 2-category resolves
through `ReflQuiver` instead of the 2-category's own composition.) -/
attribute [-instance] CategoryTheory.ReflQuiver.toQuiver

/-! ## Equifier categories -/

section
namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

/-- The objects on which `η` and `θ` agree. -/
def Equifier.objectProperty (η θ : F ⟶ G) : ObjectProperty C := fun X ↦ η.app X = θ.app X

/-- The *equifier* of `η θ : F ⟶ G`: the full subcategory of the objects where they agree. -/
abbrev Equifier (η θ : F ⟶ G) := (Equifier.objectProperty η θ).FullSubcategory

namespace Equifier

variable (η θ : F ⟶ G)

/-- The inclusion of the equifier, `Equifier η θ ⥤ C`. -/
abbrev proj : Equifier η θ ⥤ C := (objectProperty η θ).ι
end Equifier
end CategoryTheory
end

/-! The files that the following sections come from import `CategoryTheory.ReflQuiver.toQuiver`
(Mathlib), so it is switched back on. -/
attribute [instance 1000] CategoryTheory.ReflQuiver.toQuiver

/-! ## Relative left adjoints -/

section
universe v v' u u'

namespace UlmerBialgebras

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An `F`-relative left adjoint of `G`: an endofunctor `L` of `C` together with a
bijection `(L x ⟶ y) ≃ (F x ⟶ G y)` natural in `x` and `y`. -/
structure RelLeftAdjoint (F G : C ⥤ D) (L : C ⥤ C) where
  /-- The transposition bijection. -/
  homEquiv (x y : C) : (L.obj x ⟶ y) ≃ (F.obj x ⟶ G.obj y)
  /-- Naturality in the first variable. -/
  homEquiv_naturality_left {x x' y : C} (f : x' ⟶ x) (g : L.obj x ⟶ y) :
    homEquiv x' y (L.map f ≫ g) = F.map f ≫ homEquiv x y g
  /-- Naturality in the second variable. -/
  homEquiv_naturality_right {x y y' : C} (g : L.obj x ⟶ y) (h : y ⟶ y') :
    homEquiv x y' (g ≫ h) = homEquiv x y g ≫ G.map h
end UlmerBialgebras
end

/-! ## Section 5: supplementary definitions -/

section
universe u v w u' v'

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-- **Definition 5.4** ([forsman2026syntactic]): `C` is `κ_≤`-cocomplete: it has colimits of
`μ`-chains for every infinite cardinal `μ ≤ κ` (a `μ`-chain is a functor out of `μ`, viewed as a
well-ordered set). -/
def HasChainColimitsUpTo (κ : Cardinal.{w}) (C : Type u) [Category.{v} C] : Prop :=
  ∀ μ : Cardinal.{w}, Cardinal.aleph0 ≤ μ → μ ≤ κ → HasColimitsOfShape μ.ord.ToType C

/-- `F` preserves the joint epicness of colimiting cocones of shape `J`. -/
def PreservesJointEpiOfShape (J : Type w) [Category.{v'} J] {C : Type u} [Category.{v} C]
    {D : Type u'} [Category D] (F : C ⥤ D) : Prop :=
  ∀ (Kd : J ⥤ C) (c : Cocone Kd), IsColimit c → ∀ ⦃y : D⦄ (p q : F.obj c.pt ⟶ y),
    (∀ j, F.map (c.ι.app j) ≫ p = F.map (c.ι.app j) ≫ q) → p = q
end UlmerBialgebras.Paper
end

/-! ## The statements: Section 5: free algebras, monadicity, local presentability -/

section
universe u v w u' v'

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section Thm55

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **Theorem 5.5 (1)** ([forsman2026syntactic], §5).

```latex
Let $\kappa$ be an infinite cardinal and let $F,G\colon \C\to \D$ be functors with $\C$
$\kappa_\leq$-cocomplete. Assume that $G$ has an $F$-relative left adjoint $L$.\footnote{An
$F$-relative left adjoint $L$ for $G$ means that there is an isomorphism
$\hom(Lx,y)\cong\hom(Fx,Gy)$ natural in $x$ and $y$. If $G$ has a left adjoint $l$, then $L \cong
lF$ \cite{ulmerPropertiesDenseRelative1968}} Then the following assertions hold:
```

```latex
\item If $\C$ has finite coproducts and $F$ preserves $\kappa$-colimits, then $U\colon
\Ins(F,G)\to \C$ is monadic.
```

**Reading.**
* "$\kappa_\leq$-cocomplete" ↦ `HasChainColimitsUpTo κ C`.
* "$G$ has an $F$-relative left adjoint $L$" ↦ `ra : RelLeftAdjoint F G L`.
* "$F$ preserves $\kappa$-colimits" ↦ `PreservesColimitsOfShape κ.ord.ToType F`.
* "$U\colon \Ins(F,G)\to \C$ is monadic" ↦ `MonadicRightAdjoint (CategoryTheory.Inserter.proj F G)`.

**Deviations.** none recorded.
-/
theorem thm_5_5_1 (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ) (F G : C ⥤ D) (L : C ⥤ C)
    (ra : RelLeftAdjoint F G L) (hC : HasChainColimitsUpTo κ C) [HasFiniteCoproducts C]
    (hF : PreservesColimitsOfShape κ.ord.ToType F) :
    Nonempty (MonadicRightAdjoint (CategoryTheory.Inserter.proj F G)) := sorry

/-- **Theorem 5.5 (2)** ([forsman2026syntactic], §5).

```latex
Let $\kappa$ be an infinite cardinal and let $F,G\colon \C\to \D$ be functors with $\C$
$\kappa_\leq$-cocomplete. Assume that $G$ has an $F$-relative left adjoint $L$.\footnote{An
$F$-relative left adjoint $L$ for $G$ means that there is an isomorphism
$\hom(Lx,y)\cong\hom(Fx,Gy)$ natural in $x$ and $y$. If $G$ has a left adjoint $l$, then $L \cong
lF$ \cite{ulmerPropertiesDenseRelative1968}} Then the following assertions hold:
```

```latex
\item Let $\alpha,\beta\colon F\Rightarrow G$ be natural transformations. If $\C$ has coequalizers
and $F$ preserves joint epicness of colimiting cocones of $\kappa$-chains, then the forgetful
functor $U\colon \Eq(\alpha,\beta)\to \C$ is monadic.
```

**Reading.**
* "$\kappa_\leq$-cocomplete" ↦ `HasChainColimitsUpTo κ C`.
* "$G$ has an $F$-relative left adjoint $L$" ↦ `ra : RelLeftAdjoint F G L`.
* "$F$ preserves joint epicness of colimiting cocones of $\kappa$-chains" ↦
  `PreservesJointEpiOfShape κ.ord.ToType F`.
* "$U\colon \Eq(\alpha,\beta)\to \C$ is monadic" ↦
  `MonadicRightAdjoint (CategoryTheory.Equifier.proj α β)`.

**Deviations.** none recorded.
-/
theorem thm_5_5_2 (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ) (F G : C ⥤ D) (L : C ⥤ C)
    (ra : RelLeftAdjoint F G L) (α β : F ⟶ G) (hC : HasChainColimitsUpTo κ C)
    [HasCoequalizers C] (hF : PreservesJointEpiOfShape κ.ord.ToType F) :
    Nonempty (MonadicRightAdjoint (CategoryTheory.Equifier.proj α β)) := sorry
end Thm55
end UlmerBialgebras.Paper
end
