module

-- The Mathlib modules that this file uses. A module that another import already brings in
-- is left out.
public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# A Syntactic Approach to Ulmer's Bialgebras: Example 2.3(2)

This file states results from D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*.
The numbering is that of the arXiv version of the paper, arXiv:2607.19587v2.

## What this file checks

* Example 2.3(2): `UlmerBialgebras.Paper.ex_2_3_2_prod`, `UlmerBialgebras.Paper.ex_2_3_2_prod_lift`,
  `UlmerBialgebras.Paper.ex_2_3_2_ins`, `UlmerBialgebras.Paper.ex_2_3_2_equif`.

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

variable {η θ}

/-- The functor into the equifier induced by a functor `h` on which `η` and `θ` agree. -/
abbrev lift {X : Type*} [Category* X] (h : X ⥤ C)
    (H : Functor.whiskerLeft h η = Functor.whiskerLeft h θ) : X ⥤ Equifier η θ :=
  (objectProperty η θ).lift h (fun x ↦ NatTrans.congr_app H x)
end Equifier
end CategoryTheory
end

/-! ## The lift into an inserter category -/

section
namespace CategoryTheory

namespace Inserter

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

/-- The functor into the inserter induced by a functor `h` and a natural transformation
`h ⋙ F ⟶ h ⋙ G`: it sends `x` to `h x` with the structure morphism `α x`. -/
@[simps]
def lift {X : Type*} [Category* X] (h : X ⥤ C) (α : h ⋙ F ⟶ h ⋙ G) : X ⥤ Inserter F G where
  obj x := ⟨α.app x⟩
  map {_ _} f := ⟨h.map f, α.naturality f⟩
  map_id x := by ext; exact h.map_id x
  map_comp f g := by ext; exact h.map_comp f g
end Inserter
end CategoryTheory
end

/-! The files that the following sections come from import `CategoryTheory.ReflQuiver.toQuiver`
(Mathlib), so it is switched back on. -/
attribute [instance 1000] CategoryTheory.ReflQuiver.toQuiver

/-! ## The statements: Section 2 -/

section
open scoped CategoryTheory.Bicategory

universe u v w u' v' u'' v''

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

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
end
