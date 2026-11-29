module

-- The Mathlib modules that this file uses. A module that another import already brings in
-- is left out.
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# A Syntactic Approach to Ulmer's Bialgebras: Theorem 5.10

This file states results from D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*.
The numbering is that of the arXiv version of the paper, arXiv:2607.19587v2.

## What this file checks

* Theorem 5.10 (Accessible Adjoint Functor Theorem): `UlmerBialgebras.Paper.thm_5_10_1`,
  `UlmerBialgebras.Paper.thm_5_10_2`.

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

* Universes: `[Category.{v} C]` on `C : Type u` has objects in `u` and morphisms in `v`.
-/

set_option autoImplicit false

@[expose] public section

/-! ## The statements: Section 5: free algebras, monadicity, local presentability -/

section
universe u v w u' v'

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section AAFT

/-- **Theorem 5.10 (1)** ([forsman2026syntactic], §5).

```latex
Let $F\colon \C\to \D$ be a functor with $\C$ locally presentable. Then the following hold:
```

```latex
\item If $F$ preserves colimits and $\D$ is locally small, then $F$ is a left adjoint.
```

**Reading.**
* "$\C$ locally presentable" ↦ `IsLocallyPresentable C`.
* "$F$ preserves colimits and $\D$ is locally small" ↦ `PreservesColimitsOfSize.{w, w} F` and
  `[LocallySmall.{w} D]`; `C` has its homs in any `v`.
* "$F$ is a left adjoint" ↦ `F.IsLeftAdjoint`.

**Deviations.** none recorded.
-/
theorem thm_5_10_1 {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [LocallySmall.{w} D] (F : C ⥤ D)
    [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint := sorry

/-- **Theorem 5.10 (2)** ([forsman2026syntactic], §5).

```latex
Let $F\colon \C\to \D$ be a functor with $\C$ locally presentable. Then the following hold:
```

```latex
\item If $F$ is continuous and accessible, then $F$ is a right adjoint.
```

**Reading.**
* "$\C$ locally presentable" ↦ `IsLocallyPresentable C`, with `C : Type u`, `[Category.{v} C]`
  and `D : Type u'`, `[Category.{v'} D]` (hom universes independent of the size `w`).
* "$F$ is continuous and accessible" ↦ `PreservesLimitsOfSize.{w, w} F` and
  `Functor.IsAccessible.{w} F`.
* "accessible" (in the paper's sense: between accessible categories) ↦
  `Functor.IsAccessible.{w} F` plus `IsAccessibleCategory.{w} D` (`C` is locally presentable);
  Mathlib's predicate does not include the latter.
* "$F$ is a right adjoint" ↦ `F.IsRightAdjoint`.

**Deviations.** none recorded.
-/
theorem thm_5_10_2 {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [IsAccessibleCategory.{w} D] (F : C ⥤ D)
    [PreservesLimitsOfSize.{w, w} F] [Functor.IsAccessible.{w} F] : F.IsRightAdjoint := sorry
end AAFT
end UlmerBialgebras.Paper
end
