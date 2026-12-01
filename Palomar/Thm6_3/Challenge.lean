module

-- The Mathlib modules that this file uses. A module that another import already brings in
-- is left out.
-- No declaration uses `Mathlib.CategoryTheory.MorphismProperty.Retract`,
-- `Mathlib.CategoryTheory.Limits.Shapes.Reflexive`, but without them the elaboration of a
-- declaration below changes: its instances are needed for every declaration below to elaborate
-- to the same type as in the solution file.
public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive

/-!
# A Syntactic Approach to Ulmer's Bialgebras: Theorem 6.3

This file states results from D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*.
The numbering is that of the arXiv version of the paper, arXiv:2607.19587v2.

## What this file checks

* Theorem 6.3 (Lifting OFS Along PIE Limits): `UlmerBialgebras.Paper.thm_6_3_1`,
  `UlmerBialgebras.Paper.thm_6_3_2`, `UlmerBialgebras.Paper.thm_6_3_3`.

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
end CategoryTheory
end

/-! ## Orthogonal factorization systems -/

section
universe v u

namespace UlmerBialgebras

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Two morphisms `e` and `m` are **orthogonal**, `e ⊥ m`, if every commutative square from
`e` to `m` has a unique diagonal filler. -/
def Orthogonal {a b c d : C} (e : a ⟶ b) (m : c ⟶ d) : Prop :=
  ∀ (f : a ⟶ c) (g : b ⟶ d), f ≫ m = e ≫ g → ∃! h : b ⟶ c, e ≫ h = f ∧ h ≫ m = g

/-- The right orthogonal class `A⊥` of a class `A` of morphisms. -/
def rightOrth (A : MorphismProperty C) : MorphismProperty C :=
  fun _ _ m => ∀ ⦃a b : C⦄ (e : a ⟶ b), A e → Orthogonal e m

/-- The left orthogonal class `⊥A` of a class `A` of morphisms. -/
def leftOrth (A : MorphismProperty C) : MorphismProperty C :=
  fun _ _ e => ∀ ⦃c d : C⦄ (m : c ⟶ d), A m → Orthogonal e m

/-- An **orthogonal factorization system** on a category `C` (Definition 6.1). -/
structure OFS (C : Type u) [Category.{v} C] where
  /-- The left class. -/
  E : MorphismProperty C
  /-- The right class. -/
  M : MorphismProperty C
  /-- Every morphism factors as a morphism of `E` followed by a morphism of `M`. -/
  fact : ∀ ⦃x y : C⦄ (f : x ⟶ y), ∃ (z : C) (e : x ⟶ z) (m : z ⟶ y), E e ∧ M m ∧ e ≫ m = f
  /-- `M = E⊥`. -/
  M_eq : M = rightOrth E
  /-- `E = ⊥M`. -/
  E_eq : E = leftOrth M

-- `OFS.mk` takes mutually rewriting equality hypotheses `M_eq : M = rightOrth E` and
-- `E_eq : E = leftOrth M`, so `simpNF`'s `simp only [*]` loops on the generated lemmas.
attribute [nolint simpNF] OFS.mk.injEq OFS.mk.sizeOf_spec
end UlmerBialgebras
end

/-! The files that the following sections come from import `CategoryTheory.ReflQuiver.toQuiver`
(Mathlib), so it is switched back on. -/
attribute [instance 1000] CategoryTheory.ReflQuiver.toQuiver

/-! ## Section 6: supplementary definitions -/

section
universe u v

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-- `e ⊥_! m` (Definition 6.1 of [forsman2026syntactic]): every commutative square from `e` to `m`
has at most one diagonal filler. -/
def OrthogonalLE1 {C : Type u} [Category.{v} C] {a b c d : C} (e : a ⟶ b) (m : c ⟶ d) : Prop :=
  ∀ (f : a ⟶ c) (g : b ⟶ d), f ≫ m = e ≫ g → ∀ h h' : b ⟶ c,
    e ≫ h = f → h ≫ m = g → e ≫ h' = f → h' ≫ m = g → h = h'
end UlmerBialgebras.Paper
end

/-! ## The statements: Section 6: factorization systems, regularity, exactness -/

section
universe u v w u' v'

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section Sec6

variable {C : Type u} [Category.{v} C]

/-- **Theorem 6.3 (1)** ([forsman2026syntactic], §6).

```latex
Let $\C_i$ and $\C$ be categories equipped with orthogonal factorization systems $(\E_i',\M_i')$ and
$(\E',\M')$, respectively, for each $i\in I$. Let $F,G\colon \C\to \D$ be functors. Then the
following hold.
```

```latex
\item $(\prod_i \mathcal{E}_i',\prod_i \mathcal{M}_i')$ is the unique OFS on $\prod_i \C_i$
preserved by the projections.
```

**Reading.**
* OFS on product category ↦ existence of a product factorization system whose classes
  are given componentwise by `S i`.
* "preserved by projections" ↦ projections preserve and reflect classes.
* uniqueness ↦ any other OFS on the product preserving classes is identical.

**Deviations.** none recorded.
-/
theorem thm_6_3_1 {ι : Type w} {Ci : ι → Type u} [∀ i, Category.{v} (Ci i)] (S : ∀ i, OFS (Ci i)) :
    ∃ P : OFS (∀ i, Ci i),
      (∀ ⦃x y : ∀ i, Ci i⦄ (f : x ⟶ y), P.E f ↔ ∀ i, (S i).E (f i)) ∧
      (∀ ⦃x y : ∀ i, Ci i⦄ (f : x ⟶ y), P.M f ↔ ∀ i, (S i).M (f i)) ∧
      ∀ P' : OFS (∀ i, Ci i),
        (∀ ⦃x y : ∀ i, Ci i⦄ (f : x ⟶ y), P'.E f → ∀ i, (S i).E (f i)) →
        (∀ ⦃x y : ∀ i, Ci i⦄ (f : x ⟶ y), P'.M f → ∀ i, (S i).M (f i)) → P' = P := sorry

variable {D : Type u'} [Category.{v'} D]

/-- **Theorem 6.3 (2)** ([forsman2026syntactic], §6).

```latex
Let $\C_i$ and $\C$ be categories equipped with orthogonal factorization systems $(\E_i',\M_i')$ and
$(\E',\M')$, respectively, for each $i\in I$. Let $F,G\colon \C\to \D$ be functors. Then the
following hold.
```

```latex
\item If $F(\E')\perp G(\M')$, then $(U^{-1}(\mathcal{E}'),U^{-1}(\mathcal{M}'))$ is the unique
OFS on $\Ins(F,G)$ preserved by the forgetful functor $U\colon \Ins(F,G)\to \C$.
```

**Reading.**
* "$F(\E') \perp G(\M')$" ↦ `Orthogonal (F.map e) (G.map m)` for all `e ∈ S.E`, `m ∈ S.M`.
* uniqueness ↦ any other OFS `P'` on `CategoryTheory.Inserter F G` whose classes map into `S.E`
  and `S.M` under the projection `f.hom` satisfies `P' = P`.

**Deviations.** none recorded.
-/
theorem thm_6_3_2 (S : OFS C) (F G : C ⥤ D)
    (horth : ∀ ⦃a b c d : C⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      Orthogonal (F.map e) (G.map m)) :
    ∃ P : OFS (CategoryTheory.Inserter F G),
      (∀ ⦃x y : CategoryTheory.Inserter F G⦄ (f : x ⟶ y), P.E f ↔ S.E f.hom) ∧
      (∀ ⦃x y : CategoryTheory.Inserter F G⦄ (f : x ⟶ y), P.M f ↔ S.M f.hom) ∧
      ∀ P' : OFS (CategoryTheory.Inserter F G),
        (∀ ⦃x y : CategoryTheory.Inserter F G⦄ (f : x ⟶ y), P'.E f → S.E f.hom) →
        (∀ ⦃x y : CategoryTheory.Inserter F G⦄ (f : x ⟶ y), P'.M f → S.M f.hom) → P' = P := sorry

/-- **Theorem 6.3 (3)** ([forsman2026syntactic], §6).

```latex
Let $\C_i$ and $\C$ be categories equipped with orthogonal factorization systems $(\E_i',\M_i')$ and
$(\E',\M')$, respectively, for each $i\in I$. Let $F,G\colon \C\to \D$ be functors. Then the
following hold.
```

```latex
\item Let $\eta,\theta\colon F\Rightarrow G$ be natural transformations. If $F(\E')\perp_! G(\M')$,
then the equifier $E\colon \Eq(\eta,\theta)\to \C$ has a unique OFS $(E^{-1}(\mathcal{E}'),
E^{-1}(\mathcal{M}'))$ that is preserved by $E$.
```

**Reading.**
* "$F(\E') \perp_! G(\M')$" ↦ `OrthogonalLE1 (F.map e) (G.map m)` for all `e ∈ S.E`, `m ∈ S.M`.
* uniqueness ↦ any other OFS `P'` on `CategoryTheory.Equifier η θ` whose classes map into `S.E`
  and `S.M` under the projection `f.hom` satisfies `P' = P`.

**Deviations.** none recorded.
-/
theorem thm_6_3_3 (S : OFS C) {F G : C ⥤ D} (η θ : F ⟶ G)
    (horth : ∀ ⦃a b c d : C⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 (F.map e) (G.map m)) :
    ∃ P : OFS (CategoryTheory.Equifier η θ),
      (∀ ⦃x y : CategoryTheory.Equifier η θ⦄ (f : x ⟶ y), P.E f ↔ S.E f.hom) ∧
      (∀ ⦃x y : CategoryTheory.Equifier η θ⦄ (f : x ⟶ y), P.M f ↔ S.M f.hom) ∧
      ∀ P' : OFS (CategoryTheory.Equifier η θ),
        (∀ ⦃x y : CategoryTheory.Equifier η θ⦄ (f : x ⟶ y), P'.E f → S.E f.hom) →
        (∀ ⦃x y : CategoryTheory.Equifier η θ⦄ (f : x ⟶ y), P'.M f → S.M f.hom) → P' = P := sorry
end Sec6
end UlmerBialgebras.Paper
end
