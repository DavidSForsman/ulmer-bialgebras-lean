module

-- The Mathlib modules that this file uses. A module that another import already brings in
-- is left out.
public import Mathlib.CategoryTheory.Bicategory.Extension
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# A Syntactic Approach to Ulmer's Bialgebras: Theorem 6.6

This file states results from D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*.
The numbering is that of the arXiv version of the paper, arXiv:2607.19587v2.

## What this file checks

* Theorem 6.6: `UlmerBialgebras.Paper.thm_6_6_1`, `UlmerBialgebras.Paper.thm_6_6_2`,
  `UlmerBialgebras.Paper.thm_6_6_3`, `UlmerBialgebras.Paper.thm_6_6_3_coeq`.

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
* `k ◁ η` and `η ▷ k` are the whiskerings of a 2-cell `η` by a 1-cell `k`, on the left and on the
  right.
* Some Mathlib classes hold data (they are `Type`-valued). `Nonempty (IsInitial L)`, `Nonempty
  (RegularEpi f)`, `Nonempty (MonadicRightAdjoint U)` and similar forms turn them into propositions.
  This does not weaken the claim.
* `toOne I : I ⟶ One` expresses ordinary `I`-indexed limits and colimits in `Cat` as Kan extensions.
* In `Cat`, `.toFunctor` views a 1-cell as a functor, and `.toCatHom` a functor as a 1-cell.
* For an object `C` of `Cat`, `(C : Type u)` is its type of objects, with the category structure
  that `C` carries.
* Universes: `Bicategory.{w, v}` on `Type u` has objects in `u`, 1-cells in `v` and 2-cells in `w`;
  `Cat.{v, u}` has objects in `u` and morphisms in `v`; `[Category.{v} C]` on `C : Type u` has
  objects in `u` and morphisms in `v`.
-/

set_option autoImplicit false

@[expose] public section

/-! The files of the formalization that the following sections come from do not import
`CategoryTheory.ReflQuiver.toQuiver` (Mathlib), so it is switched off here, and they elaborate
exactly as there. (It matters in 2-categories: with it, `⟶` between objects of a 2-category resolves
through `ReflQuiver` instead of the 2-category's own composition.) -/
attribute [-instance] CategoryTheory.ReflQuiver.toQuiver

/-! ## Barr-exact categories -/

section
universe v u

namespace CategoryTheory

open Limits

variable (C : Type u) [Category.{v} C]

/-- A category is **Barr-exact** (or *exact* in the sense of Barr) if it is regular and every
equivalence relation in it is effective, i.e. it is the kernel pair of its coequalizer. -/
class BarrExact : Prop extends Regular C where
  /-- Every equivalence relation is effective. -/
  isEffectiveEquivalenceRelation {R X : C} (p₁ p₂ : R ⟶ X) [IsEquivalenceRelation p₁ p₂] :
    IsEffectiveEquivalenceRelation p₁ p₂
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

/-! ## PIE limits -/

section
open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- A strict inserter of a parallel pair of 1-cells, with both universal properties
(Definition 2.1). The 1-cell equations are equalities, and the 2-cells are compared through the
associators, so the notion makes sense in any bicategory. -/
structure Inserter {a b : Obj} (f g : a ⟶ b) where
  /-- The inserter object. -/
  pt : Obj
  /-- The canonical 1-cell out of the inserter. -/
  u : pt ⟶ a
  /-- The universal 2-cell. -/
  φ : u ≫ f ⟶ u ≫ g
  /-- The 1-cell induced by `h` together with a 2-cell `h ≫ f ⟶ h ≫ g`. -/
  lift : ∀ {x : Obj} (h : x ⟶ a), (h ≫ f ⟶ h ≫ g) → (x ⟶ pt)
  /-- The induced 1-cell followed by `u` is `h`. -/
  lift_u : ∀ {x : Obj} (h : x ⟶ a) (α : h ≫ f ⟶ h ≫ g), lift h α ≫ u = h
  /-- Whiskering `φ` by the induced 1-cell gives `α`, through the associators and `lift_u`. -/
  lift_φ : ∀ {x : Obj} (h : x ⟶ a) (α : h ≫ f ⟶ h ≫ g),
      (α_ (lift h α) u f).hom ≫ (lift h α ◁ φ) ≫ (α_ (lift h α) u g).inv
        = eqToHom (congrArg (· ≫ f) (lift_u h α)) ≫ α ≫
            eqToHom (congrArg (· ≫ g) (lift_u h α)).symm
  /-- The induced 1-cell is the only one with these two properties. -/
  lift_uniq : ∀ {x : Obj} (k : x ⟶ pt) (h : x ⟶ a) (α : h ≫ f ⟶ h ≫ g),
      (hu : k ≫ u = h) →
      ((α_ k u f).hom ≫ (k ◁ φ) ≫ (α_ k u g).inv
        = eqToHom (congrArg (· ≫ f) hu) ≫ α ≫ eqToHom (congrArg (· ≫ g) hu).symm) →
      k = lift h α
  /-- The 2-dimensional universal property. -/
  lift₂ : ∀ {x : Obj} {k₁ k₂ : x ⟶ pt} (α : k₁ ≫ u ⟶ k₂ ≫ u),
      ((α_ k₁ u f).hom ≫ (k₁ ◁ φ) ≫ (α_ k₁ u g).inv) ≫ (α ▷ g)
        = (α ▷ f) ≫ ((α_ k₂ u f).hom ≫ (k₂ ◁ φ) ≫ (α_ k₂ u g).inv) →
      (k₁ ⟶ k₂)
  /-- Whiskering the induced 2-cell by `u` gives `α`. -/
  lift₂_u : ∀ {x : Obj} {k₁ k₂ : x ⟶ pt} (α : k₁ ≫ u ⟶ k₂ ≫ u) (h), (lift₂ α h) ▷ u = α
  /-- A 2-cell into the inserter is determined by its whiskering by `u`. -/
  lift₂_uniq : ∀ {x : Obj} {k₁ k₂ : x ⟶ pt} (β γ : k₁ ⟶ k₂), β ▷ u = γ ▷ u → β = γ

/-- A strict equifier of a parallel pair of 2-cells, with both universal properties. -/
structure Equifier {a b : Obj} {f g : a ⟶ b} (η θ : f ⟶ g) where
  /-- The equifier object. -/
  pt : Obj
  /-- The canonical 1-cell out of the equifier. -/
  e : pt ⟶ a
  /-- `e` equifies `η` and `θ`. -/
  cond : e ◁ η = e ◁ θ
  /-- The 1-cell induced by a 1-cell equifying `η` and `θ`. -/
  lift : ∀ {x : Obj} (h : x ⟶ a), (h ◁ η = h ◁ θ) → (x ⟶ pt)
  /-- The induced 1-cell followed by `e` is `h`. -/
  lift_e : ∀ {x : Obj} (h : x ⟶ a) (H : h ◁ η = h ◁ θ), lift h H ≫ e = h
  /-- The induced 1-cell is the only 1-cell `k` with `k ≫ e = h`. -/
  lift_uniq : ∀ {x : Obj} (k : x ⟶ pt) (h : x ⟶ a) (H : h ◁ η = h ◁ θ),
      k ≫ e = h → k = lift h H
  /-- Whiskering with `e`, `(-) ▷ e`, is full. -/
  full : ∀ {x : Obj} {k₁ k₂ : x ⟶ pt} (β : k₁ ≫ e ⟶ k₂ ≫ e), ∃ α : k₁ ⟶ k₂, α ▷ e = β
  /-- Whiskering with `e`, `(-) ▷ e`, is faithful. -/
  faithful : ∀ {x : Obj} {k₁ k₂ : x ⟶ pt} (α β : k₁ ⟶ k₂), α ▷ e = β ▷ e → α = β
end UlmerBialgebras
end

/-! ## `CAT` as a strict 2-category -/

section
universe v u

namespace UlmerBialgebras

open CategoryTheory

/-! ### The terminal category -/

/-- The underlying type of the terminal category: one object. -/
inductive OneObj : Type u
  | /-- The unique object. -/ star

/-- The terminal category structure on `OneObj`: a single morphism between any two objects. -/
instance : Category.{v} OneObj.{u} where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The terminal category, as an object of `CAT`. -/
def One : Cat.{v, u} := Cat.of OneObj.{u}

/-- The unique object of the terminal category. -/
abbrev One.star : One.{v, u} := OneObj.star
end UlmerBialgebras
end

/-! ## Regularity and exactness -/

section
universe v v' u u'

namespace UlmerBialgebras

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A functor preserves the coequalizers of kernel pairs. -/
def PreservesCoequalizersOfKernelPairs (F : C ⥤ D) : Prop :=
  ∀ ⦃R x y : C⦄ (r s : R ⟶ x) (f : x ⟶ y) (hk : IsKernelPair f r s)
    (_ : IsColimit (Cofork.ofπ f hk.w)),
    Nonempty (IsColimit (F.mapCocone (Cofork.ofπ f hk.w)))
end UlmerBialgebras
end

/-! ## Internal limits: Kan extensions and their lifting along PIE limits -/

section
open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

/-! ### Definition 4.3 -/

variable {A : Type*} [Category A] {B : Type*} [Category B]

/-- A functor **strictly creates initial objects**: every initial object of the target has
a unique preimage, and that preimage is initial. -/
def StrictlyCreatesInitial (F : A ⥤ B) : Prop :=
  ∀ b : B, Nonempty (Limits.IsInitial b) →
    (∃! a : A, F.obj a = b) ∧ ∀ a : A, F.obj a = b → Nonempty (Limits.IsInitial a)

/-- A functor **strictly creates terminal objects**. -/
def StrictlyCreatesTerminal (F : A ⥤ B) : Prop :=
  ∀ b : B, Nonempty (Limits.IsTerminal b) →
    (∃! a : A, F.obj a = b) ∧ ∀ a : A, F.obj a = b → Nonempty (Limits.IsTerminal a)

section Extensions

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-! ### Definition 4.4 -/

variable {I X c c' : Obj}

/-- `f` strictly creates the left Kan extensions of `d` along `k`. -/
def StrictlyCreatesLeftKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  StrictlyCreatesInitial (Bicategory.LeftExtension.whiskering (f := k) (g := d) f)

/-- `f` strictly creates the right Kan extensions of `d` along `k`. -/
def StrictlyCreatesRightKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  StrictlyCreatesTerminal (Bicategory.RightExtension.whiskering (f := k) (g := d) f)
end Extensions
end UlmerBialgebras
end

/-! The files that the following sections come from import `CategoryTheory.ReflQuiver.toQuiver`
(Mathlib), so it is switched back on. -/
attribute [instance 1000] CategoryTheory.ReflQuiver.toQuiver

/-! ## Section 3: bialgebraic data and relative left adjoints -/

section
open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section TwoCat

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-! ### Definition 3.1: bialgebraic data -/

/-- **Definition 3.1** ([forsman2026syntactic]; after Ulmer [Ulmer1977Bialgebras]).
A bialgebraic datum on an object `c`:
supports `f, g : c ⟶ x` and `f', g' : c ⟶ y`, the inserter `(u', φ)` of `f` and `g`, and the
equations `α, β : f' u' ⟹ g' u'` (written `u' ≫ f'` in diagrammatic order). -/
structure BialgDatum where
  /-- The base object `c`. -/
  c : Obj
  /-- The codomain of the function supports. -/
  x : Obj
  /-- The codomain of the equational supports. -/
  y : Obj
  /-- The function arity support. -/
  f : c ⟶ x
  /-- The function coarity support. -/
  g : c ⟶ x
  /-- The equational arity support. -/
  f' : c ⟶ y
  /-- The equational coarity support. -/
  g' : c ⟶ y
  /-- The object of pre-bialgebras: the inserter of `f` and `g`. -/
  ins : Inserter f g
  /-- The first equation. -/
  α : ins.u ≫ f' ⟶ ins.u ≫ g'
  /-- The second equation. -/
  β : ins.u ≫ f' ⟶ ins.u ≫ g'

/-- **Definition 3.1 (2), (3)** ([forsman2026syntactic]). An object of bialgebras of a bialgebraic
datum `B` is an equifier `E` of `α, β`; the canonical morphism `u_B : Bialg(B) → c` is `e ≫ u'`. -/
abbrev BialgDatum.uB (B : BialgDatum (Obj := Obj)) (E : Equifier B.α B.β) : E.pt ⟶ B.c :=
  E.e ≫ B.ins.u
end TwoCat
end UlmerBialgebras.Paper
end

/-! ## Colimits as left Kan extensions along `I → 1` -/

section
universe v u

namespace UlmerBialgebras

open CategoryTheory Limits

/-- The unique functor from a category to the terminal category. -/
def toOne (I : Cat.{v, u}) : I ⟶ One.{v, u} :=
  (Functor.const I).obj One.star |>.toCatHom
end UlmerBialgebras
end

/-! ## Section 5: supplementary definitions -/

section
universe u v w u' v'

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-- `F` preserves the joint monicness of limiting cones of shape `J`. -/
def PreservesJointMonoOfShape (J : Type w) [Category.{v'} J] {C : Type u} [Category.{v} C]
    {D : Type u'} [Category D] (F : C ⥤ D) : Prop :=
  ∀ (Kd : J ⥤ C) (c : Cone Kd), IsLimit c → ∀ ⦃y : D⦄ (p q : y ⟶ F.obj c.pt),
    (∀ j, p ≫ F.map (c.π.app j) = q ≫ F.map (c.π.app j)) → p = q
end UlmerBialgebras.Paper
end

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
universe u v s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-- **Theorem 6.6 (1)** ([forsman2026syntactic], §6).

```latex
Let $\B = (\C,\ F,G,\ F',G',\ \alpha,\beta)$ be a bialgebraic datum in $\CAT$. Assume that $\C$ is
equipped with an orthogonal factorization system $(\E',\M')$. Denote $\M = U_\B^{-1}(\M')$ and
$\E = U_\B^{-1}(\E')$. Then the following conditions hold:
```

```latex
\item If $F(\E')\perp G(\M')$ and $F'(\E')\perp_! G'(\M')$, then the pair $(\E,\M)$ is the unique
OFS on $\BialgB$ preserved by $U_\B\colon \BialgB\to \C$.
```

**Reading.**
* bialgebraic datum in $\CAT$ ↦ `(B : BialgDatum)` at `Cat.{v, max u v}`.
* "unique OFS on $\BialgB$ preserved by $U_\B$" ↦ an OFS `P` on `E.pt` whose classes are the
  preimages of `S.E` and `S.M` under `B.uB E`; any OFS `P'` with classes sent into them equals `P`.

**Deviations.**
- size: in `Cat.{v, max u v}`, independent universes (docs/CHALLENGE.md, *Size migration*).
-/
theorem thm_6_6_1 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    (S : OFS (B.c : Type (max u v)))
    (horth : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      Orthogonal ((B.f).toFunctor.map e) ((B.g).toFunctor.map m))
    (horth' : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 ((B.f').toFunctor.map e)
        ((B.g').toFunctor.map m)) :
    ∃ P : OFS (E.pt : Type (max u v)),
      (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
        P.E f ↔ S.E ((B.uB E).toFunctor.map f)) ∧
      (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
        P.M f ↔ S.M ((B.uB E).toFunctor.map f)) ∧
      ∀ P' : OFS (E.pt : Type (max u v)),
        (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
          P'.E f → S.E ((B.uB E).toFunctor.map f)) →
        (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
          P'.M f → S.M ((B.uB E).toFunctor.map f)) → P' = P := sorry

/-- **Theorem 6.6 (2)** ([forsman2026syntactic], §6).

```latex
Let $\B = (\C,\ F,G,\ F',G',\ \alpha,\beta)$ be a bialgebraic datum in $\CAT$. Assume that $\C$ is
equipped with an orthogonal factorization system $(\E',\M')$. Denote $\M = U_\B^{-1}(\M')$ and
$\E = U_\B^{-1}(\E')$. Then the following conditions hold:
```

```latex
\item Assume $\C$ is regular, $\M'$ is the class of monomorphisms in $\C$, and $\BialgB$ has a
terminal object. Assume that $F$ preserves regular epis, $F'(\E')\perp_! G'(\M')$, $G$ preserves
pullbacks, and $G'$ the joint monicness of pullback projections. Then $\BialgB$ is regular with
$U$ strictly creating pullbacks and preserving regular epimorphisms.
```

**Reading.**
* "$\C$ regular, $\M'$ monos, $\BialgB$ has terminal object" ↦ `[Regular (B.c : Type (max u v))]`,
  `S.M = MorphismProperty.monomorphisms (B.c : Type (max u v))`,
  `HasTerminal (E.pt : Type (max u v))`.
* "$\BialgB$ is regular" ↦ `Regular (E.pt : Type (max u v))`.
* "$U$ strictly creates pullbacks" ↦ `StrictlyCreatesRightKan (toOne J) d (B.uB E)` for every
  `d : J ⟶ E.pt`, `J ≌ WalkingCospan`; a right Kan extension along `toOne J` is a limit of `d`.
* "$U$ preserves regular epimorphisms" ↦ preservation of regular epimorphisms by the
  forgetful functor `B.uB E`.

**Deviations.**
- size: in `Cat.{v, max u v}`, independent universes (docs/CHALLENGE.md, *Size migration*).
-/
theorem thm_6_6_2 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    (S : OFS (B.c : Type (max u v))) [Regular (B.c : Type (max u v))]
    (hM : S.M = MorphismProperty.monomorphisms (B.c : Type (max u v)))
    (hterm : HasTerminal (E.pt : Type (max u v)))
    (hF : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Nonempty (RegularEpi ((B.f).toFunctor.map e)))
    (horth' : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 ((B.f').toFunctor.map e)
        ((B.g').toFunctor.map m))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor) :
    Regular (E.pt : Type (max u v)) ∧
      (∀ (J : Cat.{v, max u v}) (_ : WalkingCospan ≌ (J : Type (max u v)))
        (d : J ⟶ E.pt), StrictlyCreatesRightKan (toOne J) d (B.uB E)) ∧
      ∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y), Nonempty (RegularEpi f) →
        Nonempty (RegularEpi ((B.uB E).toFunctor.map f)) := sorry

/-- **Theorem 6.6 (3)** ([forsman2026syntactic], §6).

```latex
Let $\B = (\C,\ F,G,\ F',G',\ \alpha,\beta)$ be a bialgebraic datum in $\CAT$. Assume that $\C$ is
equipped with an orthogonal factorization system $(\E',\M')$. Denote $\M = U_\B^{-1}(\M')$ and
$\E = U_\B^{-1}(\E')$. Then the following conditions hold:
```

```latex
\item If $\C$ is exact, $\BialgB$ has a terminal object, $F$ preserves coequalizers of kernel
pairs, $F'$ maps regular epis to epis, $G$ preserves pullbacks and $G'$ the joint monicness of
pullback projections, then $\BialgB$ is exact with $U$ strictly creating coequalizers of kernel
pairs.
```

**Reading.**
* "$\C$ exact, $\BialgB$ has terminal object" ↦ `[BarrExact (B.c : Type (max u v))]` and
  `HasTerminal (E.pt : Type (max u v))`.
* "$\BialgB$ is exact" ↦ `BarrExact (E.pt : Type (max u v))`.
* strict creation of coequalizers of kernel pairs is formalized in `thm_6_6_3_coeq`.

**Deviations.**
- size: in `Cat.{v, max u v}`, independent universes (docs/CHALLENGE.md, *Size migration*).
-/
theorem thm_6_6_3 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    [BarrExact (B.c : Type (max u v))] (hterm : HasTerminal (E.pt : Type (max u v)))
    (hF : PreservesCoequalizersOfKernelPairs (B.f).toFunctor)
    (hF' : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Epi ((B.f').toFunctor.map e))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor) :
    BarrExact (E.pt : Type (max u v)) := sorry

/-- **Theorem 6.6 (3), creation clause** ([forsman2026syntactic], §6).

```latex
Let $\B = (\C,\ F,G,\ F',G',\ \alpha,\beta)$ be a bialgebraic datum in $\CAT$. Assume that $\C$ is
equipped with an orthogonal factorization system $(\E',\M')$. Denote $\M = U_\B^{-1}(\M')$ and
$\E = U_\B^{-1}(\E')$. Then the following conditions hold:
```

```latex
\item If $\C$ is exact, $\BialgB$ has a terminal object, $F$ preserves coequalizers of kernel
pairs, $F'$ maps regular epis to epis, $G$ preserves pullbacks and $G'$ the joint monicness of
pullback projections, then $\BialgB$ is exact with $U$ strictly creating coequalizers of kernel
pairs.
```

**Reading.**
* "strictly creating coequalizers of kernel pairs" ↦ for any kernel pair `r, s` of `f`,
  `StrictlyCreatesLeftKan (toOne J) ... (B.uB E)` for any shape `J` equivalent to
  `WalkingParallelPair`.
* omits the terminal object hypothesis: the creation clause holds without assuming `HasTerminal`.

**Deviations.**
- stronger: omits the hypothesis that $\BialgB$ has a terminal object (docs/CHALLENGE.md, *Stronger
  than the paper*).
- size: in `Cat.{v, max u v}`, independent universes (docs/CHALLENGE.md, *Size migration*).
-/
theorem thm_6_6_3_coeq (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    [BarrExact (B.c : Type (max u v))]
    (hF : PreservesCoequalizersOfKernelPairs (B.f).toFunctor)
    (hF' : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Epi ((B.f').toFunctor.map e))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor)
    ⦃R a b : (E.pt : Type (max u v))⦄ (f : a ⟶ b) (r s : R ⟶ a) (hk : IsKernelPair f r s) :
    ∀ (J : Cat.{v, max u v}) (e : WalkingParallelPair ≌ (J : Type (max u v))),
      StrictlyCreatesLeftKan (toOne J) (e.inverse ⋙ parallelPair r s).toCatHom
        (B.uB E) := sorry
end UlmerBialgebras.Paper
end
