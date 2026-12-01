module

-- The Mathlib modules that this file uses. A module that another import already brings in
-- is left out.
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Extension
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# A Syntactic Approach to Ulmer's Bialgebras: Theorem 7.4

This file states results from D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*.
The numbering is that of the arXiv version of the paper, arXiv:2607.19587v2.

## What this file checks

* Theorem 7.4: `UlmerBialgebras.Paper.thm_7_4`.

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
* `LeftExt k d` and `RightExt k d` take `k` first and `d` second. The paper writes LE(d, k) and
  RE(d, k), in the opposite order.
* Some Mathlib classes hold data (they are `Type`-valued). `Nonempty (IsInitial L)`, `Nonempty
  (RegularEpi f)`, `Nonempty (MonadicRightAdjoint U)` and similar forms turn them into propositions.
  This does not weaken the claim.
* The `IsA…` predicates are about the hom-categories `K(a, -)` for `a ∈ A`. The `IsCalA…` predicates
  also require Kan extensions along the 1-cells of `𝒜`.
* Universes: `Bicategory.{w, v}` on `Type u` has objects in `u`, 1-cells in `v` and 2-cells in `w`;
  `w₀` and `w₁` bound the sizes of diagrams, independently of the others.
-/

set_option autoImplicit false

@[expose] public section

/-! ## Hom-categories of a 2-category and the representable comparison equivalences -/

section
open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

/-! ### Pre- and post-composition functors -/

section Composition

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- Pre-composition with `f : x ⟶ y` as a functor `K(y, c) ⥤ K(x, c)`. -/
@[simps, implicit_reducible]
def precomp {x y : Obj} (f : x ⟶ y) (c : Obj) : (y ⟶ c) ⥤ (x ⟶ c) where
  obj h := f ≫ h
  map α := f ◁ α

/-- Post-composition with `u : c ⟶ d` as a functor `K(x, c) ⥤ K(x, d)`. -/
@[simps, implicit_reducible]
def postcomp (x : Obj) {c d : Obj} (u : c ⟶ d) : (x ⟶ c) ⥤ (x ⟶ d) where
  obj h := h ≫ u
  map α := α ▷ u

/-- Post-composition with a 2-cell `η : f ⟶ g` as a natural transformation between the
post-composition functors. -/
@[simps]
def postcompNat (x : Obj) {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) :
    postcomp x f ⟶ postcomp x g where
  app h := h ◁ η
  naturality _ _ α := Eq.symm <| Bicategory.whisker_exchange α η
end Composition
end UlmerBialgebras
end

/-! ## Density of a class of objects in a 2-category -/

section
open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-! ### Families of 2-cells -/

/-- A **family of 2-cells on the `A`-representables** from `p` to `q`: for every `x ∈ A` a
natural transformation `K(x, p) ⟶ K(x, q)`, compatible with pre-composition along the
1-cells of `K` whose source and target lie in `A`.

The compatibility is stated componentwise: at `k : y ⟶ c` and `u : x ⟶ y` it says that
whiskering the component at `k` by `u` is the component at `u ≫ k`, modulo associativity. -/
structure ACellFamily (A : ObjectProperty Obj) {c d : Obj} (p q : c ⟶ d) where
  /-- The component at an object of `A`. -/
  app : ∀ ⦃x : Obj⦄, A x → (postcomp x p ⟶ postcomp x q)
  /-- Compatibility with pre-composition. -/
  naturality : ∀ ⦃x y : Obj⦄ (hx : A x) (hy : A y) (u : x ⟶ y) (k : y ⟶ c),
    u ◁ ((app hy).app k) = (α_ u k p).inv ≫ (app hx).app (u ≫ k) ≫ (α_ u k q).hom

/-- **The local half of density**: a 2-cell of `K` is the same thing as a compatible family
of 2-cells on the `A`-representables. -/
def IsACellDense (A : ObjectProperty Obj) : Prop :=
  ∀ ⦃c d : Obj⦄ ⦃p q : c ⟶ d⦄ (Φ : ACellFamily A p q),
    ∃! α : p ⟶ q, ∀ ⦃x : Obj⦄ (hx : A x), postcompNat x α = Φ.app hx

/-! ### Pseudonatural families of functors -/

/-- A **pseudonatural family of functors** on the `A`-representables from `d` to `c`: for
every `x ∈ A` a functor `K(x, d) ⥤ K(x, c)`, together with comparison isomorphisms with
pre-composition, subject to the unit and cocycle conditions.

This is written out componentwise. It carries the 1-cell comparison isomorphisms and their
coherence laws, but not the 2-cell axiom of a genuine pseudonatural transformation:
`UlmerBialgebras.Paper.PsFamily` (Definition 7.1) extends it with that axiom, `nat₂`, and the
definition of bi-density uses `PsFamily`. -/
structure AHomFamily (A : ObjectProperty Obj) (d c : Obj) where
  /-- The functor at an object of `A`. -/
  fn : ∀ ⦃x : Obj⦄, A x → ((x ⟶ d) ⥤ (x ⟶ c))
  /-- The comparison isomorphism for pre-composition along `u : x ⟶ y`. -/
  nat : ∀ ⦃x y : Obj⦄ (hx : A x) (hy : A y) (u : x ⟶ y),
    precomp u d ⋙ fn hx ≅ fn hy ⋙ precomp u c
  /-- The comparison for an identity is the left unitor. -/
  nat_id : ∀ ⦃x : Obj⦄ (hx : A x) (k : x ⟶ d),
    (nat hx hx (𝟙 x)).hom.app k = (fn hx).map (λ_ k).hom ≫ (λ_ ((fn hx).obj k)).inv
  /-- The comparisons compose. -/
  nat_comp : ∀ ⦃x y z : Obj⦄ (hx : A x) (hy : A y) (hz : A z) (u : x ⟶ y) (v : y ⟶ z)
      (k : z ⟶ d),
    (nat hx hz (u ≫ v)).hom.app k
      = (fn hx).map (α_ u v k).hom ≫ (nat hx hy u).hom.app (v ≫ k) ≫
          (u ◁ (nat hy hz v).hom.app k) ≫ (α_ u v ((fn hz).obj k)).inv

namespace AHomFamily

variable {A : ObjectProperty Obj} {d c : Obj}

/-- A **representation** of a pseudonatural family: a 1-cell of `K` inducing it. -/
structure Representation (G : AHomFamily A d c) where
  /-- The representing 1-cell. -/
  g : d ⟶ c
  /-- The comparison of the family with post-composition by `g`. -/
  iso : ∀ ⦃x : Obj⦄ (hx : A x), postcomp x g ≅ G.fn hx
  /-- The comparison is compatible with the pseudonaturality isomorphisms. -/
  iso_nat : ∀ ⦃x y : Obj⦄ (hx : A x) (hy : A y) (u : x ⟶ y) (k : y ⟶ d),
    (iso hx).hom.app (u ≫ k) ≫ (G.nat hx hy u).hom.app k
      = (α_ u k g).hom ≫ (u ◁ (iso hy).hom.app k)
end AHomFamily
end UlmerBialgebras
end

/-! The files of the formalization that the following sections come from do not import
`CategoryTheory.ReflQuiver.toQuiver` (Mathlib), so it is switched off here, and they elaborate
exactly as there. (It matters in 2-categories: with it, `⟶` between objects of a 2-category resolves
through `ReflQuiver` instead of the 2-category's own composition.) -/
attribute [-instance] CategoryTheory.ReflQuiver.toQuiver

/-! ## Internal limits: Kan extensions and their lifting along PIE limits -/

section
open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

variable {A : Type*} [Category A] {B : Type*} [Category B]

/-! The joint forms. Definition 4.3 identifies a family `(F_i : C → D_i)_i` with the induced
functor `C → ∏_i D_i`, which is `Functor.pi' F`. -/

section Extensions

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- A right extension of `d` along `k`: a 1-cell `l` together with a 2-cell `k l ⟹ d`; Mathlib's
`Bicategory.RightExtension k d`. -/
abbrev RightExt {I X c : Obj} (k : I ⟶ X) (d : I ⟶ c) := Bicategory.RightExtension k d

/-! ### Definition 4.4 -/

variable {I X c c' : Obj}

/-- `f` preserves the right Kan extension of `d` along `k`. -/
def PreservesRightKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  Limits.PreservesLimit (Functor.empty.{0} (RightExt k d))
    (Bicategory.RightExtension.whiskering (f := k) (g := d) f)
end Extensions
end UlmerBialgebras
end

/-! The files that the following sections come from import `CategoryTheory.ReflQuiver.toQuiver`
(Mathlib), so it is switched back on. -/
attribute [instance 1000] CategoryTheory.ReflQuiver.toQuiver

/-! ## Section 7: bi-dense classes and `A`-relative notions -/

section
open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-! ### Definition 7.1: bi-density -/

section BiDense

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- A pseudonatural transformation `K(-, d)|_{A^op} ⟹ K(-, c)|_{A^op}` between the
representables restricted to the full sub-2-category spanned by `A`, written out componentwise: an
`UlmerBialgebras.AHomFamily` (components and pseudonaturality isomorphisms for 1-cells, with the
unit and cocycle conditions) whose pseudonaturality isomorphisms are moreover natural in the
2-cells of `A`. -/
structure PsFamily (A : ObjectProperty Obj) (d c : Obj) extends AHomFamily A d c where
  /-- Compatibility with 2-cells `σ : u ⟹ u'` between 1-cells of `A`. -/
  nat₂ : ∀ ⦃x y : Obj⦄ (hx : A x) (hy : A y) {u u' : x ⟶ y} (σ : u ⟶ u') (k : y ⟶ d),
    (toAHomFamily.fn hx).map (σ ▷ k) ≫ (toAHomFamily.nat hx hy u').hom.app k
      = (toAHomFamily.nat hx hy u).hom.app k ≫ (σ ▷ (toAHomFamily.fn hy).obj k)

/-- **Definition 7.1** ([forsman2026syntactic]; cf. Hofstra–Karvonen
[hofstraInnerAutoequivalencesGeneral2024], Definition 6.2, and Street
[Street1980FibrationsBicategories], (1.9)). A class `A` of objects is **bi-dense** in `K` if for all
objects `c, d` the functor `K(c, d) → [K(-, c)|_{A^op}, K(-, d)|_{A^op}]_Psd`, `f ↦ f_*`, is an
equivalence of categories: it is fully faithful (2-cells correspond bijectively to
modifications, `UlmerBialgebras.IsACellDense`) and essentially surjective (every pseudonatural
transformation is isomorphic, by an invertible modification, to one induced by a 1-cell). -/
structure IsBiDense (A : ObjectProperty Obj) : Prop where
  /-- Full faithfulness. -/
  cell : IsACellDense A
  /-- Essential surjectivity. -/
  hom : ∀ ⦃d c : Obj⦄ (G : PsFamily A d c), Nonempty G.toAHomFamily.Representation
end BiDense

/-! ### Definitions 7.2 and 7.3: `A`-properties and `𝒜`-local presentability

The properties of the hom-categories `K(a, c)` refer to `w₀`-small (co)limits and to
`w₀`-accessibility, for a size universe `w₀` that is independent of the universes of `K`:
the paper's "small" is the Grothendieck universe `U`, while `K(a, c)` is in general a large,
locally small category. (Tying `w₀` to the universe of 2-cells would make every complete
hom-category thin, by Freyd's argument, in the 2-categories `CAT` and `V-CAT`.)

Here `𝒜` is the full sub-bicategory of `K` spanned by `A`. An object `c` is `𝒜`-complete, or has
`𝒜`-limits, if `c` is `A`-complete and has right Kan extensions along each 1-cell of `𝒜`; dually
for `𝒜`-cocomplete. -/

section AProperties

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- **Definition 7.2** ([forsman2026syntactic]) for having left adjoints: every `K(a, f)`, `a ∈ A`,
is a right adjoint (`f` is an `A`-right adjoint). -/
def IsARightAdjoint (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d) : Prop :=
  ∀ ⦃a : Obj⦄, A a → (postcomp a f).IsRightAdjoint
end AProperties
end UlmerBialgebras.Paper
end

/-! ## The statements: Section 7: monadicity and local presentability in 2-categories -/

section
universe u v w

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section Sec7

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- **Theorem 7.4** ([forsman2026syntactic], §7).

```latex
Let $g\colon d\to c$ be a morphism in $\K$. Assume that $d$ has and $g$ preserves all right Kan
extensions along morphisms in $\A$. If $g$ is an $A$-right adjoint, then $g$ is a right adjoint.
```

**Reading.**
* standing bi-density hypothesis ↦ `hA : IsBiDense A`.
* "$A$-right adjoint" ↦ `IsARightAdjoint A g`: each $\K(a, g)$, $a \in A$, is a right adjoint
  (Definition 7.2).
* "$d$ has and $g$ preserves all right Kan extensions along morphisms in $\A$" ↦
  `HasTerminal (Bicategory.RightExtension k e)` and `PreservesRightKan k e g` for all `k : i ⟶ x`
  with `A i` and `A x` (the morphisms of $\A$, the full sub-2-category spanned by $A$).
* "$g$ is a right adjoint" ↦ `∃ f : c ⟶ d, Nonempty (Bicategory.Adjunction f g)`.

**Deviations.**
- stronger: holds in any bicategory; the paper's Section 7 assumes `K` a PIE-complete 2-category,
  which the proof does not use.
-/
theorem thm_7_4 (A : ObjectProperty Obj) (hA : IsBiDense A) {c d : Obj} (g : d ⟶ c)
    (hd : ∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (e : i ⟶ d),
      HasTerminal (Bicategory.RightExtension k e))
    (hg : ∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (e : i ⟶ d), PreservesRightKan k e g)
    (hadj : IsARightAdjoint A g) :
    ∃ f : c ⟶ d, Nonempty (Bicategory.Adjunction f g) := sorry
end Sec7
end UlmerBialgebras.Paper
end
