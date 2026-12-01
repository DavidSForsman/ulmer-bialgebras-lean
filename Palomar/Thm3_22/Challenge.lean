module

-- The Mathlib modules that this file uses. A module that another import already brings in
-- is left out.
-- No declaration uses `Mathlib.CategoryTheory.Bicategory.EqToHom`,
-- `Mathlib.CategoryTheory.EffectiveEpi.Comp`, but without them the elaboration of a declaration
-- below changes: its instances are needed for every declaration below to elaborate to the same
-- type as in the solution file.
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import Mathlib.CategoryTheory.EffectiveEpi.Comp

/-!
# A Syntactic Approach to Ulmer's Bialgebras: Theorem 3.22

This file states results from D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*.
The numbering is that of the arXiv version of the paper, arXiv:2607.19587v2.

## What this file checks

* Theorem 3.22 (Induced Functor of Algebras Theorem): `UlmerBialgebras.Paper.thm_3_22`.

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
* Some other lemmas are also stated, with `sorry` or with a proof. They are properties that
  the definitions need, such as the proof fields of a structure or the casts along `eqToHom`.
  They are not results of this file. The solution file proves them as part of the
  definitions, and those are the proofs that Lean's Comparator checks.
* Every notion that this file uses but does not define comes from Mathlib.

## Notation and Lean conventions

* Composition is written in diagram order: `f ≫ g` is g ∘ f, and `F ⋙ G` is G ∘ F.
* `k ◁ η` and `η ▷ k` are the whiskerings of a 2-cell `η` by a 1-cell `k`, on the left and on the
  right.
* The `HasChosen…` instances provide chosen PIE limits.
* `s₁`, `s₂` and `s₃` are the sizes of the sorts, of the function symbols and of the equations.
* Universes: `Bicategory.{w, v}` on `Type u` has objects in `u`, 1-cells in `v` and 2-cells in `w`.
* `lem_3_21_1`, named in a *Reading*, is a statement of the formalization's full challenge that this
  file does not include.
-/

set_option autoImplicit false

@[expose] public section

/-! The files of the formalization that the following sections come from do not import
`CategoryTheory.ReflQuiver.toQuiver` (Mathlib), so it is switched off here, and they elaborate
exactly as there. (It matters in 2-categories: with it, `⟶` between objects of a 2-category resolves
through `ReflQuiver` instead of the 2-category's own composition.) -/
attribute [-instance] CategoryTheory.ReflQuiver.toQuiver

/-! ## PIE limits -/

section
open scoped CategoryTheory.Bicategory

universe u v w s

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- A strict product of a small family of objects: the universal property is required both
for 1-cells and for 2-cells. -/
structure Product {ι : Type s} (c : ι → Obj) where
  /-- The product object. -/
  pt : Obj
  /-- The projections. -/
  π : ∀ i, pt ⟶ c i
  /-- The 1-cell induced by a family of 1-cells. -/
  lift : ∀ {x : Obj}, (∀ i, x ⟶ c i) → (x ⟶ pt)
  lift_π : ∀ {x : Obj} (g : ∀ i, x ⟶ c i) (i : ι), lift g ≫ π i = g i
  lift_uniq : ∀ {x : Obj} (h : x ⟶ pt), lift (fun i => h ≫ π i) = h
  /-- The 2-cell induced by a family of 2-cells. -/
  lift₂ : ∀ {x : Obj} {f g : x ⟶ pt}, (∀ i, (f ≫ π i) ⟶ (g ≫ π i)) → (f ⟶ g)
  lift₂_π : ∀ {x : Obj} {f g : x ⟶ pt} (α : ∀ i, (f ≫ π i) ⟶ (g ≫ π i)) (i : ι),
      (lift₂ α) ▷ π i = α i
  lift₂_uniq : ∀ {x : Obj} {f g : x ⟶ pt} (β : f ⟶ g), lift₂ (fun i => β ▷ π i) = β

namespace Product

variable {ι : Type s} {c : ι → Obj} (P : Product c)

/-- Induced 2-cells are compatible with vertical composition. -/
lemma lift₂_comp {x : Obj} {f g h : x ⟶ P.pt} (γ : ∀ i, (f ≫ P.π i) ⟶ (g ≫ P.π i))
    (δ : ∀ i, (g ≫ P.π i) ⟶ (h ≫ P.π i)) :
    P.lift₂ γ ≫ P.lift₂ δ = P.lift₂ (fun i => γ i ≫ δ i) := sorry

/-- The 2-cell induced by the identities is the identity. -/
lemma lift₂_id {x : Obj} {f : x ⟶ P.pt} : P.lift₂ (fun i => 𝟙 (f ≫ P.π i)) = 𝟙 f := sorry

/-- The invertible 2-cell induced by a family of invertible 2-cells. -/
@[simps]
def liftIso {x : Obj} {f g : x ⟶ P.pt} (α : ∀ i, (f ≫ P.π i) ≅ (g ≫ P.π i)) : f ≅ g where
  hom := P.lift₂ (fun i => (α i).hom)
  inv := P.lift₂ (fun i => (α i).inv)
  hom_inv_id := by rw [P.lift₂_comp]; simp only [Iso.hom_inv_id]; exact P.lift₂_id
  inv_hom_id := by rw [P.lift₂_comp]; simp only [Iso.inv_hom_id]; exact P.lift₂_id

/-- Induced 1-cells of families related by invertible 2-cells are related by an invertible
2-cell. -/
def liftMapIso {x : Obj} {g g' : ∀ i, x ⟶ c i} (α : ∀ i, g i ≅ g' i) : P.lift g ≅ P.lift g' :=
  P.liftIso fun i => eqToIso (P.lift_π g i) ≪≫ α i ≪≫ eqToIso (P.lift_π g' i).symm

/-- Pre-composing an induced 1-cell, up to the associators:
`h ≫ lift g ≅ lift (fun i => h ≫ g i)`. In a strict bicategory it is `comp_lift`
(`compLiftIso_eq_eqToIso`). -/
def compLiftIso {x y : Obj} (h : y ⟶ x) (g : ∀ i, x ⟶ c i) :
    h ≫ P.lift g ≅ P.lift (fun i => h ≫ g i) :=
  P.liftIso fun i => α_ h (P.lift g) (P.π i) ≪≫
    Bicategory.whiskerLeftIso h (eqToIso (P.lift_π g i)) ≪≫
    eqToIso (P.lift_π (fun i => h ≫ g i) i).symm

/-- `⟨g⟩ ≫ F_{c̄} ≅ ⟨g_i ≫ F_i⟩` for the 1-cell `F_{c̄} = ⟨π_i ≫ F_i⟩` between products, from
the associators. In a strict bicategory it is `lift_comp_lift` (`liftCompLiftIso_eq_eqToIso`). -/
def liftCompLiftIso {d : ι → Obj} (Q : Product d) (F : ∀ i, c i ⟶ d i) {x : Obj}
    (g : ∀ i, x ⟶ c i) :
    P.lift g ≫ Q.lift (fun i => P.π i ≫ F i) ≅ Q.lift (fun i => g i ≫ F i) :=
  Q.compLiftIso _ _ ≪≫ Q.liftMapIso (fun i => (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (eqToIso (P.lift_π g i)) _)

section Strict

variable [Bicategory.Strict Obj]

/-- Pre-composing an induced 1-cell: `h ≫ lift g = lift (fun i => h ≫ g i)`. -/
lemma comp_lift {x y : Obj} (h : y ⟶ x) (g : ∀ i, x ⟶ c i) :
    h ≫ P.lift g = P.lift (fun i => h ≫ g i) := sorry
end Strict
end Product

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

/-- A bicategory with chosen strict products of the finite families `Fin n → Obj`. This is what
a Σ-model needs (Definition 3.8 of [forsman2026syntactic]): the arities of functor symbols and the
contexts of transformation symbols are finite. -/
class HasChosenFinProducts (Obj : Type u) [Bicategory.{w, v} Obj] where
  /-- Chosen products of finite families. -/
  finProd : ∀ {n : ℕ} (c : Fin n → Obj), Product c

/-- A bicategory with chosen strict inserters (Definition 2.1). -/
class HasChosenInserters (Obj : Type u) [Bicategory.{w, v} Obj] where
  /-- Chosen inserters. -/
  ins : ∀ {a b : Obj} (f g : a ⟶ b), Inserter f g

/-- A bicategory with chosen strict equifiers (Definition 2.1). -/
class HasChosenEquifiers (Obj : Type u) [Bicategory.{w, v} Obj] where
  /-- Chosen equifiers. -/
  equif : ∀ {a b : Obj} {f g : a ⟶ b} (η θ : f ⟶ g), Equifier η θ

/-- Chosen products indexed by types of universe `s`. With `HasChosenInserters` and
`HasChosenEquifiers`, this is the completeness the objects `M^σ` and `M^T` need for signatures
whose symbols live in universe `s'`. The size `s'` is an input of instance search, and the first
universe argument, so that `HasChosenProductsOfSize.{s'} Obj` names it. -/
@[univ_out_params]
class HasChosenProductsOfSize.{s', u', v', w'} (Obj : Type u')
    [Bicategory.{w', v'} Obj] where
  /-- Chosen products indexed by `Type s'`. -/
  prod : ∀ {ι : Type s'} (c : ι → Obj), Product c
end UlmerBialgebras
end

/-! ## Syntax: signature pairs, terms and the term graph -/

section
namespace UlmerBialgebras

universe u₁ u₂ u₃ u₄ u₅ u₆ uᵥ u𝓌

/-- The category symbols and functor symbols of a 2-signature (Definition 3.3 (1),(2)).
A functor symbol `B` has arity the list `art B : Fin (arn B) → Cat` and codomain `fcod B`. -/
structure FunSig where
  /-- The small set of category symbols. -/
  Cat : Type u₁
  /-- The small set of functor symbols. -/
  Fun : Type u₂
  /-- The length of the arity of a functor symbol. -/
  arn : Fun → ℕ
  /-- The arity of a functor symbol. -/
  art : ∀ B : Fun, Fin (arn B) → Cat
  /-- The codomain of a functor symbol. -/
  fcod : Fun → Cat

/-- Σ-terms over a typed set of variables (Definition 3.3 (3)).  A *context* of the paper is
here encoded by the variable type `V` itself; contexts `x₁ ⋯ xₙ` are the types `Fin n`. -/
inductive Trm (S : FunSig.{u₁, u₂}) {V : Type uᵥ} (vty : V → S.Cat) : S.Cat → Type (max u₁ u₂ uᵥ)
  | var (v : V) : Trm S vty (vty v)
  | app (B : S.Fun) (args : ∀ i : Fin (S.arn B), Trm S vty (S.art B i)) : Trm S vty (S.fcod B)

namespace Trm

variable {S : FunSig}

/-- Whether a term is a variable (used to say that a term is a sort). -/
def IsVar {V : Type uᵥ} {vty : V → S.Cat} : ∀ {c : S.Cat}, Trm S vty c → Prop
  | _, .var _ => True
  | _, .app _ _ => False

/-- Simultaneous substitution of terms for variables. -/
def subst {V : Type uᵥ} {W : Type u𝓌} {vty : V → S.Cat} {wty : W → S.Cat}
    (sub : ∀ v : V, Trm S wty (vty v)) : ∀ {c : S.Cat}, Trm S vty c → Trm S wty c
  | _, .var v => sub v
  | _, .app B args => .app B (fun i => subst sub (args i))
end Trm

/-- A 2-signature `Σ = (C, F, T)` (**Definition 3.3**, [forsman2026syntactic]). A transformation
symbol `α` comes with a context of length `trn α` typed by `trt α`, and a parallel pair of terms
`trsrc α`, `trtgt α` of type `trty α` in that context. -/
structure TwoSig extends FunSig.{u₁, u₂} where
  /-- The small set of transformation symbols. -/
  Tr : Type u₃
  /-- The length of the context of a transformation symbol. -/
  trn : Tr → ℕ
  /-- The types of the context variables of a transformation symbol. -/
  trt : ∀ a : Tr, Fin (trn a) → Cat
  /-- The type of the two terms of a transformation symbol. -/
  trty : Tr → Cat
  /-- The source term of a transformation symbol. -/
  trsrc : ∀ a : Tr, Trm toFunSig (trt a) (trty a)
  /-- The target term of a transformation symbol. -/
  trtgt : ∀ a : Tr, Trm toFunSig (trt a) (trty a)

/-- A 1-signature `σ = (S, F)` relative to a 2-signature (**Definition 3.5**,
[forsman2026syntactic]). -/
structure OneSig (Sg : TwoSig.{u₁, u₂, u₃}) where
  /-- The small set of sorts. -/
  Srt : Type u₄
  /-- The type of a sort. -/
  sty : Srt → Sg.Cat
  /-- The small set of function symbols. -/
  Fn : Type u₅
  /-- The type of a function symbol. -/
  fnty : Fn → Sg.Cat
  /-- The domain (arity) term of a function symbol. -/
  fndom : ∀ f : Fn, Trm Sg.toFunSig sty (fnty f)
  /-- The codomain (coarity) term of a function symbol. -/
  fncod : ∀ f : Fn, Trm Sg.toFunSig sty (fnty f)

namespace OneSig

variable {Sg : TwoSig} (sg : OneSig Sg)

/-- The closed Σ-terms over the sorts of `σ`: the vertices of the term graph. -/
abbrev CTrm (c : Sg.Cat) : Type _ := Trm Sg.toFunSig sg.sty c

/-- The arrows of the term graph `G_σ` (**Definition 3.6**, [forsman2026syntactic]). -/
inductive Arr : ∀ {c : Sg.Cat}, sg.CTrm c → sg.CTrm c → Type _
  /-- Each function symbol `f : t₁ → t₂` of `σ` is an arrow. -/
  | fn (f : sg.Fn) : Arr (sg.fndom f) (sg.fncod f)
  /-- Each instance `α_{t₁,…,tₙ}` of a transformation symbol of `Σ` at closed terms. -/
  | tr (a : Sg.Tr) (sub : ∀ i : Fin (Sg.trn a), sg.CTrm (Sg.trt a i)) :
      Arr ((Sg.trsrc a).subst sub) ((Sg.trtgt a).subst sub)
  /-- The functorial image `B(t₀, …, g, …, tₙ)` of an arrow `g` in the `i`-th slot. -/
  | app (B : Sg.Fun) (i : Fin (Sg.arn B))
      (args args' : ∀ j : Fin (Sg.arn B), sg.CTrm (Sg.art B j))
      (hne : ∀ j, j ≠ i → args j = args' j) (g : Arr (args i) (args' i)) :
      Arr (.app B args) (.app B args')

/-- Paths in the term graph `G_σ`. -/
inductive Path : ∀ {c : Sg.Cat}, sg.CTrm c → sg.CTrm c → Type _
  | nil {c : Sg.Cat} (t : sg.CTrm c) : Path t t
  | cons {c : Sg.Cat} {t t' t'' : sg.CTrm c} (g : sg.Arr t t') (p : Path t' t'') : Path t t''
end OneSig

/-- A bialgebraic σ-theory (**Definition 3.7**, [forsman2026syntactic]): a small set of parallel
paths in the term graph. -/
structure Theory {Sg : TwoSig.{u₁, u₂, u₃}} (sg : OneSig.{u₁, u₂, u₃, u₄, u₅} Sg) where
  /-- The small set of equations. -/
  Eqn : Type u₆
  /-- The type of an equation. -/
  eqty : Eqn → Sg.Cat
  /-- The (equational arity) domain term of an equation. -/
  dom : ∀ r : Eqn, sg.CTrm (eqty r)
  /-- The (equational coarity) codomain term of an equation. -/
  cod : ∀ r : Eqn, sg.CTrm (eqty r)
  /-- The first path of an equation. -/
  lhs : ∀ r : Eqn, sg.Path (dom r) (cod r)
  /-- The second path of an equation. -/
  rhs : ∀ r : Eqn, sg.Path (dom r) (cod r)
end UlmerBialgebras
end

/-! ## Semantics: Σ-models and the interpretation of terms -/

section
open scoped CategoryTheory.Bicategory

universe u v w uᵥ u𝓌

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [HasChosenFinProducts.{u,
  v, w} Obj]

/-- The part of a Σ-model given by the interpretation of category and functor symbols. -/
structure PreModel (Sg : TwoSig) (Obj : Type u) [Bicategory.{w, v} Obj]
    [HasChosenFinProducts.{u, v, w} Obj] where
  /-- The object interpreting a category symbol. -/
  obj : Sg.Cat → Obj
  /-- The 1-cell interpreting a functor symbol, defined on the product of its arity. -/
  fn : ∀ B : Sg.Fun,
    (HasChosenFinProducts.finProd (fun i => obj (Sg.art B i))).pt ⟶ obj (Sg.fcod B)

namespace PreModel

variable {Sg : TwoSig} (M : PreModel Sg Obj)

/-- The chosen product of the arity of a functor symbol. -/
abbrev P (B : Sg.Fun) : Product (fun i => M.obj (Sg.art B i)) := HasChosenFinProducts.finProd _

/-- The chosen product of the context of a transformation symbol. -/
abbrev Pctx (a : Sg.Tr) : Product (fun i => M.obj (Sg.trt a i)) := HasChosenFinProducts.finProd _

/-- The interpretation of a term in an environment `ρ`. -/
@[implicit_reducible]
def interp {V : Type uᵥ} {vty : V → Sg.Cat} {x : Obj} (ρ : ∀ v, x ⟶ M.obj (vty v)) :
    ∀ {c : Sg.Cat}, Trm Sg.toFunSig vty c → (x ⟶ M.obj c)
  | _, .var v => ρ v
  | _, .app B args => (M.P B).lift (fun i => interp ρ (args i)) ≫ M.fn B

/-- The interpretation of `B(args)` is `⟨interp args⟩ ≫ M(B)`. -/
@[simp] lemma interp_app {V : Type uᵥ} {vty : V → Sg.Cat} {x : Obj}
    (ρ : ∀ v, x ⟶ M.obj (vty v)) (B : Sg.Fun)
    (args : ∀ i, Trm Sg.toFunSig vty (Sg.art B i)) :
    M.interp ρ (Trm.app B args) = (M.P B).lift (fun i => M.interp ρ (args i)) ≫ M.fn B := sorry
variable [Bicategory.Strict Obj] in
/-- Interpretation is compatible with precomposition of the environment. -/
lemma interp_comp {V : Type uᵥ} {vty : V → Sg.Cat} {x y : Obj} (h : y ⟶ x)
    (ρ : ∀ v, x ⟶ M.obj (vty v)) {c : Sg.Cat} (t : Trm Sg.toFunSig vty c) :
    M.interp (fun v => h ≫ ρ v) t = h ≫ M.interp ρ t := by
  induction t with
  | var v => rfl
  | app B args ih =>
      simp only [interp_app]
      rw [show (fun i => M.interp (fun v => h ≫ ρ v) (args i)) =
            (fun i => h ≫ M.interp ρ (args i)) from funext ih,
        ← (M.P B).comp_lift, Category.assoc]

/-- The semantic substitution lemma: the first factorization of **Lemma 3.18**
([forsman2026syntactic]). -/
lemma interp_subst {V : Type uᵥ} {W : Type u𝓌} {vty : V → Sg.Cat} {wty : W → Sg.Cat} {x : Obj}
    (ρ : ∀ v, x ⟶ M.obj (wty v)) (sub : ∀ v : V, Trm Sg.toFunSig wty (vty v))
    {c : Sg.Cat} (t : Trm Sg.toFunSig vty c) :
    M.interp ρ (t.subst sub) = M.interp (fun v => M.interp ρ (sub v)) t := sorry

/-- The image under a functor symbol `B` of a family of 2-cells between its arguments. -/
def appCell (B : Sg.Fun) {x : Obj} {g g' : ∀ i, x ⟶ M.obj (Sg.art B i)} (γ : ∀ i, g i ⟶ g' i) :
    ((M.P B).lift g ≫ M.fn B) ⟶ ((M.P B).lift g' ≫ M.fn B) :=
  ((M.P B).lift₂ (fun i => eqToHom ((M.P B).lift_π g i) ≫ γ i ≫
    eqToHom ((M.P B).lift_π g' i).symm)) ▷ M.fn B

/-- Any environment factors through the corresponding product, up to the associators. In a strict
bicategory it is `interp_lift` (`interpLiftIso_eq_eqToIso`). -/
def interpLiftIso {V : Type uᵥ} {vty : V → Sg.Cat} (P : Product (fun v => M.obj (vty v)))
    {x : Obj} (ρ : ∀ v, x ⟶ M.obj (vty v)) : ∀ {c : Sg.Cat} (t : Trm Sg.toFunSig vty c),
      M.interp ρ t ≅ P.lift ρ ≫ M.interp P.π t
  | _, .var v => eqToIso (P.lift_π ρ v).symm
  | _, .app B args =>
      Bicategory.whiskerRightIso ((M.P B).liftMapIso (fun i => interpLiftIso P ρ (args i)) ≪≫
        ((M.P B).compLiftIso (P.lift ρ) _).symm) (M.fn B) ≪≫ α_ _ _ _
end PreModel

/-- A Σ-model in a 2-category with chosen finite products (**Definition 3.8**,
[forsman2026syntactic]; the paper works in a PIE-complete 2-category, but a model only uses the
finite products of its arities and contexts). The 2-cell interpreting a transformation symbol is
taken at the generic environment, i.e. at the projections of the product `M_x̄` over the context
`x̄` of the symbol. -/
structure Model (Sg : TwoSig) (Obj : Type u) [Bicategory.{w, v} Obj]
    [HasChosenFinProducts.{u, v, w} Obj] extends PreModel Sg Obj where
  /-- The 2-cell interpreting a transformation symbol. -/
  tr : ∀ a : Sg.Tr,
    toPreModel.interp (toPreModel.Pctx a).π (Sg.trsrc a) ⟶
      toPreModel.interp (toPreModel.Pctx a).π (Sg.trtgt a)

namespace Model

variable {Sg : TwoSig} (M : Model Sg Obj)

/-- The 2-cell interpreting a transformation symbol, at an arbitrary environment. In a strict
bicategory it is `M.tr a` whiskered by `⟨ρ⟩`, between `eqToHom`s (`trAt_eq_eqToHom`). -/
def trAt (a : Sg.Tr) {x : Obj} (ρ : ∀ i, x ⟶ M.obj (Sg.trt a i)) :
    M.interp ρ (Sg.trsrc a) ⟶ M.interp ρ (Sg.trtgt a) :=
  (M.interpLiftIso (M.Pctx a) ρ (Sg.trsrc a)).hom ≫ ((M.Pctx a).lift ρ ◁ M.tr a) ≫
    (M.interpLiftIso (M.Pctx a) ρ (Sg.trtgt a)).inv
end Model
end UlmerBialgebras
end

/-! ## Lax morphisms of Σ-models -/

section
-- Each `match` below keeps its own auxiliary definition, as in the library that the
-- solution imports. Without this option, Lean would reuse an equal one from earlier
-- in this file, and the elaborated declarations would differ from the library's.
set_option bootstrap.genMatcherCode false
open scoped CategoryTheory.Bicategory

universe u v w uᵥ

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [HasChosenFinProducts.{u,
  v, w} Obj]
variable {Sg : TwoSig}

/-- The data of a lax morphism: a 1-cell for each category symbol and a structure 2-cell
for each functor symbol. -/
structure LaxData (M N : PreModel Sg Obj) where
  /-- The 1-cell attached to a category symbol. -/
  cell : ∀ c : Sg.Cat, M.obj c ⟶ N.obj c
  /-- The structure 2-cell `η^B : N(B) ∘ F_c̄ ⇒ F_d ∘ M(B)` attached to a functor symbol. -/
  str : ∀ B : Sg.Fun,
    ((N.P B).lift (fun i => (M.P B).π i ≫ cell (Sg.art B i)) ≫ N.fn B) ⟶
      (M.fn B ≫ cell (Sg.fcod B))

namespace LaxData

variable {M N : PreModel Sg Obj} (F : LaxData M N)

/-- The 1-cell `F_c̄ : M_c̄ → N_c̄` on the product of an arity. -/
abbrev prodCell (B : Sg.Fun) : (M.P B).pt ⟶ (N.P B).pt :=
  (N.P B).lift (fun i => (M.P B).π i ≫ F.cell (Sg.art B i))

variable (B : Sg.Fun) in
/-- `⟨g⟩ ≫ F_{c̄} ≅ ⟨g_i ≫ F_{c_i}⟩`, from the associators. In a strict bicategory it is the
equality `lift_comp_prodCell` (`liftCompProdCellIso_eq_eqToIso`). -/
abbrev liftCompProdCellIso {x : Obj} (g : ∀ i, x ⟶ M.obj (Sg.art B i)) :
    (M.P B).lift g ≫ F.prodCell B ≅ (N.P B).lift (fun i => g i ≫ F.cell (Sg.art B i)) :=
  (M.P B).liftCompLiftIso (N.P B) (fun i => F.cell (Sg.art B i)) g

/-- The structure 2-cell of a lax morphism, at an arbitrary family of arguments. In a strict
bicategory it is `eqToHom ≫ (⟨g⟩ ◁ F.str B) ≫ eqToHom` (`strAt_eq_eqToHom`). -/
def strAt (B : Sg.Fun) {x : Obj} (g : ∀ i, x ⟶ M.obj (Sg.art B i)) :
    ((N.P B).lift (fun i => g i ≫ F.cell (Sg.art B i)) ≫ N.fn B) ⟶
      (((M.P B).lift g ≫ M.fn B) ≫ F.cell (Sg.fcod B)) :=
  ((F.liftCompProdCellIso B g).inv ▷ N.fn B) ≫ (α_ _ _ _).hom ≫ ((M.P B).lift g ◁ F.str B) ≫
    (α_ _ _ _).inv

/-- The comparison 2-cell `η_{t}` of Definition 3.10 (2), at an arbitrary environment. -/
def eta {V : Type uᵥ} {vty : V → Sg.Cat} {x : Obj} (ρ : ∀ v, x ⟶ M.obj (vty v)) :
    ∀ {c : Sg.Cat} (t : Trm Sg.toFunSig vty c),
      N.interp (fun v => ρ v ≫ F.cell (vty v)) t ⟶ M.interp ρ t ≫ F.cell c
  | _, .var _ => 𝟙 _
  | _, .app B args =>
      N.appCell B (fun i => eta ρ (args i)) ≫ F.strAt B (fun i => M.interp ρ (args i))
end LaxData

/-- A lax morphism of Σ-models (Definition 3.10). -/
structure LaxMor (M N : Model Sg Obj) extends LaxData M.toPreModel N.toPreModel where
  /-- Compatibility with the transformation symbols, Definition 3.10 (3). -/
  tr_compat : ∀ a : Sg.Tr,
    (N.trAt a (fun i => (M.Pctx a).π i ≫ toLaxData.cell (Sg.trt a i))) ≫
        toLaxData.eta (M.Pctx a).π (Sg.trtgt a)
      = toLaxData.eta (M.Pctx a).π (Sg.trsrc a) ≫ (M.tr a ▷ toLaxData.cell (Sg.trty a))
end UlmerBialgebras
end

/-! ## The objects `M^σ` of operations and `M^T` of bialgebras -/

section
open scoped CategoryTheory.Bicategory

universe u v w u₁ u₂ u₃ s₁ s₂ s₃ uᵥ

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [HasChosenFinProducts.{u,
  v, w} Obj]
variable {Sg : TwoSig.{u₁, u₂, u₃}}

namespace Model

/-! ### Evaluation of the term graph

`arrCellAlg` and `pathCellAlg` evaluate the arrows and the paths of the term graph at an
environment and a choice of 2-cells for the function symbols. -/

section Eval

variable (M : Model Sg Obj) (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg)

omit [Bicategory Obj] [HasChosenFinProducts Obj] in
/-- Equality helper for off-coordinate terms in `arrCellAlg` and `arrCell`. -/
lemma arrCell_ne_eq {α : Type*} {B : Sg.Fun} {i : Fin (Sg.arn B)}
    {args args' : ∀ j, sg.CTrm (Sg.art B j)} (hne : ∀ j ≠ i, args j = args' j)
    (j : Fin (Sg.arn B)) (hj : j ≠ i) (F : sg.CTrm (Sg.art B j) → α) :
    F (args j) = F (args' j) := by
  rw [hne j hj]

/-- The evaluation of an arrow of the term graph at an environment `ρ : ∀ s, a ⟶ M_{c_s}` and a
choice of 2-cells `ψ f : M(t₁)(ρ) ⟶ M(t₂)(ρ)` for the function symbols `f : t₁ → t₂`. On `M^σ`,
with the inserter 2-cells, it is `Model.arrCellOf`. -/
def arrCellAlg {a : Obj} (ρ : ∀ s : sg.Srt, a ⟶ M.obj (sg.sty s))
    (ψ : ∀ f : sg.Fn, M.interp ρ (sg.fndom f) ⟶ M.interp ρ (sg.fncod f)) :
    ∀ {c : Sg.Cat} {t t' : sg.CTrm c}, sg.Arr t t' → (M.interp ρ t ⟶ M.interp ρ t')
  | _, _, _, .fn f => ψ f
  | _, _, _, .tr a sub =>
      eqToHom (M.toPreModel.interp_subst ρ sub (Sg.trsrc a)) ≫
        M.trAt a (fun i => M.interp ρ (sub i)) ≫
        eqToHom (M.toPreModel.interp_subst ρ sub (Sg.trtgt a)).symm
  | _, _, _, .app B i args args' hne g =>
      M.appCell B (fun j => if hj : j = i then
          cast (congrArg (fun k => (M.interp ρ (args k) ⟶ M.interp ρ (args' k))) hj.symm)
            (arrCellAlg ρ ψ g)
        else eqToHom (arrCell_ne_eq sg hne j hj (M.interp ρ)))

/-- The evaluation of a path of the term graph at an environment and a choice of 2-cells for the
function symbols (see `Model.arrCellAlg`). -/
def pathCellAlg {a : Obj} (ρ : ∀ s : sg.Srt, a ⟶ M.obj (sg.sty s))
    (ψ : ∀ f : sg.Fn, M.interp ρ (sg.fndom f) ⟶ M.interp ρ (sg.fncod f)) :
    ∀ {c : Sg.Cat} {t t' : sg.CTrm c}, sg.Path t t' → (M.interp ρ t ⟶ M.interp ρ t')
  | _, _, _, .nil _ => 𝟙 _
  | _, _, _, .cons g p => M.arrCellAlg sg ρ ψ g ≫ pathCellAlg ρ ψ p
end Eval

/-! ### `M^σ` and `M^T` at the chosen limits of `K` -/

variable (M : Model Sg Obj) (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg)
variable [HasChosenProductsOfSize.{s₁, u, v, w} Obj]

/-- The object `M₀ = ∏_{s ∈ S} M_{c_s}`. -/
abbrev P0 : Product (fun s : sg.Srt => M.obj (sg.sty s)) :=
    HasChosenProductsOfSize.prod (ι := sg.Srt) _

/-- The 1-cell `M(t) : M₀ → M_c` attached to a closed term. -/
@[implicit_reducible]
def tm {c : Sg.Cat} (t : sg.CTrm c) : (M.P0 sg).pt ⟶ M.obj c := M.interp (M.P0 sg).π t

variable [HasChosenProductsOfSize.{s₂, u, v, w} Obj]

/-- The product `∏_{f} M_{c_f}` over the function symbols of `σ`. -/
abbrev Pfn : Product (fun f : sg.Fn => M.obj (sg.fnty f)) :=
    HasChosenProductsOfSize.prod (ι := sg.Fn) _

/-- The 1-cell `(M(t₁))_f : M₀ → ∏_f M_{c_f}` of arities. -/
@[implicit_reducible]
def domCell : (M.P0 sg).pt ⟶ (M.Pfn sg).pt := (M.Pfn sg).lift (fun f => M.tm sg (sg.fndom f))

/-- The 1-cell `(M(t₂))_f : M₀ → ∏_f M_{c_f}` of coarities. -/
@[implicit_reducible]
def codCell : (M.P0 sg).pt ⟶ (M.Pfn sg).pt := (M.Pfn sg).lift (fun f => M.tm sg (sg.fncod f))

variable [HasChosenInserters.{u, v, w} Obj]

/-- The inserter defining the object of operations `M^σ` (Definition 3.13). -/
@[implicit_reducible]
def sigIns : Inserter (M.domCell sg) (M.codCell sg) := HasChosenInserters.ins _ _

/-- The object `M^σ` of operations. -/
abbrev sigObj : Obj := (M.sigIns sg).pt

/-- The canonical 1-cell `u_M : M^σ → M₀`. -/
abbrev u : M.sigObj sg ⟶ (M.P0 sg).pt := (M.sigIns sg).u

/-- The environment `s ↦ u_M ≫ π_s` used to interpret terms over `M^σ`. -/
abbrev sigEnv (s : sg.Srt) : M.sigObj sg ⟶ M.obj (sg.sty s) := M.u sg ≫ (M.P0 sg).π s

/-- The 1-cell `M^σ(t) = M(t) ∘ u_M`. -/
@[implicit_reducible]
def sigTm {c : Sg.Cat} (t : sg.CTrm c) : M.sigObj sg ⟶ M.obj c := M.interp (M.sigEnv sg) t

variable [Bicategory.Strict Obj] in
/-- The evaluation `M^σ(t)` of a closed term on `M^σ` factors as `u_M ≫ M(t)`. -/
lemma sigTm_eq {c : Sg.Cat} (t : sg.CTrm c) : M.sigTm sg t = M.u sg ≫ M.tm sg t :=
  M.toPreModel.interp_comp _ _ t

variable [Bicategory.Strict Obj] in
/-- The evaluation `M^σ(fndom f)` of the domain of `f` is `(u_M ≫ domCell) ≫ π_f`. -/
lemma sigTm_fndom (f : sg.Fn) :
    M.sigTm sg (sg.fndom f) = (M.u sg ≫ M.domCell sg) ≫ (M.Pfn sg).π f := by
  rw [Category.assoc, domCell, (M.Pfn sg).lift_π, sigTm_eq]

variable [Bicategory.Strict Obj] in
/-- The evaluation `M^σ(fncod f)` of the codomain of `f` is `(u_M ≫ codCell) ≫ π_f`. -/
lemma sigTm_fncod (f : sg.Fn) :
    M.sigTm sg (sg.fncod f) = (M.u sg ≫ M.codCell sg) ≫ (M.Pfn sg).π f := by
  rw [Category.assoc, codCell, (M.Pfn sg).lift_π, sigTm_eq]

/-- Substitution lemma for `M^σ(-)`: evaluating `t[sub]` on `M^σ` is interpreting `t` in the
environment `v ↦ M^σ(sub v)` (cf. Lemma 3.18 of [forsman2026syntactic]). -/
lemma sigTm_subst {V : Type uᵥ} {vty : V → Sg.Cat} {c : Sg.Cat} (t : Trm Sg.toFunSig vty c)
    (sub : ∀ v : V, sg.CTrm (vty v)) :
    M.sigTm sg (t.subst sub) = M.interp (fun v => M.sigTm sg (sub v)) t := sorry
variable [Bicategory.Strict Obj]

/-- The evaluation `p̄_M` of an arrow of the term graph (Definition 3.14). -/
def arrCell : ∀ {c : Sg.Cat} {t t' : sg.CTrm c}, sg.Arr t t' → (M.sigTm sg t ⟶ M.sigTm sg t')
  | _, _, _, .fn f =>
      eqToHom (M.sigTm_fndom sg f) ≫ ((M.sigIns sg).φ ▷ (M.Pfn sg).π f) ≫
        eqToHom (M.sigTm_fncod sg f).symm
  | _, _, _, .tr a sub =>
      eqToHom (M.sigTm_subst sg (Sg.trsrc a) sub) ≫
        M.trAt a (fun i => M.sigTm sg (sub i)) ≫
        eqToHom (M.sigTm_subst sg (Sg.trtgt a) sub).symm
  | _, _, _, .app B i args args' hne g =>
      M.appCell B (fun j => if hj : j = i then
          cast (congrArg (fun k => (M.sigTm sg (args k) ⟶ M.sigTm sg (args' k))) hj.symm)
            (arrCell g)
        else eqToHom (arrCell_ne_eq sg hne j hj (M.sigTm sg)))

/-- The evaluation `p̄_M` of a path of the term graph (Definition 3.14). -/
def pathCell : ∀ {c : Sg.Cat} {t t' : sg.CTrm c}, sg.Path t t' → (M.sigTm sg t ⟶ M.sigTm sg t')
  | _, _, _, .nil _ => 𝟙 _
  | _, _, _, .cons g p => M.arrCell sg g ≫ pathCell p
decreasing_by simp only [OneSig.Path.cons.sizeOf_spec]; omega

variable (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg) [HasChosenProductsOfSize.{s₃, u, v, w} Obj]

/-- The product `∏_{(p,q)} M_c` over the equations of the theory. -/
abbrev Peq : Product (fun r : T.Eqn => M.obj (T.eqty r)) :=
    HasChosenProductsOfSize.prod (ι := T.Eqn) _

/-- The 2-cell `(p̄_M)_{(p,q)}` given by the left-hand sides of the equations. -/
def lhsCell : ((M.Peq sg T).lift (fun r => M.sigTm sg (T.dom r))) ⟶
    ((M.Peq sg T).lift (fun r => M.sigTm sg (T.cod r))) :=
  (M.Peq sg T).lift₂ (fun r =>
    eqToHom ((M.Peq sg T).lift_π (fun r => M.sigTm sg (T.dom r)) r) ≫
      M.pathCell sg (T.lhs r) ≫
      eqToHom ((M.Peq sg T).lift_π (fun r => M.sigTm sg (T.cod r)) r).symm)

/-- The 2-cell `(q̄_M)_{(p,q)}` given by the right-hand sides of the equations. -/
def rhsCell : ((M.Peq sg T).lift (fun r => M.sigTm sg (T.dom r))) ⟶
    ((M.Peq sg T).lift (fun r => M.sigTm sg (T.cod r))) :=
  (M.Peq sg T).lift₂ (fun r =>
    eqToHom ((M.Peq sg T).lift_π (fun r => M.sigTm sg (T.dom r)) r) ≫
      M.pathCell sg (T.rhs r) ≫
      eqToHom ((M.Peq sg T).lift_π (fun r => M.sigTm sg (T.cod r)) r).symm)

variable [HasChosenEquifiers.{u, v, w} Obj]

/-- The equifier defining the object `M^T` of `T`-bialgebras (Definition 3.14). -/
def thyEquif : Equifier (M.lhsCell sg T) (M.rhsCell sg T) := HasChosenEquifiers.equif _ _

/-- The object `M^T` of `T`-bialgebras. -/
abbrev thyObj : Obj := (M.thyEquif sg T).pt

/-- The canonical 1-cell `e_M : M^T → M^σ`. -/
abbrev e : M.thyObj sg T ⟶ M.sigObj sg := (M.thyEquif sg T).e
end Model
end UlmerBialgebras
end

/-! ## The Induced Functor of Algebras Theorem -/

section
open scoped CategoryTheory.Bicategory

universe u v w u₁ u₂ u₃ s₁ s₂ s₃

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj] [HasChosenFinProducts.{u,
  v, w} Obj]
variable {Sg : TwoSig.{u₁, u₂, u₃}}

namespace LaxMor

noncomputable section

variable {M N : Model Sg Obj} (F : LaxMor M N) (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg)
variable [HasChosenProductsOfSize.{s₁, u, v, w} Obj] [HasChosenProductsOfSize.{s₂, u, v, w} Obj]

/-- The 1-cell `F₀ : M₀ → N₀`. -/
abbrev prod0 : (M.P0 sg).pt ⟶ (N.P0 sg).pt :=
  (N.P0 sg).lift (fun s => (M.P0 sg).π s ≫ F.cell (sg.sty s))

/-- The comparison 2-cell `η_t : N(t) F₀ ⇒ F_c M(t)`. -/
abbrev etaTm {c : Sg.Cat} (t : sg.CTrm c) :
    N.interp (fun s => (M.P0 sg).π s ≫ F.cell (sg.sty s)) t ⟶ M.tm sg t ≫ F.cell c :=
  F.toLaxData.eta (M.P0 sg).π t

variable [HasChosenInserters.{u, v, w} Obj]

/-- The source of `η_t ∗ u_M`, rewritten: `(u_M ≫ F₀) ≫ N(t) = u_M ≫ N(t)[π_s ≫ F_{c_s}]`. -/
lemma sig_src_eq {c : Sg.Cat} (t : sg.CTrm c) :
    (M.u sg ≫ F.prod0 sg) ≫ N.tm sg t
      = M.u sg ≫ N.interp (fun s => (M.P0 sg).π s ≫ F.cell (sg.sty s)) t := sorry

/-- The target of `LaxMor.Psi`: `u_M ≫ M(t) ≫ F_c` is `M^σ(t) ≫ F_c`. -/
lemma sig_tgt_eq {c : Sg.Cat} (t : sg.CTrm c) :
    M.u sg ≫ M.tm sg t ≫ F.cell c = M.sigTm sg t ≫ F.cell c := sorry

/-- The 2-cell `η_t ∗ u_M`, with its source and target rewritten. -/
def Psi {c : Sg.Cat} (t : sg.CTrm c) :
    ((M.u sg ≫ F.prod0 sg) ≫ N.tm sg t) ⟶ (M.sigTm sg t ≫ F.cell c) :=
  eqToHom (F.sig_src_eq sg t) ≫ (M.u sg ◁ F.etaTm sg t) ≫
    eqToHom (F.sig_tgt_eq sg t)

/-- `Ψ_t` is invertible when the comparison 2-cell `η_t` is. -/
instance psi_isIso {c : Sg.Cat} (t : sg.CTrm c) [IsIso (F.etaTm sg t)] :
    IsIso (F.Psi sg t) := by
  rw [Psi]; infer_instance

/-- Rewriting `(u_M ≫ F₀) ≫ N(dom) ≫ π_f` as `(u_M ≫ F₀) ≫ N(dom f)`. -/
lemma sigStr_dom_eq (f : sg.Fn) :
    ((M.u sg ≫ F.prod0 sg) ≫ N.domCell sg) ≫ (N.Pfn sg).π f
      = (M.u sg ≫ F.prod0 sg) ≫ N.tm sg (sg.fndom f) := sorry

/-- Rewriting `(u_M ≫ F₀) ≫ N(cod) ≫ π_f` as `(u_M ≫ F₀) ≫ N(cod f)`. -/
lemma sigStr_cod_eq (f : sg.Fn) :
    ((M.u sg ≫ F.prod0 sg) ≫ N.codCell sg) ≫ (N.Pfn sg).π f
      = (M.u sg ≫ F.prod0 sg) ≫ N.tm sg (sg.fncod f) := sorry
section

variable (hiso : ∀ f : sg.Fn, IsIso (F.etaTm sg (sg.fncod f)))

/-- The 2-cell of equation (3.4) used to induce `F^σ` from the inserter `N^σ`. -/
def sigStr : ((M.u sg ≫ F.prod0 sg) ≫ N.domCell sg) ⟶
    ((M.u sg ≫ F.prod0 sg) ≫ N.codCell sg) :=
  (N.Pfn sg).lift₂ (fun f =>
    haveI : IsIso (F.etaTm sg (sg.fncod f)) := hiso f
    eqToHom (F.sigStr_dom_eq sg f) ≫
      F.Psi sg (sg.fndom f) ≫
      (M.arrCell sg (OneSig.Arr.fn f) ▷ F.cell (sg.fnty f)) ≫
      inv (F.Psi sg (sg.fncod f)) ≫
      eqToHom (F.sigStr_cod_eq sg f).symm)

/-- The induced morphism `F^σ : M^σ → N^σ` of Lemma 3.21 (1). -/
def sigMor : M.sigObj sg ⟶ N.sigObj sg :=
  (N.sigIns sg).lift (M.u sg ≫ F.prod0 sg) (F.sigStr sg hiso)
end
end
end LaxMor
end UlmerBialgebras
end

/-! The files that the following sections come from import `CategoryTheory.ReflQuiver.toQuiver`
(Mathlib), so it is switched back on. -/
attribute [instance 1000] CategoryTheory.ReflQuiver.toQuiver

/-! ## The statements: Section 3 -/

section
open scoped CategoryTheory.Bicategory

universe u v w u₁ u₂ u₃ s₁ s₂ s₃

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section Sec3

section
end

section
end

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]
  [HasChosenFinProducts.{u, v, w} Obj] {Sg : TwoSig.{u₁, u₂, u₃}}

/-- **Theorem 3.22 (Induced Functor of Algebras Theorem)** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta)\colon M\to N$ be a lax morphism of $\Sigma$-models in $\K$. Assume the following:
\begin{enumerate}
   \item $\eta_t\colon N(t)F_0\Rightarrow F_cM(t)$ is an isomorphism for all function coarity
   terms $t\colon c$.
   \item $\eta_t*u_Me_M\colon N(t)F_0u_Me_M\Rightarrow F_cM(t)u_Me_M$ is a monomorphism in
   $\K(M^T,N_c)$ for every equational coarity term $t\colon c$.
\end{enumerate}
Then there is a unique morphism $F^T\colon M^T\to N^T$ such that $e_N F^T = F^\sigma e_M$.
```

**Reading.**
* "PIE-complete $\K$" ↦ the chosen inserters, equifiers and products that $M^\sigma$ and $M^T$
  are built from (`HasChosenInserters`, `HasChosenEquifiers`, `HasChosenProductsOfSize.{s₁}`,
  `.{s₂}`, `.{s₃}`), for the 1-signature `sg` and the theory `T`.
* "$(F,\eta)\colon M\to N$ a lax morphism" ↦ `F : LaxMor M N`; $\eta_t$ is `F.etaTm sg` at the
  term $t$.
* item 1 ↦ `hiso : ∀ f : sg.Fn, IsIso (F.etaTm sg (sg.fncod f))`: the function coarity terms are
  the coarities `sg.fncod f` of the function symbols.
* item 2 ↦ `hmono : ∀ r : T.Eqn, Mono ((M.e sg T ≫ M.u sg) ◁ F.etaTm sg (T.cod r))`: the
  equational coarity terms are the coarities `T.cod r` of the equations, and $u_M e_M$ is
  `M.e sg T ≫ M.u sg`.
* "$F^\sigma$" ↦ `F.sigMor sg hiso`, the morphism of Lemma 3.21 (1) (`lem_3_21_1`); "$e_M$",
  "$M^T$" ↦ `M.e sg T : M.thyObj sg T ⟶ M.sigObj sg`.
* "unique $F^T$ with $e_N F^T = F^\sigma e_M$" ↦
  `∃! G, G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg hiso`.

**Deviations.** none recorded.
-/
theorem thm_3_22 [HasChosenInserters.{u, v, w} Obj]
    [HasChosenEquifiers.{u, v, w} Obj] {M N : Model Sg Obj} (F : LaxMor M N)
    (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg) [HasChosenProductsOfSize.{s₁, u, v, w} Obj]
    [HasChosenProductsOfSize.{s₂, u, v, w} Obj]
    (hiso : ∀ f : sg.Fn, IsIso (F.etaTm sg (sg.fncod f))) (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃, u, v, w} Obj]
    (hmono : ∀ r : T.Eqn, Mono ((M.e sg T ≫ M.u sg) ◁ F.etaTm sg (T.cod r))) :
    ∃! G : M.thyObj sg T ⟶ N.thyObj sg T, G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg hiso :=
  sorry
end Sec3
end UlmerBialgebras.Paper
end
