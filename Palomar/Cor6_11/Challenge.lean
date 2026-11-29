module

-- The Mathlib modules that this file uses. A module that another import already brings in
-- is left out.
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# A Syntactic Approach to Ulmer's Bialgebras: Corollary 6.11

This file states results from D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*.
The numbering is that of the arXiv version of the paper, arXiv:2607.19587v2.

## What this file checks

* Corollary 6.11: `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_barrExact_moduleCat`.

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
* Some other lemmas are also stated with `sorry`. They are properties that the definitions
  need, such as the proof fields of a structure or the casts along `eqToHom`. They are not
  results of this file. The solution file proves them as part of the definitions.
* Every notion that this file uses but does not define comes from Mathlib.

## Notation and Lean conventions

* Composition is written in diagram order: `f ≫ g` is g ∘ f, and `F ⋙ G` is G ∘ F.
* `k ◁ η` and `η ▷ k` are the whiskerings of a 2-cell `η` by a 1-cell `k`, on the left and on the
  right.
* Universes: `[Category.{v} C]` on `C : Type u` has objects in `u` and morphisms in `v`.
-/

set_option autoImplicit false

@[expose] public section

/-! ## Many-sorted equational theories and their models in a category -/

section
universe v u u₄ u₅ s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-! ### Syntax -/

/-- A **many-sorted algebraic (relation-free) first-order language** [ARV, Ch. 14]: sorts, and
function symbols `f` with argument sorts `argSorts f` and result sort `resSort f`. Like Mathlib's
`FirstOrder.Language.{u, v}`, it carries its own universes: sorts in `Type u₄`, function symbols in
`Type u₅`, independent of the universes of its models. Mathlib's `FirstOrder.Language` is
single-sorted; see `MSLanguage.ofLanguage`. -/
structure MSLanguage : Type (max (u₄ + 1) (u₅ + 1)) where
  /-- The sorts. -/
  Sorts : Type u₄
  /-- The function symbols. -/
  Functions : Type u₅
  /-- The number of arguments of a function symbol. -/
  arity : Functions → ℕ
  /-- The sorts of the arguments of a function symbol. -/
  argSorts : ∀ f : Functions, Fin (arity f) → Sorts
  /-- The result sort of a function symbol. -/
  resSort : Functions → Sorts

namespace MSLanguage

section General

variable (L : MSLanguage.{u₄, u₅})

/-- **Terms** of sort `s` in the finite context `x₀ : Γ 0, …, xₙ₋₁ : Γ (n-1)`
(cf. Mathlib's `FirstOrder.Language.Term`). -/
inductive Term {n : ℕ} (Γ : Fin n → L.Sorts) : L.Sorts → Type (max u₄ u₅)
  /-- The variable `xᵢ`, of sort `Γ i`. -/
  | var (i : Fin n) : Term Γ (Γ i)
  /-- The term `f(t₀, …, tₘ₋₁)`. -/
  | func (f : L.Functions) (ts : ∀ i : Fin (L.arity f), Term Γ (L.argSorts f i)) :
      Term Γ (L.resSort f)

/-- An **equation**, the sentence `∀ x̄ : Γ, lhs = rhs`, between two terms of the same sort in a
finite context `Γ`. -/
structure Equation where
  /-- The length of the context. -/
  ctxLen : ℕ
  /-- The context. -/
  ctx : Fin ctxLen → L.Sorts
  /-- The sort of the two sides. -/
  sort : L.Sorts
  /-- The left-hand side. -/
  lhs : L.Term ctx sort
  /-- The right-hand side. -/
  rhs : L.Term ctx sort

/-- A **(many-sorted, finitary) equational theory**: a set of equations (cf. Mathlib's
`FirstOrder.Language.Theory := Set L.Sentence`). -/
abbrev Theory : Type (max u₄ u₅) := Set L.Equation

/-! ### Semantics in a category with finite products -/

section Semantics

variable {L} {C : Type u} [Category.{v} C] [HasFiniteProducts C]

variable (L) in
/-- An **`L`-structure** on a family `M : Sorts → C`: a morphism
`funMap f : ∏ᵢ M(argSorts f i) ⟶ M(resSort f)` for each function symbol (cf. Mathlib's
`FirstOrder.Language.Structure`). -/
class Structure (M : L.Sorts → C) where
  /-- The interpretation of a function symbol. -/
  funMap : ∀ f : L.Functions, (∏ᶜ fun i => M (L.argSorts f i)) ⟶ M (L.resSort f)

export Structure (funMap)

variable (M : L.Sorts → C) [L.Structure M]

/-- The **realization of a term** `t : Term Γ s` in `M`, a morphism `∏ᵢ M(Γ i) ⟶ M s`: a variable
is a product projection, and `f(t₀, …)` is `⟨t₀, …⟩ ≫ funMap f`
(cf. Mathlib's `FirstOrder.Language.Term.realize`). -/
noncomputable def Term.realize {n : ℕ} {Γ : Fin n → L.Sorts} :
    ∀ {s : L.Sorts}, L.Term Γ s → ((∏ᶜ fun i => M (Γ i)) ⟶ M s)
  | _, .var i => Pi.π _ i
  | _, .func f ts => Pi.lift (fun i => Term.realize (ts i)) ≫ funMap f

/-- An equation is **realized** in `M` if its two sides have the same realization. -/
def Equation.Realize (φ : L.Equation) : Prop := φ.lhs.realize M = φ.rhs.realize M

/-- `M` is a **model** of `T`, written `M ⊨ T`, if every equation of `T` is realized in `M`
(cf. Mathlib's `FirstOrder.Language.Theory.Model`). -/
class Theory.Model (T : L.Theory) : Prop where
  realize_of_mem : ∀ φ ∈ T, φ.Realize M

@[inherit_doc Theory.Model]
scoped infixl:51 " ⊨ " => Theory.Model

variable (N : L.Sorts → C) [L.Structure N]

/-- A **homomorphism** of `L`-structures: a morphism for each sort commuting with the
interpretations of the function symbols (cf. Mathlib's `FirstOrder.Language.Hom`). -/
@[ext]
structure Hom where
  /-- The component at a sort. -/
  toFun : ∀ s, M s ⟶ N s
  /-- Commutation with the function symbols. -/
  map_fun' : ∀ f : L.Functions, funMap f ≫ toFun (L.resSort f) =
    Limits.Pi.map (fun i => toFun (L.argSorts f i)) ≫ funMap f

variable (C) in
/-- The **category `Mod_C(T)` of models** of `T` in `C`, as bundled models (cf. Mathlib's
`FirstOrder.Language.Theory.ModelType`, here without nonemptiness) [ARV, Ch. 1 and 14]. -/
structure Theory.ModelCat (T : L.Theory) where
  /-- The family of underlying objects. -/
  Carrier : L.Sorts → C
  [struc : L.Structure Carrier]
  [is_model : Theory.Model Carrier T]

attribute [instance] Theory.ModelCat.struc Theory.ModelCat.is_model

variable {T : L.Theory}

/-- The category of models of `T` in `C`, with all homomorphisms. -/
noncomputable instance : Category (T.ModelCat C) where
  Hom A B := L.Hom A.Carrier B.Carrier
  id A := ⟨fun _ => 𝟙 _, fun f => by simp⟩
  comp g h := ⟨fun s => g.toFun s ≫ h.toFun s, fun f => by
    rw [← Category.assoc, g.map_fun', Category.assoc, h.map_fun', ← Category.assoc,
      Limits.Pi.map_comp_map]⟩
end Semantics
end General
end MSLanguage
end UlmerBialgebras.Paper
end

/-! ## Morphisms of equational theories and the induced functors on models -/

section
-- Each `match` below keeps its own auxiliary definition, as in the library that the
-- solution imports. Without this option, Lean would reuse an equal one from earlier
-- in this file, and the elaborated declarations would differ from the library's.
set_option bootstrap.genMatcherCode false
universe v u u₁ u₂ u₃ u₄ u₅ u₆

namespace UlmerBialgebras.Paper.MSLanguage

open CategoryTheory Limits

/-! ### Substitution -/

section Subst

variable {L : MSLanguage.{u₁, u₂}}

/-- **Simultaneous substitution**: replace the variable `xᵢ` of the context `Δ` by the term
`σ i` in the context `Γ`. -/
def Term.subst {n m : ℕ} {Γ : Fin n → L.Sorts} {Δ : Fin m → L.Sorts}
    (σ : ∀ i, L.Term Γ (Δ i)) : ∀ {s : L.Sorts}, L.Term Δ s → L.Term Γ s
  | _, .var i => σ i
  | _, .func f ts => .func f (fun j => Term.subst σ (ts j))
end Subst

/-! ### Morphisms of languages and theories -/

/-- A **morphism of languages** `L₁ → L₂` (an interpretation): a map of sorts, and for each
function symbol of `L₁` a term of `L₂` (a derived operation) in the translated context. -/
structure LangMorphism (L₁ : MSLanguage.{u₁, u₂}) (L₂ : MSLanguage.{u₃, u₄}) where
  /-- The map of sorts. -/
  sortMap : L₁.Sorts → L₂.Sorts
  /-- The derived operation interpreting a function symbol. -/
  funMap : ∀ f : L₁.Functions,
    L₂.Term (fun i => sortMap (L₁.argSorts f i)) (sortMap (L₁.resSort f))

namespace LangMorphism

variable {L₁ : MSLanguage.{u₁, u₂}} {L₂ : MSLanguage.{u₃, u₄}} {L₃ : MSLanguage.{u₅, u₆}}

/-- The **translation of a term** along a language morphism: each function symbol is replaced by
its derived operation. -/
def translate (F : LangMorphism L₁ L₂) {n : ℕ} {Γ : Fin n → L₁.Sorts} :
    ∀ {s : L₁.Sorts}, L₁.Term Γ s → L₂.Term (fun i => F.sortMap (Γ i)) (F.sortMap s)
  | _, .var i => .var i
  | _, .func f ts => (F.funMap f).subst (fun i => translate F (ts i))

/-- The translation of an equation along a language morphism. -/
def translateEquation (F : LangMorphism L₁ L₂) (φ : L₁.Equation) : L₂.Equation :=
  ⟨φ.ctxLen, fun i => F.sortMap (φ.ctx i), F.sortMap φ.sort, F.translate φ.lhs,
    F.translate φ.rhs⟩
end LangMorphism
end UlmerBialgebras.Paper.MSLanguage
end

/-! The files of the formalization that the following sections come from do not import
`CategoryTheory.ReflQuiver.toQuiver` (Mathlib), so it is switched off here, and they elaborate
exactly as there. (It matters in 2-categories: with it, `⟶` between objects of a 2-category resolves
through `ReflQuiver` instead of the 2-category's own composition.) -/
attribute [-instance] CategoryTheory.ReflQuiver.toQuiver

/-! ## Commutative von Neumann regular rings -/

section
namespace UlmerBialgebras

section

variable {R : Type*} [CommRing R]

/-- A commutative ring `R` is *von Neumann regular* if every element `a` admits a
"weak inverse" `b`, i.e. an element with `a * b * a = a`. Equivalent to being reduced of Krull
dimension at most zero
(`UlmerBialgebras.IsVonNeumannRegular.iff_isReduced_and_krullDimLE_zero`). -/
def IsVonNeumannRegular (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, ∃ b : R, a * b * a = a
end
end UlmerBialgebras
end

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

/-! ## Cocommutative comonoids form a cartesian monoidal category -/

section
universe v u

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory Limits ComonObj BraidedCategory

namespace CocommComon

section Braided

variable {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V]

/-! ### The projections and the pairing: definitions -/

section ProjectionDefs

variable (A B : V) [ComonObj A] [ComonObj B]

/-- The first projection of a tensor product of comonoids. -/
noncomputable def fst : A ⊗ B ⟶ A := (A ◁ ε[B]) ≫ (ρ_ A).hom

/-- The second projection of a tensor product of comonoids. -/
noncomputable def snd : A ⊗ B ⟶ B := (ε[A] ▷ B) ≫ (λ_ B).hom
end ProjectionDefs

section LiftDefs

variable {T A B : V} [ComonObj T]

/-- The pairing of two morphisms out of a comonoid. -/
noncomputable def lift (f : T ⟶ A) (g : T ⟶ B) : T ⟶ A ⊗ B := Δ[T] ≫ (f ⊗ₘ g)

/-- `lift f g ≫ fst A B = f` when `g` is a morphism of comonoids. -/
@[reassoc (attr := simp)]
theorem lift_fst [ComonObj B] (f : T ⟶ A) (g : T ⟶ B) [IsComonHom g] :
    lift f g ≫ fst A B = f := sorry

/-- `lift f g ≫ snd A B = g` when `f` is a morphism of comonoids. -/
@[reassoc (attr := simp)]
theorem lift_snd [ComonObj A] (f : T ⟶ A) (g : T ⟶ B) [IsComonHom f] :
    lift f g ≫ snd A B = g := sorry
end LiftDefs

variable [BraidedCategory V]

/-- **The comultiplication of a cocommutative comonoid is a morphism of comonoids**: this is
its compatibility with the comultiplication of `T ⊗ T`. -/
@[reassoc]
theorem comul_tensorμ (T : V) [ComonObj T] [IsCommComonObj T] :
    Δ[T] ≫ (Δ[T] ⊗ₘ Δ[T]) ≫ tensorμ T T T T = Δ[T] ≫ (Δ[T] ⊗ₘ Δ[T]) := sorry

/-! ### The projections -/

section Projections

variable (A B : V) [ComonObj A] [ComonObj B]

/-- The first projection `fst A B : A ⊗ B ⟶ A` is a morphism of comonoids. -/
instance isComonHom_fst : IsComonHom (fst A B) where
  hom_counit := by
    rw [fst, Category.assoc, Comon.tensorObj_counit, MonoidalCategory.tensorHom_def']
    simp [unitors_equal]
  hom_comul := by
    rw [fst, Comon.tensorObj_comul]
    simp only [Category.assoc]
    have key : tensorμ A A (𝟙_ V) (𝟙_ V) ≫ ((ρ_ A).hom ⊗ₘ (ρ_ A).hom)
        = ((A ⊗ A) ◁ (λ_ (𝟙_ V)).hom) ≫ (ρ_ (A ⊗ A)).hom := by
      rw [tensor_right_unitality A A]
      simp [← whiskerLeft_comp_assoc]
    have hB : Δ[B] ≫ (ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ V)).hom = ε[B] := by
      rw [← Category.assoc, counit_comul_hom]; simp
    rw [← tensorHom_comp_tensorHom, ← Category.assoc (tensorμ A A B B),
      ← tensorμ_natural_right A A ε[B] ε[B], Category.assoc, key,
      ← whiskerLeft_comp_assoc, ← Category.assoc,
      ← id_tensorHom (A ⊗ A) ((ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ V)).hom),
      tensorHom_comp_tensorHom_assoc, Category.comp_id, hB, MonoidalCategory.tensorHom_def']
    simp

/-- The second projection `snd A B : A ⊗ B ⟶ B` is a morphism of comonoids. -/
instance isComonHom_snd : IsComonHom (snd A B) where
  hom_counit := by
    rw [snd, Category.assoc, Comon.tensorObj_counit, MonoidalCategory.tensorHom_def]
    simp
  hom_comul := by
    rw [snd, Comon.tensorObj_comul]
    simp only [Category.assoc]
    have key : tensorμ (𝟙_ V) (𝟙_ V) B B ≫ ((λ_ B).hom ⊗ₘ (λ_ B).hom)
        = ((λ_ (𝟙_ V)).hom ▷ (B ⊗ B)) ≫ (λ_ (B ⊗ B)).hom := by
      rw [tensor_left_unitality B B]
      simp
    have hA : Δ[A] ≫ (ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ V)).hom = ε[A] := by
      rw [← Category.assoc, counit_comul_hom]; simp
    rw [← tensorHom_comp_tensorHom, ← Category.assoc (tensorμ A A B B),
      ← tensorμ_natural_left ε[A] ε[A] B B, Category.assoc, key,
      ← comp_whiskerRight_assoc, ← Category.assoc,
      ← tensorHom_id ((ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ V)).hom) (B ⊗ B),
      tensorHom_comp_tensorHom_assoc, Category.comp_id, hA, MonoidalCategory.tensorHom_def]
    simp
end Projections

/-! ### The pairing -/

section Lift

variable {T A B : V} [ComonObj T] [ComonObj A] [ComonObj B]

/-- If `T` is cocommutative and `f`, `g` are morphisms of comonoids, then so is `lift f g`. -/
instance isComonHom_lift [IsCommComonObj T] (f : T ⟶ A) (g : T ⟶ B) [IsComonHom f]
    [IsComonHom g] : IsComonHom (lift f g) where
  hom_counit := by
    rw [lift, Category.assoc, Comon.tensorObj_counit, ← Category.assoc (f ⊗ₘ g),
      tensorHom_comp_tensorHom, IsComonHom.hom_counit, IsComonHom.hom_counit,
      ← Category.assoc, counit_comul_hom]
    simp
  hom_comul := by
    rw [lift, Category.assoc, Comon.tensorObj_comul, ← Category.assoc (f ⊗ₘ g),
      tensorHom_comp_tensorHom, IsComonHom.hom_comul, IsComonHom.hom_comul,
      ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [tensorμ_natural, comul_tensorμ_assoc]
    simp [← tensorHom_comp_tensorHom]

/-- Two comonoid morphisms into a tensor product agree as soon as their two components
agree. -/
theorem hom_ext {h k : T ⟶ A ⊗ B} [IsComonHom h] [IsComonHom k]
    (h₁ : h ≫ fst A B = k ≫ fst A B) (h₂ : h ≫ snd A B = k ≫ snd A B) : h = k := sorry
end Lift
end Braided
end CocommComon

/-! ### Finite products in the category of cocommutative comonoids -/

namespace CommComon

open CocommComon

variable {V : Type u} [Category.{v} V] [MonoidalCategory.{v} V] [SymmetricCategory V]

/-- A morphism of cocommutative comonoids, from a morphism of the underlying objects which
is compatible with the comonoid structures. -/
def homMk {A B : CommComon V} (f : A.X ⟶ B.X) [IsComonHom f] : A ⟶ B :=
  InducedCategory.homMk (F := CommComon.toComon)
    (Comon.Hom.mk (isComonHom_hom := ‹IsComonHom f›) f)

/-- The trivial cocommutative comonoid is a terminal object. -/
noncomputable def trivialIsTerminal : IsTerminal (CommComon.trivial V) := by
  refine IsTerminal.ofUnique (h := fun A => ?_)
  exact Equiv.unique (α := (A ⟶ CommComon.trivial V)) (β := (A.toComon ⟶ Comon.trivial V))
    InducedCategory.homEquiv

/-- The category of cocommutative comonoids has a terminal object. -/
instance instHasTerminalCommComon_foundations : HasTerminal (CommComon V) :=
  trivialIsTerminal.hasTerminal

/-- The underlying map of a morphism of cocommutative comonoids is a comonoid morphism. -/
instance isComonHom_hom_hom {A B : CommComon V} (f : A ⟶ B) :
    IsComonHom (M := A.X) (N := B.X) f.hom.hom :=
  f.hom.isComonHom_hom

/-- The tensor product of two cocommutative comonoids, as a cocommutative comonoid. -/
noncomputable abbrev tensorObj (A B : CommComon V) : CommComon V where
  X := A.X ⊗ B.X

/-- The binary fan on two cocommutative comonoids given by their tensor product and the two
counit projections. -/
@[implicit_reducible]
noncomputable def binaryFan (A B : CommComon V) : BinaryFan A B :=
  BinaryFan.mk (P := tensorObj A B) (homMk (fst A.X B.X)) (homMk (snd A.X B.X))

/-- **The tensor product of cocommutative comonoids is their categorical product.** -/
noncomputable def binaryFanIsLimit (A B : CommComon V) : IsLimit (binaryFan A B) :=
  BinaryFan.IsLimit.mk _
    (fun {T} f g =>
      haveI : IsComonHom (M := T.X) (N := A.X ⊗ B.X) (lift f.hom.hom g.hom.hom) :=
        isComonHom_lift _ _
      homMk (A := T) (B := tensorObj A B) (lift f.hom.hom g.hom.hom))
    (fun {T} f g => by ext; exact lift_fst (T := T.X) (A := A.X) (B := B.X) f.hom.hom g.hom.hom)
    (fun {T} f g => by ext; exact lift_snd (T := T.X) (A := A.X) (B := B.X) f.hom.hom g.hom.hom)
    (fun {T} f g m h₁ h₂ => by
      ext
      have : IsComonHom (M := T.X) (N := A.X ⊗ B.X) m.hom.hom := isComonHom_hom_hom m
      have : IsComonHom (M := T.X) (N := A.X ⊗ B.X) (lift f.hom.hom g.hom.hom) :=
        isComonHom_lift _ _
      refine CocommComon.hom_ext (T := T.X) (A := A.X) (B := B.X) ?_ ?_
      · exact (congr(($(h₁)).hom.hom)).trans
          (lift_fst (T := T.X) (A := A.X) (B := B.X) f.hom.hom g.hom.hom).symm
      · exact (congr(($(h₂)).hom.hom)).trans
          (lift_snd (T := T.X) (A := A.X) (B := B.X) f.hom.hom g.hom.hom).symm)

/-- Any two cocommutative comonoids have a binary product, given by their tensor product. -/
instance hasLimitPair (A B : CommComon V) : HasLimit (pair A B) :=
  ⟨_, binaryFanIsLimit A B⟩

/-- The category of cocommutative comonoids has binary products. -/
instance instHasBinaryProductsCommComon_foundations : HasBinaryProducts (CommComon V) :=
  hasBinaryProducts_of_hasLimit_pair _

/-- The category of cocommutative comonoids has finite products. -/
instance instHasFiniteProductsCommComon_foundations : HasFiniteProducts (CommComon V) :=
  hasFiniteProducts_of_has_binary_and_terminal
end CommComon
end UlmerBialgebras
end

section
universe u v
end

section
end

/-! ## Commutative von Neumann regular rings, and localization -/

section

namespace UlmerBialgebras

open CategoryTheory Limits

/-- A commutative ring `R` is **von Neumann regular** if for every `a : R` there is a `b : R`
with `a * b * a = a`. This is an alias of `UlmerBialgebras.IsVonNeumannRegular`, the definition
used in `Foundations`, and is bridged to Mathlib's `IsReduced R ∧ Ring.KrullDimLE 0 R` by
`UlmerBialgebras.IsVonNeumannRegular.iff_isReduced_and_krullDimLE_zero`. -/
abbrev IsVonNeumannRegularRing (R : Type*) [CommRing R] : Prop :=
  IsVonNeumannRegular R
end UlmerBialgebras
end

/-! The files that the following sections come from import `CategoryTheory.ReflQuiver.toQuiver`
(Mathlib), so it is switched back on. -/
attribute [instance 1000] CategoryTheory.ReflQuiver.toQuiver

section
end

/-! ## The theory of groups over the cartesian 2-signature (for Corollary 6.11) -/

section
universe u₁

namespace UlmerBialgebras.Paper.Cart

open CategoryTheory

/-! ### The multi-sorted theory of groups -/

/-- The function symbols of the theory of groups at a sort. -/
inductive GrpFn | mul | one | inv
  deriving DecidableEq

/-- The equations of the theory of groups at a sort. -/
inductive GrpEqn | assoc | mulOne | oneMul | invMul | mulInv
  deriving DecidableEq
end UlmerBialgebras.Paper.Cart
end

/-! ## The translation of many-sorted equational theories to `Σ_Cart`, and the theory of groups -/

section
-- Each `match` below keeps its own auxiliary definition, as in the library that the
-- solution imports. Without this option, Lean would reuse an equal one from earlier
-- in this file, and the elaborated declarations would differ from the library's.
set_option bootstrap.genMatcherCode false
universe v u s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits Cart

open MSLanguage

/-! ### The theory of groups -/

section Grp

variable (S : Type u)

/-- The **language of groups** in each sort of `S`: for each `s`, a binary `mul`, a constant
`one` and a unary `inv`, all of sort `s`. -/
def grpLanguage : MSLanguage where
  Sorts := S
  Functions := S × GrpFn
  arity := fun | (_, .mul) => 2 | (_, .one) => 0 | (_, .inv) => 1
  argSorts f _ := f.1
  resSort f := f.1

variable {S}

/-- `x * y` at the sort `s`. -/
abbrev grpMul {n : ℕ} {Γ : Fin n → S} (s : S) (x y : (grpLanguage S).Term Γ s) :
    (grpLanguage S).Term Γ s :=
  .func (L := grpLanguage S) (s, .mul) ![x, y]

/-- `1` at the sort `s`. -/
abbrev grpOne {n : ℕ} {Γ : Fin n → S} (s : S) : (grpLanguage S).Term Γ s :=
  .func (L := grpLanguage S) (s, .one) (fun j => (j : Fin 0).elim0)

/-- `x⁻¹` at the sort `s`. -/
abbrev grpInv {n : ℕ} {Γ : Fin n → S} (s : S) (x : (grpLanguage S).Term Γ s) :
    (grpLanguage S).Term Γ s :=
  .func (L := grpLanguage S) (s, .inv) ![x]

/-- The variable `xᵢ` of the context `Fin n → S` constant at `s`. -/
abbrev grpVar {n : ℕ} (s : S) (i : Fin n) : (grpLanguage S).Term (fun _ : Fin n => s) s :=
  .var (L := grpLanguage S) i

variable (S)

/-- `1 ≠ 0` in `ℕ`, named. `grpEquation` uses it as a local instance for its variables in
`Fin 1`, so that its value names this proof, and not one that Lean generates and shares with
other definitions: a copy of these definitions in one file (a Palomar entry) could not reproduce
that sharing. -/
theorem grpEquation_neZero_one : NeZero 1 := sorry
attribute [local instance high] grpEquation_neZero_one in
/-- The group axioms at a sort `s`, as equations: `(x * y) * z = x * (y * z)`, `x * 1 = x`,
`1 * x = x`, `x⁻¹ * x = 1`, `x * x⁻¹ = 1`. -/
def grpEquation : S × GrpEqn → (grpLanguage S).Equation
  | (s, .assoc) => ⟨3, fun _ => s, s,
      grpMul s (grpMul s (grpVar s 0) (grpVar s 1)) (grpVar s 2),
      grpMul s (grpVar s 0) (grpMul s (grpVar s 1) (grpVar s 2))⟩
  | (s, .mulOne) => ⟨1, fun _ => s, s, grpMul s (grpVar s 0) (grpOne s), grpVar s 0⟩
  | (s, .oneMul) => ⟨1, fun _ => s, s, grpMul s (grpOne s) (grpVar s 0), grpVar s 0⟩
  | (s, .invMul) => ⟨1, fun _ => s, s, grpMul s (grpInv s (grpVar s 0)) (grpVar s 0), grpOne s⟩
  | (s, .mulInv) => ⟨1, fun _ => s, s, grpMul s (grpVar s 0) (grpInv s (grpVar s 0)), grpOne s⟩

/-- **The equational theory of groups** in each sort of `S` [ARV, Ch. 1 and 14]. -/
def grpEqTheory : (grpLanguage S).Theory := Set.range (grpEquation S)
end Grp
end UlmerBialgebras.Paper
end

/-! ## Challenge definitions for Corollary 6.11 -/

section
universe v u

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory Opposite

/-- The opposite of a symmetric monoidal category is symmetric, with the braiding provided by
Mathlib (`β_X,Y = (β_{Y,X})ᵒᵖ`). -/
instance symmetricCategoryOp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : SymmetricCategory Cᵒᵖ where
  toBraidedCategory := inferInstance
  symmetry X Y := Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)
end UlmerBialgebras
end

/-! ## The language of groups with further function symbols -/

section
universe u₁

/-! ### The language of groups with further function symbols -/

namespace UlmerBialgebras.Paper.UniversalAlgebra

open Cart MSLanguage

variable (S : Type u₁) (Fn' : Type u₁) (arity' : Fn' → ℕ) (argSorts' : ∀ f, Fin (arity' f) → S)
  (resSort' : Fn' → S)

/-- **The language of groups in each sort of `S`, with further function symbols `Fn'`**, with
their given arities, argument sorts and result sorts. -/
def grpExtLanguage : MSLanguage.{u₁, u₁} where
  Sorts := S
  Functions := (S × GrpFn) ⊕ Fn'
  arity := Sum.elim (grpLanguage S).arity arity'
  argSorts := fun f => match f with
    | .inl f => (grpLanguage S).argSorts f
    | .inr f => argSorts' f
  resSort := Sum.elim (grpLanguage S).resSort resSort'

/-- The inclusion of the language of groups into `grpExtLanguage`: the identity on sorts, and each
group symbol to itself. -/
def grpInl : LangMorphism (grpLanguage S) (grpExtLanguage S Fn' arity' argSorts' resSort') where
  sortMap s := s
  funMap f := .func (L := grpExtLanguage S Fn' arity' argSorts' resSort') (.inl f)
    (fun i => .var i)
end UlmerBialgebras.Paper.UniversalAlgebra
end

/-! ## The statements: Section 6 -/

section
universe u u₁

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory Cart MSLanguage

/-- **Corollary 6.11, for `ModuleCat R`** ([forsman2026syntactic], §6).

```latex
Consider a commutative regular ring $R$. Let $T$ be a multi-sorted theory of universal algebra
extending the theory of groups in each sort $s\in S$. Then $(\Comon_A^\coc)^T$ is exact for $A =
\Mod_R, \Mod_R^\mathrm{op}$.
```

**Reading.**
* "commutative regular ring $R$" ↦ `[CommRing R] (hR : IsVonNeumannRegularRing R)`.
* "$T$ a multi-sorted theory of universal algebra extending the theory of groups in each sort" ↦
  an equational theory `T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory`, over the
  language of groups in each sort of `S` with further function symbols `Fn'`, containing the
  translated group axioms (`hT`).
* "$(\Comon_A^\coc)^T$" ↦ `T.ModelCat (CategoryTheory.CommComon A)`, the category of models.
* "$A = \Mod_R^\mathrm{op}$" and "$A = \Mod_R$" ↦ `(ModuleCat.{u} R)ᵒᵖ` and `ModuleCat.{u} R`
  (with objects in `Type (u + 1)` and morphisms in `Type u`).
* "exact" ↦ `CategoryTheory.BarrExact`.

**Deviations.**
- stronger: also proves the case the paper cites from Gran, Sterck and Vercruysse: Hopf_k^coc is
  Barr-exact for every field k (CHALLENGE.md, *Stronger than the paper*).
-/
theorem modelCat_barrExact_moduleCat {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S}
    (R : Type u) [CommRing R] (hR : IsVonNeumannRegularRing R)
    (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T) :
    BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ)) ∧
      BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R))) := sorry
end UlmerBialgebras.Paper.UniversalAlgebra
end
