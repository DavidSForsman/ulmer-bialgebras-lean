module

public import Foundations.CategoryTheory.Bicategory.PIE

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Heterogeneous equality of 2-cells

Tools for the proofs of `UlmerBialgebras/Proofs/Sec5/Doctrinal.lean`: whiskering, composition with
`eqToHom`s and projections to a product preserve and detect heterogeneous equality of 2-cells.

## Main results

* `heq_whiskerRight`, `heq_whiskerLeft`: whiskering preserves heterogeneous equality;
* `heq_of_proj`: 2-cells into a product are heterogeneously equal when their projections are.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Proposition 3.11
-/

universe u v w

namespace UlmerBialgebras.Paper.Doctrinal

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-! ## Heterogeneous equality of 2-cells -/

section HEqTools

variable {a b c : Obj}

/-- Right whiskering preserves heterogeneous equality of 2-cells whose sources and targets are
equal. -/
lemma heq_whiskerRight {f g f' g' : a ⟶ b} (hf : f = f') (hg : g = g') {α : f ⟶ g}
    {α' : f' ⟶ g'} (h : HEq α α') (k : b ⟶ c) : HEq (α ▷ k) (α' ▷ k) := by
  subst hf hg; cases h; rfl

/-- Left whiskering preserves heterogeneous equality of 2-cells whose sources and targets are equal.
-/
lemma heq_whiskerLeft (k : c ⟶ a) {f g f' g' : a ⟶ b} (hf : f = f') (hg : g = g')
    {α : f ⟶ g} {α' : f' ⟶ g'} (h : HEq α α') : HEq (k ◁ α) (k ◁ α') := by
  subst hf hg; cases h; rfl

/-- Right whiskering a 2-cell by equal 1-cells gives heterogeneously equal 2-cells. -/
lemma heq_whiskerRight_obj {f g : a ⟶ b} (α : f ⟶ g) {k k' : b ⟶ c} (e : k = k') :
    HEq (α ▷ k) (α ▷ k') := by
  subst e; rfl

/-- Left whiskering a 2-cell by equal 1-cells gives heterogeneously equal 2-cells. -/
lemma heq_whiskerLeft_obj {k k' : c ⟶ a} (e : k = k') {f g : a ⟶ b} (α : f ⟶ g) :
    HEq (k ◁ α) (k' ◁ α) := by
  subst e; rfl

/-- Two `eqToHom` morphisms with equal sources are heterogeneously equal. -/
lemma heq_eqToHom_eqToHom {C : Type*} [Category C] {X Y X' Y' : C} (p : X = Y) (q : X' = Y')
    (h : X = X') : HEq (eqToHom p) (eqToHom q) := by
  subst h p; subst q; rfl

/-- Pre- and postcomposing a morphism with `eqToHom`s gives a morphism heterogeneously equal to it.
-/
lemma eqToHom_comp_comp_eqToHom_heq {C : Type*} [Category C] {X Y X' Y' : C} (p : X = X')
    (q : Y' = Y) (x : X' ⟶ Y') : HEq (eqToHom p ≫ x ≫ eqToHom q) x := by
  subst p q; simp

variable {d : Obj}

/-- In a strict bicategory, whiskering by a composite `h ≫ k` is heterogeneously equal to whiskering
by `h` and then by `k`. -/
lemma whiskerR_comp₁ [Bicategory.Strict Obj] {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (k : c ⟶ d) :
    HEq (η ▷ (h ≫ k)) ((η ▷ h) ▷ k) := by
  rw [Bicategory.Strict.whiskerRight_comp]; exact eqToHom_comp_comp_eqToHom_heq _ _ _

/-- In a strict bicategory, left whiskering by a composite `f ≫ g` is heterogeneously equal to left
whiskering by `g` and then by `f`. -/
lemma whiskerL_comp₁ [Bicategory.Strict Obj] (f : a ⟶ b) (g : b ⟶ c) {h k : c ⟶ d} (η : h ⟶ k) :
    HEq ((f ≫ g) ◁ η) (f ◁ g ◁ η) := by
  rw [Bicategory.Strict.comp_whiskerLeft]; exact eqToHom_comp_comp_eqToHom_heq _ _ _

/-- In a strict bicategory, `f ◁ (η ▷ k)` is heterogeneously equal to `(f ◁ η) ▷ k`. -/
lemma whisker_mid [Bicategory.Strict Obj] (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) (k : c ⟶ d) :
    HEq (f ◁ (η ▷ k)) ((f ◁ η) ▷ k) := by
  rw [Bicategory.Strict.whisker_assoc]; exact eqToHom_comp_comp_eqToHom_heq _ _ _

/-- Heterogeneously equal morphisms `x` and `y` with the same source satisfy `x = y ≫ eqToHom h`. -/
lemma eq_comp_eqToHom_of_heq {C : Type*} [Category C] {X Y Y' : C} (x : X ⟶ Y) (y : X ⟶ Y')
    (h : Y' = Y) (hxy : HEq x y) : x = y ≫ eqToHom h := by
  subst h; simpa using eq_of_heq hxy

/-- Two mutually inverse `eqToHom`s in the middle of a composite cancel:
`(m ≫ eqToHom p) ≫ (eqToHom q ≫ k) = m ≫ k`. -/
lemma comp_eqToHom_eqToHom_comp {C : Type*} [Category C] {W X Y Z : C} (m : W ⟶ X) (p : X = Y)
    (q : Y = X) (k : X ⟶ Z) : (m ≫ eqToHom p) ≫ (eqToHom q ≫ k) = m ≫ k := by
  subst p; simp

/-- Postcomposition with an `eqToHom` is cancellable. -/
lemma comp_eqToHom_cancel {C : Type*} [Category C] {X Y Z : C} (p : Y = Z) {u v : X ⟶ Y}
    (h : u ≫ eqToHom p = v ≫ eqToHom p) : u = v := by
  subst p; simpa using h

/-- An `eqToHom` is heterogeneously equal to the identity on its source. -/
lemma eqToHom_heq_id {C : Type*} [Category C] {X Y : C} (p : X = Y) : HEq (eqToHom p) (𝟙 X) := by
  subst p; rfl

/-- The lift into a product followed by the `i`-th projection and a 1-cell `h` is the `i`-th
component followed by `h`. -/
lemma lift_π_assoc [Bicategory.Strict Obj] {ι : Type*} {cs : ι → Obj}
    (P : Product cs) {x : Obj} (g : ∀ i, x ⟶ cs i)
    (i : ι) (h : cs i ⟶ c) : P.lift g ≫ (P.π i ≫ h) = g i ≫ h := by
  rw [← Category.assoc, P.lift_π]

/-- 2-cells into a product with heterogeneously equal components are heterogeneously equal. -/
lemma heq_of_proj {ι : Type*} {cs : ι → Obj} (P : Product cs) {X : Obj} {x x' y y' : X ⟶ P.pt}
    (ex : x = x') (ey : y = y') (α : x ⟶ y) (β : x' ⟶ y')
    (h : ∀ i, HEq (α ▷ P.π i) (β ▷ P.π i)) : HEq α β := by
  subst ex ey
  exact heq_of_eq (P.cell_ext fun i => eq_of_heq (h i))

end HEqTools

end UlmerBialgebras.Paper.Doctrinal
