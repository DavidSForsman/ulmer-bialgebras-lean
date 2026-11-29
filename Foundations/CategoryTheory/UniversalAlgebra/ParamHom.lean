module

public import Foundations.CategoryTheory.UniversalAlgebra.SingleSorted

/-!
# Parametrized homomorphisms of models of a single-sorted theory

Let `C` be a cartesian monoidal category with finite products, `T` a theory in the single-sorted
language `single Fn arity`, and `m`, `n` models of `T` in `C`, with underlying objects `U m` and
`U n`. A morphism `φ : X ⊗ U m ⟶ U n` is a **parametrized homomorphism** (`MSLanguage.IsParamHom`)
if it is a homomorphism in its second variable: for every operation `f`,
`X ◁ f ≫ φ = ⟨X ◁ πᵢ ≫ φ⟩ᵢ ≫ f`. A **bimorphism** `U k ⊗ U m ⟶ U n` is a homomorphism in each
variable (`MSLanguage.IsBimorphism`).

Parametrized homomorphisms are closed under reparametrization, pre- and postcomposition with
homomorphisms, and composition; model maps are parametrized homomorphisms; and at the parameter
`𝟙_ C` they are the model maps. If `T` is commutative in `C`, an operation applied to a family of
parametrized homomorphisms is one: this is the only place where commutativity enters.

## Main results

* `UlmerBialgebras.Paper.MSLanguage.IsParamHom`, `UlmerBialgebras.Paper.MSLanguage.IsBimorphism`.
* `UlmerBialgebras.Paper.MSLanguage.IsParamHom.whiskerRight_comp`,
  `UlmerBialgebras.Paper.MSLanguage.IsParamHom.comp_hom`,
  `UlmerBialgebras.Paper.MSLanguage.IsParamHom.whiskerLeft_hom_comp`,
  `UlmerBialgebras.Paper.MSLanguage.IsParamHom.snd_comp_hom`,
  `UlmerBialgebras.Paper.MSLanguage.IsParamHom.assoc_comp`: the closure lemmas.
* `UlmerBialgebras.Paper.MSLanguage.IsParamHom.lift_comp_funMap`: an operation applied to
  parametrized homomorphisms, for a commutative theory.
* `UlmerBialgebras.Paper.MSLanguage.paramHomUnitEquiv`: parametrized homomorphisms at the
  parameter `𝟙_ C` are the model maps.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v u s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace MSLanguage

variable {Fn : Type s} {arity : Fn → ℕ} {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  [CartesianMonoidalCategory C] {T : (single Fn arity).Theory}

/-- A morphism `φ : X ⊗ U m ⟶ U n` is a **parametrized homomorphism**, with parameter `X`: it is a
homomorphism in its second variable, `X ◁ f ≫ φ = ⟨X ◁ πᵢ ≫ φ⟩ᵢ ≫ f` for every operation `f`. -/
def IsParamHom {m n : T.ModelCat C} {X : C} (φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩) : Prop :=
  ∀ f : Fn, X ◁ funMap (L := single Fn arity) f ≫ φ =
    Pi.lift (fun i => X ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ φ) ≫
      funMap (L := single Fn arity) f

/-- A morphism `β : U k ⊗ U m ⟶ U n` is a **bimorphism**: a homomorphism in each variable. -/
def IsBimorphism [BraidedCategory C] {k m n : T.ModelCat C}
    (β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩) : Prop :=
  IsParamHom (m := m) β ∧ IsParamHom (m := k) ((β_ _ _).hom ≫ β)

namespace IsParamHom

variable {m n p : T.ModelCat C}

/-- A whiskering `X ◁ πᵢ` followed by a whiskering on the right is the whiskering on the right
followed by `X' ◁ πᵢ`. -/
lemma lift_whiskerLeft_comp {X X' : C} (u : X' ⟶ X) (f : Fn) (φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩) :
    Pi.lift (fun i => X' ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ u ▷ _ ≫ φ) =
      u ▷ _ ≫ Pi.lift (fun i => X ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ φ) := by
  ext i
  simp [whisker_exchange_assoc]

/-- **Reparametrization:** if `φ` is a parametrized homomorphism with parameter `X`, then so is
`u ▷ U m ≫ φ` with parameter `X'`, for `u : X' ⟶ X`. -/
lemma whiskerRight_comp {X X' : C} {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩} (hφ : IsParamHom φ)
    (u : X' ⟶ X) : IsParamHom (u ▷ m.Carrier ⟨⟩ ≫ φ) := fun f => by
  rw [lift_whiskerLeft_comp, Category.assoc, ← hφ f, ← whisker_exchange_assoc]

/-- **Postcomposition:** if `φ` is a parametrized homomorphism, then so is `φ ≫ U h` for a model
map `h : n ⟶ p`. -/
lemma comp_hom {X : C} {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩} (hφ : IsParamHom φ) (h : n ⟶ p) :
    IsParamHom (φ ≫ h.toFun ⟨⟩) := fun f => by
  have hh := h.map_fun' f
  dsimp at hh
  rw [← Category.assoc, hφ f, Category.assoc, hh, ← Category.assoc]
  congr 1
  ext i
  simp

/-- **Precomposition:** if `φ` is a parametrized homomorphism, then so is `X ◁ U h ≫ φ` for a model
map `h : p ⟶ m`. -/
lemma whiskerLeft_hom_comp {X : C} {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩} (hφ : IsParamHom φ)
    (h : p ⟶ m) : IsParamHom (X ◁ h.toFun ⟨⟩ ≫ φ) := fun f => by
  have hh := h.map_fun' f
  dsimp at hh
  rw [← whiskerLeft_comp_assoc, hh, whiskerLeft_comp_assoc, hφ f, ← Category.assoc]
  congr 1
  ext i
  simp only [Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
  rw [← whiskerLeft_comp_assoc, Pi.map_π, whiskerLeft_comp_assoc]

/-- **Model maps are parametrized homomorphisms:** `snd X (U m) ≫ U h`, for a model map
`h : m ⟶ n`. -/
lemma snd_comp_hom (X : C) (h : m ⟶ n) : IsParamHom (snd X (m.Carrier ⟨⟩) ≫ h.toFun ⟨⟩) :=
  fun f => by
  have hh := h.map_fun' f
  dsimp at hh
  rw [← Category.assoc, whiskerLeft_snd, Category.assoc, hh, ← Category.assoc]
  congr 1
  ext i
  simp

/-- **Composition:** if `φ : X ⊗ U m ⟶ U n` and `ψ : Y ⊗ U n ⟶ U p` are parametrized
homomorphisms, then so is `(α_ Y X _).hom ≫ Y ◁ φ ≫ ψ`, with parameter `Y ⊗ X`. -/
lemma assoc_comp {X Y : C} {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩}
    {ψ : Y ⊗ n.Carrier ⟨⟩ ⟶ p.Carrier ⟨⟩} (hφ : IsParamHom φ) (hψ : IsParamHom ψ) :
    IsParamHom ((α_ Y X _).hom ≫ Y ◁ φ ≫ ψ) := fun f => by
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hφ f, whiskerLeft_comp_assoc,
    hψ f]
  simp only [← Category.assoc]
  congr 1
  ext i
  simp only [Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, tensor_whiskerLeft,
    Iso.inv_hom_id, Category.comp_id, Iso.cancel_iso_hom_left]
  rw [← whiskerLeft_comp_assoc]
  simp

end IsParamHom

/-- **The one place commutativity enters:** if `T` is commutative in `C` and every `φ i` is a
parametrized homomorphism with parameter `X`, then so is `⟨φ i⟩ᵢ ≫ g` for an operation `g`. -/
lemma IsParamHom.lift_comp_funMap (hT : T.IsCommutativeIn C) {m n : T.ModelCat C} {X : C}
    (g : Fn) {φ : Fin (arity g) → (X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩)}
    (hφ : ∀ j, IsParamHom (φ j)) :
    IsParamHom (Pi.lift φ ≫ funMap (L := single Fn arity) g) := fun f => by
  have hc := hT n f g (fun i j => X ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ φ j)
  have hl : X ◁ funMap (L := single Fn arity) f ≫ Pi.lift φ =
      Pi.lift (fun j => Pi.lift (fun i =>
        X ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ φ j) ≫
          funMap (L := single Fn arity) f) := by
    ext j
    simp [hφ j f]
  rw [← Category.assoc, hl, hc]
  congr 1
  ext i
  simp only [limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
  rw [← Category.assoc]
  congr 1
  ext j
  simp

/-- At the parameter `𝟙_ C`, **parametrized homomorphisms are the model maps**: `φ` corresponds to
the map with component `(λ_ _).inv ≫ φ`. -/
noncomputable def paramHomUnitEquiv (m n : T.ModelCat C) :
    {φ : 𝟙_ C ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ} ≃ (m ⟶ n) where
  toFun φ :=
    { toFun := fun _ => (λ_ _).inv ≫ φ.1
      map_fun' := fun f => by
        dsimp
        rw [leftUnitor_inv_naturality_assoc, φ.2 f, ← Category.assoc]
        congr 1
        ext i
        simp }
  invFun h := ⟨snd _ _ ≫ h.toFun ⟨⟩, IsParamHom.snd_comp_hom _ h⟩
  left_inv φ := Subtype.ext (by simp [← leftUnitor_hom])
  right_inv h := Hom.ext (funext fun _ => by simp)

end MSLanguage

end UlmerBialgebras.Paper
