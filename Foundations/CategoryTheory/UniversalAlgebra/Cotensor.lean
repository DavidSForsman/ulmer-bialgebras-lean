module

public import Foundations.CategoryTheory.UniversalAlgebra.ParamHom
public import Foundations.CategoryTheory.UniversalAlgebra.MapModel
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Cotensors of models of a single-sorted theory

Let `C` be a cartesian monoidal closed category with finite products and `T` a theory in the
single-sorted language `single Fn arity`. For `X : C` and a model `n` of `T`, the internal hom
`ihom X` is a right adjoint, so it preserves finite products and maps `n` to a model `n^X`
(`MSLanguage.cotensor`), with carrier `(ihom X).obj (U n)`. Uncurrying identifies the model maps
`m ⟶ n^X` with the parametrized homomorphisms `X ⊗ U m ⟶ U n` (`MSLanguage.cotensorEquiv`),
naturally in `m`, `n` and `X`: precomposition with a model map `h` corresponds to `X ◁ U h ≫ φ`,
postcomposition with `cotensorMap X h` to `φ ≫ U h`, and postcomposition with
`cotensorPre u n` to `u ▷ U m ≫ φ`.

## Main results

* `UlmerBialgebras.Paper.MSLanguage.cotensor`: the model `n^X`.
* `UlmerBialgebras.Paper.MSLanguage.cotensorEquiv`: `(m ⟶ n^X) ≃ {φ // IsParamHom φ}`.
* `UlmerBialgebras.Paper.MSLanguage.cotensorEquiv_comp`,
  `UlmerBialgebras.Paper.MSLanguage.cotensorEquiv_comp_cotensorMap`,
  `UlmerBialgebras.Paper.MSLanguage.cotensorEquiv_comp_cotensorPre`: its naturality.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v u s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace MSLanguage

variable {Fn : Type s} {arity : Fn → ℕ} {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {T : (single Fn arity).Theory}

/-- The components of a composite of model maps are the composites of the components. -/
@[simp]
lemma ModelCat.comp_toFun {k m n : T.ModelCat C} (g : k ⟶ m) (h : m ⟶ n) (s : PUnit) :
    Hom.toFun (g ≫ h) s = g.toFun s ≫ h.toFun s := rfl

/-- The components of an identity model map are identities. -/
@[simp]
lemma ModelCat.id_toFun (m : T.ModelCat C) (s : PUnit) : Hom.toFun (𝟙 m) s = 𝟙 _ := rfl

variable [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- Uncurrying a map into a product of internal homs, followed by the inverse of the comparison
map of `ihom X`, is the tuple of the uncurried components. -/
lemma uncurry_comp_inv_piComparison (X : C) {Y : C} {J : Type} [Finite J] (N : J → C)
    (g : Y ⟶ ∏ᶜ fun j => (ihom X).obj (N j)) :
    uncurry (g ≫ inv (piComparison (ihom X) N)) =
      Pi.lift (fun j => uncurry (g ≫ Pi.π _ j)) := by
  refine Pi.hom_ext _ _ fun j => ?_
  rw [limit.lift_π, Fan.mk_π_app, ← uncurry_natural_right, Category.assoc,
    inv_piComparison_comp_map_π]

/-- The **cotensor** `n^X` of a model `n` by an object `X`: the image of `n` under the
product-preserving functor `ihom X`, with carrier `(ihom X).obj (U n)`. -/
noncomputable def cotensor (X : C) (n : T.ModelCat C) : T.ModelCat C :=
  @Theory.ModelCat.mk _ _ _ _ T (fun s => (ihom X).obj (n.Carrier s))
    (Structure.map (ihom X) n.Carrier) (Theory.Model.map (ihom X) n.Carrier)

/-- The carrier of the cotensor `n^X` is `(ihom X).obj (U n)`. -/
@[simp]
lemma cotensor_carrier (X : C) (n : T.ModelCat C) (s : PUnit) :
    (cotensor X n).Carrier s = (ihom X).obj (n.Carrier s) := rfl

/-- The operations of the cotensor `n^X` are `inv (piComparison (ihom X) _) ≫ ihom X (f)`. -/
lemma cotensor_funMap (X : C) (n : T.ModelCat C) (f : Fn) :
    funMap (L := single Fn arity) (M := (cotensor X n).Carrier) f =
      inv (piComparison (ihom X) _) ≫ (ihom X).map (funMap (L := single Fn arity) f) := rfl

/-- Uncurrying a map into the product of `arity f` copies of `(ihom X).obj (U n)`, followed by
the operation `f` of `n^X`, is the tuple of the uncurried components followed by `f` in `n`. -/
lemma uncurry_comp_funMap_cotensor (X : C) (n : T.ModelCat C) (f : Fn) {Y : C}
    (g : Y ⟶ ∏ᶜ fun _ : Fin (arity f) => (ihom X).obj (n.Carrier ⟨⟩)) :
    uncurry (g ≫ inv (piComparison (ihom X) fun _ : Fin (arity f) => n.Carrier ⟨⟩) ≫
        (ihom X).map (funMap (L := single Fn arity) f)) =
      Pi.lift (fun i => uncurry (g ≫ Pi.π _ i)) ≫ funMap (L := single Fn arity) f := by
  rw [← Category.assoc, uncurry_natural_right, uncurry_comp_inv_piComparison]

/-- A map `h : U m ⟶ (ihom X).obj (U n)` commutes with the operation `f` (of `m` and of `n^X`)
exactly when its uncurrying satisfies the parametrized homomorphism condition at `f`. -/
lemma comp_funMap_cotensor_iff (X : C) {m n : T.ModelCat C}
    (h : m.Carrier ⟨⟩ ⟶ (ihom X).obj (n.Carrier ⟨⟩)) (f : Fn) :
    funMap (L := single Fn arity) f ≫ h =
        Limits.Pi.map (fun _ : Fin (arity f) => h) ≫
          inv (piComparison (ihom X) fun _ : Fin (arity f) => n.Carrier ⟨⟩) ≫
            (ihom X).map (funMap (L := single Fn arity) f) ↔
      X ◁ funMap (L := single Fn arity) f ≫ uncurry h =
        Pi.lift (fun i => X ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ uncurry h) ≫
          funMap (L := single Fn arity) f := by
  rw [← uncurry_injective.eq_iff, uncurry_natural_left, uncurry_comp_funMap_cotensor]
  simp only [Pi.map_π, uncurry_natural_left]

/-- The model maps `m ⟶ n^X` are the parametrized homomorphisms `X ⊗ U m ⟶ U n`, by uncurrying:
`h` corresponds to `uncurry (U h)`. -/
noncomputable def cotensorEquiv (X : C) (m n : T.ModelCat C) :
    (m ⟶ cotensor X n) ≃ {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ} where
  toFun h := ⟨uncurry (h.toFun ⟨⟩), fun f => (comp_funMap_cotensor_iff X _ f).1 (h.map_fun' f)⟩
  invFun φ := ⟨fun _ => curry φ.1, fun f => (comp_funMap_cotensor_iff X _ f).2 (by
    rw [uncurry_curry]
    exact φ.2 f)⟩
  left_inv h := Hom.ext (funext fun _ => curry_uncurry _)
  right_inv φ := Subtype.ext (uncurry_curry _)

/-- The parametrized homomorphism of a model map `h : m ⟶ n^X` is `uncurry (U h)`. -/
@[simp]
lemma cotensorEquiv_apply_coe (X : C) {m n : T.ModelCat C} (h : m ⟶ cotensor X n) :
    (cotensorEquiv X m n h).1 = uncurry (h.toFun ⟨⟩) := rfl

/-- The model map of a parametrized homomorphism `φ` has the components `curry φ`. -/
@[simp]
lemma cotensorEquiv_symm_apply_toFun (X : C) {m n : T.ModelCat C}
    (φ : {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ}) (s : PUnit) :
    ((cotensorEquiv X m n).symm φ).toFun s = curry φ.1 := rfl

/-- **Naturality in `m`:** precomposition with a model map `h : m' ⟶ m` corresponds to
`X ◁ U h ≫ φ`. -/
lemma cotensorEquiv_comp (X : C) {m' m n : T.ModelCat C} (h : m' ⟶ m) (g : m ⟶ cotensor X n) :
    (cotensorEquiv X m' n (h ≫ g)).1 = X ◁ h.toFun ⟨⟩ ≫ (cotensorEquiv X m n g).1 :=
  uncurry_natural_left _ _

/-- The model map `n^X ⟶ n'^X` induced by a model map `h : n ⟶ n'`, with components
`(ihom X).map (U h)`. -/
noncomputable def cotensorMap (X : C) {n n' : T.ModelCat C} (h : n ⟶ n') :
    cotensor X n ⟶ cotensor X n' :=
  Hom.map (ihom X) h

/-- The components of `cotensorMap X h` are `(ihom X).map (U h)`. -/
@[simp]
lemma cotensorMap_toFun (X : C) {n n' : T.ModelCat C} (h : n ⟶ n') (s : PUnit) :
    (cotensorMap X h).toFun s = (ihom X).map (h.toFun s) := rfl

/-- **Naturality in `n`:** postcomposition with `cotensorMap X h` corresponds to `φ ≫ U h`. -/
lemma cotensorEquiv_comp_cotensorMap (X : C) {m n n' : T.ModelCat C} (g : m ⟶ cotensor X n)
    (h : n ⟶ n') :
    (cotensorEquiv X m n' (g ≫ cotensorMap X h)).1 = (cotensorEquiv X m n g).1 ≫ h.toFun ⟨⟩ :=
  uncurry_natural_right _ _

/-- The model map `n^X ⟶ n^X'` induced by `u : X' ⟶ X`: it corresponds to the parametrized
homomorphism `u ▷ _ ≫ uncurry (𝟙 _)`. -/
noncomputable def cotensorPre {X X' : C} (u : X' ⟶ X) (n : T.ModelCat C) :
    cotensor X n ⟶ cotensor X' n :=
  (cotensorEquiv X' _ n).symm
    ⟨u ▷ _ ≫ (cotensorEquiv X _ n (𝟙 _)).1, (cotensorEquiv X _ n (𝟙 _)).2.whiskerRight_comp u⟩

/-- The components of `cotensorPre u n` are `(MonoidalClosed.pre u).app (U n)`. -/
lemma cotensorPre_toFun {X X' : C} (u : X' ⟶ X) (n : T.ModelCat C) (s : PUnit) :
    (cotensorPre u n).toFun s = (MonoidalClosed.pre u).app (n.Carrier s) := by
  rw [cotensorPre, cotensorEquiv_symm_apply_toFun]
  exact (curry_pre_app u (uncurry (𝟙 _))).symm.trans (by rw [curry_uncurry, Category.id_comp])

/-- **Naturality in `X`:** postcomposition with `cotensorPre u n` corresponds to
`u ▷ U m ≫ φ`. -/
lemma cotensorEquiv_comp_cotensorPre {X X' : C} (u : X' ⟶ X) {m n : T.ModelCat C}
    (g : m ⟶ cotensor X n) :
    (cotensorEquiv X' m n (g ≫ cotensorPre u n)).1 = u ▷ _ ≫ (cotensorEquiv X m n g).1 := by
  rw [cotensorEquiv_comp, cotensorPre, Equiv.apply_symm_apply, Subtype.coe_mk,
    whisker_exchange_assoc,
    ← cotensorEquiv_comp, Category.comp_id]

end MSLanguage

end UlmerBialgebras.Paper
