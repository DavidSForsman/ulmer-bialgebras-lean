module

public import Companion.Foundations.CategoryTheory.UniversalAlgebra.Tensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal closed category of models of a commutative theory

Let `C` be a braided cartesian monoidal closed category, `T` a theory in the single-sorted
language `single Fn arity` that is commutative in `C`, and `F ⊣ U` a free functor for the
forgetful functor `U : Mod_C T ⥤ C` (`MSLanguage.forgetOne`). If `Mod_C T` has coproducts indexed
by `Fn ⊕ Fn` and coequalizers, the tensor product `k ⊗_T m` (`MSLanguage.tensorObj`) makes
`Mod_C T` a symmetric monoidal category with unit the free model `F (𝟙_ C)`
(`MSLanguage.ModelCat.monoidalCategory`, `MSLanguage.ModelCat.symmetricCategory`), and the
forgetful functor is lax braided, with tensorator the universal bimorphism `ub k m`
(`MSLanguage.ModelCat.forgetLaxBraided`). If moreover `C` has products indexed by `Fn` and
equalizers, `m ⊗_T -` is left adjoint to the hom-model functor `[m, -]_T`, so the monoidal
structure is closed (`MSLanguage.ModelCat.monoidalClosed`).

Coherence is proved by uniqueness. The structure maps are characterized by what they do after
the universal bimorphisms: the tensor product of maps by
`ub k m ≫ U (f ⊗_T g) = (U f ⊗ U g) ≫ ub k' m'`, the inverse associator by
`U k ◁ ub m n ≫ ub k _ ≫ U α⁻¹ = (α_ _ _ _).inv ≫ ub k m ▷ U n ≫ ub _ n`, and so on. Maps out
of an iterated tensor product are determined by their restriction along the iterated universal
bimorphisms (`MSLanguage.tensor3_hom_ext`, `MSLanguage.tensor4_hom_ext`), by the parametrized
universal property of `⊗_T` (`MSLanguage.tensorParam_ext`) and of `F (𝟙_ C)`
(`MSLanguage.unitParam_ext`). Each axiom thereby becomes the same axiom for the cartesian
monoidal structure of `C`. The existence of the inverse associator and of the right unitor uses
that homomorphy in the first variable extends along these dense maps
(`MSLanguage.IsParamHomLeft.of_whiskerLeft`), which is where commutativity enters; the associator
and the left unitor are then obtained with the braiding.

## Main results

* `UlmerBialgebras.Paper.MSLanguage.tensorHom`, `UlmerBialgebras.Paper.MSLanguage.tensorBraid`,
  `UlmerBialgebras.Paper.MSLanguage.tensorAssoc`,
  `UlmerBialgebras.Paper.MSLanguage.tensorLeftUnitor`,
  `UlmerBialgebras.Paper.MSLanguage.tensorRightUnitor`: the structure maps.
* `UlmerBialgebras.Paper.MSLanguage.tensor_pentagon`,
  `UlmerBialgebras.Paper.MSLanguage.tensor_triangle`,
  `UlmerBialgebras.Paper.MSLanguage.tensor_hexagon_forward`,
  `UlmerBialgebras.Paper.MSLanguage.tensor_hexagon_reverse`: the coherence axioms.
* `UlmerBialgebras.Paper.MSLanguage.ModelCat.monoidalCategory`: `Mod_C T` is monoidal.
* `UlmerBialgebras.Paper.MSLanguage.ModelCat.symmetricCategory`: `Mod_C T` is symmetric
  monoidal.
* `UlmerBialgebras.Paper.MSLanguage.ModelCat.forgetLaxBraided`: the forgetful functor is lax
  braided.
* `UlmerBialgebras.Paper.MSLanguage.ModelCat.monoidalClosed`: `Mod_C T` is monoidal closed, with
  internal hom the hom-model functor.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v u s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite

namespace MSLanguage

variable {Fn : Type s} {arity : Fn → ℕ} {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  [CartesianMonoidalCategory C] {T : (single Fn arity).Theory}


section ParamLemmas

variable {m n p : T.ModelCat C}

/-- **Composition in the first variable:** if `ψ : U m ⊗ Y ⟶ U n` and `χ : U n ⊗ X ⟶ U p` are
homomorphisms in their first variable, then so is `(α_ _ Y X).inv ≫ ψ ▷ X ≫ χ`. -/
lemma IsParamHomLeft.assoc_comp {X Y : C} {ψ : m.Carrier ⟨⟩ ⊗ Y ⟶ n.Carrier ⟨⟩}
    {χ : n.Carrier ⟨⟩ ⊗ X ⟶ p.Carrier ⟨⟩} (hψ : IsParamHomLeft ψ) (hχ : IsParamHomLeft χ) :
    IsParamHomLeft ((α_ (m.Carrier ⟨⟩) Y X).inv ≫ ψ ▷ X ≫ χ) := fun f => by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hψ f,
    comp_whiskerRight_assoc, hχ f]
  simp only [← Category.assoc]
  congr 1
  ext j
  simp only [Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
  rw [← comp_whiskerRight_assoc, limit.lift_π, Fan.mk_π_app, comp_whiskerRight_assoc,
    associator_inv_naturality_left_assoc]

/-- **Homomorphy in the first variable extends along a dense map:** let `u : P ⟶ U A` be such
that parametrized homomorphisms `X ⊗ U A ⟶ U q` are determined by their restriction along
`X ◁ u`. If a parametrized homomorphism `φ : U k ⊗ U A ⟶ U q` restricts along `U k ◁ u` to a
homomorphism in the first variable, then `φ` is one. -/
lemma IsParamHomLeft.of_whiskerLeft (hT : T.IsCommutativeIn C) {P : C} {A k q : T.ModelCat C}
    (u : P ⟶ A.Carrier ⟨⟩)
    (hu : ∀ {X : C} {φ φ' : X ⊗ A.Carrier ⟨⟩ ⟶ q.Carrier ⟨⟩}, IsParamHom φ → IsParamHom φ' →
      X ◁ u ≫ φ = X ◁ u ≫ φ' → φ = φ')
    {φ : k.Carrier ⟨⟩ ⊗ A.Carrier ⟨⟩ ⟶ q.Carrier ⟨⟩} (hφ : IsParamHom φ)
    (h : IsParamHomLeft (k.Carrier ⟨⟩ ◁ u ≫ φ)) : IsParamHomLeft φ := fun f => by
  refine hu (hφ.whiskerRight_comp _)
    (IsParamHom.lift_comp_funMap hT f fun i => hφ.whiskerRight_comp _) ?_
  rw [whisker_exchange_assoc, h f]
  simp only [← Category.assoc]
  congr 1
  ext i
  simp [whisker_exchange_assoc]

variable [BraidedCategory C]

/-- **Homomorphy in a middle variable:** if `φ : U x ⊗ U i ⟶ U a` is a parametrized
homomorphism and `χ : U a ⊗ U y ⟶ U q` is a homomorphism in its first variable, then
`φ ▷ U y ≫ χ`, with `U i` moved to the right, is a parametrized homomorphism with parameter
`U x ⊗ U y`. -/
lemma isParamHom_middle {x i y a q : T.ModelCat C}
    {φ : x.Carrier ⟨⟩ ⊗ i.Carrier ⟨⟩ ⟶ a.Carrier ⟨⟩}
    {χ : a.Carrier ⟨⟩ ⊗ y.Carrier ⟨⟩ ⟶ q.Carrier ⟨⟩}
    (hφ : IsParamHom φ) (hχ : IsParamHomLeft χ) :
    IsParamHom (m := i) (X := x.Carrier ⟨⟩ ⊗ y.Carrier ⟨⟩)
      ((α_ _ _ _).hom ≫ x.Carrier ⟨⟩ ◁ (β_ (y.Carrier ⟨⟩) (i.Carrier ⟨⟩)).hom ≫ (α_ _ _ _).inv ≫
        φ ▷ y.Carrier ⟨⟩ ≫ χ) := by
  have h := (hφ.assoc_comp ((isParamHomLeft_iff _).1 hχ)).whiskerRight_comp
    (β_ (x.Carrier ⟨⟩) (y.Carrier ⟨⟩)).hom
  convert h using 1
  rw [BraidedCategory.braiding_naturality_right_assoc]
  simp only [← Category.assoc]
  congr 2
  ext <;> simp

/-- The right unitor `ρ_ (U m) : U m ⊗ 𝟙_ C ⟶ U m` is a homomorphism in its first variable. -/
lemma isParamHomLeft_rightUnitor (m : T.ModelCat C) :
    IsParamHomLeft (m := m) (n := m) (ρ_ (m.Carrier ⟨⟩)).hom :=
  (isParamHomLeft_iff _).2 (by
    convert IsParamHom.snd_comp_hom (𝟙_ C) (𝟙 m) using 1
    simp [rightUnitor_hom, leftUnitor_hom])

end ParamLemmas

variable [BraidedCategory C]

section Hom

variable {F : C ⥤ T.ModelCat C} (adj : F ⊣ forgetOne T C)
  [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)] [HasCoequalizers (T.ModelCat C)]

/-- `(U f ⊗ U g) ≫ ub k' m'` is a bimorphism, for model maps `f : k ⟶ k'` and `g : m ⟶ m'`. -/
lemma isBimorphism_tensorHom_comp_ub {k k' m m' : T.ModelCat C} (f : k ⟶ k') (g : m ⟶ m') :
    IsBimorphism (k := k) (m := m) ((f.toFun ⟨⟩ ⊗ₘ g.toFun ⟨⟩) ≫ ub adj k' m') := by
  have h := (isBimorphism_iff _).1 (isBimorphism_ub adj k' m')
  rw [isBimorphism_iff, tensorHom_def, Category.assoc]
  exact ⟨(h.1.whiskerLeft_comp _).whiskerRight_hom_comp f,
    (h.2.whiskerLeft_hom_comp g).whiskerRight_comp _⟩

/-- The **tensor product of model maps** `f ⊗_T g : k ⊗_T m ⟶ k' ⊗_T m'`, the model map of the
bimorphism `(U f ⊗ U g) ≫ ub k' m'`. -/
noncomputable def tensorHom {k k' m m' : T.ModelCat C} (f : k ⟶ k') (g : m ⟶ m') :
    tensorObj adj k m ⟶ tensorObj adj k' m' :=
  (tensorHomEquiv adj k m _).symm ⟨_, isBimorphism_tensorHom_comp_ub adj f g⟩

/-- The tensor product of model maps is determined by
`ub k m ≫ U (f ⊗_T g) = U f ▷ U m ≫ U k' ◁ U g ≫ ub k' m'`. -/
@[reassoc (attr := simp)]
lemma ub_comp_tensorHom {k k' m m' : T.ModelCat C} (f : k ⟶ k') (g : m ⟶ m') :
    ub adj k m ≫ (tensorHom adj f g).toFun ⟨⟩ =
      f.toFun ⟨⟩ ▷ m.Carrier ⟨⟩ ≫ k'.Carrier ⟨⟩ ◁ g.toFun ⟨⟩ ≫ ub adj k' m' :=
  (ub_comp_tensorHomEquiv_symm adj k m _).trans (by
    simp only [tensorHom_def, Category.assoc])

/-- `ub_comp_tensorHom`, whiskered on the right. -/
@[reassoc (attr := simp)]
lemma whiskerRight_ub_comp_tensorHom {k k' m m' : T.ModelCat C} (f : k ⟶ k') (g : m ⟶ m')
    (Z : C) : ub adj k m ▷ Z ≫ (tensorHom adj f g).toFun ⟨⟩ ▷ Z =
      (f.toFun ⟨⟩ ▷ m.Carrier ⟨⟩) ▷ Z ≫ (k'.Carrier ⟨⟩ ◁ g.toFun ⟨⟩) ▷ Z ≫ ub adj k' m' ▷ Z := by
  simp only [← comp_whiskerRight, ub_comp_tensorHom]

/-- `ub_comp_tensorHom`, whiskered on the left. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_ub_comp_tensorHom {k k' m m' : T.ModelCat C} (f : k ⟶ k') (g : m ⟶ m')
    (Z : C) : Z ◁ ub adj k m ≫ Z ◁ (tensorHom adj f g).toFun ⟨⟩ =
      Z ◁ (f.toFun ⟨⟩ ▷ m.Carrier ⟨⟩) ≫ Z ◁ (k'.Carrier ⟨⟩ ◁ g.toFun ⟨⟩) ≫ Z ◁ ub adj k' m' := by
  simp only [← whiskerLeft_comp, ub_comp_tensorHom]

/-- The tensor product of identities is the identity. -/
@[simp]
lemma tensorHom_id_id (k m : T.ModelCat C) :
    tensorHom adj (𝟙 k) (𝟙 m) = 𝟙 (tensorObj adj k m) :=
  tensor_hom_ext adj _ _ (by simp)

/-- The tensor product of model maps is functorial. -/
@[reassoc]
lemma tensorHom_comp_tensorHom {k₁ k₂ k₃ m₁ m₂ m₃ : T.ModelCat C} (f₁ : k₁ ⟶ k₂) (f₂ : m₁ ⟶ m₂)
    (g₁ : k₂ ⟶ k₃) (g₂ : m₂ ⟶ m₃) :
    tensorHom adj f₁ f₂ ≫ tensorHom adj g₁ g₂ = tensorHom adj (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  tensor_hom_ext adj _ _ (by simp [whisker_exchange_assoc])

/-- The **braiding** `k ⊗_T m ⟶ m ⊗_T k`, the model map of the bimorphism `β ≫ ub m k`. -/
noncomputable def tensorBraid (k m : T.ModelCat C) : tensorObj adj k m ⟶ tensorObj adj m k :=
  (tensorHomEquiv adj k m _).symm
    (swapBimorphismEquiv k m _ ⟨ub adj m k, (isBimorphism_iff _).1 (isBimorphism_ub adj m k)⟩)

/-- The braiding is determined by `ub k m ≫ U (β k m) = β ≫ ub m k`. -/
@[reassoc (attr := simp)]
lemma ub_comp_tensorBraid (k m : T.ModelCat C) :
    ub adj k m ≫ (tensorBraid adj k m).toFun ⟨⟩ = (β_ _ _).hom ≫ ub adj m k :=
  ub_comp_tensorHomEquiv_symm adj k m _

/-- `ub_comp_tensorBraid`, whiskered on the right. -/
@[reassoc (attr := simp)]
lemma whiskerRight_ub_comp_tensorBraid (k m : T.ModelCat C) (Z : C) :
    ub adj k m ▷ Z ≫ (tensorBraid adj k m).toFun ⟨⟩ ▷ Z = (β_ _ _).hom ▷ Z ≫ ub adj m k ▷ Z := by
  simp only [← comp_whiskerRight, ub_comp_tensorBraid]

/-- `ub_comp_tensorBraid`, whiskered on the left. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_ub_comp_tensorBraid (k m : T.ModelCat C) (Z : C) :
    Z ◁ ub adj k m ≫ Z ◁ (tensorBraid adj k m).toFun ⟨⟩ = Z ◁ (β_ _ _).hom ≫ Z ◁ ub adj m k := by
  simp only [← whiskerLeft_comp, ub_comp_tensorBraid]

/-- **Naturality of the braiding.** -/
@[reassoc]
lemma tensorHom_comp_tensorBraid {k k' m m' : T.ModelCat C} (f : k ⟶ k') (g : m ⟶ m') :
    tensorHom adj f g ≫ tensorBraid adj k' m' = tensorBraid adj k m ≫ tensorHom adj g f :=
  tensor_hom_ext adj _ _ (by simp [whisker_exchange_assoc])

/-- The braiding is an involution. -/
@[reassoc (attr := simp)]
lemma tensorBraid_tensorBraid (k m : T.ModelCat C) :
    tensorBraid adj k m ≫ tensorBraid adj m k = 𝟙 _ :=
  tensor_hom_ext adj _ _ (by simp)

/-- The restriction `(α_ _ _ _).inv ≫ ub k m ▷ U n ≫ ub (k ⊗_T m) n` of the inverse associator
is a parametrized bimorphism, with parameter `U k`. -/
lemma isParamBimorphism_assocInv (k m n : T.ModelCat C) :
    IsParamBimorphism (k := m) (m := n) (n := tensorObj adj (tensorObj adj k m) n)
      ((α_ (k.Carrier ⟨⟩) (m.Carrier ⟨⟩) (n.Carrier ⟨⟩)).inv ≫ ub adj k m ▷ n.Carrier ⟨⟩ ≫
        ub adj (tensorObj adj k m) n) := by
  refine ⟨?_, ?_⟩
  · rw [Iso.hom_inv_id_assoc]
    exact (isBimorphism_ub adj _ n).1.whiskerRight_comp _
  · exact isParamHom_middle (isBimorphism_ub adj k m).1
      ((isBimorphism_iff _).1 (isBimorphism_ub adj (tensorObj adj k m) n)).1

/-- The restriction of the inverse associator is a homomorphism in its first variable. -/
lemma isParamHomLeft_assocInv (k m n : T.ModelCat C) :
    IsParamHomLeft (m := k) (n := tensorObj adj (tensorObj adj k m) n)
      ((α_ (k.Carrier ⟨⟩) (m.Carrier ⟨⟩) (n.Carrier ⟨⟩)).inv ≫ ub adj k m ▷ n.Carrier ⟨⟩ ≫
        ub adj (tensorObj adj k m) n) :=
  ((isBimorphism_iff _).1 (isBimorphism_ub adj k m)).1.assoc_comp
    ((isBimorphism_iff _).1 (isBimorphism_ub adj _ n)).1

/-- The inverse right unitor `m ⟶ m ⊗_T F (𝟙_ C)`, with underlying map
`(ρ_ (U m)).inv ≫ U m ◁ η ≫ ub m _`. -/
noncomputable def tensorRightUnitorInv (m : T.ModelCat C) : m ⟶ tensorObj adj m (F.obj (𝟙_ C)) :=
  paramHomUnitEquiv m _ ⟨(β_ _ _).hom ≫ m.Carrier ⟨⟩ ◁ adj.unit.app (𝟙_ C) ≫ ub adj m _,
    (isParamHomLeft_iff _).1
      (((isBimorphism_iff _).1 (isBimorphism_ub adj m _)).1.whiskerLeft_comp _)⟩

/-- The underlying map of the inverse right unitor is
`(ρ_ (U m)).inv ≫ U m ◁ η ≫ ub m _`. -/
@[simp]
lemma tensorRightUnitorInv_toFun (m : T.ModelCat C) (s : PUnit) :
    (tensorRightUnitorInv adj m).toFun s =
      (ρ_ (m.Carrier ⟨⟩)).inv ≫ m.Carrier ⟨⟩ ◁ adj.unit.app (𝟙_ C) ≫ ub adj m _ := by
  simp [tensorRightUnitorInv, paramHomUnitEquiv]

end Hom

section Closed

variable [MonoidalClosed C] (hT : T.IsCommutativeIn C) {F : C ⥤ T.ModelCat C}
  (adj : F ⊣ forgetOne T C) [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)]
  [HasCoequalizers (T.ModelCat C)]

/-- Parametrized homomorphisms `X ⊗ U (k ⊗_T (m ⊗_T n)) ⟶ U q` are determined by their
restriction along `X ◁ (U k ◁ ub m n ≫ ub k (m ⊗_T n))`. -/
lemma tensorParam3_ext {X : C} {k m n q : T.ModelCat C}
    {φ φ' : X ⊗ (tensorObj adj k (tensorObj adj m n)).Carrier ⟨⟩ ⟶ q.Carrier ⟨⟩}
    (hφ : IsParamHom φ) (hφ' : IsParamHom φ')
    (h : X ◁ k.Carrier ⟨⟩ ◁ ub adj m n ≫ X ◁ ub adj k (tensorObj adj m n) ≫ φ =
      X ◁ k.Carrier ⟨⟩ ◁ ub adj m n ≫ X ◁ ub adj k (tensorObj adj m n) ≫ φ') : φ = φ' := by
  refine tensorParam_ext adj hφ hφ' ?_
  rw [← Iso.inv_hom_id_assoc (α_ X (k.Carrier ⟨⟩) _) (X ◁ ub adj k _ ≫ φ),
    ← Iso.inv_hom_id_assoc (α_ X (k.Carrier ⟨⟩) _) (X ◁ ub adj k _ ≫ φ')]
  congr 1
  refine tensorParam_ext adj ((isBimorphism_ub adj k _).1.assoc_comp hφ)
    ((isBimorphism_ub adj k _).1.assoc_comp hφ') ?_
  rw [associator_naturality_right_assoc, associator_naturality_right_assoc, h]

/-- Model maps out of `k ⊗_T (m ⊗_T n)` are determined by their restriction along
`U k ◁ ub m n ≫ ub k (m ⊗_T n)`. -/
lemma tensor3_hom_ext {k m n q : T.ModelCat C} {g g' : tensorObj adj k (tensorObj adj m n) ⟶ q}
    (h : k.Carrier ⟨⟩ ◁ ub adj m n ≫ ub adj k _ ≫ g.toFun ⟨⟩ =
      k.Carrier ⟨⟩ ◁ ub adj m n ≫ ub adj k _ ≫ g'.toFun ⟨⟩) : g = g' :=
  tensor_hom_ext adj _ _ (tensorParam_ext adj ((isBimorphism_ub adj k _).1.comp_hom g)
    ((isBimorphism_ub adj k _).1.comp_hom g') h)

/-- Model maps out of `k ⊗_T (m ⊗_T (n ⊗_T p))` are determined by their restriction along
`U k ◁ U m ◁ ub n p ≫ U k ◁ ub m _ ≫ ub k _`. -/
lemma tensor4_hom_ext {k m n p q : T.ModelCat C}
    {g g' : tensorObj adj k (tensorObj adj m (tensorObj adj n p)) ⟶ q}
    (h : k.Carrier ⟨⟩ ◁ m.Carrier ⟨⟩ ◁ ub adj n p ≫ k.Carrier ⟨⟩ ◁ ub adj m _ ≫ ub adj k _ ≫
        g.toFun ⟨⟩ =
      k.Carrier ⟨⟩ ◁ m.Carrier ⟨⟩ ◁ ub adj n p ≫ k.Carrier ⟨⟩ ◁ ub adj m _ ≫ ub adj k _ ≫
        g'.toFun ⟨⟩) : g = g' :=
  tensor_hom_ext adj _ _ (tensorParam3_ext adj ((isBimorphism_ub adj k _).1.comp_hom g)
    ((isBimorphism_ub adj k _).1.comp_hom g') h)

/-- Model maps out of `m ⊗_T F (𝟙_ C)` are determined by their restriction along
`U m ◁ η ≫ ub m _`, with `η` the generator `adj.unit.app (𝟙_ C)`. -/
lemma tensorUnit_hom_ext {m q : T.ModelCat C} {g g' : tensorObj adj m (F.obj (𝟙_ C)) ⟶ q}
    (h : m.Carrier ⟨⟩ ◁ adj.unit.app (𝟙_ C) ≫ ub adj m _ ≫ g.toFun ⟨⟩ =
      m.Carrier ⟨⟩ ◁ adj.unit.app (𝟙_ C) ≫ ub adj m _ ≫ g'.toFun ⟨⟩) : g = g' :=
  tensor_hom_ext adj _ _ (unitParam_ext adj ((isBimorphism_ub adj m _).1.comp_hom g)
    ((isBimorphism_ub adj m _).1.comp_hom g') h)

/-- The **inverse associator** `k ⊗_T (m ⊗_T n) ⟶ (k ⊗_T m) ⊗_T n`, the model map whose
restriction along `U k ◁ ub m n ≫ ub k _` is `(α_ _ _ _).inv ≫ ub k m ▷ U n ≫ ub _ n`. -/
noncomputable def tensorAssocInv (k m n : T.ModelCat C) :
    tensorObj adj k (tensorObj adj m n) ⟶ tensorObj adj (tensorObj adj k m) n :=
  (tensorHomEquiv adj k _ _).symm
    ⟨((tensorParamEquiv adj (k.Carrier ⟨⟩) m n _).symm
        ⟨_, isParamBimorphism_assocInv adj k m n⟩).1,
      (isBimorphism_iff _).2 ⟨IsParamHomLeft.of_whiskerLeft hT (ub adj m n)
        (fun hφ hφ' h => tensorParam_ext adj hφ hφ' h) ((tensorParamEquiv adj _ m n _).symm _).2
        (by
          rw [whiskerLeft_ub_comp_tensorParamEquiv_symm]
          exact isParamHomLeft_assocInv adj k m n),
       ((tensorParamEquiv adj _ m n _).symm _).2⟩⟩

/-- The inverse associator is determined by
`U k ◁ ub m n ≫ ub k _ ≫ U α⁻¹ = (α_ _ _ _).inv ≫ ub k m ▷ U n ≫ ub _ n`. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_ub_comp_ub_comp_tensorAssocInv (k m n : T.ModelCat C) :
    k.Carrier ⟨⟩ ◁ ub adj m n ≫ ub adj k _ ≫ (tensorAssocInv hT adj k m n).toFun ⟨⟩ =
      (α_ _ _ _).inv ≫ ub adj k m ▷ n.Carrier ⟨⟩ ≫ ub adj (tensorObj adj k m) n := by
  rw [tensorAssocInv, ub_comp_tensorHomEquiv_symm]
  exact whiskerLeft_ub_comp_tensorParamEquiv_symm adj _

/-- `whiskerLeft_ub_comp_ub_comp_tensorAssocInv`, whiskered on the left. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_whiskerLeft_ub_comp_tensorAssocInv (Z : C) (k m n : T.ModelCat C) :
    Z ◁ k.Carrier ⟨⟩ ◁ ub adj m n ≫ Z ◁ ub adj k _ ≫ Z ◁ (tensorAssocInv hT adj k m n).toFun ⟨⟩ =
      Z ◁ (α_ _ _ _).inv ≫ Z ◁ (ub adj k m ▷ n.Carrier ⟨⟩) ≫ Z ◁ ub adj (tensorObj adj k m) n := by
  simp only [← whiskerLeft_comp, whiskerLeft_ub_comp_ub_comp_tensorAssocInv]

/-- The **associator** `(k ⊗_T m) ⊗_T n ⟶ k ⊗_T (m ⊗_T n)`, built from the inverse associator
and the braiding. -/
noncomputable def tensorAssocHom (k m n : T.ModelCat C) :
    tensorObj adj (tensorObj adj k m) n ⟶ tensorObj adj k (tensorObj adj m n) :=
  tensorBraid adj _ n ≫ tensorAssocInv hT adj n k m ≫ tensorBraid adj _ m ≫
    tensorAssocInv hT adj m n k ≫ tensorBraid adj _ k

/-- Model maps out of `(k ⊗_T m) ⊗_T n` are determined by their restriction along
`ub k m ▷ U n ≫ ub (k ⊗_T m) n`. -/
lemma tensor3_hom_ext' {k m n q : T.ModelCat C} {g g' : tensorObj adj (tensorObj adj k m) n ⟶ q}
    (h : ub adj k m ▷ n.Carrier ⟨⟩ ≫ ub adj _ n ≫ g.toFun ⟨⟩ =
      ub adj k m ▷ n.Carrier ⟨⟩ ≫ ub adj _ n ≫ g'.toFun ⟨⟩) : g = g' := by
  rw [← Category.id_comp g, ← Category.id_comp g',
    ← tensorBraid_tensorBraid adj (tensorObj adj k m) n, Category.assoc, Category.assoc]
  congr 1
  refine tensor3_hom_ext adj ?_
  simp only [ModelCat.comp_toFun, ub_comp_tensorBraid_assoc,
    BraidedCategory.braiding_naturality_right_assoc, h]

/-- The associator is determined by
`ub k m ▷ U n ≫ ub _ n ≫ U α = (α_ _ _ _).hom ≫ U k ◁ ub m n ≫ ub k _`. -/
@[reassoc (attr := simp)]
lemma whiskerRight_ub_comp_ub_comp_tensorAssocHom (k m n : T.ModelCat C) :
    ub adj k m ▷ n.Carrier ⟨⟩ ≫ ub adj _ n ≫ (tensorAssocHom hT adj k m n).toFun ⟨⟩ =
      (α_ _ _ _).hom ≫ k.Carrier ⟨⟩ ◁ ub adj m n ≫ ub adj k (tensorObj adj m n) := by
  simp only [tensorAssocHom, ModelCat.comp_toFun, ub_comp_tensorBraid_assoc,
    ub_comp_tensorBraid, BraidedCategory.braiding_naturality_left_assoc,
    whiskerLeft_ub_comp_ub_comp_tensorAssocInv_assoc]
  simp only [← Category.assoc]
  congr 2
  ext <;> simp

/-- The inverse associator followed by the associator is the identity. -/
@[reassoc (attr := simp)]
lemma tensorAssocInv_tensorAssocHom (k m n : T.ModelCat C) :
    tensorAssocInv hT adj k m n ≫ tensorAssocHom hT adj k m n = 𝟙 _ :=
  tensor3_hom_ext adj (by simp)

/-- The associator followed by the inverse associator is the identity. -/
@[reassoc (attr := simp)]
lemma tensorAssocHom_tensorAssocInv (k m n : T.ModelCat C) :
    tensorAssocHom hT adj k m n ≫ tensorAssocInv hT adj k m n = 𝟙 _ :=
  tensor3_hom_ext' adj (by simp)

/-- The **associator** `(k ⊗_T m) ⊗_T n ≅ k ⊗_T (m ⊗_T n)`. -/
@[simps]
noncomputable def tensorAssoc (k m n : T.ModelCat C) :
    tensorObj adj (tensorObj adj k m) n ≅ tensorObj adj k (tensorObj adj m n) where
  hom := tensorAssocHom hT adj k m n
  inv := tensorAssocInv hT adj k m n

/-- The **right unitor** `m ⊗_T F (𝟙_ C) ⟶ m`, the model map whose restriction along
`U m ◁ η ≫ ub m _` is `(ρ_ (U m)).hom`. -/
noncomputable def tensorRightUnitorHom (m : T.ModelCat C) : tensorObj adj m (F.obj (𝟙_ C)) ⟶ m :=
  (tensorHomEquiv adj m _ m).symm ⟨((unitParamEquiv adj (m.Carrier ⟨⟩) m).symm (𝟙 _)).1,
    (isBimorphism_iff _).2 ⟨IsParamHomLeft.of_whiskerLeft hT (adj.unit.app (𝟙_ C))
      (fun hφ hφ' h => unitParam_ext adj hφ hφ' h) ((unitParamEquiv adj _ m).symm _).2
      (by
        rw [whiskerLeft_unit_comp_unitParamEquiv_symm, Category.comp_id]
        exact isParamHomLeft_rightUnitor m),
      ((unitParamEquiv adj _ m).symm _).2⟩⟩

/-- The right unitor is determined by `U m ◁ η ≫ ub m _ ≫ U ρ = (ρ_ (U m)).hom`. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_unit_comp_ub_comp_tensorRightUnitorHom (m : T.ModelCat C) :
    m.Carrier ⟨⟩ ◁ adj.unit.app (𝟙_ C) ≫ ub adj m _ ≫ (tensorRightUnitorHom hT adj m).toFun ⟨⟩ =
      (ρ_ (m.Carrier ⟨⟩)).hom := by
  rw [tensorRightUnitorHom, ub_comp_tensorHomEquiv_symm,
    whiskerLeft_unit_comp_unitParamEquiv_symm, Category.comp_id]

/-- The **right unitor** `m ⊗_T F (𝟙_ C) ≅ m`. -/
@[simps]
noncomputable def tensorRightUnitor (m : T.ModelCat C) : tensorObj adj m (F.obj (𝟙_ C)) ≅ m where
  hom := tensorRightUnitorHom hT adj m
  inv := tensorRightUnitorInv adj m
  hom_inv_id := tensorUnit_hom_ext adj (by simp)
  inv_hom_id := Hom.ext (funext fun ⟨⟩ => by simp)

/-- The **left unitor** `F (𝟙_ C) ⊗_T m ≅ m`: the braiding followed by the right unitor. -/
noncomputable def tensorLeftUnitor (m : T.ModelCat C) : tensorObj adj (F.obj (𝟙_ C)) m ≅ m :=
  { hom := tensorBraid adj _ m
    inv := tensorBraid adj m _
    hom_inv_id := tensorBraid_tensorBraid adj _ m
    inv_hom_id := tensorBraid_tensorBraid adj m _ } ≪≫ tensorRightUnitor hT adj m

/-- The left unitor is determined by `η ▷ U m ≫ ub _ m ≫ U λ = (λ_ (U m)).hom`. -/
@[reassoc (attr := simp)]
lemma whiskerRight_unit_comp_ub_comp_tensorLeftUnitor_hom (m : T.ModelCat C) :
    adj.unit.app (𝟙_ C) ▷ m.Carrier ⟨⟩ ≫ ub adj _ m ≫ (tensorLeftUnitor hT adj m).hom.toFun ⟨⟩ =
      (λ_ (m.Carrier ⟨⟩)).hom := by
  simp [tensorLeftUnitor]

/-- Model maps out of `F (𝟙_ C) ⊗_T m` are determined by their restriction along
`η ▷ U m ≫ ub _ m`. -/
lemma tensorUnit_hom_ext' {m q : T.ModelCat C} {g g' : tensorObj adj (F.obj (𝟙_ C)) m ⟶ q}
    (h : adj.unit.app (𝟙_ C) ▷ m.Carrier ⟨⟩ ≫ ub adj _ m ≫ g.toFun ⟨⟩ =
      adj.unit.app (𝟙_ C) ▷ m.Carrier ⟨⟩ ≫ ub adj _ m ≫ g'.toFun ⟨⟩) : g = g' := by
  rw [← Category.id_comp g, ← Category.id_comp g', ← tensorBraid_tensorBraid adj _ m,
    Category.assoc, Category.assoc]
  congr 1
  refine tensorUnit_hom_ext adj ?_
  simp only [ModelCat.comp_toFun, ub_comp_tensorBraid_assoc]
  dsimp only [Functor.comp_obj, Functor.id_obj, forgetOne_obj]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, h]

/-- Model maps out of `(x ⊗_T F (𝟙_ C)) ⊗_T y` are determined by their restriction along
`(U x ◁ η ≫ ub x _) ▷ U y ≫ ub _ y`. -/
lemma tensorMidUnit_hom_ext {x y q : T.ModelCat C}
    {g g' : tensorObj adj (tensorObj adj x (F.obj (𝟙_ C))) y ⟶ q}
    (h : (x.Carrier ⟨⟩ ◁ adj.unit.app (𝟙_ C) ≫ ub adj x _) ▷ y.Carrier ⟨⟩ ≫ ub adj _ y ≫
        g.toFun ⟨⟩ =
      (x.Carrier ⟨⟩ ◁ adj.unit.app (𝟙_ C) ≫ ub adj x _) ▷ y.Carrier ⟨⟩ ≫ ub adj _ y ≫
        g'.toFun ⟨⟩) : g = g' := by
  refine tensor3_hom_ext' adj ?_
  have hb := fun g : tensorObj adj (tensorObj adj x (F.obj (𝟙_ C))) y ⟶ q =>
    isParamHom_middle (isBimorphism_ub adj x (F.obj (𝟙_ C))).1
      (((isBimorphism_iff _).1 (isBimorphism_ub adj _ y)).1.comp_hom g)
  have := unitParam_ext adj (hb g) (hb g') (by
    dsimp only [Functor.comp_obj, Functor.id_obj, forgetOne_obj]
    rw [associator_naturality_right_assoc, associator_naturality_right_assoc]
    congr 1
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
    congr 1
    simpa using h)
  exact (cancel_epi _).1 ((cancel_epi _).1 ((cancel_epi _).1 this))

/-- **Naturality of the associator.** -/
lemma tensorAssocHom_naturality {k₁ k₂ k₃ m₁ m₂ m₃ : T.ModelCat C} (f₁ : k₁ ⟶ m₁) (f₂ : k₂ ⟶ m₂)
    (f₃ : k₃ ⟶ m₃) :
    tensorHom adj (tensorHom adj f₁ f₂) f₃ ≫ tensorAssocHom hT adj m₁ m₂ m₃ =
      tensorAssocHom hT adj k₁ k₂ k₃ ≫ tensorHom adj f₁ (tensorHom adj f₂ f₃) :=
  tensor3_hom_ext' adj (by
    simp only [ModelCat.comp_toFun, whiskerRight_ub_comp_ub_comp_tensorAssocHom_assoc]
    simp only [ub_comp_tensorHom_assoc, ← whisker_exchange_assoc, tensor_whiskerLeft,
      whiskerRight_ub_comp_tensorHom_assoc, whisker_assoc,
      whiskerRight_ub_comp_ub_comp_tensorAssocHom, Category.assoc, Iso.inv_hom_id_assoc,
      ub_comp_tensorHom, whiskerLeft_ub_comp_tensorHom_assoc, Iso.cancel_iso_hom_left]
    rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, whisker_exchange,
      whiskerLeft_comp_assoc])

/-- **Naturality of the left unitor.** -/
lemma tensorLeftUnitor_naturality {m m' : T.ModelCat C} (f : m ⟶ m') :
    tensorHom adj (𝟙 (F.obj (𝟙_ C))) f ≫ (tensorLeftUnitor hT adj m').hom =
      (tensorLeftUnitor hT adj m).hom ≫ f :=
  tensorUnit_hom_ext' adj (by simp [← whisker_exchange_assoc])

/-- **Naturality of the right unitor.** -/
lemma tensorRightUnitor_naturality {m m' : T.ModelCat C} (f : m ⟶ m') :
    tensorHom adj f (𝟙 (F.obj (𝟙_ C))) ≫ (tensorRightUnitor hT adj m').hom =
      (tensorRightUnitor hT adj m).hom ≫ f :=
  tensorUnit_hom_ext adj (by simp [whisker_exchange_assoc])

/-- **The triangle identity.** -/
lemma tensor_triangle (x y : T.ModelCat C) :
    tensorAssocHom hT adj x (F.obj (𝟙_ C)) y ≫
        tensorHom adj (𝟙 x) (tensorLeftUnitor hT adj y).hom =
      tensorHom adj (tensorRightUnitor hT adj x).hom (𝟙 y) :=
  tensorMidUnit_hom_ext adj (by
    simp only [ModelCat.comp_toFun, comp_whiskerRight, Category.assoc,
      whiskerRight_ub_comp_ub_comp_tensorAssocHom_assoc, ub_comp_tensorHom, ModelCat.id_toFun,
      id_whiskerRight, Category.id_comp, tensorRightUnitor_hom, whiskerLeft_id]
    dsimp only [Functor.comp_obj, Functor.id_obj, forgetOne_obj]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, Category.assoc,
      whiskerRight_unit_comp_ub_comp_tensorLeftUnitor_hom,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
      whiskerLeft_unit_comp_ub_comp_tensorRightUnitorHom, triangle_assoc])

/-- **The pentagon identity** for the inverse associators. -/
lemma tensor_pentagon_inv (w x y z : T.ModelCat C) :
    tensorHom adj (𝟙 w) (tensorAssocInv hT adj x y z) ≫ tensorAssocInv hT adj w _ z ≫
        tensorHom adj (tensorAssocInv hT adj w x y) (𝟙 z) =
      tensorAssocInv hT adj w x _ ≫ tensorAssocInv hT adj _ y z :=
  tensor4_hom_ext adj (by
    simp only [ModelCat.comp_toFun, ub_comp_tensorHom_assoc, ub_comp_tensorHom,
      ModelCat.id_toFun, id_whiskerRight, whiskerLeft_id, Category.id_comp,
      whiskerLeft_whiskerLeft_ub_comp_tensorAssocInv_assoc,
      whiskerLeft_ub_comp_ub_comp_tensorAssocInv_assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, whiskerLeft_ub_comp_ub_comp_tensorAssocInv,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      whiskerLeft_ub_comp_ub_comp_tensorAssocInv]
    simp)

/-- **The pentagon identity.** -/
lemma tensor_pentagon (w x y z : T.ModelCat C) :
    tensorHom adj (tensorAssocHom hT adj w x y) (𝟙 z) ≫ tensorAssocHom hT adj w _ z ≫
        tensorHom adj (𝟙 w) (tensorAssocHom hT adj x y z) =
      tensorAssocHom hT adj _ y z ≫ tensorAssocHom hT adj w x _ := by
  have : ∀ k m n : T.ModelCat C, IsIso (tensorAssocInv hT adj k m n) := fun k m n =>
    (tensorAssoc hT adj k m n).isIso_inv
  rw [← cancel_mono (tensorAssocInv hT adj w x _ ≫ tensorAssocInv hT adj _ y z)]
  conv_lhs => rw [← tensor_pentagon_inv]
  simp [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]

/-- **The first hexagon identity.** -/
lemma tensor_hexagon_forward (x y z : T.ModelCat C) :
    tensorAssocHom hT adj x y z ≫ tensorBraid adj x _ ≫ tensorAssocHom hT adj y z x =
      tensorHom adj (tensorBraid adj x y) (𝟙 z) ≫ tensorAssocHom hT adj y x z ≫
        tensorHom adj (𝟙 y) (tensorBraid adj x z) :=
  tensor3_hom_ext' adj (by
    simp)

/-- **The second hexagon identity.** -/
lemma tensor_hexagon_reverse (x y z : T.ModelCat C) :
    tensorAssocInv hT adj x y z ≫ tensorBraid adj _ z ≫ tensorAssocInv hT adj z x y =
      tensorHom adj (𝟙 x) (tensorBraid adj y z) ≫ tensorAssocInv hT adj x z y ≫
        tensorHom adj (tensorBraid adj x z) (𝟙 y) :=
  tensor3_hom_ext adj (by
    simp)

/-- The monoidal data on `Mod_C T`: the tensor product `⊗_T`, the unit `F (𝟙_ C)`, the
associator and the unitors. -/
@[instance_reducible]
noncomputable def ModelCat.monoidalCategoryStruct : MonoidalCategoryStruct (T.ModelCat C) where
  tensorObj k m := tensorObj adj k m
  whiskerLeft k _ _ g := tensorHom adj (𝟙 k) g
  whiskerRight f m := tensorHom adj f (𝟙 m)
  tensorHom := tensorHom adj
  tensorUnit := F.obj (𝟙_ C)
  associator := tensorAssoc hT adj
  leftUnitor := tensorLeftUnitor hT adj
  rightUnitor := tensorRightUnitor hT adj

/-- **The monoidal category of models** of a commutative theory `T`: the tensor product `⊗_T`
with unit the free model `F (𝟙_ C)`. -/
@[instance_reducible]
noncomputable def ModelCat.monoidalCategory : MonoidalCategory (T.ModelCat C) :=
  letI := ModelCat.monoidalCategoryStruct hT adj
  .ofTensorHom (tensorHom_id_id adj) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (tensorHom_comp_tensorHom adj) (tensorAssocHom_naturality hT adj)
    (tensorLeftUnitor_naturality hT adj) (tensorRightUnitor_naturality hT adj)
    (tensor_pentagon hT adj) (tensor_triangle hT adj)

/-- **The symmetric monoidal category of models** of a commutative theory `T`, with the
braiding `tensorBraid`. -/
@[instance_reducible]
noncomputable def ModelCat.symmetricCategory :
    letI := ModelCat.monoidalCategory hT adj
    SymmetricCategory (T.ModelCat C) :=
  letI := ModelCat.monoidalCategory hT adj
  { braiding := fun k m => ⟨tensorBraid adj k m, tensorBraid adj m k,
      tensorBraid_tensorBraid adj k m, tensorBraid_tensorBraid adj m k⟩
    braiding_naturality_right := fun X _ _ f => tensorHom_comp_tensorBraid adj (𝟙 X) f
    braiding_naturality_left := fun f Z => tensorHom_comp_tensorBraid adj f (𝟙 Z)
    hexagon_forward := tensor_hexagon_forward hT adj
    hexagon_reverse := tensor_hexagon_reverse hT adj
    symmetry := tensorBraid_tensorBraid adj }

/-- **The forgetful functor is lax braided**, with tensorator the universal bimorphism `ub` and
unit the generator `η = adj.unit.app (𝟙_ C)`. -/
@[instance_reducible]
noncomputable def ModelCat.forgetLaxBraided :
    letI := ModelCat.monoidalCategory hT adj
    letI := ModelCat.symmetricCategory hT adj
    (forgetOne T C).LaxBraided :=
  letI := ModelCat.monoidalCategory hT adj
  letI := ModelCat.symmetricCategory hT adj
  { ε := adj.unit.app (𝟙_ C)
    μ := fun k m => ub adj k m
    μ_natural_left := fun f m => by
      refine Eq.trans ?_ (ub_comp_tensorHom adj f (𝟙 m)).symm
      simp
    μ_natural_right := fun k f => by
      refine Eq.trans ?_ (ub_comp_tensorHom adj (𝟙 k) f).symm
      simp
    associativity := fun k m n => whiskerRight_ub_comp_ub_comp_tensorAssocHom hT adj k m n
    left_unitality := fun m => (whiskerRight_unit_comp_ub_comp_tensorLeftUnitor_hom hT adj m).symm
    right_unitality := fun m =>
      (whiskerLeft_unit_comp_ub_comp_tensorRightUnitorHom hT adj m).symm
    braided := fun k m => ub_comp_tensorBraid adj k m }

end Closed

section HomModel

variable [MonoidalClosed C] [HasLimitsOfShape (Discrete Fn) C] [HasEqualizers C]
  (hT : T.IsCommutativeIn C) {F : C ⥤ T.ModelCat C} (adj : F ⊣ forgetOne T C)
  [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)] [HasCoequalizers (T.ModelCat C)]

/-- The functor `- ⊗_T m` of `tensorRightFunctor` sends `h` to `h ⊗_T 𝟙 m`. -/
lemma tensorRightFunctor_map {k k' : T.ModelCat C} (h : k ⟶ k') (m : T.ModelCat C) :
    (tensorRightFunctor hT adj m).map h = tensorHom adj h (𝟙 m) :=
  tensor_hom_ext adj _ _ (by
    rw [ub_comp_tensorRightFunctor_map]
    simp)

/-- The functor `- ⊗_T m` of `tensorRightFunctor` is `m ⊗_T -`, up to the braiding. -/
noncomputable def tensorRightFunctorIso (m : T.ModelCat C) :
    letI := ModelCat.monoidalCategory hT adj
    tensorRightFunctor hT adj m ≅ tensorLeft m :=
  letI := ModelCat.monoidalCategory hT adj
  NatIso.ofComponents
    (fun n => ⟨tensorBraid adj n m, tensorBraid adj m n,
      tensorBraid_tensorBraid adj n m, tensorBraid_tensorBraid adj m n⟩)
    (fun h => by
      rw [tensorRightFunctor_map]
      exact tensorHom_comp_tensorBraid adj h (𝟙 m))

/-- **The closed structure:** `m ⊗_T -` is left adjoint to the hom-model functor `[m, -]_T`. -/
@[instance_reducible]
noncomputable def ModelCat.monoidalClosed :
    letI := ModelCat.monoidalCategory hT adj
    MonoidalClosed (T.ModelCat C) :=
  letI := ModelCat.monoidalCategory hT adj
  { closed := fun m =>
      { rightAdj := (homFunctor hT).obj (op m)
        adj := (tensorHomAdj hT adj m).ofNatIsoLeft (tensorRightFunctorIso hT adj m) } }

end HomModel

end MSLanguage

end UlmerBialgebras.Paper
