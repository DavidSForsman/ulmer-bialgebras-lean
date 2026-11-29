module

public import Companion.Foundations.CategoryTheory.UniversalAlgebra.Monoidal
public import Mathlib.CategoryTheory.Yoneda

/-!
# The free model functor preserves tensor products

Let `C` be a braided monoidal closed category whose monoidal structure is cartesian, `T` a theory
in the single-sorted language `single Fn arity` that is commutative in `C`, and `F ⊣ U` a free
model functor, with `U : Mod_C T ⥤ C` the forgetful functor (`MSLanguage.forgetOne`). For
objects `X Y : C`, the **comparison map** `F (X ⊗ Y) ⟶ F X ⊗_T F Y`
(`MSLanguage.freeTensorComparison`) is the model map whose adjoint is the composite of
`η_X ⊗ η_Y : X ⊗ Y ⟶ U (F X) ⊗ U (F Y)` with the universal bimorphism. It is the comparison
that doctrinal adjunction gives `F` from the lax structure of `U`, whose multiplication is the
universal bimorphism.

The comparison map is an isomorphism (`MSLanguage.isIso_freeTensorComparison`). Model maps out of
`F (X ⊗ Y)` are the maps `X ⊗ Y ⟶ U n`, and model maps out of `F X ⊗_T F Y` are the bimorphisms
`U (F X) ⊗ U (F Y) ⟶ U n`. A bimorphism is determined by its restriction along `η_X ⊗ η_Y`, and
every map `X ⊗ Y ⟶ U n` is such a restriction (`MSLanguage.freeBimorphismEquiv`). This is
parametrized freeness, twice:
* in the second variable, an `X`-parametrized homomorphism `X ⊗ U (F Y) ⟶ U n` is a model map
  `F Y ⟶ n^X` into the cotensor, so it is a map `Y ⟶ U (n^X)`, a map `X ⊗ Y ⟶ U n`
  (`MSLanguage.freeParamEquiv`);
* in the first variable, such a parametrized homomorphism is a map `X ⟶ U [F Y, n]_T` into the
  hom-model, so it is a model map `F X ⟶ [F Y, n]_T`, a bimorphism.

The unit of the tensor product of models is the free model `F (𝟙_ C)` itself, so the unit
comparison of `F` is an identity.

So for the symmetric monoidal structure on `Mod_C T` (`MSLanguage.ModelCat.monoidalCategory`,
`MSLanguage.ModelCat.symmetricCategory`), the oplax monoidal structure that doctrinal adjunction
gives `F` from the lax braided forgetful functor (`MSLanguage.ModelCat.forgetLaxBraided`) is strong:
`F` is a braided monoidal functor from the cartesian structure of `C`
(`MSLanguage.freeMonoidal`, `MSLanguage.freeBraided`).

## Main results

* `UlmerBialgebras.Paper.MSLanguage.freeParamEquiv`: parametrized homomorphisms out of a free model
  are the maps out of the generators.
* `UlmerBialgebras.Paper.MSLanguage.freeBimorphismEquiv`: bimorphisms out of two free models are
  the maps out of the generators, by restriction along `η_X ⊗ η_Y`.
* `UlmerBialgebras.Paper.MSLanguage.isIso_freeTensorComparison`: the comparison
  `F (X ⊗ Y) ⟶ F X ⊗_T F Y` is an isomorphism.
* `UlmerBialgebras.Paper.MSLanguage.freeMonoidal`: the free model functor is strong monoidal.
* `UlmerBialgebras.Paper.MSLanguage.freeBraided`: the free model functor is braided.

## References

* [G. M. Kelly, *Doctrinal adjunction*][kellyDoctrinalAdjunction1974]
* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v u s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace MSLanguage

variable {Fn : Type s} {arity : Fn → ℕ} {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  [CartesianMonoidalCategory C] {T : (single Fn arity).Theory}

section Param

variable [MonoidalClosed C] {F : C ⥤ T.ModelCat C} (adj : F ⊣ forgetOne T C)

/-- **Free models, parametrized:** the parametrized homomorphisms `X ⊗ U (F Y) ⟶ U n` are the
maps `X ⊗ Y ⟶ U n`, by restriction along `X ◁ η_Y`. -/
noncomputable def freeParamEquiv (X Y : C) (n : T.ModelCat C) :
    {φ : X ⊗ (F.obj Y).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ} ≃ (X ⊗ Y ⟶ n.Carrier ⟨⟩) :=
  (cotensorEquiv X _ n).symm.trans
    ((adj.homEquiv _ _).trans ((ihom.adjunction X).homEquiv Y (n.Carrier ⟨⟩)).symm)

/-- The map of a parametrized homomorphism `φ` is `X ◁ η_Y ≫ φ`, with `η` the unit of the free
model adjunction. -/
lemma freeParamEquiv_apply {X Y : C} {n : T.ModelCat C}
    (φ : {φ : X ⊗ (F.obj Y).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ}) :
    freeParamEquiv adj X Y n φ = X ◁ adj.unit.app Y ≫ φ.1 :=
  (uncurry_natural_left _ _).trans (X ◁ adj.unit.app Y ≫= uncurry_curry φ.1)

/-- Two parametrized homomorphisms `X ⊗ U (F Y) ⟶ U n` are equal when they agree after
`X ◁ η_Y`. -/
lemma freeParam_ext {X Y : C} {n : T.ModelCat C}
    {φ φ' : X ⊗ (F.obj Y).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩} (hφ : IsParamHom φ) (hφ' : IsParamHom φ')
    (h : X ◁ adj.unit.app Y ≫ φ = X ◁ adj.unit.app Y ≫ φ') : φ = φ' :=
  Subtype.ext_iff.1 ((freeParamEquiv adj X Y n).injective (a₁ := ⟨φ, hφ⟩) (a₂ := ⟨φ', hφ'⟩) (by
    rw [freeParamEquiv_apply, freeParamEquiv_apply, h]))

end Param

section Comparison

variable {F : C ⥤ T.ModelCat C} (adj : F ⊣ forgetOne T C)
  [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)]
  [HasCoequalizers (T.ModelCat C)]

/-- **The comparison map** `F (X ⊗ Y) ⟶ F X ⊗_T F Y`: the model map whose adjoint is
`(η_X ⊗ η_Y) ≫ ub (F X) (F Y)`. Doctrinal adjunction gives it to `F` from the lax structure of
`U`, whose multiplication is the universal bimorphism. -/
noncomputable def freeTensorComparison (X Y : C) :
    F.obj (X ⊗ Y) ⟶ tensorObj adj (F.obj X) (F.obj Y) :=
  (adj.homEquiv _ _).symm ((adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ ub adj (F.obj X) (F.obj Y))

/-- The adjoint of the comparison followed by a model map `g : F X ⊗_T F Y ⟶ n` is the
restriction of the bimorphism of `g` along `η_X ⊗ η_Y`. -/
lemma homEquiv_freeTensorComparison_comp {X Y : C} {n : T.ModelCat C}
    (g : tensorObj adj (F.obj X) (F.obj Y) ⟶ n) :
    adj.homEquiv _ _ (freeTensorComparison adj X Y ≫ g) =
      (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ ub adj (F.obj X) (F.obj Y) ≫ g.toFun ⟨⟩ := by
  rw [Adjunction.homEquiv_naturality_right, freeTensorComparison, Equiv.apply_symm_apply,
    Category.assoc]

variable [BraidedCategory C] in
/-- The comparison commutes with the braidings: `F β ≫ δ = δ ≫ β`, after the adjunction by
`ub_comp_tensorBraid` and the naturality of the braiding of `C`. -/
lemma freeTensorComparison_braiding (X Y : C) :
    F.map (β_ X Y).hom ≫ freeTensorComparison adj Y X =
      freeTensorComparison adj X Y ≫ tensorBraid adj (F.obj X) (F.obj Y) := by
  refine (adj.homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_naturality_left, homEquiv_freeTensorComparison_comp, ub_comp_tensorBraid,
    freeTensorComparison, Equiv.apply_symm_apply]
  simp only [Functor.comp_obj, forgetOne_obj, Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_assoc]

end Comparison

section Bimorphism

variable [BraidedCategory C] [MonoidalClosed C] [HasLimitsOfShape (Discrete Fn) C]
  [HasEqualizers C] (hT : T.IsCommutativeIn C) {F : C ⥤ T.ModelCat C}
  (adj : F ⊣ forgetOne T C)

/-- **Bimorphisms out of free models:** the bimorphisms `U (F X) ⊗ U (F Y) ⟶ U n` are the maps
`X ⊗ Y ⟶ U n`, by restriction along `η_X ⊗ η_Y` (`freeBimorphismEquiv_apply`). A bimorphism is a
model map `F X ⟶ [F Y, n]_T`, so a map `X ⟶ U [F Y, n]_T`, so a parametrized homomorphism
`X ⊗ U (F Y) ⟶ U n`, so a map `X ⊗ Y ⟶ U n`. -/
noncomputable def freeBimorphismEquiv (X Y : C) (n : T.ModelCat C) :
    {β : (F.obj X).Carrier ⟨⟩ ⊗ (F.obj Y).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ //
        IsBimorphism (k := F.obj X) (m := F.obj Y) β} ≃ (X ⊗ Y ⟶ n.Carrier ⟨⟩) :=
  (homModelBimorphismEquiv hT (F.obj X) (F.obj Y) n).symm.trans
    ((adj.homEquiv _ _).trans ((homModelEquiv hT X (F.obj Y) n).trans (freeParamEquiv adj X Y n)))

/-- The map of a bimorphism `β` out of `F X` and `F Y` is its restriction `(η_X ⊗ η_Y) ≫ β`. -/
lemma freeBimorphismEquiv_apply {X Y : C} {n : T.ModelCat C}
    (β : {β : (F.obj X).Carrier ⟨⟩ ⊗ (F.obj Y).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ //
        IsBimorphism (k := F.obj X) (m := F.obj Y) β}) :
    freeBimorphismEquiv hT adj X Y n β = (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ β.1 := by
  set G := (homModelBimorphismEquiv hT (F.obj X) (F.obj Y) n).symm β
  have hβ : (homModelEquiv hT ((F ⋙ forgetOne T C).obj X) (F.obj Y) n
      ((forgetOne T C).map G)).1 = β.1 := by
    rw [← Equiv.apply_symm_apply (homModelBimorphismEquiv hT (F.obj X) (F.obj Y) n) β,
      homModelBimorphismEquiv_apply_coe]
    rfl
  simp only [freeBimorphismEquiv, Equiv.trans_apply, freeParamEquiv_apply]
  rw [Adjunction.homEquiv_unit, homModelEquiv_comp, hβ, tensorHom_def'_assoc]
  rfl

include hT in
/-- Two bimorphisms out of `F X` and `F Y` are equal when they agree after `η_X ⊗ η_Y`. -/
lemma freeBimorphism_ext {X Y : C} {n : T.ModelCat C}
    {β β' : (F.obj X).Carrier ⟨⟩ ⊗ (F.obj Y).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩}
    (hβ : IsBimorphism (k := F.obj X) (m := F.obj Y) β)
    (hβ' : IsBimorphism (k := F.obj X) (m := F.obj Y) β')
    (h : (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ β = (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ β') :
    β = β' :=
  Subtype.ext_iff.1 ((freeBimorphismEquiv hT adj X Y n).injective (a₁ := ⟨β, hβ⟩)
    (a₂ := ⟨β', hβ'⟩) (by rw [freeBimorphismEquiv_apply, freeBimorphismEquiv_apply, h]))

variable [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)]
  [HasCoequalizers (T.ModelCat C)]

include hT in
/-- **The free model functor preserves tensor products:** the comparison
`F (X ⊗ Y) ⟶ F X ⊗_T F Y` is an isomorphism. Precomposition with it is, up to the adjunction and
the universal property of the tensor product, the restriction of bimorphisms along `η_X ⊗ η_Y`,
a bijection by `freeBimorphismEquiv`. -/
theorem isIso_freeTensorComparison (X Y : C) : IsIso (freeTensorComparison adj X Y) := by
  refine (isIso_iff_coyoneda_map_bijective _).2 fun n => ?_
  have h : (fun g => freeTensorComparison adj X Y ≫ g) =
      (adj.homEquiv _ _).symm ∘ freeBimorphismEquiv hT adj X Y n ∘
        tensorHomEquiv adj (F.obj X) (F.obj Y) n := by
    funext g
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply,
      homEquiv_freeTensorComparison_comp, freeBimorphismEquiv_apply, tensorHomEquiv_apply_coe]
  rw [h]
  exact (adj.homEquiv _ _).symm.bijective.comp
    ((freeBimorphismEquiv hT adj X Y n).bijective.comp
      (tensorHomEquiv adj (F.obj X) (F.obj Y) n).bijective)

end Bimorphism

section Monoidal

variable [BraidedCategory C] [MonoidalClosed C] (hT : T.IsCommutativeIn C)
  {F : C ⥤ T.ModelCat C} (adj : F ⊣ forgetOne T C)
  [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)] [HasCoequalizers (T.ModelCat C)]

/-- **Doctrinal adjunction:** the oplax monoidal structure of the free model functor, from the lax
monoidal structure of the forgetful functor (`ModelCat.forgetLaxBraided`). Its comparison maps are
`freeTensorComparison` and the identity of `F (𝟙_ C)`. -/
@[instance_reducible]
noncomputable def freeOplaxMonoidal :
    letI := ModelCat.monoidalCategory hT adj
    F.OplaxMonoidal :=
  letI := ModelCat.monoidalCategory hT adj
  letI := ModelCat.symmetricCategory hT adj
  letI := ModelCat.forgetLaxBraided hT adj
  adj.leftAdjointOplaxMonoidal

/-- The tensor comparison of `freeOplaxMonoidal` is `freeTensorComparison`. -/
lemma freeOplaxMonoidal_δ (X Y : C) :
    letI := ModelCat.monoidalCategory hT adj
    letI := freeOplaxMonoidal hT adj
    Functor.OplaxMonoidal.δ F X Y = freeTensorComparison adj X Y :=
  rfl

/-- The unit comparison of `freeOplaxMonoidal` is the identity of `F (𝟙_ C)`, the unit of
`Mod_C T`. -/
lemma freeOplaxMonoidal_η :
    letI := ModelCat.monoidalCategory hT adj
    letI := freeOplaxMonoidal hT adj
    Functor.OplaxMonoidal.η F = 𝟙 (F.obj (𝟙_ C)) :=
  (adj.homEquiv _ _).symm_apply_eq.2 (adj.homEquiv_id _).symm

variable [HasLimitsOfShape (Discrete Fn) C] [HasEqualizers C]

/-- **The free model functor is strong monoidal**, from the cartesian structure of `C` to the
tensor product of models: the comparison maps of `freeOplaxMonoidal` are isomorphisms. -/
@[instance_reducible]
noncomputable def freeMonoidal :
    letI := ModelCat.monoidalCategory hT adj
    F.Monoidal :=
  letI := ModelCat.monoidalCategory hT adj
  letI := freeOplaxMonoidal hT adj
  haveI : IsIso (Functor.OplaxMonoidal.η F) := by
    rw [freeOplaxMonoidal_η]
    infer_instance
  haveI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ F X Y) := fun X Y => by
    rw [freeOplaxMonoidal_δ]
    exact isIso_freeTensorComparison hT adj X Y
  Functor.Monoidal.ofOplaxMonoidal F

/-- The tensor comparison of `freeMonoidal`, in the oplax direction, is `freeTensorComparison`. -/
lemma freeMonoidal_δ (X Y : C) :
    letI := ModelCat.monoidalCategory hT adj
    letI := freeMonoidal hT adj
    Functor.OplaxMonoidal.δ F X Y = freeTensorComparison adj X Y :=
  rfl

/-- **The free model functor is braided:** `freeMonoidal` preserves the braidings, the symmetry of
`C` and the braiding `tensorBraid` of `Mod_C T`. -/
@[instance_reducible]
noncomputable def freeBraided :
    letI := ModelCat.monoidalCategory hT adj
    letI := ModelCat.symmetricCategory hT adj
    F.Braided :=
  letI := ModelCat.monoidalCategory hT adj
  letI := ModelCat.symmetricCategory hT adj
  letI := freeMonoidal hT adj
  { braided := fun X Y => by
      rw [← cancel_mono (Functor.OplaxMonoidal.δ F Y X), Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ, Category.comp_id, freeMonoidal_δ, freeTensorComparison_braiding,
        ← freeMonoidal_δ hT adj, Functor.Monoidal.μ_δ_assoc]
      rfl }

end Monoidal

end MSLanguage

end UlmerBialgebras.Paper
