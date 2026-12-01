module

public import Foundations.CategoryTheory.UniversalAlgebra.HomModel
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Tensor products of models of a single-sorted theory

Let `C` be a braided cartesian monoidal category with finite products, `T` a theory in the
single-sorted language `single Fn arity`, `U : Mod_C T ⥤ C` the forgetful functor
(`MSLanguage.forgetOne`) and `F ⊣ U` a free functor. If `Mod_C T` has coproducts indexed by
`Fn ⊕ Fn` and coequalizers, the **tensor product** `k ⊗_T m` (`MSLanguage.tensorObj`) is the
quotient of the free model `F (U k ⊗ U m)` by the relations that make the generators bilinear:
for each operation `f`, the two maps `F ((∏ U k) ⊗ U m) ⟶ F (U k ⊗ U m)` given by applying `f`
before or after the generators, and the same in the second variable. The composite
`U k ⊗ U m ⟶ U (F (U k ⊗ U m)) ⟶ U (k ⊗_T m)` is the **universal bimorphism**
(`MSLanguage.ub`): model maps `k ⊗_T m ⟶ n` are the bimorphisms `U k ⊗ U m ⟶ U n`
(`MSLanguage.tensorHomEquiv`).

If `C` is moreover closed, has products indexed by `Fn` and equalizers, and `T` is commutative
in `C`, then `- ⊗_T m` is left adjoint to the hom-model functor `[m, -]_T`
(`MSLanguage.tensorHomAdj`). Through the cotensors `n^X`, the universal property holds with a
parameter `X : C` (`MSLanguage.tensorParamEquiv`, `MSLanguage.tensorParam_ext`), and so does
the universal property of the free model `F (𝟙_ C)` on its generator
(`MSLanguage.unitParamEquiv`, `MSLanguage.unitParam_ext`).

## Main results

* `UlmerBialgebras.Paper.MSLanguage.forgetOne`: the forgetful functor `Mod_C T ⥤ C`.
* `UlmerBialgebras.Paper.MSLanguage.tensorObj`, `UlmerBialgebras.Paper.MSLanguage.ub`: the
  tensor product and the universal bimorphism.
* `UlmerBialgebras.Paper.MSLanguage.tensorHomEquiv`: `(k ⊗_T m ⟶ n) ≃ {β // IsBimorphism β}`.
* `UlmerBialgebras.Paper.MSLanguage.tensorHomAdj`: `(- ⊗_T m) ⊣ [m, -]_T`.
* `UlmerBialgebras.Paper.MSLanguage.tensorParamEquiv`,
  `UlmerBialgebras.Paper.MSLanguage.tensorParam_ext`: the parametrized universal property.
* `UlmerBialgebras.Paper.MSLanguage.unitParamEquiv`,
  `UlmerBialgebras.Paper.MSLanguage.unitParam_ext`: the parametrized universal property of the
  free model on `𝟙_ C`.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v u s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace MSLanguage

variable {Fn : Type s} {arity : Fn → ℕ} {C : Type u} [Category.{v} C] [HasFiniteProducts C]

/-- The **forgetful functor** `Mod_C T ⥤ C` of a single-sorted theory: `m ↦ U m = m.Carrier ⟨⟩`,
`h ↦ h.toFun ⟨⟩`. -/
noncomputable abbrev forgetOne (T : (single Fn arity).Theory) (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] : T.ModelCat C ⥤ C where
  obj m := m.Carrier ⟨⟩
  map h := h.toFun ⟨⟩

variable {T : (single Fn arity).Theory}

/-- The forgetful functor sends a model `m` to `m.Carrier ⟨⟩`. -/
@[simp]
lemma forgetOne_obj (m : T.ModelCat C) : (forgetOne T C).obj m = m.Carrier ⟨⟩ := rfl

/-- The forgetful functor sends a model map `h` to `h.toFun ⟨⟩`. -/
@[simp]
lemma forgetOne_map {m n : T.ModelCat C} (h : m ⟶ n) : (forgetOne T C).map h = h.toFun ⟨⟩ := rfl

/-- A tuple followed by an operation `f` and a model map `g` is the tuple of the composites with
`g` followed by `f`. -/
lemma lift_funMap_comp_toFun {Y : C} {n p : T.ModelCat C} (f : Fn)
    (a : Fin (arity f) → (Y ⟶ n.Carrier ⟨⟩)) (g : n ⟶ p) :
    (Pi.lift a ≫ funMap (L := single Fn arity) f) ≫ g.toFun ⟨⟩ =
      Pi.lift (fun i => a i ≫ g.toFun ⟨⟩) ≫ funMap (L := single Fn arity) f := by
  have hg := g.map_fun' f
  dsimp at hg
  rw [Category.assoc, hg, ← Category.assoc]
  congr 1
  ext i
  simp

variable [CartesianMonoidalCategory C]

section Construction

variable {F : C ⥤ T.ModelCat C} (adj : F ⊣ forgetOne T C)

variable (k m : T.ModelCat C)

/-- The sources of the bilinearity relations: `(∏ U k) ⊗ U m` for the operation `f` in the first
variable (`Sum.inl f`), `U k ⊗ ∏ U m` for `f` in the second variable (`Sum.inr f`). -/
noncomputable def relSrc : Fn ⊕ Fn → C
  | .inl f => (∏ᶜ fun _ : Fin (arity f) => k.Carrier ⟨⟩) ⊗ m.Carrier ⟨⟩
  | .inr f => k.Carrier ⟨⟩ ⊗ ∏ᶜ fun _ : Fin (arity f) => m.Carrier ⟨⟩

variable (F) in
/-- The first maps of the bilinearity relations, applying the operation `f` before the
generators: `F (f ▷ U m)` and `F (U k ◁ f)`. -/
noncomputable def relFst : ∀ j, F.obj (relSrc k m j) ⟶ F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩)
  | .inl f => F.map (funMap (L := single Fn arity) f ▷ m.Carrier ⟨⟩)
  | .inr f => F.map (k.Carrier ⟨⟩ ◁ funMap (L := single Fn arity) f)

/-- The second maps of the bilinearity relations, applying the operation `f` after the
generators: the maps adjoint to `⟨πᵢ ▷ U m ≫ η⟩ᵢ ≫ f` and `⟨U k ◁ πᵢ ≫ η⟩ᵢ ≫ f`. -/
noncomputable def relSnd : ∀ j, F.obj (relSrc k m j) ⟶ F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩)
  | .inl f => (adj.homEquiv _ _).symm (Pi.lift (fun i =>
      Pi.π (fun _ : Fin (arity f) => k.Carrier ⟨⟩) i ▷ m.Carrier ⟨⟩ ≫ adj.unit.app _) ≫
        funMap (L := single Fn arity) f)
  | .inr f => (adj.homEquiv _ _).symm (Pi.lift (fun i =>
      k.Carrier ⟨⟩ ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ adj.unit.app _) ≫
        funMap (L := single Fn arity) f)

variable {k m} in
/-- A map `g : F (U k ⊗ U m) ⟶ n` coequalizes the bilinearity relation of `f` in the first
variable exactly when its adjoint `b` satisfies `f ▷ U m ≫ b = ⟨πᵢ ▷ U m ≫ b⟩ᵢ ≫ f`. -/
lemma relFst_inl_comp_eq_iff {n : T.ModelCat C} (g : F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n)
    (f : Fn) :
    F.map (funMap (L := single Fn arity) f ▷ m.Carrier ⟨⟩) ≫ g =
        (adj.homEquiv _ _).symm (Pi.lift (fun i =>
          Pi.π (fun _ : Fin (arity f) => k.Carrier ⟨⟩) i ▷ m.Carrier ⟨⟩ ≫ adj.unit.app _) ≫
            funMap (L := single Fn arity) f) ≫ g ↔
      funMap (L := single Fn arity) f ▷ m.Carrier ⟨⟩ ≫ adj.homEquiv _ _ g =
        Pi.lift (fun i => Pi.π (fun _ : Fin (arity f) => k.Carrier ⟨⟩) i ▷ m.Carrier ⟨⟩ ≫
          adj.homEquiv _ _ g) ≫ funMap (L := single Fn arity) f := by
  rw [← (adj.homEquiv _ _).injective.eq_iff, adj.homEquiv_naturality_left,
    adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  refine Eq.congr_right ((lift_funMap_comp_toFun f _ g).trans ?_)
  congr 2
  funext i
  rw [adj.homEquiv_unit]
  exact Category.assoc _ _ _

variable {k m} in
/-- A map `g : F (U k ⊗ U m) ⟶ n` coequalizes the bilinearity relation of `f` in the second
variable exactly when its adjoint `b` satisfies `U k ◁ f ≫ b = ⟨U k ◁ πᵢ ≫ b⟩ᵢ ≫ f`. -/
lemma relFst_inr_comp_eq_iff {n : T.ModelCat C} (g : F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n)
    (f : Fn) :
    F.map (k.Carrier ⟨⟩ ◁ funMap (L := single Fn arity) f) ≫ g =
        (adj.homEquiv _ _).symm (Pi.lift (fun i =>
          k.Carrier ⟨⟩ ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ adj.unit.app _) ≫
            funMap (L := single Fn arity) f) ≫ g ↔
      k.Carrier ⟨⟩ ◁ funMap (L := single Fn arity) f ≫ adj.homEquiv _ _ g =
        Pi.lift (fun i => k.Carrier ⟨⟩ ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫
          adj.homEquiv _ _ g) ≫ funMap (L := single Fn arity) f := by
  rw [← (adj.homEquiv _ _).injective.eq_iff, adj.homEquiv_naturality_left,
    adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  refine Eq.congr_right ((lift_funMap_comp_toFun f _ g).trans ?_)
  congr 2
  funext i
  rw [adj.homEquiv_unit]
  exact Category.assoc _ _ _

variable [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)]

variable (F) in
/-- The first map `∐ⱼ F (relSrc j) ⟶ F (U k ⊗ U m)` of the bilinearity relations. -/
noncomputable def tensorFst :
    (∐ fun j => F.obj (relSrc k m j)) ⟶ F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) :=
  Sigma.desc (relFst F k m)

/-- The second map `∐ⱼ F (relSrc j) ⟶ F (U k ⊗ U m)` of the bilinearity relations. -/
noncomputable def tensorSnd :
    (∐ fun j => F.obj (relSrc k m j)) ⟶ F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) :=
  Sigma.desc (relSnd adj k m)

variable [HasCoequalizers (T.ModelCat C)]

/-- The **tensor product** `k ⊗_T m`: the coequalizer of the bilinearity relations
`tensorFst` and `tensorSnd`, a quotient of the free model `F (U k ⊗ U m)`. -/
noncomputable def tensorObj : T.ModelCat C :=
  coequalizer (tensorFst F k m) (tensorSnd adj k m)

/-- The quotient map `F (U k ⊗ U m) ⟶ k ⊗_T m`. -/
noncomputable def tensorπ : F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ tensorObj adj k m :=
  coequalizer.π _ _

/-- The quotient map coequalizes the bilinearity relations. -/
@[reassoc]
lemma tensorπ_condition :
    tensorFst F k m ≫ tensorπ adj k m = tensorSnd adj k m ≫ tensorπ adj k m :=
  coequalizer.condition _ _

variable {k m} in
/-- The map out of `k ⊗_T m` induced by a map `g` that coequalizes the bilinearity relations. -/
noncomputable def tensorDesc {n : T.ModelCat C} (g : F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n)
    (w : tensorFst F k m ≫ g = tensorSnd adj k m ≫ g) : tensorObj adj k m ⟶ n :=
  coequalizer.desc g w

variable {k m} in
/-- The quotient map followed by `tensorDesc g w` is `g`. -/
@[reassoc (attr := simp)]
lemma tensorπ_tensorDesc {n : T.ModelCat C} (g : F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n)
    (w : tensorFst F k m ≫ g = tensorSnd adj k m ≫ g) :
    tensorπ adj k m ≫ tensorDesc adj g w = g :=
  coequalizer.π_desc _ _

variable {k m} in
/-- Two model maps out of `k ⊗_T m` are equal when they agree after the quotient map. -/
lemma tensorπ_hom_ext {n : T.ModelCat C} {g g' : tensorObj adj k m ⟶ n}
    (h : tensorπ adj k m ≫ g = tensorπ adj k m ≫ g') : g = g' :=
  coequalizer.hom_ext h

/-- The **universal bimorphism** `U k ⊗ U m ⟶ U (k ⊗_T m)`: the unit of the adjunction followed
by the quotient map. -/
noncomputable def ub : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ (tensorObj adj k m).Carrier ⟨⟩ :=
  adj.unit.app _ ≫ (tensorπ adj k m).toFun ⟨⟩

variable {k m} in
/-- The universal bimorphism followed by a model map `g : k ⊗_T m ⟶ n` is the adjoint of
`tensorπ ≫ g`. -/
lemma ub_comp_toFun {n : T.ModelCat C} (g : tensorObj adj k m ⟶ n) :
    ub adj k m ≫ g.toFun ⟨⟩ = adj.homEquiv _ _ (tensorπ adj k m ≫ g) := by
  rw [adj.homEquiv_unit]
  exact Category.assoc _ _ _

variable [BraidedCategory C]

omit [HasCoequalizers (T.ModelCat C)] in
variable {k m} in
/-- A map `g : F (U k ⊗ U m) ⟶ n` coequalizes `tensorFst` and `tensorSnd` exactly when its
adjoint `U k ⊗ U m ⟶ U n` is a bimorphism. -/
lemma tensorFst_comp_eq_iff {n : T.ModelCat C} (g : F.obj (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n) :
    tensorFst F k m ≫ g = tensorSnd adj k m ≫ g ↔
      IsBimorphism (k := k) (m := m) (n := n) (adj.homEquiv _ _ g) := by
  rw [isBimorphism_iff]
  refine ⟨fun h => ?_, fun h => Sigma.hom_ext _ _ fun j => ?_⟩
  · have hj : ∀ j, relFst F k m j ≫ g = relSnd adj k m j ≫ g := fun j => by
      simpa [tensorFst, tensorSnd] using Sigma.ι _ j ≫= h
    exact ⟨fun f => (relFst_inl_comp_eq_iff adj g f).1 (hj (.inl f)),
      fun f => (relFst_inr_comp_eq_iff adj g f).1 (hj (.inr f))⟩
  · simp only [tensorFst, tensorSnd, Sigma.ι_comp_desc_assoc]
    cases j with
    | inl f => exact (relFst_inl_comp_eq_iff adj g f).2 (h.1 f)
    | inr f => exact (relFst_inr_comp_eq_iff adj g f).2 (h.2 f)

/-- **The universal property of the tensor product:** model maps `k ⊗_T m ⟶ n` are the
bimorphisms `U k ⊗ U m ⟶ U n`, by `g ↦ ub k m ≫ U g`. -/
noncomputable def tensorHomEquiv (n : T.ModelCat C) :
    (tensorObj adj k m ⟶ n) ≃
      {β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsBimorphism (k := k) (m := m) β} where
  toFun g := ⟨ub adj k m ≫ g.toFun ⟨⟩, by
    rw [ub_comp_toFun, ← tensorFst_comp_eq_iff, tensorπ_condition_assoc]⟩
  invFun β := tensorDesc adj ((adj.homEquiv _ _).symm β.1)
    ((tensorFst_comp_eq_iff adj _).2 (by simpa only [Equiv.apply_symm_apply] using β.2))
  left_inv g := tensorπ_hom_ext adj (by
    rw [tensorπ_tensorDesc, Equiv.symm_apply_eq, ← ub_comp_toFun])
  right_inv β := Subtype.ext ((ub_comp_toFun adj _).trans (by
    rw [tensorπ_tensorDesc, Equiv.apply_symm_apply]))

/-- The bimorphism of a model map `g : k ⊗_T m ⟶ n` is `ub k m ≫ U g`. -/
lemma tensorHomEquiv_apply_coe {n : T.ModelCat C} (g : tensorObj adj k m ⟶ n) :
    (tensorHomEquiv adj k m n g).1 = ub adj k m ≫ g.toFun ⟨⟩ := rfl

/-- The model map of a bimorphism `β`, after the universal bimorphism, is `β`. -/
lemma ub_comp_tensorHomEquiv_symm {n : T.ModelCat C}
    (β : {β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsBimorphism (k := k) (m := m) β}) :
    ub adj k m ≫ ((tensorHomEquiv adj k m n).symm β).toFun ⟨⟩ = β.1 := by
  rw [← tensorHomEquiv_apply_coe, Equiv.apply_symm_apply]

/-- The universal bimorphism `ub k m` is a bimorphism. -/
lemma isBimorphism_ub : IsBimorphism (k := k) (m := m) (ub adj k m) := by
  have h := (tensorHomEquiv adj k m _ (𝟙 _)).2
  rwa [tensorHomEquiv_apply_coe, ModelCat.id_toFun, Category.comp_id] at h

/-- Two model maps out of `k ⊗_T m` are equal when they agree after the universal
bimorphism. -/
lemma tensor_hom_ext {n : T.ModelCat C} {g g' : tensorObj adj k m ⟶ n}
    (h : ub adj k m ≫ g.toFun ⟨⟩ = ub adj k m ≫ g'.toFun ⟨⟩) : g = g' :=
  (tensorHomEquiv adj k m n).injective (Subtype.ext h)

end Construction

section Adjunction

variable [BraidedCategory C] [MonoidalClosed C] [HasLimitsOfShape (Discrete Fn) C]
  [HasEqualizers C] (hT : T.IsCommutativeIn C) {F : C ⥤ T.ModelCat C}
  (adj : F ⊣ forgetOne T C) [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)]
  [HasCoequalizers (T.ModelCat C)] (m : T.ModelCat C)

/-- Model maps `k ⊗_T m ⟶ n` are the model maps `k ⟶ [m, n]_T`: both are the bimorphisms
`U k ⊗ U m ⟶ U n`. -/
noncomputable def tensorHomModelEquiv (k n : T.ModelCat C) :
    (tensorObj adj k m ⟶ n) ≃ (k ⟶ homModel hT m n) :=
  (tensorHomEquiv adj k m n).trans (homModelBimorphismEquiv hT k m n).symm

/-- The bimorphism of `tensorHomModelEquiv g` is `ub k m ≫ U g`. -/
lemma homModelBimorphismEquiv_tensorHomModelEquiv {k n : T.ModelCat C}
    (g : tensorObj adj k m ⟶ n) :
    (homModelBimorphismEquiv hT k m n (tensorHomModelEquiv hT adj m k n g)).1 =
      ub adj k m ≫ g.toFun ⟨⟩ := by
  rw [tensorHomModelEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, tensorHomEquiv_apply_coe]

/-- The model map of `g : k ⟶ [m, n]_T`, after the universal bimorphism, is the bimorphism
of `g`. -/
lemma ub_comp_tensorHomModelEquiv_symm {k n : T.ModelCat C} (g : k ⟶ homModel hT m n) :
    ub adj k m ≫ ((tensorHomModelEquiv hT adj m k n).symm g).toFun ⟨⟩ =
      (homModelBimorphismEquiv hT k m n g).1 := by
  rw [← homModelBimorphismEquiv_tensorHomModelEquiv, Equiv.apply_symm_apply]

/-- **Naturality in `n`:** postcomposition with `b : n ⟶ n'` corresponds to postcomposition
with `homMap hT (𝟙 m) b`. -/
lemma tensorHomModelEquiv_comp {k n n' : T.ModelCat C} (g : tensorObj adj k m ⟶ n)
    (b : n ⟶ n') :
    tensorHomModelEquiv hT adj m k n' (g ≫ b) =
      tensorHomModelEquiv hT adj m k n g ≫ homMap hT (𝟙 m) b := by
  refine (homModelBimorphismEquiv hT k m n').injective (Subtype.ext ?_)
  rw [homModelBimorphismEquiv_comp_homMap, homModelBimorphismEquiv_tensorHomModelEquiv,
    homModelBimorphismEquiv_tensorHomModelEquiv, ModelCat.id_toFun, whiskerLeft_id,
    Category.id_comp, ModelCat.comp_toFun, Category.assoc]

/-- The functor `- ⊗_T m : Mod_C T ⥤ Mod_C T`, on maps by the universal property: the left
adjoint of `[m, -]_T` built from `tensorHomModelEquiv`. -/
noncomputable def tensorRightFunctor : T.ModelCat C ⥤ T.ModelCat C :=
  Adjunction.leftAdjointOfEquiv (G := (homFunctor hT).obj (op m))
    (fun k n => tensorHomModelEquiv hT adj m k n)
    (fun _ _ _ b g => tensorHomModelEquiv_comp hT adj m g b)

/-- The functor `- ⊗_T m` sends `k` to `k ⊗_T m`. -/
@[simp]
lemma tensorRightFunctor_obj (k : T.ModelCat C) :
    (tensorRightFunctor hT adj m).obj k = tensorObj adj k m := rfl

/-- The functor `- ⊗_T m` on a model map `h : k ⟶ k'` is determined by
`ub k m ≫ U (h ⊗_T m) = U h ▷ U m ≫ ub k' m`. -/
lemma ub_comp_tensorRightFunctor_map {k k' : T.ModelCat C} (h : k ⟶ k') :
    ub adj k m ≫ ((tensorRightFunctor hT adj m).map h).toFun ⟨⟩ =
      h.toFun ⟨⟩ ▷ m.Carrier ⟨⟩ ≫ ub adj k' m := by
  refine (ub_comp_tensorHomModelEquiv_symm hT adj m _).trans
    ((homModelBimorphismEquiv_comp hT h (tensorHomModelEquiv hT adj m k' _ (𝟙 _))).trans ?_)
  rw [homModelBimorphismEquiv_tensorHomModelEquiv,
    ModelCat.id_toFun, Category.comp_id]

/-- **The tensor-hom adjunction** `(- ⊗_T m) ⊣ [m, -]_T`, from `tensorHomModelEquiv`. -/
noncomputable def tensorHomAdj : tensorRightFunctor hT adj m ⊣ (homFunctor hT).obj (op m) :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- The hom-equivalence of the tensor-hom adjunction is `tensorHomModelEquiv`. -/
lemma tensorHomAdj_homEquiv (k n : T.ModelCat C) :
    (tensorHomAdj hT adj m).homEquiv k n = tensorHomModelEquiv hT adj m k n := by
  unfold tensorHomAdj Adjunction.adjunctionOfEquivLeft
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) k) n

end Adjunction

section Param

variable [MonoidalClosed C]

/-- A morphism `γ : Y ⊗ U m ⟶ (ihom X).obj (U n)` satisfies the parametrized homomorphism
condition at `f` for the cotensor `n^X` exactly when its uncurrying, reassociated, satisfies it
for `n` with parameter `X ⊗ Y`. -/
lemma whiskerLeft_funMap_comp_cotensor_iff {X Y : C} {m n : T.ModelCat C} (f : Fn)
    (γ : Y ⊗ m.Carrier ⟨⟩ ⟶ (ihom X).obj (n.Carrier ⟨⟩)) :
    Y ◁ funMap (L := single Fn arity) f ≫ γ =
        Pi.lift (fun i => Y ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ γ) ≫
          inv (piComparison (ihom X) fun _ : Fin (arity f) => n.Carrier ⟨⟩) ≫
            (ihom X).map (funMap (L := single Fn arity) f) ↔
      (X ⊗ Y) ◁ funMap (L := single Fn arity) f ≫ (α_ X Y _).hom ≫ uncurry γ =
        Pi.lift (fun i => (X ⊗ Y) ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫
          (α_ X Y _).hom ≫ uncurry γ) ≫ funMap (L := single Fn arity) f := by
  rw [← uncurry_injective.eq_iff, uncurry_natural_left, uncurry_comp_funMap_cotensor,
    associator_naturality_right_assoc]
  have hl : Pi.lift (fun i => (X ⊗ Y) ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫
      (α_ X Y _).hom ≫ uncurry γ) = (α_ X Y _).hom ≫ Pi.lift (fun i =>
        uncurry ((Pi.lift fun i => Y ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫ γ) ≫
          Pi.π _ i)) := by
    ext i
    simp [uncurry_natural_left]
  rw [hl, Category.assoc, Iso.cancel_iso_hom_left]

/-- A morphism `γ : Y ⊗ U m ⟶ U n^X` is a parametrized homomorphism into the cotensor exactly
when its uncurrying, reassociated to `(X ⊗ Y) ⊗ U m ⟶ U n`, is a parametrized homomorphism
with parameter `X ⊗ Y`. -/
lemma isParamHom_cotensor_iff {X Y : C} {m n : T.ModelCat C}
    (γ : Y ⊗ m.Carrier ⟨⟩ ⟶ (ihom X).obj (n.Carrier ⟨⟩)) :
    IsParamHom (m := m) (n := cotensor X n) γ ↔
      IsParamHom (m := m) (n := n) (X := X ⊗ Y) ((α_ X Y _).hom ≫ uncurry γ) :=
  forall_congr' fun f => whiskerLeft_funMap_comp_cotensor_iff f γ

section Unit

variable {F : C ⥤ T.ModelCat C} (adj : F ⊣ forgetOne T C)

/-- **The free model on `𝟙_ C`, parametrized:** the parametrized homomorphisms
`X ⊗ U (F (𝟙_ C)) ⟶ U n` are the maps `X ⟶ U n`, by restriction along the generator. -/
noncomputable def unitParamEquiv (X : C) (n : T.ModelCat C) :
    {φ : X ⊗ (F.obj (𝟙_ C)).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ} ≃ (X ⟶ n.Carrier ⟨⟩) :=
  (cotensorEquiv X _ n).symm.trans ((adj.homEquiv _ _).trans curryHomEquiv'.symm)

/-- The map of a parametrized homomorphism `φ` is `(ρ_ X).inv ≫ X ◁ η ≫ φ`, with `η` the
generator `adj.unit.app (𝟙_ C)`. -/
lemma unitParamEquiv_apply {X : C} {n : T.ModelCat C}
    (φ : {φ : X ⊗ (F.obj (𝟙_ C)).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ}) :
    unitParamEquiv adj X n φ = (ρ_ X).inv ≫ X ◁ adj.unit.app (𝟙_ C) ≫ φ.1 :=
  (ρ_ X).inv ≫= ((uncurry_natural_left _ _).trans (X ◁ adj.unit.app _ ≫= uncurry_curry φ.1))

/-- The parametrized homomorphism of `g : X ⟶ U n`, restricted along the generator, is
`(ρ_ X).hom ≫ g`. -/
lemma whiskerLeft_unit_comp_unitParamEquiv_symm {X : C} {n : T.ModelCat C}
    (g : X ⟶ n.Carrier ⟨⟩) :
    X ◁ adj.unit.app (𝟙_ C) ≫ ((unitParamEquiv adj X n).symm g).1 = (ρ_ X).hom ≫ g := by
  rw [← Iso.inv_comp_eq, ← unitParamEquiv_apply, Equiv.apply_symm_apply]

/-- Two parametrized homomorphisms `X ⊗ U (F (𝟙_ C)) ⟶ U n` are equal when they agree after
`X ◁ η`, with `η` the generator `adj.unit.app (𝟙_ C)`. -/
lemma unitParam_ext {X : C} {n : T.ModelCat C} {φ φ' : X ⊗ (F.obj (𝟙_ C)).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩}
    (hφ : IsParamHom φ) (hφ' : IsParamHom φ')
    (h : X ◁ adj.unit.app (𝟙_ C) ≫ φ = X ◁ adj.unit.app (𝟙_ C) ≫ φ') : φ = φ' :=
  Subtype.ext_iff.1 ((unitParamEquiv adj X n).injective (a₁ := ⟨φ, hφ⟩) (a₂ := ⟨φ', hφ'⟩) (by
    rw [unitParamEquiv_apply, unitParamEquiv_apply, h]))

end Unit

variable [BraidedCategory C]

/-- A morphism `ψ : X ⊗ (U k ⊗ U m) ⟶ U n` is a **parametrized bimorphism**, with parameter `X`:
after reassociation it is a parametrized homomorphism in `U m` with parameter `X ⊗ U k`, and,
after the braiding of `U m` and `U k`, in `U k` with parameter `X ⊗ U m`. -/
def IsParamBimorphism {X : C} {k m n : T.ModelCat C}
    (ψ : X ⊗ (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n.Carrier ⟨⟩) : Prop :=
  IsParamHom (m := m) (X := X ⊗ k.Carrier ⟨⟩) ((α_ X (k.Carrier ⟨⟩) (m.Carrier ⟨⟩)).hom ≫ ψ) ∧
    IsParamHom (m := k) (X := X ⊗ m.Carrier ⟨⟩)
      ((α_ X (m.Carrier ⟨⟩) (k.Carrier ⟨⟩)).hom ≫ X ◁ (β_ (m.Carrier ⟨⟩) (k.Carrier ⟨⟩)).hom ≫ ψ)

/-- A morphism `β : U k ⊗ U m ⟶ U n^X` is a bimorphism into the cotensor exactly when its
uncurrying `X ⊗ (U k ⊗ U m) ⟶ U n` is a parametrized bimorphism. -/
lemma isBimorphism_cotensor_iff {X : C} {k m n : T.ModelCat C}
    (β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ (ihom X).obj (n.Carrier ⟨⟩)) :
    IsBimorphism (k := k) (m := m) (n := cotensor X n) β ↔
      IsParamBimorphism (k := k) (m := m) (n := n) (uncurry β) :=
  and_congr (isParamHom_cotensor_iff β)
    ((isParamHom_cotensor_iff ((β_ _ _).hom ≫ β)).trans (by rw [uncurry_natural_left]))

/-- **Uncurrying:** bimorphisms `U k ⊗ U m ⟶ U n^X` are the parametrized bimorphisms
`X ⊗ (U k ⊗ U m) ⟶ U n`. -/
noncomputable def bimorphismCotensorEquiv (X : C) (k m n : T.ModelCat C) :
    {β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ (cotensor X n).Carrier ⟨⟩ //
        IsBimorphism (k := k) (m := m) β} ≃
      {ψ : X ⊗ (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n.Carrier ⟨⟩ // IsParamBimorphism ψ} where
  toFun β := ⟨uncurry β.1, (isBimorphism_cotensor_iff β.1).1 β.2⟩
  invFun ψ := ⟨curry ψ.1, (isBimorphism_cotensor_iff _).2 (by
    rw [uncurry_curry]
    exact ψ.2)⟩
  left_inv β := Subtype.ext (curry_uncurry _)
  right_inv ψ := Subtype.ext (uncurry_curry _)

variable {F : C ⥤ T.ModelCat C} (adj : F ⊣ forgetOne T C)
  [HasColimitsOfShape (Discrete (Fn ⊕ Fn)) (T.ModelCat C)] [HasCoequalizers (T.ModelCat C)]

/-- **The tensor product, parametrized:** the parametrized homomorphisms
`X ⊗ U (k ⊗_T m) ⟶ U n` are the parametrized bimorphisms `X ⊗ (U k ⊗ U m) ⟶ U n`, by
restriction along `X ◁ ub k m`. -/
noncomputable def tensorParamEquiv (X : C) (k m n : T.ModelCat C) :
    {φ : X ⊗ (tensorObj adj k m).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ} ≃
      {ψ : X ⊗ (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n.Carrier ⟨⟩ // IsParamBimorphism ψ} :=
  (cotensorEquiv X _ n).symm.trans
    ((tensorHomEquiv adj k m (cotensor X n)).trans (bimorphismCotensorEquiv X k m n))

/-- The parametrized bimorphism of `φ` is `X ◁ ub k m ≫ φ`. -/
lemma tensorParamEquiv_apply_coe {X : C} {k m n : T.ModelCat C}
    (φ : {φ : X ⊗ (tensorObj adj k m).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ}) :
    (tensorParamEquiv adj X k m n φ).1 = X ◁ ub adj k m ≫ φ.1 :=
  (uncurry_natural_left _ _).trans (X ◁ ub adj k m ≫= uncurry_curry φ.1)

/-- **Existence:** the parametrized homomorphism of a parametrized bimorphism `ψ`, restricted
along `X ◁ ub k m`, is `ψ`. -/
lemma whiskerLeft_ub_comp_tensorParamEquiv_symm {X : C} {k m n : T.ModelCat C}
    (ψ : {ψ : X ⊗ (k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩) ⟶ n.Carrier ⟨⟩ // IsParamBimorphism ψ}) :
    X ◁ ub adj k m ≫ ((tensorParamEquiv adj X k m n).symm ψ).1 = ψ.1 := by
  rw [← tensorParamEquiv_apply_coe, Equiv.apply_symm_apply]

/-- **Uniqueness:** two parametrized homomorphisms `X ⊗ U (k ⊗_T m) ⟶ U n` are equal when they
agree after `X ◁ ub k m`. -/
lemma tensorParam_ext {X : C} {k m n : T.ModelCat C}
    {φ φ' : X ⊗ (tensorObj adj k m).Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩} (hφ : IsParamHom φ)
    (hφ' : IsParamHom φ') (h : X ◁ ub adj k m ≫ φ = X ◁ ub adj k m ≫ φ') : φ = φ' :=
  Subtype.ext_iff.1 ((tensorParamEquiv adj X k m n).injective (a₁ := ⟨φ, hφ⟩) (a₂ := ⟨φ', hφ'⟩)
    (Subtype.ext (by rw [tensorParamEquiv_apply_coe, tensorParamEquiv_apply_coe, h])))

end Param

end MSLanguage

end UlmerBialgebras.Paper
