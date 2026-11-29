module

public import Foundations.CategoryTheory.UniversalAlgebra.Cotensor
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Hom-models of a commutative single-sorted theory

Let `C` be a braided cartesian monoidal closed category with finite products, products indexed
by `Fn` and equalizers, and `T` a theory in the single-sorted language `single Fn arity`. For
models `m` and `n` of `T`, the object `[m, n]_T` of homomorphisms (`MSLanguage.homObj`) is the
equalizer of the two maps `(ihom (U m)).obj (U n) ⟶ ∏_f (ihom (∏ U m)).obj (U n)` given by the
two sides of the homomorphism condition. Maps `X ⟶ [m, n]_T` are the morphisms
`U m ⊗ X ⟶ U n` that are homomorphisms in the first variable (`MSLanguage.homObjEquivLeft`), or,
after the braiding, the parametrized homomorphisms `X ⊗ U m ⟶ U n`
(`MSLanguage.homModelEquiv`).

If `T` is commutative in `C`, an operation applied to parametrized homomorphisms is one, so
`[m, n]_T` carries the pointwise structure, a sub-structure of the cotensor `n^{U m}`
(`MSLanguage.homModelι`), and is a model (`MSLanguage.homModel`). Model maps `k ⟶ [m, n]_T` are
the bimorphisms `U k ⊗ U m ⟶ U n`, and so are the model maps `m ⟶ [k, n]_T`
(`MSLanguage.homModelBimorphismEquiv`, `MSLanguage.bimorphismHomModelEquiv`). The hom-models
form a bifunctor `(Mod_C T)ᵒᵖ ⥤ Mod_C T ⥤ Mod_C T` lifting the internal hom of `C`
(`MSLanguage.homFunctor`, `MSLanguage.homMapObj_comp_homι`).

## Main results

* `UlmerBialgebras.Paper.MSLanguage.homObj`, `UlmerBialgebras.Paper.MSLanguage.homModel`: the
  object and the model `[m, n]_T`.
* `UlmerBialgebras.Paper.MSLanguage.homModelEquiv`: `(X ⟶ U [m, n]_T) ≃ {φ // IsParamHom φ}`,
  natural in `X` (`UlmerBialgebras.Paper.MSLanguage.homModelEquiv_comp`).
* `UlmerBialgebras.Paper.MSLanguage.Theory.Model.of_hom_mono`: a structure with a monomorphic
  homomorphism into a model is a model.
* `UlmerBialgebras.Paper.MSLanguage.homFunctor`: the bifunctor of hom-models.
* `UlmerBialgebras.Paper.MSLanguage.homModelBimorphismEquiv`,
  `UlmerBialgebras.Paper.MSLanguage.bimorphismHomModelEquiv`:
  `(k ⟶ [m, n]_T) ≃ {β // IsBimorphism β} ≃ (m ⟶ [k, n]_T)`, with their naturality.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v u u₄ u₅ s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace MSLanguage

section General

variable {L : MSLanguage.{u₄, u₅}} {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {M N : L.Sorts → C} [L.Structure M] [L.Structure N]

/-- A homomorphism `h : M ⟶ N` of `L`-structures commutes with the realization of terms:
`t.realize M ≫ h = ∏ h ≫ t.realize N`. -/
theorem Term.realize_comp_toFun (h : L.Hom M N) {k : ℕ} {Γ : Fin k → L.Sorts} :
    ∀ {s : L.Sorts} (t : L.Term Γ s),
      t.realize M ≫ h.toFun s = Limits.Pi.map (fun i => h.toFun (Γ i)) ≫ t.realize N
  | _, .var i => by rw [Term.realize_var, Term.realize_var, Pi.map_π]
  | _, .func f ts => by
    rw [Term.realize_func, Term.realize_func, Category.assoc, h.map_fun', ← Category.assoc,
      ← Category.assoc]
    congr 1
    refine Pi.hom_ext _ _ fun i => ?_
    simp [Term.realize_comp_toFun h (ts i)]

/-- An `L`-structure with a homomorphism into a model of `T` whose components are monomorphisms
is a model of `T`. -/
theorem Theory.Model.of_hom_mono {T : L.Theory} (h : L.Hom M N) (hmono : ∀ s, Mono (h.toFun s))
    [N ⊨ T] : M ⊨ T :=
  ⟨fun φ hφ => by
    rw [Equation.realize_iff, ← cancel_mono (h.toFun φ.sort), Term.realize_comp_toFun,
      Term.realize_comp_toFun, (Theory.Model.realize_of_mem φ hφ : φ.Realize N)]⟩

end General

variable {Fn : Type s} {arity : Fn → ℕ} {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  [CartesianMonoidalCategory C] {T : (single Fn arity).Theory}

section Left

/-- A morphism `ψ : U m ⊗ X ⟶ U n` is a **homomorphism in its first variable**:
`f ▷ X ≫ ψ = ⟨πᵢ ▷ X ≫ ψ⟩ᵢ ≫ f` for every operation `f`. -/
def IsParamHomLeft {m n : T.ModelCat C} {X : C} (ψ : m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩) : Prop :=
  ∀ f : Fn, funMap (L := single Fn arity) f ▷ X ≫ ψ =
    Pi.lift (fun i => Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ▷ X ≫ ψ) ≫
      funMap (L := single Fn arity) f

variable [BraidedCategory C] {m n p : T.ModelCat C}

/-- `ψ : U m ⊗ X ⟶ U n` is a homomorphism in its first variable exactly when
`(β_ X (U m)).hom ≫ ψ` is a parametrized homomorphism. -/
lemma isParamHomLeft_iff {X : C} (ψ : m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩) :
    IsParamHomLeft ψ ↔ IsParamHom ((β_ X (m.Carrier ⟨⟩)).hom ≫ ψ) := by
  refine forall_congr' fun f => ?_
  have hl : Pi.lift (fun i => X ◁ Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ≫
      (β_ X _).hom ≫ ψ) = (β_ X _).hom ≫
        Pi.lift (fun i => Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ▷ X ≫ ψ) := by
    refine Pi.hom_ext _ _ fun i => ?_
    simp [BraidedCategory.braiding_naturality_right_assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc, hl, Category.assoc, cancel_epi]

/-- Homomorphisms in the first variable `U m ⊗ X ⟶ U n` are the parametrized homomorphisms
`X ⊗ U m ⟶ U n`, by precomposition with the braiding. -/
noncomputable def braidParamHomEquiv (m n : T.ModelCat C) (X : C) :
    {ψ : m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩ // IsParamHomLeft ψ} ≃
      {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ} where
  toFun ψ := ⟨(β_ X _).hom ≫ ψ.1, (isParamHomLeft_iff _).1 ψ.2⟩
  invFun φ := ⟨(β_ X _).inv ≫ φ.1, (isParamHomLeft_iff _).2 (by
    rw [Iso.hom_inv_id_assoc]
    exact φ.2)⟩
  left_inv ψ := Subtype.ext (Iso.inv_hom_id_assoc _ _)
  right_inv φ := Subtype.ext (Iso.hom_inv_id_assoc _ _)

/-- The morphisms `U m ⊗ U k ⟶ U n` that are homomorphisms in each variable are the bimorphisms
`U k ⊗ U m ⟶ U n`, by precomposition with the braiding. -/
noncomputable def swapBimorphismEquiv (k m n : T.ModelCat C) :
    {ψ : m.Carrier ⟨⟩ ⊗ k.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHomLeft ψ ∧ IsParamHom ψ} ≃
      {β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsBimorphism (k := k) (m := m) β} where
  toFun ψ := ⟨(β_ _ _).hom ≫ ψ.1, (isParamHomLeft_iff _).1 ψ.2.1, by
    rw [SymmetricCategory.symmetry_assoc]
    exact ψ.2.2⟩
  invFun β := ⟨(β_ _ _).hom ≫ β.1, (isParamHomLeft_iff _).2 (by
    rw [SymmetricCategory.symmetry_assoc]
    exact β.2.1), β.2.2⟩
  left_inv ψ := Subtype.ext (SymmetricCategory.symmetry_assoc _ _ _)
  right_inv β := Subtype.ext (SymmetricCategory.symmetry_assoc _ _ _)

/-- A morphism `β : U k ⊗ U m ⟶ U n` is a bimorphism exactly when it is a homomorphism in its
first and in its second variable. -/
lemma isBimorphism_iff {k m n : T.ModelCat C} (β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩) :
    IsBimorphism (k := k) (m := m) β ↔ IsParamHomLeft β ∧ IsParamHom β :=
  ⟨fun h => ⟨(isParamHomLeft_iff _).2 h.2, h.1⟩, fun h => ⟨h.2, (isParamHomLeft_iff _).1 h.1⟩⟩

namespace IsParamHomLeft

/-- **Reparametrization:** if `ψ` is a homomorphism in its first variable, then so is
`U m ◁ u ≫ ψ`, for `u : X' ⟶ X`. -/
lemma whiskerLeft_comp {X X' : C} {ψ : m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩} (hψ : IsParamHomLeft ψ)
    (u : X' ⟶ X) : IsParamHomLeft (m.Carrier ⟨⟩ ◁ u ≫ ψ) :=
  (isParamHomLeft_iff _).2 (by
    rw [← BraidedCategory.braiding_naturality_left_assoc]
    exact ((isParamHomLeft_iff _).1 hψ).whiskerRight_comp u)

/-- **Precomposition:** if `ψ` is a homomorphism in its first variable, then so is
`U h ▷ X ≫ ψ`, for a model map `h : p ⟶ m`. -/
lemma whiskerRight_hom_comp {X : C} {ψ : m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩}
    (hψ : IsParamHomLeft ψ) (h : p ⟶ m) : IsParamHomLeft (h.toFun ⟨⟩ ▷ X ≫ ψ) :=
  (isParamHomLeft_iff _).2 (by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    exact ((isParamHomLeft_iff _).1 hψ).whiskerLeft_hom_comp h)

/-- **Postcomposition:** if `ψ` is a homomorphism in its first variable, then so is `ψ ≫ U h`,
for a model map `h : n ⟶ p`. -/
lemma comp_hom {X : C} {ψ : m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩} (hψ : IsParamHomLeft ψ)
    (h : n ⟶ p) : IsParamHomLeft (ψ ≫ h.toFun ⟨⟩) :=
  (isParamHomLeft_iff _).2 (by
    rw [← Category.assoc]
    exact ((isParamHomLeft_iff _).1 hψ).comp_hom h)

/-- If `T` is commutative in `C` and every `ψ j` is a homomorphism in its first variable, then
so is `⟨ψ j⟩ⱼ ≫ g`, for an operation `g`. -/
lemma lift_comp_funMap (hT : T.IsCommutativeIn C) {X : C} (g : Fn)
    {ψ : Fin (arity g) → (m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩)} (hψ : ∀ j, IsParamHomLeft (ψ j)) :
    IsParamHomLeft (Pi.lift ψ ≫ funMap (L := single Fn arity) g) :=
  (isParamHomLeft_iff _).2 (by
    have hl : (β_ X (m.Carrier ⟨⟩)).hom ≫ Pi.lift ψ = Pi.lift (fun j => (β_ X _).hom ≫ ψ j) := by
      refine Pi.hom_ext _ _ fun j => ?_
      simp
    rw [← Category.assoc, hl]
    exact IsParamHom.lift_comp_funMap hT g fun j => (isParamHomLeft_iff _).1 (hψ j))

end IsParamHomLeft

end Left

section HomObj

variable [MonoidalClosed C]

/-- Whiskering `g` before the tuple of the `πᵢ ▷ _ ≫ ev` gives the tuple of the
`πᵢ ▷ X ≫ uncurry g`. -/
@[reassoc]
lemma whiskerLeft_comp_lift_ev {m n : T.ModelCat C} {X : C} (f : Fn)
    (g : X ⟶ (ihom (m.Carrier ⟨⟩)).obj (n.Carrier ⟨⟩)) :
    _ ◁ g ≫ Pi.lift (fun i => Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ▷ _ ≫
        (ihom.ev _).app _) =
      Pi.lift (fun i => Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ▷ X ≫ uncurry g) := by
  refine Pi.hom_ext _ _ fun i => ?_
  simp [uncurry_eq, whisker_exchange_assoc]

variable [HasLimitsOfShape (Discrete Fn) C]

/-- The left side of the homomorphism condition, as a map into the product over the operations
`f`: its `f`-component is the curried `funMap f ▷ _ ≫ ev`. -/
noncomputable def homLhs (m n : T.ModelCat C) :
    (ihom (m.Carrier ⟨⟩)).obj (n.Carrier ⟨⟩) ⟶
      ∏ᶜ fun f : Fn => (ihom (∏ᶜ fun _ : Fin (arity f) => m.Carrier ⟨⟩)).obj (n.Carrier ⟨⟩) :=
  Pi.lift fun f => curry (funMap (L := single Fn arity) f ▷ _ ≫ (ihom.ev _).app _)

/-- The right side of the homomorphism condition, as a map into the product over the operations
`f`: its `f`-component is the curried `⟨πᵢ ▷ _ ≫ ev⟩ᵢ ≫ funMap f`. -/
noncomputable def homRhs (m n : T.ModelCat C) :
    (ihom (m.Carrier ⟨⟩)).obj (n.Carrier ⟨⟩) ⟶
      ∏ᶜ fun f : Fn => (ihom (∏ᶜ fun _ : Fin (arity f) => m.Carrier ⟨⟩)).obj (n.Carrier ⟨⟩) :=
  Pi.lift fun f => curry (Pi.lift (fun i => Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ▷ _ ≫
    (ihom.ev _).app _) ≫ funMap (L := single Fn arity) f)

/-- A map `g : X ⟶ (ihom (U m)).obj (U n)` equalizes `homLhs` and `homRhs` exactly when its
uncurrying is a homomorphism in the first variable. -/
lemma comp_homLhs_eq_iff {m n : T.ModelCat C} {X : C}
    (g : X ⟶ (ihom (m.Carrier ⟨⟩)).obj (n.Carrier ⟨⟩)) :
    g ≫ homLhs m n = g ≫ homRhs m n ↔ IsParamHomLeft (m := m) (n := n) (uncurry g) := by
  have key : ∀ f : Fn, g ≫ homLhs m n ≫ Pi.π _ f = g ≫ homRhs m n ≫ Pi.π _ f ↔
      funMap (L := single Fn arity) f ▷ X ≫ uncurry g =
        Pi.lift (fun i => Pi.π (fun _ : Fin (arity f) => m.Carrier ⟨⟩) i ▷ X ≫ uncurry g) ≫
          funMap (L := single Fn arity) f := fun f => by
    rw [homLhs, homRhs, limit.lift_π, limit.lift_π, Fan.mk_π_app, Fan.mk_π_app]
    dsimp only
    rw [← curry_natural_left, ← curry_natural_left, curry_injective.eq_iff, whisker_exchange_assoc,
      ← uncurry_eq]
    have hr := whiskerLeft_comp_lift_ev_assoc (m := m) (n := n) f g
      (funMap (L := single Fn arity) f)
    exact ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
  constructor
  · intro h f
    exact (key f).1 (by simp only [← Category.assoc, h])
  · intro h
    exact Pi.hom_ext _ _ fun f => by simpa only [Category.assoc] using (key f).2 (h f)

variable [HasEqualizers C]

/-- The **object of homomorphisms** `[m, n]_T`: the equalizer of `homLhs m n` and
`homRhs m n`, a subobject of `(ihom (U m)).obj (U n)`. -/
noncomputable abbrev homObj (m n : T.ModelCat C) : C := equalizer (homLhs m n) (homRhs m n)

/-- The inclusion `[m, n]_T ⟶ (ihom (U m)).obj (U n)`. -/
noncomputable def homι (m n : T.ModelCat C) :
    homObj m n ⟶ (ihom (m.Carrier ⟨⟩)).obj (n.Carrier ⟨⟩) :=
  equalizer.ι (homLhs m n) (homRhs m n)

/-- The inclusion `homι m n` equalizes `homLhs m n` and `homRhs m n`. -/
@[reassoc]
lemma homι_condition (m n : T.ModelCat C) : homι m n ≫ homLhs m n = homι m n ≫ homRhs m n :=
  equalizer.condition _ _

/-- The inclusion `homι m n` is a monomorphism. -/
instance homι_mono (m n : T.ModelCat C) : Mono (homι m n) :=
  equalizer.ι_mono

/-- The lift of a map `k` equalizing `homLhs m n` and `homRhs m n`, followed by the inclusion, is
`k`. -/
@[reassoc (attr := simp)]
lemma lift_homι {m n : T.ModelCat C} {X : C} (k : X ⟶ (ihom (m.Carrier ⟨⟩)).obj (n.Carrier ⟨⟩))
    (w : k ≫ homLhs m n = k ≫ homRhs m n) : equalizer.lift k w ≫ homι m n = k :=
  equalizer.lift_ι _ _

/-- Maps `X ⟶ [m, n]_T` are the homomorphisms in the first variable `U m ⊗ X ⟶ U n`: `g`
corresponds to `uncurry (g ≫ homι m n)`. -/
noncomputable def homObjEquivLeft (X : C) (m n : T.ModelCat C) :
    (X ⟶ homObj m n) ≃ {ψ : m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩ // IsParamHomLeft ψ} where
  toFun g := ⟨uncurry (g ≫ homι m n), (comp_homLhs_eq_iff _).1 (by
    rw [Category.assoc, Category.assoc, homι_condition])⟩
  invFun ψ := equalizer.lift (curry ψ.1) ((comp_homLhs_eq_iff _).2 (by
    rw [uncurry_curry]
    exact ψ.2))
  left_inv g := (cancel_mono (homι m n)).1 ((lift_homι _ _).trans (curry_uncurry _))
  right_inv ψ := Subtype.ext (by
    dsimp only
    rw [lift_homι, uncurry_curry])

/-- The morphism of `g : X ⟶ [m, n]_T` is `uncurry (g ≫ homι m n)`. -/
@[simp]
lemma homObjEquivLeft_apply_coe {X : C} {m n : T.ModelCat C} (g : X ⟶ homObj m n) :
    (homObjEquivLeft X m n g).1 = uncurry (g ≫ homι m n) := rfl

/-- The map of `ψ`, followed by the inclusion, uncurries to `ψ`. -/
@[simp]
lemma uncurry_homObjEquivLeft_symm_comp {X : C} {m n : T.ModelCat C}
    (ψ : {ψ : m.Carrier ⟨⟩ ⊗ X ⟶ n.Carrier ⟨⟩ // IsParamHomLeft ψ}) :
    uncurry ((homObjEquivLeft X m n).symm ψ ≫ homι m n) = ψ.1 := by
  rw [← homObjEquivLeft_apply_coe, Equiv.apply_symm_apply]

/-- **Naturality in `X`:** precomposition with `u : X' ⟶ X` corresponds to `U m ◁ u ≫ ψ`. -/
lemma homObjEquivLeft_comp {X X' : C} {m n : T.ModelCat C} (u : X' ⟶ X) (g : X ⟶ homObj m n) :
    (homObjEquivLeft X' m n (u ≫ g)).1 = m.Carrier ⟨⟩ ◁ u ≫ (homObjEquivLeft X m n g).1 := by
  rw [homObjEquivLeft_apply_coe, homObjEquivLeft_apply_coe, Category.assoc, uncurry_natural_left]

/-- Uncurrying the inclusion `homι m n` followed by `pre (U a)` and `ihom _ (U b)` gives
`U a ▷ _ ≫ uncurry (homι m n) ≫ U b`. -/
lemma uncurry_homι_comp_pre_map {m' m n n' : T.ModelCat C} (a : m' ⟶ m) (b : n ⟶ n') :
    uncurry (homι m n ≫ (pre (a.toFun ⟨⟩)).app _ ≫ (ihom _).map (b.toFun ⟨⟩)) =
      a.toFun ⟨⟩ ▷ _ ≫ uncurry (homι m n) ≫ b.toFun ⟨⟩ := by
  rw [← Category.assoc, uncurry_natural_right, uncurry_pre_app, Category.assoc]

variable [BraidedCategory C]

/-- Maps `X ⟶ [m, n]_T` are the parametrized homomorphisms `X ⊗ U m ⟶ U n`: `g` corresponds
to `(β_ X (U m)).hom ≫ uncurry (g ≫ homι m n)`. -/
noncomputable def homObjEquiv (X : C) (m n : T.ModelCat C) :
    (X ⟶ homObj m n) ≃ {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ} :=
  (homObjEquivLeft X m n).trans (braidParamHomEquiv m n X)

/-- The parametrized homomorphism of `g : X ⟶ [m, n]_T` is
`(β_ X (U m)).hom ≫ uncurry (g ≫ homι m n)`. -/
lemma homObjEquiv_apply_coe {X : C} {m n : T.ModelCat C} (g : X ⟶ homObj m n) :
    (homObjEquiv X m n g).1 = (β_ X _).hom ≫ uncurry (g ≫ homι m n) := rfl

/-- **Naturality in `X`:** precomposition with `u : X' ⟶ X` corresponds to `u ▷ U m ≫ φ`. -/
@[simp]
lemma homObjEquiv_comp {X X' : C} {m n : T.ModelCat C} (u : X' ⟶ X) (g : X ⟶ homObj m n) :
    (homObjEquiv X' m n (u ≫ g)).1 = u ▷ _ ≫ (homObjEquiv X m n g).1 := by
  rw [homObjEquiv_apply_coe, homObjEquiv_apply_coe, Category.assoc, uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]


section Model

variable (hT : T.IsCommutativeIn C)
include hT

/-- The operation `f` of the hom-model `[m, n]_T`, pointwise: the map
`∏ [m, n]_T ⟶ [m, n]_T` corresponding to `⟨uncurry (πᵢ ≫ homι m n)⟩ᵢ ≫ f`. -/
noncomputable def homFunMap (m n : T.ModelCat C) (f : Fn) :
    (∏ᶜ fun _ : Fin (arity f) => homObj m n) ⟶ homObj m n :=
  (homObjEquivLeft _ m n).symm
    ⟨Pi.lift (fun i => (homObjEquivLeft _ m n
        (Pi.π (fun _ : Fin (arity f) => homObj m n) i)).1) ≫ funMap (L := single Fn arity) f,
      IsParamHomLeft.lift_comp_funMap hT f fun i => (homObjEquivLeft _ m n
        (Pi.π (fun _ : Fin (arity f) => homObj m n) i)).2⟩

/-- The morphism of the operation `f` of `[m, n]_T` is `⟨uncurry (πᵢ ≫ homι m n)⟩ᵢ ≫ f`. -/
lemma homObjEquivLeft_homFunMap (m n : T.ModelCat C) (f : Fn) :
    (homObjEquivLeft _ m n (homFunMap hT m n f)).1 =
      Pi.lift (fun i => (homObjEquivLeft _ m n (Pi.π _ i)).1) ≫
        funMap (L := single Fn arity) f := by
  rw [homFunMap, Equiv.apply_symm_apply]

/-- The morphism of `y ≫ homFunMap hT m n f` is `⟨uncurry (y ≫ πᵢ ≫ homι m n)⟩ᵢ ≫ f`. -/
lemma homObjEquivLeft_comp_homFunMap {m n : T.ModelCat C} {Y : C} (f : Fn)
    (y : Y ⟶ ∏ᶜ fun _ : Fin (arity f) => homObj m n) :
    (homObjEquivLeft _ m n (y ≫ homFunMap hT m n f)).1 =
      Pi.lift (fun i => (homObjEquivLeft _ m n (y ≫ Pi.π _ i)).1) ≫
        funMap (L := single Fn arity) f := by
  rw [homObjEquivLeft_comp, homObjEquivLeft_homFunMap, ← Category.assoc]
  congr 1
  refine Pi.hom_ext _ _ fun i => ?_
  simp only [Category.assoc, limit.lift_π, Fan.mk_π_app, homObjEquivLeft_comp]

/-- The inclusion `homι m n` commutes with the operations of `[m, n]_T` and of the cotensor
`n^{U m}`. -/
lemma homFunMap_comp_homι (m n : T.ModelCat C) (f : Fn) :
    homFunMap hT m n f ≫ homι m n =
      Limits.Pi.map (fun _ : Fin (arity f) => homι m n) ≫
        inv (piComparison (ihom (m.Carrier ⟨⟩)) fun _ : Fin (arity f) => n.Carrier ⟨⟩) ≫
          (ihom (m.Carrier ⟨⟩)).map (funMap (L := single Fn arity) f) := by
  apply uncurry_injective
  rw [uncurry_comp_funMap_cotensor]
  simp only [Pi.map_π]
  exact homObjEquivLeft_homFunMap hT m n f

/-- The pointwise structure on `[m, n]_T`: the operation `f` is `homFunMap hT m n f`. -/
@[instance_reducible]
noncomputable def homStructure (m n : T.ModelCat C) :
    (single Fn arity).Structure (fun _ : PUnit => homObj m n) where
  funMap f := homFunMap hT m n f

/-- The inclusion `homι m n`, a homomorphism from the pointwise structure on `[m, n]_T` to the
cotensor `n^{U m}`. -/
noncomputable def homιHom (m n : T.ModelCat C) :
    @Hom _ _ _ _ (fun _ : PUnit => homObj m n) (homStructure hT m n)
      (cotensor (m.Carrier ⟨⟩) n).Carrier _ :=
  @Hom.mk _ _ _ _ _ (homStructure hT m n) _ _ (fun _ => homι m n) (homFunMap_comp_homι hT m n)

/-- The **hom-model** `[m, n]_T`: the object `homObj m n` with the pointwise structure, a model
of `T` as a sub-structure of the cotensor `n^{U m}`. -/
noncomputable def homModel (m n : T.ModelCat C) : T.ModelCat C :=
  @Theory.ModelCat.mk _ _ _ _ T (fun _ => homObj m n) (homStructure hT m n)
    (@Theory.Model.of_hom_mono _ _ _ _ _ _ (homStructure hT m n) _ T (homιHom hT m n)
      (fun _ => homι_mono m n) _)

/-- The inclusion of the hom-model `[m, n]_T` into the cotensor `n^{U m}`, a model map. -/
noncomputable def homModelι (m n : T.ModelCat C) : homModel hT m n ⟶ cotensor (m.Carrier ⟨⟩) n :=
  homιHom hT m n

/-- The component of `homModelι hT m n` is `homι m n`. -/
@[simp]
lemma homModelι_toFun (m n : T.ModelCat C) (s : PUnit) :
    (homModelι hT m n).toFun s = homι m n := rfl

/-- The underlying morphism `U k ⟶ [m, n]_T` of a model map `g : k ⟶ [m, n]_T`, as a map into
`homObj m n`. -/
noncomputable def homModelHom {k m n : T.ModelCat C} (g : k ⟶ homModel hT m n) :
    k.Carrier ⟨⟩ ⟶ homObj m n :=
  g.toFun ⟨⟩

/-- The underlying morphism of the identity of `[m, n]_T` is the identity. -/
@[simp]
lemma homModelHom_id (m n : T.ModelCat C) :
    homModelHom hT (𝟙 (homModel hT m n)) = 𝟙 (homObj m n) := rfl

/-- The underlying morphism of `h ≫ g` is `U h ≫ homModelHom hT g`. -/
lemma homModelHom_comp {k' k m n : T.ModelCat C} (h : k' ⟶ k) (g : k ⟶ homModel hT m n) :
    homModelHom hT (h ≫ g) = h.toFun ⟨⟩ ≫ homModelHom hT g := rfl

/-- Two model maps into `[m, n]_T` are equal when they agree after the inclusion. -/
lemma homModel_hom_ext {k m n : T.ModelCat C} {g g' : k ⟶ homModel hT m n}
    (h : homModelHom hT g ≫ homι m n = homModelHom hT g' ≫ homι m n) : g = g' :=
  Hom.ext (funext fun _ => (cancel_mono (homι m n)).1 h)

/-- **Hom-models, the universal property:** maps `X ⟶ U [m, n]_T` are the parametrized
homomorphisms `X ⊗ U m ⟶ U n`. -/
noncomputable def homModelEquiv (X : C) (m n : T.ModelCat C) :
    (X ⟶ (homModel hT m n).Carrier ⟨⟩) ≃ {φ : X ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHom φ} :=
  homObjEquiv X m n

/-- The parametrized homomorphism of `g : X ⟶ U [m, n]_T` is
`(β_ X (U m)).hom ≫ uncurry (g ≫ homι m n)`. -/
lemma homModelEquiv_apply_coe {X : C} {m n : T.ModelCat C} (g : X ⟶ (homModel hT m n).Carrier ⟨⟩) :
    (homModelEquiv hT X m n g).1 = (β_ X _).hom ≫ uncurry (g ≫ homι m n) := rfl

/-- **Naturality in `X`:** precomposition with `u : X' ⟶ X` corresponds to `u ▷ U m ≫ φ`. -/
@[simp]
lemma homModelEquiv_comp {X X' : C} {m n : T.ModelCat C} (u : X' ⟶ X)
    (g : X ⟶ (homModel hT m n).Carrier ⟨⟩) :
    (homModelEquiv hT X' m n (u ≫ g)).1 = u ▷ _ ≫ (homModelEquiv hT X m n g).1 :=
  homObjEquiv_comp u g

end Model

section Bimorphism

variable (hT : T.IsCommutativeIn C)
include hT

/-- A map `g : U k ⟶ [m, n]_T` commutes with the operation `f` exactly when
`uncurry (g ≫ homι m n)` satisfies the parametrized homomorphism condition at `f`. -/
lemma comp_homFunMap_iff {k m n : T.ModelCat C} (g : k.Carrier ⟨⟩ ⟶ homObj m n) (f : Fn) :
    funMap (L := single Fn arity) f ≫ g =
        Limits.Pi.map (fun _ : Fin (arity f) => g) ≫ homFunMap hT m n f ↔
      m.Carrier ⟨⟩ ◁ funMap (L := single Fn arity) f ≫ uncurry (g ≫ homι m n) =
        Pi.lift (fun i => m.Carrier ⟨⟩ ◁ Pi.π (fun _ : Fin (arity f) => k.Carrier ⟨⟩) i ≫
          uncurry (g ≫ homι m n)) ≫ funMap (L := single Fn arity) f := by
  rw [← (homObjEquivLeft _ m n).injective.eq_iff, Subtype.ext_iff, homObjEquivLeft_comp_homFunMap,
    homObjEquivLeft_comp]
  simp only [Pi.map_π, homObjEquivLeft_apply_coe, Category.assoc, uncurry_natural_left]

/-- Model maps `k ⟶ [m, n]_T` are the morphisms `U m ⊗ U k ⟶ U n` that are homomorphisms in each
variable: `g` corresponds to `uncurry (U g ≫ homι m n)`. -/
noncomputable def modelHomEquiv (k m n : T.ModelCat C) :
    (k ⟶ homModel hT m n) ≃
      {ψ : m.Carrier ⟨⟩ ⊗ k.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHomLeft ψ ∧ IsParamHom ψ} where
  toFun g := ⟨uncurry (homModelHom hT g ≫ homι m n), (homObjEquivLeft _ m n (homModelHom hT g)).2,
    fun f => (comp_homFunMap_iff hT (homModelHom hT g) f).1 (g.map_fun' f)⟩
  invFun ψ := ⟨fun _ => (homObjEquivLeft _ m n).symm ⟨ψ.1, ψ.2.1⟩, fun f =>
    (comp_homFunMap_iff hT ((homObjEquivLeft _ m n).symm ⟨ψ.1, ψ.2.1⟩) f).2 (by
      rw [uncurry_homObjEquivLeft_symm_comp]
      exact ψ.2.2 f)⟩
  left_inv g := Hom.ext (funext fun _ => (Equiv.symm_apply_eq _).2 rfl)
  right_inv ψ := Subtype.ext (uncurry_homObjEquivLeft_symm_comp _)

/-- The morphism of a model map `g : k ⟶ [m, n]_T` is `uncurry (U g ≫ homι m n)`. -/
@[simp]
lemma modelHomEquiv_apply_coe {k m n : T.ModelCat C} (g : k ⟶ homModel hT m n) :
    (modelHomEquiv hT k m n g).1 = uncurry (homModelHom hT g ≫ homι m n) := rfl

/-- The model map of `ψ`, followed by the inclusion, uncurries to `ψ`. -/
lemma uncurry_modelHomEquiv_symm_toFun {k m n : T.ModelCat C}
    (ψ : {ψ : m.Carrier ⟨⟩ ⊗ k.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsParamHomLeft ψ ∧ IsParamHom ψ}) :
    uncurry (homModelHom hT ((modelHomEquiv hT k m n).symm ψ) ≫ homι m n) = ψ.1 :=
  uncurry_homObjEquivLeft_symm_comp _

/-- **Naturality in `k`:** precomposition with `h : k' ⟶ k` corresponds to `U m ◁ U h ≫ ψ`. -/
lemma modelHomEquiv_comp {k' k m n : T.ModelCat C} (h : k' ⟶ k) (g : k ⟶ homModel hT m n) :
    (modelHomEquiv hT k' m n (h ≫ g)).1 =
      m.Carrier ⟨⟩ ◁ h.toFun ⟨⟩ ≫ (modelHomEquiv hT k m n g).1 := by
  rw [modelHomEquiv_apply_coe, modelHomEquiv_apply_coe, homModelHom_comp, Category.assoc,
    uncurry_natural_left]

/-- The morphism of the identity of `[m, n]_T` is `uncurry (homι m n)`. -/
lemma modelHomEquiv_id (m n : T.ModelCat C) :
    (modelHomEquiv hT (homModel hT m n) m n (𝟙 _)).1 = uncurry (homι m n) :=
  (homObjEquivLeft_apply_coe (X := homObj m n) (𝟙 _)).trans (by rw [Category.id_comp])

/-- The model map `[m, n]_T ⟶ [m', n']_T` induced by model maps `a : m' ⟶ m` and `b : n ⟶ n'`:
it corresponds to `U a ▷ _ ≫ uncurry (homι m n) ≫ U b`. -/
noncomputable def homMap {m' m n n' : T.ModelCat C} (a : m' ⟶ m) (b : n ⟶ n') :
    homModel hT m n ⟶ homModel hT m' n' :=
  (modelHomEquiv hT _ m' n').symm
    ⟨a.toFun ⟨⟩ ▷ _ ≫ (modelHomEquiv hT _ m n (𝟙 _)).1 ≫ b.toFun ⟨⟩,
      ((modelHomEquiv hT _ m n (𝟙 _)).2.1.comp_hom b).whiskerRight_hom_comp a,
      ((modelHomEquiv hT _ m n (𝟙 _)).2.2.comp_hom b).whiskerRight_comp _⟩

/-- The underlying morphism `[m, n]_T ⟶ [m', n']_T` of a model map between hom-models. -/
noncomputable def homModelMap {m' m n n' : T.ModelCat C} (g : homModel hT m n ⟶ homModel hT m' n') :
    homObj m n ⟶ homObj m' n' :=
  g.toFun ⟨⟩

/-- The underlying morphism of the identity of `[m, n]_T` is the identity. -/
@[simp]
lemma homModelMap_id (m n : T.ModelCat C) :
    homModelMap hT (𝟙 (homModel hT m n)) = 𝟙 (homObj m n) := rfl

/-- The underlying morphism of a composite of model maps between hom-models is the composite. -/
@[simp]
lemma homModelMap_comp {m m' m'' n n' n'' : T.ModelCat C} (g : homModel hT m n ⟶ homModel hT m' n')
    (g' : homModel hT m' n' ⟶ homModel hT m'' n'') :
    homModelMap hT (g ≫ g') = homModelMap hT g ≫ homModelMap hT g' := rfl

/-- Two model maps between hom-models are equal when they agree after the inclusion. -/
lemma homModel_map_ext {m' m n n' : T.ModelCat C} {g g' : homModel hT m n ⟶ homModel hT m' n'}
    (h : homModelMap hT g ≫ homι m' n' = homModelMap hT g' ≫ homι m' n') : g = g' :=
  Hom.ext (funext fun _ => (cancel_mono (homι m' n')).1 h)

/-- The underlying morphism `[m, n]_T ⟶ [m', n']_T` of `homMap hT a b`. -/
noncomputable def homMapObj {m' m n n' : T.ModelCat C} (a : m' ⟶ m) (b : n ⟶ n') :
    homObj m n ⟶ homObj m' n' :=
  homModelMap hT (homMap hT a b)

/-- The underlying morphism of `homMap hT a b`, as a map into `homObj m' n'`, is
`homMapObj hT a b`. -/
@[simp]
lemma homModelHom_homMap {m' m n n' : T.ModelCat C} (a : m' ⟶ m) (b : n ⟶ n') :
    homModelHom hT (homMap hT a b) = homMapObj hT a b := rfl

/-- The underlying morphism of `homMap hT a b` is `homMapObj hT a b`. -/
@[simp]
lemma homModelMap_homMap {m' m n n' : T.ModelCat C} (a : m' ⟶ m) (b : n ⟶ n') :
    homModelMap hT (homMap hT a b) = homMapObj hT a b := rfl

/-- The underlying morphism of `g ≫ homMap hT a b` is `homModelHom hT g ≫ homMapObj hT a b`. -/
@[simp]
lemma homModelHom_comp_homMap {k m' m n n' : T.ModelCat C} (g : k ⟶ homModel hT m n)
    (a : m' ⟶ m) (b : n ⟶ n') :
    homModelHom hT (g ≫ homMap hT a b) = homModelHom hT g ≫ homMapObj hT a b := rfl

/-- `homMap hT a b` **lifts the internal hom**: followed by the inclusion it is the inclusion
followed by `(pre (U a)).app _ ≫ (ihom _).map (U b)`. -/
@[reassoc (attr := simp)]
lemma homMapObj_comp_homι {m' m n n' : T.ModelCat C} (a : m' ⟶ m) (b : n ⟶ n') :
    homMapObj hT a b ≫ homι m' n' =
      homι m n ≫ (pre (a.toFun ⟨⟩)).app _ ≫ (ihom _).map (b.toFun ⟨⟩) :=
  uncurry_injective ((uncurry_modelHomEquiv_symm_toFun hT _).trans
    ((congrArg (fun φ => a.toFun ⟨⟩ ▷ _ ≫ φ ≫ b.toFun ⟨⟩) (modelHomEquiv_id hT m n)).trans
      (uncurry_homι_comp_pre_map a b).symm))

/-- The **bifunctor of hom-models** `(Mod_C T)ᵒᵖ ⥤ Mod_C T ⥤ Mod_C T`, `(m, n) ↦ [m, n]_T`,
lifting the internal hom of `C` (`homMapObj_comp_homι`). -/
noncomputable def homFunctor : (T.ModelCat C)ᵒᵖ ⥤ T.ModelCat C ⥤ T.ModelCat C where
  obj m :=
    { obj := fun n => homModel hT m.unop n
      map := fun b => homMap hT (𝟙 _) b
      map_id := fun _ => homModel_map_ext hT (by simp)
      map_comp := fun _ _ => homModel_map_ext hT (by simp) }
  map a :=
    { app := fun _ => homMap hT a.unop (𝟙 _)
      naturality := fun _ _ _ => homModel_map_ext hT (by simp) }
  map_id _ := NatTrans.ext (funext fun _ => homModel_map_ext hT (by simp))
  map_comp _ _ := NatTrans.ext (funext fun _ => homModel_map_ext hT (by simp))

/-- The bifunctor of hom-models sends `(m, n)` to `[m, n]_T`. -/
@[simp]
lemma homFunctor_obj_obj (m n : T.ModelCat C) :
    ((homFunctor hT).obj (Opposite.op m)).obj n = homModel hT m n := rfl

/-- The bifunctor of hom-models sends `b : n ⟶ n'` to `homMap hT (𝟙 m) b`. -/
@[simp]
lemma homFunctor_obj_map (m : T.ModelCat C) {n n' : T.ModelCat C} (b : n ⟶ n') :
    ((homFunctor hT).obj (Opposite.op m)).map b = homMap hT (𝟙 m) b := rfl

/-- The bifunctor of hom-models sends `a : m' ⟶ m` to the transformation with components
`homMap hT a (𝟙 n)`. -/
@[simp]
lemma homFunctor_map_app {m' m : T.ModelCat C} (a : m' ⟶ m) (n : T.ModelCat C) :
    ((homFunctor hT).map a.op).app n = homMap hT a (𝟙 n) := rfl

/-- **Naturality in `m` and `n`:** postcomposition with `homMap hT a b` corresponds to
`U a ▷ _ ≫ ψ ≫ U b`. -/
lemma modelHomEquiv_comp_homMap {k m' m n n' : T.ModelCat C} (g : k ⟶ homModel hT m n)
    (a : m' ⟶ m) (b : n ⟶ n') :
    (modelHomEquiv hT k m' n' (g ≫ homMap hT a b)).1 =
      a.toFun ⟨⟩ ▷ _ ≫ (modelHomEquiv hT k m n g).1 ≫ b.toFun ⟨⟩ := by
  rw [modelHomEquiv_apply_coe, modelHomEquiv_apply_coe, homModelHom_comp_homMap, Category.assoc,
    homMapObj_comp_homι, uncurry_natural_left, uncurry_homι_comp_pre_map,
    whisker_exchange_assoc, ← uncurry_natural_left_assoc]

/-- Model maps `k ⟶ [m, n]_T` are the bimorphisms `U k ⊗ U m ⟶ U n`: `g` corresponds to
`(β_ (U k) (U m)).hom ≫ uncurry (U g ≫ homι m n)`. -/
noncomputable def homModelBimorphismEquiv (k m n : T.ModelCat C) :
    (k ⟶ homModel hT m n) ≃
      {β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsBimorphism (k := k) (m := m) β} :=
  (modelHomEquiv hT k m n).trans (swapBimorphismEquiv k m n)

/-- The bimorphism of a model map `g : k ⟶ [m, n]_T` is
`(β_ (U k) (U m)).hom ≫ uncurry (U g ≫ homι m n)`. -/
lemma homModelBimorphismEquiv_apply_coe {k m n : T.ModelCat C} (g : k ⟶ homModel hT m n) :
    (homModelBimorphismEquiv hT k m n g).1 = (β_ _ _).hom ≫ (modelHomEquiv hT k m n g).1 := rfl

/-- **Naturality in `k`:** precomposition with `h : k' ⟶ k` corresponds to `U h ▷ U m ≫ β`. -/
@[simp]
lemma homModelBimorphismEquiv_comp {k' k m n : T.ModelCat C} (h : k' ⟶ k)
    (g : k ⟶ homModel hT m n) :
    (homModelBimorphismEquiv hT k' m n (h ≫ g)).1 =
      h.toFun ⟨⟩ ▷ _ ≫ (homModelBimorphismEquiv hT k m n g).1 := by
  rw [homModelBimorphismEquiv_apply_coe, homModelBimorphismEquiv_apply_coe, modelHomEquiv_comp,
    BraidedCategory.braiding_naturality_left_assoc]

/-- **Naturality in `m` and `n`:** postcomposition with `homMap hT a b` corresponds to
`U k ◁ U a ≫ β ≫ U b`. -/
lemma homModelBimorphismEquiv_comp_homMap {k m' m n n' : T.ModelCat C}
    (g : k ⟶ homModel hT m n) (a : m' ⟶ m) (b : n ⟶ n') :
    (homModelBimorphismEquiv hT k m' n' (g ≫ homMap hT a b)).1 =
      k.Carrier ⟨⟩ ◁ a.toFun ⟨⟩ ≫ (homModelBimorphismEquiv hT k m n g).1 ≫ b.toFun ⟨⟩ := by
  rw [homModelBimorphismEquiv_apply_coe, homModelBimorphismEquiv_apply_coe,
    modelHomEquiv_comp_homMap, Category.assoc, BraidedCategory.braiding_naturality_right_assoc]

/-- The bimorphisms `U k ⊗ U m ⟶ U n` are the model maps `m ⟶ [k, n]_T`: `β` corresponds to the
map `g` with `uncurry (U g ≫ homι k n) = β`. -/
noncomputable def bimorphismHomModelEquiv (k m n : T.ModelCat C) :
    {β : k.Carrier ⟨⟩ ⊗ m.Carrier ⟨⟩ ⟶ n.Carrier ⟨⟩ // IsBimorphism (k := k) (m := m) β} ≃
      (m ⟶ homModel hT k n) :=
  (Equiv.subtypeEquivRight isBimorphism_iff).trans (modelHomEquiv hT m k n).symm

/-- The bimorphism of a model map `g : m ⟶ [k, n]_T` is `uncurry (U g ≫ homι k n)`. -/
lemma bimorphismHomModelEquiv_symm_apply_coe {k m n : T.ModelCat C} (g : m ⟶ homModel hT k n) :
    ((bimorphismHomModelEquiv hT k m n).symm g).1 = (modelHomEquiv hT m k n g).1 := rfl

/-- **Naturality in `m`:** precomposition with `h : m' ⟶ m` corresponds to `U k ◁ U h ≫ β`. -/
@[simp]
lemma bimorphismHomModelEquiv_symm_comp {k m' m n : T.ModelCat C} (h : m' ⟶ m)
    (g : m ⟶ homModel hT k n) :
    ((bimorphismHomModelEquiv hT k m' n).symm (h ≫ g)).1 =
      k.Carrier ⟨⟩ ◁ h.toFun ⟨⟩ ≫ ((bimorphismHomModelEquiv hT k m n).symm g).1 :=
  modelHomEquiv_comp hT h g

/-- **Naturality in `k` and `n`:** postcomposition with `homMap hT a b` corresponds to
`U a ▷ U m ≫ β ≫ U b`. -/
lemma bimorphismHomModelEquiv_symm_comp_homMap {k' k m n n' : T.ModelCat C}
    (g : m ⟶ homModel hT k n) (a : k' ⟶ k) (b : n ⟶ n') :
    ((bimorphismHomModelEquiv hT k' m n').symm (g ≫ homMap hT a b)).1 =
      a.toFun ⟨⟩ ▷ _ ≫ ((bimorphismHomModelEquiv hT k m n).symm g).1 ≫ b.toFun ⟨⟩ :=
  modelHomEquiv_comp_homMap hT g a b

end Bimorphism

end HomObj

end MSLanguage

end UlmerBialgebras.Paper
