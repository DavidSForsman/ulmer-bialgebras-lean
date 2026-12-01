module

public import Foundations.CategoryTheory.Presentable.ModuleCat
public import Foundations.CategoryTheory.Monoidal.ComonColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import UlmerBialgebras.Sec3.Examples.MonModelUpdate
public import UlmerBialgebras.Sec4.Kan.SiftedPi
public import Foundations.CategoryTheory.Monoidal.CommComonClosed
public import Hopf.Basic.CoalgebraLocallyFinite
public import Hopf.Cocommutative.Subcoalgebra
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence

/-!
# Coalgebras over a field form a locally finitely presentable category

Let `k` be a field. A finite-dimensional coalgebra `C` is a finitely presentable object of
`Comon (ModuleCat k)` (`isFinitelyPresentable_comon`): `Hom(C, -)` preserves filtered colimits.

Colimits of coalgebras are computed on underlying modules (`Comon.forget` preserves them), and
`C` is finitely presentable as a module. So a coalgebra map `f : C ⟶ colim D` factors linearly as
`g : C ⟶ D j`. The two maps `g ≫ Δ` and `Δ ≫ (g ⊗ g)` into `D j ⊗ D j` agree in the colimit of
the tensor squares, which is `colim D ⊗ colim D` (`tensorSquare` preserves filtered colimits: it is
the diagonal followed by the tensor product, which preserves sifted colimits in each variable).
Since `C` is finitely presentable, they agree at a later stage `m`, where `g` becomes a coalgebra
map; the counit needs no extra stage. Two coalgebra maps into `D j` that agree in the colimit agree
at a later stage, as linear maps and hence as coalgebra maps.

**Porst's theorem, over a field** (`isLocallyFinitelyPresentable`): `Comon (ModuleCat k)` is
locally finitely presentable. Besides the finite presentability above, every coalgebra is the
filtered colimit of its finite-dimensional subcoalgebras (`FdSub.isColimit`), by the fundamental
theorem of coalgebras (`Coalgebra.LocallyFinite.exists_fg_subcoalgebra`): the finite-dimensional
subcoalgebras form a directed family (`Subcoalg.isSubcoalgebra_sSup`) covering the coalgebra.
This is checked on underlying sets, through `CoalgCat.comonEquivalence` and the forgetful
functors, which reflect filtered colimits. The finite-dimensional coalgebras are essentially small
(`finFamily`: comonoid structures on `k^n`), so they form a filtered generator.

## Main results

* `UlmerBialgebras.ComonModule.tensorSquare`: the functor `X ↦ X ⊗ X` on `ModuleCat k`, which
  preserves filtered colimits.
* `UlmerBialgebras.ComonModule.isFinitelyPresentable_comon`: a finite-dimensional coalgebra is
  finitely presentable in `Comon (ModuleCat k)`.
* `UlmerBialgebras.ComonModule.FdSub.isColimit`: a coalgebra is the filtered colimit of its
  finite-dimensional subcoalgebras.
* `UlmerBialgebras.ComonModule.isLocallyFinitelyPresentable`,
  `UlmerBialgebras.ComonModule.isLocallyPresentable`: `Comon (ModuleCat k)` is locally (finitely)
  presentable.

## References

* [H.-E. Porst, *On categories of monoids, comonoids, and bimonoids*][Porst01062008]
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Cardinal ComonObj TensorProduct Coalgebra
open scoped ComonObj

namespace UlmerBialgebras.ComonModule

variable {k : Type u} [Field k]

open MonoidalCategory in
/-- The tensor square `X ↦ X ⊗ X`. -/
@[simps]
def tensorSquare : ModuleCat.{u} k ⥤ ModuleCat.{u} k where
  obj X := X ⊗ X
  map f := f ⊗ₘ f
  map_comp f g := by rw [MonoidalCategory.tensorHom_comp_tensorHom]

/-- The tensor square preserves filtered colimits. -/
instance (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (tensorSquare (k := k)) := by
  have : IsSifted J := IsFiltered.isSifted
  let diag : ModuleCat.{u} k ⥤ (Fin 2 → ModuleCat.{u} k) := Functor.pi' fun _ => 𝟭 _
  have : PreservesColimitsOfShape J diag :=
    ⟨fun {K} => ⟨fun {c} hc => ⟨piIsColimitOfEval fun _ => hc⟩⟩⟩
  have : PreservesColimitsOfShape J (MonEx.tensFunctor (ModuleCat.{u} k)) :=
    preservesColimitsOfShape_pi_of_componentwise _
      (fun (i : Fin 2) (x : Fin 2 → ModuleCat.{u} k) => by
      fin_cases i
      · have : PreservesColimitsOfShape J (MonoidalCategory.tensorRight (x 1)) :=
          preservesColimitsOfShape_of_natIso
            (BraidedCategory.tensorLeftIsoTensorRight (x 1))
        exact preservesColimitsOfShape_of_natIso
          (MonEx.updateTensZero x).symm
      · exact preservesColimitsOfShape_of_natIso
          (MonEx.updateTensOne x).symm)
  exact preservesColimitsOfShape_of_natIso (F := diag ⋙ MonEx.tensFunctor _)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))

open MonoidalCategory in
/-- A coalgebra map from a finite-dimensional coalgebra to a filtered colimit of coalgebras
factors through a stage, as a coalgebra map. -/
lemma exists_comonHom_lift (C : Comon (ModuleCat.{u} k)) [FiniteDimensional k C.X]
    {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ Comon (ModuleCat.{u} k)}
    {c : Cocone D} (hc : IsColimit c) (f : C ⟶ c.pt) :
    ∃ (m : J) (h : C ⟶ D.obj m), f = h ≫ c.ι.app m := by
  have := ModuleCat.isFinitelyPresentable_of_finiteDimensional C.X
  have hX := isColimitOfPreserves (Comon.forget (ModuleCat.{u} k)) hc
  have hXX := isColimitOfPreserves (tensorSquare (k := k)) hX
  obtain ⟨j, g₀, hg₀⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hX f.hom
  let g : C.X ⟶ (D.obj j).X := g₀
  have hg : g ≫ (c.ι.app j).hom = f.hom := hg₀
  let ι := (c.ι.app j).hom
  -- the comultiplication condition holds in the colimit
  have hΔ : (g ≫ Δ[(D.obj j).X]) ≫ (ι ⊗ₘ ι) = (Δ[C.X] ≫ (g ⊗ₘ g)) ≫ (ι ⊗ₘ ι) := by
    calc (g ≫ Δ[(D.obj j).X]) ≫ (ι ⊗ₘ ι) = (g ≫ ι) ≫ Δ[c.pt.X] := by
          rw [Category.assoc, Category.assoc, IsComonHom.hom_comul ι]
      _ = Δ[C.X] ≫ ((g ≫ ι) ⊗ₘ (g ≫ ι)) := by rw [hg, IsComonHom.hom_comul f.hom]
      _ = (Δ[C.X] ≫ (g ⊗ₘ g)) ≫ (ι ⊗ₘ ι) := by
          rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  obtain ⟨l, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hXX
    (g ≫ Δ[(D.obj j).X]) (Δ[C.X] ≫ (g ⊗ₘ g)) hΔ
  have hab₀ : (g ≫ Δ[(D.obj j).X]) ≫ ((D.map a).hom ⊗ₘ (D.map a).hom) =
      (Δ[C.X] ≫ (g ⊗ₘ g)) ≫ ((D.map b).hom ⊗ₘ (D.map b).hom) := hab
  let φ := (D.map (a ≫ IsFiltered.coeqHom a b)).hom
  have hφ : (g ≫ Δ[(D.obj j).X]) ≫ (φ ⊗ₘ φ) = (Δ[C.X] ≫ (g ⊗ₘ g)) ≫ (φ ⊗ₘ φ) := by
    have hb : φ = (D.map b).hom ≫ (D.map (IsFiltered.coeqHom a b)).hom := by
      simp only [φ, IsFiltered.coeq_condition a b, D.map_comp, Comon.comp_hom']
    have ha : φ = (D.map a).hom ≫ (D.map (IsFiltered.coeqHom a b)).hom := by
      simp only [φ, D.map_comp, Comon.comp_hom']
    calc (g ≫ Δ[(D.obj j).X]) ≫ (φ ⊗ₘ φ)
        = ((g ≫ Δ[(D.obj j).X]) ≫ ((D.map a).hom ⊗ₘ (D.map a).hom)) ≫
            ((D.map (IsFiltered.coeqHom a b)).hom ⊗ₘ (D.map (IsFiltered.coeqHom a b)).hom) := by
          conv_lhs => rw [ha]
          rw [← MonoidalCategory.tensorHom_comp_tensorHom]
          simp only [Category.assoc]
      _ = ((Δ[C.X] ≫ (g ⊗ₘ g)) ≫ ((D.map b).hom ⊗ₘ (D.map b).hom)) ≫
            ((D.map (IsFiltered.coeqHom a b)).hom ⊗ₘ (D.map (IsFiltered.coeqHom a b)).hom) := by
          rw [hab₀]
      _ = (Δ[C.X] ≫ (g ⊗ₘ g)) ≫ (φ ⊗ₘ φ) := by
          conv_rhs => rw [hb]
          rw [← MonoidalCategory.tensorHom_comp_tensorHom]
          simp only [Category.assoc]
  let h := g ≫ φ
  have hε : g ≫ ε[(D.obj j).X] = ε[C.X] := by
    rw [← IsComonHom.hom_counit ι, ← Category.assoc, hg, IsComonHom.hom_counit]
  have : IsComonHom h :=
    { hom_counit := by
        simp only [h, φ, Category.assoc, IsComonHom.hom_counit, hε]
      hom_comul := by
        simp only [h, φ, Category.assoc, IsComonHom.hom_comul]
        rw [← Category.assoc, hφ, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom] }
  refine ⟨_, (Comon.Hom.mk h : C ⟶ D.obj _), ?_⟩
  apply Comon.ext
  rw [Comon.comp_hom', ← hg, Category.assoc]
  exact g ≫= (Comon.ext_iff.mp (c.w (a ≫ IsFiltered.coeqHom a b))).symm

open MonoidalCategory in
/-- **A finite-dimensional coalgebra is finitely presentable** in `Comon (ModuleCat k)`. -/
theorem isFinitelyPresentable_comon (C : Comon (ModuleCat.{u} k)) [FiniteDimensional k C.X] :
    IsFinitelyPresentable.{u} C := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  have hfp := ModuleCat.isFinitelyPresentable_of_finiteDimensional C.X
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have hX := isColimitOfPreserves (Comon.forget (ModuleCat.{u} k)) hc
  have hXX := isColimitOfPreserves (tensorSquare (k := k)) hX
  refine Types.FilteredColimit.isColimitOf' _ _ (fun f => ?_) (fun j g₁ g₂ h => ?_)
  · -- `f : C ⟶ c.pt` factors through a stage, linearly, then as a coalgebra map
    exact exists_comonHom_lift C hc f
  · -- two coalgebra maps that agree in the colimit agree at a later stage
    obtain ⟨l, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hX g₁.hom g₂.hom
      (Comon.ext_iff.mp h)
    refine ⟨_, a ≫ IsFiltered.coeqHom a b, ?_⟩
    have e := IsFiltered.coeq_condition a b
    apply Comon.ext
    have hab' : g₁.hom ≫ (D.map a).hom = g₂.hom ≫ (D.map b).hom := hab
    calc (g₁ ≫ D.map (a ≫ IsFiltered.coeqHom a b)).hom
        = (g₁.hom ≫ (D.map a).hom) ≫ (D.map (IsFiltered.coeqHom a b)).hom := by simp
      _ = (g₂.hom ≫ (D.map b).hom) ≫ (D.map (IsFiltered.coeqHom a b)).hom := by rw [hab']
      _ = (g₂ ≫ D.map (a ≫ IsFiltered.coeqHom a b)).hom := by simp [e]

/-! ## Every coalgebra is the filtered colimit of its finite-dimensional subcoalgebras -/

variable (C : CoalgCat.{u} k)

/-- The finite-dimensional subcoalgebras of `C`, ordered by inclusion. -/
abbrev FdSub : Type u :=
  {W : Submodule k C // Subcoalg.IsSubcoalgebra W ∧ FiniteDimensional k W}

/-- The zero submodule is a subcoalgebra. -/
lemma isSubcoalgebra_bot : Subcoalg.IsSubcoalgebra (⊥ : Submodule k C) := by
  simpa using Subcoalg.isSubcoalgebra_sSup (C := C) (S := ∅) (by simp)

instance : Nonempty (FdSub C) :=
  ⟨⟨⊥, isSubcoalgebra_bot C, inferInstance⟩⟩

instance : IsDirected (FdSub C) (· ≤ ·) where
  directed W₁ W₂ := by
    refine ⟨⟨W₁.1 ⊔ W₂.1, ?_, ?_⟩, le_sup_left (a := W₁.1), le_sup_right (b := W₂.1)⟩
    · have := Subcoalg.isSubcoalgebra_sSup (C := C) (S := {W₁.1, W₂.1}) (by
        rintro W (rfl | rfl)
        exacts [W₁.2.1, W₂.2.1])
      simpa [sSup_pair] using this
    · have := W₁.2.2; have := W₂.2.2; infer_instance

instance : IsFiltered (FdSub C) := isFiltered_of_directed_le_nonempty _


variable {C}

/-- A finite-dimensional subcoalgebra, as an object of `CoalgCat k`. -/
noncomputable def FdSub.obj (W : FdSub C) : CoalgCat.{u} k :=
  letI := Subcoalg.subCoalgebra W.2.1
  CoalgCat.of k W.1

/-- The inclusion of a subcoalgebra into `C`. -/
noncomputable def FdSub.ι (W : FdSub C) : W.obj ⟶ C :=
  letI := Subcoalg.subCoalgebra W.2.1
  CoalgCat.ofHom
    { W.1.subtype with
      counit_comp := rfl
      map_comp_comul := Subcoalg.map_subtype_comp_subComul W.2.1 }

/-- The inclusion of one subcoalgebra into a larger one. -/
noncomputable def FdSub.incl {W W' : FdSub C} (h : W ≤ W') : W.obj ⟶ W'.obj :=
  letI := Subcoalg.subCoalgebra W.2.1
  letI := Subcoalg.subCoalgebra W'.2.1
  CoalgCat.ofHom
    { Submodule.inclusion h with
      counit_comp := rfl
      map_comp_comul := by
        apply LinearMap.ext fun x => Subcoalg.injective_map_subtype W'.1 ?_
        have h₁ := LinearMap.ext_iff.mp (Subcoalg.map_subtype_comp_subComul W'.2.1)
          (Submodule.inclusion h x)
        have h₂ := LinearMap.ext_iff.mp (Subcoalg.map_subtype_comp_subComul W.2.1) x
        change TensorProduct.map W'.1.subtype W'.1.subtype
            (TensorProduct.map (Submodule.inclusion h) (Submodule.inclusion h)
              (Subcoalg.subComul W.2.1 x)) =
          TensorProduct.map W'.1.subtype W'.1.subtype (Subcoalg.subComul W'.2.1
            (Submodule.inclusion h x))
        rw [LinearMap.comp_apply] at h₁ h₂
        rw [h₁, ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
        exact h₂ }

/-- The inclusion of finite-dimensional subcoalgebras commutes with the inclusions into `C`. -/
lemma FdSub.incl_ι {W W' : FdSub C} (h : W ≤ W') : FdSub.incl h ≫ W'.ι = W.ι := rfl


variable (C)

/-- The diagram of the finite-dimensional subcoalgebras of `C`. -/
@[simps]
noncomputable def FdSub.diagram : FdSub C ⥤ CoalgCat.{u} k where
  obj := FdSub.obj
  map f := FdSub.incl (leOfHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone of the inclusions of the finite-dimensional subcoalgebras. -/
@[simps]
noncomputable def FdSub.cocone : Cocone (FdSub.diagram C) where
  pt := C
  ι := { app := FdSub.ι, naturality := fun _ _ _ => rfl }

/-- **Every coalgebra is the filtered colimit of its finite-dimensional subcoalgebras.** -/
noncomputable def FdSub.isColimit : IsColimit (FdSub.cocone C) := by
  let e := CoalgCat.comonEquivalence (R := k)
  let G := e.functor ⋙ Comon.forget (ModuleCat.{u} k) ⋙ forget (ModuleCat.{u} k)
  have : ReflectsColimitsOfShape (FdSub C) (Comon.forget (ModuleCat.{u} k)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have : ReflectsColimitsOfShape (FdSub C) (forget (ModuleCat.{u} k)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine isColimitOfReflects G (Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_)
    (fun W a b hab => ⟨W, 𝟙 W, ?_⟩))
  · obtain ⟨E, hxE, hfg, hE⟩ := Coalgebra.LocallyFinite.exists_fg_subcoalgebra (k := k) (C := C) x
    have : FiniteDimensional k E := Module.Finite.iff_fg.2 hfg
    exact ⟨⟨E, hE, this⟩, ⟨x, hxE⟩, rfl⟩
  · have : a = b := Subtype.ext hab
    subst this
    rfl


/-! ## Assembly -/

variable (k) in
/-- The finite-dimensional coalgebras. -/
def fdComon : ObjectProperty (Comon (ModuleCat.{u} k)) := fun X => FiniteDimensional k X.X

variable (k) in
/-- The index of a small family of finite-dimensional coalgebras: a natural number `n` and a
comonoid structure on `k^n`. -/
abbrev FinIndex : Type u := Σ n : ℕ, ComonObj (ModuleCat.of k (Fin n → k))

variable (k) in
/-- The coalgebra carried by `k^n` with a given structure. -/
def finFamily (i : FinIndex k) : Comon (ModuleCat.{u} k) :=
  letI := i.2
  ⟨ModuleCat.of k (Fin i.1 → k)⟩

/-- A coalgebra is isomorphic to the transport of its structure along an isomorphism. -/
def isoTransport (A : Comon (ModuleCat.{u} k)) {Y : ModuleCat.{u} k} (e : A.X ≅ Y) :
    letI := ComonObj.ofIso e
    A ≅ ⟨Y⟩ :=
  letI := ComonObj.ofIso e
  { hom := @Comon.Hom.mk _ _ _ A ⟨Y⟩ e.hom (ComonObj.isComonHom_ofIso_hom e)
    inv := @Comon.Hom.mk _ _ _ ⟨Y⟩ A e.inv (ComonObj.isComonHom_ofIso_inv e)
    hom_inv_id := Comon.ext e.hom_inv_id
    inv_hom_id := Comon.ext e.inv_hom_id }

instance : ObjectProperty.EssentiallySmall.{u} (fdComon k) := by
  refine ⟨⟨ObjectProperty.ofObj (finFamily k), inferInstance,
    fun X (hX : FiniteDimensional k X.X) => ?_⟩⟩
  let e : X.X ≅ ModuleCat.of k (Fin (Module.finrank k X.X) → k) :=
    (Module.finBasis k X.X).equivFun.toModuleIso
  exact ⟨_, ObjectProperty.ofObj.mk (X := finFamily k) ⟨_, ComonObj.ofIso e⟩, ⟨isoTransport X e⟩⟩

attribute [local instance] fact_isRegular_aleph0

/-- The finite-dimensional coalgebras form a filtered generator of finitely presentable objects. -/
theorem fdComon_isCardinalFilteredGenerator :
    (fdComon k).IsCardinalFilteredGenerator Cardinal.aleph0.{u} where
  le_isCardinalPresentable X (hX : FiniteDimensional k X.X) := isFinitelyPresentable_comon X
  exists_colimitsOfShape X := by
    let e := CoalgCat.comonEquivalence (R := k)
    let C := e.inverse.obj X
    have hc := isColimitOfPreserves e.functor (FdSub.isColimit C)
    refine ⟨FdSub C, inferInstance, (isCardinalFiltered_aleph0_iff _).2 inferInstance,
      ⟨{ diag := FdSub.diagram C ⋙ e.functor
         ι := (e.functor.mapCocone (FdSub.cocone C)).ι ≫
           (Functor.const _).map (e.counitIso.app X).hom
         isColimit := hc.ofIsoColimit (Cocone.ext (e.counitIso.app X) (fun _ => rfl))
         prop_diag_obj := fun W => (W.2.2 : FiniteDimensional k W.1) }⟩⟩

/-- **Porst's theorem, over a field: `Comon (ModuleCat k)` is locally finitely presentable.** -/
instance isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable.{u} (Comon (ModuleCat.{u} k)) Cardinal.aleph0.{u} where
  exists_generator := ⟨_, inferInstance, fdComon_isCardinalFilteredGenerator⟩

/-- **`Comon (ModuleCat k)` is locally presentable.** -/
instance isLocallyPresentable : IsLocallyPresentable.{u} (Comon (ModuleCat.{u} k)) :=
  ⟨_, fact_isRegular_aleph0, inferInstance⟩

end UlmerBialgebras.ComonModule
