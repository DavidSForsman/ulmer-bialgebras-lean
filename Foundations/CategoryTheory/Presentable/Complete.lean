module

public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Foundations.CategoryTheory.Presentable.PresentableModel

/-!
# Complete and cocomplete accessible categories

A cocomplete `κ`-accessible category `C` is a reflective subcategory of the presheaves on its
`κ`-presentable objects: the restricted Yoneda functor is fully faithful, because the
`κ`-presentable objects are dense, and its left adjoint is the left Kan extension along the
Yoneda embedding. Hence a locally presentable category is complete. Conversely, a complete
accessible category is cocomplete: by the general adjoint functor theorem, the diagonal functor
`C ⥤ (J ⥤ C)` has a left adjoint as soon as it satisfies the solution set condition, and the
cocones under a small diagram `D` with `κ`-presentable vertex form a solution set, because every
cocone under `D` factors through a stage of a `κ`-filtered colimit of `κ`-presentable objects
once `κ` is large enough for `D` and its shape. Since a locally presentable category is, by
definition, a cocomplete accessible category, it follows that for an accessible category being
complete, being cocomplete and being locally presentable are equivalent. These three statements
hold for any universe of morphisms: the general case reduces to the case of homs in `w` through
`ShrinkHoms`.

## Main results

* `CategoryTheory.IsCardinalAccessibleCategory.reflectiveRestrictedYoneda`: a cocomplete
  `κ`-accessible category is a reflective subcategory of a presheaf category;
* `CategoryTheory.IsCardinalLocallyPresentable.hasLimitsOfSize`,
  `CategoryTheory.IsLocallyPresentable.hasLimitsOfSize`: locally presentable categories are
  complete;
* `CategoryTheory.SolutionSetCondition.const_of_isAccessibleCategory`: the diagonal functor of an
  accessible category satisfies the solution set condition;
* `CategoryTheory.IsAccessibleCategory.hasColimitsOfShape_of_hasLimits`,
  `CategoryTheory.IsAccessibleCategory.hasColimitsOfSize_of_hasLimits`: a complete accessible
  category is cocomplete;
* `CategoryTheory.IsCardinalAccessibleCategory.isCardinalLocallyPresentable_iff_hasLimitsOfSize`,
  `CategoryTheory.IsCardinalAccessibleCategory.isCardinalLocallyPresentable_iff_hasColimitsOfSize`,
  `CategoryTheory.IsAccessibleCategory.isLocallyPresentable_iff_hasLimitsOfSize`,
  `CategoryTheory.IsAccessibleCategory.isLocallyPresentable_iff_hasColimitsOfSize`: an accessible
  category is locally presentable if and only if it is complete, if and only if it is cocomplete.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC], Corollary 1.28
  (a locally presentable category is complete) and Corollary 2.47
* [S. Mac Lane, *Categories for the Working Mathematician*][MacLane1998]
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

/-! ### Locally presentable categories are complete -/

namespace IsCardinalAccessibleCategory

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalAccessibleCategory.{w} C κ] [HasColimitsOfSize.{w, w} C]

/-- A cocomplete `κ`-accessible category is a reflective subcategory of the presheaves on its
`κ`-presentable objects. The reflector is the left Kan extension along the Yoneda embedding. -/
noncomputable instance reflectiveRestrictedYoneda : Reflective (restrictedYoneda C κ) where
  L := uliftYoneda.{w}.leftKanExtension (presentableModelι C κ)
  adj := Presheaf.restrictedULiftYonedaAdjunction.{w} (uliftYoneda.{w}.leftKanExtensionUnit _)

end IsCardinalAccessibleCategory

/-- A locally `κ`-presentable category is complete ([LPC], Corollary 1.28). -/
theorem IsCardinalLocallyPresentable.hasLimitsOfSize (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ] :
    HasLimitsOfSize.{w, w} C := by
  let e := ShrinkHoms.equivalence.{w} C
  have := e.isCardinalLocallyPresentable κ
  have : HasLimitsOfSize.{w, w} (ShrinkHoms C) :=
    ⟨fun _ _ => hasLimitsOfShape_of_reflective
      (IsCardinalAccessibleCategory.restrictedYoneda (ShrinkHoms C) κ)⟩
  exact Adjunction.has_limits_of_equivalence e.functor

/-- A locally presentable category is complete ([LPC], Corollary 1.28). -/
instance IsLocallyPresentable.hasLimitsOfSize (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] : HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact IsCardinalLocallyPresentable.hasLimitsOfSize C κ

/-! ### Complete accessible categories are cocomplete -/

section Factorization

variable {C : Type u} [Category.{v} C] {J : Type w} [SmallCategory J]

/-- If `c` is a colimit cocone of a `κ`-filtered diagram `G`, `D` is a diagram of `κ`-presentable
objects and `Arrow J` has fewer than `κ` elements, then every natural transformation
`D ⟶ Δ c.pt` factors through `Δ (G i)` for some stage `i`. -/
theorem exists_natTrans_factorization_of_isColimit (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {I : Type w} [SmallCategory I] [IsCardinalFiltered I κ]
    {G : I ⥤ C} {c : Cocone G} (hc : IsColimit c)
    (D : J ⥤ C) [∀ j, IsCardinalPresentable (D.obj j) κ]
    (hJ : HasCardinalLT (Arrow J) κ) (ψ : D ⟶ (Functor.const J).obj c.pt) :
    ∃ (i : I) (φ : D ⟶ (Functor.const J).obj (G.obj i)),
      ∀ j, φ.app j ≫ c.ι.app i = ψ.app j := by
  classical
  have hJobj : HasCardinalLT J κ :=
    hJ.of_injective (fun j => Arrow.mk (𝟙 j)) (fun j j' h => by
      simpa using congr(($(h)).left))
  -- factor each leg through a stage
  have hfac : ∀ j : J, ∃ (i : I) (u : D.obj j ⟶ G.obj i), u ≫ c.ι.app i = ψ.app j :=
    fun j => IsCardinalPresentable.exists_hom_of_isColimit κ hc (ψ.app j)
  choose i₀ u hu using hfac
  -- move all the stages into a single one
  set i : I := IsCardinalFiltered.max (κ := κ) i₀ hJobj
  set v : ∀ j : J, D.obj j ⟶ G.obj i :=
    fun j => u j ≫ G.map (IsCardinalFiltered.toMax (κ := κ) i₀ hJobj j) with hv
  have hvc : ∀ j : J, v j ≫ c.ι.app i = ψ.app j := by
    intro j
    rw [hv]
    simp only [Category.assoc, c.w]
    exact hu j
  -- equalize the naturality squares, one at a time
  have heq : ∀ f : Arrow J, ∃ (k : I) (a : i ⟶ k),
      (D.map f.hom ≫ v f.right) ≫ G.map a = v f.left ≫ G.map a := by
    intro f
    refine IsCardinalPresentable.exists_eq_of_isColimit' κ hc _ _ ?_
    have h1 : D.map f.hom ≫ ψ.app f.right = ψ.app f.left := by simp
    rw [Category.assoc, hvc, hvc, h1]
  choose k a ha using heq
  -- and equalize them all at once
  obtain ⟨m, b, t, hb⟩ := IsCardinalFiltered.wideSpan (κ := κ) a hJ
  refine ⟨m, { app := fun j => v j ≫ G.map t, naturality := ?_ }, ?_⟩
  · intro j j' f
    have h := ha (Arrow.mk f)
    dsimp
    rw [Category.comp_id, ← hb (Arrow.mk f)]
    simp only [G.map_comp, ← Category.assoc]
    exact h =≫ G.map (b (Arrow.mk f))
  · intro j
    dsimp
    rw [Category.assoc, c.w, hvc]

end Factorization

open IsCardinalAccessibleCategory in
/-- In an accessible category, the diagonal functor `C ⥤ (J ⥤ C)` satisfies the solution set
condition: the cocones under a small diagram admit a small weakly initial family. -/
theorem SolutionSetCondition.const_of_isAccessibleCategory (C : Type u) [Category.{w} C]
    [IsAccessibleCategory.{w} C] (J : Type w) [SmallCategory J] :
    SolutionSetCondition.{w} (Functor.const J : C ⥤ (J ⥤ C)) := by
  classical
  intro D
  -- a regular cardinal that works for `C`, for all the `D j` and for the shape `J`
  obtain ⟨κ₀, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  have hDpres : ∀ j : J, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalPresentable (D.obj j) κ := fun j => Functor.IsAccessible.exists_cardinal _
  choose S hSreg hSpres using hDpres
  obtain ⟨κJ, hκJ, hJ⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Arrow J)
  have : Fact κJ.IsRegular := ⟨hκJ⟩
  obtain ⟨κS, _, hS⟩ := Cardinal.SharplyLT.exists_of_small S
  obtain ⟨κ, hreg, h₀, h₁, h₂⟩ := Cardinal.SharplyLT.exists_of_triple κ₀ κS κJ
  have := hreg
  have : IsCardinalAccessibleCategory.{w} C κ := h₀.isCardinalAccessibleCategory C
  have : ∀ j : J, IsCardinalPresentable (D.obj j) κ := fun j => by
    have := hSpres j
    exact isCardinalPresentable_of_le _ ((hS j).trans h₁).le
  have hJ : HasCardinalLT (Arrow J) κ := hJ.of_le h₂.le
  -- the solution set: the cocones under `D` whose vertex is `κ`-presentable
  refine ⟨Σ q : PresentableModel C κ,
      (D ⟶ (Functor.const J).obj ((presentableModelι C κ).obj q)),
    fun x => (presentableModelι C κ).obj x.1, fun x => x.2, ?_⟩
  intro X h
  obtain ⟨I, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape X
  have : ∀ i : I, IsCardinalPresentable (p.diag.obj i) κ := fun i => by
    have := p.prop_diag_obj i
    rwa [isCardinalPresentable_iff] at this
  obtain ⟨i, φ, hφ⟩ := exists_natTrans_factorization_of_isColimit κ p.isColimit D hJ h
  -- transport the vertex into the chosen small model of the `κ`-presentable objects
  let E := equivSmallModel (isCardinalPresentable C κ).FullSubcategory
  let Y : (isCardinalPresentable C κ).FullSubcategory :=
    ⟨p.diag.obj i, by rw [isCardinalPresentable_iff]; infer_instance⟩
  have e : (presentableModelι C κ).obj (E.functor.obj Y) ≅ p.diag.obj i :=
    (isCardinalPresentable C κ).ι.mapIso (E.unitIso.symm.app Y)
  refine ⟨⟨E.functor.obj Y, φ ≫ (Functor.const J).map e.inv⟩, e.hom ≫ p.cocone.ι.app i, ?_⟩
  ext j
  have := hφ j
  simp only [NatTrans.comp_app, Functor.const_map_app, Functor.const_obj_obj,
    Category.assoc, Iso.inv_hom_id_assoc]
  simpa using this

namespace IsAccessibleCategory

variable (C : Type u) [Category.{v} C] [IsAccessibleCategory.{w} C]

/-- A complete accessible category has colimits of every small shape. -/
theorem hasColimitsOfShape_of_hasLimits [HasLimitsOfSize.{w, w} C] (J : Type w)
    [SmallCategory J] : HasColimitsOfShape J C := by
  let e := ShrinkHoms.equivalence.{w} C
  have := e.isAccessibleCategory.{w}
  have : HasLimitsOfSize.{w, w} (ShrinkHoms C) := Adjunction.has_limits_of_equivalence e.inverse
  have : HasColimitsOfShape J (ShrinkHoms C) := by
    rw [hasColimitsOfShape_iff_isRightAdjoint_const]
    exact isRightAdjoint_of_preservesLimits_of_solutionSetCondition _
      (SolutionSetCondition.const_of_isAccessibleCategory (ShrinkHoms C) J)
  exact Adjunction.hasColimitsOfShape_of_equivalence e.functor

/-- A complete accessible category is cocomplete ([LPC], Corollary 2.47). -/
theorem hasColimitsOfSize_of_hasLimits [HasLimitsOfSize.{w, w} C] :
    HasColimitsOfSize.{w, w} C where
  has_colimits_of_shape J _ := hasColimitsOfShape_of_hasLimits C J

/-- A cocomplete accessible category is locally presentable ([LPC], Corollary 2.47). -/
theorem isLocallyPresentable_of_hasColimits [HasColimitsOfSize.{w, w} C] :
    IsLocallyPresentable.{w} C where
  exists_cardinal := by
    obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
    exact ⟨κ, inferInstance, {}⟩

/-- A complete accessible category is locally presentable ([LPC], Corollary 2.47). -/
theorem isLocallyPresentable_of_hasLimits [HasLimitsOfSize.{w, w} C] :
    IsLocallyPresentable.{w} C :=
  have := hasColimitsOfSize_of_hasLimits C
  isLocallyPresentable_of_hasColimits C

/-- An accessible category is locally presentable if and only if it is cocomplete. -/
theorem isLocallyPresentable_iff_hasColimitsOfSize :
    IsLocallyPresentable.{w} C ↔ HasColimitsOfSize.{w, w} C :=
  ⟨fun _ => inferInstance, fun _ => isLocallyPresentable_of_hasColimits C⟩

/-- An accessible category is locally presentable if and only if it is complete. -/
theorem isLocallyPresentable_iff_hasLimitsOfSize :
    IsLocallyPresentable.{w} C ↔ HasLimitsOfSize.{w, w} C :=
  ⟨fun _ => inferInstance, fun _ => isLocallyPresentable_of_hasLimits C⟩

/-- An accessible category is complete if and only if it is cocomplete
([LPC], Corollary 2.47). -/
theorem hasLimitsOfSize_iff_hasColimitsOfSize :
    HasLimitsOfSize.{w, w} C ↔ HasColimitsOfSize.{w, w} C :=
  (isLocallyPresentable_iff_hasLimitsOfSize C).symm.trans
    (isLocallyPresentable_iff_hasColimitsOfSize C)

end IsAccessibleCategory

namespace IsCardinalAccessibleCategory

variable (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalAccessibleCategory C κ]

/-- A cocomplete `κ`-accessible category is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable [HasColimitsOfSize.{w, w} C] :
    IsCardinalLocallyPresentable C κ where

/-- A `κ`-accessible category is locally `κ`-presentable if and only if it is cocomplete. -/
theorem isCardinalLocallyPresentable_iff_hasColimitsOfSize :
    IsCardinalLocallyPresentable C κ ↔ HasColimitsOfSize.{w, w} C :=
  ⟨fun _ => inferInstance, fun _ => isCardinalLocallyPresentable C κ⟩

/-- A `κ`-accessible category is locally `κ`-presentable if and only if it is complete. -/
theorem isCardinalLocallyPresentable_iff_hasLimitsOfSize :
    IsCardinalLocallyPresentable C κ ↔ HasLimitsOfSize.{w, w} C := by
  have : IsAccessibleCategory.{w} C := ⟨κ, inferInstance, inferInstance⟩
  rw [isCardinalLocallyPresentable_iff_hasColimitsOfSize,
    IsAccessibleCategory.hasLimitsOfSize_iff_hasColimitsOfSize]

end IsCardinalAccessibleCategory

end CategoryTheory
