module

public import Mathlib.CategoryTheory.Presentable.Uniformization
public import Foundations.CategoryTheory.Equifier.Limits
public import Foundations.CategoryTheory.Limits.DirectedCover
public import Foundations.CategoryTheory.Presentable.SharplyLT.WitnessClosure

/-!
# Equifiers of accessible functors are accessible

Let `η θ : F ⟶ G` be natural transformations between functors `C ⥤ D`. If `C` has `κ`-filtered
colimits and `F` is `κ`-accessible, the equifier `Equifier η θ` is closed under `κ`-filtered
colimits in `C`; its inclusion `Equifier.proj η θ` is `κ`-accessible, and so is the functor
`Equifier.lift h H` induced by a `κ`-accessible functor `h`. An object of the equifier is
`κ`-presentable as soon as it is `κ`-presentable in `C`; this holds for every full subcategory
whose inclusion is `κ`-accessible (`CategoryTheory.ObjectProperty.isCardinalPresentable_of_ι_obj`).

Let `F` and `G` be `λ`-accessible functors on a `λ`-accessible category `C`, let `F` preserve
`λ`-presentable objects, and let `λ ⊲ κ` (in the code `κ₁ ⊲ κ₂`). Then `Equifier η θ` is
`κ`-accessible (`CategoryTheory.Equifier.isCardinalAccessibleCategory`), and its objects that are
`κ`-presentable in `C` form a `κ`-filtered generator. The proof is a direct witness argument.
Write an object `x` of the equifier as a `λ`-directed colimit in `C` of `λ`-presentable objects
`Y j`. Since `F (Y j)` is `λ`-presentable and `G` preserves the colimit, the two composites
`F (Y j) ⟶ G (Y j) ⟶ G x` given by `η` and `θ`, which agree because `η x = θ x`, already agree at
a later stage `k`: the agreement of `η` and `θ` is *repaired* at a later stage, and these stages
are the witnesses. On the colimit over a `κ`-small `λ`-directed subset of the index poset closed
under the witnesses (`Cardinal.SharplyLT.exists_isCardinalFiltered_set_closed₂`), `η` and `θ`
agree, so these colimits are `κ`-presentable objects of the equifier, and `x` is their
`κ`-directed colimit (`CategoryTheory.Limits.DirectedCover.isColimitCocone`). By the
uniformization theorem, the equifier of two natural transformations between accessible functors
between accessible categories is accessible (`CategoryTheory.Equifier.isAccessibleCategory`).

Adámek and Rosický's proof for equifiers (2.76) shows that the equifier is closed under
`λ`-directed colimits and under `λ`-pure subobjects. The argument here uses no purity,
and it gives the cardinal explicitly: `κ` works for every `λ ⊲ κ` such that `F` preserves
`λ`-presentable objects. Makkai and Paré prove the more general statement that accessible
categories are closed under all small weighted bilimits (Theorem 5.1.6, and Corollary 5.1.8 for
lax limits), through sketches and without control of the cardinal.

## Main results

* `CategoryTheory.Equifier.isCardinalPresentable_of_obj`: an object of the equifier is
  `κ`-presentable if it is so in `C`;
* `CategoryTheory.Equifier.isCardinalFilteredGenerator_isCardinalPresentable`: for `κ₁ ⊲ κ₂`,
  the objects of the equifier that are `κ₂`-presentable in `C` form a `κ₂`-filtered generator;
* `CategoryTheory.Equifier.isCardinalAccessibleCategory` and
  `CategoryTheory.Equifier.isAccessibleCategory`: the equifier is accessible, with the cardinal and
  without;
* `CategoryTheory.Equifier.isCardinalAccessible_proj`, `CategoryTheory.Equifier.isAccessible_proj`,
  `CategoryTheory.Equifier.isCardinalAccessible_lift`, `CategoryTheory.Equifier.isAccessible_lift`:
  the inclusion and the induced functors are accessible.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC],
  2.76 (equifiers, p. 122) and 2.77 (Limit Theorem, p. 122)
* [M. Makkai, R. Paré, *Accessible Categories: The Foundations of Categorical Model
  Theory*][MakkaiPare1989AccessibleCategories], Theorem 5.1.6 and Corollary 5.1.8
-/

@[expose] public section

universe w v v' v'' u u' u''

namespace CategoryTheory

open Limits

/-- An object of a full subcategory with a `κ`-accessible inclusion is `κ`-presentable as soon as
it is `κ`-presentable in the ambient category. -/
lemma ObjectProperty.isCardinalPresentable_of_ι_obj {C : Type u} [Category.{v} C]
    {P : ObjectProperty C} {κ : Cardinal.{w}} [Fact κ.IsRegular] [P.ι.IsCardinalAccessible κ]
    (x : P.FullSubcategory) [IsCardinalPresentable x.obj κ] : IsCardinalPresentable x κ := by
  have e : P.ι ⋙ coyoneda.obj (Opposite.op x.obj) ≅ coyoneda.obj (Opposite.op x) :=
    NatIso.ofComponents (fun _ => Equiv.toIso
      { toFun := fun f => ObjectProperty.homMk f
        invFun := fun f => P.ι.map f
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) (fun _ => rfl)
  exact Functor.isCardinalAccessible_of_natIso e κ

namespace Equifier

open Cardinal.SharplyLT
open CategoryTheory.Limits.DirectedCover (restrict)

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F G : C ⥤ D}
  {η θ : F ⟶ G}

/-- The objects on which `η` and `θ` agree are closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_objectProperty :
    (objectProperty η θ).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx := by
    have h1 := η.naturality e.hom
    have h2 := θ.naturality e.hom
    refine (cancel_epi (F.map e.hom)).mp ?_
    rw [h1, h2, hx]

/-! ## A fixed cardinal -/

section

variable (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- The equifier of `η` and `θ` has `κ`-filtered colimits when `C` has them and `F` is
`κ`-accessible. -/
instance hasCardinalFilteredColimits [HasCardinalFilteredColimits.{w} C κ]
    [F.IsCardinalAccessible κ] : HasCardinalFilteredColimits.{w} (Equifier η θ) κ where
  hasColimitsOfShape' J _ _ := by
    have : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The inclusion of the equifier is `κ`-accessible. -/
instance isCardinalAccessible_proj [HasCardinalFilteredColimits.{w} C κ]
    [F.IsCardinalAccessible κ] : (proj η θ).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The functor into the equifier induced by a `κ`-accessible functor equifying `η` and `θ`
is `κ`-accessible. -/
instance isCardinalAccessible_lift [HasCardinalFilteredColimits.{w} C κ]
    [F.IsCardinalAccessible κ] {X : Type*} [Category X] (h : X ⥤ C)
    (H : Functor.whiskerLeft h η = Functor.whiskerLeft h θ)
    [h.IsCardinalAccessible κ] : (lift h H).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have hh : PreservesColimitsOfShape J h := h.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have : PreservesColimitsOfShape J (lift h H ⋙ proj η θ) := hh
    exact preservesColimitsOfShape_of_reflects_of_preserves (lift h H) (proj η θ)

variable {κ}

/-- An object of the equifier which is `κ`-presentable in the ambient category is
`κ`-presentable in the equifier. -/
lemma isCardinalPresentable_of_obj [HasCardinalFilteredColimits.{w} C κ]
    [F.IsCardinalAccessible κ] (x : Equifier η θ) [IsCardinalPresentable x.obj κ] :
    IsCardinalPresentable x κ :=
  ObjectProperty.isCardinalPresentable_of_ι_obj x

variable (η θ κ) in
/-- The objects of the equifier that are `κ`-presentable in the ambient category. -/
protected def isCardinalPresentable : ObjectProperty (Equifier η θ) :=
  fun x => IsCardinalPresentable x.obj κ

/-- The objects of the equifier that are `κ`-presentable in `C` form an essentially small
family. -/
instance essentiallySmall_isCardinalPresentable
    [ObjectProperty.EssentiallySmall.{w} (CategoryTheory.isCardinalPresentable C κ)] :
    ObjectProperty.EssentiallySmall.{w} (Equifier.isCardinalPresentable η θ κ) := by
  obtain ⟨Q₀, _, -, hle⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le.{w}
      (CategoryTheory.isCardinalPresentable C κ)
  refine ⟨fun z => Q₀ z.obj, ?_, ?_⟩
  · exact small_of_injective
      (f := fun (z : Subtype (fun z : Equifier η θ => Q₀ z.obj)) =>
        (⟨z.1.obj, z.2⟩ : Subtype Q₀))
      (by rintro ⟨⟨a, ha'⟩, ha⟩ ⟨⟨b, hb'⟩, hb⟩ h
          simp only [Subtype.mk.injEq] at h
          subst h
          rfl)
  · intro x hx
    obtain ⟨y, hy, ⟨e⟩⟩ := hle x.obj hx
    exact ⟨⟨y, (objectProperty η θ).prop_of_iso e x.property⟩, hy,
      ⟨(ObjectProperty.ι _).preimageIso e⟩⟩

end

/-! ## The witness argument -/

section

variable {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular]


/-- **The witness.**  If `η` and `θ` agree on the colimit of a `λ`-directed diagram of
`λ`-presentable objects, then for every index `j` they agree on `Y j` after moving to a
later stage. -/
private lemma exists_witness [G.IsCardinalAccessible κ₁] {α : Type w} [Preorder α]
    [IsCardinalFiltered α κ₁] {Y : α ⥤ C}
    (hpres : ∀ j, IsCardinalPresentable (Y.obj j) κ₁)
    (hF : ∀ a : C, IsCardinalPresentable a κ₁ → IsCardinalPresentable (F.obj a) κ₁)
    {c : Cocone Y} (hc : IsColimit c) (hx : η.app c.pt = θ.app c.pt) (j : α) :
    ∃ (k : α) (h : j ≤ k), η.app (Y.obj j) ≫ G.map (Y.map (homOfLE h)) =
      θ.app (Y.obj j) ≫ G.map (Y.map (homOfLE h)) := by
  have : PreservesColimitsOfShape α G := G.preservesColimitsOfShape_of_isCardinalAccessible κ₁ α
  have hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  have : IsCardinalPresentable (F.obj (Y.obj j)) κ₁ := hF _ (hpres j)
  obtain ⟨k, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' (κ := κ₁) hcG
    (η.app (Y.obj j)) (θ.app (Y.obj j)) (by
      have h1 := η.naturality (c.ι.app j)
      have h2 := θ.naturality (c.ι.app j)
      dsimp at h1 h2 ⊢
      rw [← h1, ← h2, hx])
  refine ⟨k, leOfHom u, ?_⟩
  rwa [Subsingleton.elim (homOfLE (leOfHom u)) u]

/-- The colimit over a witness-closed subset `S` lies in the equifier. -/
private lemma app_colimit_restrict_eq [F.IsCardinalAccessible κ₁]
    {α : Type w} [PartialOrder α] {Y : α ⥤ C} {wj : α → α}
    (hwj : ∀ j, j ≤ wj j)
    (hwspec : ∀ j, η.app (Y.obj j) ≫ G.map (Y.map (homOfLE (hwj j))) =
      θ.app (Y.obj j) ≫ G.map (Y.map (homOfLE (hwj j))))
    {wit : α → α → Set α} (hwit : ∀ j, wj j ∈ wit j j)
    (S : witnessClosedSubsets κ₁ κ₂ α wit) [HasColimit (restrict Y S.1)] :
    η.app (colimit (restrict Y S.1)) = θ.app (colimit (restrict Y S.1)) := by
  have hFS : PreservesColimitsOfShape {y : α // y ∈ S.1} F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible κ₁ _
  apply (isColimitOfPreserves F (colimit.isColimit (restrict Y S.1))).hom_ext
  intro j
  have hj' : wj j.1 ∈ S.1 := witnessClosedSubsets.wit_subset S j.2 j.2 (hwit j.1)
  have hiota : colimit.ι (restrict Y S.1) j
      = (restrict Y S.1).map
          (homOfLE (show j ≤ (⟨wj j.1, hj'⟩ : {y : α // y ∈ S.1}) from hwj j.1)) ≫
        colimit.ι (restrict Y S.1) ⟨wj j.1, hj'⟩ :=
    (colimit.w (restrict Y S.1)
      (homOfLE (show j ≤ (⟨wj j.1, hj'⟩ : {y : α // y ∈ S.1}) from hwj j.1))).symm
  have h1 := η.naturality (colimit.ι (restrict Y S.1) j)
  have h2 := θ.naturality (colimit.ι (restrict Y S.1) j)
  dsimp [restrict] at h1 h2 ⊢
  rw [h1, h2, hiota]
  simp only [Functor.map_comp, ← Category.assoc]
  -- (`restrict Y S.1` is `Y` on the subset, so this is the witness `hwspec`, whiskered)
  exact hwspec j.1 =≫ _

variable [Fact κ₂.IsRegular] [IsCardinalAccessibleCategory.{w} C κ₁]
  [F.IsCardinalAccessible κ₁] [G.IsCardinalAccessible κ₁]

/-- **The generation step for equifiers.**  Every object of the equifier is a `κ`-filtered
colimit of `κ`-presentable objects of the equifier. -/
private theorem exists_colimitsOfShape_isCardinalPresentable
    (hF : ∀ a : C, IsCardinalPresentable a κ₁ → IsCardinalPresentable (F.obj a) κ₁)
    (hsharp : κ₁.SharplyLT κ₂) (x : Equifier η θ) :
    ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ₂),
      (Equifier.isCardinalPresentable η θ κ₂).colimitsOfShape J x := by
  classical
  obtain ⟨X, hX⟩ := x
  -- Present `X` as a `λ`-directed colimit of `λ`-presentable objects `Y j`.
  obtain ⟨α, hord, hfa, Y, c, hc, hcpt, hpres⟩ :=
    IsCardinalAccessibleCategory.exists_directed_colimitPresentation κ₁ X
  subst hcpt
  -- For each `j`, a later stage `wj j` where `η` and `θ` agree on `Y j` (`exists_witness`).
  choose wj hwj hwspec using exists_witness hpres hF hc hX
  set wit : α → α → Set α := fun j _ => {wj j} with hwit
  have hwitlt : ∀ j k, HasCardinalLT (wit j k) κ₂ := fun j k =>
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
  have : ∀ S : witnessClosedSubsets κ₁ κ₂ α wit, HasColimit (restrict Y S.1) := fun S =>
    HasCardinalFilteredColimits.hasColimitsOfShape C (κ := κ₁) {y : α // y ∈ S.1} |>.has_colimit _
  -- On a `κ`-small directed subset closed under the witnesses, the colimit of `Y` lies in
  -- the equifier.
  have hkey : ∀ S : witnessClosedSubsets κ₁ κ₂ α wit,
      η.app (colimit (restrict Y S.1)) = θ.app (colimit (restrict Y S.1)) := fun S =>
    app_colimit_restrict_eq (F := F) (G := G) (η := η) (θ := θ) (Y := Y) (wit := wit)
      hwj hwspec (fun j => hwit.symm ▸ Set.mem_singleton (wj j)) S
  -- These subsets form a `κ`-filtered cover of `α`, so `X` is the colimit of their colimits ...
  set 𝒮 := witnessClosedSubsets κ₁ κ₂ α wit with h𝒮
  have hcover := witnessClosedSubsets.exists_mem (wit := wit) hsharp hwitlt
  have : IsCardinalFiltered 𝒮 κ₂ := isCardinalFiltered_witnessClosedSubsets hsharp hwitlt
  have : IsFiltered 𝒮 := isFiltered_of_isCardinalFiltered 𝒮 κ₂
  have hdir : ∀ S T : 𝒮, ∃ R : 𝒮, S.1 ⊆ R.1 ∧ T.1 ⊆ R.1 := fun S T =>
    ⟨IsFiltered.max S T, leOfHom (IsFiltered.leftToMax S T), leOfHom (IsFiltered.rightToMax S T)⟩
  let dia : 𝒮 ⥤ Equifier η θ :=
      lift (DirectedCover.functor Y 𝒮) (by ext S; exact hkey S)
  let coc : Cocone dia :=
    { pt := ⟨c.pt, hX⟩
      ι :=
        { app := fun S => ObjectProperty.homMk ((DirectedCover.cocone Y 𝒮 c).ι.app S)
          naturality := fun S T f => by
            apply (objectProperty η θ).ι.map_injective
            exact ((DirectedCover.cocone Y 𝒮 c).w f).trans (Category.comp_id _).symm } }
  have hcoc : IsColimit coc := by
    refine isColimitOfReflects (proj η θ) ?_
    exact IsColimit.ofIsoColimit (DirectedCover.isColimitCocone c hc hcover hdir)
      (Cocone.ext (Iso.refl _) (fun S => Category.comp_id _))
  -- ... each of which is `κ`-presentable, as a `κ`-small colimit of `λ`-presentable objects.
  have hgenS : ∀ S : 𝒮, Equifier.isCardinalPresentable η θ κ₂ (dia.obj S) := by
    intro S
    have p : (CategoryTheory.isCardinalPresentable C κ₁).ColimitOfShape
        {y : α // y ∈ S.1} (colimit (restrict Y S.1)) :=
      ObjectProperty.ColimitOfShape.mk (P := CategoryTheory.isCardinalPresentable C κ₁)
        ⟨restrict Y S.1, (colimit.cocone (restrict Y S.1)).ι, colimit.isColimit _⟩
        (fun j => hpres j.1)
    exact p.isCardinalPresentable (le_refl _) κ₂ hsharp.le
      (witnessClosedSubsets.hasCardinalLT_arrow S)
  exact ⟨𝒮, inferInstance, inferInstance,
    ⟨ObjectProperty.ColimitOfShape.mk ⟨dia, coc.ι, hcoc⟩ hgenS⟩⟩


variable [F.PreservesCardinalPresentable κ₁]

variable (η θ κ₂) in
/-- Let `C` be `κ₁`-accessible, let `F, G : C ⥤ D` be `κ₁`-accessible, let `F` preserve
`κ₁`-presentable objects, and let `κ₁ ⊲ κ₂`. Then the objects of the equifier of
`η θ : F ⟶ G` that are `κ₂`-presentable in `C` form a `κ₂`-filtered generator. -/
protected lemma isCardinalFilteredGenerator_isCardinalPresentable (hsharp : κ₁.SharplyLT κ₂) :
    (Equifier.isCardinalPresentable η θ κ₂).IsCardinalFilteredGenerator κ₂ := by
  have : IsCardinalAccessibleCategory.{w} C κ₂ := hsharp.isCardinalAccessibleCategory C
  have : F.IsCardinalAccessible κ₂ := Functor.isCardinalAccessible_of_le F hsharp.le
  exact
    { le_isCardinalPresentable := by
        intro x hx
        have : IsCardinalPresentable x.obj κ₂ := hx
        exact isCardinalPresentable_of_obj x
      exists_colimitsOfShape :=
        exists_colimitsOfShape_isCardinalPresentable (fun _ _ => inferInstance) hsharp }

variable (η θ κ₂) in
/-- **Equifiers of accessible functors are accessible.** Let `C` be `κ₁`-accessible, let
`F, G : C ⥤ D` be `κ₁`-accessible, let `F` preserve `κ₁`-presentable objects, and let
`κ₁ ⊲ κ₂`. Then the equifier of `η θ : F ⟶ G` is `κ₂`-accessible. -/
theorem isCardinalAccessibleCategory (hsharp : κ₁.SharplyLT κ₂) :
    IsCardinalAccessibleCategory.{w} (Equifier η θ) κ₂ := by
  have : IsCardinalAccessibleCategory.{w} C κ₂ := hsharp.isCardinalAccessibleCategory C
  have : F.IsCardinalAccessible κ₂ := Functor.isCardinalAccessible_of_le F hsharp.le
  exact
    { toHasCardinalFilteredGenerator :=
        (Equifier.isCardinalFilteredGenerator_isCardinalPresentable η θ κ₂
          hsharp).hasCardinalFilteredGenerator
      toHasCardinalFilteredColimits := inferInstance }

end

/-! ## Without a cardinal -/

/-- **The equifier of two natural transformations between accessible functors between accessible
categories is accessible.** -/
instance isAccessibleCategory [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] :
    IsAccessibleCategory.{w} (Equifier η θ) := by
  obtain ⟨κ₁, _, _, _, -, -, _, _, _, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_pair F G
  obtain ⟨κ₂, _, hsharp⟩ := Cardinal.SharplyLT.exists_of_pair κ₁ κ₁
  exact ⟨κ₂, inferInstance, isCardinalAccessibleCategory η θ κ₂ hsharp.1⟩

/-- The inclusion of the equifier is accessible. -/
instance isAccessible_proj [IsAccessibleCategory.{w} C] [Functor.IsAccessible.{w} F] :
    Functor.IsAccessible.{w} (proj η θ) := by
  obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal F
  obtain ⟨κ, _, h₁, h₂⟩ := Cardinal.SharplyLT.exists_of_pair κ₁ κ₂
  have : HasCardinalFilteredColimits.{w} C κ := HasCardinalFilteredColimits.of_le (C := C) h₁.le
  have : F.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le F h₂.le
  exact Functor.isAccessible_of_isCardinalAccessible _ κ

/-- The functor into the equifier induced by an accessible functor is accessible. -/
instance isAccessible_lift [IsAccessibleCategory.{w} C] [Functor.IsAccessible.{w} F]
    {X : Type u''} [Category.{v''} X] (h : X ⥤ C)
    (H : Functor.whiskerLeft h η = Functor.whiskerLeft h θ) [Functor.IsAccessible.{w} h] :
    Functor.IsAccessible.{w} (lift h H) := by
  obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal F
  obtain ⟨κ₃, _, _⟩ := Functor.IsAccessible.exists_cardinal h
  obtain ⟨κ, _, h₁, h₂, h₃⟩ := Cardinal.SharplyLT.exists_of_triple κ₁ κ₂ κ₃
  have : HasCardinalFilteredColimits.{w} C κ := HasCardinalFilteredColimits.of_le (C := C) h₁.le
  have : F.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le F h₂.le
  have : h.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le h h₃.le
  exact Functor.isAccessible_of_isCardinalAccessible _ κ

end Equifier

end CategoryTheory
