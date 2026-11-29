module

public import Mathlib.CategoryTheory.Inserter.Limits
public import Mathlib.CategoryTheory.Presentable.Uniformization
public import Foundations.CategoryTheory.Inserter.Lift
public import Foundations.CategoryTheory.Limits.DirectedCover
public import Foundations.CategoryTheory.Presentable.SharplyLT.WitnessClosure

/-!
# Inserters of accessible functors are accessible

Let `F, G : C ⥤ D` be functors. If `C` has `κ`-filtered colimits and `F` is `κ`-accessible, the
inserter `Inserter F G` has `κ`-filtered colimits, created by its projection to `C`; the projection
is `κ`-accessible, and so is the functor `Inserter.lift h α` into the inserter induced by a
`κ`-accessible functor `h`. An object `⟨x, ψ⟩` is `κ`-presentable as soon as `x` and `F x` are.

Let `F` and `G` be `λ`-accessible functors on a `λ`-accessible category `C`, with `D` locally
small, let `F` preserve `λ`-presentable objects, and let `λ ⊲ κ` (in the code `κ₁ ⊲ κ₂`). Then
`Inserter F G` is `κ`-accessible (`CategoryTheory.Inserter.isCardinalAccessibleCategory`), and its
objects `⟨x, ψ⟩` with `x` and `F x` `κ`-presentable form a `κ`-filtered generator. The proof is a
direct witness argument. Write `x` as a `λ`-directed colimit of `λ`-presentable objects `Y j`.
Since `F (Y j)` is `λ`-presentable and `G` preserves the colimit, the structure cell
`F (Y j) ⟶ F x ⟶ G x` factors through `G (Y k)` at a later stage `k`, and two such factorizations
agree at a still later stage: the cell is *repaired* at a later stage, and these stages are the
witnesses. The `κ`-small `λ`-directed subsets of the index poset closed under the witnesses
(`Cardinal.SharplyLT.exists_isCardinalFiltered_set_closed₂`) carry the structure cell, so the
colimit over each of them is a `κ`-presentable object of the inserter, and `⟨x, ψ⟩` is their
`κ`-directed colimit (`CategoryTheory.Limits.DirectedCover.isColimitCocone`). By the uniformization
theorem, the inserter of two accessible functors between accessible categories is accessible
(`CategoryTheory.Inserter.isAccessibleCategory`).

The argument is closest to Adámek–Rosický's proof for inserters (2.72), which is also a direct
transfinite construction, but it uses no `λ`-pure morphisms, and it gives the cardinal explicitly:
`κ` works for every `λ ⊲ κ` such that `F` preserves `λ`-presentable objects. Makkai and Paré prove
the more general statement that accessible categories are closed under all small weighted
bilimits (Theorem 5.1.6, and Corollary 5.1.8 for lax limits), through sketches and without control
of the cardinal.

## Main results

* `CategoryTheory.Inserter.isCardinalPresentable_of_obj`: an object `⟨x, ψ⟩` is `κ`-presentable if
  `x` and `F x` are;
* `CategoryTheory.Inserter.isCardinalFilteredGenerator_isCardinalPresentable`: for `κ₁ ⊲ κ₂`,
  the objects `⟨x, ψ⟩` with `x` and `F x` `κ₂`-presentable form a `κ₂`-filtered generator;
* `CategoryTheory.Inserter.isCardinalAccessibleCategory` and
  `CategoryTheory.Inserter.isAccessibleCategory`: the inserter is accessible, with the cardinal and
  without;
* `CategoryTheory.Inserter.isCardinalAccessible_proj`, `CategoryTheory.Inserter.isAccessible_proj`,
  `CategoryTheory.Inserter.isCardinalAccessible_lift`, `CategoryTheory.Inserter.isAccessible_lift`:
  the projection and the induced functors are accessible.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC],
  2.72 (inserters, p. 118) and 2.77 (Limit Theorem, p. 122)
* [M. Makkai, R. Paré, *Accessible Categories: The Foundations of Categorical Model
  Theory*][MakkaiPare1989AccessibleCategories], Theorem 5.1.6 and Corollary 5.1.8
-/

@[expose] public section

universe w v v' v'' u u' u''

namespace CategoryTheory.Inserter

open Limits Cardinal.SharplyLT
open CategoryTheory.Limits.DirectedCover (restrict)

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F G : C ⥤ D}

/-- The inserter is locally small when the ambient category is. -/
instance locallySmall [LocallySmall.{w} C] : LocallySmall.{w} (Inserter F G) where
  hom_small x y := small_of_injective (f := fun (f : x ⟶ y) => f.hom)
    (fun _ _ h => hom_ext h)

/-! ## A fixed cardinal -/

section

variable (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- The inserter of `F` and `G` has `κ`-filtered colimits when `C` has them and `F` is
`κ`-accessible. -/
instance hasCardinalFilteredColimits [HasCardinalFilteredColimits.{w} C κ]
    [F.IsCardinalAccessible κ] : HasCardinalFilteredColimits.{w} (Inserter F G) κ where
  hasColimitsOfShape' J _ _ := by
    have : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The projection of the inserter is `κ`-accessible. -/
instance isCardinalAccessible_proj [HasCardinalFilteredColimits.{w} C κ]
    [F.IsCardinalAccessible κ] : (proj F G).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- The functor into the inserter induced by a `κ`-accessible functor `h` together with a
natural transformation `h ⋙ F ⟶ h ⋙ G` is `κ`-accessible. -/
instance isCardinalAccessible_lift [HasCardinalFilteredColimits.{w} C κ]
    [F.IsCardinalAccessible κ] {X : Type*} [Category X] (h : X ⥤ C) (α : h ⋙ F ⟶ h ⋙ G)
    [h.IsCardinalAccessible κ] : (lift h α).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have hh : PreservesColimitsOfShape J h := h.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have : PreservesColimitsOfShape J (lift h α ⋙ proj F G) := hh
    exact preservesColimitsOfShape_of_reflects_of_preserves (lift h α) (proj F G)

variable {κ}

/-- An object `⟨x, ψ⟩` of the inserter is `κ`-presentable as soon as `x` is `κ`-presentable
in `C` and `F x` is `κ`-presentable in `D`. -/
lemma isCardinalPresentable_of_obj [HasCardinalFilteredColimits.{w} C κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] (x : Inserter F G)
    [IsCardinalPresentable x.obj κ] [IsCardinalPresentable (F.obj x.obj) κ] :
    IsCardinalPresentable x κ := by
  constructor
  intro J _ _
  have : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
  have hFJ : PreservesColimitsOfShape J F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have hGJ : PreservesColimitsOfShape J G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  constructor
  intro K
  constructor
  intro c hc
  have hfilt := isFiltered_of_isCardinalFiltered J κ
  have hcC : IsColimit ((proj F G).mapCocone c) := isColimitOfPreserves (proj F G) hc
  have hcG : IsColimit ((proj F G ⋙ G).mapCocone c) := isColimitOfPreserves G hcC
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩
  · intro f
    obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcC f.hom
    have hg' : g ≫ (c.ι.app j).hom = f.hom := hg
    -- the compatibility square holds after moving to a later stage
    have key : (x.hom ≫ G.map g) ≫ ((proj F G ⋙ G).mapCocone c).ι.app j
        = (F.map g ≫ (K.obj j).hom) ≫ ((proj F G ⋙ G).mapCocone c).ι.app j := by
      have h1 := f.comm.symm
      have h2 := (c.ι.app j).comm.symm
      dsimp at h1 h2
      simp only [Functor.mapCocone_ι_app, Functor.comp_map, proj_map]
      rw [Category.assoc, ← G.map_comp, hg', h1, Category.assoc, h2, ← Category.assoc,
        ← F.map_comp, hg']
    obtain ⟨k, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcG
      (x.hom ≫ G.map g) (F.map g ≫ (K.obj j).hom) key
    simp only [Functor.comp_map, proj_map] at hu
    refine ⟨k, ⟨g ≫ (K.map u).hom, ?_⟩, ?_⟩
    · have hw := (K.map u).comm.symm
      rw [G.map_comp, ← Category.assoc, hu, Category.assoc, hw, ← Category.assoc,
        ← F.map_comp]
    · apply hom_ext
      dsimp
      rw [Category.assoc]
      have := c.w u
      have h3 : (K.map u).hom ≫ (c.ι.app k).hom = (c.ι.app j).hom := by
        rw [← comp_hom, this]
      rw [h3]
      exact hg'.symm
  · intro j p q h
    have hb : p.hom ≫ ((proj F G).mapCocone c).ι.app j
        = q.hom ≫ ((proj F G).mapCocone c).ι.app j := Hom.ext_iff.mp h
    obtain ⟨k, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcC p.hom q.hom hb
    exact ⟨k, u, hom_ext hu⟩

variable (F G κ) in
/-- The objects `⟨x, ψ⟩` of the inserter such that `x` is `κ`-presentable in `C` and `F x` is
`κ`-presentable in `D`. -/
protected def isCardinalPresentable : ObjectProperty (Inserter F G) :=
  fun x => IsCardinalPresentable x.obj κ ∧ IsCardinalPresentable (F.obj x.obj) κ

/-- Transport of an inserter object along an isomorphism of the underlying object. -/
private def transport {x : Inserter F G} {y : C} (e : x.obj ≅ y) : Inserter F G :=
  { obj := y, hom := F.map e.inv ≫ x.hom ≫ G.map e.hom }

/-- The objects `⟨x, ψ⟩` with `x` and `F x` `κ`-presentable form an essentially small family. -/
instance essentiallySmall_isCardinalPresentable [LocallySmall.{w} D]
    [ObjectProperty.EssentiallySmall.{w} (CategoryTheory.isCardinalPresentable C κ)] :
    ObjectProperty.EssentiallySmall.{w} (Inserter.isCardinalPresentable F G κ) := by
  obtain ⟨Q₀, _, -, hle⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le.{w}
      (CategoryTheory.isCardinalPresentable C κ)
  refine ⟨fun z => Q₀ z.obj, ?_, ?_⟩
  · have : Small.{w} (Σ (x : Subtype Q₀), (F.obj x.1 ⟶ G.obj x.1)) := inferInstance
    exact small_of_injective
      (f := fun (z : Subtype (fun z : Inserter F G => Q₀ z.obj)) =>
        (⟨⟨z.1.obj, z.2⟩, z.1.hom⟩ : Σ (x : Subtype Q₀), (F.obj x.1 ⟶ G.obj x.1)))
      (by rintro ⟨@⟨a, ca⟩, ha⟩ ⟨@⟨b, cb⟩, hb⟩ h
          simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1
          obtain rfl : ca = cb := eq_of_heq h2
          rfl)
  · rintro x ⟨hx, -⟩
    obtain ⟨y, hy, ⟨e⟩⟩ := hle x.obj hx
    exact ⟨transport e, hy, ⟨mkIso (E' := transport e) e (by simp [transport])⟩⟩

end

/-! ## The witness argument -/

section

variable {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular]

/-- **The unary witness.**  The composite `F (Y j) ⟶ F X ⟶ G X` of the structure cell with
a colimit inclusion factors through some stage of the diagram. -/
private lemma exists_cellStage [G.IsCardinalAccessible κ₁] {α : Type w} [Preorder α]
    [IsCardinalFiltered α κ₁] {Y : α ⥤ C}
    (hpres : ∀ j, IsCardinalPresentable (Y.obj j) κ₁)
    (hF : ∀ a : C, IsCardinalPresentable a κ₁ → IsCardinalPresentable (F.obj a) κ₁)
    {c : Cocone Y} (hc : IsColimit c) (psi : F.obj c.pt ⟶ G.obj c.pt) (j : α) :
    ∃ (k : α) (chi : F.obj (Y.obj j) ⟶ G.obj (Y.obj k)),
      chi ≫ G.map (c.ι.app k) = F.map (c.ι.app j) ≫ psi := by
  have : PreservesColimitsOfShape α G := G.preservesColimitsOfShape_of_isCardinalAccessible κ₁ α
  have hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  have : IsCardinalPresentable (F.obj (Y.obj j)) κ₁ := hF _ (hpres j)
  obtain ⟨k, chi, hchi⟩ := IsCardinalPresentable.exists_hom_of_isColimit (κ := κ₁) hcG
    (F.map (c.ι.app j) ≫ psi)
  exact ⟨k, chi, hchi⟩

/-- **The binary witness.**  For `j ≤ k`, the cell `χ k` precomposed with `F (Y (j ≤ k))`
and the cell `χ j` agree at some later stage. -/
private lemma exists_pairStage [G.IsCardinalAccessible κ₁] {α : Type w} [Preorder α]
    [IsCardinalFiltered α κ₁] {Y : α ⥤ C}
    (hpres : ∀ j, IsCardinalPresentable (Y.obj j) κ₁)
    (hF : ∀ a : C, IsCardinalPresentable a κ₁ → IsCardinalPresentable (F.obj a) κ₁)
    {c : Cocone Y} (hc : IsColimit c) (psi : F.obj c.pt ⟶ G.obj c.pt)
    (st : α → α) (chi : ∀ j, F.obj (Y.obj j) ⟶ G.obj (Y.obj (st j)))
    (hchi : ∀ j, chi j ≫ G.map (c.ι.app (st j)) = F.map (c.ι.app j) ≫ psi) (j k : α) :
    ∃ q : α, ∀ h : j ≤ k, ∃ (h1 : st j ≤ q) (h2 : st k ≤ q),
      F.map (Y.map (homOfLE h)) ≫ chi k ≫ G.map (Y.map (homOfLE h2))
        = chi j ≫ G.map (Y.map (homOfLE h1)) := by
  have hfil : IsFiltered α := isFiltered_of_isCardinalFiltered α κ₁
  by_cases h : j ≤ k
  · have : PreservesColimitsOfShape α G := G.preservesColimitsOfShape_of_isCardinalAccessible κ₁ α
    have hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
    have : IsCardinalPresentable (F.obj (Y.obj j)) κ₁ := hF _ (hpres j)
    obtain ⟨q, u, v, huv⟩ := IsCardinalPresentable.exists_eq_of_isColimit (κ := κ₁) hcG
      (F.map (Y.map (homOfLE h)) ≫ chi k) (chi j) (by
        dsimp
        rw [Category.assoc, hchi k, ← Category.assoc, ← F.map_comp, c.w, hchi j])
    refine ⟨q, fun _ => ⟨leOfHom v, leOfHom u, ?_⟩⟩
    rw [Subsingleton.elim (homOfLE (leOfHom u)) u, Subsingleton.elim (homOfLE (leOfHom v)) v,
      Subsingleton.elim (homOfLE _) (homOfLE h)]
    rw [Category.assoc] at huv
    exact huv
  · exact ⟨(IsFiltered.nonempty (C := α)).some, fun h' => absurd h' h⟩

/-- Naturality of the cocone `cocCell` on a `κ`-small `λ`-directed subset `S`. -/
private lemma cocCell_naturality {α : Type w} [PartialOrder α] {Y : α ⥤ C}
    (st : α → α) (chi : ∀ j, F.obj (Y.obj j) ⟶ G.obj (Y.obj (st j)))
    (q : α → α → α)
    (hq : ∀ j k (h : j ≤ k), ∃ (h1 : st j ≤ q j k) (h2 : st k ≤ q j k),
      F.map (Y.map (homOfLE h)) ≫ chi k ≫ G.map (Y.map (homOfLE h2))
        = chi j ≫ G.map (Y.map (homOfLE h1)))
    {wit : α → α → Set α} (S : witnessClosedSubsets κ₁ κ₂ α wit)
    (hstS : ∀ {j : α}, j ∈ S.1 → st j ∈ S.1)
    (hqS : ∀ {j k : α}, j ∈ S.1 → k ∈ S.1 → q j k ∈ S.1) [HasColimit (restrict Y S.1)]
    {j k : {y : α // y ∈ S.1}} (f : j ⟶ k) :
    (restrict Y S.1 ⋙ F).map f ≫
        (chi k.1 ≫ G.map (colimit.ι (restrict Y S.1) ⟨st k.1, hstS k.2⟩)) =
      (chi j.1 ≫ G.map (colimit.ι (restrict Y S.1) ⟨st j.1, hstS j.2⟩)) ≫ 𝟙 _ := by
  obtain ⟨h1, h2, heq⟩ := hq j.1 k.1 (leOfHom f)
  have hqmem : q j.1 k.1 ∈ S.1 := hqS j.2 k.2
  -- The inclusions at the stages `st j`, `st k` factor through the one at `q j k`.
  have hw : ∀ {a : α} (ha : a ∈ S.1) (h : a ≤ q j.1 k.1),
      G.map (colimit.ι (restrict Y S.1) ⟨a, ha⟩) =
        G.map (Y.map (homOfLE h)) ≫ G.map (colimit.ι (restrict Y S.1) ⟨_, hqmem⟩) := by
    intro a ha h
    rw [← G.map_comp, ← colimit.w (restrict Y S.1)
      (homOfLE (show (⟨a, ha⟩ : {y : α // y ∈ S.1}) ≤ ⟨_, hqmem⟩ from h))]
    rfl
  rw [Category.comp_id, hw (hstS j.2) h1, hw (hstS k.2) h2]
  exact (reassoc_of% heq) _

/-- The cocone on `restrict Y S.1 ⋙ F` defining the structure cell on a partial colimit. -/
private noncomputable def cocCell {α : Type w} [PartialOrder α] {Y : α ⥤ C}
    (st : α → α) (chi : ∀ j, F.obj (Y.obj j) ⟶ G.obj (Y.obj (st j)))
    (q : α → α → α)
    (hq : ∀ j k (h : j ≤ k), ∃ (h1 : st j ≤ q j k) (h2 : st k ≤ q j k),
      F.map (Y.map (homOfLE h)) ≫ chi k ≫ G.map (Y.map (homOfLE h2))
        = chi j ≫ G.map (Y.map (homOfLE h1)))
    {wit : α → α → Set α} (S : witnessClosedSubsets κ₁ κ₂ α wit)
    (hstS : ∀ {j : α}, j ∈ S.1 → st j ∈ S.1)
    (hqS : ∀ {j k : α}, j ∈ S.1 → k ∈ S.1 → q j k ∈ S.1)
    [HasColimit (restrict Y S.1)] : Cocone (restrict Y S.1 ⋙ F) where
  pt := G.obj (colimit (restrict Y S.1))
  ι :=
    { app := fun j => chi j.1 ≫ G.map (colimit.ι (restrict Y S.1) ⟨st j.1, hstS j.2⟩)
      naturality := fun _ _ f => cocCell_naturality st chi q hq S hstS hqS f }

/-- Naturality of the partial structure cells across inclusions `S ≤ T` of `κ`-small
`λ`-directed subsets. -/
private lemma partialCell_naturality {α : Type w} [PartialOrder α]
    {Y : α ⥤ C} (st : α → α) (chi : ∀ j, F.obj (Y.obj j) ⟶ G.obj (Y.obj (st j)))
    (q : α → α → α)
    (hq : ∀ j k (h : j ≤ k), ∃ (h1 : st j ≤ q j k) (h2 : st k ≤ q j k),
      F.map (Y.map (homOfLE h)) ≫ chi k ≫ G.map (Y.map (homOfLE h2))
        = chi j ≫ G.map (Y.map (homOfLE h1)))
    {wit : α → α → Set α}
    (hstS : ∀ (S : witnessClosedSubsets κ₁ κ₂ α wit) {j : α}, j ∈ S.1 → st j ∈ S.1)
    (hqS : ∀ (S : witnessClosedSubsets κ₁ κ₂ α wit) {j k : α}, j ∈ S.1 → k ∈ S.1 → q j k ∈ S.1)
    [∀ S : witnessClosedSubsets κ₁ κ₂ α wit, HasColimit (restrict Y S.1)]
    (hFS : ∀ S : witnessClosedSubsets κ₁ κ₂ α wit, PreservesColimitsOfShape {y : α // y ∈ S.1} F)
    {S T : witnessClosedSubsets κ₁ κ₂ α wit} (f : S ⟶ T) :
    let cell := fun U =>
      (isColimitOfPreserves F (colimit.isColimit (restrict Y U.1))).desc
        (cocCell st chi q hq U (hstS U) (hqS U))
    F.map ((DirectedCover.functor Y (witnessClosedSubsets κ₁ κ₂ α wit)).map f) ≫ cell T =
      cell S ≫ G.map ((DirectedCover.functor Y (witnessClosedSubsets κ₁ κ₂ α wit)).map f) := by
  intro cell
  have hcell : ∀ (U : witnessClosedSubsets κ₁ κ₂ α wit) (j : {y : α // y ∈ U.1}),
      F.map (colimit.ι (restrict Y U.1) j) ≫ cell U =
        chi j.1 ≫ G.map (colimit.ι (restrict Y U.1) ⟨st j.1, hstS U j.2⟩) :=
    fun U j =>
      (isColimitOfPreserves F (colimit.isColimit (restrict Y U.1))).fac
        (cocCell st chi q hq U (hstS U) (hqS U)) j
  have : PreservesColimitsOfShape {y : α // y ∈ S.1} F := hFS S
  refine (isColimitOfPreserves F (colimit.isColimit (restrict Y S.1))).hom_ext ?_
  intro j
  have hjT : j.1 ∈ T.1 := (leOfHom f) j.2
  simp only [Functor.mapCocone_ι_app, colimit.cocone_ι]
  -- Both sides restrict to `chi j ≫ G.map (colimit.ι _ ⟨st j, _⟩)` at `T`. The objects of
  -- `DirectedCover.functor` are colimits only up to unfolding, so the steps are composed as terms.
  have hF : F.map (colimit.ι (restrict Y S.1) j) ≫
      F.map ((DirectedCover.functor Y (witnessClosedSubsets κ₁ κ₂ α wit)).map f) =
      F.map (colimit.ι (restrict Y T.1) ⟨j.1, hjT⟩) :=
    (F.map_comp _ _).symm.trans congr(F.map $(DirectedCover.ι_functor_map Y _ f j))
  have hG : G.map (colimit.ι (restrict Y S.1) ⟨st j.1, hstS S j.2⟩) ≫
      G.map ((DirectedCover.functor Y (witnessClosedSubsets κ₁ κ₂ α wit)).map f) =
      G.map (colimit.ι (restrict Y T.1) ⟨st j.1, (leOfHom f) (hstS S j.2)⟩) :=
    (G.map_comp _ _).symm.trans
      congr(G.map $(DirectedCover.ι_functor_map Y _ f ⟨st j.1, hstS S j.2⟩))
  exact ((Category.assoc _ _ _).symm.trans ((hF =≫ cell T).trans (hcell T ⟨j.1, hjT⟩))).trans
    ((Category.assoc _ _ _).symm.trans ((hcell S j =≫ _).trans
      ((Category.assoc _ _ _).trans (chi j.1 ≫= hG)))).symm

/-- Compatibility of the partial structure cell at `S` with the cover cocone inclusion into `c`. -/
private lemma partialCell_compat {α : Type w} [PartialOrder α]
    {Y : α ⥤ C} {c : Cocone Y} (psi : F.obj c.pt ⟶ G.obj c.pt)
    (st : α → α) (chi : ∀ j, F.obj (Y.obj j) ⟶ G.obj (Y.obj (st j)))
    (hchi : ∀ j, chi j ≫ G.map (c.ι.app (st j)) = F.map (c.ι.app j) ≫ psi)
    (q : α → α → α)
    (hq : ∀ j k (h : j ≤ k), ∃ (h1 : st j ≤ q j k) (h2 : st k ≤ q j k),
      F.map (Y.map (homOfLE h)) ≫ chi k ≫ G.map (Y.map (homOfLE h2))
        = chi j ≫ G.map (Y.map (homOfLE h1)))
    {wit : α → α → Set α} (S : witnessClosedSubsets κ₁ κ₂ α wit)
    (hstS : ∀ {j : α}, j ∈ S.1 → st j ∈ S.1)
    (hqS : ∀ {j k : α}, j ∈ S.1 → k ∈ S.1 → q j k ∈ S.1)
    [∀ U : witnessClosedSubsets κ₁ κ₂ α wit, HasColimit (restrict Y U.1)]
    (hFS : PreservesColimitsOfShape {y : α // y ∈ S.1} F) :
    (isColimitOfPreserves F (colimit.isColimit (restrict Y S.1))).desc
        (cocCell st chi q hq S hstS hqS) ≫
      G.map ((DirectedCover.cocone Y (witnessClosedSubsets κ₁ κ₂ α wit) c).ι.app S) =
      F.map ((DirectedCover.cocone Y (witnessClosedSubsets κ₁ κ₂ α wit) c).ι.app S) ≫ psi := by
  let cellS := (isColimitOfPreserves F (colimit.isColimit (restrict Y S.1))).desc
    (cocCell st chi q hq S hstS hqS)
  have hcell : ∀ j : {y : α // y ∈ S.1},
      F.map (colimit.ι (restrict Y S.1) j) ≫ cellS =
        chi j.1 ≫ G.map (colimit.ι (restrict Y S.1) ⟨st j.1, hstS j.2⟩) :=
    fun j =>
      (isColimitOfPreserves F (colimit.isColimit (restrict Y S.1))).fac
        (cocCell st chi q hq S hstS hqS) j
  refine (isColimitOfPreserves F (colimit.isColimit (restrict Y S.1))).hom_ext ?_
  intro j
  simp only [Functor.mapCocone_ι_app, colimit.cocone_ι]
  -- Both sides restrict to `F.map (c.ι.app j) ≫ psi`, through the witness `chi j`.
  have hG : G.map (colimit.ι (restrict Y S.1) ⟨st j.1, hstS j.2⟩) ≫
      G.map ((DirectedCover.cocone Y (witnessClosedSubsets κ₁ κ₂ α wit) c).ι.app S) =
      G.map (c.ι.app (st j.1)) :=
    (G.map_comp _ _).symm.trans
      congr(G.map $(DirectedCover.ι_cocone_ι_app Y (witnessClosedSubsets κ₁ κ₂ α wit) c S
        ⟨st j.1, hstS j.2⟩))
  have hF : F.map (colimit.ι (restrict Y S.1) j) ≫
      F.map ((DirectedCover.cocone Y (witnessClosedSubsets κ₁ κ₂ α wit) c).ι.app S) =
      F.map (c.ι.app j.1) :=
    (F.map_comp _ _).symm.trans
      congr(F.map $(DirectedCover.ι_cocone_ι_app Y (witnessClosedSubsets κ₁ κ₂ α wit) c S j))
  exact ((Category.assoc _ _ _).symm.trans ((hcell j =≫ _).trans
      ((Category.assoc _ _ _).trans ((chi j.1 ≫= hG).trans (hchi j.1))))).trans
    ((Category.assoc _ _ _).symm.trans (hF =≫ psi)).symm

/-- Lifting an isomorphism of underlying colimit cocones to show `⟨cU.pt, psi⟩` is a colimit
of `Inserter.lift (DirectedCover.functor Y 𝒮) cellNat` in `Inserter F G`. -/
private noncomputable def isColimitPartialInsCocone {α : Type w} [PartialOrder α] {Y : α ⥤ C}
    {wit : α → α → Set α}
    [∀ S : witnessClosedSubsets κ₁ κ₂ α wit, HasColimit (restrict Y S.1)]
    (cellNat : DirectedCover.functor Y (witnessClosedSubsets κ₁ κ₂ α wit) ⋙ F ⟶
      DirectedCover.functor Y (witnessClosedSubsets κ₁ κ₂ α wit) ⋙ G)
    (cU : Cocone (DirectedCover.functor Y (witnessClosedSubsets κ₁ κ₂ α wit)))
    (hcU : IsColimit cU) (psi : F.obj cU.pt ⟶ G.obj cU.pt)
    [PreservesColimitsOfShape (witnessClosedSubsets κ₁ κ₂ α wit : Type w) F]
    (hcompat : ∀ S, cellNat.app S ≫ G.map (cU.ι.app S) = F.map (cU.ι.app S) ≫ psi) :
    IsColimit
      ({ pt := mk (obj := cU.pt) psi
         ι :=
           { app := fun S => ⟨cU.ι.app S, (hcompat S).symm⟩
             naturality := fun S T f => by
               ext
               exact (comp_hom _ _).trans
                 ((cU.w f).trans (Category.comp_id _).symm) } } :
        Cocone (lift (DirectedCover.functor Y _) cellNat)) := by
  let K := lift (DirectedCover.functor Y (witnessClosedSubsets κ₁ κ₂ α wit)) cellNat
  let cUK : Cocone (K ⋙ proj F G) := cU
  have hcUK : IsColimit cUK := hcU
  have hcellEq : (coconeOfPreserves hcUK).pt.hom = psi := by
    refine (isColimitOfPreserves F hcUK).hom_ext ?_
    intro S
    rw [Functor.mapCocone_ι_app, map_ι_coconeOfPreserves_pt_hom hcUK S]
    exact hcompat S
  exact IsColimit.ofIsoColimit (isColimitCoconeOfPreserves hcUK)
    (Cocone.ext (mkIso (Iso.refl _) (by simp [hcellEq]))
      (fun S => by ext; exact Category.comp_id _))

variable [Fact κ₂.IsRegular] [IsCardinalAccessibleCategory.{w} C κ₁]
  [F.IsCardinalAccessible κ₁] [G.IsCardinalAccessible κ₁]

/-- The colimit of a diagram of `κ₁`-presentable objects over a witness-closed subset, and its image
under `F`, are `κ₂`-presentable. -/
private lemma isCardinalPresentable_colimit_restrict [LocallySmall.{w} D] {α : Type w}
    [PartialOrder α] {Y : α ⥤ C}
    (hpres : ∀ j, IsCardinalPresentable (Y.obj j) κ₁)
    (hF : ∀ a : C, IsCardinalPresentable a κ₁ → IsCardinalPresentable (F.obj a) κ₁)
    (hsharp : κ₁.SharplyLT κ₂) {wit : α → α → Set α} (S : witnessClosedSubsets κ₁ κ₂ α wit)
    [HasColimit (restrict Y S.1)] :
    IsCardinalPresentable (colimit (restrict Y S.1)) κ₂ ∧
      IsCardinalPresentable (F.obj (colimit (restrict Y S.1))) κ₂ := by
  have : PreservesColimitsOfShape {y : α // y ∈ S.1} F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible κ₁ _
  constructor
  · have p : (CategoryTheory.isCardinalPresentable C κ₁).ColimitOfShape
        {y : α // y ∈ S.1} (colimit (restrict Y S.1)) :=
      ObjectProperty.ColimitOfShape.mk (P := CategoryTheory.isCardinalPresentable C κ₁)
        ⟨restrict Y S.1, (colimit.cocone (restrict Y S.1)).ι, colimit.isColimit _⟩
        (fun j => hpres j.1)
    exact p.isCardinalPresentable (le_refl _) κ₂ hsharp.le
      (witnessClosedSubsets.hasCardinalLT_arrow S)
  · have p : (CategoryTheory.isCardinalPresentable D κ₁).ColimitOfShape
        {y : α // y ∈ S.1} (F.obj (colimit (restrict Y S.1))) :=
      ObjectProperty.ColimitOfShape.mk (P := CategoryTheory.isCardinalPresentable D κ₁)
        ⟨restrict Y S.1 ⋙ F, (F.mapCocone (colimit.cocone (restrict Y S.1))).ι,
          isColimitOfPreserves F (colimit.isColimit (restrict Y S.1))⟩
        (fun j => hF _ (hpres j.1))
    exact p.isCardinalPresentable (le_refl _) κ₂ hsharp.le
      (witnessClosedSubsets.hasCardinalLT_arrow S)

/-- **The generation step for inserters.**  Every object of the inserter is a `κ`-filtered
colimit of `κ`-presentable objects of the inserter. -/
private theorem exists_colimitsOfShape_isCardinalPresentable [LocallySmall.{w} D]
    (hF : ∀ a : C, IsCardinalPresentable a κ₁ → IsCardinalPresentable (F.obj a) κ₁)
    (hsharp : κ₁.SharplyLT κ₂) (x : Inserter F G) :
    ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ₂),
      (Inserter.isCardinalPresentable F G κ₂).colimitsOfShape J x := by
  classical
  -- Present the underlying object as a `λ`-directed colimit, and choose the witnesses.
  obtain @⟨X, psi⟩ := x
  obtain ⟨α, hord, hfa, Y, c, hc, hcpt, hpres⟩ :=
    IsCardinalAccessibleCategory.exists_directed_colimitPresentation κ₁ X
  subst hcpt
  choose st chi hchi using exists_cellStage hpres hF hc psi
  choose q hq using exists_pairStage hpres hF hc psi st chi hchi
  set wit : α → α → Set α := fun j k => {st j, st k, q j k} with hwitdef
  have hwitlt : ∀ j k, HasCardinalLT (wit j k) κ₂ := fun j k =>
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
  -- The `κ`-small `λ`-directed subsets closed under the witnesses, and their colimits.
  set 𝒮 := witnessClosedSubsets κ₁ κ₂ α wit with h𝒮
  have : ∀ S : 𝒮, HasColimit (restrict Y S.1) := fun S =>
    HasCardinalFilteredColimits.hasColimitsOfShape C (κ := κ₁) {y : α // y ∈ S.1} |>.has_colimit _
  have hstS : ∀ (S : 𝒮) {j : α}, j ∈ S.1 → st j ∈ S.1 := fun S {j} hj =>
    witnessClosedSubsets.wit_subset S hj hj (by simp [hwitdef])
  have hqS : ∀ (S : 𝒮) {j k : α}, j ∈ S.1 → k ∈ S.1 → q j k ∈ S.1 := fun S {j k} hj hk =>
    witnessClosedSubsets.wit_subset S hj hk (by simp [hwitdef])
  have hFS : ∀ S : 𝒮, PreservesColimitsOfShape {y : α // y ∈ S.1} F := fun S =>
    F.preservesColimitsOfShape_of_isCardinalAccessible κ₁ _
  -- The structure cells on the partial colimits, natural in the subset.
  let cell : ∀ S : 𝒮, F.obj (colimit (restrict Y S.1)) ⟶ G.obj (colimit (restrict Y S.1)) :=
    fun S => (isColimitOfPreserves F (colimit.isColimit (restrict Y S.1))).desc
      (cocCell st chi q hq S (hstS S) (hqS S))
  let cellNat : DirectedCover.functor Y 𝒮 ⋙ F ⟶ DirectedCover.functor Y 𝒮 ⋙ G :=
    { app := fun S => cell S
      naturality := fun _ _ f => partialCell_naturality st chi q hq hstS hqS hFS f }
  let K : 𝒮 ⥤ Inserter F G := lift (DirectedCover.functor Y 𝒮) cellNat
  -- The partial colimits cover `X` along a `κ`-filtered family, compatibly with `psi`.
  let cU := DirectedCover.cocone Y 𝒮 c
  have : IsCardinalFiltered 𝒮 κ₂ := isCardinalFiltered_witnessClosedSubsets hsharp hwitlt
  have : IsFiltered 𝒮 := isFiltered_of_isCardinalFiltered 𝒮 κ₂
  have hcU : IsColimit cU :=
    DirectedCover.isColimitCocone c hc (witnessClosedSubsets.exists_mem hsharp hwitlt)
      (fun S T => ⟨IsFiltered.max S T, leOfHom (IsFiltered.leftToMax S T),
        leOfHom (IsFiltered.rightToMax S T)⟩)
  have : IsCardinalFiltered 𝒮 κ₁ := IsCardinalFiltered.of_le 𝒮 (κ := κ₂) hsharp.le
  have : PreservesColimitsOfShape (𝒮 : Type w) F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible κ₁ _
  have hcompat : ∀ S : 𝒮, cell S ≫ G.map (cU.ι.app S) = F.map (cU.ι.app S) ≫ psi :=
    fun S => partialCell_compat psi st chi hchi q hq S (hstS S) (hqS S) (hFS S)
  -- Each partial colimit, and its image under `F`, is `κ`-presentable.
  have hgenS (S : 𝒮) : Inserter.isCardinalPresentable F G κ₂ (K.obj S) :=
    isCardinalPresentable_colimit_restrict hpres hF hsharp S
  exact ⟨𝒮, inferInstance, inferInstance,
    ⟨ObjectProperty.ColimitOfShape.mk
      ⟨K, _, isColimitPartialInsCocone cellNat cU hcU psi hcompat⟩ hgenS⟩⟩



variable [LocallySmall.{w} D] [F.PreservesCardinalPresentable κ₁]

variable (F G κ₂) in
/-- Let `C` be `κ₁`-accessible, let `F, G : C ⥤ D` be `κ₁`-accessible, with `D` locally small,
let `F` preserve `κ₁`-presentable objects, and let `κ₁ ⊲ κ₂`. Then the objects `⟨x, ψ⟩` of the
inserter with `x` and `F x` `κ₂`-presentable form a `κ₂`-filtered generator. -/
protected lemma isCardinalFilteredGenerator_isCardinalPresentable (hsharp : κ₁.SharplyLT κ₂) :
    (Inserter.isCardinalPresentable F G κ₂).IsCardinalFilteredGenerator κ₂ := by
  have : IsCardinalAccessibleCategory.{w} C κ₂ := hsharp.isCardinalAccessibleCategory C
  have : F.IsCardinalAccessible κ₂ := Functor.isCardinalAccessible_of_le F hsharp.le
  have : G.IsCardinalAccessible κ₂ := Functor.isCardinalAccessible_of_le G hsharp.le
  exact
    { le_isCardinalPresentable := by
        rintro x ⟨h₁, h₂⟩
        exact isCardinalPresentable_of_obj x
      exists_colimitsOfShape :=
        exists_colimitsOfShape_isCardinalPresentable (fun _ _ => inferInstance) hsharp }

variable (F G κ₂) in
/-- **Inserters of accessible functors are accessible.** Let `C` be `κ₁`-accessible, let
`F, G : C ⥤ D` be `κ₁`-accessible, with `D` locally small, let `F` preserve `κ₁`-presentable
objects, and let `κ₁ ⊲ κ₂`. Then `Inserter F G` is `κ₂`-accessible. -/
theorem isCardinalAccessibleCategory (hsharp : κ₁.SharplyLT κ₂) :
    IsCardinalAccessibleCategory.{w} (Inserter F G) κ₂ := by
  have : IsCardinalAccessibleCategory.{w} C κ₂ := hsharp.isCardinalAccessibleCategory C
  have : F.IsCardinalAccessible κ₂ := Functor.isCardinalAccessible_of_le F hsharp.le
  exact
    { toHasCardinalFilteredGenerator :=
        (Inserter.isCardinalFilteredGenerator_isCardinalPresentable F G κ₂
          hsharp).hasCardinalFilteredGenerator
      toHasCardinalFilteredColimits := inferInstance }

end

/-! ## Without a cardinal -/

/-- **The inserter of two accessible functors between accessible categories is accessible.** -/
instance isAccessibleCategory [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] :
    IsAccessibleCategory.{w} (Inserter F G) := by
  obtain ⟨κ₁, _, _, _, -, -, _, _, _, -⟩ :=
    IsCardinalAccessibleCategory.uniformization_pair F G
  obtain ⟨κ₂, _, hsharp⟩ := Cardinal.SharplyLT.exists_of_pair κ₁ κ₁
  exact ⟨κ₂, inferInstance, isCardinalAccessibleCategory F G κ₂ hsharp.1⟩

/-- The projection of the inserter is accessible. -/
instance isAccessible_proj [IsAccessibleCategory.{w} C] [Functor.IsAccessible.{w} F] :
    Functor.IsAccessible.{w} (proj F G) := by
  obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal F
  obtain ⟨κ, _, h₁, h₂⟩ := Cardinal.SharplyLT.exists_of_pair κ₁ κ₂
  have : HasCardinalFilteredColimits.{w} C κ := HasCardinalFilteredColimits.of_le (C := C) h₁.le
  have : F.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le F h₂.le
  exact Functor.isAccessible_of_isCardinalAccessible _ κ

/-- The functor into the inserter induced by an accessible functor is accessible. -/
instance isAccessible_lift [IsAccessibleCategory.{w} C] [Functor.IsAccessible.{w} F]
    {X : Type u''} [Category.{v''} X] (h : X ⥤ C) (α : h ⋙ F ⟶ h ⋙ G)
    [Functor.IsAccessible.{w} h] : Functor.IsAccessible.{w} (lift h α) := by
  obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal F
  obtain ⟨κ₃, _, _⟩ := Functor.IsAccessible.exists_cardinal h
  obtain ⟨κ, _, h₁, h₂, h₃⟩ := Cardinal.SharplyLT.exists_of_triple κ₁ κ₂ κ₃
  have : HasCardinalFilteredColimits.{w} C κ := HasCardinalFilteredColimits.of_le (C := C) h₁.le
  have : F.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le F h₂.le
  have : h.IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le h h₃.le
  exact Functor.isAccessible_of_isCardinalAccessible _ κ

end CategoryTheory.Inserter
