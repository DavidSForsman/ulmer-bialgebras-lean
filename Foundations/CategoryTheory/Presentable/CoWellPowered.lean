module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Foundations.CategoryTheory.Presentable.Collapsing
public import Foundations.CategoryTheory.Presentable.PresentableModel

/-!
# Accessible categories with pushouts are co-well-powered

An accessible category with pushouts is co-well-powered: every object has only a small set of
quotients. Let `C` be `κ`-accessible with pushouts, and let `e : K ⟶ L` be an epimorphism out of
a `κ`-presentable object. Attach to `e` the set of collapsing data that support it: the
quadruples `(P, R, a : K ⟶ P, t : P ⟶ R)` with `P` and `R` `κ`-presentable and `t` an
`a`-collapsing morphism (`CategoryTheory.Collapsing`) such that `a ≫ t` factors `e`. Since the
`κ`-presentable objects form an essentially small family and `C` is locally small, these sets
range over a small type. If every collapsing datum for `e` is one for `e' : K ⟶ L'`, then `e'`
factors through `e`: along a presentation of `e` under `K`
(`CategoryTheory.UnderPresentation`) each stage has a collapsing transition morphism
(`CategoryTheory.UnderPresentation.exists_collapsing_map`), and the factorizations of `e'` that
these give agree on the stages and form a cocone. Applied in both directions, this shows that
the set of collapsing data determines the quotient, so the quotients of a `κ`-presentable
object form a small set. Every object is `κ`-presentable for some `κ`, and the cardinal of
accessibility can be raised to it, so `C` is co-well-powered; the statement holds for any
universe of morphisms. A locally presentable category has pushouts, so it is co-well-powered.

## Main results

* `CategoryTheory.IsCardinalAccessibleCategory.small_subobject_op`: in a `κ`-accessible category
  with pushouts, the quotients of a `κ`-presentable object form a small set;
* `CategoryTheory.IsAccessibleCategory.wellPowered_op`: an accessible category with pushouts is
  co-well-powered;
* `CategoryTheory.IsLocallyPresentable.wellPowered_op`: a locally presentable category is
  co-well-powered.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC], Theorem 1.58
  (the locally presentable case) and Theorem 2.49 (accessible categories with pushouts)
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits IsCardinalAccessibleCategory

section Comparison

variable {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- `e` collapse-dominates `e'` if every collapsing datum through which `e` factors also supports
a factorization of `e'`: whenever `t : P ⟶ R` is an `a`-collapsing morphism between
`κ`-presentable objects and `a ≫ t ≫ w = e`, there is a `w'` with `a ≫ t ≫ w' = e'`. -/
private def CollapseDominates (κ : Cardinal.{w}) [Fact κ.IsRegular] {K L L' : C} (e : K ⟶ L)
    (e' : K ⟶ L') : Prop :=
  ∀ (P R : C), IsCardinalPresentable P κ → IsCardinalPresentable R κ →
    ∀ (a : K ⟶ P) (t : P ⟶ R), Collapsing a t → ∀ w : R ⟶ L, a ≫ t ≫ w = e →
      ∃ w' : R ⟶ L', a ≫ t ≫ w' = e'

/-- A morphism `W` out of a later stage of a collapsing refinement `f : j ⟶ m` which recovers `e'`
from `K` agrees, after the refinement, with any other such morphism `w'`. -/
private lemma collapse_refinement_eq {K L L' : C} {e : K ⟶ L} {e' : K ⟶ L'}
    (p : UnderPresentation κ e) {j m k : p.J} (f : j ⟶ m)
    (hf : Collapsing (p.a j) (p.D.map f)) (w' : p.D.obj m ⟶ L')
    (hw' : p.a j ≫ p.D.map f ≫ w' = e') (g : m ⟶ k) (W : p.D.obj k ⟶ L')
    (hW : p.a j ≫ p.D.map f ≫ p.D.map g ≫ W = e') :
    p.D.map f ≫ p.D.map g ≫ W = p.D.map f ≫ w' := by
  simpa using hf.eq (p.D.map g ≫ W) w' (by rw [hW]; exact hw'.symm)

/-- The morphisms `D j ⟶ L'` obtained from collapsing refinements `f j : j ⟶ m j` and
factorizations `w' j` of `e'` form a cocone over the presentation of `e`. -/
private lemma collapse_refinement_cocone {K L L' : C} {e : K ⟶ L} {e' : K ⟶ L'}
    (h : CollapseDominates κ e e') (p : UnderPresentation κ e) (m : p.J → p.J)
    (f : ∀ j, j ⟶ m j) (hf : ∀ j, Collapsing (p.a j) (p.D.map (f j)))
    (w' : ∀ j, p.D.obj (m j) ⟶ L') (hw' : ∀ j, p.a j ≫ p.D.map (f j) ≫ w' j = e')
    {i j : p.J} (g₀ : i ⟶ j) :
    p.D.map g₀ ≫ p.D.map (f j) ≫ w' j = p.D.map (f i) ≫ w' i := by
  -- Pass to a stage `k` where `f i` and `g₀ ≫ f j` become equal (`hkey`). The refinement to `k`
  -- is collapsing, so domination gives one morphism `W` out of `D k` that recovers `e'` from both
  -- `i` and `j`; by `collapse_refinement_eq`, `w' i` and `w' j` both agree with `W`.
  have : IsFiltered p.J := isFiltered_of_isCardinalFiltered p.J κ
  set n : p.J := IsFiltered.max (m i) (m j)
  set u₁ : m i ⟶ n := IsFiltered.leftToMax (m i) (m j)
  set u₂ : m j ⟶ n := IsFiltered.rightToMax (m i) (m j)
  set k : p.J := IsFiltered.coeq (f i ≫ u₁) (g₀ ≫ f j ≫ u₂)
  set ψ : n ⟶ k := IsFiltered.coeqHom (f i ≫ u₁) (g₀ ≫ f j ≫ u₂)
  have hcoeq : (f i ≫ u₁) ≫ ψ = (g₀ ≫ f j ≫ u₂) ≫ ψ := IsFiltered.coeq_condition _ _
  have hkey : p.D.map (f i) ≫ p.D.map (u₁ ≫ ψ)
      = p.D.map g₀ ≫ p.D.map (f j) ≫ p.D.map (u₂ ≫ ψ) := by
    simp only [← Functor.map_comp]
    congr 1
    simpa using hcoeq
  have hT : Collapsing (p.a i) (p.D.map (f i) ≫ p.D.map (u₁ ≫ ψ)) := (hf i).comp_right _
  have hproj : (p.D.map (f i) ≫ p.D.map (u₁ ≫ ψ)) ≫ p.proj k = p.proj i := by
    rw [Category.assoc, p.proj_naturality, p.proj_naturality]
  obtain ⟨W, hW⟩ := h _ _ (p.pres i) (p.pres k) (p.a i) _ hT (p.proj k)
    (by rw [hproj]; exact p.fac i)
  have hWi : p.a i ≫ p.D.map (f i) ≫ p.D.map (u₁ ≫ ψ) ≫ W = e' := by simpa using hW
  have hi := collapse_refinement_eq p (f i) (hf i) (w' i) (hw' i) (u₁ ≫ ψ) W hWi
  have hWj : p.a j ≫ p.D.map (f j) ≫ p.D.map (u₂ ≫ ψ) ≫ W = e' := by
    rw [← p.a_naturality g₀]
    calc (p.a i ≫ p.D.map g₀) ≫ p.D.map (f j) ≫ p.D.map (u₂ ≫ ψ) ≫ W
        = p.a i ≫ (p.D.map g₀ ≫ p.D.map (f j) ≫ p.D.map (u₂ ≫ ψ)) ≫ W := by
          simp only [Category.assoc]
      _ = p.a i ≫ (p.D.map (f i) ≫ p.D.map (u₁ ≫ ψ)) ≫ W := by rw [hkey]
      _ = e' := by simpa using hWi
  have hj := collapse_refinement_eq p (f j) (hf j) (w' j) (hw' j) (u₂ ≫ ψ) W hWj
  calc p.D.map g₀ ≫ p.D.map (f j) ≫ w' j
      = p.D.map g₀ ≫ p.D.map (f j) ≫ p.D.map (u₂ ≫ ψ) ≫ W := by rw [hj]
    _ = (p.D.map g₀ ≫ p.D.map (f j) ≫ p.D.map (u₂ ≫ ψ)) ≫ W := by simp only [Category.assoc]
    _ = (p.D.map (f i) ≫ p.D.map (u₁ ≫ ψ)) ≫ W := by rw [hkey]
    _ = p.D.map (f i) ≫ w' i := by rw [Category.assoc]; exact hi

variable [IsCardinalAccessibleCategory.{w} C κ] [HasPushouts C]

/-- If the epimorphism `e : K ⟶ L` out of a `κ`-presentable object collapse-dominates
`e' : K ⟶ L'`, then `e'` factors through `e`. -/
private theorem exists_hom_of_collapseDominates {K L L' : C} [IsCardinalPresentable K κ]
    (e : K ⟶ L) [Epi e] (e' : K ⟶ L') (h : CollapseDominates κ e e') :
    ∃ f : L ⟶ L', e ≫ f = e' := by
  classical
  obtain ⟨p⟩ := UnderPresentation.exists_of_isCardinalPresentable κ e
  -- for each stage, a collapsing refinement
  choose m f hf using fun j => p.exists_collapsing_map j
  -- the value of `e'` at each stage
  have key : ∀ j, ∃ w' : p.D.obj (m j) ⟶ L', p.a j ≫ p.D.map (f j) ≫ w' = e' := by
    intro j
    refine h _ _ (p.pres j) (p.pres (m j)) (p.a j) (p.D.map (f j)) (hf j) (p.proj (m j)) ?_
    rw [p.proj_naturality (f j), p.fac j]
  choose w' hw' using key
  set ν : ∀ j, p.D.obj j ⟶ L' := fun j => p.D.map (f j) ≫ w' j with hν
  have haν : ∀ j, p.a j ≫ ν j = e' := fun j => by
    rw [hν]; simpa using hw' j
  have hcocone : ∀ {i j : p.J} (g : i ⟶ j), p.D.map g ≫ ν j = ν i := fun g =>
    collapse_refinement_cocone h p m f hf w' hw' g
  refine ⟨p.desc ν (fun {i j} g => hcocone g), ?_⟩
  obtain ⟨j⟩ := p.ne
  calc e ≫ p.desc ν (fun {i j} g => hcocone g)
      = (p.a j ≫ p.proj j) ≫ p.desc ν (fun {i j} g => hcocone g) := by rw [p.fac j]
    _ = p.a j ≫ ν j := by rw [Category.assoc, p.desc_fac]
    _ = e' := haν j

end Comparison

namespace IsCardinalAccessibleCategory

section Smallness

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalAccessibleCategory.{w} C κ]

/-- The small index type of collapsing data out of an object `K`: a pair of indices of
`κ`-presentable objects `P`, `R`, with morphisms `K ⟶ P` and `P ⟶ R`. -/
private abbrev CollapseIdx (K : C) : Type w :=
  Σ (q r : PresentableModel C κ), (K ⟶ (presentableModelι C κ).obj q) ×
    ((presentableModelι C κ).obj q ⟶ (presentableModelι C κ).obj r)

variable {C κ}

/-- The set of collapsing data supporting a factorization of `e : K ⟶ L`. -/
private def collapseSet {K L : C} (e : K ⟶ L) : Set (CollapseIdx C κ K) :=
  {v | Collapsing v.2.2.1 v.2.2.2 ∧
    ∃ w : (presentableModelι C κ).obj v.2.1 ⟶ L, v.2.2.1 ≫ v.2.2.2 ≫ w = e}

/-- An inclusion of the sets of collapsing data implies collapse-domination. -/
private theorem collapseDominates_of_subset {K L L' : C} (e : K ⟶ L) (e' : K ⟶ L')
    (hsub : collapseSet (κ := κ) e ⊆ collapseSet (κ := κ) e') : CollapseDominates κ e e' := by
  intro P R hP hR a t ht w hw
  have := hP
  have := hR
  obtain ⟨q, ⟨iP⟩⟩ := presentableModelι_essImage C κ P hP
  obtain ⟨r, ⟨iR⟩⟩ := presentableModelι_essImage C κ R hR
  have hmem : (⟨q, r, a ≫ iP.inv, iP.hom ≫ t ≫ iR.inv⟩ : CollapseIdx C κ K)
      ∈ collapseSet (κ := κ) e := by
    refine ⟨?_, iR.hom ≫ w, ?_⟩
    · have h1 : Collapsing (a ≫ iP.inv) (iP.hom ≫ t) := ht.whiskerLeft iP.hom (by simp)
      simpa using h1.comp_right iR.inv
    · simpa using hw
  obtain ⟨-, w₀, hw₀⟩ := hsub hmem
  exact ⟨iR.inv ≫ w₀, by simpa using hw₀⟩

variable [HasPushouts C]

variable (κ) in
/-- In a `κ`-accessible category with pushouts, the quotients of a `κ`-presentable object form a
small set. -/
theorem small_subobject_op (K : C) [IsCardinalPresentable K κ] :
    Small.{w} (Subobject (Opposite.op K)) := by
  refine small_of_injective
    (f := fun x : Subobject (Opposite.op K) => collapseSet (κ := κ) x.arrow.unop) ?_
  intro x y hxy
  have : Epi x.arrow.unop := unop_epi_of_mono x.arrow
  have : Epi y.arrow.unop := unop_epi_of_mono y.arrow
  obtain ⟨g, hg⟩ := exists_hom_of_collapseDominates (κ := κ) x.arrow.unop y.arrow.unop
    (collapseDominates_of_subset _ _ (le_of_eq hxy))
  obtain ⟨g', hg'⟩ := exists_hom_of_collapseDominates (κ := κ) y.arrow.unop x.arrow.unop
    (collapseDominates_of_subset _ _ (le_of_eq hxy.symm))
  refine le_antisymm (Subobject.le_of_comm g'.op ?_) (Subobject.le_of_comm g.op ?_)
  · exact Quiver.Hom.unop_inj (by simpa using hg')
  · exact Quiver.Hom.unop_inj (by simpa using hg)

end Smallness

end IsCardinalAccessibleCategory

/-- An accessible category with pushouts is co-well-powered ([LPC], Theorem 2.49). -/
theorem IsAccessibleCategory.wellPowered_op (C : Type u) [Category.{v} C]
    [IsAccessibleCategory.{w} C] [HasPushouts C] : WellPowered.{w} Cᵒᵖ := by
  let e := ShrinkHoms.equivalence.{w} C
  have := e.isAccessibleCategory.{w}
  have : HasPushouts (ShrinkHoms C) := Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  have : WellPowered.{w} (ShrinkHoms C)ᵒᵖ := ⟨fun X => by
    obtain ⟨κ₀, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} (ShrinkHoms C)
    obtain ⟨κX, _, _⟩ : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        IsCardinalPresentable X.unop κ := Functor.IsAccessible.exists_cardinal _
    obtain ⟨κ, hreg, h₀, h₁⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κX
    have := hreg
    have : IsCardinalAccessibleCategory.{w} (ShrinkHoms C) κ :=
      h₀.isCardinalAccessibleCategory _
    have : IsCardinalPresentable X.unop κ := isCardinalPresentable_of_le _ h₁.le
    exact IsCardinalAccessibleCategory.small_subobject_op κ X.unop⟩
  exact wellPowered_of_equiv.{w} e.op.symm

/-- A locally presentable category is co-well-powered ([LPC], Theorem 1.58). -/
instance IsLocallyPresentable.wellPowered_op (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] : WellPowered.{w} Cᵒᵖ :=
  have : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink.{0, 0, w, w} C
  IsAccessibleCategory.wellPowered_op C

end CategoryTheory
