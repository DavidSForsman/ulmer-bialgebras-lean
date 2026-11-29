module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Collapsing morphisms in accessible categories

Fix an object `K` of a category `C`. A morphism `t : P ⟶ R` is `a`-collapsing, for `a : K ⟶ P`,
when any two morphisms out of `R` which agree after composition with `a ≫ t` already agree after
composition with `t`; a morphism out of `R` which is prescribed on `K` is then determined after
composition with `t`. In a `κ`-accessible category every morphism `e : K ⟶ L` out of a
`κ`-presentable object is a `κ`-filtered colimit, under `K`, of morphisms `a j : K ⟶ D j` into
`κ`-presentable objects (`CategoryTheory.UnderPresentation`): present `L` as a `κ`-filtered
colimit of `κ`-presentable objects, factor `e` through a stage `i₀`, and restrict the diagram to
the stages under `i₀`. If moreover `C` has pushouts and `e` is an epimorphism, then each stage
`D j` has a later stage `D m` such that the transition morphism `D j ⟶ D m` is `a j`-collapsing:
the cokernel pairs of the stages have the cokernel pair of `e` as their colimit, the two
coprojections of the cokernel pair of `e` agree because `e` is an epimorphism, so the two
coprojections of the cokernel pair of `a j` agree at a later stage because `D j` is
`κ`-presentable. This is the step on which the co-well-poweredness of accessible categories with
pushouts rests.

## Main results

* `CategoryTheory.Collapsing`: collapsing morphisms, with `Collapsing.comp_right`,
  `Collapsing.whiskerLeft` and `Collapsing.of_pushout_inl_eq_inr`;
* `CategoryTheory.UnderPresentation`: a presentation of `e : K ⟶ L` as a `κ`-filtered colimit of
  morphisms out of `K` into `κ`-presentable objects;
* `CategoryTheory.UnderPresentation.exists_of_isCardinalPresentable`: in a `κ`-accessible
  category, every morphism out of a `κ`-presentable object has such a presentation;
* `CategoryTheory.UnderPresentation.exists_collapsing_map`: along a presentation of an
  epimorphism, every stage has a collapsing transition morphism.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC], Theorem 1.58
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

/-! ### Collapsing morphisms -/

section Collapsing

variable {C : Type u} [Category.{v} C] {K P P' R R' : C}

/-- `t : P ⟶ R` is `a`-collapsing (for `a : K ⟶ P`) if any two morphisms out of `R` that agree
after composition with `a ≫ t` agree after composition with `t`. -/
def Collapsing (a : K ⟶ P) (t : P ⟶ R) : Prop :=
  ∀ ⦃Z : C⦄ (f g : R ⟶ Z), a ≫ t ≫ f = a ≫ t ≫ g → t ≫ f = t ≫ g

/-- The defining property of a collapsing morphism: a morphism out of `R` is determined, after
composition with `t`, by its restriction along `a ≫ t`. -/
theorem Collapsing.eq {a : K ⟶ P} {t : P ⟶ R} (h : Collapsing a t) {Z : C} (f g : R ⟶ Z)
    (hfg : a ≫ t ≫ f = a ≫ t ≫ g) : t ≫ f = t ≫ g := h f g hfg

/-- A collapsing morphism stays collapsing after any postcomposition. -/
theorem Collapsing.comp_right {a : K ⟶ P} {t : P ⟶ R} (h : Collapsing a t) (s : R ⟶ R') :
    Collapsing a (t ≫ s) := by
  intro Z f g hfg
  simp only [Category.assoc] at hfg ⊢
  exact h (s ≫ f) (s ≫ g) (by simpa using hfg)

/-- If `t : P ⟶ R` is `a`-collapsing and `φ : P' ⟶ P` is compatible with the morphisms from `K`,
then `φ ≫ t` is `a'`-collapsing. -/
theorem Collapsing.whiskerLeft {a : K ⟶ P} {t : P ⟶ R} (h : Collapsing a t) (φ : P' ⟶ P)
    {a' : K ⟶ P'} (ha : a' ≫ φ = a) : Collapsing a' (φ ≫ t) := by
  intro Z f g hfg
  simp only [Category.assoc] at hfg ⊢
  rw [← Category.assoc a' φ, ← Category.assoc a' φ, ha] at hfg
  rw [h f g hfg]

/-- If `t` coequalizes the two coprojections into the cokernel pair of `b = a ≫ t`, then `t` is
`a`-collapsing. -/
theorem Collapsing.of_pushout_inl_eq_inr [HasPushouts C] {a : K ⟶ P} {t : P ⟶ R} {b : K ⟶ R}
    (hb : a ≫ t = b) (h : t ≫ pushout.inl b b = t ≫ pushout.inr b b) : Collapsing a t := by
  intro Z f g hfg
  have hfg' : b ≫ f = b ≫ g := by rw [← hb]; simpa using hfg
  simpa using congrArg (fun u => u ≫ pushout.desc f g hfg') h

end Collapsing

/-! ### Presentations under an object -/

/-- A presentation of a morphism `e : K ⟶ L` as a `κ`-filtered colimit, under `K`, of morphisms
from `K` into `κ`-presentable objects. -/
structure UnderPresentation {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {K L : C} (e : K ⟶ L) where
  /-- The index category. -/
  J : Type w
  [cat : SmallCategory J]
  [filt : IsCardinalFiltered J κ]
  [ne : Nonempty J]
  /-- The diagram. -/
  D : J ⥤ C
  /-- Its values are `κ`-presentable. -/
  pres : ∀ j, IsCardinalPresentable (D.obj j) κ
  /-- The colimit cocone. -/
  proj : ∀ j, D.obj j ⟶ L
  proj_naturality : ∀ {i j : J} (f : i ⟶ j), D.map f ≫ proj j = proj i
  /-- The compatible family of morphisms from `K`. -/
  a : ∀ j, K ⟶ D.obj j
  a_naturality : ∀ {i j : J} (f : i ⟶ j), a i ≫ D.map f = a j
  fac : ∀ j, a j ≫ proj j = e
  /-- `L` is the colimit: existence of the induced morphism, ... -/
  desc : ∀ {Z : C} (ν : ∀ j, D.obj j ⟶ Z),
    (∀ {i j : J} (f : i ⟶ j), D.map f ≫ ν j = ν i) → (L ⟶ Z)
  desc_fac : ∀ {Z : C} (ν : ∀ j, D.obj j ⟶ Z)
    (hν : ∀ {i j : J} (f : i ⟶ j), D.map f ≫ ν j = ν i) (j : J), proj j ≫ desc ν hν = ν j
  /-- ... and its uniqueness. -/
  hom_ext : ∀ {Z : C} (h h' : L ⟶ Z), (∀ j, proj j ≫ h = proj j ≫ h') → h = h'

namespace UnderPresentation

attribute [instance] UnderPresentation.cat UnderPresentation.filt UnderPresentation.ne
attribute [reassoc] proj_naturality a_naturality fac desc_fac

variable {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {K L : C} {e : K ⟶ L} (p : UnderPresentation κ e)

/-- Every object `D j` of the diagram of a presentation is `κ`-presentable. -/
instance isCardinalPresentable_obj (j : p.J) : IsCardinalPresentable (p.D.obj j) κ := p.pres j

variable (κ) in
/-- In a `κ`-accessible category, every morphism out of a `κ`-presentable object has a
presentation as a `κ`-filtered colimit under its source. -/
theorem exists_of_isCardinalPresentable [IsCardinalAccessibleCategory.{w} C κ] {K L : C}
    [IsCardinalPresentable K κ] (e : K ⟶ L) :
    Nonempty (UnderPresentation κ e) := by
  obtain ⟨α, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape L
  let D₀ := p.diag
  let c := p.cocone
  have hc : IsColimit c := p.isColimit
  have hpres (j : α) : IsCardinalPresentable (D₀.obj j) κ := p.prop_diag_obj j
  obtain ⟨i₀, f₀, hf₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc e
  have : IsFiltered α := isFiltered_of_isCardinalFiltered α κ
  have : (Under.forget i₀).Final := Under.final_forget i₀
  have hcc : IsColimit (Cocone.whisker (Under.forget i₀) c) :=
    (Functor.Final.isColimitWhiskerEquiv (Under.forget i₀) c).symm hc
  refine ⟨{
    J := Under i₀
    ne := ⟨Under.mk (𝟙 i₀)⟩
    D := Under.forget i₀ ⋙ D₀
    pres := fun j => hpres j.right
    proj := fun j => c.ι.app j.right
    proj_naturality := fun {i j} f => c.w f.right
    a := fun j => f₀ ≫ D₀.map j.hom
    a_naturality := fun {i j} f => by
      dsimp
      rw [Category.assoc, ← D₀.map_comp, Under.w f]
    fac := fun j => by
      have hw : D₀.map j.hom ≫ c.ι.app j.right = c.ι.app i₀ := by simp
      dsimp
      rw [Category.assoc, hw, hf₀]
    desc := fun {Z} ν hν =>
      hcc.desc (Cocone.mk Z { app := ν, naturality := fun _ _ f => by simpa using hν f })
    desc_fac := fun {Z} ν hν j => hcc.fac _ j
    hom_ext := fun {Z} h h' hyp => hcc.hom_ext hyp }⟩

/-! ### Collapsing refinements -/

private lemma a_comp_map {i j : p.J} (f : i ⟶ j) : p.a i ≫ p.D.map f = 𝟙 K ≫ p.a j := by
  simp [p.a_naturality f]

private lemma a_comp_proj (j : p.J) : p.a j ≫ p.proj j = 𝟙 K ≫ e := by
  simp [p.fac j]

section Pushout

variable [HasPushouts C]

/-- The diagram of cokernel pairs `D j ⊔_K D j` of the structure morphisms of a presentation. -/
@[simps obj, implicit_reducible]
private noncomputable def sq : p.J ⥤ C where
  obj j := pushout (p.a j) (p.a j)
  map {i j} f := pushout.map _ _ _ _ (p.D.map f) (p.D.map f) (𝟙 K)
    (p.a_comp_map f) (p.a_comp_map f)
  map_id j := by apply pushout.hom_ext <;> simp
  map_comp f g := by apply pushout.hom_ext <;> simp

@[reassoc (attr := simp)]
private lemma inl_sq_map {i j : p.J} (f : i ⟶ j) :
    pushout.inl (p.a i) (p.a i) ≫ p.sq.map f = p.D.map f ≫ pushout.inl (p.a j) (p.a j) := by
  simp [sq]

@[reassoc (attr := simp)]
private lemma inr_sq_map {i j : p.J} (f : i ⟶ j) :
    pushout.inr (p.a i) (p.a i) ≫ p.sq.map f = p.D.map f ≫ pushout.inr (p.a j) (p.a j) := by
  simp [sq]

/-- The comparison cocone from the diagram of cokernel pairs to the cokernel pair of `e`. -/
@[simps, implicit_reducible]
private noncomputable def sqCocone : Cocone p.sq where
  pt := pushout e e
  ι :=
    { app := fun j => pushout.map _ _ _ _ (p.proj j) (p.proj j) (𝟙 K)
        (p.a_comp_proj j) (p.a_comp_proj j)
      naturality := fun i j f => by
        apply pushout.hom_ext <;> simp [sq, p.proj_naturality_assoc f] }

private lemma inl_sqCocone (j : p.J) :
    pushout.inl (p.a j) (p.a j) ≫ p.sqCocone.ι.app j = p.proj j ≫ pushout.inl e e := by
  simp [sqCocone]

private lemma inr_sqCocone (j : p.J) :
    pushout.inr (p.a j) (p.a j) ≫ p.sqCocone.ι.app j = p.proj j ≫ pushout.inr e e := by
  simp [sqCocone]

private lemma sqDescLeft_compat (s : Cocone p.sq) {i j : p.J} (f : i ⟶ j) :
    p.D.map f ≫ (pushout.inl (p.a j) (p.a j) ≫ s.ι.app j)
      = pushout.inl (p.a i) (p.a i) ≫ s.ι.app i := by
  rw [← Category.assoc, ← p.inl_sq_map f, Category.assoc, s.w f]

private lemma sqDescRight_compat (s : Cocone p.sq) {i j : p.J} (f : i ⟶ j) :
    p.D.map f ≫ (pushout.inr (p.a j) (p.a j) ≫ s.ι.app j)
      = pushout.inr (p.a i) (p.a i) ≫ s.ι.app i := by
  rw [← Category.assoc, ← p.inr_sq_map f, Category.assoc, s.w f]

/-- The left component of the morphism out of the cokernel pair of `e`. -/
private noncomputable def sqDescLeft (s : Cocone p.sq) : L ⟶ s.pt :=
  p.desc (fun j => pushout.inl (p.a j) (p.a j) ≫ s.ι.app j) (p.sqDescLeft_compat s)

/-- The right component of the morphism out of the cokernel pair of `e`. -/
private noncomputable def sqDescRight (s : Cocone p.sq) : L ⟶ s.pt :=
  p.desc (fun j => pushout.inr (p.a j) (p.a j) ≫ s.ι.app j) (p.sqDescRight_compat s)

@[reassoc (attr := simp)]
private lemma proj_sqDescLeft (s : Cocone p.sq) (j : p.J) :
    p.proj j ≫ p.sqDescLeft s = pushout.inl (p.a j) (p.a j) ≫ s.ι.app j :=
  p.desc_fac _ (p.sqDescLeft_compat s) j

@[reassoc (attr := simp)]
private lemma proj_sqDescRight (s : Cocone p.sq) (j : p.J) :
    p.proj j ≫ p.sqDescRight s = pushout.inr (p.a j) (p.a j) ≫ s.ι.app j :=
  p.desc_fac _ (p.sqDescRight_compat s) j

private lemma sqDesc_condition (s : Cocone p.sq) : e ≫ p.sqDescLeft s = e ≫ p.sqDescRight s := by
  obtain ⟨j⟩ := p.ne
  have h := p.fac j
  calc e ≫ p.sqDescLeft s = (p.a j ≫ p.proj j) ≫ p.sqDescLeft s := by rw [h]
    _ = p.a j ≫ pushout.inl (p.a j) (p.a j) ≫ s.ι.app j := by
        rw [Category.assoc, p.proj_sqDescLeft]
    _ = p.a j ≫ pushout.inr (p.a j) (p.a j) ≫ s.ι.app j := by
        rw [← Category.assoc, ← Category.assoc, pushout.condition]
    _ = (p.a j ≫ p.proj j) ≫ p.sqDescRight s := by
        rw [Category.assoc, p.proj_sqDescRight]
    _ = e ≫ p.sqDescRight s := by rw [h]

/-- The cokernel pair of `e` is the colimit of the cokernel pairs of the stages. -/
private noncomputable def sqIsColimit : IsColimit p.sqCocone where
  desc s := pushout.desc (p.sqDescLeft s) (p.sqDescRight s) (p.sqDesc_condition s)
  fac s j := by
    apply pushout.hom_ext <;> simp
  uniq s m hm := by
    apply pushout.hom_ext <;> apply p.hom_ext <;> intro j
    · have h₁ : p.proj j ≫ pushout.inl e e ≫ m
          = pushout.inl (p.a j) (p.a j) ≫ p.sqCocone.ι.app j ≫ m := by
        rw [← Category.assoc, ← p.inl_sqCocone j, Category.assoc]
      rw [h₁, hm j, pushout.inl_desc, p.proj_sqDescLeft]
    · have h₁ : p.proj j ≫ pushout.inr e e ≫ m
          = pushout.inr (p.a j) (p.a j) ≫ p.sqCocone.ι.app j ≫ m := by
        rw [← Category.assoc, ← p.inr_sqCocone j, Category.assoc]
      rw [h₁, hm j, pushout.inr_desc, p.proj_sqDescRight]

/-- Along a presentation of an epimorphism `e : K ⟶ L`, every stage `j` has a later stage `m`
such that the transition morphism `D j ⟶ D m` is `a j`-collapsing. -/
theorem exists_collapsing_map [Epi e] (j : p.J) :
    ∃ (m : p.J) (f : j ⟶ m), Collapsing (p.a j) (p.D.map f) := by
  have hepi : pushout.inl e e = pushout.inr e e := (cancel_epi e).1 pushout.condition
  have h : pushout.inl (p.a j) (p.a j) ≫ p.sqCocone.ι.app j
      = pushout.inr (p.a j) (p.a j) ≫ p.sqCocone.ι.app j := by
    rw [p.inl_sqCocone j, p.inr_sqCocone j, hepi]
  obtain ⟨m, f, hf⟩ := IsCardinalPresentable.exists_eq_of_isColimit' (X := p.D.obj j) κ
    p.sqIsColimit (pushout.inl (p.a j) (p.a j)) (pushout.inr (p.a j) (p.a j)) h
  refine ⟨m, f, Collapsing.of_pushout_inl_eq_inr (p.a_naturality f) ?_⟩
  rw [← p.inl_sq_map f, ← p.inr_sq_map f]
  exact hf

end Pushout

end UnderPresentation

end CategoryTheory
