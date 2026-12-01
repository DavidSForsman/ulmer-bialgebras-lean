module

public import UlmerBialgebras.Sec4.Kan.Kan
public import UlmerBialgebras.Sec2.Basic.HomCat

/-!
# Theorem 4.7 (2): lifting Kan extensions along an inserter

This file proves part (2) of Theorem 4.7 of *A Syntactic Approach to Ulmer's Bialgebras*:
the canonical 1-cell `u : Ins(f, g) → a` out of an inserter strictly creates those left Kan
extensions that `f` preserves.

The right Kan case is the left Kan case in `K^co` (`UlmerBialgebras/Sec4/Kan/CoKan.lean`); it is
derived in
`UlmerBialgebras/Sec4/Proofs.lean`.

## Main results

* `UlmerBialgebras.Inserter.strictlyCreates_leftKan`: the canonical 1-cell `u` out of an inserter
  strictly creates those left Kan extensions that `f` preserves (Theorem 4.7 (2)).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Lemma 4.6 (2) and Theorem 4.7 (2)
* [R. Street, R. Walters,
  *Yoneda structures on 2-categories*][streetYonedaStructures2categories1978]
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

namespace Inserter

variable {a b : Obj} {f g : a ⟶ b} (Ins : Inserter f g) {J X : Obj}

/-- The structure 2-cell of the inserter evaluated at a 1-cell `q` into the inserter. -/
def strCell (q : X ⟶ Ins.pt) : (q ≫ Ins.u) ≫ f ⟶ (q ≫ Ins.u) ≫ g := homCell Ins X q

/-- Naturality of the structure 2-cell (an instance of the interchange law). -/
lemma strCell_nat {q q' : X ⟶ Ins.pt} (α : q ⟶ q') :
    strCell Ins q ≫ ((α ▷ Ins.u) ▷ g) = ((α ▷ Ins.u) ▷ f) ≫ strCell Ins q' :=
  homCell_naturality Ins X α

section General

variable (k : J ⟶ X) (d : J ⟶ Ins.pt)

/-- The left extension `g_*(l', ε') = (g l', (g ∗ ε') • (φ ∗ d))` of Lemma 4.6 (2), the
target of the universal 2-cell out of `f_*(l', ε')`; an extension of `(d ≫ u) ≫ f`
along `k`. -/
def kanTarget (L' : LeftExt k (d ≫ Ins.u)) : LeftExt k ((d ≫ Ins.u) ≫ f) :=
  LeftExt.mk (L'.ext ≫ g) (strCell Ins d ≫ (L'.whisker g).unit)

/-- The unit of `kanTarget Ins k d L'` is `strCell Ins d` followed by the unit of the push of
`L'` along `g`. -/
lemma kanTarget_unit (L' : LeftExt k (d ≫ Ins.u)) :
    (kanTarget Ins k d L').unit = strCell Ins d ≫ (L'.whisker g).unit := rfl

/-- The structure 2-cell of the inserter at the underlying 1-cell of a left extension is a
morphism of left extensions. -/
lemma strCell_isHom (L : LeftExt k d) :
    ((L.whisker Ins.u).whisker f).unit ≫ (k ◁ strCell Ins L.ext)
      = (kanTarget Ins k d (L.whisker Ins.u)).unit := by
  have e := Bicategory.whisker_exchange L.unit Ins.φ
  calc _ = (α_ d Ins.u f).hom ≫ L.unit ▷ (Ins.u ≫ f) ≫ (k ≫ L.ext) ◁ Ins.φ ≫
        (α_ k L.ext (Ins.u ≫ g)).hom ≫ k ◁ (α_ L.ext Ins.u g).inv := by
          simp only [Bicategory.LeftExtension.whisker_unit, strCell, homCell, phiAt]
          bicategory
    _ = (α_ d Ins.u f).hom ≫ d ◁ Ins.φ ≫ L.unit ▷ (Ins.u ≫ g) ≫
        (α_ k L.ext (Ins.u ≫ g)).hom ≫ k ◁ (α_ L.ext Ins.u g).inv := by
          rw [← Category.assoc (L.unit ▷ _), ← e, Category.assoc]
    _ = _ := by
          simp only [kanTarget_unit, Bicategory.LeftExtension.whisker_unit, strCell, homCell,
            phiAt]
          bicategory

/-- Post-composition with the inserter 1-cell `u`, `Bicategory.LeftExtension.whiskering Ins.u`, is
faithful. -/
instance push_faithful :
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) Ins.u).Faithful where
  map_injective h := LeftExt.hom_ext (Ins.lift₂_uniq _ _ (LeftExt.hom_ext_iff.mp h))

end General

section Left

variable (k : J ⟶ X) (d : J ⟶ Ins.pt)

/-- Comparison of the structure 2-cells at `k ≫ l` and at `l`, up to the associators. -/
lemma strCell_comp (l : X ⟶ Ins.pt) :
    (α_ k l Ins.u).inv ▷ f ≫ strCell Ins (k ≫ l) =
      (α_ k (l ≫ Ins.u) f).hom ≫ (k ◁ strCell Ins l) ≫ (α_ k (l ≫ Ins.u) g).inv ≫
        (α_ k l Ins.u).inv ▷ g := by
  simp only [strCell, homCell, phiAt]
  bicategory

/-- The condition for inducing the comparison 2-cell of a lift, stated for a free 1-cell `e`
so that the transports along `l ≫ u = e` disappear. -/
lemma lift_unit_condition {e : X ⟶ a} (unit : d ≫ Ins.u ⟶ k ≫ e) {l : X ⟶ Ins.pt}
    (hu : l ≫ Ins.u = e) {η : e ≫ f ⟶ e ≫ g}
    (hl : strCell Ins l = eqToHom (congrArg (· ≫ f) hu) ≫ η ≫
      eqToHom (congrArg (· ≫ g) hu).symm)
    (hmor : (unit ▷ f ≫ (α_ k e f).hom) ≫ (k ◁ η) =
      strCell Ins d ≫ unit ▷ g ≫ (α_ k e g).hom) :
    strCell Ins d ≫ (unit ≫ eqToHom (by rw [hu]) ≫ (α_ k l Ins.u).inv) ▷ g =
      (unit ≫ eqToHom (by rw [hu]) ≫ (α_ k l Ins.u).inv) ▷ f ≫ strCell Ins (k ≫ l) := by
  subst hu
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hl ⊢
  subst hl
  have h := hmor =≫ ((α_ k (l ≫ Ins.u) g).inv ≫ (α_ k l Ins.u).inv ▷ g)
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h
  simp only [Bicategory.comp_whiskerRight, Category.assoc]
  rw [strCell_comp]
  exact h.symm

variable {L' : LeftExt k (d ≫ Ins.u)}

/-- The underlying 1-cell of any lift of `L'` along `u` is the one induced by the
universal 2-cell `f_*(l', ε') ⟶ g_*(l', ε')` (Lemma 4.6 (2)). -/
lemma ext_eq_lift (hFi : Limits.IsInitial (L'.whisker f))
    (L : LeftExt k d) (hL : L.whisker Ins.u = L') :
    L.ext = Ins.lift L'.ext (LeftExt.homCell (hFi.to (kanTarget Ins k d L'))) := by
  subst hL
  have hcell0 : (LeftExt.homMk (strCell Ins L.ext) (strCell_isHom Ins k d L) :
      (L.whisker Ins.u).whisker f ⟶ kanTarget Ins k d (L.whisker Ins.u))
        = hFi.to (kanTarget Ins k d (L.whisker Ins.u)) := hFi.hom_ext _ _
  refine Ins.lift_uniq L.ext _ _ rfl ?_
  rw [← LeftExt.hom_ext_iff.mp hcell0, eqToHom_refl, eqToHom_refl, Category.id_comp]
  exact (Category.comp_id _).symm

/-- A left extension of `d` along `k` has at most one lift along `u`. -/
lemma push_injective (hFi : Limits.IsInitial (L'.whisker f))
    {L₁ L₂ : LeftExt k d} (h₁ : L₁.whisker Ins.u = L')
    (h₂ : L₂.whisker Ins.u = L') : L₁ = L₂ := by
  have he : L₁.ext = L₂.ext :=
    (ext_eq_lift Ins k d hFi L₁ h₁).trans (ext_eq_lift Ins k d hFi L₂ h₂).symm
  refine LeftExt.eq_of_ext_eq he (Ins.faithful _ _ ?_)
  have h2 : ((L₁.unit ▷ Ins.u) ≫ (α_ k L₁.ext Ins.u).hom) ≫
      eqToHom (congr(k ≫ $he ≫ Ins.u)) = L₂.unit ▷ Ins.u ≫ (α_ k L₂.ext Ins.u).hom :=
    LeftExt.unit_congr (h₁.trans h₂.symm)
  have key : ∀ {y : X ⟶ Ins.pt} (h : L₁.ext = y),
      eqToHom (congr((k ≫ $h) ≫ Ins.u)) ≫ (α_ k y Ins.u).hom =
        (α_ k L₁.ext Ins.u).hom ≫ eqToHom (congr(k ≫ $h ≫ Ins.u)) := by
    rintro _ rfl; simp
  rw [Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    ← cancel_mono (α_ k L₂.ext Ins.u).hom, ← h2]
  simp only [Category.assoc, key he]

/-- Every left extension of `d ≫ u` along `k` whose image under `f` is initial lifts
along `u`. -/
lemma exists_lift (hFi : Limits.IsInitial (L'.whisker f)) :
    ∃ L : LeftExt k d, L.whisker Ins.u = L' := by
  set η : L'.ext ≫ f ⟶ L'.ext ≫ g := LeftExt.homCell (hFi.to (kanTarget Ins k d L')) with hη
  have hmor : (L'.whisker f).unit ≫ (k ◁ η) = strCell Ins d ≫ (L'.whisker g).unit :=
    LeftExt.w (hFi.to (kanTarget Ins k d L'))
  have hu : Ins.lift L'.ext η ≫ Ins.u = L'.ext := Ins.lift_u L'.ext η
  have cond := lift_unit_condition Ins k d L'.unit hu (Ins.lift_φ L'.ext η)
    (by simpa only [Bicategory.LeftExtension.whisker_unit, Category.assoc] using hmor)
  refine ⟨LeftExt.mk (Ins.lift L'.ext η) (Ins.lift₂' _ cond), ?_⟩
  refine LeftExt.eq_of_ext_eq hu ?_
  have h1 : (LeftExt.mk (Ins.lift L'.ext η) (Ins.lift₂' _ cond)).unit ▷ Ins.u = _ :=
    Ins.lift₂'_u _ cond
  simp only [LeftExt.unit, Bicategory.LeftExtension.whisker_unit, h1]
  simp

/-- At a left extension whose image under `f` is initial, post-composition with `u` is
full. -/
lemma push_full_of_initial (L T : LeftExt k d)
    (hFi : Limits.IsInitial ((L.whisker Ins.u).whisker f))
    (β : L.whisker Ins.u ⟶ T.whisker Ins.u) :
    ∃ m : L ⟶ T, (Bicategory.LeftExtension.whiskering (f := k) (g := d) Ins.u).map m = β := by
  -- The two cells into `kanTarget` agree since the image of `L` is initial (`cond`); that is the
  -- inserter's condition, so `homCell β` lifts by `Ins.lift₂'`, a morphism by faithfulness.
  have hβf : ((L.whisker Ins.u).whisker f).unit ≫ (k ◁ (LeftExt.homCell β ▷ f))
      = ((T.whisker Ins.u).whisker f).unit :=
    LeftExt.w ((Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ Ins.u) f).map β)
  have hβg : ((L.whisker Ins.u).whisker g).unit ≫ (k ◁ (LeftExt.homCell β ▷ g))
      = ((T.whisker Ins.u).whisker g).unit :=
    LeftExt.w ((Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ Ins.u) g).map β)
  have hA : ((L.whisker Ins.u).whisker f).unit
      ≫ (k ◁ (strCell Ins L.ext ≫ (LeftExt.homCell β ▷ g)))
        = (kanTarget Ins k d (T.whisker Ins.u)).unit := by
    simp only [Bicategory.whiskerLeft_comp]
    simpa only [Category.assoc, kanTarget_unit] using
      (strCell_isHom Ins k d L =≫ (k ◁ (LeftExt.homCell β ▷ g))).trans
        (by simpa only [Category.assoc, kanTarget_unit] using
          (strCell Ins d ≫= hβg))
  have hB : ((L.whisker Ins.u).whisker f).unit
      ≫ (k ◁ ((LeftExt.homCell β ▷ f) ≫ strCell Ins T.ext))
        = (kanTarget Ins k d (T.whisker Ins.u)).unit := by
    rw [Bicategory.whiskerLeft_comp, ← Category.assoc (obj := _ ⟶ _), hβf]
    exact strCell_isHom Ins k d T
  have hcell0 : (LeftExt.homMk (strCell Ins L.ext ≫ (LeftExt.homCell β ▷ g)) hA :
      (L.whisker Ins.u).whisker f ⟶ kanTarget Ins k d (T.whisker Ins.u))
      = LeftExt.homMk ((LeftExt.homCell β ▷ f) ≫ strCell Ins T.ext) hB := hFi.hom_ext _ _
  have cond : Ins.phiAt L.ext ≫ (LeftExt.homCell β ▷ g) =
      (LeftExt.homCell β ▷ f) ≫ Ins.phiAt T.ext :=
    LeftExt.hom_ext_iff.mp hcell0
  have hb : ((L.unit ▷ Ins.u) ≫ (α_ k L.ext Ins.u).hom) ≫ (k ◁ LeftExt.homCell β)
      = (T.unit ▷ Ins.u) ≫ (α_ k T.ext Ins.u).hom := LeftExt.w β
  refine ⟨LeftExt.homMk (Ins.lift₂' (LeftExt.homCell β) cond) ?_,
    LeftExt.hom_ext (Ins.lift₂'_u _ cond)⟩
  refine Ins.faithful _ _ ?_
  rw [Bicategory.comp_whiskerRight, Bicategory.whisker_assoc, Ins.lift₂'_u,
    ← cancel_mono (α_ k T.ext Ins.u).hom, ← hb]
  simp

/-- A left extension of `d` along `k` whose image under `u` is initial, and whose further
image under `f` is initial, is itself initial. -/
noncomputable def isInitialOfPush (L : LeftExt k d)
    (hinit : Limits.IsInitial (L.whisker Ins.u))
    (hFi : Limits.IsInitial ((L.whisker Ins.u).whisker f)) :
    Limits.IsInitial L :=
  Limits.IsInitial.ofUniqueHom
    (fun T => (push_full_of_initial Ins k d L T hFi (hinit.to _)).choose)
    (fun T _ => (Bicategory.LeftExtension.whiskering (f := k) (g := d) Ins.u).map_injective
      ((hinit.hom_ext _ _).trans
        (push_full_of_initial Ins k d L T hFi (hinit.to _)).choose_spec.symm))

/-- **Theorem 4.7 (2)** ([forsman2026syntactic]): the canonical 1-cell out of an inserter
strictly creates those left Kan extensions that `f` preserves. -/
theorem strictlyCreates_leftKan (hf : PreservesLeftKan k (d ≫ Ins.u) f) :
    StrictlyCreatesLeftKan k d Ins.u := by
  intro L₀ hL₀
  obtain ⟨hFi⟩ := (preservesLeftKan_iff _ _ _).mp hf L₀ hL₀
  obtain ⟨L, hL⟩ := exists_lift Ins k d hFi
  refine ⟨⟨L, hL, fun L₁ h => push_injective Ins k d hFi h hL⟩, ?_⟩
  intro L₁ h
  subst h
  obtain ⟨hi⟩ := hL₀
  exact ⟨isInitialOfPush Ins k d L₁ hi hFi⟩

end Left

end Inserter

end UlmerBialgebras
