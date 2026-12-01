module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import UlmerBialgebras.Sec7.Density.ADense

/-!
# The `A`-accessible adjoint functor theorems

Let `A` be a class of objects of a 2-category `K`.  A 1-cell `f : c ⟶ d` whose
representables `K(x, f)`, `x ∈ A`, all have right adjoints does *not* automatically have a
right adjoint in `K`: two things are missing, and this file supplies both.

* The family of right adjoints must be **pseudonatural** — the Beck–Chevalley condition
  saying that the canonical comparison (the *mate*) between `u ≫ R_y(k)` and
  `R_x(u ≫ k)` is invertible.  This is packaged as `UlmerBialgebras.ARightAdjointFamily`: a
  pseudonatural family (`UlmerBialgebras.AHomFamily`) of functors together with adjunctions and the
  compatibility of the comparison isomorphisms with the counits.
* The class `A` must be **dense** (`UlmerBialgebras.IsADense`, `ADense.lean`), so that the family is
  induced by a 1-cell of `K` and so that the unit and the counit of the adjunction — which
  exist representably — descend to 2-cells of `K`.

The main result:

* `UlmerBialgebras.exists_twoAdj_of_isACellDense_of_representation` — **the `A`-accessible adjoint
  functor theorem, with a representation given**: if `A` is locally dense and the compatible
  family of representable right adjoints of `f` is induced by a 1-cell `g`, then `f ⊣ g`.

For an `A`-cocontinuous 1-cell between `A`-locally presentable objects the representable
right adjoints exist by the adjoint functor theorem for locally presentable categories, so
the only remaining input is the Beck–Chevalley compatibility (see `ATensorAdjoint.lean`).

## Main results

* `UlmerBialgebras.ARightAdjointFamily`: a pseudonatural family of functors on the
  `A`-representables, each right adjoint to post-composition with `f`, compatibly with the counits.
* `UlmerBialgebras.exists_twoAdj_of_isACellDense_of_representation`: if `A` is locally dense
  (`UlmerBialgebras.IsACellDense`) and a family of right adjoints of `f` is represented by a 1-cell
  `g`, then there is an adjunction `f ⊣ g` in `K` (the density step of the proof of Theorem 7.4,
  for right adjoints).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 7.1 and Theorem 7.4
* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal
  categories in particular*][hofstraInnerAutoequivalencesGeneral2024], Definition 6.2
* [R. Street, *Fibrations in bicategories*][Street1980FibrationsBicategories], (1.9)
* [R. Houston, *Linear Logic without Units*][houstonLinearLogicUnits2013], Proposition 2.35
* [G. M. Kelly, R. Street,
  *Review of the elements of 2-categories*][kellyReviewElements2categories1974]
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-! ## Compatible families of right adjoints -/

/-- A **compatible family of right adjoints** for the representables of `f : c ⟶ d`: a
pseudonatural family of functors `K(x, d) ⥤ K(x, c)`, `x ∈ A`, each right adjoint to
`K(x, f)`, whose pseudonaturality isomorphisms are the mates of the identity squares — the
last condition being expressed as their compatibility with the counits. -/
structure ARightAdjointFamily (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d)
    extends AHomFamily A d c where
  /-- Each functor of the family is right adjoint to the corresponding representable. -/
  adj : ∀ ⦃x : Obj⦄ (hx : A x), postcomp x f ⊣ fn hx
  /-- The pseudonaturality isomorphisms are the mates: they are compatible with the
  counits. -/
  counit_nat : ∀ ⦃x y : Obj⦄ (hx : A x) (hy : A y) (u : x ⟶ y) (k : y ⟶ d),
    ((nat hx hy u).inv.app k ▷ f) ≫ (adj hx).counit.app (u ≫ k)
      = (α_ u ((fn hy).obj k) f).hom ≫ (u ◁ (adj hy).counit.app k)

/-! ## Transporting an adjunction along an isomorphism of right adjoints -/

section Transport

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R R' : D ⥤ C}

/-- The counit of an adjunction transported along an isomorphism of the right adjoints. -/
lemma counit_ofNatIsoRight (adj : L ⊣ R) (h : R ≅ R') (X : D) :
    (adj.ofNatIsoRight h).counit.app X = L.map (h.inv.app X) ≫ adj.counit.app X := by
  simp [Adjunction.ofNatIsoRight]

end Transport

/-- A whiskered triangle identity, through the associators: if `η ▷ f ≫ ε = 𝟙`, the same holds
after whiskering by `u` on the left, up to the coherence isomorphisms. -/
lemma whiskerLeft_zigzag_eq_id {x y c d : Obj} (u : x ⟶ y) (k : y ⟶ c) (f : c ⟶ d) (g : d ⟶ c)
    (η : k ⟶ (k ≫ f) ≫ g) (ε : ((k ≫ f) ≫ g) ≫ f ⟶ k ≫ f) (tri : η ▷ f ≫ ε = 𝟙 (k ≫ f)) :
    (u ◁ η) ▷ f ≫ (α_ u (k ≫ f) g).inv ▷ f ≫ (α_ u (k ≫ f) g).hom ▷ f ≫
        (α_ u ((k ≫ f) ≫ g) f).hom ≫ u ◁ ε ≫ (α_ u k f).inv = 𝟙 ((u ≫ k) ≫ f) := by
  calc _ = 𝟙 _ ⊗≫ (u ◁ (η ▷ f ≫ ε)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        rw [tri]
        bicategory

/-! ## From a representation to an adjunction in `K` -/

namespace ARightAdjointFamily

variable {A : ObjectProperty Obj} {c d : Obj} {f : c ⟶ d}
variable (F : ARightAdjointFamily A f) (P : F.toAHomFamily.Representation)

/-- The adjunction `K(x, f) ⊣ K(x, g)` obtained by transporting the given adjunction along
the comparison isomorphism of the representation. -/
def adjRep ⦃x : Obj⦄ (hx : A x) : postcomp x f ⊣ postcomp x P.g :=
  (F.adj hx).ofNatIsoRight (P.iso hx).symm

/-- The left triangle identity of `adjRep` at `k`, written with whiskering. -/
@[reassoc]
lemma adjRep_left_triangle ⦃x : Obj⦄ (hx : A x) (k : x ⟶ c) :
    (F.adjRep P hx).unit.app k ▷ f ≫ (F.adjRep P hx).counit.app (k ≫ f) = 𝟙 (k ≫ f) :=
  (F.adjRep P hx).left_triangle_components k

/-- The right triangle identity of `adjRep` at `k`, written with whiskering. -/
@[reassoc]
lemma adjRep_right_triangle ⦃x : Obj⦄ (hx : A x) (k : x ⟶ d) :
    (F.adjRep P hx).unit.app (k ≫ P.g) ≫ (F.adjRep P hx).counit.app k ▷ P.g = 𝟙 (k ≫ P.g) :=
  (F.adjRep P hx).right_triangle_components k

/-- The counit of `adjRep` at `k` is the comparison isomorphism whiskered by `f`, followed by
the counit of the given adjunction. -/
lemma counit_adjRep_app ⦃x : Obj⦄ (hx : A x) (k : x ⟶ d) :
    (F.adjRep P hx).counit.app k
      = ((P.iso hx).hom.app k ▷ f) ≫ (F.adj hx).counit.app k :=
  counit_ofNatIsoRight (F.adj hx) (P.iso hx).symm k

/-- The comparison isomorphism of the representation, transported through the
pseudonaturality isomorphism. -/
lemma iso_hom_app_comp ⦃x y : Obj⦄ (hx : A x) (hy : A y) (u : x ⟶ y) (k : y ⟶ d) :
    (P.iso hx).hom.app (u ≫ k)
      = (α_ u k P.g).hom ≫ (u ◁ (P.iso hy).hom.app k) ≫ (F.nat hx hy u).inv.app k := by
  rw [← Category.assoc, ← P.iso_nat hx hy u k, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- The counits of the transported adjunctions are compatible with pre-composition. -/
theorem counit_adjRep ⦃x y : Obj⦄ (hx : A x) (hy : A y) (u : x ⟶ y) (k : y ⟶ d) :
    u ◁ ((F.adjRep P hy).counit.app k)
      = (α_ u (k ≫ P.g) f).inv ≫ ((α_ u k P.g).inv ▷ f) ≫
          (F.adjRep P hx).counit.app (u ≫ k) := by
  rw [counit_adjRep_app, counit_adjRep_app, F.iso_hom_app_comp P hx hy u k,
    Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, Category.assoc,
    Category.assoc, F.counit_nat hx hy u k]
  bicategory

/-- The units of the transported adjunctions are compatible with pre-composition. -/
theorem unit_adjRep ⦃x y : Obj⦄ (hx : A x) (hy : A y) (u : x ⟶ y) (k : y ⟶ c) :
    (F.adjRep P hx).unit.app (u ≫ k)
      = (u ◁ (F.adjRep P hy).unit.app k) ≫ (α_ u (k ≫ f) P.g).inv ≫ ((α_ u k f).inv ▷ P.g) := by
  refine ((F.adjRep P hx).homEquiv (u ≫ k) ((u ≫ k) ≫ f)).symm.injective ?_
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have hn := (F.adjRep P hx).counit.naturality (α_ u k f).inv
  simp only [Functor.comp_map, Functor.id_map, postcomp_map] at hn
  have hc : (F.adjRep P hx).counit.app (u ≫ k ≫ f)
      = ((α_ u (k ≫ f) P.g).hom ▷ f) ≫ (α_ u ((k ≫ f) ≫ P.g) f).hom ≫
          (u ◁ (F.adjRep P hy).counit.app (k ≫ f)) := by
    rw [F.counit_adjRep P hx hy u (k ≫ f)]
    simp
  simp only [postcomp_map, Bicategory.comp_whiskerRight, Category.assoc, hn, hc]
  rw [F.adjRep_left_triangle P hx (u ≫ k)]
  have tri := F.adjRep_left_triangle P hy k
  obtain ⟨η, hη⟩ : ∃ η : k ⟶ (k ≫ f) ≫ P.g, (F.adjRep P hy).unit.app k = η := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ((k ≫ f) ≫ P.g) ≫ f ⟶ k ≫ f,
      (F.adjRep P hy).counit.app (k ≫ f) = ε := ⟨_, rfl⟩
  rw [hη, hε] at tri ⊢
  exact (whiskerLeft_zigzag_eq_id u k f P.g η ε tri).symm

/-- The counits, as a family of 2-cells on the `A`-representables. -/
def counitFamily : ACellFamily A (P.g ≫ f) (𝟙 d) where
  app _ hx := (postcompCompAssocIso _ P.g f).hom ≫ (F.adjRep P hx).counit ≫
    (postcompIdIso _ d).inv
  naturality := fun _ _ hx hy u k => by
    simp only [NatTrans.comp_app, postcompCompAssocIso_hom_app, postcompIdIso_inv_app,
      Functor.id_obj, Functor.comp_obj, postcomp_obj, Bicategory.whiskerLeft_comp,
      F.counit_adjRep P hx hy u k]
    obtain ⟨ε, hε⟩ : ∃ ε : ((u ≫ k) ≫ P.g) ≫ f ⟶ u ≫ k,
        (F.adjRep P hx).counit.app (u ≫ k) = ε := ⟨_, rfl⟩
    rw [hε]
    bicategory

/-- The units, as a family of 2-cells on the `A`-representables. -/
def unitFamily : ACellFamily A (𝟙 c) (f ≫ P.g) where
  app _ hx := (postcompIdIso _ c).hom ≫ (F.adjRep P hx).unit ≫
    (postcompCompAssocIso _ f P.g).inv
  naturality := fun _ _ hx hy u k => by
    simp only [NatTrans.comp_app, postcompCompAssocIso_inv_app, postcompIdIso_hom_app,
      Functor.id_obj, Functor.comp_obj, postcomp_obj, Bicategory.whiskerLeft_comp,
      F.unit_adjRep P hx hy u k]
    obtain ⟨η, hη⟩ : ∃ η : k ⟶ (k ≫ f) ≫ P.g, (F.adjRep P hy).unit.app k = η := ⟨_, rfl⟩
    rw [hη]
    bicategory

end ARightAdjointFamily

/-- **The `A`-accessible adjoint functor theorem, with a representation given**: if `A` is
locally dense (`UlmerBialgebras.IsACellDense`) and the compatible family of representable right
adjoints of `f` is induced by a 1-cell `g`, then `f ⊣ g` in `K`. -/
theorem exists_twoAdj_of_isACellDense_of_representation {A : ObjectProperty Obj}
    (hA : IsACellDense A) {c d : Obj} {f : c ⟶ d} (F : ARightAdjointFamily A f)
    (P : F.toAHomFamily.Representation) : Nonempty (Bicategory.Adjunction f P.g) := by
  -- Local density glues the units and counits of the representable adjunctions into 2-cells
  -- `η` and `ε`, whose whiskerings `hu`, `hc` are those units and counits.
  obtain ⟨ε, hε, -⟩ := hA (F.counitFamily P)
  obtain ⟨η, hη, -⟩ := hA (F.unitFamily P)
  have hu : ∀ ⦃x : Obj⦄ (hx : A x) (k : x ⟶ c),
      k ◁ η = (ρ_ k).hom ≫ (F.adjRep P hx).unit.app k ≫ (α_ k f P.g).hom := fun x hx k => by
    simpa [ARightAdjointFamily.unitFamily] using NatTrans.congr_app (hη hx) k
  have hc : ∀ ⦃x : Obj⦄ (hx : A x) (k : x ⟶ d),
      k ◁ ε = (α_ k P.g f).inv ≫ (F.adjRep P hx).counit.app k ≫ (ρ_ k).inv := fun x hx k => by
    simpa [ARightAdjointFamily.counitFamily] using NatTrans.congr_app (hε hx) k
  -- The triangle identities hold after whiskering by every `k`, so they hold by local density.
  refine ⟨⟨η, ε, hA.cell_ext fun x hx => ?_, hA.cell_ext fun x hx => ?_⟩⟩
  · ext k
    have tri := F.adjRep_left_triangle P hx k
    have hu' := hu hx k
    have hc' := hc hx (k ≫ f)
    obtain ⟨U, hU⟩ : ∃ U : k ⟶ (k ≫ f) ≫ P.g, (F.adjRep P hx).unit.app k = U := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : ((k ≫ f) ≫ P.g) ≫ f ⟶ k ≫ f,
        (F.adjRep P hx).counit.app (k ≫ f) = C := ⟨_, rfl⟩
    rw [hU, hC] at tri
    rw [hU] at hu'
    rw [hC] at hc'
    simp only [postcompNat_app]
    calc k ◁ Bicategory.leftZigzag η ε = 𝟙 _ ⊗≫ (k ◁ η) ▷ f ⊗≫ (k ≫ f) ◁ ε ⊗≫ 𝟙 _ := by
          simp only [Bicategory.leftZigzag]
          bicategory
      _ = 𝟙 _ ⊗≫ (U ▷ f ≫ C) ⊗≫ 𝟙 _ := by
          rw [hu', hc']
          bicategory
      _ = _ := by
          rw [tri]
          bicategory
  · ext k
    have tri := F.adjRep_right_triangle P hx k
    have hu' := hu hx (k ≫ P.g)
    have hc' := hc hx k
    obtain ⟨U, hU⟩ : ∃ U : k ≫ P.g ⟶ ((k ≫ P.g) ≫ f) ≫ P.g,
        (F.adjRep P hx).unit.app (k ≫ P.g) = U := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : (k ≫ P.g) ≫ f ⟶ k, (F.adjRep P hx).counit.app k = C := ⟨_, rfl⟩
    rw [hU, hC] at tri
    rw [hU] at hu'
    rw [hC] at hc'
    simp only [postcompNat_app]
    calc k ◁ Bicategory.rightZigzag η ε = 𝟙 _ ⊗≫ (k ≫ P.g) ◁ η ⊗≫ (k ◁ ε) ▷ P.g ⊗≫ 𝟙 _ := by
          simp only [Bicategory.rightZigzag]
          bicategory
      _ = 𝟙 _ ⊗≫ (U ≫ C ▷ P.g) ⊗≫ 𝟙 _ := by
          rw [hu', hc']
          bicategory
      _ = _ := by
          rw [tri]
          bicategory

end UlmerBialgebras
