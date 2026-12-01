module

public import UlmerBialgebras.Sec4.Kan.Kan

/-!
# Theorem 4.7 (1): Kan extensions and products

This file proves part (1) of Theorem 4.7 of *A Syntactic Approach to Ulmer's Bialgebras*:
the projections `π i : ∏ cᵢ ⟶ cᵢ` of a strict product, in any bicategory, preserve all left and
right Kan extensions, and jointly strictly create the left ones.

The proof goes through the comparison functors

`UlmerBialgebras.Product.kanFunctorLeft : LeftExt k d ⥤ (∀ i, LeftExt k (d ≫ P.π i))`,
`UlmerBialgebras.Product.kanFunctorRight : RightExt k d ⥤ (∀ i, RightExt k (d ≫ P.π i))`,

which are shown to be fully faithful and bijective on objects, so that initial (terminal) objects
are transported back and forth along them; the componentwise description of initial (terminal)
objects in a product of categories then gives the statement.

The joint strict creation of right Kan extensions is the left Kan case in `K^co`
(`UlmerBialgebras/Sec4/Kan/CoKan.lean`); it is derived in `UlmerBialgebras/Sec4/Proofs.lean`.

## Main results

* `UlmerBialgebras.Product.preserves_leftKan`, `UlmerBialgebras.Product.preserves_rightKan`: the
  projections of a product preserve all left and right Kan extensions (Theorem 4.7 (1)).
* `UlmerBialgebras.Product.jointlyStrictlyCreates_leftKan`: the projections jointly strictly create
  all left Kan extensions (Theorem 4.7 (1)).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Lemma 4.6 (1) and Theorem 4.7 (1)
* [R. Street, R. Walters,
  *Yoneda structures on 2-categories*][streetYonedaStructures2categories1978]
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe s u v w

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

namespace Product

variable {ι : Type s} {cs : ι → Obj} (P : Product cs) {I X : Obj}

/-! ## The comparison functor for left extensions -/

/-- The comparison functor sending a left extension of `d` along `k` to the family of its
push-forwards along the projections of the product. -/
@[simps]
def kanFunctorLeft (k : I ⟶ X) (d : I ⟶ P.pt) :
    LeftExt k d ⥤ (∀ i, LeftExt k (d ≫ P.π i)) where
  obj L i := L.whisker (P.π i)
  map a i := (Bicategory.LeftExtension.whiskering (f := k) (g := d) (P.π i)).map a
  map_id L := funext fun i =>
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) (P.π i)).map_id L
  map_comp a b := funext fun i =>
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) (P.π i)).map_comp a b

/-- The comparison functor `kanFunctorLeft P k d` into families of left extensions is faithful. -/
instance kanFunctorLeft_faithful (k : I ⟶ X) (d : I ⟶ P.pt) :
    (kanFunctorLeft P k d).Faithful where
  map_injective {_ _ _ _} h :=
    LeftExt.hom_ext (P.cell_ext fun i => LeftExt.hom_ext_iff.mp (funext_iff.mp h i))

/-- The comparison functor `kanFunctorLeft P k d` into families of left extensions is full. -/
instance kanFunctorLeft_full (k : I ⟶ X) (d : I ⟶ P.pt) : (kanFunctorLeft P k d).Full where
  map_surjective {L L'} β := by
    -- the components of `β`, typed by the 1-cells `L.ext ≫ P.π i` they are 2-cells between
    let γ : ∀ i, L.ext ≫ P.π i ⟶ L'.ext ≫ P.π i := fun i => LeftExt.homCell (β i)
    have hβ : ∀ i, (L.unit ▷ P.π i ≫ (α_ k L.ext (P.π i)).hom) ≫ k ◁ γ i =
        L'.unit ▷ P.π i ≫ (α_ k L'.ext (P.π i)).hom := fun i => LeftExt.w (β i)
    refine ⟨LeftExt.homMk (P.lift₂ γ) ?_, ?_⟩
    · refine P.cell_ext (fun i => ?_)
      rw [← cancel_mono (α_ k L'.ext (P.π i)).hom, ← hβ i, Bicategory.comp_whiskerRight,
        Category.assoc, Bicategory.associator_naturality_middle, P.lift₂_π, Category.assoc]
    · refine funext fun i => LeftExt.hom_ext ?_
      exact P.lift₂_π γ i

/-- The comparison functor is bijective on objects: a family of left extensions along the
projections has a unique lift to a left extension into the product. -/
lemma existsUnique_leftExt (k : I ⟶ X) (d : I ⟶ P.pt) (b : ∀ i, LeftExt k (d ≫ P.π i)) :
    ∃! L : LeftExt k d, ∀ i, L.whisker (P.π i) = b i := by
  let e : ∀ i, X ⟶ cs i := fun i => (b i).ext
  -- the comparison 2-cell `k (bᵢ) ⟹ (k (lift e)) πᵢ`
  let ι : ∀ i, k ≫ e i ⟶ (k ≫ P.lift e) ≫ P.π i := fun i =>
    k ◁ eqToHom (P.lift_π e i).symm ≫ (α_ k (P.lift e) (P.π i)).inv
  refine ⟨LeftExt.mk (P.lift e) (P.lift₂ (fun i => (b i).unit ≫ ι i)), ?_, ?_⟩
  · intro i
    refine LeftExt.eq_of_ext_eq (P.lift_π e i) ?_
    have h1 : (LeftExt.mk (P.lift e) (P.lift₂ (fun i => (b i).unit ≫ ι i))).unit ▷ P.π i =
        (b i).unit ≫ ι i := P.lift₂_π _ i
    rw [LeftExt.unit, Bicategory.LeftExtension.whisker_unit, h1]
    simp [ι]
  · intro L' hL'
    have hext : ∀ i, L'.ext ≫ P.π i = e i := fun i => congr(LeftExt.ext $(hL' i))
    have he : L'.ext = P.lift e := P.hom_ext fun i => by rw [hext i, P.lift_π]
    have hunit : ∀ i, ((L'.unit ▷ P.π i) ≫ (α_ k L'.ext (P.π i)).hom) ≫
        eqToHom (congr(k ≫ $(hext i))) = (b i).unit := fun i => LeftExt.unit_congr (hL' i)
    have key : ∀ i {y : X ⟶ P.pt} (h : L'.ext = y), (α_ k L'.ext (P.π i)).hom ≫
        eqToHom (congr(k ≫ $h ≫ P.π i)) ≫ (α_ k y (P.π i)).inv =
          eqToHom (congr((k ≫ $h) ≫ P.π i)) := by
      rintro i _ rfl; simp
    refine LeftExt.eq_of_ext_eq he (P.cell_ext (fun i => ?_))
    rw [LeftExt.mk_unit, Bicategory.comp_whiskerRight, P.lift₂_π,
      Bicategory.eqToHom_whiskerRight, ← hunit i]
    simp only [ι, Category.assoc, Bicategory.whiskerLeft_eqToHom, eqToHom_trans_assoc, key i he]

/-- Theorem 4.7 (1): the projections of a product preserve all left Kan extensions. -/
theorem preserves_leftKan (k : I ⟶ X) (d : I ⟶ P.pt) (i : ι) :
    PreservesLeftKan k d (P.π i) := by
  rw [preservesLeftKan_iff]
  intro L hL
  have hsurj : ∀ b : (∀ i, LeftExt k (d ≫ P.π i)), ∃ a, (kanFunctorLeft P k d).obj a = b := by
    intro b
    obtain ⟨a, ha, -⟩ := existsUnique_leftExt P k d b
    exact ⟨a, funext ha⟩
  exact ⟨isInitialPiApply
    (isInitialObjOfFullyFaithful (kanFunctorLeft P k d) hsurj hL.some) i⟩

/-! ## The comparison functor for right extensions -/

/-- The comparison functor sending a right extension of `d` along `k` to the family of its
push-forwards along the projections of the product. -/
@[simps]
def kanFunctorRight (k : I ⟶ X) (d : I ⟶ P.pt) :
    RightExt k d ⥤ (∀ i, RightExt k (d ≫ P.π i)) where
  obj R i := R.whisker (P.π i)
  map a i := (Bicategory.RightExtension.whiskering (f := k) (g := d) (P.π i)).map a
  map_id R := funext fun i =>
    (Bicategory.RightExtension.whiskering (f := k) (g := d) (P.π i)).map_id R
  map_comp a b := funext fun i =>
    (Bicategory.RightExtension.whiskering (f := k) (g := d) (P.π i)).map_comp a b

/-- The comparison functor `kanFunctorRight P k d` into families of right extensions is
faithful. -/
instance kanFunctorRight_faithful (k : I ⟶ X) (d : I ⟶ P.pt) :
    (kanFunctorRight P k d).Faithful where
  map_injective {_ _ _ _} h :=
    RightExt.hom_ext (P.cell_ext fun i => RightExt.hom_ext_iff.mp (funext_iff.mp h i))

/-- The comparison functor `kanFunctorRight P k d` into families of right extensions is full. -/
instance kanFunctorRight_full (k : I ⟶ X) (d : I ⟶ P.pt) : (kanFunctorRight P k d).Full where
  map_surjective {R R'} β := by
    -- the components of `β`, typed by the 1-cells `R.ext ≫ P.π i` they are 2-cells between
    let γ : ∀ i, R.ext ≫ P.π i ⟶ R'.ext ≫ P.π i := fun i => RightExt.homCell (β i)
    have hβ : ∀ i, k ◁ γ i ≫ (α_ k R'.ext (P.π i)).inv ≫ R'.counit ▷ P.π i =
        (α_ k R.ext (P.π i)).inv ≫ R.counit ▷ P.π i := fun i => RightExt.w (β i)
    refine ⟨RightExt.homMk (P.lift₂ γ) ?_, ?_⟩
    · refine P.cell_ext (fun i => ?_)
      rw [← cancel_epi (α_ k R.ext (P.π i)).inv, ← hβ i, Bicategory.comp_whiskerRight,
        ← Category.assoc, ← Bicategory.associator_inv_naturality_middle, P.lift₂_π,
        Category.assoc]
    · refine funext fun i => RightExt.hom_ext ?_
      exact P.lift₂_π γ i

/-- The comparison functor for right extensions is bijective on objects: a family of right
extensions along the projections has a unique lift to a right extension into the product. -/
lemma existsUnique_rightExt (k : I ⟶ X) (d : I ⟶ P.pt) (b : ∀ i, RightExt k (d ≫ P.π i)) :
    ∃! R : RightExt k d, ∀ i, R.whisker (P.π i) = b i := by
  let e : ∀ i, X ⟶ cs i := fun i => (b i).ext
  -- the comparison 2-cell `(k (lift e)) πᵢ ⟹ k (bᵢ)`
  let ι : ∀ i, (k ≫ P.lift e) ≫ P.π i ⟶ k ≫ e i := fun i =>
    (α_ k (P.lift e) (P.π i)).hom ≫ k ◁ eqToHom (P.lift_π e i)
  refine ⟨RightExt.mk (P.lift e) (P.lift₂ (fun i => ι i ≫ (b i).counit)), ?_, ?_⟩
  · intro i
    refine RightExt.eq_of_ext_eq (P.lift_π e i) ?_
    have h1 : (RightExt.mk (P.lift e) (P.lift₂ (fun i => ι i ≫ (b i).counit))).counit ▷ P.π i =
        ι i ≫ (b i).counit := P.lift₂_π _ i
    rw [RightExt.counit, RightExt.counit, Bicategory.RightExtension.whisker_counit, h1]
    simp [ι]
  · intro R' hR'
    have hext : ∀ i, R'.ext ≫ P.π i = e i := fun i => congr(RightExt.ext $(hR' i))
    have he : R'.ext = P.lift e := P.hom_ext fun i => by rw [hext i, P.lift_π]
    have hcounit : ∀ i, eqToHom (congr(k ≫ $(hext i))) ≫ (b i).counit =
        (α_ k R'.ext (P.π i)).inv ≫ R'.counit ▷ P.π i := fun i => RightExt.counit_congr (hR' i)
    have key : ∀ i {y : X ⟶ P.pt} (h : R'.ext = y), (α_ k R'.ext (P.π i)).inv ≫
        eqToHom (congr((k ≫ $h) ≫ P.π i)) ≫ (α_ k y (P.π i)).hom =
          eqToHom (congr(k ≫ $h ≫ P.π i)) := by
      rintro i _ rfl; simp
    refine RightExt.eq_of_ext_eq he (P.cell_ext (fun i => ?_))
    rw [← cancel_epi (α_ k R'.ext (P.π i)).inv, ← hcounit i, RightExt.mk_counit,
      Bicategory.comp_whiskerRight, P.lift₂_π, Bicategory.eqToHom_whiskerRight]
    simp only [ι, ← Category.assoc, key i he]
    simp

/-- Theorem 4.7 (1): the projections of a product preserve all right Kan extensions. -/
theorem preserves_rightKan (k : I ⟶ X) (d : I ⟶ P.pt) (i : ι) :
    PreservesRightKan k d (P.π i) := by
  rw [preservesRightKan_iff]
  intro R hR
  have hsurj : ∀ b : (∀ i, RightExt k (d ≫ P.π i)), ∃ a, (kanFunctorRight P k d).obj a = b := by
    intro b
    obtain ⟨a, ha, -⟩ := existsUnique_rightExt P k d b
    exact ⟨a, funext ha⟩
  exact ⟨isTerminalPiApply
    (isTerminalObjOfFullyFaithful (kanFunctorRight P k d) hsurj hR.some) i⟩

/-- Theorem 4.7 (1): the projections of a product jointly strictly create all left Kan
extensions. -/
theorem jointlyStrictlyCreates_leftKan (k : I ⟶ X) (d : I ⟶ P.pt) :
    JointlyStrictlyCreatesInitial
      (fun i : ι => Bicategory.LeftExtension.whiskering (f := k) (g := d) (P.π i)) := by
  intro b hb
  refine ⟨existsUnique_leftExt P k d b, ?_⟩
  intro L hL
  have hobj : (kanFunctorLeft P k d).obj L = b := funext hL
  refine ⟨isInitialOfFullyFaithful (kanFunctorLeft P k d) ?_⟩
  rw [hobj]
  exact hb.some

end Product

end UlmerBialgebras
