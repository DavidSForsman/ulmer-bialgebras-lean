module

public import Foundations.CategoryTheory.Bicategory.Co
public import UlmerBialgebras.Sec4.Kan.Kan

/-!
# Kan extensions and PIE limits in the 2-cell dual of any bicategory

`Bicategory.Co K`, the 2-cell dual `K^co` of a bicategory `K`, has the same objects and 1-cells and
reverses the 2-cells. A left extension of `d` along `k` in `K^co` is a 1-cell `l` with a 2-cell
`k l ⟹ d` of `K`: a right extension in `K`. Initial left extensions in `K^co` are terminal right
extensions in `K`, and a 1-cell preserves (strictly creates) left Kan extensions in `K^co` exactly
when it preserves (strictly creates) right Kan extensions in `K`. Products and equifiers of `K` are
products and equifiers of `K^co`, and the inserter of `(g, f)` in `K` is the inserter of `(f, g)`
in `K^co`.

This turns every statement about right Kan extensions into the corresponding statement about left
Kan extensions in `K^co`, the paper's "the cases for right Kan extensions follow dually", in any
bicategory. `UlmerBialgebras/Sec4/Kan/CoKan.lean` has the same dictionary for the strict `K^co` of a
strict bicategory.

## Main results

* `UlmerBialgebras.BicatCo.preservesLeftKan_iff`,
  `UlmerBialgebras.BicatCo.strictlyCreatesLeftKan_iff`: preservation and strict creation of left
  Kan extensions in `K^co` are those of right Kan extensions in `K`.
* `UlmerBialgebras.BicatCo.jointlyStrictlyCreatesInitial_iff`,
  `UlmerBialgebras.BicatCo.jointlyStrictlyCreatesQuotientInitial_iff`: the same for joint strict
  creation.
* `UlmerBialgebras.BicatCo.product`, `UlmerBialgebras.BicatCo.equifier`,
  `UlmerBialgebras.BicatCo.inserter`: products, equifiers and inserters of `K` in `K^co`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions 2.1, 4.2, 4.4 and Theorem 4.7
* [S. Lack, *A 2-Categories Companion*][lack2CategoriesCompanion2010]
-/

@[expose] public section

open scoped CategoryTheory.Bicategory Bicategory
open Bicategory.Co (co homCo homUnco cellCo)

universe s u v w

namespace UlmerBialgebras

open CategoryTheory Limits Opposite

namespace BicatCo

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-! ## The 2-cells of `K^co` -/

section Cells

variable {a b c d : Objᶜᵒ}

/-- Vertical composition in `K^co` is reversed vertical composition in `K`. -/
@[simp] lemma unop_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).unop = θ.unop ≫ η.unop := rfl

/-- An identity 2-cell of `K^co` is an identity 2-cell of `K`. -/
@[simp] lemma unop_eqToHom {f g : a ⟶ b} (h : f = g) :
    (eqToHom h).unop = eqToHom (congrArg homUnco h).symm := by
  subst h
  rfl

/-- A 2-cell of `K` regarded in `K^co` and back is itself. -/
@[simp] lemma unop_op {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) :
    (η.op : homCo g ⟶ homCo f).unop = η := rfl

/-- Left whiskering in `K^co` is left whiskering in `K`. -/
@[simp] lemma unop_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (f ◁ η).unop = homUnco f ◁ η.unop := rfl

/-- Right whiskering in `K^co` is right whiskering in `K`. -/
@[simp] lemma unop_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (η ▷ h).unop = η.unop ▷ homUnco h := rfl

/-- The associator of `K^co` is the inverse associator of `K`. -/
@[simp] lemma unop_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom.unop = (α_ (homUnco f) (homUnco g) (homUnco h)).inv := rfl

/-- The inverse associator of `K^co` is the associator of `K`. -/
@[simp] lemma unop_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv.unop = (α_ (homUnco f) (homUnco g) (homUnco h)).hom := rfl

end Cells

/-! ## Left extensions in `K^co` -/

variable {I X c c' : Obj}

/-- A left extension in `K^co` as a right extension in `K`. -/
def toRight {k : I ⟶ X} {d : I ⟶ c}
    (L : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d)) : RightExt k d :=
  RightExt.mk (homUnco L.ext) L.unit.unop

/-- A right extension in `K` as a left extension in `K^co`. -/
def ofRight {k : I ⟶ X} {d : I ⟶ c} (R : RightExt k d) :
    LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d) :=
  LeftExt.mk (homCo R.ext) R.counit.op

/-- `toRight` undoes `ofRight`. -/
@[simp] lemma toRight_ofRight {k : I ⟶ X} {d : I ⟶ c} (R : RightExt k d) :
    toRight (ofRight R) = R := rfl

/-- `ofRight` undoes `toRight`. -/
@[simp] lemma ofRight_toRight {k : I ⟶ X} {d : I ⟶ c}
    (L : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d)) :
    ofRight (toRight L) = L := rfl

/-- `toRight` is injective. -/
lemma toRight_inj {k : I ⟶ X} {d : I ⟶ c}
    {L M : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d)} :
    toRight L = toRight M ↔ L = M :=
  ⟨fun h => by rw [← ofRight_toRight L, h, ofRight_toRight], fun h => h ▸ rfl⟩

/-- `ofRight` is injective. -/
lemma ofRight_inj {k : I ⟶ X} {d : I ⟶ c} {R R' : RightExt k d} :
    ofRight R = ofRight R' ↔ R = R' :=
  ⟨fun h => by rw [← toRight_ofRight R, h, toRight_ofRight], fun h => h ▸ rfl⟩

/-- A morphism of left extensions in `K^co` as a morphism of right extensions in `K`, in the
opposite direction. -/
def homToRight {k : I ⟶ X} {d : I ⟶ c}
    {L M : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d)} (m : L ⟶ M) :
    toRight M ⟶ toRight L :=
  RightExt.homMk (LeftExt.homCell m).unop congr(($(LeftExt.w m)).unop)

/-- A morphism of right extensions in `K` as a morphism of left extensions in `K^co`, in the
opposite direction. -/
def homOfRight {k : I ⟶ X} {d : I ⟶ c} {R S : RightExt k d} (m : R ⟶ S) :
    ofRight S ⟶ ofRight R :=
  LeftExt.homMk (RightExt.homCell m).op congr(($(RightExt.w m)).op)

/-- Initial left extensions in `K^co` are terminal right extensions in `K`. -/
lemma isInitial_iff {k : I ⟶ X} {d : I ⟶ c}
    (L : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d)) :
    Nonempty (IsInitial L) ↔ Nonempty (IsTerminal (toRight L)) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨IsTerminal.ofUniqueHom (fun Y => homToRight (h.to (ofRight Y)))
      (fun Y m => RightExt.hom_ext (Quiver.Hom.op_inj (LeftExt.hom_ext_iff.mp
        (h.hom_ext (homOfRight m) (h.to (ofRight Y))))))⟩
  · rintro ⟨h⟩
    exact ⟨IsInitial.ofUniqueHom (fun Y => homOfRight (h.from (toRight Y)))
      (fun Y m => LeftExt.hom_ext (Quiver.Hom.unop_inj (RightExt.hom_ext_iff.mp
        (h.hom_ext (homToRight m) (h.from (toRight Y))))))⟩

/-- Quotient-initial left extensions in `K^co` are subterminal right extensions in `K`. -/
lemma quotientInitial_iff {k : I ⟶ X} {d : I ⟶ c}
    (L : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d)) :
    QuotientInitial L ↔ Subterminal (toRight L) := by
  constructor
  · intro h R a b
    exact RightExt.hom_ext (Quiver.Hom.op_inj (LeftExt.hom_ext_iff.mp
      ((h (ofRight R)).elim (homOfRight a) (homOfRight b))))
  · intro h M
    exact ⟨fun a b => LeftExt.hom_ext (Quiver.Hom.unop_inj (RightExt.hom_ext_iff.mp
      (h (homToRight a) (homToRight b))))⟩

/-- Post-composition in `K^co` corresponds to post-composition in `K`. -/
lemma toRight_push (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c')
    (L : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d)) :
    toRight (L.whisker (homCo f)) = (toRight L).whisker f := rfl

/-- `f` preserves left Kan extensions in `K^co` iff it preserves right Kan extensions in `K`. -/
theorem preservesLeftKan_iff (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') :
    PreservesLeftKan (Obj := Objᶜᵒ) (homCo k) (homCo d) (homCo f) ↔
      PreservesRightKan k d f := by
  rw [UlmerBialgebras.preservesLeftKan_iff, UlmerBialgebras.preservesRightKan_iff]
  constructor
  · intro h R hR
    exact (isInitial_iff (d := d ≫ f) _).1 (h (ofRight R) ((isInitial_iff _).2 hR))
  · intro h L hL
    exact (isInitial_iff (d := d ≫ f) _).2 (h _ ((isInitial_iff L).1 hL))

/-- Post-composition in `K^co` hits `M` exactly when the corresponding post-composition in `K`
hits `toRight M`. -/
lemma whisker_eq_iff (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c')
    (L : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d))
    (M : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo (d ≫ f))) :
    L.whisker (homCo f) = M ↔ (toRight L).whisker f = toRight M := by
  rw [← toRight_push]
  exact toRight_inj.symm

/-- `f` strictly creates left Kan extensions in `K^co` iff it strictly creates right Kan
extensions in `K`. -/
theorem strictlyCreatesLeftKan_iff (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') :
    StrictlyCreatesLeftKan (Obj := Objᶜᵒ) (homCo k) (homCo d) (homCo f) ↔
      StrictlyCreatesRightKan k d f := by
  have key := whisker_eq_iff k d f
  constructor
  · intro h R hR
    obtain ⟨⟨L, hL, hu⟩, hi⟩ := h (ofRight R) ((isInitial_iff _).2 hR)
    refine ⟨⟨toRight L, (key L (ofRight R)).1 hL, fun R' hR' => ?_⟩, fun R' hR' => ?_⟩
    · exact toRight_inj.mpr (hu (ofRight R') ((key _ _).2 hR'))
    · exact (isInitial_iff (ofRight R')).1 (hi _ ((key _ _).2 hR'))
  · intro h M hM
    obtain ⟨⟨R, hR, hu⟩, hi⟩ := h (toRight M) ((isInitial_iff M).1 hM)
    refine ⟨⟨ofRight R, (key _ _).2 hR, fun L hL => ?_⟩, fun L hL => ?_⟩
    · exact ofRight_inj.mpr (hu (toRight L) ((key _ _).1 hL))
    · exact (isInitial_iff L).2 (hi _ ((key _ _).1 hL))

/-- Joint creation of initial left extensions in `K^co` is joint creation of terminal right
extensions in `K`. -/
theorem jointlyStrictlyCreatesInitial_iff {ι : Type*} {cs : ι → Obj}
    (k : I ⟶ X) (d : I ⟶ c) (f : ∀ i, c ⟶ cs i) :
    JointlyStrictlyCreatesInitial
      (fun i => Bicategory.LeftExtension.whiskering (B := Objᶜᵒ)
        (f := homCo k) (g := homCo d) (homCo (f i))) ↔
    JointlyStrictlyCreatesTerminal
      (fun i => Bicategory.RightExtension.whiskering (f := k) (g := d) (f i)) := by
  have key : ∀ (L : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d))
      (b : ∀ i, LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo (d ≫ f i))),
      (∀ i, L.whisker (homCo (f i)) = b i) ↔
      (∀ i, (toRight L).whisker (f i) = toRight (d := d ≫ f i) (b i)) :=
    fun L b => forall_congr' fun i => whisker_eq_iff k d (f i) L (b i)
  constructor
  · intro h b hb
    have hbi : Nonempty (IsInitial (fun i => ofRight (b i))) :=
      ⟨isInitialPi (fun i =>
        ((isInitial_iff (ofRight (b i))).2 ⟨isTerminalPiApply hb.some i⟩).some)⟩
    obtain ⟨⟨L, hL, hu⟩, hi⟩ := h (fun i => ofRight (b i)) hbi
    refine ⟨⟨toRight L, (key L _).1 hL, fun R hR => ?_⟩, fun R hR => ?_⟩
    · exact toRight_inj.mpr (hu (ofRight R) ((key _ _).2 hR))
    · exact (isInitial_iff (ofRight R)).1 (hi _ ((key _ _).2 hR))
  · intro h b hb
    have hbt : Nonempty (IsTerminal (fun i => toRight (d := d ≫ f i) (b i))) :=
      ⟨isTerminalPi (fun i => ((isInitial_iff _).1 ⟨isInitialPiApply hb.some i⟩).some)⟩
    obtain ⟨⟨R, hR, hu⟩, hi⟩ := h (fun i => toRight (d := d ≫ f i) (b i)) hbt
    refine ⟨⟨ofRight R, (key _ _).2 hR, fun L hL => ?_⟩, fun L hL => ?_⟩
    · exact ofRight_inj.mpr (hu (toRight L) ((key _ _).1 hL))
    · exact (isInitial_iff L).2 (hi _ ((key _ _).1 hL))

/-- Joint strict creation of quotient-initial left extensions in `K^co` is joint strict creation of
subterminal right extensions in `K`. -/
theorem jointlyStrictlyCreatesQuotientInitial_iff {ι : Type*} {cs : ι → Obj}
    (k : I ⟶ X) (d : I ⟶ c) (f : ∀ i, c ⟶ cs i) :
    JointlyStrictlyCreatesQuotientInitial
      (fun i => Bicategory.LeftExtension.whiskering (B := Objᶜᵒ)
        (f := homCo k) (g := homCo d) (homCo (f i))) ↔
    JointlyStrictlyCreatesSubterminal
      (fun i => Bicategory.RightExtension.whiskering (f := k) (g := d) (f i)) := by
  have key : ∀ (L : LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo d))
      (b : ∀ i, LeftExt (Obj := Objᶜᵒ) (homCo k) (homCo (d ≫ f i))),
      (∀ i, L.whisker (homCo (f i)) = b i) ↔
      (∀ i, (toRight L).whisker (f i) = toRight (d := d ≫ f i) (b i)) :=
    fun L b => forall_congr' fun i => whisker_eq_iff k d (f i) L (b i)
  constructor
  · intro h b hb
    obtain ⟨⟨L, hL, hu⟩, hi⟩ :=
      h (fun i => ofRight (b i)) (fun i => (quotientInitial_iff (ofRight (b i))).2 (hb i))
    refine ⟨⟨toRight L, (key L _).1 hL, fun R hR => ?_⟩, fun R hR => ?_⟩
    · exact toRight_inj.mpr (hu (ofRight R) ((key _ _).2 hR))
    · exact (quotientInitial_iff (ofRight R)).1 (hi _ ((key _ _).2 hR))
  · intro h b hb
    obtain ⟨⟨R, hR, hu⟩, hi⟩ :=
      h (fun i => toRight (d := d ≫ f i) (b i))
        (fun i => (quotientInitial_iff (d := d ≫ f i) (b i)).1 (hb i))
    refine ⟨⟨ofRight R, (key _ _).2 hR, fun L hL => ?_⟩, fun L hL => ?_⟩
    · exact ofRight_inj.mpr (hu (toRight L) ((key _ _).1 hL))
    · exact (quotientInitial_iff L).2 (hi _ ((key _ _).1 hL))

/-! ## PIE limits in `K^co` -/

/-- A product in `K` is a product in `K^co`. -/
def product {ι : Type s} {cs : ι → Obj} (P : Product cs) :
    Product (Obj := Objᶜᵒ) (fun i => co (cs i)) where
  pt := co P.pt
  π i := homCo (P.π i)
  lift g := op (P.lift fun i => homUnco (g i))
  lift_π _ i := congrArg op (P.lift_π _ i)
  lift_uniq h := congr(op $(P.lift_uniq (homUnco h)))
  lift₂ α := (P.lift₂ fun i => (α i).unop).op
  lift₂_π _ i := Quiver.Hom.unop_inj (P.lift₂_π _ i)
  lift₂_uniq β := Quiver.Hom.unop_inj (P.lift₂_uniq β.unop)

/-- An equifier in `K` is an equifier in `K^co`. -/
def equifier {a b : Obj} {f g : a ⟶ b} {η θ : g ⟶ f} (E : Equifier η θ) :
    Equifier (Obj := Objᶜᵒ) (cellCo η)
      (cellCo θ) where
  pt := co E.pt
  e := homCo E.e
  cond := congr(($E.cond).op)
  lift h H := op (E.lift (homUnco h) congr(($H).unop))
  lift_e _ _ := congr(op $(E.lift_e _ _))
  lift_uniq k _ _ hk := congr(op $(E.lift_uniq (homUnco k) _ _ congr(unop $hk)))
  full β := by
    obtain ⟨α, hα⟩ := E.full β.unop
    exact ⟨α.op, Quiver.Hom.unop_inj hα⟩
  faithful _ _ h := Quiver.Hom.unop_inj (E.faithful _ _ congr(($h).unop))

/-- The inserter of `(g, f)` in `K` is the inserter of `(f, g)` in `K^co`. -/
def inserter {a b : Obj} {f g : a ⟶ b} (I : Inserter g f) :
    Inserter (Obj := Objᶜᵒ) (homCo f) (homCo g) where
  pt := co I.pt
  u := homCo I.u
  φ := I.φ.op
  lift h α := op (I.lift (homUnco h) α.unop)
  lift_u _ _ := congr(op $(I.lift_u _ _))
  lift_φ h α := Quiver.Hom.unop_inj (by
    simp only [unop_comp, unop_eqToHom, Category.assoc]
    exact (I.lift_φ (homUnco h) α.unop).trans (Category.assoc _ _ _).symm)
  lift_uniq k h α hu hφ := congr(op $(I.lift_uniq (homUnco k) (homUnco h) α.unop
    congr(unop $hu)
    (by
      have h' := congr(($hφ).unop)
      simp only [unop_comp, unop_eqToHom, Category.assoc] at h'
      exact h'.trans (Category.assoc _ _ _))))
  lift₂ α H := (I.lift₂ α.unop (by
    have h' := congr(($H).unop).symm
    simp only [unop_comp, Category.assoc] at h'
    rw [Category.assoc, Category.assoc]
    exact h')).op
  lift₂_u _ _ := Quiver.Hom.unop_inj (I.lift₂_u _ _)
  lift₂_uniq _ _ h := Quiver.Hom.unop_inj (I.lift₂_uniq _ _ congr(($h).unop))

end BicatCo

end UlmerBialgebras
