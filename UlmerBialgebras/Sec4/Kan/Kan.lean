module

public import UlmerBialgebras.Sec3.Models.Bialgebra
public import Mathlib.CategoryTheory.Bicategory.Extension
public import Mathlib.CategoryTheory.Subterminal
public import Foundations.CategoryTheory.Limits.EmptyPreserves
public import Foundations.CategoryTheory.Bicategory.KanBridges

/-!
# Internal limits: Kan extensions and their lifting along PIE limits

This file formalizes the basic definitions of Section 4 of *A Syntactic Approach to Ulmer's
Bialgebras*, Definitions 4.1--4.4, in Mathlib's vocabulary and for any bicategory:

* `UlmerBialgebras.QuotientInitial`, `UlmerBialgebras.Subterminal` — Definition 4.1;
* `UlmerBialgebras.LeftExt`, `UlmerBialgebras.RightExt` — Definition 4.2, Mathlib's categories
  `Bicategory.LeftExtension` and `Bicategory.RightExtension`, with post-composition `f_*` given by
  `Bicategory.LeftExtension.whiskering` and `Bicategory.RightExtension.whiskering`;
* `UlmerBialgebras.StrictlyCreatesInitial`, `UlmerBialgebras.CreatesInitial`,
  `UlmerBialgebras.JointlyPreservesInitial`, `UlmerBialgebras.JointlyReflectsInitial`,
  `UlmerBialgebras.JointlyCreatesInitial`, `UlmerBialgebras.JointlyStrictlyCreatesInitial`
  (and their terminal duals) — Definition 4.3, with single-functor preservation and reflection
  given by Mathlib's `Limits.PreservesColimit (Functor.empty.{0} _)` and
  `Limits.ReflectsColimit (Functor.empty.{0} _)` (and limit duals);
* `UlmerBialgebras.PreservesLeftKan`, `UlmerBialgebras.ReflectsLeftKan`,
  `UlmerBialgebras.CreatesLeftKan`, `UlmerBialgebras.StrictlyCreatesLeftKan` (and their right
  duals) — Definition 4.4.

Theorem 4.7 (lifting of Kan extensions along products, inserters and equifiers) is proved
in `KanProduct.lean`, `KanInserter.lean` and `KanEquifier.lean`; Corollary 4.8 is in
`KanBialgebra.lean`, and the supports (Definition 3.16) and Corollaries 4.11--4.12 are in
`KanModel.lean`.

## Main results

* `UlmerBialgebras.QuotientInitial`, `UlmerBialgebras.Subterminal`: Definition 4.1.
* `UlmerBialgebras.LeftExt`, `UlmerBialgebras.RightExt`: the categories of left and right extensions
  (Definition 4.2), Mathlib's `Bicategory.LeftExtension` and `Bicategory.RightExtension`.
* `UlmerBialgebras.StrictlyCreatesInitial`, `UlmerBialgebras.CreatesInitial`,
  `UlmerBialgebras.JointlyStrictlyCreatesInitial`: Definition 4.3.
* `UlmerBialgebras.preservesInitial_of_strictlyCreatesInitial`: a functor strictly creating initial
  objects preserves them.
* `UlmerBialgebras.PreservesLeftKan`, `UlmerBialgebras.StrictlyCreatesLeftKan`: Definition 4.4.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions 4.1–4.4
* [R. Street, R. Walters,
  *Yoneda structures on 2-categories*][streetYonedaStructures2categories1978]
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

/-! ## Definition 4.1 -/

/-- An object is **quotient initial** if there is at most one morphism out of it. -/
def QuotientInitial {A : Type*} [Category A] (a : A) : Prop := ∀ b : A, Subsingleton (a ⟶ b)

/-- An object is **subterminal** if there is at most one morphism into it: Mathlib's
`CategoryTheory.IsSubterminal`. -/
abbrev Subterminal {A : Type*} [Category A] (a : A) : Prop := IsSubterminal a

/-! ## Reflection of initial and terminal objects along fully faithful functors -/

/-- A fully faithful functor reflects initial objects. -/
noncomputable def isInitialOfFullyFaithful {C : Type*} [Category C] {D : Type*} [Category D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {X : C} (h : Limits.IsInitial (F.obj X)) :
    Limits.IsInitial X :=
  Limits.IsInitial.ofUniqueHom (fun Y => F.preimage (h.to (F.obj Y)))
    (fun _ _ => F.map_injective (by simp only [Functor.map_preimage]; exact h.hom_ext _ _))

/-- A fully faithful functor which is surjective on objects preserves initial objects. -/
noncomputable def isInitialObjOfFullyFaithful {C : Type*} [Category C] {D : Type*} [Category D]
    (F : C ⥤ D) [F.Full] (hsurj : ∀ b : D, ∃ a : C, F.obj a = b) {X : C}
    (h : Limits.IsInitial X) : Limits.IsInitial (F.obj X) := by
  refine Limits.IsInitial.ofUniqueHom
    (fun b => F.map (h.to (hsurj b).choose) ≫ eqToHom (hsurj b).choose_spec) ?_
  intro b m
  have hm : m ≫ eqToHom (hsurj b).choose_spec.symm = F.map (h.to (hsurj b).choose) := by
    rw [← F.map_preimage (m ≫ eqToHom (hsurj b).choose_spec.symm)]
    exact F.congr_map (h.hom_ext _ _)
  rw [← hm]
  simp

/-- A fully faithful functor which is surjective on objects preserves terminal objects. -/
noncomputable def isTerminalObjOfFullyFaithful {C : Type*} [Category C] {D : Type*} [Category D]
    (F : C ⥤ D) [F.Full] (hsurj : ∀ b : D, ∃ a : C, F.obj a = b) {X : C}
    (h : Limits.IsTerminal X) : Limits.IsTerminal (F.obj X) := by
  refine Limits.IsTerminal.ofUniqueHom
    (fun b => eqToHom (hsurj b).choose_spec.symm ≫ F.map (h.from (hsurj b).choose)) ?_
  intro b m
  have hm : eqToHom (hsurj b).choose_spec ≫ m = F.map (h.from (hsurj b).choose) := by
    rw [← F.map_preimage (eqToHom (hsurj b).choose_spec ≫ m)]
    exact F.congr_map (h.hom_ext _ _)
  rw [← hm]
  simp

/-! ## Initial and terminal objects in a product of categories -/

/-- A componentwise initial family is initial in the product category. -/
noncomputable def isInitialPi {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)] {b : ∀ i, B i}
    (h : ∀ i, Limits.IsInitial (b i)) : Limits.IsInitial b :=
  Limits.IsInitial.ofUniqueHom (fun x i => (h i).to (x i))
    (fun _ _ => funext fun i => (h i).hom_ext _ _)

/-- A componentwise terminal family is terminal in the product category. -/
noncomputable def isTerminalPi {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)] {b : ∀ i, B i}
    (h : ∀ i, Limits.IsTerminal (b i)) : Limits.IsTerminal b :=
  Limits.IsTerminal.ofUniqueHom (fun x i => (h i).from (x i))
    (fun _ _ => funext fun i => (h i).hom_ext _ _)

/-- Each component of an initial object of a product category is initial. -/
noncomputable def isInitialPiApply {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)]
    {b : ∀ i, B i} (h : Limits.IsInitial b) (i : ι) : Limits.IsInitial (b i) := by
  classical
  refine Limits.IsInitial.ofUniqueHom
    (fun x => (h.to (Function.update b i x)) i ≫ eqToHom (Function.update_self i x b)) ?_
  intro x m
  have key : h.to (Function.update b i x) = (fun j =>
      if hj : j = i then (by subst hj; exact m ≫ eqToHom (Function.update_self j x b).symm)
      else eqToHom (Function.update_of_ne hj x b).symm) := h.hom_ext _ _
  have h2 := funext_iff.mp key i
  simp only [dite_eq_left] at h2
  rw [h2]; simp

/-- Each component of a terminal object of a product category is terminal. -/
noncomputable def isTerminalPiApply {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)]
    {b : ∀ i, B i} (h : Limits.IsTerminal b) (i : ι) : Limits.IsTerminal (b i) := by
  classical
  refine Limits.IsTerminal.ofUniqueHom
    (fun x => eqToHom (Function.update_self i x b).symm ≫ (h.from (Function.update b i x)) i) ?_
  intro x m
  have key : h.from (Function.update b i x) = (fun j =>
      if hj : j = i then (by subst hj; exact eqToHom (Function.update_self j x b) ≫ m)
      else eqToHom (Function.update_of_ne hj x b)) := h.hom_ext _ _
  have h2 := funext_iff.mp key i
  simp only [dite_eq_left] at h2
  rw [h2]; simp

/-! ## Definition 4.3 -/

variable {A : Type*} [Category A] {B : Type*} [Category B]

/-- A functor **strictly creates initial objects**: every initial object of the target has
a unique preimage, and that preimage is initial. -/
def StrictlyCreatesInitial (F : A ⥤ B) : Prop :=
  ∀ b : B, Nonempty (Limits.IsInitial b) →
    (∃! a : A, F.obj a = b) ∧ ∀ a : A, F.obj a = b → Nonempty (Limits.IsInitial a)

/-- A functor **strictly creates terminal objects**. -/
def StrictlyCreatesTerminal (F : A ⥤ B) : Prop :=
  ∀ b : B, Nonempty (Limits.IsTerminal b) →
    (∃! a : A, F.obj a = b) ∧ ∀ a : A, F.obj a = b → Nonempty (Limits.IsTerminal a)

/-- A functor strictly creating initial objects preserves them, as soon as the target has an
initial object. -/
lemma preservesInitial_of_strictlyCreatesInitial (F : A ⥤ B) (h : StrictlyCreatesInitial F)
    {b₀ : B} (hb₀ : Nonempty (Limits.IsInitial b₀)) :
    Limits.PreservesColimit (Functor.empty.{0} A) F := by
  rw [Limits.preservesColimit_empty_iff]
  intro a ha
  obtain ⟨⟨a₀, ha₀, -⟩, hinit⟩ := h b₀ hb₀
  have i : a ≅ a₀ := ha.some.uniqueUpToIso (hinit a₀ ha₀).some
  exact ⟨Limits.IsInitial.ofIso hb₀.some ((eqToIso ha₀).symm ≪≫ (F.mapIso i).symm)⟩

/-- A family of functors **jointly strictly creates initial objects**. -/
def JointlyStrictlyCreatesInitial {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)]
    (F : ∀ i, A ⥤ B i) : Prop :=
  ∀ b : ∀ i, B i, Nonempty (Limits.IsInitial b) →
    (∃! a : A, ∀ i, (F i).obj a = b i) ∧
      ∀ a : A, (∀ i, (F i).obj a = b i) → Nonempty (Limits.IsInitial a)

/-- A family of functors **jointly strictly creates terminal objects**. -/
def JointlyStrictlyCreatesTerminal {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)]
    (F : ∀ i, A ⥤ B i) : Prop :=
  ∀ b : ∀ i, B i, Nonempty (Limits.IsTerminal b) →
    (∃! a : A, ∀ i, (F i).obj a = b i) ∧
      ∀ a : A, (∀ i, (F i).obj a = b i) → Nonempty (Limits.IsTerminal a)

/-- A family of functors **jointly strictly creates quotient initial objects**: every family of
quotient initial objects has a unique lift, and every lift of it is quotient initial. -/
def JointlyStrictlyCreatesQuotientInitial {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)]
    (F : ∀ i, A ⥤ B i) : Prop :=
  ∀ b : ∀ i, B i, (∀ i, QuotientInitial (b i)) →
    (∃! a : A, ∀ i, (F i).obj a = b i) ∧ ∀ a : A, (∀ i, (F i).obj a = b i) → QuotientInitial a

/-- A family of functors **jointly strictly creates subterminal objects**: every family of
subterminal objects has a unique lift, and every lift of it is subterminal. -/
def JointlyStrictlyCreatesSubterminal {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)]
    (F : ∀ i, A ⥤ B i) : Prop :=
  ∀ b : ∀ i, B i, (∀ i, Subterminal (b i)) →
    (∃! a : A, ∀ i, (F i).obj a = b i) ∧ ∀ a : A, (∀ i, (F i).obj a = b i) → Subterminal a

/-! ### Definition 4.3 (4): creation and joint forms -/

/-- A functor **creates initial objects** (Definition 4.3 (4)): "whenever `D` has an initial
object, then `C` has one and `F` preserves and reflects initial objects". -/
def CreatesInitial (F : A ⥤ B) : Prop :=
  Limits.HasInitial B →
    Limits.HasInitial A ∧
      Limits.PreservesColimit (Functor.empty.{0} A) F ∧
      Limits.ReflectsColimit (Functor.empty.{0} A) F

/-- A functor **creates terminal objects**: the dual of `CreatesInitial`. -/
def CreatesTerminal (F : A ⥤ B) : Prop :=
  Limits.HasTerminal B →
    Limits.HasTerminal A ∧
      Limits.PreservesLimit (Functor.empty.{0} A) F ∧
      Limits.ReflectsLimit (Functor.empty.{0} A) F

/-! The joint forms. Definition 4.3 identifies a family `(F_i : C → D_i)_i` with the induced
functor `C → ∏_i D_i`, which is `Functor.pi' F`. -/

section Jointly

variable {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)]

/-- A family of functors **jointly preserves initial objects** (Definition 4.3 (1)). -/
def JointlyPreservesInitial (F : ∀ i, A ⥤ B i) : Prop :=
  Limits.PreservesColimit (Functor.empty.{0} A) (Functor.pi' F)

/-- A family of functors **jointly preserves terminal objects**. -/
def JointlyPreservesTerminal (F : ∀ i, A ⥤ B i) : Prop :=
  Limits.PreservesLimit (Functor.empty.{0} A) (Functor.pi' F)

/-- A family of functors **jointly reflects initial objects** (Definition 4.3 (2)). -/
def JointlyReflectsInitial (F : ∀ i, A ⥤ B i) : Prop :=
  Limits.ReflectsColimit (Functor.empty.{0} A) (Functor.pi' F)

/-- A family of functors **jointly reflects terminal objects**. -/
def JointlyReflectsTerminal (F : ∀ i, A ⥤ B i) : Prop :=
  Limits.ReflectsLimit (Functor.empty.{0} A) (Functor.pi' F)

/-- A family of functors **jointly creates initial objects** (Definition 4.3 (4)). -/
def JointlyCreatesInitial (F : ∀ i, A ⥤ B i) : Prop := CreatesInitial (Functor.pi' F)

/-- A family of functors **jointly creates terminal objects**. -/
def JointlyCreatesTerminal (F : ∀ i, A ⥤ B i) : Prop := CreatesTerminal (Functor.pi' F)

end Jointly

/-! ### Sanity lemmas for Definition 4.3 -/

/-- A functor strictly creating terminal objects preserves them, as soon as the target has a
terminal object. -/
lemma preservesTerminal_of_strictlyCreatesTerminal (F : A ⥤ B) (h : StrictlyCreatesTerminal F)
    {b₀ : B} (hb₀ : Nonempty (Limits.IsTerminal b₀)) :
    Limits.PreservesLimit (Functor.empty.{0} A) F := by
  rw [Limits.preservesLimit_empty_iff]
  intro a ha
  obtain ⟨⟨a₀, ha₀, -⟩, hterm⟩ := h b₀ hb₀
  have i : a ≅ a₀ := ha.some.uniqueUpToIso (hterm a₀ ha₀).some
  exact ⟨Limits.IsTerminal.ofIso hb₀.some ((eqToIso ha₀).symm ≪≫ (F.mapIso i).symm)⟩

/-- Strict creation of initial objects implies creation. -/
lemma createsInitial_of_strictlyCreatesInitial (F : A ⥤ B) (h : StrictlyCreatesInitial F) :
    CreatesInitial F := by
  intro hB
  obtain ⟨b₀, hb₀⟩ := (Limits.hasInitial_iff_exists_isInitial B).mp hB
  obtain ⟨⟨a₀, ha₀, -⟩, hinit⟩ := h b₀ hb₀
  refine ⟨(Limits.hasInitial_iff_exists_isInitial A).mpr ⟨a₀, hinit a₀ ha₀⟩,
    preservesInitial_of_strictlyCreatesInitial F h hb₀, ?_⟩
  rw [Limits.reflectsColimit_empty_iff]
  exact fun a ha => (h (F.obj a) ha).2 a rfl

/-- Strict creation of terminal objects implies creation. -/
lemma createsTerminal_of_strictlyCreatesTerminal (F : A ⥤ B) (h : StrictlyCreatesTerminal F) :
    CreatesTerminal F := by
  intro hB
  obtain ⟨b₀, hb₀⟩ := (Limits.hasTerminal_iff_exists_isTerminal B).mp hB
  obtain ⟨⟨a₀, ha₀, -⟩, hterm⟩ := h b₀ hb₀
  refine ⟨(Limits.hasTerminal_iff_exists_isTerminal A).mpr ⟨a₀, hterm a₀ ha₀⟩,
    preservesTerminal_of_strictlyCreatesTerminal F h hb₀, ?_⟩
  rw [Limits.reflectsLimit_empty_iff]
  exact fun a ha => (h (F.obj a) ha).2 a rfl

/-- A functor creating initial objects preserves them, as soon as the target has one. -/
lemma preservesInitial_of_createsInitial (F : A ⥤ B) (h : CreatesInitial F) {b₀ : B}
    (hb₀ : Nonempty (Limits.IsInitial b₀)) :
    Limits.PreservesColimit (Functor.empty.{0} A) F :=
  (h ((Limits.hasInitial_iff_exists_isInitial B).mpr ⟨b₀, hb₀⟩)).2.1

/-- A functor creating initial objects reflects them, as soon as the target has one. -/
lemma reflectsInitial_of_createsInitial (F : A ⥤ B) (h : CreatesInitial F) {b₀ : B}
    (hb₀ : Nonempty (Limits.IsInitial b₀)) :
    Limits.ReflectsColimit (Functor.empty.{0} A) F :=
  (h ((Limits.hasInitial_iff_exists_isInitial B).mpr ⟨b₀, hb₀⟩)).2.2

/-- A functor creating terminal objects preserves them, as soon as the target has one. -/
lemma preservesTerminal_of_createsTerminal (F : A ⥤ B) (h : CreatesTerminal F) {b₀ : B}
    (hb₀ : Nonempty (Limits.IsTerminal b₀)) :
    Limits.PreservesLimit (Functor.empty.{0} A) F :=
  (h ((Limits.hasTerminal_iff_exists_isTerminal B).mpr ⟨b₀, hb₀⟩)).2.1

/-- A functor creating terminal objects reflects them, as soon as the target has one. -/
lemma reflectsTerminal_of_createsTerminal (F : A ⥤ B) (h : CreatesTerminal F) {b₀ : B}
    (hb₀ : Nonempty (Limits.IsTerminal b₀)) :
    Limits.ReflectsLimit (Functor.empty.{0} A) F :=
  (h ((Limits.hasTerminal_iff_exists_isTerminal B).mpr ⟨b₀, hb₀⟩)).2.2

section Jointly

variable {ι : Type*} {B : ι → Type*} [∀ i, Category (B i)]

/-- Joint strict creation of initial objects is strict creation by the induced functor. -/
lemma strictlyCreatesInitial_pi' {F : ∀ i, A ⥤ B i} (h : JointlyStrictlyCreatesInitial F) :
    StrictlyCreatesInitial (Functor.pi' F) := by
  intro b hb
  obtain ⟨⟨a, ha, hu⟩, hi⟩ := h b hb
  exact ⟨⟨a, funext ha, fun a' h' => hu a' fun i => funext_iff.mp h' i⟩,
    fun a' h' => hi a' fun i => funext_iff.mp h' i⟩

/-- Joint strict creation of terminal objects is strict creation by the induced functor. -/
lemma strictlyCreatesTerminal_pi' {F : ∀ i, A ⥤ B i} (h : JointlyStrictlyCreatesTerminal F) :
    StrictlyCreatesTerminal (Functor.pi' F) := by
  intro b hb
  obtain ⟨⟨a, ha, hu⟩, hi⟩ := h b hb
  exact ⟨⟨a, funext ha, fun a' h' => hu a' fun i => funext_iff.mp h' i⟩,
    fun a' h' => hi a' fun i => funext_iff.mp h' i⟩

/-- Joint strict creation of initial objects implies joint creation. -/
lemma jointlyCreatesInitial_of_jointlyStrictlyCreatesInitial {F : ∀ i, A ⥤ B i}
    (h : JointlyStrictlyCreatesInitial F) : JointlyCreatesInitial F :=
  createsInitial_of_strictlyCreatesInitial _ (strictlyCreatesInitial_pi' h)

/-- Joint strict creation of terminal objects implies joint creation. -/
lemma jointlyCreatesTerminal_of_jointlyStrictlyCreatesTerminal {F : ∀ i, A ⥤ B i}
    (h : JointlyStrictlyCreatesTerminal F) : JointlyCreatesTerminal F :=
  createsTerminal_of_strictlyCreatesTerminal _ (strictlyCreatesTerminal_pi' h)

end Jointly

section Extensions

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-! ## Definition 4.2: categories of extensions -/

/-- A left extension of `d` along `k`: a 1-cell `l` together with a 2-cell `d ⟹ k l`; Mathlib's
`Bicategory.LeftExtension k d`. -/
abbrev LeftExt {I X c : Obj} (k : I ⟶ X) (d : I ⟶ c) := Bicategory.LeftExtension k d

/-- A right extension of `d` along `k`: a 1-cell `l` together with a 2-cell `k l ⟹ d`; Mathlib's
`Bicategory.RightExtension k d`. -/
abbrev RightExt {I X c : Obj} (k : I ⟶ X) (d : I ⟶ c) := Bicategory.RightExtension k d

/-- The left extension given by a 1-cell `l` and a 2-cell `d ⟹ k l`. -/
abbrev LeftExt.mk {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (ext : X ⟶ c) (unit : d ⟶ k ≫ ext) :
    LeftExt k d := Bicategory.LeftExtension.mk ext unit

/-- The right extension given by a 1-cell `l` and a 2-cell `k l ⟹ d`. -/
abbrev RightExt.mk {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (ext : X ⟶ c) (counit : k ≫ ext ⟶ d) :
    RightExt k d := Bicategory.RightExtension.mk ext counit

/-- The extending 1-cell of a left extension. -/
abbrev LeftExt.ext {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (L : LeftExt k d) : X ⟶ c :=
  Bicategory.LeftExtension.extension L

/-- The extending 1-cell of a right extension. -/
abbrev RightExt.ext {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (L : RightExt k d) : X ⟶ c :=
  Bicategory.RightExtension.extension L

/-- The comparison 2-cell of a left extension. -/
abbrev LeftExt.unit {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (L : LeftExt k d) : d ⟶ k ≫ L.ext :=
  Bicategory.LeftExtension.unit L

/-- The comparison 2-cell of a right extension. -/
abbrev RightExt.counit {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (L : RightExt k d) :
    k ≫ L.ext ⟶ d :=
  Bicategory.RightExtension.counit L

/-! ### The interface of morphisms of extensions

The category of left extensions is Mathlib's `StructuredArrow d (precomp _ k)`, and that of right
extensions is `CostructuredArrow (precomp _ k) d`. The library uses them only through the 2-cell of
a morphism, its compatibility with the comparison 2-cells, the morphism given by a compatible
2-cell, and extensionality. -/

namespace LeftExt

variable {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L L' L'' : LeftExt k d}

/-- The 2-cell `L.ext ⟶ L'.ext` of a morphism of left extensions. -/
abbrev homCell (α : L ⟶ L') : L.ext ⟶ L'.ext := α.right

/-- A morphism of left extensions is compatible with the comparison 2-cells. -/
lemma w (α : L ⟶ L') : L.unit ≫ k ◁ homCell α = L'.unit := Bicategory.LeftExtension.w α

/-- The morphism of left extensions given by a compatible 2-cell. -/
abbrev homMk (η : L.ext ⟶ L'.ext) (w : L.unit ≫ k ◁ η = L'.unit) : L ⟶ L' :=
  Bicategory.LeftExtension.homMk η w

/-- The 2-cell of `homMk η w` is `η`. -/
@[simp] lemma homCell_homMk (η : L.ext ⟶ L'.ext) (w : L.unit ≫ k ◁ η = L'.unit) :
    homCell (homMk η w) = η := rfl

/-- The 2-cell of the identity is the identity. -/
@[simp] lemma homCell_id (L : LeftExt k d) : homCell (𝟙 L) = 𝟙 L.ext := rfl

/-- The 2-cell of a composite is the composite of the 2-cells. -/
@[simp] lemma homCell_comp (α : L ⟶ L') (β : L' ⟶ L'') :
    homCell (α ≫ β) = homCell α ≫ homCell β := rfl

/-- Morphisms of left extensions are equal when their 2-cells are. -/
@[ext] lemma hom_ext {α β : L ⟶ L'} (h : homCell α = homCell β) : α = β :=
  StructuredArrow.hom_ext α β h

end LeftExt

namespace RightExt

variable {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L L' L'' : RightExt k d}

/-- The 2-cell `L.ext ⟶ L'.ext` of a morphism of right extensions. -/
abbrev homCell (α : L ⟶ L') : L.ext ⟶ L'.ext := α.left

/-- A morphism of right extensions is compatible with the comparison 2-cells. -/
lemma w (α : L ⟶ L') : k ◁ homCell α ≫ L'.counit = L.counit := Bicategory.RightExtension.w α

/-- The morphism of right extensions given by a compatible 2-cell. -/
abbrev homMk (η : L.ext ⟶ L'.ext) (w : k ◁ η ≫ L'.counit = L.counit) : L ⟶ L' :=
  Bicategory.RightExtension.homMk η w

/-- The 2-cell of `homMk η w` is `η`. -/
@[simp] lemma homCell_homMk (η : L.ext ⟶ L'.ext) (w : k ◁ η ≫ L'.counit = L.counit) :
    homCell (homMk η w) = η := rfl

/-- The 2-cell of the identity is the identity. -/
@[simp] lemma homCell_id (L : RightExt k d) : homCell (𝟙 L) = 𝟙 L.ext := rfl

/-- The 2-cell of a composite is the composite of the 2-cells. -/
@[simp] lemma homCell_comp (α : L ⟶ L') (β : L' ⟶ L'') :
    homCell (α ≫ β) = homCell α ≫ homCell β := rfl

/-- Morphisms of right extensions are equal when their 2-cells are. -/
@[ext] lemma hom_ext {α β : L ⟶ L'} (h : homCell α = homCell β) : α = β :=
  CostructuredArrow.hom_ext α β h

end RightExt

/-- Two left extensions with the same underlying 1-cell and the same (transported)
comparison 2-cell are equal. -/
lemma LeftExt.eq_of_ext_eq {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L L' : LeftExt k d}
    (h : L.ext = L'.ext) (h2 : L.unit ≫ eqToHom (by rw [h]) = L'.unit) : L = L' := by
  obtain ⟨⟨⟨⟩⟩, e, u⟩ := L
  obtain ⟨⟨⟨⟩⟩, e', u'⟩ := L'
  cases h
  have h3 : u = u' := (Category.comp_id u).symm.trans h2
  subst h3
  rfl

/-- Two right extensions with the same underlying 1-cell and the same (transported)
comparison 2-cell are equal. -/
lemma RightExt.eq_of_ext_eq {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L L' : RightExt k d}
    (h : L.ext = L'.ext) (h2 : eqToHom (by rw [h]) ≫ L'.counit = L.counit) : L = L' := by
  obtain ⟨e, ⟨⟨⟩⟩, u⟩ := L
  obtain ⟨e', ⟨⟨⟩⟩, u'⟩ := L'
  cases h
  have h3 : u = u' := h2.symm.trans (Category.id_comp u')
  subst h3
  rfl

/-- The extending 1-cell of `LeftExt.mk e u` is `e`. -/
@[simp] lemma LeftExt.mk_ext {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (e : X ⟶ c) (u : d ⟶ k ≫ e) :
    (LeftExt.mk e u).ext = e := rfl

/-- The comparison 2-cell of `LeftExt.mk e u` is `u`. -/
@[simp] lemma LeftExt.mk_unit {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (e : X ⟶ c) (u : d ⟶ k ≫ e) :
    (LeftExt.mk e u).unit = u := rfl

/-- A left extension is `LeftExt.mk` of its 1-cell and its comparison 2-cell. -/
lemma LeftExt.mk_eta {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (L : LeftExt k d) :
    LeftExt.mk L.ext L.unit = L := rfl

/-- The extending 1-cell of `RightExt.mk e u` is `e`. -/
@[simp] lemma RightExt.mk_ext {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (e : X ⟶ c) (u : k ≫ e ⟶ d) :
    (RightExt.mk e u).ext = e := rfl

/-- The comparison 2-cell of `RightExt.mk e u` is `u`. -/
@[simp] lemma RightExt.mk_counit {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} (e : X ⟶ c) (u : k ≫ e ⟶ d) :
    (RightExt.mk e u).counit = u := rfl

/-- The comparison 2-cells of equal left extensions agree. -/
lemma LeftExt.unit_congr {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L L' : LeftExt k d}
    (h : L = L') : L.unit ≫ eqToHom (by rw [h]) = L'.unit := by
  subst h; simp

/-- The comparison 2-cells of equal right extensions agree. -/
lemma RightExt.counit_congr {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {R R' : RightExt k d}
    (h : R = R') : eqToHom congr(k ≫ ($h).ext) ≫ R'.counit = R.counit := by
  subst h; simp

/-- Whiskering a 2-cell `γ : f ⟹ g` by the extending 1-cell of a left extension `L` commutes
with the comparison 2-cells of `L.whisker f` and of `L.whisker g` twisted by `d ◁ γ`. -/
lemma LeftExt.whisker_unit_whiskerLeft {I X c c' : Obj} (k : I ⟶ X) {d : I ⟶ c}
    {f g : c ⟶ c'} (γ : f ⟶ g) (L : LeftExt k d) :
    (L.whisker f).unit ≫ (k ◁ (L.ext ◁ γ)) = d ◁ γ ≫ (L.whisker g).unit := by
  simp only [Bicategory.LeftExtension.whisker_unit, Category.assoc]
  rw [← Bicategory.associator_naturality_right]
  simp only [← Category.assoc, ← Bicategory.whisker_exchange]

/-! ## Definition 4.4 -/

variable {I X c c' : Obj}

/-- `f` preserves the left Kan extension of `d` along `k`. -/
def PreservesLeftKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  Limits.PreservesColimit (Functor.empty.{0} (LeftExt k d))
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) f)

/-- `f` preserves the right Kan extension of `d` along `k`. -/
def PreservesRightKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  Limits.PreservesLimit (Functor.empty.{0} (RightExt k d))
    (Bicategory.RightExtension.whiskering (f := k) (g := d) f)

/-- `f` strictly creates the left Kan extensions of `d` along `k`. -/
def StrictlyCreatesLeftKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  StrictlyCreatesInitial (Bicategory.LeftExtension.whiskering (f := k) (g := d) f)

/-- `f` strictly creates the right Kan extensions of `d` along `k`. -/
def StrictlyCreatesRightKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  StrictlyCreatesTerminal (Bicategory.RightExtension.whiskering (f := k) (g := d) f)

/-- `f` reflects the left Kan extension of `d` along `k` (Definition 4.4): `f_*` reflects
initial objects. -/
def ReflectsLeftKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  Limits.ReflectsColimit (Functor.empty.{0} (LeftExt k d))
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) f)

/-- `f` reflects the right Kan extension of `d` along `k`. -/
def ReflectsRightKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  Limits.ReflectsLimit (Functor.empty.{0} (RightExt k d))
    (Bicategory.RightExtension.whiskering (f := k) (g := d) f)

/-- `f` creates the left Kan extension of `d` along `k` (Definition 4.4): `f_*` creates initial
objects. -/
def CreatesLeftKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  CreatesInitial (Bicategory.LeftExtension.whiskering (f := k) (g := d) f)

/-- `f` creates the right Kan extension of `d` along `k`. -/
def CreatesRightKan (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') : Prop :=
  CreatesTerminal (Bicategory.RightExtension.whiskering (f := k) (g := d) f)

/-! ### Sanity and characterization lemmas for Definition 4.4 -/

/-- `PreservesLeftKan k d f` holds iff `f`-whiskering sends every initial left extension to an
initial one. -/
lemma preservesLeftKan_iff (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') :
    PreservesLeftKan k d f ↔
      ∀ L : LeftExt k d,
        Nonempty (Limits.IsInitial L) → Nonempty (Limits.IsInitial (L.whisker f)) :=
  Limits.preservesColimit_empty_iff (Bicategory.LeftExtension.whiskering (f := k) (g := d) f)

/-- `PreservesRightKan k d f` holds iff `f`-whiskering sends every terminal right extension to a
terminal one. -/
lemma preservesRightKan_iff (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') :
    PreservesRightKan k d f ↔
      ∀ R : RightExt k d,
        Nonempty (Limits.IsTerminal R) → Nonempty (Limits.IsTerminal (R.whisker f)) :=
  Limits.preservesLimit_empty_iff (Bicategory.RightExtension.whiskering (f := k) (g := d) f)

/-- `ReflectsLeftKan k d f` holds iff a left extension is initial whenever its `f`-whiskering is. -/
lemma reflectsLeftKan_iff (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') :
    ReflectsLeftKan k d f ↔
      ∀ L : LeftExt k d,
        Nonempty (Limits.IsInitial (L.whisker f)) → Nonempty (Limits.IsInitial L) :=
  Limits.reflectsColimit_empty_iff (Bicategory.LeftExtension.whiskering (f := k) (g := d) f)

/-- `ReflectsRightKan k d f` holds iff a right extension is terminal whenever its `f`-whiskering
is. -/
lemma reflectsRightKan_iff (k : I ⟶ X) (d : I ⟶ c) (f : c ⟶ c') :
    ReflectsRightKan k d f ↔
      ∀ R : RightExt k d,
        Nonempty (Limits.IsTerminal (R.whisker f)) → Nonempty (Limits.IsTerminal R) :=
  Limits.reflectsLimit_empty_iff (Bicategory.RightExtension.whiskering (f := k) (g := d) f)

/-- Strict creation of a left Kan extension implies its creation. -/
lemma createsLeftKan_of_strictlyCreatesLeftKan {k : I ⟶ X} {d : I ⟶ c} {f : c ⟶ c'}
    (h : StrictlyCreatesLeftKan k d f) : CreatesLeftKan k d f :=
  createsInitial_of_strictlyCreatesInitial _ h

/-- Strict creation of a right Kan extension implies its creation. -/
lemma createsRightKan_of_strictlyCreatesRightKan {k : I ⟶ X} {d : I ⟶ c} {f : c ⟶ c'}
    (h : StrictlyCreatesRightKan k d f) : CreatesRightKan k d f :=
  createsTerminal_of_strictlyCreatesTerminal _ h

/-- If `f` creates the left Kan extension of `d` along `k` and `d ≫ f` has one, then `f`
preserves and reflects the left Kan extension of `d` along `k`. -/
lemma preservesLeftKan_and_reflectsLeftKan_of_createsLeftKan {k : I ⟶ X} {d : I ⟶ c}
    {f : c ⟶ c'} (h : CreatesLeftKan k d f) {L : LeftExt k (d ≫ f)}
    (hL : Nonempty (Limits.IsInitial L)) : PreservesLeftKan k d f ∧ ReflectsLeftKan k d f :=
  ⟨preservesInitial_of_createsInitial _ h hL, reflectsInitial_of_createsInitial _ h hL⟩

/-- If `f` creates the right Kan extension of `d` along `k` and `d ≫ f` has one, then `f`
preserves and reflects the right Kan extension of `d` along `k`. -/
lemma preservesRightKan_and_reflectsRightKan_of_createsRightKan {k : I ⟶ X} {d : I ⟶ c}
    {f : c ⟶ c'} (h : CreatesRightKan k d f) {R : RightExt k (d ≫ f)}
    (hR : Nonempty (Limits.IsTerminal R)) : PreservesRightKan k d f ∧ ReflectsRightKan k d f :=
  ⟨preservesTerminal_of_createsTerminal _ h hR, reflectsTerminal_of_createsTerminal _ h hR⟩

end Extensions

end UlmerBialgebras
