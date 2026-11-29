module

public import Foundations.CategoryTheory.Bicategory.BiYoneda
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The strict 2-Yoneda lemma

## Main results

* `Pseudofunctor.StrongTrans.IsStrict`: a strong transformation is strict if its naturality
  isomorphisms are identities (`eqToIso`).
* `strictYonedaEvaluation_isIso`: for a strict bicategory `B` and a strict pseudofunctor
  `F : Bᵒᵖ ⥤ Cat`, evaluation at `𝟙 a` is an isomorphism of categories from strict
  transformations `yoneda₀ a ⟶ F` (with all modifications) onto `F a`.
* `exists_iso_of_strictYoneda`: if the representables of `x` and `y` are isomorphic through strict
  transformations, then `x` and `y` are isomorphic.

The strict lemma is a corollary of the bicategorical Yoneda lemma `Bicategory.yonedaEquivalence`.
Evaluation is fully faithful because it restricts that equivalence. It is bijective on objects
because, for strict data, the reconstruction isomorphisms of the bicategorical lemma are identities.

## References

* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched], §1.9 and §2.4
-/

@[expose] public section

namespace CategoryTheory

universe w v u w₂ v₂ u₂

/-- An isomorphism between functors in `Cat` whose components are identities (`eqToHom`) is
`eqToIso` of an equality of functors. -/
theorem Cat.Hom.eq_eqToIso_of_app {C D : Cat.{v, u}} {P Q : C ⟶ D} (φ : P ≅ Q)
    (hobj : ∀ X, P.toFunctor.obj X = Q.toFunctor.obj X)
    (happ : ∀ X, φ.hom.toNatTrans.app X = eqToHom (hobj X)) :
    ∃ h : P = Q, φ = eqToIso h := by
  have hF : P.toFunctor = Q.toFunctor := Functor.ext hobj (fun X Y f => by
    have := φ.hom.toNatTrans.naturality f
    rw [happ, happ] at this
    rw [← Category.assoc, ← this]
    simp)
  have h : P = Q := Cat.ext hF
  refine ⟨h, ?_⟩
  subst h
  ext X
  simp [happ]


namespace Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : Pseudofunctor B C}

/-- A strong transformation is **strict** if each naturality isomorphism is `eqToIso` of a strict
naturality equation `F.map f ≫ η.app b = η.app a ≫ G.map f` (cf.
`StrictPseudofunctor.mapComp_eq_eqToIso`). -/
def IsStrict (η : F ⟶ G) : Prop :=
  ∀ ⦃a b : B⦄ (f : a ⟶ b),
    ∃ h : F.map f ≫ η.app b = η.app a ≫ G.map f, η.naturality f = eqToIso h

/-- Strict transformations with the same components are equal. -/
theorem ext_of_isStrict {η θ : F ⟶ G} (hη : η.IsStrict) (hθ : θ.IsStrict)
    (h : ∀ a, η.app a = θ.app a) : η = θ := by
  cases η with
  | mk app nat _ _ _ =>
  cases θ with
  | mk app' nat' _ _ _ =>
  obtain rfl : app = app' := funext h
  have : @nat = @nat' := by
    funext a b f
    obtain ⟨h₁, e₁⟩ := hη f
    obtain ⟨h₂, e₂⟩ := hθ f
    exact e₁.trans e₂.symm
  subst this
  rfl

/-- The identity transformation is strict when the target bicategory is strict. -/
theorem isStrict_id [Bicategory.Strict C] (F : Pseudofunctor B C) : (𝟙 F : F ⟶ F).IsStrict := by
  intro a b f
  refine ⟨by simp, ?_⟩
  ext
  simp [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  rfl

/-- A composite of strict transformations is strict when the target bicategory is strict. -/
theorem IsStrict.comp [Bicategory.Strict C] {H : Pseudofunctor B C} {η : F ⟶ G} {θ : G ⟶ H}
    (hη : η.IsStrict) (hθ : θ.IsStrict) : (η ≫ θ).IsStrict := by
  intro a b f
  obtain ⟨h₁, e₁⟩ := hη f
  obtain ⟨h₂, e₂⟩ := hθ f
  refine ⟨?_, ?_⟩
  · -- slide `F.map f` past `η` by `h₁`, then past `θ` by `h₂`
    rw [comp_app, comp_app, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]
  · ext
    simp only [comp_app, categoryStruct_comp_naturality_hom, Bicategory.Strict.associator_eqToIso,
      eqToIso.inv, e₁, eqToIso.hom, Bicategory.eqToHom_whiskerRight, e₂,
      Bicategory.whiskerLeft_eqToHom, eqToHom_trans_assoc]
    refine (_ ≫= _ ≫= eqToHom_trans _ _).trans ?_
    refine (_ ≫= eqToHom_trans _ _).trans ?_
    exact eqToHom_trans _ _

end Pseudofunctor.StrongTrans

namespace Bicategory

open Bicategory.Opposite Opposite Pseudofunctor StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]

/-- The transformation reconstructed from an object of `F a` is strict when `F` is strict. -/
theorem yonedaInverseObj_isStrict (a : B) (F : StrictPseudofunctor Bᵒᵖ Cat.{w, v})
    (z : F.obj (op a)) : (yonedaInverseObj a F.toPseudofunctor z).IsStrict := by
  intro x y h
  refine Cat.Hom.eq_eqToIso_of_app _
    (fun g => congr(($(F.map_comp g.op h)).toFunctor.obj z)) (fun g => ?_)
  exact congr(($(F.mapComp_eq_eqToIso g.op h)).hom.toNatTrans.app z).trans
    (Cat.eqToHom_app _ _ (F.map_comp g.op h) _)

/-- In a strict bicategory, a strict transformation out of a representable has the components of
its reconstruction from the value at the identity: the reconstruction isomorphisms of the
bicategorical Yoneda lemma are identities. -/
theorem app_eq_yonedaInverseObj_app [Bicategory.Strict B] (a : B) (F : Pseudofunctor Bᵒᵖ Cat.{w, v})
    (η : yoneda₀ a ⟶ F) (hη : η.IsStrict) (x : Bᵒᵖ) :
    η.app x = (yonedaInverseObj a F ((yonedaEvaluation a F).obj η)).app x := by
  cases x with
  | op x =>
  have hobj : ∀ f : x ⟶ a, (η.app (op x)).toFunctor.obj f =
      (F.map f.op).toFunctor.obj ((η.app (op a)).toFunctor.obj (𝟙 a)) := fun f => by
    obtain ⟨hf, -⟩ := hη f.op
    exact congr((η.app (op x)).toFunctor.obj $(Strict.comp_id f)).symm.trans
      (congr(($(hf)).toFunctor.obj (𝟙 a)))
  obtain ⟨h, -⟩ := Cat.Hom.eq_eqToIso_of_app (yonedaReconstructionApp a F η (op x)) hobj
    (fun (f : x ⟶ a) => by
      obtain ⟨hf, hf'⟩ := hη f.op
      rw [yonedaReconstructionApp_hom_app, hf', Strict.rightUnitor_eqToIso, eqToIso.inv,
        eqToIso.hom]
      refine (eqToHom_map _ _ =≫ _).trans ?_
      refine (_ ≫= Cat.eqToHom_app _ _ hf (𝟙 a)).trans ?_
      exact eqToHom_trans _ _)
  exact h

variable (a : B) (F : Pseudofunctor Bᵒᵖ Cat.{w, v})

/-- The category of **strict** transformations `yoneda₀ a ⟶ F`, with all modifications. -/
abbrev StrictYonedaTrans := ObjectProperty.FullSubcategory (fun η : yoneda₀ a ⟶ F => η.IsStrict)

/-- Evaluation at the identity `𝟙 a` on strict transformations. -/
def strictYonedaEvaluation : StrictYonedaTrans a F ⥤ F.obj (op a) :=
  ObjectProperty.ι _ ⋙ yonedaEvaluation a F

/-- **The strict 2-Yoneda lemma.** For a strict bicategory `B` and a strict pseudofunctor
`F : Bᵒᵖ ⥤ Cat`, evaluation at `𝟙 a` is an isomorphism of categories from strict
transformations `yoneda₀ a ⟶ F` (with all modifications) onto `F a`: it is bijective on objects,
full and faithful. -/
theorem strictYonedaEvaluation_isIso [Bicategory.Strict B]
    (F : StrictPseudofunctor Bᵒᵖ Cat.{w, v}) :
    Function.Bijective (strictYonedaEvaluation a F.toPseudofunctor).obj ∧
      (strictYonedaEvaluation a F.toPseudofunctor).Full ∧
        (strictYonedaEvaluation a F.toPseudofunctor).Faithful := by
  have hE := (yonedaEquivalence a F.toPseudofunctor).fullyFaithfulFunctor
  have hF : (strictYonedaEvaluation a F.toPseudofunctor).FullyFaithful :=
    (ObjectProperty.fullyFaithfulι _).comp hE
  refine ⟨⟨fun η θ h => ?_, fun z => ?_⟩, hF.full, hF.faithful⟩
  · apply ObjectProperty.FullSubcategory.ext
    apply StrongTrans.ext_of_isStrict η.property θ.property
    intro x
    rw [app_eq_yonedaInverseObj_app a _ η.obj η.property x,
      app_eq_yonedaInverseObj_app a _ θ.obj θ.property x]
    exact congr((yonedaInverseObj a F.toPseudofunctor $h).app x)
  · refine ⟨⟨yonedaInverseObj a F.toPseudofunctor z, yonedaInverseObj_isStrict a F z⟩, ?_⟩
    exact congr(($(F.map_id (op a))).toFunctor.obj z)

/-- In a strict bicategory, a strict transformation `yoneda₀ x ⟶ yoneda₀ y` acts on `f : z ⟶ x`
by postcomposition with its value `f₀ : x ⟶ y` at `𝟙 x`. -/
theorem strict_app_obj_eq_comp [Bicategory.Strict B] {x y : B} (η : yoneda₀ x ⟶ yoneda₀ y)
    (hη : η.IsStrict) {z : B} (f : z ⟶ x) :
    (η.app (op z)).toFunctor.obj f = f ≫ (η.app (op x)).toFunctor.obj (𝟙 x) :=
  congr(($(app_eq_yonedaInverseObj_app x _ η hη (op z))).toFunctor.obj f)

/-- **Representables determine objects** (strict 2-Yoneda): in a strict bicategory, if the
representables `yoneda₀ x` and `yoneda₀ y` are isomorphic through strict transformations, then
`x` and `y` are isomorphic (by 1-cells that compose to identities). -/
theorem exists_iso_of_strictYoneda [Bicategory.Strict B] {x y : B}
    (η : yoneda₀ x ⟶ yoneda₀ y) (θ : yoneda₀ y ⟶ yoneda₀ x) (hη : η.IsStrict) (hθ : θ.IsStrict)
    (h₁ : η ≫ θ = 𝟙 _) (h₂ : θ ≫ η = 𝟙 _) :
    ∃ (f : x ⟶ y) (g : y ⟶ x), f ≫ g = 𝟙 x ∧ g ≫ f = 𝟙 y := by
  refine ⟨(η.app (op x)).toFunctor.obj (𝟙 x), (θ.app (op y)).toFunctor.obj (𝟙 y), ?_, ?_⟩
  · exact (strict_app_obj_eq_comp θ hθ _).symm.trans
      congr(($h₁).app (op x) |>.toFunctor.obj (𝟙 x))
  · exact (strict_app_obj_eq_comp η hη _).symm.trans
      congr(($h₂).app (op y) |>.toFunctor.obj (𝟙 y))

end Bicategory

end CategoryTheory
