module

public import Foundations.CategoryTheory.Bicategory.BiDense
public import Foundations.CategoryTheory.Bicategory.BiYoneda

/-!
# Bi-density of the identity pseudofunctor

## Main results

* `CategoryTheory.Pseudofunctor.id_isBiDense`: the identity pseudofunctor on any bicategory is
  bi-dense in the sense of Hofstra and Karvonen.

## References

* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal
  categories in particular*][hofstraInnerAutoequivalencesGeneral2024], Definition 6.2.

-/

@[expose] public section

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Pseudofunctor

open _root_.CategoryTheory.Bicategory _root_.Bicategory.Opposite Opposite StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The identity constraint of a pseudofunctor precomposed with the identity. -/
lemma idComp_mapId (F : B ⥤ᵖ C) (a : B) :
    ((Pseudofunctor.id B).comp F).mapId a = F.mapId a :=
  congr($((F.mapFunctor a a).mapIso_refl (𝟙 a)) ≪≫ F.mapId a).trans
    (Iso.refl_trans (F.mapId a))

/-- The composition constraint of a pseudofunctor precomposed with the identity. -/
lemma idComp_mapComp (F : B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((Pseudofunctor.id B).comp F).mapComp f g = F.mapComp f g :=
  congr($((F.mapFunctor a c).mapIso_refl (f ≫ g)) ≪≫ F.mapComp f g).trans
    (Iso.refl_trans (F.mapComp f g))

/-- Remove identity precomposition from a strong transformation. -/
def unwhiskerId {F G : B ⥤ᵖ C}
    (η : (Pseudofunctor.id B).comp F ⟶ (Pseudofunctor.id B).comp G) : F ⟶ G where
  app := η.app
  naturality := η.naturality
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := by
    have h := η.naturality_id a
    rw [idComp_mapId F a, idComp_mapId G a] at h
    exact h
  naturality_comp f g := by
    have h := η.naturality_comp f g
    rw [idComp_mapComp F f g, idComp_mapComp G f g] at h
    exact h

/-- Removing identity precomposition acts functorially on modifications. -/
def unwhiskerIdFunctor (F G : B ⥤ᵖ C) :
    ((Pseudofunctor.id B).comp F ⟶ (Pseudofunctor.id B).comp G) ⥤ (F ⟶ G) where
  obj := unwhiskerId
  map Γ := ⟨{ app := Γ.as.app, naturality := Γ.as.naturality }⟩

/-- Whiskering by the identity pseudofunctor is an equivalence on transformation categories. -/
theorem whiskerLeftFunctor_id_isEquivalence (F G : B ⥤ᵖ C) :
    ((Pseudofunctor.id B).whiskerLeftFunctor F G).IsEquivalence := by
  let W := (Pseudofunctor.id B).whiskerLeftFunctor F G
  let U := unwhiskerIdFunctor F G
  exact (CategoryTheory.Equivalence.mk W U (eqToIso rfl) (eqToIso rfl)).isEquivalence_functor

/-- The identity pseudofunctor on a bicategory is bi-dense. -/
theorem id_isBiDense : (Pseudofunctor.id B).IsBiDense := by
  constructor
  intro a b
  have hY := Bicategory.yoneda_mapFunctor_isEquivalence a b
  have hW := whiskerLeftFunctor_id_isEquivalence (Bicategory.yoneda₀ a) (Bicategory.yoneda₀ b)
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hY hW

end CategoryTheory.Pseudofunctor
