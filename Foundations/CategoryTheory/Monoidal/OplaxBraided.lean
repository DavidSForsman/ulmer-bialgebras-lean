module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Oplax braided functors

Mathlib has lax braided functors (`CategoryTheory.Functor.LaxBraided`, bundled as
`CategoryTheory.LaxBraidedFunctor`) and braided strong monoidal functors
(`CategoryTheory.Functor.Braided`). This file adds the dual of the lax notion: an oplax monoidal
functor between braided monoidal categories that preserves the braiding, so that
`δ X Y ≫ β_{F X, F Y} = F(β_{X, Y}) ≫ δ Y X`.

A braided strong monoidal functor is oplax braided
(`CategoryTheory.Functor.Braided.toOplaxBraided`).

## Main definitions

* `CategoryTheory.Functor.OplaxBraided`: an oplax monoidal functor which preserves the braiding.
* `CategoryTheory.OplaxBraidedFunctor`: the bundled version.
* `CategoryTheory.NatTrans.IsOplaxMonoidal`: natural transformations between oplax monoidal
  functors which are compatible with `δ` and `η`.
* `CategoryTheory.OplaxBraidedFunctor.category`: the category of oplax braided functors, whose
  morphisms are the oplax monoidal natural transformations.

## References

* [A. Joyal, R. Street, *Braided tensor categories*][joyalBraidedTensorCategories1993]
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- An oplax braided functor between braided monoidal categories is an oplax monoidal functor
which preserves the braiding. -/
class Functor.OplaxBraided (F : C ⥤ D) extends F.OplaxMonoidal where
  braided : ∀ X Y : C, δ X Y ≫ (β_ (F.obj X) (F.obj Y)).hom =
    F.map (β_ X Y).hom ≫ δ Y X := by cat_disch

namespace Functor.OplaxBraided

attribute [reassoc] braided

end Functor.OplaxBraided

/-- A braided strong monoidal functor is oplax braided. -/
instance Functor.Braided.toOplaxBraided (F : C ⥤ D) [F.Braided] : F.OplaxBraided where
  braided X Y := by
    rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]

/-- A natural transformation between oplax monoidal functors is oplax monoidal if it satisfies
`δ F₁ X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ F₂ X Y` and
`τ.app (𝟙_ C) ≫ η F₂ = η F₁`. -/
class NatTrans.IsOplaxMonoidal {F₁ F₂ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal]
    (τ : F₁ ⟶ F₂) : Prop where
  unit : τ.app (𝟙_ C) ≫ η F₂ = η F₁ := by cat_disch
  tensor (X Y : C) : δ F₁ X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ F₂ X Y := by cat_disch

namespace NatTrans.IsOplaxMonoidal

attribute [reassoc (attr := simp)] unit tensor

variable {F₁ F₂ F₃ : C ⥤ D} [F₁.OplaxMonoidal] [F₂.OplaxMonoidal] [F₃.OplaxMonoidal]

/-- The identity natural transformation is oplax monoidal. -/
instance id : IsOplaxMonoidal (𝟙 F₁) where

/-- A composite of oplax monoidal natural transformations is oplax monoidal. -/
instance comp (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) [IsOplaxMonoidal τ] [IsOplaxMonoidal τ'] :
    IsOplaxMonoidal (τ ≫ τ') where
  tensor X Y := by
    simp only [NatTrans.comp_app, ← tensorHom_comp_tensorHom, IsOplaxMonoidal.tensor_assoc,
      IsOplaxMonoidal.tensor, Category.assoc]

end NatTrans.IsOplaxMonoidal

section

variable (C D)

/-- Bundled version of oplax braided functors. -/
structure OplaxBraidedFunctor extends C ⥤ D where
  oplaxBraided : toFunctor.OplaxBraided := by infer_instance

end

namespace OplaxBraidedFunctor

attribute [instance] oplaxBraided

/-- Constructor for `OplaxBraidedFunctor C D`. -/
@[simps toFunctor]
def of (F : C ⥤ D) [F.OplaxBraided] : OplaxBraidedFunctor C D where
  toFunctor := F

/-- The morphisms of oplax braided functors: the oplax monoidal natural transformations. -/
structure Hom (F G : OplaxBraidedFunctor C D) where
  /-- The natural transformation between the underlying functors. -/
  hom : F.toFunctor ⟶ G.toFunctor
  isOplaxMonoidal : NatTrans.IsOplaxMonoidal hom := by infer_instance

attribute [instance] Hom.isOplaxMonoidal

/-- The category of oplax braided functors `C ⥤ D`, with the oplax monoidal natural
transformations as morphisms. -/
instance category : Category (OplaxBraidedFunctor C D) where
  Hom := Hom
  comp α β := ⟨α.hom ≫ β.hom, inferInstance⟩
  id _ := ⟨𝟙 _, inferInstance⟩

/-- The natural transformation of the identity of an oplax braided functor is the identity. -/
@[simp]
lemma id_hom (F : OplaxBraidedFunctor C D) : Hom.hom (𝟙 F) = 𝟙 _ := rfl

/-- The natural transformation of a composite is the composite of the natural
transformations. -/
@[reassoc, simp]
lemma comp_hom {F G H : OplaxBraidedFunctor C D} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).hom = α.hom ≫ β.hom := rfl

/-- Two morphisms of oplax braided functors are equal if their natural transformations are. -/
@[ext]
lemma hom_ext {F G : OplaxBraidedFunctor C D} {α β : F ⟶ G} (h : α.hom = β.hom) : α = β := by
  cases α
  cases β
  subst h
  rfl

/-- Constructor for morphisms in the category `OplaxBraidedFunctor C D`. -/
@[simps]
def homMk {F G : OplaxBraidedFunctor C D} (f : F.toFunctor ⟶ G.toFunctor)
    [NatTrans.IsOplaxMonoidal f] : F ⟶ G := ⟨f, inferInstance⟩

end OplaxBraidedFunctor

end CategoryTheory
