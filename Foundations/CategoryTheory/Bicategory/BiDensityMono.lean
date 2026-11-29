module

public import Foundations.CategoryTheory.Bicategory.BiDensityComp
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Monotonicity of bi-dense classes

For classes of objects `A ⊆ A'` of a bicategory `C`, if the inclusion of the full
sub-bicategory on `A` is bi-dense in the sense of Hofstra and Karvonen, then so is the inclusion
of the full sub-bicategory on `A'`.

This is the specialization of `CategoryTheory.Pseudofunctor.isBiDense_of_comp` to
`I : FullSub A ⥤ᵖ FullSub A'` the inclusion and `G = FullSub.ι A'`: the inclusion of a full
sub-bicategory is locally an isomorphism of categories, and `I ⋙ FullSub.ι A' = FullSub.ι A`.

## Main definitions

* `CategoryTheory.Bicategory.FullSub A`: the full sub-bicategory on a class `A` of objects, with
  its inclusion `CategoryTheory.Bicategory.FullSub.ι A`.
* `CategoryTheory.Bicategory.FullSub.inclusion`: the inclusion `FullSub A ⥤ᵖ FullSub A'` for
  `A ⊆ A'`.

## Main results

* `CategoryTheory.Bicategory.FullSub.ι_mapFunctor_isEquivalence`: `FullSub.ι A` is locally an
  equivalence.
* `CategoryTheory.Bicategory.FullSub.inclusion_comp_ι`: `inclusion h ⋙ FullSub.ι A' = FullSub.ι A`.
* `CategoryTheory.Bicategory.isBiDense_of_le`: if `A ⊆ A'` and `A` is bi-dense, then `A'` is
  bi-dense.

## References

* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal
  categories in particular*][hofstraInnerAutoequivalencesGeneral2024], Definition 6.2.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Bicategory

open Pseudofunctor

variable {C : Type u} [Bicategory.{w, v} C]

/-- The full sub-bicategory on a class of objects. -/
abbrev FullSub (A : ObjectProperty C) : Type u :=
  InducedBicategory C (Subtype.val : {x // A x} → C)

/-- The inclusion of a full sub-bicategory. -/
abbrev FullSub.ι (A : ObjectProperty C) : FullSub A ⥤ᵖ C :=
  (InducedBicategory.forget (C := C) (F := (Subtype.val : {x // A x} → C))).toPseudofunctor

/-- The inclusion of a full sub-bicategory is locally an equivalence (in fact, locally an
isomorphism of categories). -/
instance FullSub.ι_mapFunctor_isEquivalence (A : ObjectProperty C) (b₁ b₂ : FullSub A) :
    ((FullSub.ι A).mapFunctor b₁ b₂).IsEquivalence :=
  have : ((FullSub.ι A).mapFunctor b₁ b₂).Faithful := ⟨fun h => InducedBicategory.hom₂_ext h⟩
  have : ((FullSub.ι A).mapFunctor b₁ b₂).Full := ⟨fun η => ⟨InducedBicategory.mkHom₂ η, rfl⟩⟩
  have : ((FullSub.ι A).mapFunctor b₁ b₂).EssSurj :=
    ⟨fun y => ⟨InducedBicategory.mkHom y, ⟨Iso.refl _⟩⟩⟩
  { }

variable {A A' : ObjectProperty C} (h : A ≤ A')

/-- The inclusion `FullSub A ⥤ᵖ FullSub A'` of full sub-bicategories, for `A ⊆ A'`. -/
def FullSub.inclusion : FullSub A ⥤ᵖ FullSub A' :=
  (StrictPseudofunctor.mk' (B := FullSub A) (C := FullSub A') {
    obj a := ⟨a.1, h _ a.2⟩
    map f := InducedBicategory.mkHom f.hom
    map₂ η := InducedBicategory.mkHom₂ η.hom }).toPseudofunctor

/-- The inclusion of `FullSub A` into `FullSub A'`, followed by the inclusion of `FullSub A'`
into `C`, is the inclusion of `FullSub A` into `C`. -/
theorem FullSub.inclusion_comp_ι :
    (FullSub.inclusion h).comp (FullSub.ι A') = FullSub.ι A := by
  change Pseudofunctor.mk _ _ _ _ _ _ _ _ = Pseudofunctor.mk _ _ _ _ _ _ _ _
  congr 1
  · funext a
    ext
    exact Category.comp_id _
  · funext a b c f g
    ext
    exact Category.comp_id _

/-- **Monotonicity of bi-density.** If `A ⊆ A'` are classes of objects of a bicategory and the
inclusion of `A` is bi-dense (Hofstra–Karvonen), then so is the inclusion of `A'`. -/
theorem isBiDense_of_le (hA : (FullSub.ι A).IsBiDense) (hAA' : A ≤ A') :
    (FullSub.ι A').IsBiDense := by
  have : ((FullSub.inclusion hAA').comp (FullSub.ι A')).IsBiDense := by
    rw [FullSub.inclusion_comp_ι]
    exact hA
  exact isBiDense_of_comp (I := FullSub.inclusion hAA')

end CategoryTheory.Bicategory
