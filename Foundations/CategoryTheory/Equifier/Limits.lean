module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Foundations.CategoryTheory.Equifier.Basic

/-!
# Colimits in equifiers

Let `η θ : F ⟶ G` be natural transformations between functors `C ⥤ D`. If `F` preserves colimits
of shape `J`, then the objects on which `η` and `θ` agree are closed under colimits of shape `J`
in `C` (`CategoryTheory.Equifier.isClosedUnderColimitsOfShape_objectProperty`): on a colimit, the
components of `η` and `θ` are determined by their restrictions along the image under `F` of the
colimit cocone, and these agree. Consequently the equifier `CategoryTheory.Equifier η θ` has the
colimits of shape `J` that `C` has, and its inclusion into `C` creates them. This is the sibling of
Mathlib's `Mathlib/CategoryTheory/Inserter/Limits.lean`.

## Main results

* `CategoryTheory.Equifier.isClosedUnderColimitsOfShape_objectProperty`: the property
  `Equifier.objectProperty η θ` is closed under the colimits that `F` preserves.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC],
  2.76 (equifiers, p. 122)
-/

@[expose] public section

namespace CategoryTheory.Equifier

open Limits

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

/-- The objects on which `η, θ : F ⟶ G` agree are closed under the colimits preserved by `F`. -/
instance isClosedUnderColimitsOfShape_objectProperty (η θ : F ⟶ G)
    (J : Type*) [Category J] [PreservesColimitsOfShape J F] :
    (objectProperty η θ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le X hX := by
    obtain ⟨p⟩ := hX
    have hF : IsColimit (F.mapCocone p.cocone) := isColimitOfPreserves F p.isColimit
    refine hF.hom_ext fun j => ?_
    have h : η.app (p.diag.obj j) = θ.app (p.diag.obj j) := p.prop_diag_obj j
    have h1 := η.naturality (p.ι.app j)
    have h2 := θ.naturality (p.ι.app j)
    dsimp at h1 h2 ⊢
    rw [h1, h2, h]

end CategoryTheory.Equifier
