module

public import Foundations.CategoryTheory.Enriched.VCat
public import Foundations.CategoryTheory.Bicategory.PIE

/-!
# Full sub-`V`-categories and equifiers in `CAT_V`

A property `P` of the objects of a `V`-category `A` spans a *full sub-`V`-category*: the full
subcategory of `A` on the objects satisfying `P`, with the hom-objects of `A`.  This is the
construction underlying equifiers in `CAT_V`: the equifier of two `V`-natural transformations
`η, θ : F ⟶ G` is the full sub-`V`-category of the source on the objects where `η` and `θ`
agree.  No limits in `V` are needed.

* `UlmerBialgebras.vFullSubForget`, `UlmerBialgebras.vFullSubLift` — the inclusion of a full
  sub-`V`-category and the induced `V`-functor.
* `UlmerBialgebras.vCatEquifier` — the equifier of a parallel pair of `V`-natural
  transformations, with both universal properties.

`ObjectProperty.ι` and `ObjectProperty.lift` are semireducible, so the universal-property
proofs close the remaining identity transports by term rather than by `simp`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definition 2.1
* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched]
-/

@[expose] public section

universe w v u u₁ u₂

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-! ## Full sub-`V`-categories -/

section FullSub

variable {A : Type u} [Category.{w} A] [EnrichedOrdinaryCategory V A] (P : ObjectProperty A)

/-- Naming a morphism of a full sub-`V`-category agrees with naming its underlying
morphism. -/
@[simp] lemma eHomEquiv_homMk {X Y : P.FullSubcategory} (f : X.obj ⟶ Y.obj) :
    eHomEquiv V (ObjectProperty.homMk f : X ⟶ Y) = eHomEquiv V f := rfl

/-- The enriched composition of a full sub-`V`-category is that of the ambient category. -/
@[simp] lemma eComp_fullSub (X Y Z : P.FullSubcategory) :
    eComp V X Y Z = eComp V X.obj Y.obj Z.obj := by
  dsimp only [eComp]
  rfl

/-- The inclusion of a full sub-`V`-category. -/
def vFullSubForget : VFunctor V P.FullSubcategory A where
  toFunctor := P.ι
  emap _ _ := 𝟙 _
  emap_comp X Y Z := by
    simp
  emap_hom f := by
    change eHomEquiv V f.hom ≫ 𝟙 _ = eHomEquiv V f.hom
    simp

/-- The inclusion of a full sub-`V`-category acts on hom-objects by the identity. -/
@[simp] lemma vFullSubForget_emap (X Y : P.FullSubcategory) :
    (vFullSubForget (V := V) P).emap X Y = 𝟙 _ := rfl

/-- The underlying object of the inclusion of a full sub-`V`-category. -/
@[simp] lemma vFullSubForget_obj (X : P.FullSubcategory) :
    (vFullSubForget (V := V) P).obj X = X.obj := rfl

/-- The underlying morphism of the inclusion of a full sub-`V`-category. -/
@[simp] lemma vFullSubForget_map {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (vFullSubForget (V := V) P).map f = f.hom := rfl

variable {P}

/-- A `V`-functor landing in a full sub-`V`-category. -/
def vFullSubLift {D : Type u₁} [Category.{w} D] [EnrichedOrdinaryCategory V D]
    (H : VFunctor V D A) (hP : ∀ X, P (H.obj X)) : VFunctor V D P.FullSubcategory where
  toFunctor := ObjectProperty.lift P H.toFunctor hP
  emap X Y := H.emap X Y
  emap_comp X Y Z := H.emap_comp X Y Z
  emap_hom f := H.emap_hom f

/-- A `V`-functor landing in a full sub-`V`-category, composed with the inclusion, is the
original `V`-functor. -/
@[simp] lemma vFullSubLift_comp_forget {D : Type u₁} [Category.{w} D]
    [EnrichedOrdinaryCategory V D] (H : VFunctor V D A) (hP : ∀ X, P (H.obj X)) :
    (vFullSubLift H hP).comp (vFullSubForget P) = H := by
  refine VFunctor.ext' rfl ?_
  intro X Y
  simp [VFunctor.comp, vFullSubLift, vFullSubForget]

end FullSub

/-! ## Equifiers -/

section Equifier

variable {A : Type u₁} [Category.{w} A] [EnrichedOrdinaryCategory V A]
  {B : Type u₂} [Category.{w} B] [EnrichedOrdinaryCategory V B]
  {F G : VFunctor V A B}

/-- The property of an object of a `V`-category of equifying two `V`-natural
transformations. -/
def vEquifProp (η θ : VNatTrans F G) : ObjectProperty A := fun X => η.app X = θ.app X

/-- The equifier of two `V`-natural transformations: the full sub-`V`-category of the source
on the objects where they agree. -/
abbrev VEquif (η θ : VNatTrans F G) : Type u₁ := (vEquifProp η θ).FullSubcategory

end Equifier

variable {a b : VCat.{w, v, u} V} {f g : a ⟶ b}

/-- **Equifiers in `CAT_V`**: a parallel pair of `V`-natural transformations has a strict
equifier, the full sub-`V`-category of the source on the objects where they agree. -/
def vCatEquifier (η θ : f ⟶ g) : Equifier η θ where
  -- built with the anonymous constructor, so that its objects are `VEquif η θ` reducibly
  pt := ⟨VEquif η θ⟩
  e := vFullSubForget _
  cond := VNatTrans.ext (funext fun X => X.property)
  lift h H := vFullSubLift h (fun X => congr(($H).app X))
  lift_e h H := vFullSubLift_comp_forget _ _
  lift_uniq k h H hk := by
    subst hk
    refine VFunctor.ext' rfl ?_
    intro X Y
    simp only [vCat_comp₁_eq, vFullSubLift, VFunctor.comp_emap, Functor.comp_obj,
      vFullSubForget_obj, vFullSubForget_emap, Category.comp_id]
    -- the transport is along `rfl`
    exact (whisker_eq _ (eqToHom_refl _ _)).trans (Category.comp_id _)
  full β :=
    ⟨{ app := fun X => ObjectProperty.homMk (β.app X)
       vnaturality := fun X Y => by
         -- `(k ≫ vFullSubForget _).emap X Y` is `k.emap X Y ≫ 𝟙 _`, and the whiskerings
         -- of the full subcategory are those of `A`, by definition
         exact (eq_whisker (Category.comp_id _).symm _).trans
           ((β.vnaturality X Y).trans (eq_whisker (Category.comp_id _) _)) }, rfl⟩
  faithful α β h := VNatTrans.ext (funext fun X =>
    ObjectProperty.hom_ext _ (congr(($h).app X)))

end UlmerBialgebras
