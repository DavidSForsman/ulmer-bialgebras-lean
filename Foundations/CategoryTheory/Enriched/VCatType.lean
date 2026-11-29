module

public import Foundations.CategoryTheory.Enriched.VCatPIE
public import Foundations.CategoryTheory.Enriched.VCatComparison
public import Mathlib.CategoryTheory.Category.Cat

/-!
# `CAT` as `V`-CAT for `V = Type w`

An ordinary category `C` with hom-sets in `Type w` is canonically enriched in `Type w`: the
hom-objects are the hom-sets (`typeEnrichedOrdinaryCategory`). Forgetting the enrichment is a
strict 2-functor `VCat (Type w) → Cat` that is bijective on 1-cells and on 2-cells, and the
canonical enrichment is a strict section of it on objects. It is not an isomorphism of
2-categories: an object of `VCat (Type w)` may carry any enrichment whose hom-objects are only
*equivalent* to the hom-sets (through `eHomEquiv`), so forgetting and re-enriching changes the
hom-objects.

This is enough to transport the PIE limits of `V`-CAT (`vCatHasChosenProductsOfSize`) to `CAT`.

## Main definitions

* `UlmerBialgebras.typeEnrichedOrdinaryCategory`: the canonical `Type w`-enrichment.
* `UlmerBialgebras.VFunctor.ofFunctor`: every functor between `Type w`-enriched categories is a
  `Type w`-functor, and `UlmerBialgebras.VFunctor.toFunctor_injective`: in exactly one way.
* `UlmerBialgebras.VNatTrans.ofNatTrans`: every natural transformation is `Type w`-natural.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Remark 2.2,
  Example 2.3 (1), Appendix A
* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched], Section 1.3
-/

@[expose] public section

universe w u u₁ u₂

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory

/-! ## The canonical enrichment -/

/-- **The canonical `Type w`-enrichment** of a category with hom-sets in `Type w`: the
hom-objects are the hom-sets, and a morphism `X ⟶ Y` names the constant map `PUnit ⟶ (X ⟶ Y)`. -/
@[implicit_reducible]
def typeEnrichedOrdinaryCategory (C : Type u) [Category.{w} C] :
    EnrichedOrdinaryCategory (Type w) C where
  toEnrichedCategory := enrichedCategoryTypeOfCategory C
  homEquiv :=
    { toFun f := ↾fun _ => f
      invFun g := g PUnit.unit
      left_inv _ := rfl
      right_inv _ := by ext ⟨⟩; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-! ## `Type w`-functors are functors -/

section Functors

variable {A : Type u₁} [Category.{w} A] [EnrichedOrdinaryCategory (Type w) A]
  {B : Type u₂} [Category.{w} B] [EnrichedOrdinaryCategory (Type w) B]

/-- In a `Type w`-enriched category, an element of a hom-object is a morphism. -/
def eHomEquivType {X Y : A} : (X ⟶[Type w] Y) ≃ (X ⟶ Y) :=
  (Equiv.trans ⟨fun e => ↾fun _ => e, fun g => g PUnit.unit, fun _ => rfl,
    fun _ => by ext ⟨⟩; rfl⟩ (eHomEquiv (Type w)).symm)

/-- An element `e` of a hom-object is the name of the morphism `eHomEquivType e`, evaluated. -/
lemma eHomEquiv_eHomEquivType {X Y : A} (e : X ⟶[Type w] Y) :
    eHomEquiv (Type w) (eHomEquivType e) PUnit.unit = e := by
  simp [eHomEquivType]

/-- The morphism named by an element of a hom-object, on a name. -/
@[simp] lemma eHomEquivType_eHomEquiv {X Y : A} (f : X ⟶ Y) :
    eHomEquivType (eHomEquiv (Type w) f PUnit.unit) = f := by
  simp only [eHomEquivType, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_eq]
  ext ⟨⟩
  rfl

/-- Enriched composition on elements is composition of the named morphisms. -/
lemma eComp_apply {X Y Z : A} (e₁ : X ⟶[Type w] Y) (e₂ : Y ⟶[Type w] Z) :
    eComp (Type w) X Y Z (e₁, e₂) =
      eHomEquiv (Type w) (eHomEquivType e₁ ≫ eHomEquivType e₂) PUnit.unit := by
  rw [eHomEquiv_comp]
  simp only [types_comp_apply]
  rw [← eHomEquiv_eHomEquivType e₁, ← eHomEquiv_eHomEquivType e₂, eHomEquivType_eHomEquiv,
    eHomEquivType_eHomEquiv]
  rfl

/-- **A `Type w`-functor is determined by its underlying functor.** -/
lemma VFunctor.toFunctor_injective {F G : VFunctor (Type w) A B}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  obtain ⟨F, Fe, Fc, Fh⟩ := F
  obtain ⟨G, Ge, Gc, Gh⟩ := G
  obtain rfl : F = G := h
  congr
  funext X Y
  ext e
  rw [← eHomEquiv_eHomEquivType e]
  exact congr($((Fh (eHomEquivType e)).trans (Gh _).symm) PUnit.unit)

/-- The action of a `Type w`-functor on an element of a hom-object is its action on the
named morphism. -/
lemma VFunctor.emap_apply (F : VFunctor (Type w) A B) {X Y : A} (e : X ⟶[Type w] Y) :
    F.emap X Y e = eHomEquiv (Type w) (F.map (eHomEquivType e)) PUnit.unit := by
  rw [← F.emap_hom]
  conv_lhs => rw [← eHomEquiv_eHomEquivType e]
  rfl

/-- **Every functor between `Type w`-enriched categories is a `Type w`-functor**: the action on
hom-objects is the action on the named morphisms. -/
@[simps toFunctor]
def VFunctor.ofFunctor (F : A ⥤ B) : VFunctor (Type w) A B where
  toFunctor := F
  emap X Y := ↾fun e => eHomEquiv (Type w) (F.map (eHomEquivType e)) PUnit.unit
  emap_comp X Y Z := by
    ext ⟨e₁, e₂⟩
    change eHomEquiv (Type w) (F.map (eHomEquivType (eComp (Type w) X Y Z (e₁, e₂)))) PUnit.unit =
      eComp (Type w) (F.obj X) (F.obj Y) (F.obj Z)
        (eHomEquiv (Type w) (F.map (eHomEquivType e₁)) PUnit.unit,
          eHomEquiv (Type w) (F.map (eHomEquivType e₂)) PUnit.unit)
    rw [eComp_apply, eComp_apply, eHomEquivType_eHomEquiv, eHomEquivType_eHomEquiv,
      eHomEquivType_eHomEquiv, F.map_comp]
  emap_hom f := by
    ext ⟨⟩
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply,
      eHomEquivType_eHomEquiv]

/-- **Every natural transformation is `Type w`-natural.** -/
@[simps app]
def VNatTrans.ofNatTrans {F G : VFunctor (Type w) A B} (α : F.toFunctor ⟶ G.toFunctor) :
    VNatTrans F G where
  app := α.app
  vnaturality X Y := by
    ext e
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, VFunctor.emap_apply]
    rw [← types_comp_apply (eHomEquiv (Type w) _) (eHomWhiskerLeft _ _ _),
      ← types_comp_apply (eHomEquiv (Type w) _) (eHomWhiskerRight _ _ _),
      eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight]
    exact congr(eHomEquiv (Type w) $(α.naturality _) PUnit.unit)

end Functors

end UlmerBialgebras
