module

public import Foundations.CategoryTheory.Enriched.VCat
public import Foundations.CategoryTheory.Bicategory.PIE

/-!
# Products of `V`-categories

Products in the 2-category `CAT_V` (`UlmerBialgebras.VCat`) of `V`-enriched categories.  The
product of a family of `V`-categories has the product of the underlying categories as its
underlying category, and its hom-objects are the products, in `V`, of the hom-objects of the
factors.  Both universal properties of `UlmerBialgebras.Product` — for 1-cells and for 2-cells —
hold, so this is a *strict* product.

* `UlmerBialgebras.vPiEnrichedOrdinaryCategory` — the `V`-enrichment of a product of
  `V`-categories.
* `UlmerBialgebras.vProd` — the product as an object of `CAT_V`; `vProj` are its projections.
* `UlmerBialgebras.vCatProduct` — the `Product` structure.

The index type `ι : Type s` lives in its own universe. A family of morphisms `∀ i, X i ⟶ Y i`
then lives in `Type (max s w)` (Mathlib's `Pi` category), so the hom universe is written
`max s w`, and the objects of the factors are in `max u s`.

`Pi.eval` and `Functor.pi'` are semireducible, so the proofs state their object components
explicitly (`change` to the families `fun i => (g i).obj X`) before rewriting.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definition 2.1
* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched]
-/

@[expose] public section

universe w v u s

open scoped CategoryTheory.Bicategory

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory Limits

variable {V : Type v} [Category.{max s w} V] [MonoidalCategory V]

section

variable {ι : Type s} [HasProductsOfShape ι V]
variable {C : ι → Type u} [∀ i, Category.{max s w} (C i)]
  [∀ i, EnrichedOrdinaryCategory V (C i)]

/-- Naming a morphism of a product of `V`-categories: a family of morphisms is the same
thing as a generalized element of the product of the hom-objects. -/
noncomputable def vPiHomEquiv {X Y : ∀ i, C i} :
    (X ⟶ Y) ≃ (𝟙_ V ⟶ ∏ᶜ (fun i => (X i ⟶[V] Y i))) :=
  (Equiv.piCongrRight (fun i => eHomEquiv V)).trans
    { toFun := fun g => Pi.lift g
      invFun := fun h i => h ≫ Pi.π _ i
      left_inv := fun g => by funext i; simp
      right_inv := fun h => by ext i; simp }

/-- The name of a morphism of a product `V`-category is the product of the names of its
components. -/
@[simp] lemma vPiHomEquiv_apply {X Y : ∀ i, C i} (f : X ⟶ Y) :
    vPiHomEquiv (V := V) f = Pi.lift (fun i => eHomEquiv V (f i)) := rfl

/-- The `V`-enrichment of a product of `V`-categories: the hom-objects are the products of
the hom-objects of the factors. -/
noncomputable instance vPiEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory V (∀ i, C i) where
  Hom X Y := ∏ᶜ (fun i => (X i ⟶[V] Y i))
  id X := Pi.lift (fun i => eId V (X i))
  comp X Y Z := Pi.lift (fun i => (Pi.π _ i ⊗ₘ Pi.π _ i) ≫ eComp V (X i) (Y i) (Z i))
  id_comp X Y := by
    refine Limits.Pi.hom_ext _ _ (fun i => ?_)
    simp only [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Pi.lift_comp_π, Category.id_comp, MonoidalCategory.tensorHom_def']
    simp only [Category.assoc]
    rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    simp
  comp_id X Y := by
    refine Limits.Pi.hom_ext _ _ (fun i => ?_)
    simp only [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Pi.lift_comp_π, Category.id_comp, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    simp
  assoc W X Y Z := by
    refine Limits.Pi.hom_ext _ _ (fun i => ?_)
    simp only [Category.assoc, Pi.lift_comp_π]
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Pi.lift_comp_π, Pi.lift_comp_π,
      Category.id_comp, Category.id_comp]
    have h1 : (((Pi.π (fun i => (W i ⟶[V] X i)) i ⊗ₘ Pi.π (fun i => (X i ⟶[V] Y i)) i)
          ≫ eComp V (W i) (X i) (Y i)) ⊗ₘ Pi.π (fun i => (Y i ⟶[V] Z i)) i)
        = ((Pi.π (fun i => (W i ⟶[V] X i)) i ⊗ₘ Pi.π (fun i => (X i ⟶[V] Y i)) i)
            ⊗ₘ Pi.π (fun i => (Y i ⟶[V] Z i)) i) ≫ (eComp V (W i) (X i) (Y i) ▷ _) := by
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id]
    have h2 : (Pi.π (fun i => (W i ⟶[V] X i)) i ⊗ₘ
          ((Pi.π (fun i => (X i ⟶[V] Y i)) i ⊗ₘ Pi.π (fun i => (Y i ⟶[V] Z i)) i)
            ≫ eComp V (X i) (Y i) (Z i)))
        = (Pi.π (fun i => (W i ⟶[V] X i)) i ⊗ₘ (Pi.π (fun i => (X i ⟶[V] Y i)) i ⊗ₘ
            Pi.π (fun i => (Y i ⟶[V] Z i)) i)) ≫ (_ ◁ eComp V (X i) (Y i) (Z i)) := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id]
    rw [h1, h2, Category.assoc, Category.assoc,
      ← MonoidalCategory.associator_inv_naturality_assoc, e_assoc]
  homEquiv := vPiHomEquiv
  homEquiv_id X := by
    refine Limits.Pi.hom_ext _ _ (fun i => ?_)
    simp only [vPiHomEquiv_apply, eId, Pi.lift_comp_π]
    exact eHomEquiv_id V (X i)
  homEquiv_comp := fun {X Y Z} f g => by
    refine Limits.Pi.hom_ext _ _ (fun i => ?_)
    simp only [vPiHomEquiv_apply, eComp, Pi.lift_comp_π, Category.assoc]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Pi.lift_comp_π, Pi.lift_comp_π]
    exact eHomEquiv_comp V (f i) (g i)

/-- The identity of a product `V`-category. -/
lemma vPi_eId (X : ∀ i, C i) : eId V X = Pi.lift (fun i => eId V (X i)) := rfl

/-- The enriched composition of a product `V`-category. -/
lemma vPi_eComp (X Y Z : ∀ i, C i) :
    eComp V X Y Z
      = Pi.lift (fun i => (Pi.π _ i ⊗ₘ Pi.π _ i) ≫ eComp V (X i) (Y i) (Z i)) := rfl

/-- The name of a morphism of a product `V`-category. -/
lemma vPi_eHomEquiv {X Y : ∀ i, C i} (f : X ⟶ Y) :
    eHomEquiv V f = Pi.lift (fun i => eHomEquiv V (f i)) := rfl

/-- The name of a morphism of a product `V`-category, at a component. -/
@[simp] lemma vPi_eHomEquiv_π {X Y : ∀ i, C i} (f : X ⟶ Y) (i : ι) :
    eHomEquiv V f ≫ Pi.π (fun i => (X i ⟶[V] Y i)) i = eHomEquiv V (f i) := by
  rw [vPi_eHomEquiv, Pi.lift_comp_π]

/-- The enriched composition of a product `V`-category, at a component. -/
@[simp] lemma vPi_eComp_π (X Y Z : ∀ i, C i) (i : ι) :
    eComp V X Y Z ≫ Pi.π (fun i => (X i ⟶[V] Z i)) i
      = (Pi.π _ i ⊗ₘ Pi.π _ i) ≫ eComp V (X i) (Y i) (Z i) := by
  rw [vPi_eComp, Pi.lift_comp_π]

/-- Left whiskering in a product `V`-category, at a component. -/
lemma vPi_eHomWhiskerLeft_π (X : ∀ i, C i) {Y Y' : ∀ i, C i} (g : Y ⟶ Y') (i : ι) :
    eHomWhiskerLeft V X g ≫ Pi.π (fun i => (X i ⟶[V] Y' i)) i
      = Pi.π (fun i => (X i ⟶[V] Y i)) i ≫ eHomWhiskerLeft V (X i) (g i) := by
  dsimp [eHomWhiskerLeft]
  simp only [Category.assoc]
  rw [vPi_eComp_π, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, vPi_eHomEquiv_π]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [← MonoidalCategory.rightUnitor_inv_naturality_assoc]

/-- Right whiskering in a product `V`-category, at a component. -/
lemma vPi_eHomWhiskerRight_π {X X' : ∀ i, C i} (f : X ⟶ X') (Y : ∀ i, C i) (i : ι) :
    eHomWhiskerRight V f Y ≫ Pi.π (fun i => (X i ⟶[V] Y i)) i
      = Pi.π (fun i => (X' i ⟶[V] Y i)) i ≫ eHomWhiskerRight V (f i) (Y i) := by
  dsimp [eHomWhiskerRight]
  simp only [Category.assoc]
  rw [vPi_eComp_π, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, vPi_eHomEquiv_π]
  simp only [MonoidalCategory.tensorHom_def', Category.assoc]
  rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]

end

/-! ## The product as an object of `CAT_V` -/

section

variable {ι : Type s} [HasProductsOfShape ι V]
variable (C : ι → VCat.{max s w, v, max u s} V)

/-- The product of a family of `V`-categories. -/
noncomputable abbrev vProd : VCat.{max s w, v, max u s} V := VCat.of (∀ i, (C i).carrier)

/-- The projection of a product of `V`-categories. -/
noncomputable def vProj (i : ι) : VFunctor V (vProd C).carrier (C i).carrier where
  toFunctor := CategoryTheory.Pi.eval _ i
  emap X Y := Pi.π (fun i => (X i ⟶[V] Y i)) i
  emap_comp X Y Z := vPi_eComp_π X Y Z i
  emap_hom f := vPi_eHomEquiv_π f i

variable {C}

/-- The `V`-functor into a product induced by a family of `V`-functors. -/
noncomputable def vPiLift {D : VCat.{max s w, v, max u s} V}
    (g : ∀ i, VFunctor V D.carrier (C i).carrier) :
    VFunctor V D.carrier (vProd C).carrier where
  toFunctor := Functor.pi' (fun i => (g i).toFunctor)
  emap X Y := Pi.lift (fun i => (g i).emap X Y)
  emap_comp X Y Z := by
    refine Limits.Pi.hom_ext _ _ (fun i => ?_)
    -- the objects of `Functor.pi'`, written as the families they are
    change (eComp V X Y Z ≫ Pi.lift (fun i => (g i).emap X Z)) ≫
        Pi.π (fun i => (g i).obj X ⟶[V] (g i).obj Z) i =
      (((Pi.lift fun i => (g i).emap X Y) ⊗ₘ Pi.lift fun i => (g i).emap Y Z) ≫
        eComp V (fun i => (g i).obj X) (fun i => (g i).obj Y) (fun i => (g i).obj Z)) ≫
          Pi.π (fun i => (g i).obj X ⟶[V] (g i).obj Z) i
    rw [Category.assoc, Pi.lift_comp_π, (g i).emap_comp, Category.assoc, vPi_eComp_π,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Pi.lift_comp_π, Pi.lift_comp_π]
  emap_hom {X Y} f := by
    refine Limits.Pi.hom_ext _ _ (fun i => ?_)
    change (eHomEquiv V f ≫ Pi.lift (fun i => (g i).emap X Y)) ≫
        Pi.π (fun i => (g i).obj X ⟶[V] (g i).obj Y) i =
      eHomEquiv V (C := ∀ i, (C i).carrier) (X := fun i => (g i).obj X)
          (Y := fun i => (g i).obj Y) (fun i => (g i).toFunctor.map f) ≫
        Pi.π (fun i => (g i).obj X ⟶[V] (g i).obj Y) i
    rw [Category.assoc, Pi.lift_comp_π, (g i).emap_hom, vPi_eHomEquiv_π]

end

section

variable {ι : Type s} [HasProductsOfShape ι V] (C : ι → VCat.{max s w, v, max u s} V)

/-- **Products in `CAT_V`**: the product of a family of `V`-categories, with both
universal properties. -/
noncomputable def vCatProduct : Product C where
  pt := vProd C
  π i := vProj C i
  lift g := vPiLift (C := C) g
  lift_π g i := by
    refine VFunctor.ext' rfl ?_
    intro X Y
    -- the transport is along `rfl`
    exact (whisker_eq _ (eqToHom_refl _ _)).trans
      ((Category.comp_id _).trans (Pi.lift_comp_π (fun j => (g j).emap X Y) i))
  lift_uniq h := by
    refine VFunctor.ext' rfl ?_
    intro X Y
    refine (Category.comp_id _).trans ?_
    refine Limits.Pi.hom_ext _ _ (fun i => ?_)
    exact Pi.lift_comp_π _ i
  lift₂ {x f g} α :=
    { app := fun X i => (α i).app X
      vnaturality := fun X Y => by
        refine Limits.Pi.hom_ext _ _ (fun i => ?_)
        -- move the projection past the whiskerings; `f.emap X Y ≫ Pi.π _ i` is
        -- `(f ≫ vProj C i).emap X Y` by definition
        exact (Category.assoc _ _ _).trans ((whisker_eq _
          (vPi_eHomWhiskerLeft_π _ (fun i => (α i).app Y) i)).trans
            ((Category.assoc _ _ _).symm.trans (((α i).vnaturality X Y).trans
              ((Category.assoc _ _ _).trans ((whisker_eq _
                (vPi_eHomWhiskerRight_π (fun i => (α i).app X) _ i).symm).trans
                  (Category.assoc _ _ _).symm))))) }
  lift₂_π α i := VNatTrans.ext (funext fun _ => rfl)
  lift₂_uniq β := VNatTrans.ext (funext fun _ => rfl)

end

end UlmerBialgebras
