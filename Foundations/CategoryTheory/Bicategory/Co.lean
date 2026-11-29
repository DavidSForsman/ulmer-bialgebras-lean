module

public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Foundations.CategoryTheory.Bicategory.StrictHelpers

/-!
# The 2-cell dual of a bicategory

The 2-cell dual has the same objects and 1-cells as the original bicategory, and reverses the
2-cells. Mathlib provides the 1-cell opposite but does not yet define this 2-cell dual.

## Main results

* `Bicategory.Co`: the 2-cell dual of a bicategory, strict when the original is strict.
* `Bicategory.Co.toCoCo`, `Bicategory.Co.fromCoCo`: strict pseudofunctors between a
  bicategory and its double 2-cell dual, with round trips equal to the identity pseudofunctors.
* `Bicategory.Co.homEquiv`, `Bicategory.Co.catHomEquiv`: the opposite hom-category and `Cat`
  comparisons.

## References

* [S. Lack, *A 2-Categories Companion*][lack2CategoriesCompanion2010]
-/

@[expose] public section

universe w v u

open CategoryTheory Bicategory Opposite

namespace Bicategory

/-- A copy of the objects of a bicategory, used to reverse its 2-cells. -/
structure Co (B : Type u) where
  /-- The underlying object of the original bicategory. -/
  unco : B

@[inherit_doc] scoped[Bicategory] postfix:max "ᶜᵒ" => Co

namespace Co

variable {B : Type u}

/-- Regard an object as an object of its bicategory's 2-cell dual. -/
def co (a : B) : Co B := ⟨a⟩


/-- Unwrapping a wrapped object gives the original object. -/
@[simp] theorem unco_co (a : B) : unco (co a) = a := rfl
/-- Wrapping an unwrapped object gives the original dual object. -/
@[simp] theorem co_unco (a : Co B) : co (unco a) = a := rfl

variable [Bicategory.{w, v} B]

/-- The underlying 1-cell data of the 2-cell dual. -/
instance categoryStruct : CategoryStruct.{v} (Co B) where
  Hom a b := (unco a ⟶ unco b)ᵒᵖ
  id a := op (𝟙 (unco a))
  comp f g := op (f.unop ≫ g.unop)

/-- Regard a 1-cell as a 1-cell of the 2-cell dual. -/
def homCo {a b : B} (f : a ⟶ b) : co a ⟶ co b := op f

/-- Forget the 2-cell-dual 1-cell wrapper. -/
def homUnco {a b : Co B} (f : a ⟶ b) : unco a ⟶ unco b := Opposite.unop f

/-- Unwrapping a wrapped 1-cell gives the original 1-cell. -/
@[simp] theorem hom_unco_co {a b : B} (f : a ⟶ b) : homUnco (homCo f) = f := rfl
/-- Wrapping an unwrapped 1-cell gives the original dual 1-cell. -/
@[simp] theorem hom_co_unco {a b : Co B} (f : a ⟶ b) : homCo (homUnco f) = f := rfl

/-- The hom-categories of the 2-cell dual. -/
instance homCategory (a b : Co B) : Category (a ⟶ b) :=
  inferInstanceAs (Category ((unco a ⟶ unco b)ᵒᵖ))

/-- Regard a 2-cell as a reversed 2-cell in the 2-cell dual. -/
def cellCo {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : homCo g ⟶ homCo f := η.op

/-- Forget the 2-cell-dual 2-cell wrapper. -/
def cellUnco {a b : Co B} {f g : a ⟶ b} (η : f ⟶ g) : homUnco g ⟶ homUnco f := η.unop

/-- Unwrapping a reversed 2-cell gives the original 2-cell. -/
@[simp] theorem cell_unco_co {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    cellUnco (cellCo η) = η := rfl

/-- Wrapping an unwrapped 2-cell gives the original dual 2-cell. -/
@[simp] theorem cell_co_unco {a b : Co B} {f g : a ⟶ b} (η : f ⟶ g) :
    cellCo (cellUnco η) = η := rfl

/-- Whiskering a reversed 2-cell on the left. -/
def whiskerLeft {a b c : Co B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ≫ g ⟶ f ≫ h := ((Opposite.unop f) ◁ η.unop).op

/-- Whiskering a reversed 2-cell on the right. -/
def whiskerRight {a b c : Co B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    f ≫ h ⟶ g ≫ h := (η.unop ▷ (Opposite.unop h)).op

/-- The associator in the 2-cell dual. -/
def associator {a b c d : Co B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (f ≫ g) ≫ h ≅ f ≫ (g ≫ h) :=
  (α_ (Opposite.unop f) (Opposite.unop g) (Opposite.unop h)).symm.op

/-- The left unitor in the 2-cell dual. -/
def leftUnitor {a b : Co B} (f : a ⟶ b) : 𝟙 a ≫ f ≅ f := (λ_ (Opposite.unop f)).symm.op

/-- The right unitor in the 2-cell dual. -/
def rightUnitor {a b : Co B} (f : a ⟶ b) : f ≫ 𝟙 b ≅ f := (ρ_ (Opposite.unop f)).symm.op

/-- The associators of the 2-cell dual satisfy the pentagon identity. -/
theorem pentagon_co {a b c d e : Co B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (i : d ⟶ e) :
    whiskerRight (associator f g h).hom i ≫ (associator f (g ≫ h) i).hom ≫
      whiskerLeft f (associator g h i).hom =
      (associator (f ≫ g) h i).hom ≫ (associator f g (h ≫ i)).hom :=
  Quiver.Hom.unop_inj <|
    (Category.assoc _ _ _).trans
      (Bicategory.pentagon_inv (Opposite.unop f) (Opposite.unop g) (Opposite.unop h)
        (Opposite.unop i))

/-- The associators and unitors of the 2-cell dual satisfy the triangle identity. -/
theorem triangle_co {a b c : Co B} (f : a ⟶ b) (g : b ⟶ c) :
    (associator f (𝟙 b) g).hom ≫ whiskerLeft f (leftUnitor g).hom =
      whiskerRight (rightUnitor f).hom g :=
  Quiver.Hom.unop_inj (Bicategory.triangle_assoc_comp_left_inv _ _)

/-- The 2-cell dual of a bicategory. -/
instance bicategory : Bicategory.{w, v} (Co B) where
  __ := categoryStruct
  homCategory := homCategory
  whiskerLeft f _ _ η := whiskerLeft f η
  whiskerRight η h := whiskerRight η h
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  whiskerLeft_id _ _ := Quiver.Hom.unop_inj (Bicategory.whiskerLeft_id _ _)
  whiskerLeft_comp {_ _ _} _ {_ _ _} _ _ := Quiver.Hom.unop_inj (Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft {_ _ _ _} η := Quiver.Hom.unop_inj <|
    (Bicategory.id_whiskerLeft η.unop).trans (Category.assoc _ _ _).symm
  comp_whiskerLeft {_ _ _ _} _ _ {_ _} η := Quiver.Hom.unop_inj <|
    (Bicategory.comp_whiskerLeft _ _ η.unop).trans (Category.assoc _ _ _).symm
  id_whiskerRight _ _ := Quiver.Hom.unop_inj (Bicategory.id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Quiver.Hom.unop_inj (Bicategory.comp_whiskerRight _ _ _)
  whiskerRight_id {_ _ _ _} η := Quiver.Hom.unop_inj <|
    (Bicategory.whiskerRight_id η.unop).trans (Category.assoc _ _ _).symm
  whiskerRight_comp {_ _ _ _ _ _} η _ _ := Quiver.Hom.unop_inj <|
    (Bicategory.whiskerRight_comp η.unop _ _).trans (Category.assoc _ _ _).symm
  whisker_assoc {_ _ _ _} _ {_ _} η _ := Quiver.Hom.unop_inj <|
    (Bicategory.whisker_assoc _ η.unop _).trans (Category.assoc _ _ _).symm
  whisker_exchange {_ _ _ _ _ _ _} η θ := Quiver.Hom.unop_inj <|
    (Bicategory.whisker_exchange η.unop θ.unop).symm
  pentagon := pentagon_co
  triangle := triangle_co

/-- Reversing 2-cells reverses their vertical composition. -/
@[simp] theorem cell_co_comp {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cellCo (η ≫ θ) = cellCo θ ≫ cellCo η := rfl

/-- Left whiskering commutes with reversing 2-cells. -/
@[simp] theorem cell_co_whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) : cellCo (f ◁ η) = homCo f ◁ cellCo η := rfl

/-- Right whiskering commutes with reversing 2-cells. -/
@[simp] theorem cell_co_whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) : cellCo (η ▷ h) = cellCo η ▷ homCo h := rfl

/-- The 2-cell dual of a strict bicategory is strict. -/
instance strict [Bicategory.Strict B] : Bicategory.Strict (Co B) where
  id_comp f := congr(op $(Bicategory.Strict.id_comp (Opposite.unop f)))
  comp_id f := congr(op $(Bicategory.Strict.comp_id (Opposite.unop f)))
  assoc f g h := congr(op $(Bicategory.Strict.assoc (Opposite.unop f)
    (Opposite.unop g) (Opposite.unop h)))
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    rw [eqToIso.hom, eqToHom_unop]
    exact congr(($(Bicategory.Strict.leftUnitor_eqToIso (Opposite.unop f))).inv)
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    rw [eqToIso.hom, eqToHom_unop]
    exact congr(($(Bicategory.Strict.rightUnitor_eqToIso (Opposite.unop f))).inv)
  associator_eqToIso f g h := by
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    rw [eqToIso.hom, eqToHom_unop]
    exact congr(($(Bicategory.Strict.associator_eqToIso (Opposite.unop f) (Opposite.unop g)
      (Opposite.unop h))).inv)


/-- Taking the 2-cell dual twice recovers the original objects. -/
def coCoEquiv : Co (Co B) ≃ B where
  toFun a := a.unco.unco
  invFun a := co (co a)
  left_inv := by
    intro ⟨⟨a⟩⟩
    rfl
  right_inv := fun _ => rfl

/-- The hom-category in the 2-cell dual is the opposite of the original hom-category. -/
def homEquiv (a b : B) : (co a ⟶ co b) ≌ (a ⟶ b)ᵒᵖ :=
  CategoryTheory.Equivalence.refl

/-- The hom-category of the double 2-cell dual is equivalent to the original hom-category. -/
def coCoHomEquiv (a b : B) : (co (co a) ⟶ co (co b)) ≌ (a ⟶ b) :=
  CategoryTheory.opOpEquivalence (a ⟶ b)


/-- In the 2-cell dual of `Cat`, each hom-category is the opposite functor category. -/
def catHomEquiv (X Y : Cat.{v, u}) : (co X ⟶ co Y) ≌ (X ⥤ Y)ᵒᵖ :=
  (homEquiv X Y).trans (Cat.catHomEquiv X Y).op


/-- The canonical strict pseudofunctor into the double 2-cell dual. -/
def toCoCo : CategoryTheory.StrictPseudofunctor B (Co (Co B)) :=
  CategoryTheory.StrictPseudofunctor.mk' {
    obj a := co (co a)
    map f := op (op f)
    map₂ η := η.op.op
    map₂_whisker_left {_ _ _} f {_ _} η := by
      apply Quiver.Hom.unop_inj
      apply Quiver.Hom.unop_inj
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_whisker_right {_ _ _} {_ _} η g := by
      apply Quiver.Hom.unop_inj
      apply Quiver.Hom.unop_inj
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_left_unitor {_ _} f := by
      apply Quiver.Hom.unop_inj
      apply Quiver.Hom.unop_inj
      exact (Category.id_comp _).symm
    map₂_right_unitor {_ _} f := by
      apply Quiver.Hom.unop_inj
      apply Quiver.Hom.unop_inj
      exact (Category.id_comp _).symm
    map₂_associator {_ _ _ _} f g h := by
      apply Quiver.Hom.unop_inj
      apply Quiver.Hom.unop_inj
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm }

/-- The canonical strict pseudofunctor from the double 2-cell dual. -/
def fromCoCo : CategoryTheory.StrictPseudofunctor (Co (Co B)) B :=
  CategoryTheory.StrictPseudofunctor.mk' {
    obj a := a.unco.unco
    map f := Opposite.unop (Opposite.unop f)
    map₂ η := η.unop.unop }


/-- The double-dual round trip fixes objects of the original bicategory. -/
@[simp] theorem from_co_co_to_co_co_obj (a : B) :
    fromCoCo.obj (toCoCo.obj a) = a := rfl

/-- The double-dual round trip fixes 1-cells of the original bicategory. -/
@[simp] theorem from_co_co_to_co_co_map {a b : B} (f : a ⟶ b) :
    fromCoCo.map (toCoCo.map f) = f := rfl

/-- The double-dual round trip fixes 2-cells of the original bicategory. -/
@[simp] theorem from_co_co_to_co_co_map₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    fromCoCo.map₂ (toCoCo.map₂ η) = η := rfl

/-- The reverse double-dual round trip fixes objects. -/
@[simp] theorem to_co_co_from_co_co_obj (a : Co (Co B)) :
    toCoCo.obj (fromCoCo.obj a) = a := by
  cases a with
  | mk a =>
    cases a
    rfl

/-- The reverse double-dual round trip fixes 1-cells. -/
@[simp] theorem to_co_co_from_co_co_map {a b : Co (Co B)} (f : a ⟶ b) :
    toCoCo.map (fromCoCo.map f) = f := rfl

/-- The reverse double-dual round trip fixes 2-cells. -/
@[simp] theorem to_co_co_from_co_co_map₂ {a b : Co (Co B)} {f g : a ⟶ b} (η : f ⟶ g) :
    toCoCo.map₂ (fromCoCo.map₂ η) = η := rfl


private lemma transport_roundtrip {J : Type*} [Category J] {x y : J}
    (p : x = y) (q : y = x) : (eqToIso p ≪≫ eqToIso q).hom = 𝟙 x := by
  subst p
  simp

/-- The double dual followed by the canonical inverse is the identity pseudofunctor. -/
theorem toCoCo_comp_fromCoCo :
    toCoCo.toPseudofunctor.comp fromCoCo.toPseudofunctor =
      CategoryTheory.Pseudofunctor.id B := by
  dsimp only [CategoryTheory.Pseudofunctor.comp, CategoryTheory.Pseudofunctor.id]
  congr 1
  all_goals
    funext
    ext
    simp only [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
      StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂Iso_eqToIso,
      from_co_co_to_co_co_obj, from_co_co_to_co_co_map, Iso.refl_hom]
  all_goals
    exact transport_roundtrip _ _


/-- The canonical inverse followed by the double dual is the identity pseudofunctor. -/
theorem fromCoCo_comp_toCoCo :
    fromCoCo.toPseudofunctor.comp toCoCo.toPseudofunctor =
      CategoryTheory.Pseudofunctor.id (Co (Co B)) := by
  dsimp only [CategoryTheory.Pseudofunctor.comp, CategoryTheory.Pseudofunctor.id]
  congr 1
  all_goals
    funext
    ext
    simp only [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
      StrictPseudofunctor.mapComp_eq_eqToIso, PrelaxFunctor.map₂Iso_eqToIso,
      to_co_co_from_co_co_map, Iso.refl_hom]
  all_goals
    exact transport_roundtrip _ _


/-- The `Cat` hom comparison sends a reversed 2-cell to the opposite natural transformation. -/
@[simp] theorem cat_hom_equiv_map {X Y : Cat.{v, u}} {F G : co X ⟶ co Y} (η : F ⟶ G) :
    (catHomEquiv X Y).functor.map η = (Cat.Hom₂.toNatTrans η.unop).op := rfl



end Co
end Bicategory
