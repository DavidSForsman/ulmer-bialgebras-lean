module

public import Foundations.CategoryTheory.Bicategory.BiDense

/-!
# Components of transformations between restricted representables

For a pseudofunctor `F : X ⥤ᵖ C` and objects `c d : C`, a strong transformation
`σ : C(F-, c) ⟶ C(F-, d)` (that is, `σ : F.op.comp (yoneda.obj c) ⟶ F.op.comp (yoneda.obj d)`)
consists of functors `C(F b, c) ⥤ C(F b, d)` together with invertible naturality 2-cells. This
file packages these data as 1- and 2-cells of `C` with clean types, and restates the axioms of
strong transformations and modifications at the level of components. Working with these
components avoids terms that only typecheck up to unfolding of `Cat`-valued pseudofunctors.

## Main definitions

* `CategoryTheory.Pseudofunctor.RestrictedYoneda.obj`, `map`, `nat`, `modif`: the component
  1-cells, their action on 2-cells, the naturality isomorphisms, and the components of
  modifications.
* `CategoryTheory.Pseudofunctor.RestrictedYoneda.mkModif`: a modification built from its
  components.

## Main results

* `nat_hom_naturality`, `nat_hom_naturality₂`, `nat_id`, `nat_comp`: the axioms of a strong
  transformation, evaluated at a component.
* `modif_naturality`, `modif_nat`, `modif_ext`: the same for modifications.

## References

* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal
  categories in particular*][hofstraInnerAutoequivalencesGeneral2024], Definition 6.2.
-/

@[expose] public section

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Pseudofunctor.RestrictedYoneda

open _root_.CategoryTheory.Bicategory _root_.Bicategory.Opposite _root_.Bicategory.Opposite.Hom2
  Opposite StrongTrans

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : X ⥤ᵖ C} {c d : C}

/-- The component at `x : F b ⟶ c` of a transformation between restricted representables. -/
def obj (σ : F.op.comp (yoneda.obj c) ⟶ F.op.comp (yoneda.obj d)) (b : X) (x : F.obj b ⟶ c) :
    F.obj b ⟶ d :=
  (σ.app (Opposite.op b)).toFunctor.obj x

/-- The action on 2-cells of a component of a transformation between restricted
representables. -/
def map (σ : F.op.comp (yoneda.obj c) ⟶ F.op.comp (yoneda.obj d)) (b : X) {x x' : F.obj b ⟶ c}
    (φ : x ⟶ x') : obj σ b x ⟶ obj σ b x' :=
  (σ.app (Opposite.op b)).toFunctor.map φ

/-- The naturality isomorphism of a transformation between restricted representables at
a 1-cell `g` and a component `x`. -/
def nat (σ : F.op.comp (yoneda.obj c) ⟶ F.op.comp (yoneda.obj d)) {b₁ b₂ : X} (g : b₁ ⟶ b₂)
    (x : F.obj b₂ ⟶ c) : obj σ b₁ (F.map g ≫ x) ≅ F.map g ≫ obj σ b₂ x :=
  (Cat.Hom.toNatIso (σ.naturality g.op)).app x

/-- The component of a modification between transformations of restricted representables. -/
def modif {σ τ : F.op.comp (yoneda.obj c) ⟶ F.op.comp (yoneda.obj d)} (Γ : σ ⟶ τ) (b : X)
    (x : F.obj b ⟶ c) : obj σ b x ⟶ obj τ b x :=
  (Γ.as.app (Opposite.op b)).toNatTrans.app x

variable (σ τ : F.op.comp (yoneda.obj c) ⟶ F.op.comp (yoneda.obj d))

/-- `map σ b` preserves identities. -/
@[simp]
lemma map_id (b : X) (x : F.obj b ⟶ c) : map σ b (𝟙 x) = 𝟙 _ :=
  (σ.app (Opposite.op b)).toFunctor.map_id x

/-- `map σ b` preserves composition. -/
@[reassoc]
lemma map_comp (b : X) {x x' x'' : F.obj b ⟶ c} (φ : x ⟶ x') (ψ : x' ⟶ x'') :
    map σ b (φ ≫ ψ) = map σ b φ ≫ map σ b ψ :=
  (σ.app (Opposite.op b)).toFunctor.map_comp φ ψ

/-- Naturality of `nat` in the component. -/
@[reassoc]
lemma nat_hom_naturality {b₁ b₂ : X} (g : b₁ ⟶ b₂) {x x' : F.obj b₂ ⟶ c} (φ : x ⟶ x') :
    map σ b₁ (F.map g ◁ φ) ≫ (nat σ g x').hom = (nat σ g x).hom ≫ F.map g ◁ map σ b₂ φ :=
  (σ.naturality g.op).hom.toNatTrans.naturality φ

/-- The `naturality_naturality` axiom, evaluated at a component. -/
@[reassoc]
lemma nat_hom_naturality₂ {b₁ b₂ : X} {g g' : b₁ ⟶ b₂} (β : g ⟶ g') (x : F.obj b₂ ⟶ c) :
    map σ b₁ (F.map₂ β ▷ x) ≫ (nat σ g' x).hom = (nat σ g x).hom ≫ F.map₂ β ▷ obj σ b₂ x :=
  congr(($(σ.naturality_naturality (op2 β))).toNatTrans.app x)

/-- The `naturality_id` axiom, evaluated at a component. -/
lemma nat_id (b : X) (x : F.obj b ⟶ c) :
    (nat σ (𝟙 b) x).hom ≫ (F.mapId b).hom ▷ obj σ b x ≫ (λ_ _).hom =
      map σ b ((F.mapId b).hom ▷ x ≫ (λ_ x).hom) := by
  let x' : (F.op.comp (yoneda.obj c)).obj (Opposite.op b) := x
  have := congr(($(σ.naturality_id (Opposite.op b))).toNatTrans.app x')
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_toNatTrans, Cat.rightUnitor_inv_toNatTrans, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app] at this
  exact this.trans (by
    simp
    rfl)

/-- The `naturality_comp` axiom, evaluated at a component. -/
lemma nat_comp {b₁ b₂ b₃ : X} (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) (x : F.obj b₃ ⟶ c) :
    (nat σ (g ≫ h) x).hom ≫ (F.mapComp g h).hom ▷ obj σ b₃ x ≫ (α_ _ _ _).hom =
      map σ b₁ ((F.mapComp g h).hom ▷ x ≫ (α_ _ _ _).hom) ≫ (nat σ g (F.map h ≫ x)).hom ≫
        F.map g ◁ (nat σ h x).hom := by
  let x' : (F.op.comp (yoneda.obj c)).obj (Opposite.op b₃) := x
  have := congr(($(σ.naturality_comp h.op g.op)).toNatTrans.app x')
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, Functor.associator_hom_app,
    Functor.associator_inv_app] at this
  exact this.trans (by
    simp
    rfl)

/-- Naturality of the inverse of `nat` in the component. -/
@[reassoc]
lemma nat_inv_naturality {b₁ b₂ : X} (g : b₁ ⟶ b₂) {x x' : F.obj b₂ ⟶ c} (φ : x ⟶ x') :
    F.map g ◁ map σ b₂ φ ≫ (nat σ g x').inv = (nat σ g x).inv ≫ map σ b₁ (F.map g ◁ φ) := by
  rw [← cancel_epi (nat σ g x).hom, ← nat_hom_naturality_assoc]
  simp

/-- The `naturality_naturality` axiom for the inverse of `nat`, evaluated at a component. -/
@[reassoc]
lemma nat_inv_naturality₂ {b₁ b₂ : X} {g g' : b₁ ⟶ b₂} (β : g ⟶ g') (x : F.obj b₂ ⟶ c) :
    F.map₂ β ▷ obj σ b₂ x ≫ (nat σ g' x).inv = (nat σ g x).inv ≫ map σ b₁ (F.map₂ β ▷ x) := by
  rw [← cancel_epi (nat σ g x).hom, ← nat_hom_naturality₂_assoc]
  simp

/-- The `naturality_id` axiom, solved for `nat σ (𝟙 b) x`. -/
lemma nat_id_hom (b : X) (x : F.obj b ⟶ c) :
    (nat σ (𝟙 b) x).hom = map σ b ((F.mapId b).hom ▷ x ≫ (λ_ x).hom) ≫ (λ_ _).inv ≫
      (F.mapId b).inv ▷ obj σ b x := by
  rw [← nat_id]
  simp

/-- The `naturality_id` axiom, solved for the inverse of `nat σ (𝟙 b) x`. -/
lemma nat_id_inv (b : X) (x : F.obj b ⟶ c) :
    (nat σ (𝟙 b) x).inv = (F.mapId b).hom ▷ obj σ b x ≫ (λ_ _).hom ≫
      map σ b ((λ_ x).inv ≫ (F.mapId b).inv ▷ x) := by
  rw [← cancel_epi (nat σ (𝟙 b) x).hom, Iso.hom_inv_id, reassoc_of% nat_id, ← map_comp]
  simp

/-- The `naturality_comp` axiom, solved for `nat σ (g ≫ h) x`. -/
lemma nat_comp_hom {b₁ b₂ b₃ : X} (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) (x : F.obj b₃ ⟶ c) :
    (nat σ (g ≫ h) x).hom = map σ b₁ ((F.mapComp g h).hom ▷ x ≫ (α_ _ _ _).hom) ≫
      (nat σ g (F.map h ≫ x)).hom ≫ F.map g ◁ (nat σ h x).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp g h).inv ▷ obj σ b₃ x := by
  rw [← reassoc_of% nat_comp]
  simp

/-- The `naturality_comp` axiom, solved for the inverse of `nat σ (g ≫ h) x`. -/
lemma nat_comp_inv {b₁ b₂ b₃ : X} (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) (x : F.obj b₃ ⟶ c) :
    (nat σ (g ≫ h) x).inv = (F.mapComp g h).hom ▷ obj σ b₃ x ≫ (α_ _ _ _).hom ≫
      F.map g ◁ (nat σ h x).inv ≫ (nat σ g (F.map h ≫ x)).inv ≫
        map σ b₁ ((α_ _ _ _).inv ≫ (F.mapComp g h).inv ▷ x) := by
  rw [← cancel_epi (nat σ (g ≫ h) x).hom, Iso.hom_inv_id, nat_comp_hom]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, ← map_comp]
  simp

variable {σ τ}

/-- Naturality of a modification component in the component variable. -/
@[reassoc]
lemma modif_naturality (Γ : σ ⟶ τ) (b : X) {x x' : F.obj b ⟶ c} (φ : x ⟶ x') :
    map σ b φ ≫ modif Γ b x' = modif Γ b x ≫ map τ b φ :=
  (Γ.as.app (Opposite.op b)).toNatTrans.naturality φ

/-- The modification axiom, evaluated at a component. -/
@[reassoc]
lemma modif_nat (Γ : σ ⟶ τ) {b₁ b₂ : X} (g : b₁ ⟶ b₂) (x : F.obj b₂ ⟶ c) :
    modif Γ b₁ (F.map g ≫ x) ≫ (nat τ g x).hom = (nat σ g x).hom ≫ F.map g ◁ modif Γ b₂ x :=
  congr(($(Γ.as.naturality g.op)).toNatTrans.app x)

/-- The components of the identity modification are identities. -/
@[simp]
lemma modif_id (b : X) (x : F.obj b ⟶ c) : modif (𝟙 σ) b x = 𝟙 _ := rfl

/-- The components of a composite of modifications are composites. -/
@[simp, reassoc]
lemma modif_comp {ρ : F.op.comp (yoneda.obj c) ⟶ F.op.comp (yoneda.obj d)} (Γ : σ ⟶ τ)
    (Δ : τ ⟶ ρ) (b : X) (x : F.obj b ⟶ c) : modif (Γ ≫ Δ) b x = modif Γ b x ≫ modif Δ b x :=
  rfl

/-- Modifications between transformations of restricted representables are determined by their
components. -/
lemma modif_ext {Γ₁ Γ₂ : σ ⟶ τ} (h : ∀ b x, modif Γ₁ b x = modif Γ₂ b x) : Γ₁ = Γ₂ := by
  ext b : 2
  ext x
  exact h b.unop x

/-- Build a modification from its components. -/
def mkModif (app : ∀ b x, obj σ b x ⟶ obj τ b x)
    (naturality : ∀ b {x x' : F.obj b ⟶ c} (φ : x ⟶ x'),
      map σ b φ ≫ app b x' = app b x ≫ map τ b φ)
    (modif_nat : ∀ {b₁ b₂ : X} (g : b₁ ⟶ b₂) (x : F.obj b₂ ⟶ c),
      app b₁ (F.map g ≫ x) ≫ (nat τ g x).hom = (nat σ g x).hom ≫ F.map g ◁ app b₂ x) :
    σ ⟶ τ :=
  ⟨{ app b := NatTrans.toCatHom₂ { app := app b.unop, naturality _ _ φ := naturality _ φ }
     naturality g := by
      ext x
      exact modif_nat g.unop x }⟩

/-- The components of `mkModif app _ _` are given by `app`. -/
@[simp]
lemma modif_mkModif (app : ∀ b x, obj σ b x ⟶ obj τ b x) (naturality) (modif_nat) (b : X)
    (x : F.obj b ⟶ c) : modif (mkModif app naturality modif_nat) b x = app b x := rfl

section RestrictedYonedaFunctor

variable (F) (u v : c ⟶ d)

/-- The components of `restrictedYonedaFunctor` are postcompositions. -/
lemma obj_restrictedYoneda (b : X) (y : F.obj b ⟶ c) :
    obj ((F.restrictedYonedaFunctor c d).obj u) b y = y ≫ u := rfl

/-- The action on 2-cells of the components of `restrictedYonedaFunctor`. -/
lemma map_restrictedYoneda (b : X) {y y' : F.obj b ⟶ c} (φ : y ⟶ y') :
    map ((F.restrictedYonedaFunctor c d).obj u) b φ = φ ▷ u := rfl

/-- The naturality isomorphisms of `restrictedYonedaFunctor` are associators. -/
lemma nat_restrictedYoneda {b₁ b₂ : X} (g : b₁ ⟶ b₂) (y : F.obj b₂ ⟶ c) :
    nat ((F.restrictedYonedaFunctor c d).obj u) g y = α_ (F.map g) y u := rfl

variable {u v}

/-- The components of the image of a 2-cell `δ` under `restrictedYonedaFunctor` are
whiskerings by `δ`. -/
lemma modif_restrictedYoneda (δ : u ⟶ v) (b : X) (y : F.obj b ⟶ c) :
    modif ((F.restrictedYonedaFunctor c d).map δ) b y = y ◁ δ := rfl

end RestrictedYonedaFunctor

end CategoryTheory.Pseudofunctor.RestrictedYoneda
