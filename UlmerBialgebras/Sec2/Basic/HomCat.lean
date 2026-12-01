module

public import UlmerBialgebras.Sec2.Basic.PIE
public import UlmerBialgebras.Sec2.Basic.InsEqCat

/-!
# Hom-categories of a 2-category and the representable comparison equivalences

For Section 7 of *A Syntactic Approach to Ulmer's Bialgebras* we need the functors
between hom-categories of a bicategory induced by pre- and post-composition, and the comparison
between the hom-category of a PIE limit and the corresponding PIE limit of hom-categories:

* `UlmerBialgebras.precomp f c : (y ⟶ c) ⥤ (x ⟶ c)` for `f : x ⟶ y` and
  `UlmerBialgebras.postcomp x u : (x ⟶ c) ⥤ (x ⟶ d)` for `u : c ⟶ d`;
* `UlmerBialgebras.Product.homEquiv P x : (x ⟶ P.pt) ≌ ∀ i, (x ⟶ c i)`;
* `UlmerBialgebras.Inserter.homEquiv I x : (x ⟶ I.pt) ≌ Ins (postcomp x f) (postcomp x g)`;
* `UlmerBialgebras.Equifier.homEquiv E x : (x ⟶ E.pt) ≌ Equif (postcompNat x η) (postcompNat x θ)`.

Each comparison is the functor given by composing with the canonical 1-cell out of the PIE
limit; the universal properties of `UlmerBialgebras.Product`, `UlmerBialgebras.Inserter` and
`UlmerBialgebras.Equifier` say precisely that these functors are full, faithful and (strictly)
essentially surjective.

This is the statement, made after Remark 2.2, that the representable 2-functors `K(x, -)`
preserve and jointly reflect PIE limits.

## Main results

* `UlmerBialgebras.precomp`, `UlmerBialgebras.postcomp`: the functors between hom-categories given
  by pre- and post-composition.
* `UlmerBialgebras.Product.homEquiv`: the equivalence `(x ⟶ P.pt) ≌ ∀ i, (x ⟶ c i)`.
* `UlmerBialgebras.Inserter.homEquiv`: the equivalence
  `(x ⟶ I.pt) ≌ Ins (postcomp x f) (postcomp x g)`.
* `UlmerBialgebras.Equifier.homEquiv`: the equivalence
  `(x ⟶ E.pt) ≌ Equif (postcompNat x η) (postcompNat x θ)`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 2.1, Remark 2.2 and Section 7
* [S. Lack, *A 2-Categories Companion*][lack2CategoriesCompanion2010]
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w s

namespace UlmerBialgebras

open CategoryTheory

/-! ## Pre- and post-composition functors -/

section Composition

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- Pre-composition with `f : x ⟶ y` as a functor `K(y, c) ⥤ K(x, c)`. -/
@[simps, implicit_reducible]
def precomp {x y : Obj} (f : x ⟶ y) (c : Obj) : (y ⟶ c) ⥤ (x ⟶ c) where
  obj h := f ≫ h
  map α := f ◁ α

/-- Post-composition with `u : c ⟶ d` as a functor `K(x, c) ⥤ K(x, d)`. -/
@[simps, implicit_reducible]
def postcomp (x : Obj) {c d : Obj} (u : c ⟶ d) : (x ⟶ c) ⥤ (x ⟶ d) where
  obj h := h ≫ u
  map α := α ▷ u

/-- Post-composition with a 2-cell `η : f ⟶ g` as a natural transformation between the
post-composition functors. -/
@[simps]
def postcompNat (x : Obj) {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) :
    postcomp x f ⟶ postcomp x g where
  app h := h ◁ η
  naturality _ _ α := Eq.symm <| Bicategory.whisker_exchange α η

/-- Post-composition with a composite 1-cell `f ≫ g` is post-composition with `f` followed by
post-composition with `g`, through the inverse associators `(k ≫ f) ≫ g ≅ k ≫ (f ≫ g)`. -/
@[simps!]
def postcompCompAssocIso (x : Obj) {c d e : Obj} (f : c ⟶ d) (g : d ⟶ e) :
    postcomp x (f ≫ g) ≅ postcomp x f ⋙ postcomp x g :=
  NatIso.ofComponents (fun k => (α_ k f g).symm) fun α =>
    Bicategory.associator_inv_naturality_left α f g

/-- Post-composition with an identity 1-cell is the identity functor, through the right
unitors `k ≫ 𝟙 c ≅ k`. -/
@[simps!]
def postcompIdIso (x c : Obj) : postcomp x (𝟙 c) ≅ 𝟭 (x ⟶ c) :=
  NatIso.ofComponents (fun k => ρ_ k) fun α => Bicategory.rightUnitor_naturality α

/-- For a cone `e` with `e ◁ η = e ◁ θ`, each composite `k ≫ e` lies in the equifier of
`η ∘ -` and `θ ∘ -`, in any bicategory. -/
lemma Equifier.equifProp_comp (x : Obj) {a b : Obj} {f g : a ⟶ b} {η θ : f ⟶ g} {pt : Obj}
    (e : pt ⟶ a) (hcond : e ◁ η = e ◁ θ) (k : x ⟶ pt) :
    CategoryTheory.Equifier.objectProperty (postcompNat x η) (postcompNat x θ) (k ≫ e) := by
  change (k ≫ e) ◁ η = (k ≫ e) ◁ θ
  rw [Bicategory.comp_whiskerLeft k e η, Bicategory.comp_whiskerLeft k e θ, hcond]

end Composition

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-! ## Products -/

namespace Product

variable {ι : Type s} {c : ι → Obj} (P : Product c) (x : Obj)

/-- The comparison functor `K(x, ∏ cᵢ) ⥤ ∏ K(x, cᵢ)`. -/
@[simps]
def homFunctor : (x ⟶ P.pt) ⥤ (∀ i, (x ⟶ c i)) where
  obj h i := h ≫ P.π i
  map α i := α ▷ P.π i
  map_id h := by funext i; exact Bicategory.id_whiskerRight h (P.π i)
  map_comp α β := by funext i; exact Bicategory.comp_whiskerRight α β (P.π i)

/-- The comparison functor `K(x, ∏ cᵢ) ⥤ ∏ K(x, cᵢ)` is faithful. -/
instance : (homFunctor P x).Faithful where
  map_injective h := P.cell_ext (funext_iff.mp h)

/-- The comparison functor `K(x, ∏ cᵢ) ⥤ ∏ K(x, cᵢ)` is full. -/
instance : (homFunctor P x).Full where
  map_surjective {g h} γ := ⟨P.lift₂ fun i => γ i, by funext i; exact P.lift₂_π _ i⟩

/-- The comparison functor `K(x, ∏ cᵢ) ⥤ ∏ K(x, cᵢ)` is essentially surjective. -/
instance : (homFunctor P x).EssSurj where
  mem_essImage k :=
    ⟨P.lift k, ⟨eqToIso (funext fun i => P.lift_π k i)⟩⟩

/-- The comparison functor `K(x, ∏ cᵢ) ⥤ ∏ K(x, cᵢ)` is an equivalence. -/
instance : (homFunctor P x).IsEquivalence where

/-- The comparison equivalence `K(x, ∏ cᵢ) ≌ ∏ K(x, cᵢ)`. -/
noncomputable def homEquiv : (x ⟶ P.pt) ≌ (∀ i, (x ⟶ c i)) :=
  (homFunctor P x).asEquivalence

end Product

/-! ## Inserters -/

namespace Inserter

variable {a b : Obj} {f g : a ⟶ b} (I : Inserter f g) (x : Obj)

/-- The structure 2-cell of the inserter, transported to the hom-category: `k ◁ φ` conjugated by
the associators. -/
def homCell (k : x ⟶ I.pt) :
    (postcomp x f).obj (k ≫ I.u) ⟶ (postcomp x g).obj (k ≫ I.u) :=
  I.phiAt k

/-- The 2-cells `homCell I x k` are natural in `k`, so that they form an object of the
inserter of `f ∘ -` and `g ∘ -`. -/
lemma homCell_naturality {k k' : x ⟶ I.pt} (α : k ⟶ k') :
    homCell I x k ≫ (postcomp x g).map (α ▷ I.u)
      = (postcomp x f).map (α ▷ I.u) ≫ homCell I x k' :=
  I.phiAt_square α

/-- The comparison functor `K(x, Ins(f, g)) ⥤ Ins(f ∘ -, g ∘ -)`. -/
@[simps]
def homFunctor : (x ⟶ I.pt) ⥤ CategoryTheory.Inserter (postcomp x f) (postcomp x g) where
  obj k := { obj := k ≫ I.u, hom := homCell I x k }
  map α := ⟨α ▷ I.u, (homCell_naturality I x α).symm⟩
  map_id k := by ext; exact Bicategory.id_whiskerRight k I.u
  map_comp α β := by ext; exact Bicategory.comp_whiskerRight α β I.u

/-- The comparison functor `K(x, Ins(f, g)) ⥤ Ins(f ∘ -, g ∘ -)` is faithful. -/
instance : (homFunctor I x).Faithful where
  map_injective h := I.lift₂_uniq _ _ (congrArg CategoryTheory.Inserter.Hom.hom h)

/-- The comparison functor `K(x, Ins(f, g)) ⥤ Ins(f ∘ -, g ∘ -)` is full. -/
instance : (homFunctor I x).Full where
  map_surjective {k k'} β := ⟨I.lift₂' β.hom β.comm.symm, by ext; exact I.lift₂'_u β.hom _⟩

/-- The comparison functor `K(x, Ins(f, g)) ⥤ Ins(f ∘ -, g ∘ -)` is essentially surjective. -/
instance : (homFunctor I x).EssSurj where
  mem_essImage y :=
    ⟨I.lift y.obj y.hom, ⟨eqToIso (CategoryTheory.Inserter.obj_ext (I.lift_u y.obj y.hom)
      (I.phiAt_lift y.obj y.hom))⟩⟩

/-- The comparison functor `K(x, Ins(f, g)) ⥤ Ins(f ∘ -, g ∘ -)` is an equivalence. -/
instance : (homFunctor I x).IsEquivalence where

/-- The comparison equivalence `K(x, Ins(f, g)) ≌ Ins(f ∘ -, g ∘ -)`. -/
noncomputable def homEquiv : (x ⟶ I.pt) ≌ CategoryTheory.Inserter (postcomp x f) (postcomp x g) :=
  (homFunctor I x).asEquivalence

section Strict

variable [Bicategory.Strict Obj]

/-- In a strict bicategory, `homCell I x k` is `k ◁ φ` between the identities
`Category.assoc`. -/
lemma homCell_eq_eqToHom (k : x ⟶ I.pt) :
    homCell I x k =
      eqToHom (Category.assoc k I.u f) ≫ (k ◁ I.φ) ≫ eqToHom (Category.assoc k I.u g).symm :=
  I.phiAt_eq_eqToHom k

end Strict

end Inserter

/-! ## Equifiers -/

namespace Equifier

variable {a b : Obj} {f g : a ⟶ b} {η θ : f ⟶ g} (E : Equifier η θ) (x : Obj)

/-- For `k : x ⟶ Eq(η, θ)`, the composite `k ≫ e` lies in the equifier of `η ∘ -` and
`θ ∘ -`. -/
lemma homProp (k : x ⟶ E.pt) :
    CategoryTheory.Equifier.objectProperty (postcompNat x η) (postcompNat x θ) (k ≫ E.e) :=
  equifProp_comp x E.e E.cond k

/-- The comparison functor `K(x, Eq(η, θ)) ⥤ Eq(η ∘ -, θ ∘ -)`. -/
@[simps]
def homFunctor : (x ⟶ E.pt) ⥤ CategoryTheory.Equifier (postcompNat x η) (postcompNat x θ) where
  obj k := ⟨k ≫ E.e, homProp E x k⟩
  map α := ObjectProperty.homMk (α ▷ E.e)
  map_id k := by ext; exact Bicategory.id_whiskerRight k E.e
  map_comp α β := by ext; exact Bicategory.comp_whiskerRight α β E.e

/-- The comparison functor `K(x, Eq(η, θ)) ⥤ Eq(η ∘ -, θ ∘ -)` is faithful. -/
instance : (homFunctor E x).Faithful where
  map_injective h := E.faithful _ _ ((CategoryTheory.Equifier.proj _ _).congr_map h)

/-- The comparison functor `K(x, Eq(η, θ)) ⥤ Eq(η ∘ -, θ ∘ -)` is full. -/
instance : (homFunctor E x).Full where
  map_surjective {k k'} β := by
    obtain ⟨α, hα⟩ := E.full β.hom
    exact ⟨α, by ext; exact hα⟩

/-- The comparison functor `K(x, Eq(η, θ)) ⥤ Eq(η ∘ -, θ ∘ -)` is essentially surjective. -/
instance : (homFunctor E x).EssSurj where
  mem_essImage y := by
    refine ⟨E.lift y.obj y.property, ⟨eqToIso ?_⟩⟩
    exact ObjectProperty.FullSubcategory.ext (E.lift_e y.obj y.property)

/-- The comparison functor `K(x, Eq(η, θ)) ⥤ Eq(η ∘ -, θ ∘ -)` is an equivalence. -/
instance : (homFunctor E x).IsEquivalence where

/-- The comparison equivalence `K(x, Eq(η, θ)) ≌ Eq(η ∘ -, θ ∘ -)`. -/
noncomputable def homEquiv : (x ⟶ E.pt) ≌ CategoryTheory.Equifier (postcompNat x η)
    (postcompNat x θ) :=
  (homFunctor E x).asEquivalence

end Equifier

end UlmerBialgebras
