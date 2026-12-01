module

public import UlmerBialgebras.Sec7.Density.AAdjoint

/-!
# Representable adjunctions induced by an adjunction in `K`

`AAdjoint.lean` shows that a compatible family of right adjoints for the representables of a
1-cell `f`, together with density of `A`, produces a right adjoint for `f` in the 2-category
`K`.  This file records the first step of the converse:

* `CategoryTheory.Bicategory.Adjunction.postcompAdj` — an adjunction `f ⊣ g` in `K` induces, for
  every object `x`, an adjunction `K(x, f) ⊣ K(x, g)` between the hom-categories.

That the induced family is a `UlmerBialgebras.ARightAdjointFamily`, and the resulting
characterisation of right adjoints in `K` for a dense class `A`, are not formalized in this file.

## Main results

* `CategoryTheory.Bicategory.Adjunction.postcompAdj`: an adjunction `f ⊣ g` in `K` induces, for
  every object `x`, an adjunction `K(x, f) ⊣ K(x, g)` of post-composition functors.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 7.1 and Theorem 7.4
* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal
  categories in particular*][hofstraInnerAutoequivalencesGeneral2024], Definition 6.2
* [R. Street, *Fibrations in bicategories*][Street1980FibrationsBicategories], (1.9)
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj]

section Adjunction

variable {c d : Obj} {f : c ⟶ d} {g : d ⟶ c} (Adj : Bicategory.Adjunction f g)

/-- Naturality of the unit `k ↦ k ◁ η` of the adjunction induced on the hom-categories out of
`x` (`postcompUnit`), through the right unitor and the associator. -/
theorem _root_.CategoryTheory.Bicategory.Adjunction.postcompUnit_naturality
    (x : Obj) {k k' : x ⟶ c} (α : k ⟶ k') :
    α ≫ ((ρ_ k').inv ≫ (k' ◁ Adj.unit) ≫ (α_ k' f g).inv) =
      ((ρ_ k).inv ≫ (k ◁ Adj.unit) ≫ (α_ k f g).inv) ≫ (α ▷ f) ▷ g := by
  rw [Bicategory.rightUnitor_inv_naturality_assoc, ← Bicategory.whisker_exchange_assoc,
    Bicategory.associator_inv_naturality_left, Category.assoc, Category.assoc]

/-- The unit of the adjunction induced on the hom-categories out of `x`. -/
@[simps]
def _root_.CategoryTheory.Bicategory.Adjunction.postcompUnit
    (x : Obj) : 𝟭 (x ⟶ c) ⟶ postcomp x f ⋙ postcomp x g where
  app k := (ρ_ k).inv ≫ (k ◁ Adj.unit) ≫ (α_ k f g).inv
  -- `id` gives the proof the field's own statement as its type, so the fingerprints, which
  -- erase proofs but keep their types, are those of the inline proof it replaces
  naturality _ _ α := id (Adj.postcompUnit_naturality x α)

/-- Naturality of the counit `k ↦ k ◁ ε` of the adjunction induced on the hom-categories out
of `x` (`postcompCounit`), through the associator and the right unitor. -/
theorem _root_.CategoryTheory.Bicategory.Adjunction.postcompCounit_naturality
    (x : Obj) {k k' : x ⟶ d} (α : k ⟶ k') :
    (α ▷ g) ▷ f ≫ ((α_ k' g f).hom ≫ (k' ◁ Adj.counit) ≫ (ρ_ k').hom) =
      ((α_ k g f).hom ≫ (k ◁ Adj.counit) ≫ (ρ_ k).hom) ≫ α := by
  rw [Bicategory.associator_naturality_left_assoc, ← Bicategory.whisker_exchange_assoc,
    Bicategory.rightUnitor_naturality, Category.assoc, Category.assoc]

/-- The counit of the adjunction induced on the hom-categories out of `x`. -/
@[simps]
def _root_.CategoryTheory.Bicategory.Adjunction.postcompCounit
    (x : Obj) : postcomp x g ⋙ postcomp x f ⟶ 𝟭 (x ⟶ d) where
  app k := (α_ k g f).hom ≫ (k ◁ Adj.counit) ≫ (ρ_ k).hom
  naturality _ _ α := id (Adj.postcompCounit_naturality x α)

/-- The left triangle identity of the adjunction `K(x, f) ⊣ K(x, g)` induced by `f ⊣ g`
(`postcompAdj`): for `k : x ⟶ c`, whiskering the unit at `k` by `f` and then applying the
counit at `k ≫ f` is the identity of `k ≫ f`. -/
theorem _root_.CategoryTheory.Bicategory.Adjunction.postcompAdj_left_triangle
    (x : Obj) (k : x ⟶ c) :
    (postcomp x f).map ((Adj.postcompUnit x).app k) ≫
        (Adj.postcompCounit x).app ((postcomp x f).obj k) = 𝟙 ((postcomp x f).obj k) := by
  simp only [Bicategory.Adjunction.postcompUnit_app, Bicategory.Adjunction.postcompCounit_app,
    postcomp_map, postcomp_obj, Functor.comp_obj, Functor.id_obj]
  calc _ = 𝟙 _ ⊗≫ k ◁ Bicategory.leftZigzag Adj.unit Adj.counit ⊗≫ 𝟙 _ := by
          simp only [Bicategory.leftZigzag]
          bicategory
    _ = _ := by
          rw [Adj.left_triangle]
          bicategory

/-- The right triangle identity of the adjunction `K(x, f) ⊣ K(x, g)` induced by `f ⊣ g`
(`postcompAdj`): for `k : x ⟶ d`, the unit at `k ≫ g` followed by the counit at `k` whiskered
by `g` is the identity of `k ≫ g`. -/
theorem _root_.CategoryTheory.Bicategory.Adjunction.postcompAdj_right_triangle
    (x : Obj) (k : x ⟶ d) :
    (Adj.postcompUnit x).app ((postcomp x g).obj k) ≫
        (postcomp x g).map ((Adj.postcompCounit x).app k) = 𝟙 ((postcomp x g).obj k) := by
  simp only [Bicategory.Adjunction.postcompUnit_app, Bicategory.Adjunction.postcompCounit_app,
    postcomp_map, postcomp_obj, Functor.comp_obj, Functor.id_obj]
  calc _ = 𝟙 _ ⊗≫ k ◁ Bicategory.rightZigzag Adj.unit Adj.counit ⊗≫ 𝟙 _ := by
          simp only [Bicategory.rightZigzag]
          bicategory
    _ = _ := by
          rw [Adj.right_triangle]
          bicategory

/-- **A 2-adjunction is detected representably**: an adjunction `f ⊣ g` in a bicategory
induces an adjunction `K(x, f) ⊣ K(x, g)` between the hom-categories out of any
object `x`. -/
def _root_.CategoryTheory.Bicategory.Adjunction.postcompAdj
    (x : Obj) : postcomp x f ⊣ postcomp x g where
  unit := Adj.postcompUnit x
  counit := Adj.postcompCounit x
  left_triangle_components k := id (Adj.postcompAdj_left_triangle x k)
  right_triangle_components k := id (Adj.postcompAdj_right_triangle x k)

section Strict

variable [Bicategory.Strict Obj]

/-- In a strict bicategory, the unit of `postcompAdj` at `k` is `k ◁ η` between the identities
`Category.comp_id` and `Category.assoc`. -/
lemma _root_.CategoryTheory.Bicategory.Adjunction.postcompUnit_app_eqToHom (x : Obj)
    (k : x ⟶ c) :
    (Adj.postcompUnit x).app k =
      eqToHom (Category.comp_id k).symm ≫ (k ◁ Adj.unit) ≫ eqToHom (Category.assoc k f g).symm := by
  simp [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]

/-- In a strict bicategory, the counit of `postcompAdj` at `k` is `k ◁ ε` between the identities
`Category.assoc` and `Category.comp_id`. -/
lemma _root_.CategoryTheory.Bicategory.Adjunction.postcompCounit_app_eqToHom (x : Obj)
    (k : x ⟶ d) :
    (Adj.postcompCounit x).app k =
      eqToHom (Category.assoc k g f) ≫ (k ◁ Adj.counit) ≫ eqToHom (Category.comp_id k) := by
  simp [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]

end Strict

section Rel

variable [Bicategory.Strict Obj]

variable {c x : Obj} {l : x ⟶ c} {g : c ⟶ x} (A : Bicategory.Adjunction l g) (f : c ⟶ x)

/-- The bijection `(p (f l) ⟶ q) ≃ (p f ⟶ q g)` on 2-cells induced by an adjunction `l ⊣ g`, for
1-cells `p, q : z ⟶ c` and `f : c ⟶ x`: it exhibits `f l` as an `f`-relative left adjoint of `g`
(the first case of Remark 3.2 of [forsman2026syntactic]). -/
def _root_.CategoryTheory.Bicategory.Adjunction.relEquiv
    {z : Obj} (p q : z ⟶ c) : (p ≫ (f ≫ l) ⟶ q) ≃ (p ≫ f ⟶ q ≫ g) where
  toFun γ := (A.postcompAdj z).homEquiv (p ≫ f) q (eqToHom (Category.assoc p f l) ≫ γ)
  invFun δ := eqToHom (Category.assoc p f l).symm ≫
    ((A.postcompAdj z).homEquiv (p ≫ f) q).symm δ
  left_inv γ := by simp
  right_inv δ := by
    show _ = δ
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact Equiv.apply_symm_apply _ _

/-- `Bicategory.Adjunction.relEquiv` is natural in the first variable. -/
lemma _root_.CategoryTheory.Bicategory.Adjunction.relEquiv_nat_left
    {z : Obj} {p p' q : z ⟶ c} (σ : p' ⟶ p) (γ : p ≫ (f ≫ l) ⟶ q) :
    A.relEquiv f p' q ((σ ▷ (f ≫ l)) ≫ γ) = (σ ▷ f) ≫ A.relEquiv f p q γ := by
  dsimp only [Bicategory.Adjunction.relEquiv, Equiv.coe_fn_mk]
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Bicategory.Strict.whiskerRight_comp σ f l]
  simp

/-- `Bicategory.Adjunction.relEquiv` is natural in the second variable. -/
lemma _root_.CategoryTheory.Bicategory.Adjunction.relEquiv_nat_right
    {z : Obj} {p q q' : z ⟶ c} (γ : p ≫ (f ≫ l) ⟶ q) (τ : q ⟶ q') :
    A.relEquiv f p q' (γ ≫ τ) = A.relEquiv f p q γ ≫ (τ ▷ g) := by
  dsimp only [Bicategory.Adjunction.relEquiv, Equiv.coe_fn_mk]
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right]
  rfl

/-- `Bicategory.Adjunction.relEquiv` is natural in the object `z`. -/
lemma _root_.CategoryTheory.Bicategory.Adjunction.relEquiv_nat_z
    {z z' : Obj} (h : z' ⟶ z) {p q : z ⟶ c} (γ : p ≫ (f ≫ l) ⟶ q) :
    A.relEquiv f (h ≫ p) (h ≫ q) (eqToHom (Category.assoc h p (f ≫ l)) ≫ (h ◁ γ)) =
      eqToHom (Category.assoc h p f) ≫ (h ◁ A.relEquiv f p q γ) ≫
        eqToHom (Category.assoc h q g).symm := by
  dsimp only [Bicategory.Adjunction.relEquiv, Equiv.coe_fn_mk]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  dsimp only [Bicategory.Adjunction.postcompAdj]
  simp only [Bicategory.Adjunction.postcompUnit_app, postcomp_map, postcomp_obj, Functor.comp_obj,
    Functor.id_obj, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom,
    Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans_assoc]
  rw [Bicategory.whiskerLeft_congr' (Category.assoc h p f) A.unit,
    Bicategory.Strict.comp_whiskerLeft h (p ≫ f) A.unit,
    Bicategory.Strict.whisker_assoc' h γ g]
  simp

/-- `Bicategory.Adjunction.relEquiv` is natural in the object `z`, through the associators (which
are identities here, the bicategory being strict). -/
lemma _root_.CategoryTheory.Bicategory.Adjunction.relEquiv_nat_z_associator
    {z z' : Obj} (h : z' ⟶ z) {p q : z ⟶ c}
    (γ : p ≫ (f ≫ l) ⟶ q) :
    A.relEquiv f (h ≫ p) (h ≫ q) ((α_ h p (f ≫ l)).hom ≫ (h ◁ γ)) =
      (α_ h p f).hom ≫ (h ◁ A.relEquiv f p q γ) ≫ (α_ h q g).inv := by
  simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] using
    A.relEquiv_nat_z f h γ

end Rel

end Adjunction

namespace ARightAdjointFamily

variable {c d : Obj} {f : c ⟶ d} {g : d ⟶ c}

end ARightAdjointFamily

end UlmerBialgebras
