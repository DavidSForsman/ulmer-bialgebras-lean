module

public import UlmerBialgebras.Paper.Sec3Defs
public import UlmerBialgebras.Paper.Sec7Defs

/-!
# Relative left adjoints in a strict bicategory

`UlmerBialgebras.Paper.RelLeftAdj2` (Remark 3.2) is stated for any bicategory: its naturality in
the object `z` goes through the associators. In a strict bicategory the associators are the
identities `eqToHom (Category.assoc …)`, and the condition is the one the proofs of Remark 3.2 use.

## Main results

* `UlmerBialgebras.Paper.RelLeftAdj2.nat_z_iff_eqToHom`: in a strict bicategory, the naturality in
  `z` through the associators is the naturality in `z` through `eqToHom (Category.assoc …)`.
* `UlmerBialgebras.Paper.RelLeftAdj2.nat_z_eqToHom`: the second form, for a relative left adjoint.
* `UlmerBialgebras.Paper.RelLeftAdj2.ofEqToHom`: a relative left adjoint from the second form.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Remark 3.2
-/

@[expose] public section

universe w v u

namespace UlmerBialgebras.Paper.RelLeftAdj2

open CategoryTheory

open scoped CategoryTheory.Bicategory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]
  {c x : Obj} {f g : c ⟶ x} {r : c ⟶ c}

/-- In a strict bicategory, the naturality in `z` of a family of bijections, through the
associators, is its naturality in `z` through the identities `eqToHom (Category.assoc …)`. -/
lemma nat_z_iff_eqToHom (equiv : ∀ {z : Obj} (p q : z ⟶ c), (p ≫ r ⟶ q) ≃ (p ≫ f ⟶ q ≫ g)) :
    (∀ {z z' : Obj} (h : z' ⟶ z) {p q : z ⟶ c} (γ : p ≫ r ⟶ q),
      equiv (h ≫ p) (h ≫ q) ((α_ h p r).hom ≫ (h ◁ γ))
        = (α_ h p f).hom ≫ (h ◁ equiv p q γ) ≫ (α_ h q g).inv) ↔
    (∀ {z z' : Obj} (h : z' ⟶ z) {p q : z ⟶ c} (γ : p ≫ r ⟶ q),
      equiv (h ≫ p) (h ≫ q) (eqToHom (Category.assoc h p r) ≫ (h ◁ γ))
        = eqToHom (Category.assoc h p f) ≫ (h ◁ equiv p q γ) ≫
          eqToHom (Category.assoc h q g).symm) := by
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]

/-- The naturality in `z` of a relative left adjoint in a strict bicategory, through the
identities `eqToHom (Category.assoc …)`. -/
lemma nat_z_eqToHom (R : RelLeftAdj2 f g r) {z z' : Obj} (h : z' ⟶ z) {p q : z ⟶ c}
    (γ : p ≫ r ⟶ q) :
    R.equiv (h ≫ p) (h ≫ q) (eqToHom (Category.assoc h p r) ≫ (h ◁ γ))
      = eqToHom (Category.assoc h p f) ≫ (h ◁ R.equiv p q γ) ≫
        eqToHom (Category.assoc h q g).symm :=
  (nat_z_iff_eqToHom R.equiv).1 R.nat_z h γ

/-- A relative left adjoint in a strict bicategory, from its naturality in `z` through the
identities `eqToHom (Category.assoc …)`. -/
def ofEqToHom (equiv : ∀ {z : Obj} (p q : z ⟶ c), (p ≫ r ⟶ q) ≃ (p ≫ f ⟶ q ≫ g))
    (nat_left : ∀ {z : Obj} {p p' q : z ⟶ c} (σ : p' ⟶ p) (γ : p ≫ r ⟶ q),
      equiv p' q ((σ ▷ r) ≫ γ) = (σ ▷ f) ≫ equiv p q γ)
    (nat_right : ∀ {z : Obj} {p q q' : z ⟶ c} (γ : p ≫ r ⟶ q) (τ : q ⟶ q'),
      equiv p q' (γ ≫ τ) = equiv p q γ ≫ (τ ▷ g))
    (nat_z : ∀ {z z' : Obj} (h : z' ⟶ z) {p q : z ⟶ c} (γ : p ≫ r ⟶ q),
      equiv (h ≫ p) (h ≫ q) (eqToHom (Category.assoc h p r) ≫ (h ◁ γ))
        = eqToHom (Category.assoc h p f) ≫ (h ◁ equiv p q γ) ≫
          eqToHom (Category.assoc h q g).symm) :
    RelLeftAdj2 f g r where
  equiv := equiv
  nat_left := nat_left
  nat_right := nat_right
  nat_z := (nat_z_iff_eqToHom equiv).2 nat_z

end UlmerBialgebras.Paper.RelLeftAdj2
