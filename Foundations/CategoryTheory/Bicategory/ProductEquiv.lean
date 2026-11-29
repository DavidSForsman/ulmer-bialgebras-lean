module

public import Foundations.CategoryTheory.Bicategory.PIE
public import Mathlib.Basic.UnivLE
public import Mathlib.Logic.Small.Defs

/-!
# Reindexing strict products along equivalences

Reindexes a strict product `Product` in a strict 2-category along an equivalence of index types,
and derives `HasChosenProductsOfSize.{s}` from `HasChosenProductsOfSize.{t}` whenever
`UnivLE.{s, t}` (in particular, `s ≤ t`).

## Main results

* `UlmerBialgebras.Product.ofEquiv`: a strict product reindexed along an equivalence `ι ≃ κ`.
* `UlmerBialgebras.HasChosenProductsOfSize.ofUnivLE`: chosen products of size `t` yield chosen
  products of size `s` whenever `UnivLE.{s, t}`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definition 2.1
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w s t

namespace UlmerBialgebras

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

namespace Product

private lemma hom_comp_eqToHom_of_eq {κ : Type t} {d : κ → Obj} {x : Obj}
    (f : ∀ j, x ⟶ d j) {k j : κ} (hk : k = j) (hd : d k = d j) :
    f k ≫ eqToHom hd = f j := by
  subst hk
  exact Category.comp_id _

omit [Bicategory.Strict Obj] in
private lemma whiskerRight_eq {x y z : Obj} {f g : x ⟶ y} (β : f ⟶ g)
    {p q : y ⟶ z} (h : p = q) :
    β ▷ p = eqToHom (by rw [h]) ≫ (β ▷ q) ≫ eqToHom (by rw [h]) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transporting `P.π (e (e.symm j))` along `e.symm_apply_apply (e.symm j)` recovers `P.π j`. -/
lemma pi_equiv_eq {ι : Type s} {κ : Type t} {c : ι → Obj} (e : ι ≃ κ)
    (P : Product (fun j : κ => c (e.symm j))) (j : κ) :
    P.π (e (e.symm j)) ≫ eqToHom (by rw [e.symm_apply_apply]) = P.π j :=
  hom_comp_eqToHom_of_eq (d := fun k => c (e.symm k)) P.π (e.apply_symm_apply j)
    (by rw [e.symm_apply_apply])

/-- A strict product reindexed along an equivalence `ι ≃ κ` is a strict product of `c`. -/
@[implicit_reducible]
def ofEquiv {ι : Type s} {κ : Type t} {c : ι → Obj} (e : ι ≃ κ)
    (P : Product (fun j : κ => c (e.symm j))) : Product c where
  pt := P.pt
  π i := P.π (e i) ≫ eqToHom (by rw [e.symm_apply_apply])
  lift g := P.lift (fun j => g (e.symm j))
  lift_π g i := by
    rw [← Category.assoc, P.lift_π]
    exact hom_comp_eqToHom_of_eq g (e.symm_apply_apply i) (by rw [e.symm_apply_apply])
  lift_uniq h := by
    refine P.hom_ext fun j => ?_
    rw [P.lift_π]
    exact congr(h ≫ $(pi_equiv_eq e P j))
  lift₂ {x f g} α := P.lift₂ (fun j =>
    eqToHom (by rw [pi_equiv_eq e P j]) ≫ α (e.symm j) ≫
      eqToHom (by rw [pi_equiv_eq e P j]))
  lift₂_π {x f g} α i := by
    refine (fun {j : κ} (hj : e.symm j = i) => ?_) (e.symm_apply_apply i)
    subst hj
    rw [whiskerRight_eq _ (pi_equiv_eq e P j), P.lift₂_π]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  lift₂_uniq {x f g} β := by
    refine P.cell_ext fun j => ?_
    rw [P.lift₂_π]
    rw [show (fun i => β ▷ (P.π (e i) ≫ eqToHom (by rw [e.symm_apply_apply]))) (e.symm j) =
        β ▷ (P.π (e (e.symm j)) ≫ eqToHom (by rw [e.symm_apply_apply])) from rfl]
    rw [whiskerRight_eq β (pi_equiv_eq e P j)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id]

end Product

/-- Products of size `t` give products of size `s` whenever `UnivLE.{s, t}` (in particular,
`s ≤ t`). Not an instance: `t` cannot be inferred. -/
@[implicit_reducible]
noncomputable def HasChosenProductsOfSize.ofUnivLE [UnivLE.{s, t}]
    [HasChosenProductsOfSize.{t, u, v, w} Obj] :
    HasChosenProductsOfSize.{s, u, v, w} Obj :=
  ⟨fun {ι} c => Product.ofEquiv (equivShrink.{t} ι)
    (HasChosenProductsOfSize.prod (fun j : Shrink.{t} ι => c ((equivShrink.{t} ι).symm j)))⟩

end UlmerBialgebras
