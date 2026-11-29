module

public import UlmerBialgebras.Proofs.Sec3.Support.ModelEval
public import UlmerBialgebras.Models.Oplax

/-!
# Evaluation lemmas for oplax data in `CAT`

The oplax analogues of the `CAT` evaluation lemmas for `LaxData.strAt` and `LaxData.eta` in
`UlmerBialgebras/Proofs/Sec3/Support/ModelEval.lean`. The comparison 2-cell of oplax data at
`B(args)` evaluates to the structure 2-cell followed by `N(B)` applied to the argument components,
in the order opposite to the lax one.

## Main results

* `UlmerBialgebras.Paper.ModelEval.cat_oplax_strAt_app`,
  `UlmerBialgebras.Paper.ModelEval.cat_oplax_eta_var_app`,
  `UlmerBialgebras.Paper.ModelEval.cat_oplax_eta_app_app`: componentwise evaluation of
  `OplaxData.strAt` and `OplaxData.eta` in `CAT`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Section 3
-/

@[expose] public section

universe v u u₁ u₂ u₃ uᵥ

open CategoryTheory

namespace UlmerBialgebras.Paper.ModelEval

variable {Sg : TwoSig.{u₁, u₂, u₃}}

/-- In `CAT`, the oplax `F.strAt B g` evaluates at `p` to `(F.str B).toNatTrans.app` at
`fun i => (g i).toFunctor.obj p`. -/
lemma cat_oplax_strAt_app {M N : PreModel Sg Cat.{v, u}} (F : OplaxData M N) (B : Sg.Fun)
    {x : Cat.{v, u}} (g : ∀ i, x ⟶ M.obj (Sg.art B i)) (p : x) :
    (F.strAt B g).toNatTrans.app p =
      (F.str B).toNatTrans.app (fun i => (g i).toFunctor.obj p) := by
  rw [OplaxData.strAt_eq_eqToHom]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- In `CAT`, the oplax `(F.eta ρ (.var v)).toNatTrans.app p` is the identity. -/
lemma cat_oplax_eta_var_app {M N : PreModel Sg Cat.{v, u}} (F : OplaxData M N)
    {V : Type uᵥ} {vty : V → Sg.Cat} {x : Cat.{v, u}} (ρ : ∀ v, x ⟶ M.obj (vty v))
    (v : V) (p : x) :
    (F.eta ρ (Trm.var v)).toNatTrans.app p =
      𝟙 ((F.cell (vty v)).toFunctor.obj ((ρ v).toFunctor.obj p)) :=
  rfl

/-- In `CAT`, the oplax `(F.eta ρ (.app B args)).toNatTrans.app p` is
`(F.str B).toNatTrans.app` followed by `(N.fn B).toFunctor.map` applied to the argument
components. -/
lemma cat_oplax_eta_app_app {M N : PreModel Sg Cat.{v, u}} (F : OplaxData M N)
    {V : Type uᵥ} {vty : V → Sg.Cat} {x : Cat.{v, u}} (ρ : ∀ v, x ⟶ M.obj (vty v))
    (B : Sg.Fun) (args : ∀ i, Trm Sg.toFunSig vty (Sg.art B i)) (p : x) :
    (F.eta ρ (Trm.app B args)).toNatTrans.app p =
      (F.str B).toNatTrans.app (fun i => (M.interp ρ (args i)).toFunctor.obj p) ≫
        (N.fn B).toFunctor.map
          (X := fun i => ((M.interp ρ (args i)) ≫ F.cell (Sg.art B i)).toFunctor.obj p)
          (Y := fun i => (N.interp (fun v => ρ v ≫ F.cell (vty v)) (args i)).toFunctor.obj p)
          (fun i => (F.eta ρ (args i)).toNatTrans.app p) := by
  rw [OplaxData.eta_app, Cat.Hom.toNatTrans_comp, NatTrans.comp_app, cat_appCell_app]
  exact cat_oplax_strAt_app F B (fun i => M.interp ρ (args i)) p =≫ _

end UlmerBialgebras.Paper.ModelEval
