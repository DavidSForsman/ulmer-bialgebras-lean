module

public import UlmerBialgebras.Paper.Sec5DefsDoctrinal

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# The doctrinal definitions in a strict bicategory

`prodUnit`, `mateStr` and `LaxData.idData` (`UlmerBialgebras/Paper/Sec5DefsDoctrinal.lean`) are
defined in any bicategory, with associators and unitors. In a strict bicategory these are
identities, and the definitions take the form with `eqToHom`s that the proofs of
`UlmerBialgebras/Proofs/Sec5/Doctrinal.lean` use.

## Main results

* `prodUnit_eq_eqToHom`, `mateStr_eq_eqToHom`, `LaxData.idData_str_eq_eqToHom`: the strict forms.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 3.10, Proposition 3.11
-/

universe u v w

namespace UlmerBialgebras.Paper.Doctrinal

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]
  [HasChosenFinProducts.{u, v, w} Obj]
variable {Sg : TwoSig}

section Mate

variable {M N : PreModel Sg Obj} {Fc : ∀ c, N.obj c ⟶ M.obj c} {Gc : ∀ c, M.obj c ⟶ N.obj c}
  (A : ∀ c, Bicategory.Adjunction (Fc c) (Gc c))

/-- In a strict bicategory, `prodUnit` is the lift of the units between `eqToHom`s. -/
lemma prodUnit_eq_eqToHom (B : Sg.Fun) :
    prodUnit A B = (N.P B).lift₂ (fun i => eqToHom (Category.id_comp _) ≫
      eqToHom (Category.comp_id _).symm ≫ ((N.P B).π i ◁ (A (Sg.art B i)).unit) ≫
      eqToHom ((N.P B).lift_comp_lift_π (M.P B) (fun j => Fc (Sg.art B j))
        (fun j => Gc (Sg.art B j)) i).symm) := by
  simp [prodUnit, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    Product.liftCompLiftπIso_eq_eqToIso]

/-- In a strict bicategory, `mateStr` is the composite of the unit, `s` and the counit between
`eqToHom`s. -/
lemma mateStr_eq_eqToHom (B : Sg.Fun) (s : prodR Gc B ≫ N.fn B ⟶ M.fn B ≫ Gc (Sg.fcod B)) :
    mateStr A B s =
      eqToHom (Category.id_comp _).symm ≫ (prodUnit A B ▷ (N.fn B ≫ Fc (Sg.fcod B))) ≫
        eqToHom ((Category.assoc _ _ _).trans (_ ≫= (Category.assoc _ _ _).symm)) ≫
        (prodL Fc B ◁ (s ▷ Fc (Sg.fcod B))) ≫
        eqToHom (_ ≫= Category.assoc _ _ _) ≫
        (prodL Fc B ◁ (M.fn B ◁ (A (Sg.fcod B)).counit)) ≫
        eqToHom (_ ≫= Category.comp_id _) := by
  simp [mateStr, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    Bicategory.Strict.associator_eqToIso]

end Mate

/-- In a strict bicategory, the source and target of the structure 2-cells of the identity lax
data agree. -/
lemma LaxData.idData_str_src_eq (M : PreModel Sg Obj) (B : Sg.Fun) :
    (LaxData.idData M).prodCell B ≫ M.fn B = M.fn B ≫ (LaxData.idData M).cell (Sg.fcod B) :=
  ((M.P B).lift_π_comp_id =≫ M.fn B).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- In a strict bicategory, the structure 2-cells of the identity lax data are `eqToHom`s. -/
lemma LaxData.idData_str_eq_eqToHom (M : PreModel Sg Obj) (B : Sg.Fun) :
    (LaxData.idData M).str B = eqToHom (LaxData.idData_str_src_eq M B) := by
  simp [LaxData.idData, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, Product.liftMapIso_eqToIso]

end UlmerBialgebras.Paper.Doctrinal
