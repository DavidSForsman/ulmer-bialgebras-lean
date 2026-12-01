module

public import Foundations.CategoryTheory.Enriched.VCatType

/-!
# Products in `CAT` from products in `V`-CAT

A family of categories indexed by `ι : Type s` has a strict product in `Cat.{max s w, max s u}`.
It is the `V = Type (max s w)` case of the products of `V`-CAT (`UlmerBialgebras.vCatProduct`): the
family is enriched canonically (`typeEnrichedOrdinaryCategory`), its product is taken in `V`-CAT,
and the enrichment is forgotten again. Forgetting is bijective on 1-cells (`VFunctor.ofFunctor`,
`VFunctor.toFunctor_injective`) and on 2-cells (`VNatTrans.ofNatTrans`), so the universal
property transports.

The apex is the category of families `∀ i, c i`, and the projections, lifts and 2-cell lifts are
`Pi.eval`, `Functor.pi'` and the componentwise transformations, all by definition.

## Main results

* `UlmerBialgebras.catProductOfVCat`: the product in `CAT` of a family indexed in universe `s`,
  from the product in `V`-CAT. `UlmerBialgebras.catProduct`
  (`UlmerBialgebras/Sec3/Models/CatPIE.lean`) is this product.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Remark 2.2,
  Example 2.3 (1), Appendix A
-/

@[expose] public section

universe w u s

open scoped CategoryTheory.Bicategory

namespace UlmerBialgebras

open CategoryTheory

-- A `def`: its enrichment `typeEnrichedOrdinaryCategory` is not an instance, so the carrier
-- must stay a bundled carrier for the instances `VCat.cat`, `VCat.enr` to find it.
/-- A category, canonically enriched in `Type w`, as an object of `V`-CAT. -/
def catToVCat (C : Cat.{w, u}) : VCat.{w, w + 1, u} (Type w) :=
  @VCat.of _ _ _ C _ (typeEnrichedOrdinaryCategory C)

/-- A functor out of a category, as a `Type w`-functor out of its canonical enrichment. -/
abbrev vFunctorOfCat {x : Cat.{w, u}} {B : VCat.{w, w + 1, u} (Type w)} (F : x ⥤ B) :
    catToVCat x ⟶ B :=
  letI := typeEnrichedOrdinaryCategory x
  VFunctor.ofFunctor F

/-- A natural transformation between functors out of a category, as a `Type w`-natural
transformation. -/
abbrev vNatTransOfCat {x : Cat.{w, u}} {B : VCat.{w, w + 1, u} (Type w)}
    {F G : catToVCat x ⟶ B} (α : F.toFunctor ⟶ G.toFunctor) : F ⟶ G :=
  letI := typeEnrichedOrdinaryCategory x
  VNatTrans.ofNatTrans α

/-- **Products in `CAT` from products in `V`-CAT** for `V = Type (max s w)`: enrich the family
canonically, take the product of `V`-categories, and forget the enrichment. -/
noncomputable def catProductOfVCat {ι : Type s} (c : ι → Cat.{max s w, max s u}) : Product c :=
  let P := vCatProduct.{w, max s w + 1, u, s} (fun i => catToVCat (c i))
  { pt := Cat.of P.pt
    π i := (P.π i).toFunctor.toCatHom
    lift {x} g :=
      (P.lift (x := catToVCat x) fun i => vFunctorOfCat (g i).toFunctor).toFunctor.toCatHom
    lift_π {x} g i := Cat.Hom.ext (congr(($(
        P.lift_π (x := catToVCat x) (fun i => vFunctorOfCat (g i).toFunctor) i)).toFunctor))
    lift_uniq {x} h := by
      have key : (fun i => vFunctorOfCat (h ≫ (P.π i).toFunctor.toCatHom).toFunctor) =
          fun i => vFunctorOfCat h.toFunctor ≫ P.π i :=
        funext fun i => VFunctor.toFunctor_injective rfl
      exact Cat.Hom.ext (congr((P.lift (x := catToVCat x) $key).toFunctor).trans
        (congr(($(P.lift_uniq (vFunctorOfCat h.toFunctor))).toFunctor)))
    lift₂ {x f g} α :=
      (P.lift₂ (x := catToVCat x) (f := vFunctorOfCat f.toFunctor)
        (g := vFunctorOfCat g.toFunctor)
        fun i => vNatTransOfCat (α i).toNatTrans).toNatTrans.toCatHom₂
    lift₂_π {x f g} α i := Cat.Hom₂.ext (congr(($(
        P.lift₂_π (x := catToVCat x) (f := vFunctorOfCat f.toFunctor)
        (g := vFunctorOfCat g.toFunctor) (fun i => vNatTransOfCat (α i).toNatTrans) i)).toNatTrans))
    lift₂_uniq {x f g} β := by
      have key : (fun i => vNatTransOfCat (F := vFunctorOfCat f.toFunctor ≫ P.π i)
            (G := vFunctorOfCat g.toFunctor ≫ P.π i)
            (β ▷ (P.π i).toFunctor.toCatHom).toNatTrans) =
          fun i => (vNatTransOfCat (F := vFunctorOfCat f.toFunctor)
            (G := vFunctorOfCat g.toFunctor) β.toNatTrans) ▷ P.π i :=
        funext fun i => VNatTrans.ext rfl
      have h := congr(P.lift₂ $key).trans (P.lift₂_uniq _)
      exact Cat.Hom₂.ext congr(($h).toNatTrans) }

/-- **Inserters in `CAT` from inserters in `V`-CAT** for `V = Type w`: enrich the two categories
canonically, take the inserter of `V`-categories, and forget the enrichment. Its underlying
category is the ordinary inserter `Ins F G` (`VIns` is an `abbrev`). -/
noncomputable def catInserterOfVCat {a b : Cat.{w, max u w}} (F G : a ⟶ b) : Inserter F G :=
  let I := vCatInserter (vFunctorOfCat (B := catToVCat b) F.toFunctor)
    (vFunctorOfCat (B := catToVCat b) G.toFunctor)
  Inserter.StrictData.toInserter
  { pt := Cat.of I.pt
    u := I.u.toFunctor.toCatHom
    φ := (I.φ).toNatTrans.toCatHom₂
    lift {x} h α := (I.lift (x := catToVCat x) (vFunctorOfCat h.toFunctor)
      (vNatTransOfCat α.toNatTrans)).toFunctor.toCatHom
    lift_u {x} h α := Cat.Hom.ext (congr(($(
        I.lift_u (x := catToVCat x) (vFunctorOfCat h.toFunctor)
          (vNatTransOfCat α.toNatTrans))).toFunctor))
    lift_φ h α := by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext X
      simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    lift_uniq {x} k h α hu hφ := by
      subst hu
      have hcell : ∀ X, I.φ.app (k.toFunctor.obj X) = α.toNatTrans.app X := by
        intro X
        have hX := NatTrans.congr_app (Cat.Hom₂.ext_iff.mp hφ) X
        simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app] at hX
        exact hX.trans ((Category.id_comp _).trans (Category.comp_id _))
      have hu' : vFunctorOfCat k.toFunctor ≫ I.u = vFunctorOfCat (k ≫ _).toFunctor :=
        VFunctor.toFunctor_injective rfl
      have hφ' : vFunctorOfCat k.toFunctor ◁ I.φ = eqToHom (by rw [← Category.assoc, hu']) ≫
          vNatTransOfCat α.toNatTrans ≫ eqToHom (by rw [← Category.assoc, hu']) := by
        refine VNatTrans.ext (funext fun X => ?_)
        simp only [VNatTrans.eqToHom_app, vCat_vcomp_app]
        exact (hcell X).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact Cat.Hom.ext (congr(($(I.lift_uniq_eqToHom (x := catToVCat x) _ _ _ hu' hφ')).toFunctor))
    lift₂ {x k₁ k₂} α H :=
      (I.lift₂EqToHom (x := catToVCat x) (k₁ := vFunctorOfCat k₁.toFunctor)
        (k₂ := vFunctorOfCat k₂.toFunctor) (vNatTransOfCat α.toNatTrans) (by
          refine VNatTrans.ext (funext fun X => ?_)
          have hX := NatTrans.congr_app (Cat.Hom₂.ext_iff.mp H) X
          simp only [VNatTrans.eqToHom_app, vCat_vcomp_app]
          exact hX)).toNatTrans.toCatHom₂
    lift₂_u _ _ := rfl
    lift₂_uniq {x k₁ k₂} β γ hβγ := Cat.Hom₂.ext (congr(($(
        I.lift₂_uniq (x := catToVCat x) (k₁ := vFunctorOfCat k₁.toFunctor)
        (k₂ := vFunctorOfCat k₂.toFunctor) (vNatTransOfCat β.toNatTrans)
        (vNatTransOfCat γ.toNatTrans)
        (VNatTrans.ext (funext fun X =>
          NatTrans.congr_app (Cat.Hom₂.ext_iff.mp hβγ) X)))).toNatTrans)) }


/-- **Equifiers in `CAT` from equifiers in `V`-CAT** for `V = Type w`: enrich the two categories
canonically, take the equifier of `V`-categories, and forget the enrichment. Its underlying
category is the full subcategory `Equif η θ`. -/
def catEquifierOfVCat {a b : Cat.{w, max u w}} {F G : a ⟶ b} (η θ : F ⟶ G) : Equifier η θ :=
  let E := vCatEquifier (a := catToVCat a) (b := catToVCat b)
    (f := vFunctorOfCat F.toFunctor) (g := vFunctorOfCat G.toFunctor)
    (vNatTransOfCat η.toNatTrans) (vNatTransOfCat θ.toNatTrans)
  { pt := Cat.of E.pt
    e := E.e.toFunctor.toCatHom
    cond := Cat.Hom₂.ext (congr(($(E.cond)).toNatTrans))
    lift {x} h H := (E.lift (x := catToVCat x) (vFunctorOfCat h.toFunctor)
      (VNatTrans.ext (funext fun X =>
        NatTrans.congr_app (Cat.Hom₂.ext_iff.mp H) X))).toFunctor.toCatHom
    lift_e {x} h H := Cat.Hom.ext (congr(($(E.lift_e (x := catToVCat x) (vFunctorOfCat h.toFunctor)
        (VNatTrans.ext (funext fun X => NatTrans.congr_app (Cat.Hom₂.ext_iff.mp H) X)))).toFunctor))
    lift_uniq {x} k h H hk := Cat.Hom.ext (congr(($(
        E.lift_uniq (x := catToVCat x) (vFunctorOfCat k.toFunctor) (vFunctorOfCat h.toFunctor)
        (VNatTrans.ext (funext fun X => NatTrans.congr_app (Cat.Hom₂.ext_iff.mp H) X))
        (VFunctor.toFunctor_injective (Cat.Hom.ext_iff.mp hk)))).toFunctor))
    full {x k₁ k₂} β := by
      obtain ⟨α, hα⟩ := E.full (x := catToVCat x) (k₁ := vFunctorOfCat k₁.toFunctor)
        (k₂ := vFunctorOfCat k₂.toFunctor) (vNatTransOfCat β.toNatTrans)
      exact ⟨α.toNatTrans.toCatHom₂, Cat.Hom₂.ext (congr(($(hα)).toNatTrans))⟩
    faithful {x k₁ k₂} α β h := Cat.Hom₂.ext (congr(($(
        E.faithful (x := catToVCat x) (k₁ := vFunctorOfCat k₁.toFunctor)
        (k₂ := vFunctorOfCat k₂.toFunctor) (vNatTransOfCat α.toNatTrans)
        (vNatTransOfCat β.toNatTrans)
        (VNatTrans.ext (funext fun X =>
          NatTrans.congr_app (Cat.Hom₂.ext_iff.mp h) X)))).toNatTrans)) }


end UlmerBialgebras
