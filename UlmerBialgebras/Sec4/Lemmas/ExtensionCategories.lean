module

public import UlmerBialgebras.Sec4.DefsExt

/-!
# Categories of extensions over products, inserters and equifiers

Proofs of Remark 4.5 and Lemma 4.6.

## Main results

* `UlmerBialgebras.LeftExt.toUnder`: transposition along an initial left extension `L₀ = (l, η)`, an
  isomorphism of categories `LE(d, k) ≅ l \ K(X, c)` over `K(X, c)`
  (`LeftExt.toUnder_obj_bijective`, with inverse on objects `LeftExt.ofUnder`). Conversely,
  `LeftExt.exists_isInitial_of_equivalence_under`.
* `UlmerBialgebras.Inserter.leftExtToIns_obj_bijective`: the comparison `LE(d, k) ⥤ Ins(f_*, g_*)`
  is bijective on objects. Its inverse `Inserter.leftExtOfIns` lifts `(l', η')` with its cell
  `γ : f_*(l', η') ⟶ g_*(l', η')` to `(lift l' γ, lift₂ η')`, adapting
  `Inserter.exists_lift` (`UlmerBialgebras/Sec4/Kan/KanInserter.lean`), where the cell came from
  an initial object.
* `UlmerBialgebras.Equifier.leftExtToEquif_obj_bijective`: the comparison `LE(d, k) ⥤ Eq(η_*, θ_*)`
  is bijective on objects, with inverse `Equifier.leftExtOfEquif`. Fullness and faithfulness come
  from `Equifier.push_full` and `Equifier.push_faithful`
  (`UlmerBialgebras/Sec4/Kan/KanEquifier.lean`).

Product decompositions (Lemma 4.6 (1)) are `Product.kanFunctorLeft`
(`UlmerBialgebras/Sec4/Kan/KanProduct.lean`).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Remark 4.5 and Lemma 4.6
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w u₁ v₁

namespace UlmerBialgebras

open CategoryTheory Limits

namespace LeftExt

/-- For the unique morphism `σ : L₀ ⟶ L`, the unit of `L` is `η₀ ≫ (k ◁ σ)`. -/
lemma unit_comp_whiskerLeft_to {Obj : Type u} [Bicategory.{w, v} Obj]
    {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L₀ : LeftExt k d}
    (h : IsInitial L₀) (L : LeftExt k d) : L₀.unit ≫ (k ◁ (LeftExt.homCell (h.to L))) = L.unit :=
  (LeftExt.w (h.to L))

end LeftExt

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- A transported identity, an isomorphism and its inverse, and a transported identity back
cancel after any preceding morphism. -/
private lemma comp_eqToHom_inv_hom {C : Type*} [Category C] {A B B' B'' : C}
    (f : A ⟶ B) (p : B = B') (i : B'' ≅ B') (q : B' = B) :
    ((f ≫ eqToHom p ≫ i.inv) ≫ i.hom) ≫ eqToHom q = f := by
  simp

namespace LeftExt

/-- The underlying 2-cell of an `eqToHom` between left extensions. -/
lemma homCell_eqToHom {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L L' : LeftExt k d} (h : L = L') :
    LeftExt.homCell (eqToHom h) = eqToHom (congrArg LeftExt.ext h) := by
  subst h; rfl
/-- The underlying 2-cell of a composite of morphisms of left extensions is the composite. -/
@[simp] lemma comp_val {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L₁ L₂ L₃ : LeftExt k d}
    (α : L₁ ⟶ L₂) (β : L₂ ⟶ L₃) : LeftExt.homCell (α ≫ β) = LeftExt.homCell α ≫ LeftExt.homCell β :=
        rfl

/-! ## Remark 4.5: the coslice form of `LE(d, k)` -/

section Coslice

variable {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c} {L₀ : LeftExt k d} (h : IsInitial L₀)

/-- Transposition along an initial left extension `L₀ = (l, η)`: `(l', η') ↦ (l', σ)`, where
`σ : L₀ ⟶ (l', η')` is the unique morphism. -/
@[simps]
noncomputable def toUnder : LeftExt k d ⥤ Under L₀.ext where
  obj L := Under.mk (LeftExt.homCell (h.to L))
  map {L L'} α :=
      Under.homMk (LeftExt.homCell α) (congr(LeftExt.homCell $(h.hom_ext (h.to L ≫ α) (h.to L'))))
  map_id _ := rfl
  map_comp _ _ := rfl

variable (L₀) in
/-- The inverse of transposition on objects: `(l', σ) ↦ (l', (σ k) • η)`. -/
def ofUnder (U : Under L₀.ext) : LeftExt k d := LeftExt.mk U.right (L₀.unit ≫ (k ◁ U.hom))

/-- `ofUnder` is a left inverse of transposition `toUnder` on objects. -/
lemma ofUnder_toUnder_obj (L : LeftExt k d) : ofUnder L₀ ((toUnder h).obj L) = L := by
  rw [ofUnder, toUnder_obj]
  simp only [Under.mk_right, Under.mk_hom]
  rw [unit_comp_whiskerLeft_to h L]
  rfl

/-- `ofUnder` is a right inverse of transposition `toUnder` on objects. -/
lemma toUnder_obj_ofUnder (U : Under L₀.ext) : (toUnder h).obj (ofUnder L₀ U) = U := by
  have hσ : (LeftExt.homCell (h.to (ofUnder L₀ U))) = U.hom :=
    congr(LeftExt.homCell $(h.hom_ext (h.to (ofUnder L₀ U)) (LeftExt.homMk U.hom rfl)))
  rw [toUnder_obj, hσ]
  rfl

/-- Remark 4.5 of [forsman2026syntactic] on objects: transposition `LE(d, k) ⥤ l \ K(X, c)` along an
initial `L₀ = (l, η)` is bijective on objects, with inverse `ofUnder`. -/
lemma toUnder_obj_bijective : Function.Bijective (toUnder h).obj :=
  Function.bijective_iff_has_inverse.mpr
    ⟨ofUnder L₀, ofUnder_toUnder_obj h, toUnder_obj_ofUnder h⟩

/-- Transposition `LE(d, k) ⥤ l \ K(X, c)` along an initial `L₀` is faithful. -/
instance : (toUnder h).Faithful where
  map_injective {_ _} _ _ H := by
    have H' := congr(CommaMorphism.right $(H))
    exact LeftExt.hom_ext H'

/-- Transposition `LE(d, k) ⥤ l \ K(X, c)` along an initial `L₀` is full. -/
instance : (toUnder h).Full where
  map_surjective {L L'} m := by
    have hw : (LeftExt.homCell (h.to L)) ≫ m.right = (LeftExt.homCell (h.to L')) := Under.w m
    refine ⟨LeftExt.homMk m.right ?_, rfl⟩
    let γ : L.ext ⟶ L'.ext := m.right
    have hw' : (LeftExt.homCell (h.to L)) ≫ γ = (LeftExt.homCell (h.to L')) := hw
    calc
      L.unit ≫ (k ◁ γ) = (L₀.unit ≫ (k ◁ (LeftExt.homCell (h.to L)))) ≫ (k ◁ γ) :=
        (unit_comp_whiskerLeft_to h L =≫ (k ◁ γ)).symm
      _ = L₀.unit ≫ ((k ◁ (LeftExt.homCell (h.to L))) ≫ (k ◁ γ)) := Category.assoc _ _ _
      _ = L₀.unit ≫ (k ◁ (LeftExt.homCell (h.to L'))) := by rw [← Bicategory.whiskerLeft_comp, hw']
      _ = L'.unit := unit_comp_whiskerLeft_to h L'

end Coslice

/-- A category of left extensions equivalent to a coslice category has an initial object. -/
lemma exists_isInitial_of_equivalence_under {I X c : Obj} {k : I ⟶ X} {d : I ⟶ c}
    {C : Type u₁} [Category.{v₁} C] (x : C) (e : LeftExt k d ≌ Under x) :
    ∃ L : LeftExt k d, Nonempty (IsInitial L) :=
  ⟨e.inverse.obj (Under.mk (𝟙 x)), ⟨Under.mkIdInitial.isInitialObj e.inverse⟩⟩

end LeftExt

/-! ## Lemma 4.6 (2): extensions into an inserter -/

namespace Inserter

variable {a b : Obj} {f g : a ⟶ b} (J : Inserter f g) {I X : Obj} (k : I ⟶ X)
  (d : I ⟶ J.pt)

/-- A 2-cell `ε : d ≫ u ⟶ k ≫ e`, transported along `hu : l ≫ u = e` to a 2-cell
`d ≫ u ⟶ (k ≫ l) ≫ u`. -/
def transUnit {l : X ⟶ J.pt} {e : X ⟶ a} (hu : l ≫ J.u = e) (ε : d ≫ J.u ⟶ k ≫ e) :
    d ≫ J.u ⟶ (k ≫ l) ≫ J.u :=
  ε ≫ k ◁ eqToHom hu.symm ≫ (α_ k l J.u).inv

/-- The 2-dimensional universal property of the inserter applies to `transUnit`: if `l` lifts `e`
through the 2-cell `η`, and `η` is a morphism of left extensions from the push of `(e, ε)` along
`f` to its twisted push along `g`, then `transUnit` is compatible with the structure 2-cells. -/
lemma transUnit_condition {l : X ⟶ J.pt} {e : X ⟶ a} (hu : l ≫ J.u = e)
    (ε : d ≫ J.u ⟶ k ≫ e) (η : e ≫ f ⟶ e ≫ g)
    (hφ : strCell J l = eqToHom (by rw [hu]) ≫ η ≫ eqToHom (by rw [hu]))
    (hw : ε ▷ f ≫ (α_ k e f).hom ≫ k ◁ η = strCell J d ≫ ε ▷ g ≫ (α_ k e g).hom) :
    J.phiAt d ≫ (transUnit J k d hu ε ▷ g) = (transUnit J k d hu ε ▷ f) ≫ J.phiAt (k ≫ l) := by
  subst hu
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hφ
  have hφ' : l ◁ J.φ = (α_ l J.u f).inv ≫ η ≫ (α_ l J.u g).hom := by
    rw [← hφ]
    simp [strCell, homCell, phiAt]
  calc J.phiAt d ≫ _ = (strCell J d ≫ ε ▷ g ≫ (α_ k (l ≫ J.u) g).hom) ≫
          (α_ k (l ≫ J.u) g).inv ≫ (α_ k l J.u).inv ▷ g := by
        simp only [transUnit, strCell, homCell, eqToHom_refl, Bicategory.whiskerLeft_id]
        bicategory
    _ = (ε ▷ f ≫ (α_ k (l ≫ J.u) f).hom ≫ k ◁ η) ≫
          (α_ k (l ≫ J.u) g).inv ≫ (α_ k l J.u).inv ▷ g := by rw [hw]
    _ = _ := by
        simp only [transUnit, phiAt, eqToHom_refl, Bicategory.whiskerLeft_id,
          Bicategory.comp_whiskerLeft, hφ']
        bicategory

variable {k d}

/-- The unit of an object `((l', ε'), η)` of `Ins(f_*, g_*)` is a morphism of left extensions
`f_*(l', ε') ⟶ g_*(l', ε')`, written out. -/
lemma unit_cell_w
    (x : Ins (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ J.u) f)
      (J.twistedPush k d)) :
    x.pt.unit ▷ f ≫ (α_ k x.pt.extension f).hom ≫ k ◁ LeftExt.homCell x.cell =
      strCell J d ≫ x.pt.unit ▷ g ≫ (α_ k x.pt.extension g).hom := by
  exact (Category.assoc _ _ _).symm.trans (LeftExt.w x.cell)

variable (k d)

/-- The unit of the inverse of `Inserter.leftExtToIns` on objects, the 2-cell induced by the
transported unit through the 2-dimensional universal property. -/
noncomputable def leftExtOfInsUnit
    (x : Ins (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ J.u) f)
      (J.twistedPush k d)) :
    d ⟶ k ≫ J.lift x.pt.extension (LeftExt.homCell x.cell) :=
  J.lift₂' (transUnit J k d (J.lift_u _ _) x.pt.unit)
    (transUnit_condition J k d _ _ _ (J.phiAt_lift _ _) (J.unit_cell_w x))

/-- The inverse of `Inserter.leftExtToIns` on objects: `((l', η'), γ) ↦ (lift l' γ, lift₂ η')`. -/
noncomputable def leftExtOfIns
    (x : Ins (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ J.u) f)
      (J.twistedPush k d)) :
    LeftExt k d :=
  LeftExt.mk (J.lift x.pt.extension (LeftExt.homCell x.cell)) (J.leftExtOfInsUnit k d x)

/-- `leftExtOfIns` is a right inverse of the comparison `LE(d, k) ⥤ Ins(f_*, g_*)` on objects. -/
lemma leftExtToIns_obj_leftExtOfIns
    (x : Ins (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ J.u) f)
      (J.twistedPush k d)) :
    (J.leftExtToIns k d).obj (J.leftExtOfIns k d x) = x := by
  have hu : J.lift x.pt.extension (LeftExt.homCell x.cell) ≫ J.u = x.pt.extension :=
    J.lift_u x.pt.extension (LeftExt.homCell x.cell)
  have hpt : (J.leftExtOfIns k d x).whisker J.u = x.pt := by
    have hν : J.leftExtOfInsUnit k d x ▷ J.u = transUnit J k d hu x.pt.unit := J.lift₂'_u _ _
    refine LeftExt.eq_of_ext_eq hu
      ((congrArg (fun t => (t ≫ (α_ k _ J.u).hom) ≫ eqToHom (by rw [hu])) hν).trans ?_)
    simp [transUnit, Bicategory.whiskerLeft_eqToHom]
  refine Ins.obj_ext hpt (LeftExt.hom_ext ?_)
  simp only [LeftExt.comp_val, LeftExt.homCell_eqToHom]
  exact J.phiAt_lift _ _

/-- A left extension `(l, ν)` whose 1-cell is that of `L` and whose 2-cell, whiskered by `u`, is
the transported one of `L` is `L`. -/
lemma mk_eq_of_whiskerRight_eq {L : LeftExt k d} {l : X ⟶ J.pt} (hl : l = L.ext)
    (ν : d ⟶ k ≫ l)
    (hν : ν ▷ J.u = (L.unit ▷ J.u ≫ (α_ k L.ext J.u).hom) ≫ k ◁ eqToHom (by rw [hl]) ≫
      (α_ k l J.u).inv) :
    LeftExt.mk l ν = L := by
  subst hl
  refine LeftExt.eq_of_ext_eq rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  refine J.lift₂_uniq _ _ (hν.trans ?_)
  simp

/-- `leftExtOfIns` is a left inverse of the comparison `LE(d, k) ⥤ Ins(f_*, g_*)` on objects. -/
lemma leftExtOfIns_leftExtToIns_obj (L : LeftExt k d) :
    J.leftExtOfIns k d ((J.leftExtToIns k d).obj L) = L :=
  J.mk_eq_of_whiskerRight_eq k d
    (J.lift_uniq L.ext _ _ rfl
      ((Category.id_comp (J.phiAt L.ext ≫ 𝟙 _)).trans (Category.comp_id _)).symm).symm _
    (J.lift₂'_u _ _)

/-- Lemma 4.6 (2) of [forsman2026syntactic] on objects: the comparison `LE(d, k) ⥤ Ins(f_*, g_*)` is
bijective on objects, with inverse `leftExtOfIns`. -/
lemma leftExtToIns_obj_bijective : Function.Bijective (J.leftExtToIns k d).obj :=
  Function.bijective_iff_has_inverse.mpr
    ⟨J.leftExtOfIns k d, J.leftExtOfIns_leftExtToIns_obj k d, J.leftExtToIns_obj_leftExtOfIns k d⟩

/-- The comparison `LE(d, k) ⥤ Ins(f_*, g_*)` is essentially surjective. -/
instance : (J.leftExtToIns k d).EssSurj where
  mem_essImage x := ⟨J.leftExtOfIns k d x, ⟨eqToIso (J.leftExtToIns_obj_leftExtOfIns k d x)⟩⟩

/-- The comparison `LE(d, k) ⥤ Ins(f_*, g_*)` followed by the forgetful functor is `u_*`, as in the
triangle of Lemma 4.6 (2) of [forsman2026syntactic]. -/
lemma leftExtToIns_comp_forget :
    J.leftExtToIns k d ⋙
      Ins.forget (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ J.u) f)
        (J.twistedPush k d) =
      Bicategory.LeftExtension.whiskering (f := k) (g := d) J.u :=
  rfl

/-- The comparison `LE(d, k) ⥤ Ins(f_*, g_*)` is faithful. -/
instance : (J.leftExtToIns k d).Faithful where
  map_injective {_ _} _ _ H :=
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) J.u).map_injective
      (congr(Ins.Hom.base $(H)))

/-- The comparison `LE(d, k) ⥤ Ins(f_*, g_*)` is full. -/
instance : (J.leftExtToIns k d).Full where
  map_surjective {L T} m := by
    let m' : L.ext ≫ J.u ⟶ T.ext ≫ J.u := (LeftExt.homCell m.base)
    have cond : J.phiAt L.ext ≫ (m' ▷ g) = (m' ▷ f) ≫ J.phiAt T.ext :=
      congr(LeftExt.homCell $(m.w))
    have hb : L.unit ▷ J.u ≫ (α_ k L.ext J.u).hom ≫ (k ◁ m') =
        T.unit ▷ J.u ≫ (α_ k T.ext J.u).hom :=
      (Category.assoc _ _ _).symm.trans (LeftExt.w m.base)
    refine ⟨LeftExt.homMk (J.lift₂' m' cond) ?_,
      Ins.hom_ext (LeftExt.hom_ext (J.lift₂'_u _ cond))⟩
    refine J.lift₂_uniq _ _ ?_
    rw [Bicategory.comp_whiskerRight, Bicategory.whisker_assoc, J.lift₂'_u, reassoc_of% hb]
    simp

/-- Lemma 4.6 (2) of [forsman2026syntactic]: the comparison `LE(d, k) ⥤ Ins(f_*, g_*)` is an
equivalence (it is moreover bijective on objects, `leftExtToIns_obj_bijective`). -/
instance : (J.leftExtToIns k d).IsEquivalence where

end Inserter


/-! ## Lemma 4.6 (3): extensions into an equifier -/

namespace Equifier

variable {a b : Obj} {f g : a ⟶ b} {η θ : f ⟶ g} (E : Equifier η θ) {I X : Obj}
  (k : I ⟶ X) (d : I ⟶ E.pt)

/-- The comparison 2-cell `k l' ⟹ (k (lift l')) e` of an extension `(l', η')` of `e d` with
`η l' = θ l'`. -/
noncomputable def compLiftCompE (y : Equif (E.pushNat₁ k d) (E.pushNat₂ k d)) :
    k ≫ y.obj.extension ⟶
      (k ≫ E.lift y.obj.extension (congr(LeftExt.homCell $(y.property)))) ≫ E.e :=
  k ◁ eqToHom (E.lift_e y.obj.extension (congr(LeftExt.homCell $(y.property)))).symm ≫
    (α_ _ _ _).inv

/-- The inverse of `Equifier.leftExtToEquif` on objects: an extension `(l', η')` of `e d` with
`η l' = θ l'` lifts to `(lift l', η)` with `e η = η'`. -/
noncomputable def leftExtOfEquif (y : Equif (E.pushNat₁ k d) (E.pushNat₂ k d)) : LeftExt k d :=
  LeftExt.mk (E.lift y.obj.extension (congr(LeftExt.homCell $(y.property))))
    (Classical.choose (E.full (y.obj.unit ≫ compLiftCompE E k d y)))

/-- `leftExtOfEquif` is a right inverse of the comparison `LE(d, k) ⥤ Eq(η_*, θ_*)` on objects. -/
lemma leftExtToEquif_obj_leftExtOfEquif (y : Equif (E.pushNat₁ k d) (E.pushNat₂ k d)) :
    (E.leftExtToEquif k d).obj (E.leftExtOfEquif k d y) = y := by
  have hspec := Classical.choose_spec (E.full (y.obj.unit ≫ compLiftCompE E k d y))
  have hobj : (E.leftExtOfEquif k d y).whisker E.e = y.obj := by
    refine LeftExt.eq_of_ext_eq (E.lift_e _ _) ?_
    have h1 : (E.leftExtOfEquif k d y).unit ▷ E.e = y.obj.unit ≫ compLiftCompE E k d y := hspec
    rw [LeftExt.unit, Bicategory.LeftExtension.whisker_unit, h1]
    simp only [compLiftCompE, Bicategory.whiskerLeft_eqToHom]
    exact comp_eqToHom_inv_hom _ _ _ _
  exact ObjectProperty.FullSubcategory.ext hobj

/-- Lemma 4.6 (3) of [forsman2026syntactic] on objects: the comparison `LE(d, k) ⥤ Eq(η_*, θ_*)` is
bijective on objects. -/
lemma leftExtToEquif_obj_bijective : Function.Bijective (E.leftExtToEquif k d).obj :=
  ⟨fun _ _ h => push_injective E k d (congr(ObjectProperty.FullSubcategory.obj $(h))),
    fun y => ⟨E.leftExtOfEquif k d y, E.leftExtToEquif_obj_leftExtOfEquif k d y⟩⟩

/-- The comparison `LE(d, k) ⥤ Eq(η_*, θ_*)` is faithful. -/
instance : (E.leftExtToEquif k d).Faithful where
  map_injective {_ _} _ _ H :=
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) E.e).map_injective
      ((Equif.forget _ _).congr_map H)

/-- The comparison `LE(d, k) ⥤ Eq(η_*, θ_*)` is full. -/
instance : (E.leftExtToEquif k d).Full where
  map_surjective {_ _} m := by
    obtain ⟨α, hα⟩ :=
      (Bicategory.LeftExtension.whiskering (f := k) (g := d) E.e).map_surjective m.hom
    exact ⟨α, InducedCategory.hom_ext hα⟩

end Equifier

end UlmerBialgebras
