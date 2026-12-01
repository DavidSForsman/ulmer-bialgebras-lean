module

public import UlmerBialgebras.Implicit.SMonMorphisms

/-!
# Transformations of `Σ_SMon`-model morphisms are monoidal natural transformations

`UlmerBialgebras.Paper.Loc.smonLaxEquiv` identifies the lax morphisms of `Σ_SMon`-models between
symmetric monoidal categories with the lax braided functors. This file identifies the 2-cells: the
transformations (`UlmerBialgebras.LaxTwoCell`, the 2-cells of Definition 3.10) between
`smonLaxEquiv F` and `smonLaxEquiv G` are the monoidal natural transformations `F ⟶ G`, that is
the morphisms of `LaxBraidedFunctor C D`. At a point, the compatibility of a transformation with
the structure 2-cell of `⊗` is `μ_F X Y ≫ α (X ⊗ Y) = (α X ⊗ₘ α Y) ≫ μ_G X Y`, and with that
of `I` it is `ε_F ≫ α 𝟙 = ε_G`: the two fields of `NatTrans.IsMonoidal`.

Dually, the transformations (`UlmerBialgebras.OplaxTwoCell`) between `smonOplaxEquiv F` and
`smonOplaxEquiv G` are the oplax monoidal natural transformations `F ⟶ G`
(`CategoryTheory.NatTrans.IsOplaxMonoidal`), the morphisms of `OplaxBraidedFunctor C D`: the
compatibility with `⊗` is `δ_F X Y ≫ (α X ⊗ₘ α Y) = α (X ⊗ Y) ≫ δ_G X Y`, and with `I` it is
`α 𝟙 ≫ η_G = η_F`.

`UlmerBialgebras/Sec3/Models` has no identity or vertical composite of `LaxTwoCell`s or
`OplaxTwoCell`s, so the compatibility with identities and composition is stated on components.

## Main results

* `UlmerBialgebras.Paper.Loc.smonLaxCellEquiv`: `(F ⟶ G) ≃ LaxTwoCell (smonLaxEquiv F).toLaxData
  (smonLaxEquiv G).toLaxData`, with component `α.hom.hom`.
* `UlmerBialgebras.Paper.Loc.smonLaxCellEquiv_id`,
  `UlmerBialgebras.Paper.Loc.smonLaxCellEquiv_comp`: it sends identities to identities and
  composites to vertical composites, on components.
* `UlmerBialgebras.Paper.Loc.smonOplaxCellEquiv`: `(F ⟶ G) ≃ OplaxTwoCell
  (smonOplaxEquiv F).toOplaxData (smonOplaxEquiv G).toOplaxData`, with component `α.hom`.
* `UlmerBialgebras.Paper.Loc.smonOplaxCellEquiv_id`,
  `UlmerBialgebras.Paper.Loc.smonOplaxCellEquiv_comp`: the same compatibilities for it.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 3.10, Example 3.12, Examples 3.19
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory MonoidalCategory

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The 2-cell induced by a family of 2-cells on the product of an arity of `Σ_SMon`, at a point,
is the family of their components. -/
lemma smon_prodApp_app {Hc H'c : ∀ c : Unit, (smonModel C).obj c ⟶ (smonModel D).obj c}
    (app : ∀ c, Hc c ⟶ H'c c) (B : SigEx.MonFun) (q : ((smonModel C).P B).pt) (i) :
    (prodApp (M := (smonModel C).toPreModel) (N := (smonModel D).toPreModel) app B).toNatTrans.app
      q i = (app ()).toNatTrans.app (q i) := by
  simp only [cat_finProd_lift_obj, Cat.Hom.comp_toFunctor, Functor.comp_obj, cat_finProd_π_obj,
    prodApp, cat_finProd_lift₂_app, Cat.Hom.toNatTrans_comp, Cat.Hom₂.eqToHom_toNatTrans,
    Cat.whiskerLeft_toNatTrans, NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app,
    eqToHom_naturality, eqToHom_refl, Category.id_comp]
  exact Category.id_comp _

/-- The functor of `⊗` applied to the 2-cell induced by a natural transformation `τ`, at a point,
is `τ.app (q 0) ⊗ₘ τ.app (q 1)`. -/
lemma smon_tens_map_prodApp {Φ Ψ : C ⥤ D} (τ : Φ ⟶ Ψ) (q : ((smonModel C).P .tens).pt) :
    ((smonModel D).fn .tens).toFunctor.map ((prodApp (M := (smonModel C).toPreModel)
      (N := (smonModel D).toPreModel) (Hc := fun _ => Φ.toCatHom) (H'c := fun _ => Ψ.toCatHom)
      (fun _ => τ.toCatHom₂) SigEx.MonFun.tens).toNatTrans.app q) =
      τ.app (q 0) ⊗ₘ τ.app (q 1) :=
  congrArg₂ (· ⊗ₘ ·) (smon_prodApp_app _ _ q 0) (smon_prodApp_app _ _ q 1)

section Compat

variable (L L' : LaxData (smonModel C).toPreModel (smonModel D).toPreModel)
  (app : ∀ c, L.cell c ⟶ L'.cell c)

/-- The component of a family of 2-cells between lax data of `Σ_SMon`-models, as a natural
transformation of the underlying functors. -/
abbrev smonCellNat : laxFun L ⟶ laxFun L' := (app ()).toNatTrans

/-- The left side of the compatibility with the structure 2-cells of `⊗`, at a point. -/
lemma smon_tens_lhs_app (q : ((smonModel C).P .tens).pt) :
    (Bicategory.whiskerRight (prodApp app .tens) ((smonModel D).fn .tens) ≫
        L'.str .tens).toNatTrans.app q =
      ((smonCellNat L L' app).app (q 0) ⊗ₘ (smonCellNat L L' app).app (q 1)) ≫
        laxMu L' (q 0) (q 1) := by
  have e1 := str_tens_app L' q
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerRight_app]
  rw [e1]
  exact smon_tens_map_prodApp (smonCellNat L L' app) q =≫ _

/-- The right side of the compatibility with the structure 2-cells of `⊗`, at a point. -/
lemma smon_tens_rhs_app (q : ((smonModel C).P .tens).pt) :
    (L.str .tens ≫ Bicategory.whiskerLeft ((smonModel C).fn .tens)
        (app (SigEx.smonSig.fcod .tens))).toNatTrans.app q =
      laxMu L (q 0) (q 1) ≫ (smonCellNat L L' app).app (q 0 ⊗ q 1) := by
  have e1 := str_tens_app L q
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app]
  rw [e1]
  rfl

/-- The compatibility of a family of 2-cells with the structure 2-cells of `⊗` is the tensor
condition of a monoidal natural transformation. -/
lemma smon_str_compat_tens_iff :
    Bicategory.whiskerRight (prodApp app .tens) ((smonModel D).fn .tens) ≫ L'.str .tens =
        L.str .tens ≫
          Bicategory.whiskerLeft ((smonModel C).fn .tens) (app (SigEx.smonSig.fcod .tens)) ↔
      ∀ X Y : C, laxMu L X Y ≫ (smonCellNat L L' app).app (X ⊗ Y) =
        ((smonCellNat L L' app).app X ⊗ₘ (smonCellNat L L' app).app Y) ≫ laxMu L' X Y := by
  constructor
  · intro h X Y
    have hq := smon_tens_lhs_app L L' app ![X, Y]
    rw [h] at hq
    exact (smon_tens_rhs_app L L' app ![X, Y]).symm.trans hq
  · intro h
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun q => ?_))
    exact (smon_tens_lhs_app L L' app q).trans
      ((h (q 0) (q 1)).symm.trans (smon_tens_rhs_app L L' app q).symm)

/-- The compatibility of a family of 2-cells with the structure 2-cells of `I` is the unit
condition of a monoidal natural transformation. -/
lemma smon_str_compat_unit_iff :
    Bicategory.whiskerRight (prodApp app .unit) ((smonModel D).fn .unit) ≫ L'.str .unit =
        L.str .unit ≫
          Bicategory.whiskerLeft ((smonModel C).fn .unit) (app (SigEx.smonSig.fcod .unit)) ↔
      laxEps L ≫ (smonCellNat L L' app).app (𝟙_ C) = laxEps L' := by
  have key : ∀ q : ((smonModel C).P .unit).pt,
      (Bicategory.whiskerRight (prodApp app .unit) ((smonModel D).fn .unit) ≫
          L'.str .unit).toNatTrans.app q = laxEps L' ∧
      (L.str .unit ≫ Bicategory.whiskerLeft ((smonModel C).fn .unit)
          (app (SigEx.smonSig.fcod .unit))).toNatTrans.app q =
        laxEps L ≫ (smonCellNat L L' app).app (𝟙_ C) := by
    intro q
    obtain rfl : q = ![] := funext fun i => i.elim0
    exact ⟨Category.id_comp _, rfl⟩
  constructor
  · intro h
    have hq := (key ![]).1
    rw [h] at hq
    exact (key ![]).2.symm.trans hq
  · intro h
    exact Cat.Hom₂.ext (NatTrans.ext (funext fun q =>
      (key q).1.trans (h.symm.trans (key q).2.symm)))

end Compat

section LaxCells

variable {F G : LaxBraidedFunctor C D}

/-- A monoidal natural transformation as a transformation of `Σ_SMon`-model morphisms. -/
def smonLaxCellOfHom (α : F ⟶ G) :
    LaxTwoCell (smonLaxEquiv F).toLaxData (smonLaxEquiv G).toLaxData where
  app _ := NatTrans.toCatHom₂ α.hom.hom
  str_compat B := by
    cases B
    · exact (smon_str_compat_tens_iff (smonLaxEquiv F).toLaxData (smonLaxEquiv G).toLaxData
        (fun _ => NatTrans.toCatHom₂ α.hom.hom)).2
        (NatTrans.IsMonoidal.tensor (τ := α.hom.hom))
    · exact (smon_str_compat_unit_iff (smonLaxEquiv F).toLaxData (smonLaxEquiv G).toLaxData
        (fun _ => NatTrans.toCatHom₂ α.hom.hom)).2
        (NatTrans.IsMonoidal.unit (τ := α.hom.hom))

/-- A transformation of `Σ_SMon`-model morphisms is a monoidal natural transformation. -/
instance isMonoidal_of_smonLaxCell
    (γ : LaxTwoCell (smonLaxEquiv F).toLaxData (smonLaxEquiv G).toLaxData) :
    NatTrans.IsMonoidal (F₁ := F.toFunctor) (F₂ := G.toFunctor) (γ.app ()).toNatTrans where
  unit := (smon_str_compat_unit_iff _ _ γ.app).1 (γ.str_compat .unit)
  tensor := (smon_str_compat_tens_iff _ _ γ.app).1 (γ.str_compat .tens)

/-- **The transformations of `Σ_SMon`-model morphisms are the monoidal natural transformations**
(the 2-cells of the isomorphism `smonLaxEquiv`, as in Example 3.12 for 2-functors). -/
def smonLaxCellEquiv (F G : LaxBraidedFunctor C D) :
    (F ⟶ G) ≃ LaxTwoCell (smonLaxEquiv F).toLaxData (smonLaxEquiv G).toLaxData where
  toFun := smonLaxCellOfHom
  invFun γ := LaxBraidedFunctor.homMk (F := F) (G := G) (γ.app ()).toNatTrans
  left_inv _ := rfl
  right_inv _ := rfl

/-- The component of the transformation of a monoidal natural transformation `α` is `α`. -/
@[simp] lemma smonLaxCellEquiv_app (α : F ⟶ G) (c : Unit) :
    ((smonLaxCellEquiv F G α).app c).toNatTrans = α.hom.hom := rfl

/-- `smonLaxCellEquiv` sends the identity to the identity, on components. -/
lemma smonLaxCellEquiv_id (F : LaxBraidedFunctor C D) (c : Unit) :
    (smonLaxCellEquiv F F (𝟙 F)).app c = 𝟙 _ := rfl

/-- `smonLaxCellEquiv` sends a composite to the vertical composite, on components. -/
lemma smonLaxCellEquiv_comp {H : LaxBraidedFunctor C D} (α : F ⟶ G) (β : G ⟶ H) (c : Unit) :
    (smonLaxCellEquiv F H (α ≫ β)).app c =
      (smonLaxCellEquiv F G α).app c ≫ (smonLaxCellEquiv G H β).app c := rfl

end LaxCells

/-! ## Transformations of oplax morphisms -/

section OplaxCompat

variable (O O' : OplaxData (smonModel C).toPreModel (smonModel D).toPreModel)
  (app : ∀ c, O.cell c ⟶ O'.cell c)

/-- The component of a family of 2-cells between oplax data of `Σ_SMon`-models, as a natural
transformation of the underlying functors. -/
abbrev smonOplaxCellNat : oplaxFun O ⟶ oplaxFun O' := (app ()).toNatTrans

/-- The left side of the compatibility with the oplax structure 2-cells of `⊗`, at a point. -/
lemma smon_oplax_tens_lhs_app (q : ((smonModel C).P .tens).pt) :
    (Bicategory.whiskerLeft ((smonModel C).fn .tens) (app (SigEx.smonSig.fcod .tens)) ≫
        O'.str .tens).toNatTrans.app q =
      (smonOplaxCellNat O O' app).app (q 0 ⊗ q 1) ≫ oplaxDelta O' (q 0) (q 1) := by
  have e1 := oplax_str_tens_app O' q
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app]
  rw [e1]
  rfl

/-- The right side of the compatibility with the oplax structure 2-cells of `⊗`, at a point. -/
lemma smon_oplax_tens_rhs_app (q : ((smonModel C).P .tens).pt) :
    (O.str .tens ≫
        Bicategory.whiskerRight (prodApp app .tens) ((smonModel D).fn .tens)).toNatTrans.app q =
      oplaxDelta O (q 0) (q 1) ≫
        ((smonOplaxCellNat O O' app).app (q 0) ⊗ₘ (smonOplaxCellNat O O' app).app (q 1)) := by
  have e1 := oplax_str_tens_app O q
  simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.whiskerRight_app]
  rw [e1]
  exact _ ≫= smon_tens_map_prodApp (smonOplaxCellNat O O' app) q

/-- The compatibility of a family of 2-cells with the oplax structure 2-cells of `⊗` is the
tensor condition of an oplax monoidal natural transformation. -/
lemma smon_oplax_str_compat_tens_iff :
    Bicategory.whiskerLeft ((smonModel C).fn .tens) (app (SigEx.smonSig.fcod .tens)) ≫
        O'.str .tens =
        O.str .tens ≫ Bicategory.whiskerRight (prodApp app .tens) ((smonModel D).fn .tens) ↔
      ∀ X Y : C, oplaxDelta O X Y ≫
          ((smonOplaxCellNat O O' app).app X ⊗ₘ (smonOplaxCellNat O O' app).app Y) =
        (smonOplaxCellNat O O' app).app (X ⊗ Y) ≫ oplaxDelta O' X Y := by
  constructor
  · intro h X Y
    have hq := smon_oplax_tens_lhs_app O O' app ![X, Y]
    rw [h] at hq
    exact (smon_oplax_tens_rhs_app O O' app ![X, Y]).symm.trans hq
  · intro h
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun q => ?_))
    exact (smon_oplax_tens_lhs_app O O' app q).trans
      ((h (q 0) (q 1)).symm.trans (smon_oplax_tens_rhs_app O O' app q).symm)

/-- The compatibility of a family of 2-cells with the oplax structure 2-cells of `I` is the unit
condition of an oplax monoidal natural transformation. -/
lemma smon_oplax_str_compat_unit_iff :
    Bicategory.whiskerLeft ((smonModel C).fn .unit) (app (SigEx.smonSig.fcod .unit)) ≫
        O'.str .unit =
        O.str .unit ≫ Bicategory.whiskerRight (prodApp app .unit) ((smonModel D).fn .unit) ↔
      (smonOplaxCellNat O O' app).app (𝟙_ C) ≫ oplaxEta O' = oplaxEta O := by
  have key : ∀ q : ((smonModel C).P .unit).pt,
      (Bicategory.whiskerLeft ((smonModel C).fn .unit) (app (SigEx.smonSig.fcod .unit)) ≫
          O'.str .unit).toNatTrans.app q =
        (smonOplaxCellNat O O' app).app (𝟙_ C) ≫ oplaxEta O' ∧
      (O.str .unit ≫ Bicategory.whiskerRight (prodApp app .unit)
          ((smonModel D).fn .unit)).toNatTrans.app q = oplaxEta O := by
    intro q
    obtain rfl : q = ![] := funext fun i => i.elim0
    exact ⟨rfl, Category.comp_id _⟩
  constructor
  · intro h
    have hq := (key ![]).1
    rw [h] at hq
    exact hq.symm.trans (key ![]).2
  · intro h
    exact Cat.Hom₂.ext (NatTrans.ext (funext fun q =>
      (key q).1.trans (h.trans (key q).2.symm)))

end OplaxCompat

section OplaxCells

variable {F G : OplaxBraidedFunctor C D}

/-- An oplax monoidal natural transformation as a transformation of oplax `Σ_SMon`-model
morphisms. -/
def smonOplaxCellOfHom (α : F ⟶ G) :
    OplaxTwoCell (smonOplaxEquiv F).toOplaxData (smonOplaxEquiv G).toOplaxData where
  app _ := NatTrans.toCatHom₂ α.hom
  str_compat B := by
    cases B
    · exact (smon_oplax_str_compat_tens_iff (smonOplaxEquiv F).toOplaxData
        (smonOplaxEquiv G).toOplaxData (fun _ => NatTrans.toCatHom₂ α.hom)).2
        (NatTrans.IsOplaxMonoidal.tensor (τ := α.hom))
    · exact (smon_oplax_str_compat_unit_iff (smonOplaxEquiv F).toOplaxData
        (smonOplaxEquiv G).toOplaxData (fun _ => NatTrans.toCatHom₂ α.hom)).2
        (NatTrans.IsOplaxMonoidal.unit (τ := α.hom))

/-- A transformation of oplax `Σ_SMon`-model morphisms is an oplax monoidal natural
transformation. -/
instance isOplaxMonoidal_of_smonOplaxCell
    (γ : OplaxTwoCell (smonOplaxEquiv F).toOplaxData (smonOplaxEquiv G).toOplaxData) :
    NatTrans.IsOplaxMonoidal (F₁ := F.toFunctor) (F₂ := G.toFunctor) (γ.app ()).toNatTrans where
  unit := (smon_oplax_str_compat_unit_iff _ _ γ.app).1 (γ.str_compat .unit)
  tensor := (smon_oplax_str_compat_tens_iff _ _ γ.app).1 (γ.str_compat .tens)

/-- **The transformations of oplax `Σ_SMon`-model morphisms are the oplax monoidal natural
transformations** (the 2-cells of the bijection `smonOplaxEquiv`). -/
def smonOplaxCellEquiv (F G : OplaxBraidedFunctor C D) :
    (F ⟶ G) ≃ OplaxTwoCell (smonOplaxEquiv F).toOplaxData (smonOplaxEquiv G).toOplaxData where
  toFun := smonOplaxCellOfHom
  invFun γ := OplaxBraidedFunctor.homMk (F := F) (G := G) (γ.app ()).toNatTrans
  left_inv _ := rfl
  right_inv _ := rfl

/-- The component of the transformation of an oplax monoidal natural transformation `α` is
`α`. -/
@[simp] lemma smonOplaxCellEquiv_app (α : F ⟶ G) (c : Unit) :
    ((smonOplaxCellEquiv F G α).app c).toNatTrans = α.hom := rfl

/-- `smonOplaxCellEquiv` sends the identity to the identity, on components. -/
lemma smonOplaxCellEquiv_id (F : OplaxBraidedFunctor C D) (c : Unit) :
    (smonOplaxCellEquiv F F (𝟙 F)).app c = 𝟙 _ := rfl

/-- `smonOplaxCellEquiv` sends a composite to the vertical composite, on components. -/
lemma smonOplaxCellEquiv_comp {H : OplaxBraidedFunctor C D} (α : F ⟶ G) (β : G ⟶ H) (c : Unit) :
    (smonOplaxCellEquiv F H (α ≫ β)).app c =
      (smonOplaxCellEquiv F G α).app c ≫ (smonOplaxCellEquiv G H β).app c := rfl

end OplaxCells

end UlmerBialgebras.Paper.Loc
