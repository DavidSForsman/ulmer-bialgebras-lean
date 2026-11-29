module

public import UlmerBialgebras.Paper.Sec3DefsLoc
public import UlmerBialgebras.Paper.Sec6DefsLoc
public import UlmerBialgebras.Proofs.Sec6.LocModel
public import UlmerBialgebras.Proofs.Sec4.Sec4
public import UlmerBialgebras.Proofs.Sec6.Sec6Proofs
public import UlmerBialgebras.Proofs.Sec6.KernelPairs
public import UlmerBialgebras.Proofs.Sec5.Support.Sec57General
public import Foundations.RingTheory.VonNeumannRegularFlat
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Direct `ModuleCat` proof of Lemma 6.10 for arbitrary chosen products

Proves Lemma 6.10 directly for `Loc.modCatModel R` (`ModuleCat.{u} R` in `Cat.{u, u + 1}`),
without lifting hom-sets through `ModU`, for any 1-signature `sg : OneSig.{0, 0, 0, s₁, s₂}
SigEx.smonSig`, any theory `T : Theory.{0, 0, 0, s₁, s₂, s₃} sg`, and any chosen products
`[HasChosenProductsOfSize.{sᵢ} Cat.{u, u + 1}]`.

Every step goes through the 2-categorical universal property of `Product` in `Cat.{v, u}`:

* `UlmerBialgebras.Paper.Loc.product_isIso_of_map_π`: the projections of any strict product in
  `Cat.{v, u}` jointly reflect isomorphisms.
* `UlmerBialgebras.Paper.Loc.product_lift_preservesColimitsOfShape` and
  `UlmerBialgebras.Paper.Loc.product_lift_preservesLimitsOfShape`: a morphism induced componentwise
  between strict products in `Cat.{v, u}` preserves all (co)limits preserved by its components.
* `UlmerBialgebras.Paper.Loc.modCatModel_localizations`: Lemma 6.10 directly on `modCatModel R`,
  parameterized by arbitrary chosen products of sizes `s₁`, `s₂`, `s₃`.

## Main results

* `UlmerBialgebras.Paper.Loc.product_isIso_of_map_π`: projections of a product in `CAT` jointly
  reflect isomorphisms.
* `UlmerBialgebras.Paper.Loc.product_hasColimitsOfShape` and
  `UlmerBialgebras.Paper.Loc.product_hasLimitsOfShape`: a product in `CAT` has `I`-(co)limits
  whenever every factor does.
* `UlmerBialgebras.Paper.Loc.product_lift_preservesColimitsOfShape` and
  `UlmerBialgebras.Paper.Loc.product_lift_preservesLimitsOfShape`: componentwise maps between
  products in `CAT` preserve `I`-(co)limits preserved by each component.
* `UlmerBialgebras.Paper.Loc.modCatModel_localizations`: Lemma 6.10 for `modCatModel R` at
  arbitrary signature and theory universes.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 4.7 (1),
  Corollary 4.17 and Lemma 6.10
* [M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah_introduction_1969],
  Chapter 2, Exercise 27; Chapter 3, Exercise 10
-/

@[expose] public section

universe u v s s₁ s₂ s₃ w₁ w₂

attribute [local instance] CategoryTheory.uliftCategory

open scoped CategoryTheory.Bicategory

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory Limits MonoidalCategory

section ProductCat

/-! ## Universal-property lemmas for products in `Cat.{v, u}` -/

variable {ι : Type s} {c d : ι → Cat.{v, u}}

/-- The projections of any strict product in `Cat.{v, u}` jointly reflect isomorphisms. -/
theorem product_isIso_of_map_π (P : Product c) {X Y : (P.pt : Type u)} (f : X ⟶ Y)
    (h : ∀ i, IsIso ((P.π i).toFunctor.map f)) : IsIso f := by
  let x : One.{v, u} ⟶ P.pt := ((Functor.const One.{v, u}).obj X).toCatHom
  let y : One.{v, u} ⟶ P.pt := ((Functor.const One.{v, u}).obj Y).toCatHom
  let α : x ⟶ y := (oneNat (C := P.pt) f).toCatHom₂
  let g_i : ∀ i, y ≫ P.π i ⟶ x ≫ P.π i := fun i =>
    (oneNat (C := c i) (inv ((P.π i).toFunctor.map f))).toCatHom₂
  let β : y ⟶ x := P.lift₂ g_i
  have hαβ : α ≫ β = 𝟙 x := by
    refine P.cell_ext fun i => ?_
    rw [Bicategory.comp_whiskerRight, P.lift₂_π, Bicategory.id_whiskerRight]
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext p
    cases p
    exact IsIso.hom_inv_id ((P.π i).toFunctor.map f)
  have hβα : β ≫ α = 𝟙 y := by
    refine P.cell_ext fun i => ?_
    rw [Bicategory.comp_whiskerRight, P.lift₂_π, Bicategory.id_whiskerRight]
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext p
    cases p
    exact IsIso.inv_hom_id ((P.π i).toFunctor.map f)
  refine ⟨β.toNatTrans.app One.star, ?_, ?_⟩
  · exact NatTrans.congr_app congr(Cat.Hom₂.toNatTrans $hαβ) One.star
  · exact NatTrans.congr_app congr(Cat.Hom₂.toNatTrans $hβα) One.star

/-- Every projection of a strict product in `Cat.{v, u}` preserves `I`-colimits for any
`I : Cat.{v, u}` (from Theorem 4.7 (1)). -/
theorem product_π_preservesColimitsOfShape (P : Product c) (I : Cat.{v, u}) (i : ι) :
    PreservesColimitsOfShape (I : Type u) (P.π i).toFunctor where
  preservesColimit {K} :=
    { preserves := fun {cc} hc => by
        have hL : Nonempty (IsInitial (leftExtOfCocone (d := K.toCatHom) cc)) :=
          ⟨isInitialLeftExtOfIsColimit hc⟩
        have hP := (preservesLeftKan_iff _ _ _).1 (P.preserves_leftKan (toOne I) K.toCatHom i) _ hL
        exact ⟨IsColimit.ofIsoColimit (isColimitCoconeOfLeftExt hP.some)
          (coconeOfLeftExtPushIso (P.π i) (leftExtOfCocone (d := K.toCatHom) cc))⟩ }

/-- A strict product in `Cat.{v, u}` has `I`-colimits whenever every factor does (from
Theorem 4.7 (1)). -/
theorem product_hasColimitsOfShape (P : Product c) (I : Cat.{v, u})
    [∀ i, HasColimitsOfShape (I : Type u) (c i : Type u)] :
    HasColimitsOfShape (I : Type u) (P.pt : Type u) where
  has_colimit K := by
    let b : ∀ i, LeftExt (toOne I) (K.toCatHom ≫ P.π i) := fun i =>
      leftExtOfCocone (d := K.toCatHom ≫ P.π i) (colimit.cocone (K ⋙ (P.π i).toFunctor))
    have hb : Nonempty (IsInitial b) :=
      ⟨isInitialPi fun i => isInitialLeftExtOfIsColimit (colimit.isColimit _)⟩
    obtain ⟨⟨L, hL, -⟩, hinit⟩ := P.jointlyStrictlyCreates_leftKan (toOne I) K.toCatHom b hb
    exact ⟨⟨⟨coconeOfLeftExt L, isColimitCoconeOfLeftExt (hinit L hL).some⟩⟩⟩

/-- The projections of a strict product in `Cat.{v, u}` jointly reflect `I`-colimits (from
Theorem 4.7 (1)). -/
theorem product_reflectsColimit (P : Product c) (I : Cat.{v, u})
    (K : (I : Type u) ⥤ (P.pt : Type u)) (cc : Cocone K)
    (h : ∀ i, IsColimit ((P.π i).toFunctor.mapCocone cc)) :
    Nonempty (IsColimit cc) := by
  let L0 : LeftExt (toOne I) K.toCatHom := leftExtOfCocone (d := K.toCatHom) cc
  let b : ∀ i, LeftExt (toOne I) (K.toCatHom ≫ P.π i) := fun i => L0.whisker (P.π i)
  have hb : Nonempty (IsInitial b) :=
    ⟨isInitialPi fun i => isInitialLeftExtOfIsColimit
      (IsColimit.ofIsoColimit (h i) (coconeOfLeftExtPushIso (P.π i) L0).symm)⟩
  obtain ⟨-, hinit⟩ := P.jointlyStrictlyCreates_leftKan (toOne I) K.toCatHom b hb
  exact ⟨isColimitCoconeOfLeftExt (hinit L0 (fun _ => rfl)).some⟩

/-- A morphism induced componentwise between strict products in `Cat.{v, u}` preserves `I`-colimits
whenever each component does. -/
theorem product_lift_preservesColimitsOfShape (P : Product c) (Q : Product d)
    (F : ∀ i, c i ⟶ d i) (I : Cat.{v, u})
    [∀ i, PreservesColimitsOfShape (I : Type u) (F i).toFunctor] :
    PreservesColimitsOfShape (I : Type u) (Q.lift (fun i => P.π i ≫ F i)).toFunctor where
  preservesColimit {K} :=
    { preserves := fun {cc} hc => by
        let G : P.pt ⟶ Q.pt := Q.lift (fun i => P.π i ≫ F i)
        refine product_reflectsColimit Q I (K ⋙ G.toFunctor) (G.toFunctor.mapCocone cc) fun i => ?_
        have hcomp : G ≫ Q.π i = P.π i ≫ F i := Q.lift_π _ i
        have hF : PreservesColimitsOfShape (I : Type u) (P.π i ≫ F i).toFunctor := by
          have := product_π_preservesColimitsOfShape P I i
          exact comp_preservesColimitsOfShape (P.π i).toFunctor (F i).toFunctor
        have hcol : IsColimit (((P.π i ≫ F i).toFunctor).mapCocone cc) :=
          isColimitOfPreserves (P.π i ≫ F i).toFunctor hc
        rw [← hcomp] at hcol
        exact hcol }

/-- Every projection of a strict product in `Cat.{v, u}` preserves `I`-limits for any
`I : Cat.{v, u}` (from Theorem 4.7 (1)). -/
theorem product_π_preservesLimitsOfShape (P : Product c) (I : Cat.{v, u}) (i : ι) :
    PreservesLimitsOfShape (I : Type u) (P.π i).toFunctor where
  preservesLimit {K} :=
    { preserves := fun {cc} hc => by
        have hR : Nonempty (IsTerminal (rightExtOfCone (d := K.toCatHom) cc)) :=
          ⟨isTerminalRightExtOfIsLimit hc⟩
        have hP := (preservesRightKan_iff _ _ _).1
          (thm_4_7_1_preserves P (toOne I) K.toCatHom i).2 _ hR
        exact ⟨IsLimit.ofIsoLimit (isLimitConeOfRightExt hP.some)
          (coneOfRightExtPushIso (P.π i) (rightExtOfCone (d := K.toCatHom) cc))⟩ }

/-- A strict product in `Cat.{v, u}` has `I`-limits whenever every factor does (from
Theorem 4.7 (1)). -/
theorem product_hasLimitsOfShape (P : Product c) (I : Cat.{v, u})
    [∀ i, HasLimitsOfShape (I : Type u) (c i : Type u)] :
    HasLimitsOfShape (I : Type u) (P.pt : Type u) where
  has_limit K := by
    let b : ∀ i, RightExt (toOne I) (K.toCatHom ≫ P.π i) := fun i =>
      rightExtOfCone (d := K.toCatHom ≫ P.π i) (limit.cone (K ⋙ (P.π i).toFunctor))
    have hb : Nonempty (IsTerminal b) :=
      ⟨isTerminalPi fun i => isTerminalRightExtOfIsLimit (limit.isLimit _)⟩
    obtain ⟨⟨R, hR, -⟩, hterm⟩ := (thm_4_7_1_creates P (toOne I) K.toCatHom).2 b hb
    exact ⟨⟨⟨coneOfRightExt R, isLimitConeOfRightExt (hterm R hR).some⟩⟩⟩

/-- The projections of a strict product in `Cat.{v, u}` jointly reflect `I`-limits (from
Theorem 4.7 (1)). -/
theorem product_reflectsLimit (P : Product c) (I : Cat.{v, u})
    (K : (I : Type u) ⥤ (P.pt : Type u)) (cc : Cone K)
    (h : ∀ i, IsLimit ((P.π i).toFunctor.mapCone cc)) :
    Nonempty (IsLimit cc) := by
  let R0 : RightExt (toOne I) K.toCatHom := rightExtOfCone (d := K.toCatHom) cc
  let b : ∀ i, RightExt (toOne I) (K.toCatHom ≫ P.π i) := fun i => R0.whisker (P.π i)
  have hb : Nonempty (IsTerminal b) :=
    ⟨isTerminalPi fun i => isTerminalRightExtOfIsLimit
      (IsLimit.ofIsoLimit (h i) (coneOfRightExtPushIso (P.π i) R0).symm)⟩
  obtain ⟨-, hterm⟩ := (thm_4_7_1_creates P (toOne I) K.toCatHom).2 b hb
  exact ⟨isLimitConeOfRightExt (hterm R0 (fun _ => rfl)).some⟩

/-- A morphism induced componentwise between strict products in `Cat.{v, u}` preserves `I`-limits
whenever each component does. -/
theorem product_lift_preservesLimitsOfShape (P : Product c) (Q : Product d)
    (F : ∀ i, c i ⟶ d i) (I : Cat.{v, u})
    [∀ i, PreservesLimitsOfShape (I : Type u) (F i).toFunctor] :
    PreservesLimitsOfShape (I : Type u) (Q.lift (fun i => P.π i ≫ F i)).toFunctor where
  preservesLimit {K} :=
    { preserves := fun {cc} hc => by
        let G : P.pt ⟶ Q.pt := Q.lift (fun i => P.π i ≫ F i)
        refine product_reflectsLimit Q I (K ⋙ G.toFunctor) (G.toFunctor.mapCone cc) fun i => ?_
        have hcomp : G ≫ Q.π i = P.π i ≫ F i := Q.lift_π _ i
        have hF : PreservesLimitsOfShape (I : Type u) (P.π i ≫ F i).toFunctor := by
          have := product_π_preservesLimitsOfShape P I i
          exact comp_preservesLimitsOfShape (P.π i).toFunctor (F i).toFunctor
        have hlim : IsLimit (((P.π i ≫ F i).toFunctor).mapCone cc) :=
          isLimitOfPreserves (P.π i ≫ F i).toFunctor hc
        rw [← hcomp] at hlim
        exact hlim }

end ProductCat

section ShapeReflect

/-! ## Reflecting (co)limit preservation along equivalences of shapes -/

/-- If `U` strictly creates left Kan extensions of `e.symm.functor ⋙ K ⋙ Fb` along `I ⟶ 1`
(for `e : J ≌ I`) and `Fb ⋙ U` preserves the colimit of `K`, then `Fb` preserves the colimit of
`K`. -/
theorem preservesColimit_of_strictlyCreatesLeftKan_equiv {J : Type w₁} [Category.{w₂} J]
    {I A D Cc : Cat.{v, u}} (e : J ≌ (I : Type u)) (K : J ⥤ (A : Type u))
    (Fb : A ⟶ D) (U : D ⟶ Cc)
    (hcr : StrictlyCreatesLeftKan (toOne I)
      ((e.symm.functor ⋙ K ⋙ Fb.toFunctor : (I : Type u) ⥤ (D : Type u))).toCatHom U)
    [PreservesColimit K (Fb.toFunctor ⋙ U.toFunctor)] :
    PreservesColimit K Fb.toFunctor := by
  constructor
  intro cc hc
  have h1 : IsColimit (U.toFunctor.mapCocone (Fb.toFunctor.mapCocone cc)) :=
    isColimitOfPreserves (Fb.toFunctor ⋙ U.toFunctor) hc
  have h2 := (h1.whiskerEquivalence e.symm).ofIsoColimit (Functor.mapCoconeWhisker U.toFunctor).symm
  obtain ⟨h3⟩ := isColimit_of_strictlyCreatesLeftKan _ U hcr _ h2
  exact ⟨IsColimit.ofWhiskerEquivalence e.symm h3⟩

/-- If `U` strictly creates right Kan extensions of `e.symm.functor ⋙ K ⋙ Fb` along `I ⟶ 1`
(for `e : J ≌ I`) and `Fb ⋙ U` preserves the limit of `K`, then `Fb` preserves the limit of
`K`. -/
theorem preservesLimit_of_strictlyCreatesRightKan_equiv {J : Type w₁} [Category.{w₂} J]
    {I A D Cc : Cat.{v, u}} (e : J ≌ (I : Type u)) (K : J ⥤ (A : Type u))
    (Fb : A ⟶ D) (U : D ⟶ Cc)
    (hcr : StrictlyCreatesRightKan (toOne I)
      ((e.symm.functor ⋙ K ⋙ Fb.toFunctor : (I : Type u) ⥤ (D : Type u))).toCatHom U)
    [PreservesLimit K (Fb.toFunctor ⋙ U.toFunctor)] :
    PreservesLimit K Fb.toFunctor := by
  constructor
  intro cc hc
  have h1 : IsLimit (U.toFunctor.mapCone (Fb.toFunctor.mapCone cc)) :=
    isLimitOfPreserves (Fb.toFunctor ⋙ U.toFunctor) hc
  have h2 := (h1.whiskerEquivalence e.symm).ofIsoLimit (Functor.mapConeWhisker U.toFunctor).symm
  obtain ⟨h3⟩ := isLimit_of_strictlyCreatesRightKan _ U hcr _ h2
  exact ⟨IsLimit.ofWhiskerEquivalence e.symm h3⟩

end ShapeReflect

section DirectModuleCat

/-! ## Direct proof of Lemma 6.10 on `ModuleCat.{u} R` -/

variable (R : Type u) [CommRing R] (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig)
  [HasChosenProductsOfSize.{s₁} Cat.{u, u + 1}] [HasChosenProductsOfSize.{s₂} Cat.{u, u + 1}]
  (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg) [HasChosenProductsOfSize.{s₃} Cat.{u, u + 1}]

/-- The strong morphism of `Σ_SMon`-models on `ModuleCat` induced by extension of scalars to
`R_p`. -/
noncomputable abbrev locCatMor (p : Ideal R) [p.IsPrime] :
    LaxMor (modCatModel R) (modCatModel (Localization.AtPrime p)) :=
  smonLaxMor (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p)))

/-- Componentwise localization `L_p^S : M₀ → N₀` on `modCatModel` for an arbitrary chosen
size-`s₁` product. At `s₁ = 0` this is definitionally `locSigCat`. -/
noncomputable abbrev locSigCatGen (p : Ideal R) [p.IsPrime] :
    ((modCatModel R).P0 sg).pt ⟶ ((modCatModel (Localization.AtPrime p)).P0 sg).pt :=
  ((modCatModel (Localization.AtPrime p)).P0 sg).lift fun s =>
    (((modCatModel R).P0 sg).π s ≫
      (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p))).toCatHom)

/-- The induced functor `L_p^T : Mod_R^T → Mod_{R_p}^T` directly on `modCatModel`. -/
noncomputable def locCatThy (p : Ideal R) [p.IsPrime] :
    (modCatModel R).thyObj sg T ⟶ (modCatModel (Localization.AtPrime p)).thyObj sg T :=
  ((locCatMor R p).exists_unique_thyMor_of_strong sg T (smonLaxMor_strong _)).exists.choose

/-- `L_p^T` lies over `L_p^S` directly on `modCatModel`. -/
theorem locCatThy_forget (p : Ideal R) [p.IsPrime] :
    locCatThy R sg T p ≫ (modCatModel (Localization.AtPrime p)).thyForget sg T =
      (modCatModel R).thyForget sg T ≫ locSigCatGen R sg p := by
  have h : locCatThy R sg T p ≫ (modCatModel (Localization.AtPrime p)).e sg T =
      (modCatModel R).e sg T ≫ (locCatMor R p).sigMor sg
        (fun f => (locCatMor R p).toLaxData.eta_isIso_of_strong (smonLaxMor_strong _) _
          (sg.fncod f)) :=
    ((locCatMor R p).exists_unique_thyMor_of_strong sg T
      (smonLaxMor_strong _)).exists.choose_spec
  rw [Model.thyForget, ← Category.assoc, h, Category.assoc, LaxMor.sigMor_u, ← Category.assoc]
  rfl

/-- The forgetful functor `U : Mod_S^T ⥤ M₀` on `modCatModel` reflects isomorphisms. -/
instance modCatThyForget_reflectsIsomorphisms (S : Type u) [CommRing S] :
    ((modCatModel S).thyForget sg T).toFunctor.ReflectsIsomorphisms :=
  uB_reflectsIsomorphisms.{u + 1, u} (modelDatum (modCatModel S) sg T)
    (Equifier.conj ((modCatModel S).thyEquif sg T) ((modCatModel S).sigCell_eq sg T T.dom)
      ((modCatModel S).sigCell_eq sg T T.cod).symm)

/-- Any family of lifts `L_p` of `locSigCatGen` over the forgetful functors is jointly
conservative. -/
theorem modCat_lift_jointlyConservative
    (L : ∀ (p : Ideal R) [p.IsMaximal],
      (modCatModel R).thyObj sg T ⟶ (modCatModel (Localization.AtPrime p)).thyObj sg T)
    (hL : ∀ (p : Ideal R) [p.IsMaximal],
      L p ≫ (modCatModel (Localization.AtPrime p)).thyForget sg T =
        (modCatModel R).thyForget sg T ≫ locSigCatGen R sg p)
    {X Y : ((modCatModel R).thyObj sg T : Type (u + 1))} (f : X ⟶ Y)
    (h : ∀ (p : Ideal R) [p.IsMaximal], IsIso ((L p).toFunctor.map f)) :
    IsIso f := by
  let U : ((modCatModel R).thyObj sg T : Type (u + 1)) ⥤
      (((modCatModel R).P0 sg).pt : Type (u + 1)) :=
    ((modCatModel R).thyForget sg T).toFunctor
  suffices IsIso (U.map f) from isIso_of_reflects_iso f U
  refine product_isIso_of_map_π ((modCatModel R).P0 sg) (U.map f) fun s => ?_
  refine isIso_of_extendScalars R _ fun P _ => ?_
  have h1 : IsIso
      ((L P ≫ (modCatModel (Localization.AtPrime P)).thyForget sg T).toFunctor.map f) := by
    have := h P
    exact (inferInstance : IsIso
      (((modCatModel (Localization.AtPrime P)).thyForget sg T).toFunctor.map
        ((L P).toFunctor.map f)))
  rw [hL P] at h1
  have h2 : IsIso ((((modCatModel R).thyForget sg T ≫ locSigCatGen R sg P) ≫
      ((modCatModel (Localization.AtPrime P)).P0 sg).π s).toFunctor.map f) :=
    (inferInstance : IsIso
      ((((modCatModel (Localization.AtPrime P)).P0 sg).π s).toFunctor.map
        (((modCatModel R).thyForget sg T ≫ locSigCatGen R sg P).toFunctor.map f)))
  rw [Category.assoc, ((modCatModel (Localization.AtPrime P)).P0 sg).lift_π] at h2
  exact h2

/-- Any lift `L` of `locSigCatGen` over the forgetful functors preserves small sifted colimits. -/
theorem modCat_lift_preservesSifted (p : Ideal R) [p.IsPrime]
    (L : (modCatModel R).thyObj sg T ⟶ (modCatModel (Localization.AtPrime p)).thyObj sg T)
    (hL : L ≫ (modCatModel (Localization.AtPrime p)).thyForget sg T =
      (modCatModel R).thyForget sg T ≫ locSigCatGen R sg p)
    (J : Type u) [SmallCategory J] [IsSifted J] :
    PreservesColimitsOfShape J L.toFunctor := by
  classical
  -- Lift the shape `J` to `Cat.{u, u + 1}` via `ULift.{u + 1}` so Corollary 4.17 applies directly.
  let I : Cat.{u, u + 1} := Cat.of (ULift.{u + 1} J)
  let e : J ≌ (I : Type (u + 1)) := ULift.equivalence
  have : IsSifted (I : Type (u + 1)) := IsSifted.isSifted_of_equiv e.symm
  have hB : ∀ (S : Type u) [CommRing S],
      ∀ B, PreservesColimitsComponentwise (modCatModel S) I B := fun S _ =>
    smon_colimitsComponentwise I (fun X => preservesColimitsOfShape_of_equiv e (tensorLeft X))
  -- Componentwise localization preserves `I`-colimits (and hence `J`-colimits) via the product UP.
  have hExt : PreservesColimitsOfShape (I : Type (u + 1))
      (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p))) :=
    preservesColimitsOfShape_of_equiv e _
  have hLocI : PreservesColimitsOfShape (I : Type (u + 1)) (locSigCatGen R sg p).toFunctor :=
    @product_lift_preservesColimitsOfShape _ _ _ ((modCatModel R).P0 sg)
      ((modCatModel (Localization.AtPrime p)).P0 sg)
      (fun _ => (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p))).toCatHom) I
      (fun _ => hExt)
  have : PreservesColimitsOfShape J (locSigCatGen R sg p).toFunctor :=
    preservesColimitsOfShape_of_equiv e.symm _
  have hColimI : HasColimitsOfShape (I : Type (u + 1)) (ModuleCat.{u} R) :=
    hasColimitsOfShape_of_equivalence e
  have : HasColimitsOfShape (I : Type (u + 1)) (((modCatModel R).P0 sg).pt : Type (u + 1)) :=
    @product_hasColimitsOfShape _ _ ((modCatModel R).P0 sg) I (fun _ => hColimI)
  let UM : ((modCatModel R).thyObj sg T : Type (u + 1)) ⥤
      (((modCatModel R).P0 sg).pt : Type (u + 1)) :=
    ((modCatModel R).thyForget sg T).toFunctor
  -- The composite `L ⋙ forget = forget ⋙ locSigCatGen` preserves `K`-colimits; reflect along `U`.
  constructor
  intro K
  have : PreservesColimit K
      (L.toFunctor ⋙ ((modCatModel (Localization.AtPrime p)).thyForget sg T).toFunctor) := by
    rw [show L.toFunctor ⋙ ((modCatModel (Localization.AtPrime p)).thyForget sg T).toFunctor =
        UM ⋙ (locSigCatGen R sg p).toFunctor from congr(($hL).toFunctor)]
    let d : I ⟶ (modCatModel R).thyObj sg T := (e.symm.functor ⋙ K).toCatHom
    have : HasColimit (d ≫ (modCatModel R).thyForget sg T).toFunctor :=
      (inferInstance : HasColimitsOfShape (I : Type (u + 1))
        (((modCatModel R).P0 sg).pt : Type (u + 1))).has_colimit _
    have : PreservesColimit (e.symm.functor ⋙ K) UM :=
      preservesColimit_of_strictlyCreatesLeftKan d ((modCatModel R).thyForget sg T)
        (thy_strictlyCreates_colimits (modCatModel R) sg T I (hB R) d)
    have : PreservesColimit K UM := preservesColimit_of_equiv e.symm K UM
    infer_instance
  exact preservesColimit_of_strictlyCreatesLeftKan_equiv e K L
    ((modCatModel (Localization.AtPrime p)).thyForget sg T)
    (thy_strictlyCreates_colimits (modCatModel (Localization.AtPrime p)) sg T I (hB _) _)

/-- Over a von Neumann regular ring, any lift `L` of `locSigCatGen` over the forgetful functors
preserves finite cosifted limits. -/
theorem modCat_lift_preservesCosifted (hR : IsVonNeumannRegularRing R) (p : Ideal R) [p.IsMaximal]
    (L : (modCatModel R).thyObj sg T ⟶ (modCatModel (Localization.AtPrime p)).thyObj sg T)
    (hL : L ≫ (modCatModel (Localization.AtPrime p)).thyForget sg T =
      (modCatModel R).thyForget sg T ≫ locSigCatGen R sg p)
    (J : Type) [SmallCategory J] [FinCategory J] [IsCosifted J] :
    PreservesLimitsOfShape J L.toFunctor := by
  classical
  -- Lift the finite cosifted shape `J` to `Cat.{u, u + 1}` via `ULift` and `ULiftHom`.
  have hRp : IsVonNeumannRegularRing (Localization.AtPrime p) :=
    IsVonNeumannRegularRing.of_isField (IsVonNeumannRegular.isField_localizationAtPrime hR p)
  let I : Cat.{u, u + 1} := Cat.of (ULift.{u + 1} (ULiftHom.{u} J))
  let e : J ≌ (I : Type (u + 1)) := ULiftHom.equiv.trans ULift.equivalence
  have : IsSifted (I : Type (u + 1))ᵒᵖ := IsSifted.isSifted_of_equiv e.symm.op
  have : IsCosifted (I : Type (u + 1)) := inferInstanceAs (IsSifted (I : Type (u + 1))ᵒᵖ)
  have hB : ∀ (S : Type u) [CommRing S], IsVonNeumannRegularRing S →
      ∀ B, PreservesLimitsComponentwise (modCatModel S) I B := by
    intro S _ hS
    refine smon_limitsComponentwise I (fun X => ?_)
    have : Module.Flat S X := IsVonNeumannRegular.flat hS X
    have : PreservesFiniteLimits (tensorLeft X) := inferInstance
    exact preservesLimitsOfShape_of_equiv e (tensorLeft X)
  -- Extension of scalars is flat, hence preserves finite limits componentwise on the product.
  have hf : (algebraMap R (Localization.AtPrime p)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have hExt : PreservesLimitsOfShape (I : Type (u + 1))
      (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p))) :=
    preservesLimitsOfShape_of_equiv e _
  have hLocI : PreservesLimitsOfShape (I : Type (u + 1)) (locSigCatGen R sg p).toFunctor :=
    @product_lift_preservesLimitsOfShape _ _ _ ((modCatModel R).P0 sg)
      ((modCatModel (Localization.AtPrime p)).P0 sg)
      (fun _ => (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime p))).toCatHom) I
      (fun _ => hExt)
  have : PreservesLimitsOfShape J (locSigCatGen R sg p).toFunctor :=
    preservesLimitsOfShape_of_equiv e.symm _
  have hLimI : HasLimitsOfShape (I : Type (u + 1)) (ModuleCat.{u} R) :=
    hasLimitsOfShape_of_equivalence e
  have : HasLimitsOfShape (I : Type (u + 1)) (((modCatModel R).P0 sg).pt : Type (u + 1)) :=
    @product_hasLimitsOfShape _ _ ((modCatModel R).P0 sg) I (fun _ => hLimI)
  let UM : ((modCatModel R).thyObj sg T : Type (u + 1)) ⥤
      (((modCatModel R).P0 sg).pt : Type (u + 1)) :=
    ((modCatModel R).thyForget sg T).toFunctor
  -- The composite `L ⋙ forget = forget ⋙ locSigCatGen` preserves `K`-limits; reflect along `U`.
  constructor
  intro K
  have : PreservesLimit K
      (L.toFunctor ⋙ ((modCatModel (Localization.AtPrime p)).thyForget sg T).toFunctor) := by
    rw [show L.toFunctor ⋙ ((modCatModel (Localization.AtPrime p)).thyForget sg T).toFunctor =
        UM ⋙ (locSigCatGen R sg p).toFunctor from congr(($hL).toFunctor)]
    let d : I ⟶ (modCatModel R).thyObj sg T := (e.symm.functor ⋙ K).toCatHom
    have : HasLimit (d ≫ (modCatModel R).thyForget sg T).toFunctor :=
      (inferInstance : HasLimitsOfShape (I : Type (u + 1))
        (((modCatModel R).P0 sg).pt : Type (u + 1))).has_limit _
    have : PreservesLimit (e.symm.functor ⋙ K) UM :=
      preservesLimit_of_strictlyCreatesRightKan d ((modCatModel R).thyForget sg T)
        (thy_strictlyCreates_limits (modCatModel R) sg T I (hB R hR) d)
    have : PreservesLimit K UM := preservesLimit_of_equiv e.symm K UM
    infer_instance
  exact preservesLimit_of_strictlyCreatesRightKan_equiv e K L
    ((modCatModel (Localization.AtPrime p)).thyForget sg T)
    (thy_strictlyCreates_limits (modCatModel (Localization.AtPrime p)) sg T I (hB _ hRp) _)

/-- **Lemma 6.10** directly on `modCatModel R` (`ModuleCat.{u} R` in `Cat.{u, u + 1}`), for any
1-signature `sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig`, any theory
`T : Theory.{0, 0, 0, s₁, s₂, s₃} sg`, and any chosen products of sizes `s₁`, `s₂`, `s₃`. -/
theorem modCatModel_localizations :
    (∃ L : ∀ (p : Ideal R) [p.IsMaximal],
        (modCatModel R).thyObj sg T ⟶ (modCatModel (Localization.AtPrime p)).thyObj sg T,
      ∀ (p : Ideal R) [p.IsMaximal],
        L p ≫ (modCatModel (Localization.AtPrime p)).thyForget sg T =
          (modCatModel R).thyForget sg T ≫ locSigCatGen R sg p) ∧
    ∀ L : ∀ (p : Ideal R) [p.IsMaximal],
        (modCatModel R).thyObj sg T ⟶ (modCatModel (Localization.AtPrime p)).thyObj sg T,
      (∀ (p : Ideal R) [p.IsMaximal],
        L p ≫ (modCatModel (Localization.AtPrime p)).thyForget sg T =
          (modCatModel R).thyForget sg T ≫ locSigCatGen R sg p) →
      (∀ ⦃X Y : ((modCatModel R).thyObj sg T : Type (u + 1))⦄ (f : X ⟶ Y),
        (∀ (p : Ideal R) [p.IsMaximal],
          IsIso ((L p).toFunctor.map f)) → IsIso f) ∧
      (∀ (p : Ideal R) [p.IsMaximal] (J : Type u) [SmallCategory J] [IsSifted J],
        PreservesColimitsOfShape J (L p).toFunctor) ∧
      (IsVonNeumannRegularRing R → ∀ (p : Ideal R) [p.IsMaximal],
        (∀ (J : Type) [SmallCategory J] [FinCategory J] [IsCosifted J],
          PreservesLimitsOfShape J (L p).toFunctor) ∧
        IsField (Localization.AtPrime p)) :=
  ⟨⟨fun p _ => locCatThy R sg T p, fun p _ => locCatThy_forget R sg T p⟩, fun L hL =>
    ⟨fun _ _ f h => modCat_lift_jointlyConservative R sg T L hL f h,
      fun p _ J _ _ => modCat_lift_preservesSifted R sg T p (L p) (hL p) J, fun hR p _ =>
        ⟨fun J _ _ _ => modCat_lift_preservesCosifted R sg T hR p (L p) (hL p) J,
          IsVonNeumannRegular.isField_localizationAtPrime hR p⟩⟩⟩

end DirectModuleCat

end UlmerBialgebras.Paper.Loc
