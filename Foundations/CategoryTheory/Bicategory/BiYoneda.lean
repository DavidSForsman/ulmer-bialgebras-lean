module

public import Mathlib.CategoryTheory.Bicategory.Yoneda

/-!
# Bicategorical Yoneda lemma

## Main results

* `yonedaEquivalence`: evaluation at the identity is an equivalence of categories.
* `yonedaEvaluationPostcomp`: evaluation is compatible with postcomposition.
* `yoneda_mapFunctor_isEquivalence`: the Yoneda pseudofunctor is locally an equivalence.

## References

* [G. M. Kelly, *Basic Concepts of Enriched Category Theory*][Kelly:Enriched]
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open Bicategory.Opposite Opposite Pseudofunctor StrongTrans
open _root_.Bicategory.Opposite (op2 op2_associator_hom)

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Evaluate a strong transformation from a representable at its identity 1-cell. -/
@[simps]
def yonedaEvaluation (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) : (yoneda₀ a ⟶ F) ⥤ F.obj (op a) where
  obj η := (η.app (op a)).toFunctor.obj (𝟙 a)
  map Γ := Γ.as.app (op a) |>.toNatTrans.app (𝟙 a)

/-- The component of the transformation represented by an object. -/
@[simps]
def yonedaInverseApp (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (z : F.obj (op a)) (x : Bᵒᵖ) :
    (unop x ⟶ a) ⥤ F.obj x where
  obj f := (F.map f.op).toFunctor.obj z
  map η := (F.map₂ (op2 η)).toNatTrans.app z

/-- The strong transformation corresponding to an object of the target category. -/
def yonedaInverseObj (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (z : F.obj (op a)) : yoneda₀ a ⟶ F where
  app x := (yonedaInverseApp a F z x).toCatHom
  naturality {x y} h := Cat.Hom.isoMk <| NatIso.ofComponents
    (fun g => (Cat.Hom.toNatIso (F.mapComp g.op h)).app z) (by
       intro X Y η
       -- `F` sends the whiskering `op2 η ▷ h` to the conjugate of `F η ▷ F h` by `mapComp`
       have hw := congr(($(F.map₂_whisker_right (op2 η) h)).toNatTrans.app z)
       simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app] at hw
       exact (hw =≫ _).trans ((Category.assoc _ _ _).trans (_ ≫= ((Category.assoc _ _ _).trans
         ((_ ≫= Cat.Hom.inv_hom_id_toNatTrans_app (F.mapComp Y.op h) z).trans
           (Category.comp_id _))))))
  naturality_naturality {x y} {f g} η := by
    ext k
    -- `F` sends `k.op ◁ η` to the conjugate of `F k ◁ F η` by `mapComp`
    have hw := congr(($(F.map₂_whisker_left k.op η)).toNatTrans.app z)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app] at hw
    exact (hw =≫ _).trans ((Category.assoc _ _ _).trans (_ ≫= ((Category.assoc _ _ _).trans
      ((_ ≫= Cat.Hom.inv_hom_id_toNatTrans_app (F.mapComp k.op g) z).trans
        (Category.comp_id _)))))
  naturality_id x := by
    cases x with
    | op x =>
      ext (k : x ⟶ a)
      -- the unit constraint of `F` at `k.op`, read at `z`
      have eq := congr(($(F.map₂_right_unitor k.op)).toNatTrans.app z)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
         eqToHom_refl, Category.comp_id] at eq
      exact eq.symm.trans ((Category.comp_id _).symm.trans (_ ≫= (Category.id_comp _).symm))
  naturality_comp {x y t} f g := by
    ext (k : unop x ⟶ a)
    change (F.mapComp k.op (f ≫ g)).hom.toNatTrans.app z ≫
         (F.mapComp f g).hom.toNatTrans.app ((F.map k.op).toFunctor.obj z) =
       (F.map₂ (op2 (α_ g.unop f.unop k).hom)).toNatTrans.app z ≫
         𝟙 _ ≫ (F.mapComp (f.unop ≫ k).op g).hom.toNatTrans.app z ≫
         𝟙 _ ≫ (F.map g).toFunctor.map ((F.mapComp k.op f).hom.toNatTrans.app z) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    simp only [op2_associator_hom, Quiver.Hom.op_unop,
       CategoryTheory.op_comp]
    have eq := congr(($(F.mapComp_assoc_right_hom k.op f g)).toNatTrans.app z)
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj] at eq ⊢
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
       Cat.associator_hom_app, Cat.Hom.comp_obj, eqToHom_refl, Category.comp_id,
       Iso.symm_hom] using eq

/-- The inverse construction acts on morphisms by applying each functor `F.map f.op`. -/
def yonedaInverseMap (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) {z z' : F.obj (op a)} (t : z ⟶ z') :
    yonedaInverseObj a F z ⟶ yonedaInverseObj a F z' where
  as.app x := (NatTrans.toCatHom₂ {
    app := fun f => (F.map f.op).toFunctor.map t
    naturality := by
      intro f g η
      exact ((F.map₂ (op2 η)).toNatTrans.naturality t).symm })
  as.naturality f := by
    ext k
    exact (F.mapComp k.op f).hom.toNatTrans.naturality t

/-- The inverse direction of the bicategorical Yoneda equivalence. -/
@[simps]
def yonedaInverse (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) : F.obj (op a) ⥤ (yoneda₀ a ⟶ F) where
  obj := yonedaInverseObj a F
  map := yonedaInverseMap a F
  map_id z := by
    ext x f
    exact (F.map f.op).toFunctor.map_id z
  map_comp t u := by
    ext x f
    exact (F.map f.op).toFunctor.map_comp t u

/-- The pointwise comparison between a transformation and its reconstruction. -/
@[simps! hom_toNatTrans_app]
def yonedaReconstructionApp (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (η : yoneda₀ a ⟶ F)
    (x : Bᵒᵖ) : η.app x ≅ (yonedaInverseObj a F ((yonedaEvaluation a F).obj η)).app x :=
  Cat.Hom.isoMk <| NatIso.ofComponents (fun f =>
    (η.app x).toFunctor.mapIso (ρ_ f).symm ≪≫
      (Cat.Hom.toNatIso (η.naturality f.op)).app (𝟙 a)) (by
        intro X Y θ
        cases x with
        | op x =>
          let H : (x ⟶ a) ⥤ F.obj (op x) := (η.app (op x)).toFunctor
          let nY : H.obj (Y ≫ 𝟙 a) ⟶
              (F.map Y.op).toFunctor.obj ((η.app (op a)).toFunctor.obj (𝟙 a)) :=
            (η.naturality Y.op).hom.toNatTrans.app (𝟙 a)
          let nX : H.obj (X ≫ 𝟙 a) ⟶
              (F.map X.op).toFunctor.obj ((η.app (op a)).toFunctor.obj (𝟙 a)) :=
            (η.naturality X.op).hom.toNatTrans.app (𝟙 a)
          let r := (F.map₂ (op2 θ)).toNatTrans.app
            ((η.app (op a)).toFunctor.obj (𝟙 a))
          have eq : H.map (θ ▷ 𝟙 a) ≫ nY = nX ≫ r :=
            congr(($(η.naturality_naturality (op2 θ))).toNatTrans.app (𝟙 a))
          -- move `θ` past the unitor, then through the naturality square `eq`
          exact (Category.assoc _ _ _).symm.trans
            ((((H.map_comp _ _).symm.trans ((H.congr_map (rightUnitor_inv_naturality θ)).trans
              (H.map_comp _ _))) =≫ nY).trans ((Category.assoc _ _ _).trans
                ((H.map (ρ_ X).inv ≫= eq).trans (Category.assoc _ _ _).symm))))


/-- The component of the reconstruction isomorphism at `f : x ⟶ a`: the right unitor, then the
naturality of `η` at `f`, read at `𝟙 a`. -/
lemma yonedaReconstructionApp_hom_app (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (η : yoneda₀ a ⟶ F)
    {x : B} (f : x ⟶ a) :
    (yonedaReconstructionApp a F η (op x)).hom.toNatTrans.app f =
      (η.app (op x)).toFunctor.map (ρ_ f).inv ≫ (η.naturality f.op).hom.toNatTrans.app (𝟙 a) :=
  rfl

/-- Reconstruction is isomorphic to the original strong transformation. -/
def yonedaReconstruction (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (η : yoneda₀ a ⟶ F) :
    η ≅ yonedaInverseObj a F ((yonedaEvaluation a F).obj η) :=
  StrongTrans.isoMk (yonedaReconstructionApp a F η) (by
    intro x y f
    cases x with
    | op x =>
      cases y with
      | op y =>
        ext (k : x ⟶ a)
        let z : F.obj (op a) := (η.app (op a)).toFunctor.obj (𝟙 a)
        let X : (x ⟶ a) ⥤ F.obj (op x) := (η.app (op x)).toFunctor
        let Y : (y ⟶ a) ⥤ F.obj (op y) := (η.app (op y)).toFunctor
        have coh : (ρ_ (f.unop ≫ k)).inv ≫ (α_ f.unop k (𝟙 a)).hom =
            f.unop ◁ (ρ_ k).inv := by bicategory
        let n : Y.obj (f.unop ≫ k) ⟶ (F.map f).toFunctor.obj (X.obj k) :=
          (η.naturality f).hom.toNatTrans.app k
        let n' : Y.obj (f.unop ≫ (k ≫ 𝟙 a)) ⟶
            (F.map f).toFunctor.obj (X.obj (k ≫ 𝟙 a)) :=
          (η.naturality f).hom.toNatTrans.app (k ≫ 𝟙 a)
        have eq : (η.naturality (f.unop ≫ k).op).hom.toNatTrans.app (𝟙 a) ≫
            (F.mapComp k.op f).hom.toNatTrans.app z =
          Y.map (α_ f.unop k (𝟙 a)).hom ≫ (𝟙 _ ≫
            (η.naturality f).hom.toNatTrans.app (k ≫ 𝟙 a) ≫ (𝟙 _ ≫
            (F.map f).toFunctor.map ((η.naturality k.op).hom.toNatTrans.app (𝟙 a)) ≫ 𝟙 _)) :=
          congr(($(η.naturality_comp k.op f)).toNatTrans.app (𝟙 a))
        simp only [Category.id_comp, Category.comp_id] at eq
        have nat : Y.map (f.unop ◁ (ρ_ k).inv) ≫ n' =
          n ≫ (F.map f).toFunctor.map (X.map (ρ_ k).inv) :=
          (η.naturality f).hom.toNatTrans.naturality (ρ_ k).inv
        -- rewrite by `eq`, merge the unitor with the associator by `coh`, then `nat`
        exact (Category.assoc _ _ _).trans ((Y.map (ρ_ (f.unop ≫ k)).inv ≫= eq).trans
          ((Category.assoc _ _ _).symm.trans
            ((((Y.map_comp _ _).symm.trans (Y.congr_map coh)) =≫ _).trans
              ((Category.assoc _ _ _).symm.trans ((nat =≫ _).trans ((Category.assoc _ _ _).trans
                (n ≫= ((F.map f).toFunctor.map_comp _ _).symm))))))))

/-- Evaluation and reconstruction are naturally isomorphic to the identity. -/
def yonedaEvaluationInverse (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    𝟭 (yoneda₀ a ⟶ F) ≅ yonedaEvaluation a F ⋙ yonedaInverse a F :=
  NatIso.ofComponents (yonedaReconstruction a F) (by
    intro η θ Γ
    ext x k
    cases x with
    | op x =>
      let E : (x ⟶ a) ⥤ F.obj (op x) := (η.app (op x)).toFunctor
      let T : (x ⟶ a) ⥤ F.obj (op x) := (θ.app (op x)).toFunctor
      let z := (η.app (op a)).toFunctor.obj (𝟙 a)
      let z' := (θ.app (op a)).toFunctor.obj (𝟙 a)
      let m : E.obj k ⟶ T.obj k := Γ.as.app (op x) |>.toNatTrans.app k
      let m' : E.obj (k ≫ 𝟙 a) ⟶ T.obj (k ≫ 𝟙 a) :=
        Γ.as.app (op x) |>.toNatTrans.app (k ≫ 𝟙 a)
      let p : E.obj (k ≫ 𝟙 a) ⟶ (F.map k.op).toFunctor.obj z :=
        (η.naturality k.op).hom.toNatTrans.app (𝟙 a)
      let q : T.obj (k ≫ 𝟙 a) ⟶ (F.map k.op).toFunctor.obj z' :=
        (θ.naturality k.op).hom.toNatTrans.app (𝟙 a)
      let r : z ⟶ z' := Γ.as.app (op a) |>.toNatTrans.app (𝟙 a)
      have nat : E.map (ρ_ k).inv ≫ m' = m ≫ T.map (ρ_ k).inv :=
        (Γ.as.app (op x)).toNatTrans.naturality (ρ_ k).inv
      have eq := congr(($(Γ.as.naturality k.op)).toNatTrans.app (𝟙 a))
      -- slide `m` back along the unitor by `nat`, then through the square `eq`
      exact (Category.assoc _ _ _).symm.trans ((nat.symm =≫ q).trans ((Category.assoc _ _ _).trans
        ((E.map (ρ_ k).inv ≫= eq).trans (Category.assoc _ _ _).symm))))


/-- Evaluating the inverse construction recovers the chosen object. -/
def yonedaInverseEvaluation (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    yonedaInverse a F ⋙ yonedaEvaluation a F ≅ 𝟭 (F.obj (op a)) :=
  NatIso.ofComponents (fun z => (Cat.Hom.toNatIso (F.mapId (op a))).app z) (by
    intro z z' t
    exact (F.mapId (op a)).hom.toNatTrans.naturality t)

/-- The bicategorical Yoneda lemma: evaluation at the identity is an equivalence. -/
def yonedaEquivalence (a : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) : (yoneda₀ a ⟶ F) ≌ F.obj (op a) :=
  Equivalence.mk (yonedaEvaluation a F) (yonedaInverse a F)
    (yonedaEvaluationInverse a F) (yonedaInverseEvaluation a F)

/-- Evaluation after the Yoneda map is naturally isomorphic to the identity. -/
def yonedaEvaluationPostcomp (a b : B) :
    yoneda.mapFunctor a b ⋙ yonedaEvaluation a (yoneda₀ b) ≅ 𝟭 (a ⟶ b) :=
  NatIso.ofComponents (fun f => λ_ f) (by
    intro X Y η
    exact leftUnitor_naturality η)
/-- The Yoneda pseudofunctor is locally an equivalence. -/
theorem yoneda_mapFunctor_isEquivalence (a b : B) : (yoneda.mapFunctor a b).IsEquivalence := by
  have he : (yonedaEvaluation a (yoneda₀ b)).IsEquivalence :=
    (yonedaEquivalence a (yoneda₀ b)).isEquivalence_functor
  have hc : (yoneda.mapFunctor a b ⋙ yonedaEvaluation a (yoneda₀ b)).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso (yonedaEvaluationPostcomp a b)).mpr
      (Functor.isEquivalence_refl (C := a ⟶ b))
  exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (yoneda.mapFunctor a b)
    (yonedaEvaluation a (yoneda₀ b)) he hc

end CategoryTheory.Bicategory
