module

public import UlmerBialgebras.Paper.Sec3DefsLoc
public import UlmerBialgebras.Paper.Sec6DefsLoc
public import UlmerBialgebras.Models.WithInverses

/-!
# The morphisms of `Σ_SMon`-models need only four compatibilities

`Σ_SMon` (Examples 3.19) lists both directions of the associator and of the unitors as
transformation symbols, so a lax morphism of `Σ_SMon`-models carries seven compatibilities. Between
symmetric monoidal categories the three for the inverses follow from the others: a lax morphism of
`Σ_SMon`-models is the same as a lax morphism of models of `Σ_SMon₀` (`SigEx.smonSig₀`), which
keeps only the associator, the unitors and the symmetry. The same holds for oplax morphisms.

`Σ_SMon₀` is the restriction of `Σ_SMon` (`UlmerBialgebras.TwoSig.restrict`) to these four symbols,
and `Loc.smonModel₀ C` the restriction of `Loc.smonModel C`. Forgetting the three compatibilities is
`UlmerBialgebras.LaxMor.restrict`; the converse inverts the compatibility with the associator and
with the unitors, since in `smonModel` the cells of the inverse symbols are the inverses of the
cells of the symbols.

## Main results

* `UlmerBialgebras.SigEx.smonSig₀`: `Σ_SMon` without `assocInv`, `lunitInv` and `runitInv`.
* `UlmerBialgebras.Paper.Loc.smonModel₀`: a symmetric monoidal category as a `Σ_SMon₀`-model.
* `UlmerBialgebras.Paper.Loc.smonLaxMorEquiv₀`: the lax morphisms of `Σ_SMon`-models are those of
  the `Σ_SMon₀`-models.
* `UlmerBialgebras.Paper.Loc.smonOplaxMorEquiv₀`: the same for oplax morphisms.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 3.10, Examples 3.19
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u w v

namespace UlmerBialgebras

open CategoryTheory

namespace SigEx

/-- The transformation symbols of `Σ_SMon` other than the inverses: the associator, the two
unitors and the symmetry. -/
inductive SMonTr₀ | assoc | lunit | runit | sym
  deriving DecidableEq

/-- The symbols of `SMonTr₀` as symbols of `Σ_SMon`. -/
def SMonTr₀.toSMonTr : SMonTr₀ → SMonTr
  | .assoc => .assoc
  | .lunit => .lunit
  | .runit => .runit
  | .sym => .sym

/-- `Σ_SMon` without `assocInv`, `lunitInv` and `runitInv`. -/
abbrev smonSig₀ : TwoSig := smonSig.restrict SMonTr₀.toSMonTr

end SigEx

section OfRestrict

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]
  [HasChosenFinProducts.{u, v, w} Obj] {Sg : TwoSig} {T : Type*} (ι : T → Sg.Tr)
  {M N : Model Sg Obj}

/-- A lax morphism of the restricted models is compatible with the symbols in the image of `ι`. -/
lemma LaxMor.tr_compat_of_restrict (G : LaxMor (M.restrict ι) (N.restrict ι)) (a : T) :
    (N.trAt (ι a) (fun i => (M.Pctx (ι a)).π i ≫ G.cell (Sg.trt (ι a) i))) ≫
        (LaxData.mk (M := M.toPreModel) (N := N.toPreModel) G.cell G.str).eta
          (M.Pctx (ι a)).π (Sg.trtgt (ι a))
      = (LaxData.mk (M := M.toPreModel) (N := N.toPreModel) G.cell G.str).eta
          (M.Pctx (ι a)).π (Sg.trsrc (ι a)) ≫ (M.tr (ι a) ▷ G.cell (Sg.trty (ι a))) := by
  have h := G.tr_compat a
  rw [show G.toLaxData = (LaxData.mk (M := M.toPreModel) (N := N.toPreModel) G.cell G.str).restrict
      ι from rfl, Model.restrict_trAt ι N a, LaxData.restrict_eta ι _ _ (Sg.trtgt (ι a)),
    LaxData.restrict_eta ι _ _ (Sg.trsrc (ι a))] at h
  simp only [Model.restrict, Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    Category.assoc, eqToHom_trans_assoc] at h
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, cancel_epi] at h
  simp only [← Category.assoc] at h
  exact (cancel_mono _).1 h

/-- An oplax morphism of the restricted models is compatible with the symbols in the image of
`ι`. -/
lemma OplaxMor.tr_compat_of_restrict (G : OplaxMor (M.restrict ι) (N.restrict ι)) (a : T) :
    (M.tr (ι a) ▷ G.cell (Sg.trty (ι a))) ≫
        (OplaxData.mk (M := M.toPreModel) (N := N.toPreModel) G.cell G.str).eta
          (M.Pctx (ι a)).π (Sg.trtgt (ι a))
      = (OplaxData.mk (M := M.toPreModel) (N := N.toPreModel) G.cell G.str).eta
          (M.Pctx (ι a)).π (Sg.trsrc (ι a)) ≫
        (N.trAt (ι a) (fun i => (M.Pctx (ι a)).π i ≫ G.cell (Sg.trt (ι a) i))) := by
  have h := G.tr_compat a
  rw [show G.toOplaxData =
      (OplaxData.mk (M := M.toPreModel) (N := N.toPreModel) G.cell G.str).restrict ι from rfl,
    Model.restrict_trAt ι N a, OplaxData.restrict_eta ι _ _ (Sg.trtgt (ι a)),
    OplaxData.restrict_eta ι _ _ (Sg.trsrc (ι a))] at h
  simp only [Model.restrict, Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    Category.assoc, eqToHom_trans_assoc] at h
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, cancel_epi] at h
  simp only [← Category.assoc] at h
  exact (cancel_mono _).1 h

end OfRestrict

namespace Paper.Loc

open MonoidalCategory

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A symmetric monoidal category as a model of `Σ_SMon₀`. -/
abbrev smonModel₀ : Model SigEx.smonSig₀ Cat.{v, u} :=
  (smonModel C).restrict SigEx.SMonTr₀.toSMonTr

/-- The cell of `assocInv` is the inverse of the cell of `assoc`. -/
lemma smonCell_assoc_hom_inv : smonCell C .assoc ≫ smonCell C .assocInv = 𝟙 _ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Iso.hom_inv_id _))

/-- The cell of `lunitInv` is the inverse of the cell of `lunit`. -/
lemma smonCell_lunit_hom_inv : smonCell C .lunit ≫ smonCell C .lunitInv = 𝟙 _ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Iso.hom_inv_id _))

/-- The cell of `runitInv` is the inverse of the cell of `runit`. -/
lemma smonCell_runit_hom_inv : smonCell C .runit ≫ smonCell C .runitInv = 𝟙 _ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Iso.hom_inv_id _))

/-- The cell of `assocInv` is the inverse of the cell of `assoc`, the other way round. -/
lemma smonCell_assoc_inv_hom : smonCell C .assocInv ≫ smonCell C .assoc = 𝟙 _ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Iso.inv_hom_id _))

/-- The cell of `lunitInv` is the inverse of the cell of `lunit`, the other way round. -/
lemma smonCell_lunit_inv_hom : smonCell C .lunitInv ≫ smonCell C .lunit = 𝟙 _ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Iso.inv_hom_id _))

/-- The cell of `runitInv` is the inverse of the cell of `runit`, the other way round. -/
lemma smonCell_runit_inv_hom : smonCell C .runitInv ≫ smonCell C .runit = 𝟙 _ :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => Iso.inv_hom_id _))

/-- A commutative square stays commutative when two opposite sides are replaced by inverses. -/
lemma comp_eq_comp_of_inverse {𝒞 : Type*} [Category 𝒞] {A B C D : 𝒞} {X : A ⟶ B} {X' : B ⟶ A}
    {Y : C ⟶ D} {Y' : D ⟶ C} {f : B ⟶ D} {g : A ⟶ C} (hX : X' ≫ X = 𝟙 B) (hY : Y ≫ Y' = 𝟙 C)
    (h : X ≫ f = g ≫ Y) : X' ≫ g = f ≫ Y' := by
  calc X' ≫ g = X' ≫ (g ≫ Y) ≫ Y' := by rw [Category.assoc, hY, Category.comp_id]
    _ = f ≫ Y' := by rw [← h, ← Category.assoc, ← Category.assoc, hX, Category.id_comp]

/-- At any environment, the cell of `assoc` followed by the cell of `assocInv` is the identity. -/
lemma smon_trAt_assoc_assocInv {x : Cat.{v, u}}
    (ρ : ∀ i, x ⟶ (smonModel C).obj (SigEx.smonSig.trt .assoc i)) :
    (smonModel C).trAt .assoc ρ ≫ (smonModel C).trAt .assocInv ρ = 𝟙 _ := by
  simp only [Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [eqToHom_refl, Category.id_comp, ← Bicategory.whiskerLeft_comp_assoc,
    show (smonModel C).tr .assoc ≫ (smonModel C).tr .assocInv = 𝟙 _ from smonCell_assoc_hom_inv C]
  simp

/-- At any environment, the cell of `assocInv` followed by the cell of `assoc` is the identity. -/
lemma smon_trAt_assocInv_assoc {x : Cat.{v, u}}
    (ρ : ∀ i, x ⟶ (smonModel C).obj (SigEx.smonSig.trt .assocInv i)) :
    (smonModel C).trAt .assocInv ρ ≫ (smonModel C).trAt .assoc ρ = 𝟙 _ := by
  simp only [Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [eqToHom_refl, Category.id_comp, ← Bicategory.whiskerLeft_comp_assoc,
    show (smonModel C).tr .assocInv ≫ (smonModel C).tr .assoc = 𝟙 _ from smonCell_assoc_inv_hom C]
  simp

/-- At any environment, the cell of `lunit` followed by the cell of `lunitInv` is the identity. -/
lemma smon_trAt_lunit_lunitInv {x : Cat.{v, u}}
    (ρ : ∀ i, x ⟶ (smonModel C).obj (SigEx.smonSig.trt .lunit i)) :
    (smonModel C).trAt .lunit ρ ≫ (smonModel C).trAt .lunitInv ρ = 𝟙 _ := by
  simp only [Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [eqToHom_refl, Category.id_comp, ← Bicategory.whiskerLeft_comp_assoc,
    show (smonModel C).tr .lunit ≫ (smonModel C).tr .lunitInv = 𝟙 _ from smonCell_lunit_hom_inv C]
  simp

/-- At any environment, the cell of `lunitInv` followed by the cell of `lunit` is the identity. -/
lemma smon_trAt_lunitInv_lunit {x : Cat.{v, u}}
    (ρ : ∀ i, x ⟶ (smonModel C).obj (SigEx.smonSig.trt .lunitInv i)) :
    (smonModel C).trAt .lunitInv ρ ≫ (smonModel C).trAt .lunit ρ = 𝟙 _ := by
  simp only [Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [eqToHom_refl, Category.id_comp, ← Bicategory.whiskerLeft_comp_assoc,
    show (smonModel C).tr .lunitInv ≫ (smonModel C).tr .lunit = 𝟙 _ from smonCell_lunit_inv_hom C]
  simp

/-- At any environment, the cell of `runit` followed by the cell of `runitInv` is the identity. -/
lemma smon_trAt_runit_runitInv {x : Cat.{v, u}}
    (ρ : ∀ i, x ⟶ (smonModel C).obj (SigEx.smonSig.trt .runit i)) :
    (smonModel C).trAt .runit ρ ≫ (smonModel C).trAt .runitInv ρ = 𝟙 _ := by
  simp only [Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [eqToHom_refl, Category.id_comp, ← Bicategory.whiskerLeft_comp_assoc,
    show (smonModel C).tr .runit ≫ (smonModel C).tr .runitInv = 𝟙 _ from smonCell_runit_hom_inv C]
  simp

/-- At any environment, the cell of `runitInv` followed by the cell of `runit` is the identity. -/
lemma smon_trAt_runitInv_runit {x : Cat.{v, u}}
    (ρ : ∀ i, x ⟶ (smonModel C).obj (SigEx.smonSig.trt .runitInv i)) :
    (smonModel C).trAt .runitInv ρ ≫ (smonModel C).trAt .runit ρ = 𝟙 _ := by
  simp only [Model.trAt_eq_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [eqToHom_refl, Category.id_comp, ← Bicategory.whiskerLeft_comp_assoc,
    show (smonModel C).tr .runitInv ≫ (smonModel C).tr .runit = 𝟙 _ from smonCell_runit_inv_hom C]
  simp

end

section Mor

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- Whiskering preserves a pair of inverse 2-cells. -/
lemma whiskerRight_comp_eq_id {B : Type*} [Bicategory B] {a b c : B} {f g : a ⟶ b} {η : f ⟶ g}
    {θ : g ⟶ f} (h : η ≫ θ = 𝟙 f) (k : b ⟶ c) : (η ▷ k) ≫ (θ ▷ k) = 𝟙 _ := by
  rw [← Bicategory.comp_whiskerRight, h, Bicategory.id_whiskerRight]

/-- A lax morphism of `Σ_SMon₀`-models is a lax morphism of `Σ_SMon`-models: the compatibilities
with the inverse symbols are those with the symbols, inverted. -/
def smonLaxMorOf₀ (G : LaxMor (smonModel₀ C) (smonModel₀ D)) :
    LaxMor (smonModel C) (smonModel D) where
  cell := G.cell
  str := G.str
  tr_compat b := by
    cases b
    · exact G.tr_compat_of_restrict _ .assoc
    · exact comp_eq_comp_of_inverse (smon_trAt_assocInv_assoc D _)
        (whiskerRight_comp_eq_id (smonCell_assoc_hom_inv C) _) (G.tr_compat_of_restrict _ .assoc)
    · exact G.tr_compat_of_restrict _ .lunit
    · exact comp_eq_comp_of_inverse (smon_trAt_lunitInv_lunit D _)
        (whiskerRight_comp_eq_id (smonCell_lunit_hom_inv C) _) (G.tr_compat_of_restrict _ .lunit)
    · exact G.tr_compat_of_restrict _ .runit
    · exact comp_eq_comp_of_inverse (smon_trAt_runitInv_runit D _)
        (whiskerRight_comp_eq_id (smonCell_runit_hom_inv C) _) (G.tr_compat_of_restrict _ .runit)
    · exact G.tr_compat_of_restrict _ .sym

/-- **The lax morphisms of `Σ_SMon`-models are the lax morphisms of `Σ_SMon₀`-models**, with the
same 1-cells and structure 2-cells: the compatibilities with `assocInv`, `lunitInv` and
`runitInv` follow from the others. -/
def smonLaxMorEquiv₀ :
    LaxMor (smonModel C) (smonModel D) ≃ LaxMor (smonModel₀ C) (smonModel₀ D) where
  toFun F := F.restrict _
  invFun := smonLaxMorOf₀
  left_inv _ := rfl
  right_inv _ := rfl

/-- An oplax morphism of `Σ_SMon₀`-models is an oplax morphism of `Σ_SMon`-models. -/
def smonOplaxMorOf₀ (G : OplaxMor (smonModel₀ C) (smonModel₀ D)) :
    OplaxMor (smonModel C) (smonModel D) where
  cell := G.cell
  str := G.str
  tr_compat b := by
    cases b
    · exact G.tr_compat_of_restrict _ .assoc
    · exact comp_eq_comp_of_inverse (whiskerRight_comp_eq_id (smonCell_assoc_inv_hom C) _)
        (smon_trAt_assoc_assocInv D _) (G.tr_compat_of_restrict _ .assoc)
    · exact G.tr_compat_of_restrict _ .lunit
    · exact comp_eq_comp_of_inverse (whiskerRight_comp_eq_id (smonCell_lunit_inv_hom C) _)
        (smon_trAt_lunit_lunitInv D _) (G.tr_compat_of_restrict _ .lunit)
    · exact G.tr_compat_of_restrict _ .runit
    · exact comp_eq_comp_of_inverse (whiskerRight_comp_eq_id (smonCell_runit_inv_hom C) _)
        (smon_trAt_runit_runitInv D _) (G.tr_compat_of_restrict _ .runit)
    · exact G.tr_compat_of_restrict _ .sym

/-- **The oplax morphisms of `Σ_SMon`-models are the oplax morphisms of `Σ_SMon₀`-models**, with
the same 1-cells and structure 2-cells. -/
def smonOplaxMorEquiv₀ :
    OplaxMor (smonModel C) (smonModel D) ≃ OplaxMor (smonModel₀ C) (smonModel₀ D) where
  toFun F := F.restrict _
  invFun := smonOplaxMorOf₀
  left_inv _ := rfl
  right_inv _ := rfl

end Mor

end Paper.Loc

end UlmerBialgebras
