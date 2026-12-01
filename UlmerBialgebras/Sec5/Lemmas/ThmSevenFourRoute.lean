module

public import UlmerBialgebras.Implicit.DoctrinalBicat
public import UlmerBialgebras.Sec5.Lemmas.BiDenseBridge
public import UlmerBialgebras.Sec5.Lemmas.MateNat
public import UlmerBialgebras.Sec7.Density.ACotensorAdjoint
public import UlmerBialgebras.Sec3.Models.CatPIE
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# The compatible family of left adjoints, through `laxTrans_adjunction`

The local data of Theorem 7.4 lifts to a lax transformation. This file shows how, in any
bicategory `K`.

Take `g : d ⟶ c` such that every `K(x, g)`, `x ∈ A`, is a right adjoint, and the mates of the
left adjoints are invertible. Their invertibility is the paper's oplax-comparison hom-set
argument (`leftMateHomEquiv`, `leftMateHomEquiv_apply`): the right Kan extension in `d`, the
local adjunction at the codomain, preservation of the Kan extension, and the local adjunction
at the domain supply four bijections. Here cotensor universality is precisely the right Kan
extension universal property.

Then `laxTrans_adjunction` (Houston, Proposition 2.35, in Mathlib's notions) lifts the
adjunctions `L_x ⊣ K(x, g)` of the local data to an adjunction `τ ⊣ K(−, g)` of lax
transformations between the restricted representables `K(ι−, c)` and `K(ι−, d)` on the full
sub-bicategory spanned by `A`. The naturality cells of `τ` are the inverse mates, so `τ` is a
strong transformation, and its coherence is the pseudonaturality of the family `(L_x)`, which
yields the `ALeftAdjointFamily` of the proof of Theorem 7.4.

## Main results

* `UlmerBialgebras.Paper.strongTransToLax`, `UlmerBialgebras.Paper.laxTransToStrong`: a strong
  transformation of pseudofunctors as a lax one, and a lax one with invertible naturality cells
  as a strong one.
* `UlmerBialgebras.Paper.mate_postcompLax_app`: the mates of `K(−, g)` are the comparisons of the
  left adjoints.
* `UlmerBialgebras.Paper.nonempty_aLeftAdjointFamily`: under these hypotheses, the left adjoints
  form a compatible family of left adjoints.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 7.4
  and Example 3.12
* [R. Houston, *Linear Logic without Units*][houstonLinearLogicUnits2013], Proposition 2.35
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace UlmerBialgebras.Paper

open CategoryTheory Bicategory Opposite BiDenseBridge Pseudofunctor StrongTrans

/-! ## Strong and lax transformations of pseudofunctors -/

section StrongLax

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : Pseudofunctor B C}

/-- A strong transformation of pseudofunctors, as a lax transformation: its naturality cells are
the inverses of the strong naturality isomorphisms. -/
def strongTransToLax (η : Pseudofunctor.StrongTrans F G) : Lax.LaxTrans F.toLax G.toLax where
  app := η.app
  naturality f := (η.naturality f).inv
  naturality_naturality θ := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact η.naturality_naturality θ
  naturality_id a := by
    simp only [Pseudofunctor.toLax_mapId]
    rw [Iso.comp_inv_eq, ← cancel_mono (η.app a ◁ (G.mapId a).hom), Category.assoc,
      Category.assoc, η.naturality_id a]
    simp
  naturality_comp f g := by
    simp only [Pseudofunctor.toLax_mapComp]
    rw [Iso.comp_inv_eq, ← cancel_mono (η.app _ ◁ (G.mapComp f g).hom)]
    simp

/-- A lax transformation of pseudofunctors with invertible naturality cells, as a strong
transformation: its naturality isomorphisms are the inverses of the lax naturality cells. -/
noncomputable def laxTransToStrong (τ : Lax.LaxTrans F.toLax G.toLax)
    [∀ {a b : B} (f : a ⟶ b), IsIso (τ.naturality f)] : Pseudofunctor.StrongTrans F G where
  app := τ.app
  naturality f := (asIso (τ.naturality f)).symm
  naturality_naturality η := by
    simp only [Iso.symm_hom, asIso_inv]
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact τ.naturality_naturality η
  naturality_id a := by
    have h := τ.naturality_id a
    simp only [Pseudofunctor.toLax_mapId] at h
    simp only [Iso.symm_hom, asIso_inv]
    rw [IsIso.inv_comp_eq, ← cancel_epi (τ.app a ◁ (G.mapId a).inv), reassoc_of% h]
    simp
  naturality_comp f g := by
    have h := τ.naturality_comp f g
    simp only [Pseudofunctor.toLax_mapComp] at h
    simp only [Iso.symm_hom, asIso_inv]
    rw [IsIso.inv_comp_eq, ← cancel_epi (τ.app _ ◁ (G.mapComp f g).inv), reassoc_of% h]
    simp

end StrongLax

/-- A 2-cell of `Cat` whose components are invertible is invertible. -/
lemma cat_isIso_of_app {X Y : Cat.{w, v}} {F G : X ⟶ Y} (α : F ⟶ G)
    (h : ∀ x, IsIso (α.toNatTrans.app x)) : IsIso α := by
  have : IsIso α.toNatTrans := NatIso.isIso_of_isIso_app _
  exact ⟨⟨⟨inv α.toNatTrans⟩, by ext x; simp, by ext x; simp⟩⟩

/-! ## Post-composition with `g` and its local left adjoints -/

variable {Obj : Type u} [Bicategory.{w, v} Obj] {A : ObjectProperty Obj}
  {c d : AsBicat Obj} {g : d ⟶ c}

variable (A g) in
/-- Post-composition with `g`, `K(−, g) : K(ι−, d) ⇒ K(ι−, c)`, as a lax transformation of the
restricted representables. -/
noncomputable abbrev postcompLax : Lax.LaxTrans (R A d).toLax (R A c).toLax :=
  strongTransToLax ((Φ A d c).obj g)

variable (hrep : ∀ ⦃x : Obj⦄, A x → (postcomp x g).IsRightAdjoint)

/-- The chosen left adjoint `L_x` of `K(x, g)`, as a 1-cell of `Cat`. -/
noncomputable abbrev repLeftAdjCat (a : (FullSubBicat A)ᵒᵖ) : (R A c).obj a ⟶ (R A d).obj a :=
  (repLeftAdjoint hrep a.unop.2).toCatHom

/-- The adjunction `L_x ⊣ K(x, g)` in `Cat`. -/
noncomputable def repAdjCat (a : (FullSubBicat A)ᵒᵖ) :
    Bicategory.Adjunction (repLeftAdjCat hrep a) ((postcompLax A g).app a) :=
  (repLeftAdjunction hrep a.unop.2 : _ ⊣ ((postcompLax A g).app a).toFunctor).toCat

/-- **The mates of `K(−, g)` are the comparisons of the left adjoints**: the component at `k` of
the mate of the naturality cell of `K(−, g)` at `f : a ⟶ b` is `leftMateApp`. -/
lemma mate_postcompLax_app {a b : (FullSubBicat A)ᵒᵖ} (f : a ⟶ b) (k : (a.unop.1 : Obj) ⟶ c) :
    ((Bicategory.mateEquiv (repAdjCat hrep a) (repAdjCat hrep b)).symm
        ((postcompLax A g).naturality f)).toNatTrans.app k =
      leftMateApp (repLeftAdjunction hrep b.unop.2) (repLeftAdjunction hrep a.unop.2)
        f.unop.hom k := by
  apply leftMateApp_uniq
  have h := congr(($(unit_mateEquiv_symm (repAdjCat hrep a) (repAdjCat hrep b)
    ((postcompLax A g).naturality f))).toNatTrans.app k)
  simp only [AsBicat.leftUnitor_inv, AsBicat.rightUnitor_inv, AsBicat.associator_hom,
    AsBicat.associator_inv, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerRight_toNatTrans, Cat.whiskerLeft_toNatTrans,
    toLax_toPrelaxFunctor, Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor] at h
  exact h.symm

/-- **The local adjunctions lift to a compatible family of left adjoints**, through
`laxTrans_adjunction`. -/
theorem nonempty_aLeftAdjointFamily (hrep : ∀ ⦃x : Obj⦄, A x → (postcomp x g).IsRightAdjoint)
    (hd : IsACotensored A d) (hg : RespectsACotensors A g) : Nonempty (ALeftAdjointFamily A g) := by
  -- The mates of the naturality cells of `K(−, g)` are invertible (`hd`, `hg`), so the lax
  -- adjunction gives a lax transformation `τ` of left adjoints with the inverse cells.
  have : ∀ {a b : (FullSubBicat A)ᵒᵖ} (f : a ⟶ b), IsIso
      ((Bicategory.mateEquiv (repAdjCat hrep a) (repAdjCat hrep b)).symm
        ((postcompLax A g).naturality f)) := fun {a b} f =>
    cat_isIso_of_app _ fun k => (mate_postcompLax_app hrep f k).symm ▸
      isIso_leftMateApp _ _ b.unop.2 a.unop.2 hd hg k
  obtain ⟨τ, happ, hnat, -⟩ :=
    laxTrans_adjunction (postcompLax A g) (repLeftAdjCat hrep) (repAdjCat hrep)
  revert happ hnat
  obtain ⟨app, nat, nat_nat, nat_id, nat_comp⟩ := τ
  intro happ hnat
  obtain rfl : app = repLeftAdjCat hrep := funext happ
  replace hnat : ∀ {a b : (FullSubBicat A)ᵒᵖ} (f : a ⟶ b), nat f =
      inv ((Bicategory.mateEquiv (repAdjCat hrep a) (repAdjCat hrep b)).symm
        ((postcompLax A g).naturality f)) := fun f => eq_of_heq (hnat f)
  have : ∀ {a b : (FullSubBicat A)ᵒᵖ} (f : a ⟶ b), IsIso (nat f) := fun f => by
    rw [hnat f]
    infer_instance
  -- `τ` is a strong transformation, and so a pseudonatural family, whose comparisons are the
  -- mates; their compatibility with the units is the defining property of the mates.
  let P := ofStrongTrans (laxTransToStrong ⟨repLeftAdjCat hrep, nat, nat_nat, nat_id, nat_comp⟩)
  refine ⟨⟨P.toAHomFamily, fun x hx => repLeftAdjunction hrep hx, fun x y hx hy u k => ?_⟩⟩
  have hm : (P.nat hx hy u).hom.app k =
      leftMateApp (repLeftAdjunction hrep hx) (repLeftAdjunction hrep hy) u k := by
    have h0 : (P.nat hx hy u).hom.app k = (inv (nat (hm hx hy u).op)).toNatTrans.app k := rfl
    simp only [h0, hnat, IsIso.inv_inv]
    exact mate_postcompLax_app hrep (hm hx hy u).op k
  rw [hm]
  exact leftMateApp_unit (repLeftAdjunction hrep hx) (repLeftAdjunction hrep hy) k

end UlmerBialgebras.Paper
