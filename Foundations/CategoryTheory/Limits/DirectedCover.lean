module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Order.BourbakiWitt

/-!
# Colimits over a directed cover by subsets

Let `D : α ⥤ C` be a diagram indexed by a preorder `α`, with a colimit cocone `c`, and let `𝒮` be
a family of subsets of `α` which is directed under inclusion and covers `α`. Assume that the
restriction `DirectedCover.restrict D S` of `D` to each `S ∈ 𝒮` has a colimit. The colimits of the
restrictions form a diagram `DirectedCover.functor D 𝒮 : 𝒮 ⥤ C`, and `c.pt` is its colimit: a
colimit can be computed by first taking the colimits over the members of the cover, and then the
colimit of these. Mathlib's `Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.isColimit` is
the case where `𝒮` is the family of all `κ`-small `λ`-directed subsets of a `λ`-directed poset;
here `𝒮` is arbitrary, which allows families of subsets that are closed under further conditions.

## Main results

* `CategoryTheory.Limits.DirectedCover.functor D 𝒮 : 𝒮 ⥤ C`: the colimits of the restrictions
  of `D` to the members of `𝒮`;
* `CategoryTheory.Limits.DirectedCover.cocone D 𝒮 c`: the cocone with vertex `c.pt` that a cocone
  `c` on `D` induces;
* `CategoryTheory.Limits.DirectedCover.isColimitCocone`: if `c` is a colimit and `𝒮` is a directed
  cover, this cocone is a colimit.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Limits.DirectedCover

variable {C : Type u} [Category.{v} C] {α : Type w} [Preorder α]

/-- The restriction of a diagram to a subset of its index preorder. -/
abbrev restrict (D : α ⥤ C) (S : Set α) : {x : α // x ∈ S} ⥤ C :=
  (Subtype.mono_coe (· ∈ S)).functor ⋙ D

variable (D : α ⥤ C) (𝒮 : Set (Set α))
variable [∀ S : 𝒮, HasColimit (restrict D S.1)]

/-- The functor sending a member of the cover to the colimit of the corresponding
restricted diagram. -/
noncomputable def functor : 𝒮 ⥤ C where
  obj S := colimit (restrict D S.1)
  map {S T} f := colimit.desc (restrict D S.1)
    { pt := colimit (restrict D T.1)
      ι := { app := fun j => colimit.ι (restrict D T.1) ⟨j.1, (leOfHom f) j.2⟩
             naturality := fun j k g => by
               dsimp
               rw [Category.comp_id]
               exact colimit.w (restrict D T.1)
                 (homOfLE (x := (⟨j.1, (leOfHom f) j.2⟩ : {x : α // x ∈ T.1}))
                   (y := (⟨k.1, (leOfHom f) k.2⟩ : {x : α // x ∈ T.1}))
                   (show (j.1 : α) ≤ k.1 from leOfHom g)) } }
  map_id S := by refine colimit.hom_ext (fun j => ?_); simp
  map_comp {S T U} f g := by refine colimit.hom_ext (fun j => ?_); simp

/-- The transition maps of `DirectedCover.functor D 𝒮` are induced by the inclusions of
subdiagrams. -/
@[simp, reassoc]
lemma ι_functor_map {S T : 𝒮} (f : S ⟶ T) (j : {x : α // x ∈ S.1}) :
    colimit.ι (restrict D S.1) j ≫ (functor D 𝒮).map f
      = colimit.ι (restrict D T.1) ⟨j.1, (leOfHom f) j.2⟩ := by
  simp [functor]

/-- The colimit inclusion `D j ⟶ (DirectedCover.functor D 𝒮).obj S` of an index `j ∈ S`, typed at
the object of `DirectedCover.functor D 𝒮`. -/
noncomputable def ι (S : 𝒮) (j : {x : α // x ∈ S.1}) : D.obj j.1 ⟶ (functor D 𝒮).obj S :=
  colimit.ι (restrict D S.1) j

/-- The transition maps of `DirectedCover.functor D 𝒮` send the inclusion of `j ∈ S` to the
inclusion of `j ∈ T`. -/
@[reassoc (attr := simp)]
lemma ι_map {S T : 𝒮} (f : S ⟶ T) (j : {x : α // x ∈ S.1}) :
    ι D 𝒮 S j ≫ (functor D 𝒮).map f = ι D 𝒮 T ⟨j.1, (leOfHom f) j.2⟩ :=
  ι_functor_map D 𝒮 f j

/-- The inclusions into `(DirectedCover.functor D 𝒮).obj S` are compatible with the maps of
`D`. -/
@[reassoc]
lemma ι_w (S : 𝒮) {j k : {x : α // x ∈ S.1}} (g : j ⟶ k) :
    D.map (homOfLE (leOfHom g)) ≫ ι D 𝒮 S k = ι D 𝒮 S j :=
  colimit.w (restrict D S.1) g

/-- Two maps out of `(DirectedCover.functor D 𝒮).obj S` agree if they agree on every
inclusion. -/
@[ext]
lemma hom_ext {S : 𝒮} {X : C} {f g : (functor D 𝒮).obj S ⟶ X}
    (h : ∀ j, ι D 𝒮 S j ≫ f = ι D 𝒮 S j ≫ g) : f = g :=
  colimit.hom_ext h

/-- The cocone on `DirectedCover.functor D 𝒮` induced by a cocone on `D`. -/
noncomputable def cocone (c : Cocone D) : Cocone (functor D 𝒮) where
  pt := c.pt
  ι :=
    { app := fun S => colimit.desc (restrict D S.1)
        { pt := c.pt
          ι := { app := fun j => c.ι.app j.1
                 naturality := fun _ _ _ => (c.w _).trans (Category.comp_id _).symm } }
      naturality := fun _ _ f => colimit.hom_ext fun j => by
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (ι_functor_map D 𝒮 f j =≫ _).trans ?_
        refine (colimit.ι_desc _ _).trans ?_
        refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
        refine (colimit.ι_desc _ _ =≫ _).trans ?_
        exact Category.comp_id _ }

/-- The components of `DirectedCover.cocone D 𝒮 c` restrict on each subdiagram to the legs of
`c`. -/
@[simp, reassoc]
lemma ι_cocone_ι_app (c : Cocone D) (S : 𝒮) (j : {x : α // x ∈ S.1}) :
    colimit.ι (restrict D S.1) j ≫ (cocone D 𝒮 c).ι.app S = c.ι.app j.1 :=
  colimit.ι_desc _ _

/-- The components of `DirectedCover.cocone D 𝒮 c` send the inclusion of `j` to the leg of `c`
at `j`. -/
@[reassoc (attr := simp)]
lemma ι_cocone_app (c : Cocone D) (S : 𝒮) (j : {x : α // x ∈ S.1}) :
    ι D 𝒮 S j ≫ (cocone D 𝒮 c).ι.app S = c.ι.app j.1 :=
  colimit.ι_desc _ _

variable {D 𝒮}

/-- The leg of a cocone on `DirectedCover.functor D 𝒮`, precomposed with a colimit inclusion,
does not depend on the member of the cover that is used. -/
lemma ι_app_eq (hdir : ∀ S T : 𝒮, ∃ R : 𝒮, S.1 ⊆ R.1 ∧ T.1 ⊆ R.1)
    (s : Cocone (functor D 𝒮)) (j : α) (S T : 𝒮)
    (hS : j ∈ S.1) (hT : j ∈ T.1) :
    colimit.ι (restrict D S.1) ⟨j, hS⟩ ≫ s.ι.app S
      = colimit.ι (restrict D T.1) ⟨j, hT⟩ ≫ s.ι.app T := by
  obtain ⟨R, hSR, hTR⟩ := hdir S T
  have h1 : colimit.ι (restrict D S.1) ⟨j, hS⟩ ≫ s.ι.app S
      = colimit.ι (restrict D R.1) ⟨j, hSR hS⟩ ≫ s.ι.app R :=
    (ι D 𝒮 S ⟨j, hS⟩ ≫= s.w (homOfLE hSR : S ⟶ R)).symm.trans
      (ι_map_assoc D 𝒮 (homOfLE hSR) ⟨j, hS⟩ _)
  have h2 : colimit.ι (restrict D T.1) ⟨j, hT⟩ ≫ s.ι.app T
      = colimit.ι (restrict D R.1) ⟨j, hTR hT⟩ ≫ s.ι.app R :=
    (ι D 𝒮 T ⟨j, hT⟩ ≫= s.w (homOfLE hTR : T ⟶ R)).symm.trans
      (ι_map_assoc D 𝒮 (homOfLE hTR) ⟨j, hT⟩ _)
  exact h1.trans h2.symm

/-- The cocone on `D` induced by a cocone on the diagram of colimits over the cover. -/
@[simps]
noncomputable def descCocone (hcover : ∀ j : α, ∃ S : 𝒮, j ∈ S.1)
    (hdir : ∀ S T : 𝒮, ∃ R : 𝒮, S.1 ⊆ R.1 ∧ T.1 ⊆ R.1)
    (s : Cocone (functor D 𝒮)) : Cocone D where
  pt := s.pt
  ι :=
    { app := fun j => colimit.ι (restrict D (hcover j).choose.1)
        ⟨j, (hcover j).choose_spec⟩ ≫ s.ι.app (hcover j).choose
      naturality := fun j k g => by
        obtain ⟨R, hjR, hkR⟩ := hdir (hcover j).choose (hcover k).choose
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine (D.map g ≫= ι_app_eq hdir s k _ R (hcover k).choose_spec
          (hkR (hcover k).choose_spec)).trans ?_
        refine Eq.trans ?_ (ι_app_eq hdir s j _ R (hcover j).choose_spec
          (hjR (hcover j).choose_spec)).symm
        exact (Category.assoc _ _ _).symm.trans
          (colimit.w (restrict D R.1)
            (homOfLE (x := (⟨j, hjR (hcover j).choose_spec⟩ : {x : α // x ∈ R.1}))
              (y := (⟨k, hkR (hcover k).choose_spec⟩ : {x : α // x ∈ R.1}))
              (leOfHom g)) =≫ s.ι.app R) }

/-- **Colimits over a directed cover.** If a diagram indexed by a preorder has a colimit,
and `𝒮` is a family of subsets of the index preorder which is directed under inclusion and
covers it, then the colimit is also the colimit of the colimits of the restricted
diagrams. -/
noncomputable def isColimitCocone (c : Cocone D) (hc : IsColimit c)
    (hcover : ∀ j : α, ∃ S : 𝒮, j ∈ S.1)
    (hdir : ∀ S T : 𝒮, ∃ R : 𝒮, S.1 ⊆ R.1 ∧ T.1 ⊆ R.1) :
    IsColimit (cocone D 𝒮 c) where
  desc s := hc.desc (descCocone hcover hdir s)
  fac s S := hom_ext D 𝒮 fun j =>
    (ι_cocone_app_assoc D 𝒮 c S j _).trans <| (hc.fac _ j.1).trans <|
      ι_app_eq hdir s j.1 _ S (hcover j.1).choose_spec j.2
  uniq s m hm := hc.uniq (descCocone hcover hdir s) m (fun j =>
    (ι_cocone_ι_app D 𝒮 c (hcover j).choose
      ⟨j, (hcover j).choose_spec⟩ =≫ m).symm.trans
      ((Category.assoc _ _ _).trans (_ ≫= hm _)))

end CategoryTheory.Limits.DirectedCover
