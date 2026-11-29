module

public import Foundations.CategoryTheory.Bicategory.RestrictedYonedaComponents

/-!
# Bi-density along a local equivalence

Let `I : B ⥤ᵖ B'` and `G : B' ⥤ᵖ C` be pseudofunctors such that the composite `I ⋙ G` is
bi-dense in the sense of Hofstra and Karvonen, and such that `G` is locally an equivalence (each
functor `G.mapFunctor b₁ b₂ : (b₁ ⟶ b₂) ⥤ (G b₁ ⟶ G b₂)` is an equivalence of categories). Then
`G` is bi-dense.

The restricted Yoneda functor of `I ⋙ G` factors, definitionally, as the restricted Yoneda
functor of `G` followed by restriction along `I` of transformations between restricted
representables (`restrictedYonedaFunctor_comp_restrictFunctor`). We show that this restriction
is fully faithful; the theorem then follows by two-out-of-three.

* Faithfulness: a 2-cell of `C(G b', d)` is determined by its whiskerings with all
  `y : G (I a) ⟶ G b'` (bi-density of `I ⋙ G`), and each such `y` is isomorphic to some `G g`.
* Fullness: given a modification `Δ` between the restrictions of `σ` and `τ`, its value at
  `b' : B'` and `x : G b' ⟶ c` is obtained by gluing the 2-cells
  `(σ-naturality at g)⁻¹ ≫ Δ (G g ≫ x) ≫ (τ-naturality at g)`, for `g : I a ⟶ b'`, along the
  restricted Yoneda functor of `I ⋙ G` at `(G b', d)` (`BiDenseComp.lift`).

## Main results

* `CategoryTheory.Pseudofunctor.restrictFunctor`: restriction along `I` of transformations
  between pseudofunctors of the form `G.op.comp P`.
* `CategoryTheory.Pseudofunctor.restrictFunctor_faithful`,
  `CategoryTheory.Pseudofunctor.restrictFunctor_full`: if `I ⋙ G` is bi-dense and `G` is locally
  essentially surjective (and locally full, for fullness), restriction along `I` of
  transformations between restricted representables is faithful (and full).
* `CategoryTheory.Pseudofunctor.isBiDense_of_comp`: if `I ⋙ G` is bi-dense and `G` is locally
  an equivalence, then `G` is bi-dense.

The hypothesis on `G` cannot be dropped, already for 1-categories: in `C = Set`, the class `{1}`
is dense; let `B'` be the discrete category on `{1, ℕ}`, `G` the inclusion of these objects and
`I` the inclusion of `1`. Then `I ⋙ G` is dense, but `G` is not dense (and not locally full).

## References

* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal
  categories in particular*][hofstraInnerAutoequivalencesGeneral2024], Definition 6.2.
-/

@[expose] public section

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

namespace CategoryTheory.Functor

variable {X Y Z : Type*} [Category X] [Category Y] [Category Z]

/-- If `Φ ⋙ R` is an equivalence and `R` is fully faithful, then `Φ` is an equivalence. -/
theorem isEquivalence_of_comp_fullyFaithful (Φ : X ⥤ Y) (R : Y ⥤ Z) [R.Full] [R.Faithful]
    [(Φ ⋙ R).IsEquivalence] : Φ.IsEquivalence := by
  have hF : Φ.Faithful := Functor.Faithful.of_comp Φ R
  have hFull : Φ.Full := ⟨fun {x y} g => ⟨(Φ ⋙ R).preimage (R.map g),
    R.map_injective (by simpa using (Φ ⋙ R).map_preimage (R.map g))⟩⟩
  have hE : Φ.EssSurj := ⟨fun y => ⟨(Φ ⋙ R).objPreimage (R.obj y),
    ⟨R.preimageIso ((Φ ⋙ R).objObjPreimageIso (R.obj y))⟩⟩⟩
  exact { }

end CategoryTheory.Functor

namespace CategoryTheory.Pseudofunctor

open _root_.CategoryTheory.Bicategory _root_.Bicategory.Opposite Opposite StrongTrans
  RestrictedYoneda

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

section Restrict

variable (I : B ⥤ᵖ B') {G : B' ⥤ᵖ C} {P Q : Cᵒᵖ ⥤ᵖ D}

/-- The identity constraints of `(I ⋙ G)ᵒᵖ ⋙ P` and `Iᵒᵖ ⋙ (Gᵒᵖ ⋙ P)` agree. -/
lemma comp_op_comp_mapId (G : B' ⥤ᵖ C) (P : Cᵒᵖ ⥤ᵖ D) (a : Bᵒᵖ) :
    ((I.comp G).op.comp P).mapId a = (I.op.comp (G.op.comp P)).mapId a := by
  ext
  let α : G.map (I.map (𝟙 a.unop)) ⟶ G.map (𝟙 (I.obj a.unop)) :=
    G.map₂ (I.mapId a.unop).hom
  let β : G.map (𝟙 (I.obj a.unop)) ⟶ 𝟙 (G.obj (I.obj a.unop)) :=
    (G.mapId (I.obj a.unop)).hom
  let κ := (P.mapId (Opposite.op (G.obj (I.obj a.unop)))).hom
  exact (P.map₂_comp (op2 α) (op2 β) =≫ κ).trans (Category.assoc _ _ _)

/-- The composition constraints of `(I ⋙ G)ᵒᵖ ⋙ P` and `Iᵒᵖ ⋙ (Gᵒᵖ ⋙ P)` agree. -/
lemma comp_op_comp_mapComp (G : B' ⥤ᵖ C) (P : Cᵒᵖ ⥤ᵖ D) {a b c : Bᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((I.comp G).op.comp P).mapComp f g = (I.op.comp (G.op.comp P)).mapComp f g := by
  ext
  let α : G.map (I.map (g.unop ≫ f.unop)) ⟶ G.map (I.map g.unop ≫ I.map f.unop) :=
    G.map₂ (I.mapComp g.unop f.unop).hom
  let β : G.map (I.map g.unop ≫ I.map f.unop) ⟶
      G.map (I.map g.unop) ≫ G.map (I.map f.unop) :=
    (G.mapComp (I.map g.unop) (I.map f.unop)).hom
  let κ := (P.mapComp (G.map (I.map f.unop)).op (G.map (I.map g.unop)).op).hom
  exact (P.map₂_comp (op2 α) (op2 β) =≫ κ).trans (Category.assoc _ _ _)

/-- Restriction along `I : B ⥤ᵖ B'` of a strong transformation `G.op.comp P ⟶ G.op.comp Q`:
the transformation `(I ⋙ G).op.comp P ⟶ (I ⋙ G).op.comp Q` with components `σ (I a)`. -/
def restrictTrans (σ : G.op.comp P ⟶ G.op.comp Q) :
    (I.comp G).op.comp P ⟶ (I.comp G).op.comp Q where
  app a := σ.app (I.op.obj a)
  naturality f := σ.naturality (I.op.map f)
  naturality_naturality θ := σ.naturality_naturality (I.op.map₂ θ)
  naturality_id a := by
    rw [comp_op_comp_mapId, comp_op_comp_mapId]
    exact (I.op.whiskerLeft σ).naturality_id a
  naturality_comp f g := by
    rw [comp_op_comp_mapComp, comp_op_comp_mapComp]
    exact (I.op.whiskerLeft σ).naturality_comp f g

variable (P Q) in
/-- Restriction along `I`, as a functor between categories of strong transformations. -/
@[simps]
def restrictFunctor :
    (G.op.comp P ⟶ G.op.comp Q) ⥤ ((I.comp G).op.comp P ⟶ (I.comp G).op.comp Q) where
  obj := restrictTrans I
  map Γ := ⟨{ app a := Γ.as.app (I.op.obj a), naturality f := Γ.as.naturality (I.op.map f) }⟩

variable (G) in
/-- The restricted Yoneda functor of `I ⋙ G` is that of `G` followed by restriction along `I`
(definitionally). -/
theorem restrictedYonedaFunctor_comp_restrictFunctor (c d : C) :
    G.restrictedYonedaFunctor c d ⋙ restrictFunctor I (yoneda.obj c) (yoneda.obj d) =
      (I.comp G).restrictedYonedaFunctor c d := rfl

end Restrict

namespace BiDenseComp

section Lift

variable {I : B ⥤ᵖ B'} (G : B' ⥤ᵖ C)

/-- A chosen preimage of a 1-cell under a locally essentially surjective pseudofunctor. -/
noncomputable def homPreimage {b₁ b₂ : B'} [(G.mapFunctor b₁ b₂).EssSurj]
    (y : G.obj b₁ ⟶ G.obj b₂) : b₁ ⟶ b₂ :=
  (G.mapFunctor b₁ b₂).objPreimage y

/-- The isomorphism `G.map (homPreimage G y) ≅ y`. -/
noncomputable def homPreimageIso {b₁ b₂ : B'} [(G.mapFunctor b₁ b₂).EssSurj]
    (y : G.obj b₁ ⟶ G.obj b₂) : G.map (homPreimage G y) ≅ y :=
  (G.mapFunctor b₁ b₂).objObjPreimageIso y

variable {G}

/-- If `I ⋙ G` is bi-dense and `G` is locally essentially surjective, then 2-cells between
1-cells `G b' ⟶ d` are determined by their whiskerings with the 1-cells `G g`, `g : I a ⟶ b'`. -/
theorem whiskerLeft_injective [(I.comp G).IsBiDense]
    [∀ a b', (G.mapFunctor (I.obj a) b').EssSurj] {b' : B'} {d : C} {u v : G.obj b' ⟶ d}
    {Γ₁ Γ₂ : u ⟶ v} (h : ∀ a (g : I.obj a ⟶ b'), G.map g ◁ Γ₁ = G.map g ◁ Γ₂) : Γ₁ = Γ₂ := by
  have := IsBiDense.isEquivalence (F := I.comp G) (G.obj b') d
  apply ((I.comp G).restrictedYonedaFunctor (G.obj b') d).map_injective
  refine modif_ext fun a (y : G.obj (I.obj a) ⟶ G.obj b') => ?_
  -- `y` is isomorphic to `G g` for a preimage `g`, so `y ◁ Γ` is conjugate to `G g ◁ Γ`
  have key (Γ : u ⟶ v) : y ◁ Γ = (homPreimageIso G y).inv ▷ u ≫
      G.map (homPreimage G y) ◁ Γ ≫ (homPreimageIso G y).hom ▷ v := by
    rw [whisker_exchange]
    simp
  exact (key Γ₁).trans ((_ ≫= h a (homPreimage G y) =≫ _).trans (key Γ₂).symm)

variable [∀ a b', (G.mapFunctor (I.obj a) b').EssSurj] [∀ a b', (G.mapFunctor (I.obj a) b').Full]
  {b' : B'} {d : C} {u v : G.obj b' ⟶ d}
  (θ : ∀ a (g : I.obj a ⟶ b'), G.map g ≫ u ⟶ G.map g ≫ v)
  (hθ : ∀ a {g g' : I.obj a ⟶ b'} (β : g ⟶ g'), G.map₂ β ▷ u ≫ θ a g' = θ a g ≫ G.map₂ β ▷ v)

/-- The extension of a family `θ a g : G g ≫ u ⟶ G g ≫ v`, indexed by `g : I a ⟶ b'`, to all
1-cells `y : G (I a) ⟶ G b'`, by transport along `homPreimageIso G y`. -/
noncomputable def liftApp (a : B) (y : G.obj (I.obj a) ⟶ G.obj b') : y ≫ u ⟶ y ≫ v :=
  (homPreimageIso G y).inv ▷ u ≫ θ a _ ≫ (homPreimageIso G y).hom ▷ v

include hθ

/-- If `θ` is natural in `g` and `G` is locally full, then `liftApp θ` is compatible with every
2-cell `G g ⟶ y`. -/
lemma whiskerRight_liftApp (a : B) {g : I.obj a ⟶ b'} {y : G.obj (I.obj a) ⟶ G.obj b'}
    (p : G.map g ⟶ y) : p ▷ u ≫ liftApp θ a y = θ a g ≫ p ▷ v := by
  let e := homPreimageIso G y
  have hp : G.map₂ ((G.mapFunctor (I.obj a) b').preimage (p ≫ e.inv)) = p ≫ e.inv :=
    (G.mapFunctor (I.obj a) b').map_preimage _
  have h := hθ a ((G.mapFunctor (I.obj a) b').preimage (p ≫ e.inv))
  rw [hp] at h
  change p ▷ u ≫ e.inv ▷ u ≫ θ a _ ≫ e.hom ▷ v = _
  rw [← comp_whiskerRight_assoc, reassoc_of% h]
  simp

/-- `liftApp θ` may be computed using any isomorphism `G g ≅ y`. -/
lemma liftApp_of_iso (a : B) {g : I.obj a ⟶ b'} {y : G.obj (I.obj a) ⟶ G.obj b'}
    (p : G.map g ≅ y) : liftApp θ a y = p.inv ▷ u ≫ θ a g ≫ p.hom ▷ v := by
  rw [← whiskerRight_liftApp θ hθ a p.hom]
  simp

/-- `liftApp θ` is natural in `y`. -/
lemma liftApp_naturality (a : B) {y y' : G.obj (I.obj a) ⟶ G.obj b'} (φ : y ⟶ y') :
    φ ▷ u ≫ liftApp θ a y' = liftApp θ a y ≫ φ ▷ v := by
  let e := homPreimageIso G y
  have h := whiskerRight_liftApp θ hθ a (e.hom ≫ φ)
  rw [liftApp_of_iso θ hθ a e, ← cancel_epi (e.hom ▷ u)]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc]
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight]

variable (hM : ∀ {a₁ a₂ : B} (f : a₁ ⟶ a₂) (g : I.obj a₂ ⟶ b'),
  θ a₁ (I.map f ≫ g) = (G.mapComp (I.map f) g).hom ▷ u ≫ (α_ _ _ _).hom ≫
    G.map (I.map f) ◁ θ a₂ g ≫ (α_ _ _ _).inv ≫ (G.mapComp (I.map f) g).inv ▷ v)

include hM

/-- The modification between the restricted representables of `I ⋙ G` defined by `liftApp θ`,
for a family `θ` natural in `g` and compatible with the 1-cells of `B`. -/
noncomputable def liftModif : ((I.comp G).restrictedYonedaFunctor (G.obj b') d).obj u ⟶
    ((I.comp G).restrictedYonedaFunctor (G.obj b') d).obj v :=
  mkModif (fun a y => liftApp θ a y) (fun a _ _ φ => liftApp_naturality θ hθ a φ)
    (fun {a₁ a₂} f (y : G.obj (I.obj a₂) ⟶ G.obj b') => by
      change liftApp θ a₁ (G.map (I.map f) ≫ y) ≫ (α_ _ _ _).hom =
        (α_ _ _ _).hom ≫ G.map (I.map f) ◁ liftApp θ a₂ y
      rw [liftApp_of_iso θ hθ a₂ (homPreimageIso G y), liftApp_of_iso θ hθ a₁
        (G.mapComp (I.map f) _ ≪≫ whiskerLeftIso (G.map (I.map f)) (homPreimageIso G y)), hM]
      simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
        comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
      bicategory)

/-- **Gluing.** If `I ⋙ G` is bi-dense and `G` is locally full and essentially surjective, a
family `θ a g : G g ≫ u ⟶ G g ≫ v` natural in `g` and compatible with the 1-cells of `B` is the
family of whiskerings of the 2-cell `lift θ hθ hM : u ⟶ v` (`whiskerLeft_lift`). -/
noncomputable def lift [(I.comp G).IsBiDense] : u ⟶ v :=
  haveI := IsBiDense.isEquivalence (F := I.comp G) (G.obj b') d
  ((I.comp G).restrictedYonedaFunctor (G.obj b') d).preimage (liftModif θ hθ hM)

/-- The whiskerings of `lift θ hθ hM` are given by `θ`. -/
lemma whiskerLeft_lift [(I.comp G).IsBiDense] (a : B) (g : I.obj a ⟶ b') :
    G.map g ◁ lift θ hθ hM = θ a g := by
  have := IsBiDense.isEquivalence (F := I.comp G) (G.obj b') d
  have h : G.map g ◁ lift θ hθ hM = liftApp θ a (G.map g) :=
    congrArg (fun M => modif M a (G.map g)) (Functor.map_preimage _ (liftModif θ hθ hM))
  rw [h, liftApp_of_iso θ hθ a (Iso.refl _)]
  simp

end Lift

section Restriction

variable {I : B ⥤ᵖ B'} {G : B' ⥤ᵖ C} {c d : C}
  {σ τ : G.op.comp (yoneda.obj c) ⟶ G.op.comp (yoneda.obj d)}

/-- The component of a modification between restricted transformations, typed in terms of the
components of the unrestricted ones. -/
def restrictModif (Δ : restrictTrans I σ ⟶ restrictTrans I τ) (a : B)
    (z : G.obj (I.obj a) ⟶ c) : obj σ (I.obj a) z ⟶ obj τ (I.obj a) z :=
  modif Δ a z

/-- Naturality of `restrictModif` in the component. -/
@[reassoc]
lemma restrictModif_naturality (Δ : restrictTrans I σ ⟶ restrictTrans I τ) (a : B)
    {z z' : G.obj (I.obj a) ⟶ c} (φ : z ⟶ z') :
    map σ (I.obj a) φ ≫ restrictModif Δ a z' = restrictModif Δ a z ≫ map τ (I.obj a) φ :=
  modif_naturality Δ a φ

/-- The modification axiom of `Δ` over the 1-cells of `B`, at a component. -/
@[reassoc]
lemma restrictModif_nat (Δ : restrictTrans I σ ⟶ restrictTrans I τ) {a₁ a₂ : B} (f : a₁ ⟶ a₂)
    (z : G.obj (I.obj a₂) ⟶ c) :
    restrictModif Δ a₁ (G.map (I.map f) ≫ z) ≫ (nat τ (I.map f) z).hom =
      (nat σ (I.map f) z).hom ≫ G.map (I.map f) ◁ restrictModif Δ a₂ z :=
  modif_nat Δ f z

/-- The modification axiom of `Δ` over the 1-cells of `B`, solved for the left-hand side. -/
lemma restrictModif_eq (Δ : restrictTrans I σ ⟶ restrictTrans I τ) {a₁ a₂ : B} (f : a₁ ⟶ a₂)
    (z : G.obj (I.obj a₂) ⟶ c) :
    restrictModif Δ a₁ (G.map (I.map f) ≫ z) = (nat σ (I.map f) z).hom ≫
      G.map (I.map f) ◁ restrictModif Δ a₂ z ≫ (nat τ (I.map f) z).inv := by
  rw [← restrictModif_nat_assoc]
  simp

/-- The components of a restricted modification. -/
lemma restrictModif_map (Γ : σ ⟶ τ) (a : B) (z : G.obj (I.obj a) ⟶ c) :
    restrictModif ((restrictFunctor I (yoneda.obj c) (yoneda.obj d)).map Γ) a z =
      modif Γ (I.obj a) z := rfl

variable (Δ : restrictTrans I σ ⟶ restrictTrans I τ)

/-- The family to be glued into the component at `(b', x)` of the extension of `Δ`:
`(σ-naturality at g)⁻¹ ≫ Δ (G g ≫ x) ≫ (τ-naturality at g)`, for `g : I a ⟶ b'`. -/
def extendFamily (b' : B') (x : G.obj b' ⟶ c) (a : B) (g : I.obj a ⟶ b') :
    G.map g ≫ obj σ b' x ⟶ G.map g ≫ obj τ b' x :=
  (nat σ g x).inv ≫ restrictModif Δ a (G.map g ≫ x) ≫ (nat τ g x).hom

/-- `extendFamily` is natural in `g`. -/
lemma extendFamily_naturality (b' : B') (x : G.obj b' ⟶ c) (a : B) {g g' : I.obj a ⟶ b'}
    (β : g ⟶ g') :
    G.map₂ β ▷ obj σ b' x ≫ extendFamily Δ b' x a g' =
      extendFamily Δ b' x a g ≫ G.map₂ β ▷ obj τ b' x := by
  simp only [extendFamily, Category.assoc, ← nat_hom_naturality₂, nat_inv_naturality₂_assoc,
    restrictModif_naturality_assoc]

/-- `extendFamily` is compatible with the 1-cells of `B`. -/
lemma extendFamily_comp (b' : B') (x : G.obj b' ⟶ c) {a₁ a₂ : B} (f : a₁ ⟶ a₂)
    (g : I.obj a₂ ⟶ b') :
    extendFamily Δ b' x a₁ (I.map f ≫ g) = (G.mapComp (I.map f) g).hom ▷ obj σ b' x ≫
      (α_ _ _ _).hom ≫ G.map (I.map f) ◁ extendFamily Δ b' x a₂ g ≫ (α_ _ _ _).inv ≫
        (G.mapComp (I.map f) g).inv ▷ obj τ b' x := by
  simp only [extendFamily, nat_comp_inv, nat_comp_hom, Category.assoc,
    restrictModif_naturality_assoc, ← map_comp_assoc]
  rw [restrictModif_eq]
  simp

variable [(I.comp G).IsBiDense] [∀ a b', (G.mapFunctor (I.obj a) b').EssSurj]
  [∀ a b', (G.mapFunctor (I.obj a) b').Full]

/-- The component at `(b', x)` of the extension of `Δ`, obtained by gluing `extendFamily`. -/
noncomputable def extendApp (b' : B') (x : G.obj b' ⟶ c) : obj σ b' x ⟶ obj τ b' x :=
  lift (I := I) (extendFamily Δ b' x) (extendFamily_naturality Δ b' x) (extendFamily_comp Δ b' x)

/-- The whiskerings of `extendApp Δ b' x` are given by `extendFamily`. -/
lemma whiskerLeft_extendApp (b' : B') (x : G.obj b' ⟶ c) (a : B) (g : I.obj a ⟶ b') :
    G.map g ◁ extendApp Δ b' x = extendFamily Δ b' x a g :=
  whiskerLeft_lift _ _ _ a g

/-- `extendApp` is natural in the component. -/
lemma extendApp_naturality (b' : B') {x x' : G.obj b' ⟶ c} (φ : x ⟶ x') :
    map σ b' φ ≫ extendApp Δ b' x' = extendApp Δ b' x ≫ map τ b' φ := by
  refine whiskerLeft_injective (I := I) fun a g => ?_
  simp only [whiskerLeft_comp, whiskerLeft_extendApp, extendFamily, Category.assoc,
    nat_inv_naturality_assoc, restrictModif_naturality_assoc, nat_hom_naturality]

/-- `extendApp` satisfies the modification axiom over the 1-cells of `B'`. -/
lemma extendApp_nat {b₁ b₂ : B'} (h : b₁ ⟶ b₂) (x : G.obj b₂ ⟶ c) :
    extendApp Δ b₁ (G.map h ≫ x) ≫ (nat τ h x).hom =
      (nat σ h x).hom ≫ G.map h ◁ extendApp Δ b₂ x := by
  refine whiskerLeft_injective (I := I) fun a g => ?_
  have e : G.map g ◁ G.map h ◁ extendApp Δ b₂ x = (α_ _ _ _).inv ≫
      (G.mapComp g h).inv ▷ obj σ b₂ x ≫ G.map (g ≫ h) ◁ extendApp Δ b₂ x ≫
        (G.mapComp g h).hom ▷ obj τ b₂ x ≫ (α_ _ _ _).hom := by
    rw [whisker_exchange_assoc]
    simp
  rw [whiskerLeft_comp, whiskerLeft_comp, e, whiskerLeft_extendApp, whiskerLeft_extendApp]
  simp only [extendFamily, nat_comp_inv, nat_comp_hom, Category.assoc,
    restrictModif_naturality_assoc, ← map_comp_assoc]
  simp

/-- On the objects `I a`, `extendApp Δ` recovers `Δ`. -/
lemma extendApp_restrict (a : B) (z : G.obj (I.obj a) ⟶ c) :
    extendApp Δ (I.obj a) z = restrictModif Δ a z := by
  have key {u v : G.obj (I.obj a) ⟶ d} (η : u ⟶ v) : η = (λ_ u).inv ≫
      (G.mapId (I.obj a)).inv ▷ u ≫ G.map (𝟙 _) ◁ η ≫ (G.mapId (I.obj a)).hom ▷ v ≫
        (λ_ v).hom := by
    rw [whisker_exchange_assoc]
    simp
  rw [key (extendApp Δ (I.obj a) z), key (restrictModif Δ a z), whiskerLeft_extendApp]
  congr 2
  simp only [extendFamily, nat_id_hom, nat_id_inv, Category.assoc,
    restrictModif_naturality_assoc, ← map_comp_assoc]
  rw [whisker_exchange_assoc]
  simp

/-- The extension of a modification `Δ` between restricted transformations. -/
noncomputable def extendModif : σ ⟶ τ :=
  mkModif (extendApp Δ) (extendApp_naturality Δ) (extendApp_nat Δ)

/-- The restriction of `extendModif Δ` is `Δ`. -/
lemma restrictFunctor_map_extendModif :
    (restrictFunctor I (yoneda.obj c) (yoneda.obj d)).map (extendModif Δ) = Δ :=
  modif_ext fun a z => extendApp_restrict Δ a z

end Restriction

end BiDenseComp

open BiDenseComp

variable {I : B ⥤ᵖ B'} {G : B' ⥤ᵖ C}

/-- If `I ⋙ G` is bi-dense and `G` is locally essentially surjective, restriction along `I` of
transformations between restricted representables of `G` is faithful. -/
theorem restrictFunctor_faithful [(I.comp G).IsBiDense]
    [∀ a b', (G.mapFunctor (I.obj a) b').EssSurj] (c d : C) :
    (restrictFunctor (G := G) I (yoneda.obj c) (yoneda.obj d)).Faithful where
  map_injective {σ τ} {Γ₁ Γ₂} h := by
    refine modif_ext fun b' x => whiskerLeft_injective (I := I) fun a g => ?_
    have hz : modif Γ₁ (I.obj a) (G.map g ≫ x) = modif Γ₂ (I.obj a) (G.map g ≫ x) := by
      simpa only [restrictModif_map] using
        congrArg (fun Γ => restrictModif Γ a (G.map g ≫ x)) h
    have e₁ := modif_nat Γ₁ g x
    rw [hz, modif_nat Γ₂ g x] at e₁
    exact ((cancel_epi _).1 e₁).symm

/-- If `I ⋙ G` is bi-dense and `G` is locally full and essentially surjective, restriction along
`I` of transformations between restricted representables of `G` is full. -/
theorem restrictFunctor_full [(I.comp G).IsBiDense] [∀ a b', (G.mapFunctor (I.obj a) b').EssSurj]
    [∀ a b', (G.mapFunctor (I.obj a) b').Full] (c d : C) :
    (restrictFunctor (G := G) I (yoneda.obj c) (yoneda.obj d)).Full where
  map_surjective Δ := ⟨extendModif Δ, restrictFunctor_map_extendModif Δ⟩

/-- **Bi-density along a local equivalence.** If `I ⋙ G` is bi-dense and `G` is locally an
equivalence (each `G.mapFunctor b₁ b₂` is an equivalence of categories), then `G` is bi-dense.

The hypothesis on `G` cannot be dropped: in `Set`, the class `{1}` is dense; for `B'` the discrete
category on `{1, ℕ}`, `G` the inclusion and `I` the inclusion of `1`, `I ⋙ G` is dense but `G`
is not. -/
theorem isBiDense_of_comp [(I.comp G).IsBiDense]
    [∀ b₁ b₂ : B', (G.mapFunctor b₁ b₂).IsEquivalence] : G.IsBiDense := by
  constructor
  intro c d
  have := restrictFunctor_full (I := I) (G := G) c d
  have := restrictFunctor_faithful (I := I) (G := G) c d
  have : (G.restrictedYonedaFunctor c d ⋙
      restrictFunctor I (yoneda.obj c) (yoneda.obj d)).IsEquivalence :=
    IsBiDense.isEquivalence (F := I.comp G) c d
  exact Functor.isEquivalence_of_comp_fullyFaithful _
    (restrictFunctor I (yoneda.obj c) (yoneda.obj d))

end CategoryTheory.Pseudofunctor
