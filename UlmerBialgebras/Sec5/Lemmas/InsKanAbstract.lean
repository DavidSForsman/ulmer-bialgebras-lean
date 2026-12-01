module

public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import UlmerBialgebras.Sec5.Lemmas.LeftExtColim
public import UlmerBialgebras.Sec5.Lemmas.ChainCofinality
public import UlmerBialgebras.Sec4.Lemmas.ExtensionCategories
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Left Kan extensions into an abstract inserter `Ins(f, id)` (Lemma 5.6)

Let `N` be an inserter of `f : c ⟶ c` and `𝟙 c` in a 2-category, `d : I ⟶ N.pt` and
`k : I ⟶ X`; write `A = d u`. Extensions of `d` along `k` are equivalent, over
`u_* : LE(d, k) → LE(A, k)`, to the concrete inserter of `push f, ψ^* : LE(A, k) ⥤ LE(A f, k)`,
where `ψ = d ◁ φ : A f ⟶ A` (`UlmerBialgebras.Paper.AbsKan.toIns`). The pushout step is a
`push f`-relative left adjoint of `ψ^*` (`UlmerBialgebras/Sec5/Lemmas/LeftExtColim.lean`), so the
development's `Ins.forget_isRightAdjoint_of_rel` gives the left adjoint of `u_*`, and with it the
left Kan extension of `d`.

## Main results

* `UlmerBialgebras.Paper.AbsKan.toIns`: the functor `LE(d, k) ⥤ Ins(push f, ψ^*)`.
* `UlmerBialgebras.Paper.AbsKan.isRightAdjoint_push_and_exists_initial_leftExt`: Lemma 5.6, under
  its hypotheses `u_*` has a left adjoint and `d` has a left Kan extension along `k`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Lemma 5.6 (with Lemma 4.6 (2) and Theorem 5.5 (1))
* [J. Adámek, *Free algebras and automata realizations in the language of
  categories*][Adamek1974]
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w u v

namespace UlmerBialgebras.Paper.AbsKan

open CategoryTheory Limits

variable {Obj : Type u} [Bicategory.{w, v} Obj]

section Coherence

variable {c : Obj} {f : c ⟶ c} (N : Inserter f (𝟙 c))

/-- The structure 2-cell `m u f ⟶ m u` of a 1-cell `m` into the inserter, `Inserter.phiAtId`. -/
abbrev σ {X : Obj} (m : X ⟶ N.pt) : (m ≫ N.u) ≫ f ⟶ m ≫ N.u := N.phiAtId m

/-- `σ (k ≫ m)` is `k ◁ σ m`, up to associators. -/
lemma σ_comp {I X : Obj} (k : I ⟶ X) (m : X ⟶ N.pt) :
    σ N (k ≫ m) = ((α_ k m N.u).hom ▷ f) ≫ (α_ k (m ≫ N.u) f).hom ≫ k ◁ σ N m ≫
      (α_ k m N.u).inv := by
  simp only [σ, Inserter.phiAtId, Inserter.phiAt]
  bicategory

/-- `σ` is natural: for `α : m₁ ⟶ m₂`, `σ m₁ ≫ (α ▷ u) = ((α ▷ u) ▷ f) ≫ σ m₂`. -/
lemma σ_square {X : Obj} {m₁ m₂ : X ⟶ N.pt} (α : m₁ ⟶ m₂) :
    σ N m₁ ≫ (α ▷ N.u) = ((α ▷ N.u) ▷ f) ≫ σ N m₂ := by
  simp only [σ, Inserter.phiAtId, Category.assoc, ← Bicategory.rightUnitor_naturality]
  rw [reassoc_of% (N.phiAt_square α)]

/-- Composing an `eqToHom` of 1-cells into `𝟙 c` away by the right unitors. -/
lemma rightUnitor_inv_eqToHom {X : Obj} {n n' : X ⟶ c} (h : n = n') :
    (ρ_ n).inv ≫ eqToHom (congrArg (· ≫ 𝟙 c) h) ≫ (ρ_ n').hom = eqToHom h := by
  cases h
  simp

end Coherence

/-- The morphism of left extensions `f_* L ⟶ ψ^* L` given by a 2-cell `σ : l f ⟹ l`, with the
compatibility stated on the unit of `L` itself (the units of `f_* L` and `ψ^* L` are unfolded). -/
abbrev pushPullHomMk {I X c : Obj} (k : I ⟶ X) {e : I ⟶ c} {f : c ⟶ c} (ψ : e ≫ f ⟶ e)
    (L : LeftExt k e) (σ : L.ext ≫ f ⟶ L.ext)
    (w : (L.unit ▷ f ≫ (α_ k L.ext f).hom) ≫ k ◁ σ = ψ ≫ L.unit) :
    L.whisker f ⟶ (LeftExt.pull k ψ).obj L :=
  LeftExt.homMk σ w

section Main

variable {c : Obj} {f : c ⟶ c} (N : Inserter f (𝟙 c)) {I X : Obj} (k : I ⟶ X)
  (d : I ⟶ N.pt)

/-- The 2-cell `ψ = σ d : A f ⟶ A`, `A = d u`. -/
abbrev ψ : (d ≫ N.u) ≫ f ⟶ d ≫ N.u := σ N d

/-- The cell of the extension `u_* L`. -/
def cellOf (L : LeftExt k d) :
    (L.whisker N.u).whisker f ⟶ (LeftExt.pull k (ψ N d)).obj (L.whisker N.u) :=
  pushPullHomMk k (ψ N d) _ (σ N L.ext) (by
    have h := σ_square N L.unit
    rw [σ_comp] at h
    change ((L.unit ▷ N.u ≫ (α_ k L.ext N.u).hom) ▷ f ≫ (α_ k (L.ext ≫ N.u) f).hom) ≫
      k ◁ σ N L.ext = σ N d ≫ L.unit ▷ N.u ≫ (α_ k L.ext N.u).hom
    rw [reassoc_of% h]
    simp)

/-- The 2-cell of `cellOf N k d L` is `σ N L.ext`. -/
@[simp] lemma homCell_cellOf (L : LeftExt k d) :
    LeftExt.homCell (cellOf N k d L) = σ N L.ext := rfl

/-- Extensions of `d` as objects of the concrete inserter. -/
@[simps]
def toIns :
    LeftExt k d ⥤
      Ins (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ N.u) f)
        (LeftExt.pull k (ψ N d)) where
  obj L := Ins.mk (L.whisker N.u) (cellOf N k d L)
  map α := Ins.homMk ((Bicategory.LeftExtension.whiskering (f := k) (g := d) N.u).map α)
    (LeftExt.hom_ext (σ_square N (LeftExt.homCell α)))
  map_id L := Ins.hom_ext ((Bicategory.LeftExtension.whiskering (f := k) (g := d) N.u).map_id L)
  map_comp α β :=
    Ins.hom_ext ((Bicategory.LeftExtension.whiskering (f := k) (g := d) N.u).map_comp α β)

/-- `toIns` followed by the forgetful functor of the concrete inserter is `u_*`. -/
lemma toIns_forget :
    toIns N k d ⋙ Ins.forget _ _ =
      Bicategory.LeftExtension.whiskering (f := k) (g := d) N.u := rfl

/-- `toIns : LE(d, k) ⥤ Ins(f_*, ψ^*)` is faithful. -/
instance : (toIns N k d).Faithful where
  map_injective {L L'} α β h := by
    have h' : LeftExt.homCell α ▷ N.u = LeftExt.homCell β ▷ N.u :=
      congrArg (fun t => LeftExt.homCell t.base) h
    exact LeftExt.hom_ext (N.faithful _ _ h')

/-- A 2-cell `α : m₁ u ⟶ m₂ u` compatible with `σ` satisfies the condition of the 2-dimensional
universal property of the inserter `N`. -/
lemma lift₂_cond {X' : Obj} {m₁ m₂ : X' ⟶ N.pt} (α : m₁ ≫ N.u ⟶ m₂ ≫ N.u)
    (H : σ N m₁ ≫ α = (α ▷ f) ≫ σ N m₂) :
    N.phiAt m₁ ≫ (α ▷ 𝟙 c) = (α ▷ f) ≫ N.phiAt m₂ := by
  rw [← cancel_mono (ρ_ _).hom]
  simp only [Category.assoc, Bicategory.rightUnitor_naturality]
  simpa only [σ, Inserter.phiAtId, Category.assoc] using H

/-- `toIns : LE(d, k) ⥤ Ins(f_*, ψ^*)` is full (by the 2-dimensional property of the inserter). -/
instance : (toIns N k d).Full where
  map_surjective {L L'} h := by
    have hw : σ N L.ext ≫ LeftExt.homCell h.base = (LeftExt.homCell h.base ▷ f) ≫ σ N L'.ext :=
      congr(LeftExt.homCell $(h.w))
    let β := N.lift₂' (LeftExt.homCell h.base) (lift₂_cond N (LeftExt.homCell h.base) hw)
    have hβ : β ▷ N.u = LeftExt.homCell h.base := N.lift₂'_u _ _
    refine ⟨LeftExt.homMk β (N.faithful _ _ ?_), ?_⟩
    · have h2 : (L.unit ▷ N.u ≫ (α_ k L.ext N.u).hom) ≫ k ◁ LeftExt.homCell h.base =
          L'.unit ▷ N.u ≫ (α_ k L'.ext N.u).hom :=
        LeftExt.w h.base
      rw [Category.assoc] at h2
      rw [Bicategory.comp_whiskerRight, Bicategory.whisker_assoc, hβ,
        ← cancel_mono (α_ k L'.ext N.u).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact h2
    · apply Ins.hom_ext
      exact LeftExt.hom_ext hβ

/-- Two 1-cells into the inserter with the same `u`-component and conjugate cells `σ` are equal. -/
lemma eq_of_σ_eq {X' : Obj} {m₁ m₂ : X' ⟶ N.pt} (hext : m₁ ≫ N.u = m₂ ≫ N.u)
    (hσ : σ N m₁ = eqToHom (by rw [hext]) ≫ σ N m₂ ≫ eqToHom (by rw [hext])) : m₁ = m₂ := by
  have hlift : ∀ m : X' ⟶ N.pt, m = N.lift (m ≫ N.u) (N.phiAt m) := fun m =>
    N.lift_uniq m _ _ rfl (by simp [Inserter.phiAt])
  have key : ∀ {a b : X' ⟶ c} (e : a = b) (p : a ≫ f ⟶ a ≫ 𝟙 c) (q : b ≫ f ⟶ b ≫ 𝟙 c),
      p ≫ (ρ_ a).hom = eqToHom (by rw [e]) ≫ (q ≫ (ρ_ b).hom) ≫ eqToHom (by rw [e]) →
        N.lift a p = N.lift b q := by
    rintro a _ rfl p q h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, cancel_mono] at h
    rw [h]
  rw [hlift m₁, hlift m₂]
  exact key hext _ _ hσ

/-- `toIns : LE(d, k) ⥤ Ins(f_*, ψ^*)` is injective on objects. -/
lemma toIns_obj_injective : Function.Injective (toIns N k d).obj := by
  intro L₁ L₂ h
  obtain ⟨m₁, η₁, rfl⟩ : ∃ m η, L₁ = LeftExt.mk m η :=
    ⟨L₁.extension, L₁.unit, (LeftExt.mk_eta L₁).symm⟩
  obtain ⟨m₂, η₂, rfl⟩ : ∃ m η, L₂ = LeftExt.mk m η :=
    ⟨L₂.extension, L₂.unit, (LeftExt.mk_eta L₂).symm⟩
  have hcell : ∀ (Y Z : Ins (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ N.u) f)
      (LeftExt.pull k (ψ N d))) (e : Y = Z),
      LeftExt.homCell Y.cell =
        eqToHom (by rw [e]) ≫ LeftExt.homCell Z.cell ≫ eqToHom (by rw [e]) := by
    rintro Y _ rfl
    simp
  have hpt : (LeftExt.mk m₁ η₁).whisker N.u = (LeftExt.mk m₂ η₂).whisker N.u := congr($(h).pt)
  have hext : m₁ ≫ N.u = m₂ ≫ N.u := congr(LeftExt.ext $hpt)
  have hm : m₁ = m₂ := eq_of_σ_eq N hext (hcell _ _ h)
  subst hm
  have hu : η₁ ▷ N.u ≫ (α_ k m₁ N.u).hom = η₂ ▷ N.u ≫ (α_ k m₁ N.u).hom :=
    eq_of_heq (congr_arg_heq (fun P : LeftExt k (d ≫ N.u) => P.hom) hpt)
  rw [cancel_mono] at hu
  rw [N.faithful η₁ η₂ hu]

/-- `toIns : LE(d, k) ⥤ Ins(f_*, ψ^*)` is surjective on objects: an object `((n, θ), γ)` is the
image of the extension `(lift n γ, lift₂ θ)`. -/
lemma toIns_obj_surjective : Function.Surjective (toIns N k d).obj := by
  intro Y
  obtain @⟨P, cell⟩ := Y
  obtain ⟨n, θ, rfl⟩ : ∃ n θ, P = LeftExt.mk n θ :=
    ⟨P.extension, P.unit, (LeftExt.mk_eta P).symm⟩
  obtain ⟨γ, hγ, rfl⟩ : ∃ (γ : n ≫ f ⟶ n)
      (hγ : ((LeftExt.mk n θ).whisker f).unit ≫ k ◁ γ = ψ N d ≫ θ),
      cell = LeftExt.homMk γ hγ :=
    ⟨LeftExt.homCell cell, LeftExt.w cell, LeftExt.hom_ext (by simp)⟩
  let m : X ⟶ N.pt := N.lift n (γ ≫ (ρ_ n).inv)
  have hm : m ≫ N.u = n := N.lift_u _ _
  have hφ : σ N m = eqToHom (by rw [hm]) ≫ γ ≫ eqToHom (by rw [hm]) := by
    have this : N.phiAt m = _ := N.phiAt_lift n (γ ≫ (ρ_ n).inv)
    simp only [σ, Inserter.phiAtId]
    rw [this]
    simp only [Category.assoc]
    rw [rightUnitor_inv_eqToHom]
  -- Replace `n` by `m ≫ u`.
  clear_value m
  subst hm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hφ
  let α : d ≫ N.u ⟶ (k ≫ m) ≫ N.u := θ ≫ (α_ k m N.u).inv
  have hα : N.phiAt d ≫ (α ▷ 𝟙 c) = (α ▷ f) ≫ N.phiAt (k ≫ m) := by
    refine lift₂_cond N α ?_
    have hγ' : θ ▷ f ≫ (α_ k (m ≫ N.u) f).hom ≫ k ◁ γ = σ N d ≫ θ :=
      (Category.assoc _ _ _).symm.trans hγ
    rw [σ_comp, hφ]
    simp only [α, Bicategory.comp_whiskerRight, Category.assoc,
      Bicategory.inv_hom_whiskerRight_assoc]
    rw [reassoc_of% hγ']
  have hη : N.lift₂ α hα ▷ N.u = α := N.lift₂_u α hα
  have hu : N.lift₂ α hα ▷ N.u ≫ (α_ k m N.u).hom = θ := by
    rw [hη]
    simp [α]
  refine ⟨LeftExt.mk m (N.lift₂ α hα), Ins.obj_ext ?_ ?_⟩
  · exact LeftExt.eq_of_ext_eq rfl ((Category.comp_id _).trans hu)
  · apply LeftExt.hom_ext
    simp only [Bicategory.LeftExtension.whiskering_obj, Bicategory.LeftExtension.whisker_extension,
      toIns_obj_hom, homCell_cellOf, LeftExt.mk_ext, StructuredArrow.comp_right,
      StructuredArrow.eqToHom_right, hφ]
    exact (by simp : ∀ {A B : X ⟶ c} (p : A = A) (q : B = B) (g : A ⟶ B),
      g = eqToHom p ≫ g ≫ eqToHom q) _ _ _

/-- `toIns : LE(d, k) ⥤ Ins(f_*, ψ^*)` is bijective on objects. -/
lemma toIns_obj_bijective : Function.Bijective (toIns N k d).obj :=
  ⟨toIns_obj_injective N k d, toIns_obj_surjective N k d⟩

/-- `toIns : LE(d, k) ⥤ Ins(f_*, ψ^*)` is essentially surjective. -/
instance : (toIns N k d).EssSurj where
  mem_essImage Y := by
    obtain ⟨L, hL⟩ := toIns_obj_surjective N k d Y
    exact ⟨L, ⟨eqToIso hL⟩⟩

/-- Lemma 4.6 (2) of [forsman2026syntactic] for `Ins(f, id)`: the comparison
`toIns : LE(d, k) ⥤ Ins(f_*, ψ^*)` is an equivalence. -/
instance : (toIns N k d).IsEquivalence where

end Main

/-- **Lemma 5.6** ([forsman2026syntactic]). -/
theorem isRightAdjoint_push_and_exists_initial_leftExt {c : Obj} (f : c ⟶ c)
    (N : Inserter f (𝟙 c)) {I X : Obj} (k : I ⟶ X)
    (d : I ⟶ N.pt) (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    [HasPushouts (X ⟶ c)] (hch : HasChainColimitsUpTo κ (X ⟶ c))
    (hf : PreservesColimitsOfShape κ.ord.ToType (postcomp X f))
    (h1 : ∃ L : LeftExt k (d ≫ N.u), Nonempty (IsInitial L))
    (h2 : ∃ L : LeftExt k ((d ≫ N.u) ≫ f), Nonempty (IsInitial L)) :
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) N.u).IsRightAdjoint ∧
      ∃ L : LeftExt k d, Nonempty (IsInitial L) := by
  -- The step functor is a relative left adjoint; iterate it along the `κ`-chain.
  obtain ⟨e₀, ⟨he⟩⟩ := h1
  obtain ⟨p, ⟨hp⟩⟩ := h2
  let ra := stepRel k (ψ N d) e₀ he hp
  let := Kappa.orderBotOfPos hκ
  have : HasColimitsOfShape κ.ord.ToType (X ⟶ c) := hch κ hκ le_rfl
  have : IsConnected κ.ord.ToType := IsFiltered.isConnected _
  have := hf
  -- Pushing along `f` preserves the chain colimit, so the chain converges.
  have hF : PreservesColimitsOfShape (Kappa.shape κ)
      (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ N.u) f) :=
    push_preservesColimitsOfShape k f (Kappa.shape κ)
  have hchLE : HasChainColimitsLE κ (LeftExt k (d ≫ N.u)) := by
    intro J _ _ _ hJ
    have : HasColimitsOfShape J (X ⟶ c) := hasChainColimitsLE_of_upTo hch J hJ
    have : IsConnected J := IsFiltered.isConnected J
    exact hasColimitsOfShape_of_isConnected k J
  have : HasInitial (LeftExt k (d ≫ N.u)) := he.hasInitial
  have : HasPushouts (LeftExt k (d ≫ N.u)) := hasColimitsOfShape_of_isConnected k WalkingSpan
  have : HasBinaryCoproducts (LeftExt k (d ≫ N.u)) :=
    hasBinaryCoproducts_of_hasInitial_and_pushouts _
  have : HasFiniteCoproducts (LeftExt k (d ≫ N.u)) :=
    hasFiniteCoproducts_of_has_binary_and_initial
  have : (Ins.forget (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ N.u) f)
      (LeftExt.pull k (ψ N d))).IsRightAdjoint :=
    Ins.forget_isRightAdjoint_of_rel hκ ra hchLE hF
  have hR : (Bicategory.LeftExtension.whiskering (f := k) (g := d) N.u).IsRightAdjoint := by
    rw [← toIns_forget N k d]
    infer_instance
  refine ⟨hR, ?_⟩
  let R := Ins.forget (Bicategory.LeftExtension.whiskering (f := k) (g := d ≫ N.u) f)
    (LeftExt.pull k (ψ N d))
  have := (Adjunction.ofIsRightAdjoint R).leftAdjoint_preservesColimits
  have h3 : IsInitial (R.leftAdjoint.obj e₀) := IsInitial.isInitialObj R.leftAdjoint e₀ he
  let E := (toIns N k d).asEquivalence
  exact ⟨E.inverse.obj (R.leftAdjoint.obj e₀), ⟨IsInitial.isInitialObj E.inverse _ h3⟩⟩

end UlmerBialgebras.Paper.AbsKan
