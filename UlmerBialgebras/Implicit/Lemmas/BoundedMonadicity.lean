module

public import UlmerBialgebras.Sec7.Lemmas.InserterKanExtension
public import UlmerBialgebras.Sec5.Lemmas.Thm7_7Sharp
public import UlmerBialgebras.Sec5.Lemmas.EquifJointEpi
public import UlmerBialgebras.Sec5.Lemmas.SizeLE
public import UlmerBialgebras.Sec3.Lemmas.TransposedDatum

/-!
# A sharpened Theorem 7.6: relative left adjoints and bounded colimits

Theorem 7.6 of [forsman2026syntactic] asks the function and equational coarity supports `g, g'`
to be right adjoints, each `K(a, c)`, `a ∈ A`, to have all small colimits, and `K(a, f)`,
`K(a, f')` to preserve `κ_a`-chain colimits. The hom-level argument (Theorem 5.5 applied to
`K(a, -)`) only needs:

* relative left adjoints `r, r'` of `g, g'` (relative to `f, f'`), as in Theorem 5.7;
* colimits of size at most `κ_a` in `K(a, c)`;
* `K(a, r)` preserving `κ_a`-chain colimits;
* `K(a, f')` preserving the joint epicness of colimiting `κ_a`-chain cocones.

This file proves Theorem 7.6 under these hypotheses, in any strict 2-category with a class `A`:
`Bialg(B)` has colimits of size at most `κ_a` in each `K(a, -)`, `u_B` is monadic if `A` is
bi-dense and `c` has right Kan extensions along `𝒜`, and `Bialg(B)` has the left Kan extensions
detected by `u_B` and `u_B r` along any `k : I ⟶ X` for which `K(X, -)` satisfies the same
hypotheses. The relative form reduces to the case of right adjoints `g = g' = id_c` by
Remark 3.2 (`UlmerBialgebras.Paper.Rem32.transposedDatum`). The separate concrete proof of
Theorem 5.7 follows Theorem 5.5 and Lemma 5.6
(`UlmerBialgebras/Sec5/Lemmas/ColimitsOfAlgebras.lean`).

## Main results

* `UlmerBialgebras.Ins.hasColimitsOfSizeLE_of_rel`: colimits of size at most `κ` in `Ins(F, G)`.
* `UlmerBialgebras.Paper.BialgDatum.postcomp_e_isRightAdjoint_of_sizeLE`: the hom-level free
  bialgebras and bounded colimits of `Bialg(B)`, for right adjoints `g, g'`.
* `UlmerBialgebras.Paper.isMonadic2_uB_of_twoAdj_sizeLE`: Theorem 7.6 with bounded colimits and
  joint epicness for `f'`, for right adjoints `g, g'`.
* `UlmerBialgebras.Paper.RelLeftAdj2.postcompRel`: a relative left adjoint in `K` gives one on each
  hom-category.
* `UlmerBialgebras.Paper.isMonadic2_uB_of_relLeftAdj2_sizeLE`: Theorem 7.6 with relative left
  adjoints, bounded colimits, chain preservation for `r` and joint epicness for `f'`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 7.6,
  Theorem 5.7, Theorem 5.5, Lemma 5.6 and Remark 3.2
-/

@[expose] public section

universe u v w w₀

namespace UlmerBialgebras

open CategoryTheory Limits

/-! ## Bounded colimits in inserters and reflective subcategories -/

section Bounded

variable {C : Type*} [Category C] {D : Type*} [Category D]

/-- If `C` has colimits of size at most an infinite `κ`, `G` has an `F`-relative left adjoint and
`F` preserves `κ`-chain colimits, then `Ins(F, G)` has colimits of size at most `κ`. -/
theorem Ins.hasColimitsOfSizeLE_of_rel {F G : C ⥤ D} {L : C ⥤ C} {κ : Cardinal.{w₀}}
    (hκ : Cardinal.aleph0 ≤ κ) (ra : RelLeftAdjoint F G L) (hC : Paper.HasColimitsOfSizeLE κ C)
    (hF : PreservesColimitsOfShape (Kappa.shape κ) F) :
    Paper.HasColimitsOfSizeLE κ (Ins F G) := by
  have hch := Paper.hasChainColimitsLE_of_sizeLE hC
  have := Paper.hasFiniteColimits_of_sizeLE hκ hC
  intro J _ hJ
  have := hC J hJ
  refine ⟨fun d => ?_⟩
  rw [hasColimit_iff_hasLeftKanExtension_toOneCat]
  have : (toOneCat J).HasLeftKanExtension (d ⋙ Ins.forget F G) :=
    (hasColimit_iff_hasLeftKanExtension_toOneCat _).1 inferInstance
  have : (toOneCat J).HasLeftKanExtension ((d ⋙ Ins.forget F G) ⋙ L) :=
    (hasColimit_iff_hasLeftKanExtension_toOneCat _).1 inferInstance
  exact Ins.hasLeftKanExtension_of_rel hκ ra hch hF d (toOneCat J)

/-- A full subcategory with a reflection has the colimits of size at most `κ` of the ambient
category. -/
theorem hasColimitsOfSizeLE_of_full_faithful_isRightAdjoint {κ : Cardinal.{w₀}} (G : D ⥤ C)
    [G.Full] [G.Faithful] [G.IsRightAdjoint] (hC : Paper.HasColimitsOfSizeLE κ C) :
    Paper.HasColimitsOfSizeLE κ D := by
  intro J _ hJ
  have := hC J hJ
  let _ : Reflective G := { L := G.leftAdjoint, adj := Adjunction.ofIsRightAdjoint G }
  exact hasColimitsOfShape_of_reflective G

end Bounded

namespace Paper

/-! ## The hom-level statements, for right adjoints `g, g'` -/

namespace BialgDatum

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]
variable (B : BialgDatum (Obj := Obj)) (E : Equifier B.α B.β)

/-- If `B.g` has a left adjoint in `K`, `a ⟶ B.c` has colimits of size at most an infinite `κ`
and `postcomp a B.f` preserves `κ`-chain colimits, then `postcomp a B.ins.u` is a right adjoint
and preserves `κ`-chain colimits, and `a ⟶ B.ins.pt` has colimits of size at most `κ`. -/
theorem postcomp_insU_isRightAdjoint_of_sizeLE (hg : ∃ l, Nonempty (Bicategory.Adjunction l B.g))
    {a : Obj}
    {κ : Cardinal.{w₀}} (hκ : Cardinal.aleph0 ≤ κ) (hcoc : HasColimitsOfSizeLE κ (a ⟶ B.c))
    (hf : PreservesColimitsOfShape κ.ord.ToType (postcomp a B.f)) :
    (postcomp a B.ins.u).IsRightAdjoint ∧
      PreservesColimitsOfShape κ.ord.ToType (postcomp a B.ins.u) ∧
      HasColimitsOfSizeLE κ (a ⟶ B.ins.pt) := by
  obtain ⟨l, ⟨adj_g⟩⟩ := hg
  have := hasFiniteColimits_of_sizeLE hκ hcoc
  have hch := hasChainColimitsLE_of_sizeLE hcoc
  have : HasColimitsOfShape κ.ord.ToType (a ⟶ B.c) :=
    hasChainColimitsUpTo_of_sizeLE hcoc κ hκ le_rfl
  let ra := RelLeftAdjoint.ofAdjunction (adj_g.postcompAdj a) (postcomp a B.f)
  have : (Ins.forget (postcomp a B.f) (postcomp a B.g)).IsRightAdjoint :=
    Ins.forget_isRightAdjoint_of_rel hκ ra hch hf
  have hadj : (postcomp a B.ins.u).IsRightAdjoint := by
    rw [← Inserter.homFunctor_comp_forget B.ins a]
    infer_instance
  have hpres : PreservesColimitsOfShape κ.ord.ToType (postcomp a B.ins.u) := by
    have := hf
    have : PreservesColimitsOfShape κ.ord.ToType
        (Ins.forget (postcomp a B.f) (postcomp a B.g)) := inferInstance
    rw [← Inserter.homFunctor_comp_forget B.ins a]
    infer_instance
  have hIns := Ins.hasColimitsOfSizeLE_of_rel hκ ra hcoc hf
  refine ⟨hadj, hpres, fun J _ hJ => ?_⟩
  have := hIns J hJ
  exact Adjunction.hasColimitsOfShape_of_equivalence (Inserter.homFunctor B.ins a)

/-- If `B.g, B.g'` have left adjoints in `K`, `a ⟶ B.c` has colimits of size at most an infinite
`κ`, `postcomp a B.f` preserves `κ`-chain colimits and `postcomp a B.f'` preserves the joint
epicness of colimiting `κ`-chain cocones, then `postcomp a E.e` and `postcomp a (B.uB E)` are right
adjoints and `a ⟶ E.pt` has colimits of size at most `κ`. -/
theorem postcomp_e_isRightAdjoint_of_sizeLE (hg : ∃ l, Nonempty (Bicategory.Adjunction l B.g))
    (hg' : ∃ l, Nonempty (Bicategory.Adjunction l B.g')) {a : Obj} {κ : Cardinal.{w₀}}
    (hκ : Cardinal.aleph0 ≤ κ) (hcoc : HasColimitsOfSizeLE κ (a ⟶ B.c))
    (hf : PreservesColimitsOfShape κ.ord.ToType (postcomp a B.f))
    (hf' : PreservesJointEpiOfShape κ.ord.ToType (postcomp a B.f')) :
    (postcomp a E.e).IsRightAdjoint ∧ (postcomp a (B.uB E)).IsRightAdjoint ∧
      HasColimitsOfSizeLE κ (a ⟶ E.pt) := by
  -- The inserter's 1-cell is a right adjoint, and its hom-categories have the colimits.
  obtain ⟨l', ⟨adj_g'⟩⟩ := hg'
  obtain ⟨hadj_u, hpres_u, hins_coc⟩ := B.postcomp_insU_isRightAdjoint_of_sizeLE hg hκ hcoc hf
  have := hadj_u
  have := hpres_u
  have := hasFiniteColimits_of_sizeLE hκ hins_coc
  have hch_ins := hasChainColimitsLE_of_sizeLE hins_coc
  have : (postcomp a B.g').IsRightAdjoint := (adj_g'.postcompAdj a).isRightAdjoint
  have : (postcomp a (B.ins.u ≫ B.g')).IsRightAdjoint := by
    rw [postcomp_comp₁ a B.ins.u B.g']
    infer_instance
  -- Joint epimorphisms are preserved, so the relative left adjoint of the equifier exists.
  have hJE : PreservesJointEpiOfShape κ.ord.ToType (postcomp a (B.ins.u ≫ B.f')) := by
    rw [postcomp_comp₁ a B.ins.u B.f']
    exact preservesJointEpiOfShape_comp _ _ hf'
  let ra' := RelLeftAdjoint.ofAdjunction
    (Adjunction.ofIsRightAdjoint (postcomp a (B.ins.u ≫ B.g')))
    (postcomp a (B.ins.u ≫ B.f'))
  let _ := Equif.monadicRightAdjointForgetOfJointEpi hκ ra' (postcompNat a B.α)
    (postcompNat a B.β) hch_ins hJE
  have : (Equif.forget (postcompNat a B.α) (postcompNat a B.β)).IsRightAdjoint :=
    inferInstance
  have hadj_e : (postcomp a E.e).IsRightAdjoint := by
    rw [← Equifier.homFunctor_comp_forget E a]
    infer_instance
  have := hadj_e
  have hadj_uB : (postcomp a (B.uB E)).IsRightAdjoint := by
    rw [postcomp_comp₁ a E.e B.ins.u]
    infer_instance
  have : (postcomp a E.e).Full := by
    rw [← Equifier.homFunctor_comp_forget E a]
    infer_instance
  have : (postcomp a E.e).Faithful := by
    rw [← Equifier.homFunctor_comp_forget E a]
    infer_instance
  exact ⟨hadj_e, hadj_uB,
    hasColimitsOfSizeLE_of_full_faithful_isRightAdjoint (postcomp a E.e) hins_coc⟩

/-- The Kan extension clause of the sharpened Theorem 7.6, for right adjoints `g, g'`: if
`X ⟶ B.c` has colimits of size at most an infinite `κ`, `postcomp X B.f` preserves `κ`-chain
colimits and `postcomp X B.f'` preserves the joint epicness of colimiting `κ`-chain cocones, then
`d : I ⟶ E.pt` has a left Kan extension along `k : I ⟶ X` as soon as `d u_B` and `d u_B f` do. -/
theorem exists_leftKan_of_sizeLE (hg : ∃ l, Nonempty (Bicategory.Adjunction l B.g))
    (hg' : ∃ l, Nonempty (Bicategory.Adjunction l B.g')) {I X : Obj} {κ : Cardinal.{w₀}}
    (hκ : Cardinal.aleph0 ≤ κ) (hcoc : HasColimitsOfSizeLE κ (X ⟶ B.c))
    (hf : PreservesColimitsOfShape κ.ord.ToType (postcomp X B.f))
    (hf' : PreservesJointEpiOfShape κ.ord.ToType (postcomp X B.f'))
    (k : I ⟶ X) (d : I ⟶ E.pt)
    (h1 : ∃ L : LeftExt k (d ≫ B.uB E), Nonempty (IsInitial L))
    (h2 : ∃ L : LeftExt k ((d ≫ B.uB E) ≫ B.f), Nonempty (IsInitial L)) :
    ∃ L : LeftExt k d, Nonempty (IsInitial L) := by
  have := hasFiniteColimits_of_sizeLE hκ hcoc
  have hch := hasChainColimitsLE_of_sizeLE hcoc
  have : (postcomp X E.e).IsRightAdjoint :=
    (B.postcomp_e_isRightAdjoint_of_sizeLE E hg hg' hκ hcoc hf hf').1
  obtain ⟨L₁, hL₁⟩ := h1
  obtain ⟨L₂, hL₂⟩ := h2
  have h1' : ∃ L : LeftExt k ((d ≫ E.e) ≫ B.ins.u), Nonempty (IsInitial L) :=
    ⟨(LeftExt.reindex k (Category.assoc d E.e B.ins.u).symm).obj L₁, isInitial_reindex k _ hL₁⟩
  have h2' : ∃ L : LeftExt k (((d ≫ E.e) ≫ B.ins.u) ≫ B.f), Nonempty (IsInitial L) :=
    ⟨(LeftExt.reindex k (by rw [Category.assoc d E.e B.ins.u])).obj L₂, isInitial_reindex k _ hL₂⟩
  have hins := (Inserter.push_isRightAdjoint_and_exists_leftKan B.ins k (d ≫ E.e)
    hg hκ hch hf h1' h2').2
  exact Equifier.exists_leftKan_of_isRightAdjoint E k d hins

end BialgDatum

/-! ## The sharpened Theorem 7.6, for right adjoints `g, g'` -/

section Sharp

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

/-- **Theorem 7.6, with bounded colimits** ([forsman2026syntactic], Theorem 7.6 with the
colimit and joint-epicness hypotheses of Theorem 5.7), in any strict 2-category: let `B.g, B.g'`
have left adjoints and, for each `a ∈ A`, let `κ_a` be infinite, `a ⟶ B.c` have colimits of size
at most `κ_a`, `postcomp a B.f` preserve `κ_a`-chain colimits and `postcomp a B.f'` preserve the
joint epicness of colimiting `κ_a`-chain cocones. Then (1) if `A` is bi-dense and `B.c` has right
Kan extensions along `𝒜`, `u_B` is monadic; (2) each `a ⟶ E.pt`, `a ∈ A`, has colimits of size
at most `κ_a`; (3) for any `k : I ⟶ X` such that `X ⟶ B.c`, `postcomp X B.f` and
`postcomp X B.f'` satisfy the same hypotheses for some infinite `μ`, `d : I ⟶ E.pt` has a left Kan
extension along `k` as soon as `d u_B` and `d u_B f` do. -/
theorem isMonadic2_uB_of_twoAdj_sizeLE (A : ObjectProperty Obj) (B : BialgDatum (Obj := Obj))
    (E : Equifier B.α B.β) (hg : ∃ l, Nonempty (Bicategory.Adjunction l B.g))
    (hg' : ∃ l, Nonempty (Bicategory.Adjunction l B.g'))
    (κ : ∀ a, A a → Cardinal.{w₀}) (hκ : ∀ a ha, Cardinal.aleph0 ≤ κ a ha)
    (hcoc : ∀ a ha, HasColimitsOfSizeLE (κ a ha) (a ⟶ B.c))
    (hf : ∀ a (ha : A a), PreservesColimitsOfShape (κ a ha).ord.ToType (postcomp a B.f))
    (hf' : ∀ a (ha : A a), PreservesJointEpiOfShape (κ a ha).ord.ToType (postcomp a B.f')) :
    (IsBiDense A →
        (∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (e : i ⟶ B.c),
          HasTerminal (Bicategory.RightExtension k e)) →
        IsMonadic2 (B.uB E)) ∧
      (∀ a (ha : A a), HasColimitsOfSizeLE (κ a ha) (a ⟶ E.pt)) ∧
      ∀ {I X : Obj} (μ : Cardinal.{w₀}), Cardinal.aleph0 ≤ μ →
        HasColimitsOfSizeLE μ (X ⟶ B.c) →
        PreservesColimitsOfShape μ.ord.ToType (postcomp X B.f) →
        PreservesJointEpiOfShape μ.ord.ToType (postcomp X B.f') →
        ∀ (k : I ⟶ X) (d : I ⟶ E.pt),
          (∃ L : LeftExt k (d ≫ B.uB E), Nonempty (IsInitial L)) →
          (∃ L : LeftExt k ((d ≫ B.uB E) ≫ B.f), Nonempty (IsInitial L)) →
            ∃ L : LeftExt k d, Nonempty (IsInitial L) :=
  ⟨fun hA hRan => B.isMonadic2_uB_of_isARightAdjoint E hA hg hg' hRan fun a ha =>
      (B.postcomp_e_isRightAdjoint_of_sizeLE E hg hg' (hκ a ha) (hcoc a ha) (hf a ha)
        (hf' a ha)).2.1,
    fun a ha => (B.postcomp_e_isRightAdjoint_of_sizeLE E hg hg' (hκ a ha) (hcoc a ha) (hf a ha)
      (hf' a ha)).2.2,
    fun _ hμ hc hfX hf'X k d h1 h2 => B.exists_leftKan_of_sizeLE E hg hg' hμ hc hfX hf'X k d h1 h2⟩

end Sharp

/-! ## Relative left adjoints -/

namespace RelLeftAdj2

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]
variable {c x : Obj} {f g : c ⟶ x} {r : c ⟶ c}

/-- A relative left adjoint `r` of `g` (relative to `f`) in `K` gives, on each hom-category
`K(a, -)`, a `postcomp a f`-relative left adjoint `postcomp a r` of `postcomp a g`. -/
def postcompRel (R : RelLeftAdj2 f g r) (a : Obj) :
    RelLeftAdjoint (postcomp a f) (postcomp a g) (postcomp a r) where
  homEquiv p q := R.equiv p q
  homEquiv_naturality_left σ γ := R.nat_left σ γ
  homEquiv_naturality_right γ τ := R.nat_right γ τ

/-- If `postcomp a f` preserves the joint epicness of the colimiting cocones of shape `J`, so does
`postcomp a r`. -/
lemma postcomp_preservesJointEpiOfShape (R : RelLeftAdj2 f g r) {a : Obj} (J : Type w₀)
    [Category.{w₀} J] (h : PreservesJointEpiOfShape J (postcomp a f)) :
    PreservesJointEpiOfShape J (postcomp a r) :=
  (R.postcompRel a).preservesJointEpiOfShape J h

end RelLeftAdj2

/-! ## The sharpened Theorem 7.6, for relative left adjoints -/

section SharpRel

variable {Obj : Type u} [Bicategory.{w, v} Obj]
variable (B : BialgDatum (Obj := Obj)) {r r' : B.c ⟶ B.c} (R : RelLeftAdj2 B.f B.g r)
  (R' : RelLeftAdj2 B.f' B.g' r') (E : Equifier B.α B.β)

variable [Bicategory.Strict Obj] in
/-- The transposed datum of Remark 3.2 on the transposed inserter `Rem32.transposedIns R B.ins`
(same object and same `u` as `B.ins`), with supports `r, id_c` and `r', id_c`. -/
abbrev transposedSelfDatum : BialgDatum (Obj := Obj) :=
  Rem32.transposedDatum B R R' (Rem32.transposedIns R B.ins)

variable [Bicategory.Strict Obj] in
/-- The equifier `E` of `B`, as an equifier of the transposed equations of
`transposedSelfDatum`. -/
abbrev transposedSelfEquif :
    Equifier (transposedSelfDatum B R R').α (transposedSelfDatum B R R').β :=
  Rem32.equifOfTransposed B R R' (Rem32.transposedIns R B.ins) E

variable [Bicategory.Strict Obj] in
/-- The forgetful 1-cell of the transposed datum is that of `B`. -/
lemma uB_transposedSelf :
    (transposedSelfDatum B R R').uB (transposedSelfEquif B R R' E) = B.uB E := by
  change (E.e ≫ Rem32.comparisonInv R B.ins (Rem32.transposedIns R B.ins)) ≫
    (Rem32.transposedIns R B.ins).u = E.e ≫ B.ins.u
  rw [Category.assoc, Rem32.comparisonInv_u]

/-- The identity 1-cell is a right adjoint in `K`. -/
lemma exists_twoAdj_id₁ (c : Obj) : ∃ l, Nonempty (Bicategory.Adjunction l (𝟙 c)) :=
  ⟨𝟙 c, ⟨Bicategory.Adjunction.id (B := AsBicat Obj) c⟩⟩

variable [Bicategory.Strict Obj]

include R R' in
/-- **Theorem 7.6, sharpened** ([forsman2026syntactic], Theorem 7.6 with the hypotheses of
Theorem 5.7), in any strict 2-category: let `r, r'` be relative left adjoints of `B.g, B.g'`
(relative to `B.f, B.f'`) and, for each `a ∈ A`, let `κ_a` be infinite, `a ⟶ B.c` have colimits
of size at most `κ_a`, `postcomp a r` preserve `κ_a`-chain colimits and `postcomp a B.f'` preserve
the joint epicness of colimiting `κ_a`-chain cocones. Then (1) if `A` is bi-dense and `B.c` has
right Kan extensions along `𝒜`, `u_B` is monadic; (2) each `a ⟶ E.pt`, `a ∈ A`, has colimits of
size at most `κ_a`; (3) for any `k : I ⟶ X` such that `X ⟶ B.c`, `postcomp X r` and
`postcomp X B.f'` satisfy the same hypotheses for some infinite `μ`, `d : I ⟶ E.pt` has a left Kan
extension along `k` as soon as `d u_B` and `d u_B r` do. -/
theorem isMonadic2_uB_of_relLeftAdj2_sizeLE (A : ObjectProperty Obj)
    (κ : ∀ a, A a → Cardinal.{w₀}) (hκ : ∀ a ha, Cardinal.aleph0 ≤ κ a ha)
    (hcoc : ∀ a ha, HasColimitsOfSizeLE (κ a ha) (a ⟶ B.c))
    (hr : ∀ a (ha : A a), PreservesColimitsOfShape (κ a ha).ord.ToType (postcomp a r))
    (hf' : ∀ a (ha : A a), PreservesJointEpiOfShape (κ a ha).ord.ToType (postcomp a B.f')) :
    (IsBiDense A →
        (∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (e : i ⟶ B.c),
          HasTerminal (Bicategory.RightExtension k e)) →
        IsMonadic2 (B.uB E)) ∧
      (∀ a (ha : A a), HasColimitsOfSizeLE (κ a ha) (a ⟶ E.pt)) ∧
      ∀ {I X : Obj} (μ : Cardinal.{w₀}), Cardinal.aleph0 ≤ μ →
        HasColimitsOfSizeLE μ (X ⟶ B.c) →
        PreservesColimitsOfShape μ.ord.ToType (postcomp X r) →
        PreservesJointEpiOfShape μ.ord.ToType (postcomp X B.f') →
        ∀ (k : I ⟶ X) (d : I ⟶ E.pt),
          (∃ L : LeftExt k (d ≫ B.uB E), Nonempty (IsInitial L)) →
          (∃ L : LeftExt k ((d ≫ B.uB E) ≫ r), Nonempty (IsInitial L)) →
            ∃ L : LeftExt k d, Nonempty (IsInitial L) := by
  have hu := uB_transposedSelf B R R' E
  obtain ⟨h1, h2, h3⟩ := isMonadic2_uB_of_twoAdj_sizeLE A (transposedSelfDatum B R R')
    (transposedSelfEquif B R R' E) (exists_twoAdj_id₁ B.c) (exists_twoAdj_id₁ B.c) κ hκ hcoc hr
    fun a ha => R'.postcomp_preservesJointEpiOfShape _ (hf' a ha)
  refine ⟨fun hA hRan => ?_, h2, fun μ hμ hc hrX hf'X k d hd1 hd2 => ?_⟩
  · rw [← hu]
    exact h1 hA hRan
  · rw [← hu] at hd1 hd2
    exact h3 μ hμ hc hrX (R'.postcomp_preservesJointEpiOfShape _ hf'X) k d hd1 hd2

end SharpRel

end Paper

end UlmerBialgebras
