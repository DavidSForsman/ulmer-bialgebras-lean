module

public import UlmerBialgebras.Sec5.Proofs

/-! # Section 6: lemmas for the proofs of Theorem 6.3 and Lemma 6.5

The steps of the proofs in `UlmerBialgebras/Sec6/Proofs.lean`.

## Main results

* `UlmerBialgebras.Paper.insOFS'`, `UlmerBialgebras.Paper.equifOFS'`: the factorization systems
  of Theorem 6.3 (2) and (3) on `Ins(F, G)` and `Eq(η, θ)`.
* `UlmerBialgebras.Paper.regular_exact_transfer_of_preservesPullbacks`: regularity and exactness
  transfer along a functor that preserves pullbacks and reflects monomorphisms, with the
  factorization-system notions (Lemma 6.5).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 6.3,
  Lemma 6.5
-/

@[expose] public section

universe u v w u' v' w₀ u₁ v₁ u₂ v₂

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section Sec6

variable {C : Type u} [Category.{v} C]

variable {D : Type u'} [Category.{v'} D]

/-- The factorization system of Theorem 6.3 (2) on `Ins(F, G)`, assuming only `F(E') ⊥ G(M')`. -/
def insOFS' (S : OFS C) (F G : C ⥤ D)
    (horth : ∀ ⦃a b c d : C⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      Orthogonal (F.map e) (G.map m)) : OFS (Ins F G) :=
  OFS.mk' (S.E.inverseImage (Ins.forget F G)) (S.M.inverseImage (Ins.forget F G))
    (by
      rintro x z f
      obtain ⟨y, e, m, he, hm, hfac⟩ := S.fact f.base
      have hfw : x.cell ≫ G.map f.base = F.map f.base ≫ z.cell := f.w
      obtain ⟨cy, ⟨hcy₁, hcy₂⟩, -⟩ :=
        horth e m he hm (x.cell ≫ G.map e) (F.map m ≫ z.cell) (by
          rw [Category.assoc, ← G.map_comp, hfac, hfw, ← Category.assoc, ← F.map_comp, hfac])
      refine ⟨Ins.mk y cy, Ins.homMk e hcy₁.symm, Ins.homMk m hcy₂, he, hm, ?_⟩
      exact Ins.hom_ext (by simpa using hfac))
    (by
      rintro x v y w e m he hm f g hsq
      have hb : f.base ≫ m.base = e.base ≫ g.base := congr(($hsq).base)
      have he' : S.E e.base := he
      have hm' : S.M m.base := hm
      obtain ⟨θ, ⟨hθ₁, hθ₂⟩, hθuniq⟩ := S.orth he' hm' f.base g.base hb
      have hθ₁' : e.base ≫ θ = f.base := hθ₁
      have hθ₂' : θ ≫ m.base = g.base := hθ₂
      have hsq' : (x.cell ≫ G.map f.base) ≫ G.map m.base
          = F.map e.base ≫ (v.cell ≫ G.map g.base) :=
        calc (x.cell ≫ G.map f.base) ≫ G.map m.base
            = x.cell ≫ G.map (f.base ≫ m.base) := by rw [G.map_comp, Category.assoc]
          _ = x.cell ≫ G.map (e.base ≫ g.base) := by rw [hb]
          _ = (x.cell ≫ G.map e.base) ≫ G.map g.base := by rw [G.map_comp, Category.assoc]
          _ = F.map e.base ≫ v.cell ≫ G.map g.base := by rw [e.w, Category.assoc]
      obtain ⟨_, _, huniq⟩ :=
        horth _ _ he' hm' (x.cell ≫ G.map f.base) (v.cell ≫ G.map g.base) hsq'
      have key : v.cell ≫ G.map θ = F.map θ ≫ y.cell := by
        have hA : F.map e.base ≫ (v.cell ≫ G.map θ) = x.cell ≫ G.map f.base := by
          rw [← Category.assoc, ← e.w, Category.assoc, ← G.map_comp, hθ₁']
        have hA' : (v.cell ≫ G.map θ) ≫ G.map m.base = v.cell ≫ G.map g.base := by
          rw [Category.assoc, ← G.map_comp, hθ₂']
        have hB : F.map e.base ≫ (F.map θ ≫ y.cell) = x.cell ≫ G.map f.base := by
          rw [← Category.assoc, ← F.map_comp, hθ₁', f.w]
        have hB' : (F.map θ ≫ y.cell) ≫ G.map m.base = v.cell ≫ G.map g.base := by
          rw [Category.assoc, m.w, ← Category.assoc, ← F.map_comp, hθ₂', ← g.w]
        rw [huniq _ ⟨hA, hA'⟩, huniq _ ⟨hB, hB'⟩]
      refine ⟨Ins.homMk θ key, ⟨Ins.hom_ext hθ₁', Ins.hom_ext hθ₂'⟩, ?_⟩
      rintro k ⟨k1, k2⟩
      exact Ins.hom_ext (hθuniq k.base ⟨congr(($k1).base), congr(($k2).base)⟩))
    (by
      have := S.e_isStableUnderRetracts
      infer_instance)
    (by
      have := S.m_isStableUnderRetracts
      infer_instance)

/-- The factorization system of Theorem 6.3 (3) on `Eq(η, θ)`, assuming only `F(E') ⊥_! G(M')`. -/
def equifOFS' (S : OFS C) {F G : C ⥤ D} (η θ : F ⟶ G)
    (horth : ∀ ⦃a b c d : C⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 (F.map e) (G.map m)) : OFS (Equif η θ) :=
  OFS.mk' (S.E.inverseImage (Equif.forget η θ)) (S.M.inverseImage (Equif.forget η θ))
    (by
      rintro x z f
      obtain ⟨y, e, m, he, hm, hfac⟩ := S.fact f.hom
      have hx : η.app x.obj = θ.app x.obj := x.property
      have hz : η.app z.obj = θ.app z.obj := z.property
      have hsq : (η.app x.obj ≫ G.map e) ≫ G.map m = F.map e ≫ (F.map m ≫ η.app z.obj) := by
        rw [Category.assoc, ← G.map_comp, hfac, ← Category.assoc, ← F.map_comp, hfac,
          η.naturality]
      have hy : η.app y = θ.app y :=
        horth e m he hm _ _ hsq (η.app y) (θ.app y) (η.naturality e) (η.naturality m).symm
          (by rw [hx]; exact θ.naturality e) (by rw [hz]; exact (θ.naturality m).symm)
      refine ⟨⟨y, hy⟩, ObjectProperty.homMk e, ObjectProperty.homMk m, he, hm, ?_⟩
      ext
      simpa using hfac)
    (by
      rintro x v y w e m he hm f g hsq
      have hb : f.hom ≫ m.hom = e.hom ≫ g.hom := (Equif.forget η θ).congr_map hsq
      obtain ⟨δ, ⟨hδ₁, hδ₂⟩, hδuniq⟩ := S.orth he hm f.hom g.hom hb
      have hδ₁' : e.hom ≫ δ = f.hom := hδ₁
      have hδ₂' : δ ≫ m.hom = g.hom := hδ₂
      refine ⟨ObjectProperty.homMk δ, ⟨?_, ?_⟩, ?_⟩
      · ext; simpa using hδ₁'
      · ext; simpa using hδ₂'
      rintro k ⟨k1, k2⟩
      have k1' : e.hom ≫ k.hom = f.hom := (Equif.forget η θ).congr_map k1
      have k2' : k.hom ≫ m.hom = g.hom := (Equif.forget η θ).congr_map k2
      ext
      simpa using hδuniq k.hom ⟨k1', k2'⟩)
    (by
      have := S.e_isStableUnderRetracts
      infer_instance)
    (by
      have := S.m_isStableUnderRetracts
      infer_instance)

/-- Clause (1) of `regular_exact_transfer_of_preservesPullbacks`: an OFS on `Dc` lifted from
(extremal epis, monos) of `C`, with pullback-stable extremal epis, makes `Dc` regular. -/
theorem regular_transfer_of_ofs
    {Dc : Type u'} [Category.{v'} Dc] [HasFiniteLimits Dc] (U : Dc ⥤ C)
    [PreservesLimitsOfShape WalkingCospan U]
    (hmono : ∀ ⦃x y : Dc⦄ (f : x ⟶ y), Mono (U.map f) → Mono f) :
    (∃ S : OFS Dc, (∀ ⦃x y : Dc⦄ (f : x ⟶ y), S.E f ↔ extremalEpi C (U.map f)) ∧
        (∀ ⦃x y : Dc⦄ (f : x ⟶ y), S.M f ↔ Mono (U.map f))) →
      (extremalEpi C).IsStableUnderBaseChange → Regular Dc := by
  have hmono_iff : ∀ ⦃x y : Dc⦄ (f : x ⟶ y), Mono (U.map f) ↔ Mono f :=
    fun _ _ f => ⟨hmono f, fun _ => inferInstance⟩
  rintro ⟨S, hE, hM⟩ hst
  have hSM : S.M = MorphismProperty.monomorphisms Dc := by
    ext x y f
    rw [hM f, hmono_iff f, MorphismProperty.monomorphisms.iff]
  refine Regular.of_ofs ⟨S, hSM⟩ ?_
  rw [← S.e_eq_extremalEpi hSM]
  constructor
  intro X Y Y' T f g f' g' sq hg
  exact (hE g').2 (hst.of_isPullback (sq.map U) ((hE g).1 hg))

/-- Clause (2) of `regular_exact_transfer_of_preservesPullbacks`: regularity transfers along a
conservative functor preserving regular epis, when `Dc` has coequalizers of kernel pairs. -/
theorem regular_transfer_of_preservesPullbacks
    {Dc : Type u'} [Category.{v'} Dc] [HasFiniteLimits Dc] (U : Dc ⥤ C)
    [PreservesLimitsOfShape WalkingCospan U]
    (hmono : ∀ ⦃x y : Dc⦄ (f : x ⟶ y), Mono (U.map f) → Mono f) :
    HasCoequalizersOfKernelPairs Dc → U.ReflectsIsomorphisms →
      (∀ ⦃x y : Dc⦄ (f : x ⟶ y), Nonempty (RegularEpi f) → Nonempty (RegularEpi (U.map f))) →
      Regular C → Regular Dc := by
  have hmono_iff : ∀ ⦃x y : Dc⦄ (f : x ⟶ y), Mono (U.map f) ↔ Mono f :=
    fun _ _ f => ⟨hmono f, fun _ => inferInstance⟩
  intro hcoeq hcons hreg hC
  -- the factorization through the coequalizer of the kernel pair
  have canon : ∀ ⦃x y : Dc⦄ (f : x ⟶ y), ∃ (Q : Dc) (e : x ⟶ Q) (m : Q ⟶ y),
      Nonempty (RegularEpi e) ∧ Mono m ∧ e ≫ m = f := by
    intro x y f
    have hk : IsKernelPair f (pullback.fst f f) (pullback.snd f f) :=
      IsPullback.of_hasPullback f f
    have := hcoeq f _ _ hk
    have he : RegularEpi (coequalizer.π (pullback.fst f f) (pullback.snd f f)) :=
      ⟨_, _, _, coequalizer.condition _ _, coequalizerIsCoequalizer _ _⟩
    refine ⟨_, _, coequalizer.desc f pullback.condition, ⟨he⟩, ?_, coequalizer.π_desc _ _⟩
    apply hmono
    obtain ⟨hUe⟩ := hreg _ ⟨he⟩
    exact mono_map_of_isKernelPair hC U (hk.map U) (coequalizer.condition _ _)
      (coequalizer.π_desc _ _) (extremalEpi_of_regularEpi' hUe)
  let S : OFS Dc := OFS.mk' (extremalEpi Dc) (MorphismProperty.monomorphisms Dc)
    (fun _ _ f => by
      obtain ⟨Q, e, m, ⟨he⟩, hm, hfac⟩ := canon f
      exact ⟨Q, e, m, extremalEpi_of_regularEpi' he, hm, hfac⟩)
    (fun _ _ _ _ _ m he hm => he m hm)
    (leftOrth_isStableUnderRetracts _) inferInstance
  refine regular_transfer_of_ofs U hmono
    ⟨S, fun x y f => ⟨fun hf => ?_, fun hf => ?_⟩, fun x y f => ?_⟩ hC.stable
  · -- an extremal epi of `Dc` is regular, so `U` maps it to a regular epi
    obtain ⟨Q, e, m, ⟨he⟩, hm, hfac⟩ := canon f
    have hfm : Orthogonal f m := hf m hm
    obtain ⟨k, ⟨-, hk2⟩, -⟩ := hfm e (𝟙 _) (by rw [hfac, Category.comp_id])
    have : IsSplitEpi m := ⟨⟨⟨k, hk2⟩⟩⟩
    have : IsIso m := isIso_of_mono_of_isSplitEpi m
    have hreg_f : RegularEpi f := by
      rw [← hfac]
      exact RegularEpi.ofArrowIso
        (Arrow.isoMk (Iso.refl x) (asIso m) (by simp) : Arrow.mk e ≅ Arrow.mk (e ≫ m)) he
    obtain ⟨hUf⟩ := hreg f ⟨hreg_f⟩
    exact extremalEpi_of_regularEpi' hUf
  · have := hcons
    exact extremalEpi_of_map_extremalEpi U hf
  · exact (MorphismProperty.monomorphisms.iff f).trans (hmono_iff f).symm

/-- The exactness clause (3) of `regular_exact_transfer_of_preservesPullbacks`. Let `U : Dc ⥤ C`
preserve pullbacks and reflect monomorphisms. If every equivalence relation of `Dc` has a
coequalizer that `U` preserves, `U` reflects isomorphisms and `C` is Barr-exact, then `Dc` is
Barr-exact. -/
theorem regular_exact_transfer_of_preservesPullbacks_exact
    {Dc : Type u'} [Category.{v'} Dc] [HasFiniteLimits Dc] (U : Dc ⥤ C)
    [PreservesLimitsOfShape WalkingCospan U]
    (hmono : ∀ ⦃x y : Dc⦄ (f : x ⟶ y), Mono (U.map f) → Mono f) :
    (∀ ⦃R x : Dc⦄ (r s : R ⟶ x), IsEquivRel r s →
        HasCoequalizer r s ∧ PreservesColimit (parallelPair r s) U) →
      U.ReflectsIsomorphisms → BarrExact C → BarrExact Dc := by
  intro hce hcons hC
  have := hcons
  have hDreg : Regular Dc := by
    refine regular_transfer_of_preservesPullbacks U hmono
      (fun R x y f r s hk => (hce r s (IsKernelPair.isEquivRel hk)).1) hcons ?_
      hC.regular
    -- `U` preserves regular epis: a regular epi is the coequalizer of its kernel pair
    rintro x y f ⟨hf⟩
    have : EffectiveEpi f := hf.effectiveEpi
    have hcol : IsColimit (Cofork.ofπ f (pullback.condition (f := f) (g := f))) :=
      isColimitCoforkOfEffectiveEpi f _ (limit.isLimit _)
    have hk : IsKernelPair f (pullback.fst f f) (pullback.snd f f) :=
      IsPullback.of_hasPullback f f
    have := (hce _ _ (IsKernelPair.isEquivRel hk)).2
    exact ⟨⟨_, _, _, _, isColimitMapCoconeCoforkEquiv U _ (isColimitOfPreserves U hcol)⟩⟩
  refine BarrExact.of_effective hDreg ?_
  intro R c r s hrs
  obtain ⟨hcq, hpres⟩ := hce r s hrs
  have := hcq
  have := hpres
  have w : r ≫ coequalizer.π r s = s ≫ coequalizer.π r s := coequalizer.condition r s
  have hcol : IsColimit (Cofork.ofπ (coequalizer.π r s) w) := coequalizerIsCoequalizer r s
  have hUrs : IsEquivRel (U.map r) (U.map s) := IsEquivRel.map_of_preservesPullbacks U hrs
  obtain ⟨q, f₁, hk₁, ⟨hcol₁⟩⟩ := hC.effective _ _ hUrs
  have hcolU' : IsColimit (Cofork.ofπ (U.map (coequalizer.π r s))
      (show U.map r ≫ U.map (coequalizer.π r s) = U.map s ≫ U.map (coequalizer.π r s) by
        rw [← U.map_comp, ← U.map_comp, w])) :=
    isColimitMapCoconeCoforkEquiv U w (isColimitOfPreserves U hcol)
  have hfac : U.map (coequalizer.π r s) ≫ (hcolU'.coconePointUniqueUpToIso hcol₁).hom = f₁ := by
    have := IsColimit.comp_coconePointUniqueUpToIso_hom hcolU' hcol₁ WalkingParallelPair.one
    simpa using this
  have hkU : IsKernelPair (U.map (coequalizer.π r s)) (U.map r) (U.map s) := by
    have h2 : IsKernelPair (U.map (coequalizer.π r s) ≫
        (hcolU'.coconePointUniqueUpToIso hcol₁).hom) (U.map r) (U.map s) := by
      rw [hfac]; exact hk₁
    exact h2.cancel_right_of_mono
  have : ReflectsLimitsOfShape WalkingCospan U := reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact ⟨_, _, isKernelPair_of_map U w hkU, ⟨hcol⟩⟩


/-- Transfer of regularity and exactness along a pullback-preserving functor that reflects
monomorphisms, out of a finitely complete category, with the factorization-system notions
(`UlmerBialgebras.IsEquivRel`, `UlmerBialgebras.extremalEpi`); `lem_6_5` is proved from it. -/
theorem regular_exact_transfer_of_preservesPullbacks {Dc : Type u'} [Category.{v'} Dc]
    [HasFiniteLimits Dc] (U : Dc ⥤ C)
    [PreservesLimitsOfShape WalkingCospan U]
    (hmono : ∀ ⦃x y : Dc⦄ (f : x ⟶ y), Mono (U.map f) → Mono f) :
    -- (1)
    ((∃ S : OFS Dc, (∀ ⦃x y : Dc⦄ (f : x ⟶ y), S.E f ↔ extremalEpi C (U.map f)) ∧
        (∀ ⦃x y : Dc⦄ (f : x ⟶ y), S.M f ↔ Mono (U.map f))) →
      (extremalEpi C).IsStableUnderBaseChange → Regular Dc) ∧
    -- (2)
    (HasCoequalizersOfKernelPairs Dc → U.ReflectsIsomorphisms →
      (∀ ⦃x y : Dc⦄ (f : x ⟶ y), Nonempty (RegularEpi f) → Nonempty (RegularEpi (U.map f))) →
      Regular C → Regular Dc) ∧
    -- (3)
    ((∀ ⦃R x : Dc⦄ (r s : R ⟶ x), IsEquivRel r s →
        HasCoequalizer r s ∧ PreservesColimit (parallelPair r s) U) →
      U.ReflectsIsomorphisms → BarrExact C → BarrExact Dc) :=
  ⟨regular_transfer_of_ofs U hmono, regular_transfer_of_preservesPullbacks U hmono,
    regular_exact_transfer_of_preservesPullbacks_exact U hmono⟩

end Sec6

end UlmerBialgebras.Paper
