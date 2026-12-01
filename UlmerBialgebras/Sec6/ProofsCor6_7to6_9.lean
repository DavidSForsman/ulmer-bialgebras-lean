module

public import UlmerBialgebras.Sec6.ProofsThm6_6
public import Foundations.CategoryTheory.Category.ThinShape
public import Mathlib.CategoryTheory.Category.ULift
public import UlmerBialgebras.Sec6.Lemmas.Cor6_7to6_9Steps

/-! # Corollaries 6.7 to 6.9: factorization and exactness of theories (proofs)

## Main results

* `UlmerBialgebras.Paper.cor_6_7`: Corollary 6.7: given orthogonal factorization systems on the
  `M_c`, the lifted system is the unique one on `M^T` preserved by `U` when `T` is algebraic and
  each `M(B)` preserves the left classes componentwise, when `T` is coalgebraic and each `M(B)`
  preserves the right classes componentwise, or when each `M(B)` preserves both classes
  componentwise.
* `UlmerBialgebras.Paper.uB_reflectsIsomorphisms`: `U_B : Bialg(B) → c` reflects isomorphisms.
* `UlmerBialgebras.Paper.cor_6_8`: Corollary 6.8 (exactness reflection principle): under its
  hypotheses, `Bialg(B₁)` has pullbacks and reflexive coequalizers, `Fb` preserves them and reflects
  isomorphisms, and `Bialg(B₁)` is Barr-exact if `Bialg(B₂)` is and `Bialg(B₁)` has a terminal
  object.
* `UlmerBialgebras.Paper.cor_6_9`: Corollary 6.9: under its hypotheses, `M^{T₂}` is Barr-exact if
  `M^{T₁}` is, for algebraic theories `T₁ ⊆ T₂` over 1-signatures `σ₁ ⊆ σ₂`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollaries 6.7, 6.8 and 6.9
-/

@[expose] public section

universe u v w u' v' w₀ u₁ v₁ u₂ v₂ u₃ s s₁ s₂ s₃

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-- **Corollary 6.7** ([forsman2026syntactic]): let each `M_c` carry an orthogonal factorization
system. (1) If `T` is algebraic and each `M(B)` preserves the left classes componentwise, or `T` is
coalgebraic and each `M(B)` preserves the right classes componentwise, then
`(U⁻¹∏ₛE_{c_s}, U⁻¹∏ₛM_{c_s})` is the unique OFS on `M^T` preserved by `U`; (2) the same holds for
any `T` if each `M(B)` preserves both classes componentwise. -/
theorem cor_6_7 {Sg : TwoSig.{u₁, u₂, u₃}} (M : Model Sg Cat.{v, max u v})
    (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg) [HasChosenProductsOfSize.{s₁} Cat.{v, max u v}]
    [HasChosenProductsOfSize.{s₂} Cat.{v, max u v}] (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃} Cat.{v, max u v}]
    (S : ∀ c : Sg.Cat, OFS (M.obj c : Type (max u v))) :
    (T.IsAlgebraic → (∀ B, PreservesLeftClassComponentwise M S B) →
        HasUniqueLiftedOFS M S sg T) ∧
      (T.IsCoalgebraic → (∀ B, PreservesRightClassComponentwise M S B) →
        HasUniqueLiftedOFS M S sg T) ∧
      ((∀ B, PreservesLeftClassComponentwise M S B) →
        (∀ B, PreservesRightClassComponentwise M S B) → HasUniqueLiftedOFS M S sg T) := by
  refine ⟨fun halg hBE => ?_, fun hco hBM => ?_, fun hBE hBM => ?_⟩
  · have hB := fun B => fn_repPreservesLeft M S B (hBE B)
    exact hasUniqueLiftedOFS_of_rep M S sg T
      (fun f => M.tm_repPreservesLeft sg _ hB (sg.fndom f))
      (fun f => tm_repPreservesRight_of_isVar M sg _ (sg.fncod f) (halg.1 f))
      (fun r => M.tm_repPreservesLeft sg _ hB (T.dom r))
      (fun r => tm_repPreservesRight_of_isVar M sg _ (T.cod r) (halg.2 r))
  · have hB := fun B => fn_repPreservesRight M S B (hBM B)
    exact hasUniqueLiftedOFS_of_rep M S sg T
      (fun f => tm_repPreservesLeft_of_isVar M sg _ (sg.fndom f) (hco.1 f))
      (fun f => M.tm_repPreservesRight sg _ hB (sg.fncod f))
      (fun r => tm_repPreservesLeft_of_isVar M sg _ (T.dom r) (hco.2 r))
      (fun r => M.tm_repPreservesRight sg _ hB (T.cod r))
  · have hL := fun B => fn_repPreservesLeft M S B (hBE B)
    have hR := fun B => fn_repPreservesRight M S B (hBM B)
    exact hasUniqueLiftedOFS_of_rep M S sg T
      (fun f => M.tm_repPreservesLeft sg _ hL (sg.fndom f))
      (fun f => M.tm_repPreservesRight sg _ hR (sg.fncod f))
      (fun r => M.tm_repPreservesLeft sg _ hL (T.dom r))
      (fun r => M.tm_repPreservesRight sg _ hR (T.cod r))

/-- **Corollary 6.8** ([forsman2026syntactic]), the exactness reflection principle. Let
`F : c₁ ⥤ c₂` and `Fb : E₁ ⥤ E₂` be functors between the categories and the categories of
bialgebras of two bialgebraic data, with `Fb ⋙ U₂ = U₁ ⋙ F`. Suppose that `c₁` has pullbacks and
reflexive coequalizers; that `F` preserves them and reflects isomorphisms; that the functors `f` of
both data preserve reflexive coequalizers and their `f'` send regular epimorphisms to
epimorphisms; and that the functors `g` preserve pullbacks and their `g'` preserve jointly monic
cones over cospans. Then `E₁` has pullbacks and reflexive coequalizers, `Fb` preserves them and
reflects isomorphisms, and `E₁` is Barr-exact when `E₂` is and `E₁` has a terminal object. -/
theorem cor_6_8 (B₁ B₂ : BialgDatum (Obj := Cat.{v, max u v})) (E₁ : Equifier B₁.α B₁.β)
    (E₂ : Equifier B₂.α B₂.β) (F : B₁.c ⟶ B₂.c) (Fb : E₁.pt ⟶ E₂.pt)
    (hsq : Fb ≫ B₂.uB E₂ = B₁.uB E₁ ≫ F)
    [HasPullbacks (B₁.c : Type (max u v))] [HasReflexiveCoequalizers (B₁.c : Type (max u v))]
    [PreservesLimitsOfShape WalkingCospan F.toFunctor]
    [PreservesColimitsOfShape WalkingReflexivePair F.toFunctor]
    [F.toFunctor.ReflectsIsomorphisms]
    [PreservesColimitsOfShape WalkingReflexivePair (B₁.f).toFunctor]
    [PreservesColimitsOfShape WalkingReflexivePair (B₂.f).toFunctor]
    (hF'₁ : ∀ ⦃a b : (B₁.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Epi ((B₁.f').toFunctor.map e))
    (hF'₂ : ∀ ⦃a b : (B₂.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Epi ((B₂.f').toFunctor.map e))
    [PreservesLimitsOfShape WalkingCospan (B₁.g).toFunctor]
    [PreservesLimitsOfShape WalkingCospan (B₂.g).toFunctor]
    (hG'₁ : PreservesJointMonoOfShape WalkingCospan (B₁.g').toFunctor)
    (hG'₂ : PreservesJointMonoOfShape WalkingCospan (B₂.g').toFunctor) :
    HasPullbacks (E₁.pt : Type (max u v)) ∧ HasReflexiveCoequalizers (E₁.pt : Type (max u v)) ∧
      Nonempty (PreservesLimitsOfShape WalkingCospan Fb.toFunctor) ∧
      Nonempty (PreservesColimitsOfShape WalkingReflexivePair Fb.toFunctor) ∧
      Fb.toFunctor.ReflectsIsomorphisms ∧
      (BarrExact (E₂.pt : Type (max u v)) → HasTerminal (E₁.pt : Type (max u v)) →
        BarrExact (E₁.pt : Type (max u v))) := by
  let U₁ : (E₁.pt : Type (max u v)) ⥤ (B₁.c : Type (max u v)) := (B₁.uB E₁).toFunctor
  let U₂ : (E₂.pt : Type (max u v)) ⥤ (B₂.c : Type (max u v)) := (B₂.uB E₂).toFunctor
  let Fb' : (E₁.pt : Type (max u v)) ⥤ (E₂.pt : Type (max u v)) := Fb.toFunctor
  let F' : (B₁.c : Type (max u v)) ⥤ (B₂.c : Type (max u v)) := F.toFunctor
  have hsq' : Fb' ⋙ U₂ = U₁ ⋙ F' := congr(($hsq).toFunctor)
  have := uB_preservesPullbacks B₁ E₁ hG'₁
  have hpb : HasPullbacks (E₁.pt : Type (max u v)) := uB_hasPullbacks B₁ E₁ hG'₁
  have := uB_reflectsIsomorphisms B₁ E₁
  obtain ⟨_, _⟩ := uB_reflexiveCoequalizers B₁ E₁ hF'₁
  have hrefl : HasReflexiveCoequalizers (E₁.pt : Type (max u v)) := hasReflexiveCoequalizers_iff.1
      inferInstance
  have hFbpb : PreservesLimitsOfShape WalkingCospan Fb' :=
    preservesPullbacks_of_bialgSquare hsq hG'₂
  have hFbco : PreservesColimitsOfShape WalkingReflexivePair Fb' :=
    preservesReflexiveCoequalizers_of_bialgSquare hsq hF'₂
  have hcons : Fb'.ReflectsIsomorphisms := reflectsIsomorphisms_of_bialgSquare hsq
  refine ⟨(hpb : HasPullbacks (E₁.pt : Type (max u v))),
    (hrefl : HasReflexiveCoequalizers (E₁.pt : Type (max u v))),
    (⟨hFbpb⟩ : Nonempty (PreservesLimitsOfShape WalkingCospan Fb.toFunctor)),
    (⟨hFbco⟩ : Nonempty (PreservesColimitsOfShape WalkingReflexivePair Fb.toFunctor)),
    (hcons : Fb.toFunctor.ReflectsIsomorphisms), fun hex₂ hterm₁ => ?_⟩
  have := hterm₁
  have : HasFiniteLimits (E₁.pt : Type (max u v)) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have hmono : ∀ ⦃x y : (E₁.pt : Type (max u v))⦄ (f : x ⟶ y), Mono (Fb'.map f) → Mono f :=
    fun _ _ f hf => mono_of_mono_map_of_reflectsIsomorphisms Fb' f hf
  exact regular_exact_transfer_of_preservesPullbacks_exact Fb' hmono
    (by
      intro R x r s hrs
      have : IsReflexivePair r s := hrs.isReflexivePair
      exact ⟨inferInstance, preservesColimit_parallelPair_of_reflexive Fb' r s⟩)
    hcons hex₂

/-- **Corollary 6.9** ([forsman2026syntactic]): let `σ₁ ⊆ σ₂` be 1-signatures with the same sorts,
here `σ₁ = sg.restrictFn jFn`, and `T₁ ⊆ T₂` algebraic theories, here
`T₁ = T.restrictSig jFn jEq lhs₁ rhs₁`, whose equation paths translate to those of `T₂ = T`.
If each `M_c` has finite limits and reflexive coequalizers, each `M(B)` preserves reflexive
coequalizers componentwise and `M^{T₁}` is exact, then `M^{T₂}` is exact. -/
theorem cor_6_9 {Sg : TwoSig.{u₁, u₂, u₃}} (M : Model Sg Cat.{v, max u v})
    (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg) [HasChosenProductsOfSize.{s₁} Cat.{v, max u v}]
    [HasChosenProductsOfSize.{s₂} Cat.{v, max u v}] {Fn₁ : Type s₂} (jFn : Fn₁ → sg.Fn)
    (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg) [HasChosenProductsOfSize.{s₃} Cat.{v, max u v}]
    {E : Type s₃} (jEq : E → T.Eqn)
    (lhs₁ rhs₁ : ∀ r : E, (sg.restrictFn jFn).Path (T.dom (jEq r)) (T.cod (jEq r)))
    (hlhs : ∀ r : E, OneSig.Path.ofRestrictFn jFn (lhs₁ r) = T.lhs (jEq r))
    (hrhs : ∀ r : E, OneSig.Path.ofRestrictFn jFn (rhs₁ r) = T.rhs (jEq r))
    (halg : T.IsAlgebraic)
    (hlim : ∀ c : Sg.Cat, HasFiniteLimits (M.obj c : Type (max u v)))
    (hrc : ∀ c : Sg.Cat, HasReflexiveCoequalizers (M.obj c : Type (max u v)))
    (hB : ∀ B : Sg.Fun, PreservesColimitsComponentwise M WalkingReflexivePair B)
    [BarrExact (M.thyObj (sg.restrictFn jFn) (T.restrictSig jFn jEq lhs₁ rhs₁) :
      Type (max u v))] :
    BarrExact (M.thyObj sg T : Type (max u v)) := by
  let sg₁ := sg.restrictFn jFn
  let T₁ := T.restrictSig jFn jEq lhs₁ rhs₁
  let B₁ := modelDatum M sg T
  let B₂ := modelDatum M sg₁ T₁
  let E₁ : Equifier B₁.α B₁.β :=
    Equifier.conj (M.thyEquif sg T) (M.sigCell_eq sg T T.dom) (M.sigCell_eq sg T T.cod).symm
  let E₂ : Equifier B₂.α B₂.β :=
    Equifier.conj (M.thyEquif sg₁ T₁) (M.sigCell_eq sg₁ T₁ T₁.dom)
      (M.sigCell_eq sg₁ T₁ T₁.cod).symm
  -- `F` is the identity of `M₀`, as `σ₁` and `σ₂` have the same sorts
  let F : B₁.c ⟶ B₂.c := 𝟙 B₁.c
  have hsq : M.thySubSigForget sg jFn T jEq lhs₁ rhs₁ hlhs hrhs ≫ B₂.uB E₂ = B₁.uB E₁ ≫ F :=
    (M.thySubSigForget_thyForget sg jFn T jEq lhs₁ rhs₁ hlhs hrhs).trans
      (Category.comp_id _).symm
  have : PreservesLimitsOfShape WalkingCospan F.toFunctor :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (𝟭 _))
  have : PreservesColimitsOfShape WalkingReflexivePair F.toFunctor :=
    inferInstanceAs (PreservesColimitsOfShape WalkingReflexivePair (𝟭 _))
  have : F.toFunctor.ReflectsIsomorphisms := inferInstanceAs (𝟭 _).ReflectsIsomorphisms
  -- `M₀` has finite limits and reflexive coequalizers
  have hlim' : ∀ (x : Cat.{v, max u v}) (c : Sg.Cat), HasFiniteLimits (x ⟶ M.obj c) :=
    fun x c => have := hlim c; hasFiniteLimits_of_equivalence (catHomEquivalence x (M.obj c))
  have := M.hasFiniteLimits_hom_P0 sg hlim' One
  have : HasFiniteLimits ((M.P0 sg).pt : Type (max u v)) :=
    hasFiniteLimits_of_equivalence ((catHomEquivalence One (M.P0 sg).pt).trans
      (oneEquiv (M.P0 sg).pt)).symm
  have : HasPullbacks (B₁.c : Type (max u v)) :=
    inferInstanceAs (HasPullbacks ((M.P0 sg).pt : Type (max u v)))
  have := fun c => hasReflexiveCoequalizers_iff.2 (hrc c)
  have : HasColimitsOfShape WalkingReflexivePair ((M.P0 sg).pt : Type (max u v)) :=
    Adjunction.hasColimitsOfShape_of_equivalence (Product.toPi (M.P0 sg))
  have : HasReflexiveCoequalizers (B₁.c : Type (max u v)) := hasReflexiveCoequalizers_iff.1 this
  -- the arity and coarity data of both theories
  have halg₁ : T₁.IsAlgebraic := halg.restrictSig jFn jEq lhs₁ rhs₁
  obtain ⟨_, hF'₁⟩ := modelDatum_arity M sg T hlim hB
  obtain ⟨_, hF'₂⟩ := modelDatum_arity M sg₁ T₁ hlim hB
  obtain ⟨_, hG'₁⟩ := modelDatum_coarity M sg T hlim halg
  obtain ⟨_, hG'₂⟩ := modelDatum_coarity M sg₁ T₁ hlim halg₁
  -- `M^{T₂}` has a terminal object
  have : HasFiniteLimits (One.{v, max u v} ⟶ M.thyObj sg T) :=
    M.hasFiniteLimits_hom_thyObj sg hlim' T halg One
  have : HasFiniteLimits (M.thyObj sg T : Type (max u v)) :=
    hasFiniteLimits_of_equivalence ((catHomEquivalence One (M.thyObj sg T)).trans
      (oneEquiv (M.thyObj sg T))).symm
  obtain ⟨-, -, -, -, -, h⟩ := cor_6_8.{u, v} B₁ B₂ E₁ E₂ F
    (M.thySubSigForget sg jFn T jEq lhs₁ rhs₁ hlhs hrhs) hsq hF'₁ hF'₂ hG'₁ hG'₂
  exact h (inferInstanceAs (BarrExact (M.thyObj sg₁ T₁ : Type (max u v))))
    (inferInstanceAs (HasTerminal (M.thyObj sg T : Type (max u v))))

end UlmerBialgebras.Paper
