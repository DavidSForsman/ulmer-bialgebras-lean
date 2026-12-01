module

public import UlmerBialgebras.Sec6.Proofs
public import Foundations.CategoryTheory.Factorization.RegularCharacterization
public import Foundations.CategoryTheory.Category.ThinShape
public import UlmerBialgebras.Sec6.Lemmas.Thm6_6Steps

/-! # Theorem 6.6: factorization and exactness of bialgebras (proofs)

## Main results

* `UlmerBialgebras.Paper.thm_6_6_1`: Theorem 6.6 (1): if `F(E') ⊥ G(M')` and `F'(E') ⊥_! G'(M')`,
  then `(U_B⁻¹E', U_B⁻¹M')` is the unique orthogonal factorization system on `Bialg(B)` preserved by
  `U_B`.
* `UlmerBialgebras.Paper.thm_6_6_2`: Theorem 6.6 (2): under its hypotheses, `Bialg(B)` is regular,
  `U_B` strictly creates pullbacks and `U_B` preserves regular epimorphisms.
* `UlmerBialgebras.Paper.thm_6_6_3`: Theorem 6.6 (3): under its hypotheses, `Bialg(B)` is
  Barr-exact.
* `UlmerBialgebras.Paper.thm_6_6_3_coeq`: Theorem 6.6 (3), creation clause: `U_B` strictly creates
  the coequalizer of each kernel pair in `Bialg(B)`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 6.6
-/

@[expose] public section

universe u v w u' v' w₀ u₁ v₁ u₂ v₂

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-- **Theorem 6.6 (1)** ([forsman2026syntactic]): if `F(E') ⊥ G(M')` and `F'(E') ⊥_! G'(M')`, then
`(U_B⁻¹E', U_B⁻¹M')` is the unique orthogonal factorization system on `Bialg(B)` preserved
by `U_B`. -/
theorem thm_6_6_1 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    (S : OFS (B.c : Type (max u v)))
    (horth : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      Orthogonal ((B.f).toFunctor.map e) ((B.g).toFunctor.map m))
    (horth' : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 ((B.f').toFunctor.map e)
        ((B.g').toFunctor.map m)) :
    ∃ P : OFS (E.pt : Type (max u v)),
      (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
        P.E f ↔ S.E ((B.uB E).toFunctor.map f)) ∧
      (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
        P.M f ↔ S.M ((B.uB E).toFunctor.map f)) ∧
      ∀ P' : OFS (E.pt : Type (max u v)),
        (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
          P'.E f → S.E ((B.uB E).toFunctor.map f)) →
        (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
          P'.M f → S.M ((B.uB E).toFunctor.map f)) → P' = P :=
  ⟨bialgOFS B E S horth horth', bialgOFS_E B E S horth horth', bialgOFS_M B E S horth horth',
    fun _ hE hM => OFS.ext_of_le (fun _ _ f h => (bialgOFS_E B E S horth horth' f).2 (hE f h))
      (fun _ _ f h => (bialgOFS_M B E S horth horth' f).2 (hM f h))⟩

/-- **Theorem 6.6 (2)** ([forsman2026syntactic]): over a regular category with `M'` the
monomorphisms, if `Bialg(B)` has a terminal object, `F` preserves regular epis, `F'(E') ⊥_! G'(M')`,
`G` preserves pullbacks and `G'` the joint monicness of pullback projections, then `Bialg(B)` is
regular, `U_B` strictly creates pullbacks (limits of the two-legged wide pullback shape) and
preserves regular epimorphisms. -/
theorem thm_6_6_2 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    (S : OFS (B.c : Type (max u v))) [Regular (B.c : Type (max u v))]
    (hM : S.M = MorphismProperty.monomorphisms (B.c : Type (max u v)))
    (hterm : HasTerminal (E.pt : Type (max u v)))
    (hF : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Nonempty (RegularEpi ((B.f).toFunctor.map e)))
    (horth' : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 ((B.f').toFunctor.map e)
        ((B.g').toFunctor.map m))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor) :
    Regular (E.pt : Type (max u v)) ∧
      (∀ (J : Cat.{v, max u v}) (_ : WalkingCospan ≌ (J : Type (max u v)))
        (d : J ⟶ E.pt), StrictlyCreatesRightKan (toOne J) d (B.uB E)) ∧
      ∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y), Nonempty (RegularEpi f) →
        Nonempty (RegularEpi ((B.uB E).toFunctor.map f)) := by
  have hreg : Regular (B.c : Type (max u v)) := inferInstance
  have : HasFiniteLimits (B.c : Type (max u v)) := hreg.hasFiniteLimits
  have := uB_faithful B E
  have := uB_preservesPullbacks B E hG'
  have := uB_hasPullbacks B E hG'
  have := hterm
  have : HasFiniteLimits (E.pt : Type (max u v)) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have hSE : S.E = extremalEpi (B.c : Type (max u v)) := S.e_eq_extremalEpi hM
  have horth : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      Orthogonal ((B.f).toFunctor.map e) ((B.g).toFunctor.map m) := by
    intro a b c d e m he hm
    rw [hSE] at he
    rw [hM] at hm
    have : Mono m := hm
    obtain ⟨hr⟩ := regularEpi_of_extremalEpi_of_regular hreg he
    obtain ⟨hFr⟩ := hF e ⟨hr⟩
    exact extremalEpi_of_regularEpi' hFr _ (by
      rw [MorphismProperty.monomorphisms.iff]; infer_instance)
  obtain ⟨P, hPE, hPM, -⟩ := thm_6_6_1 B E S horth horth'
  have hPE' : ∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
      P.E f ↔ extremalEpi (B.c : Type (max u v)) ((B.uB E).toFunctor.map f) :=
    fun _ _ f => (hPE f).trans (by rw [hSE])
  have hPM' : ∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
      P.M f ↔ Mono ((B.uB E).toFunctor.map f) :=
    fun _ _ f => (hPM f).trans (by rw [hM])
  have hreg' : Regular (E.pt : Type (max u v)) :=
    (regular_exact_transfer_of_preservesPullbacks (B.uB E).toFunctor
      (fun _ _ _ h => Functor.mono_of_mono_map _ h)).1 ⟨P, hPE', hPM'⟩ hreg.stable
  have hPmono : P.M = MorphismProperty.monomorphisms (E.pt : Type (max u v)) := by
    ext x y f
    rw [hPM' f, MorphismProperty.monomorphisms.iff]
    exact ⟨fun h => Functor.mono_of_mono_map _ h, fun _ => inferInstance⟩
  refine ⟨hreg', fun J e d => uB_strictlyCreates_of_equiv B E hG' J e d, ?_⟩
  rintro x y f ⟨hf⟩
  have h1 : P.E f := by
    rw [P.e_eq_extremalEpi hPmono]
    exact extremalEpi_of_regularEpi' hf
  exact regularEpi_of_extremalEpi_of_regular hreg ((hPE' f).1 h1)

/-- **Theorem 6.6 (3)** ([forsman2026syntactic]): over an exact category, if `Bialg(B)` has a
terminal object, `F` preserves coequalizers of kernel pairs, `F'` maps regular epis to epis, `G`
preserves pullbacks and `G'` the joint monicness of pullback projections, then `Bialg(B)` is exact.
(The clause that `U_B` strictly creates coequalizers of kernel pairs is `thm_6_6_3_coeq`.) -/
theorem thm_6_6_3 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    [BarrExact (B.c : Type (max u v))] (hterm : HasTerminal (E.pt : Type (max u v)))
    (hF : PreservesCoequalizersOfKernelPairs (B.f).toFunctor)
    (hF' : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Epi ((B.f').toFunctor.map e))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor) :
    BarrExact (E.pt : Type (max u v)) := by
  have hex : BarrExact (B.c : Type (max u v)) := inferInstance
  have : HasFiniteLimits (B.c : Type (max u v)) := hex.regular.hasFiniteLimits
  have := uB_faithful B E
  have := uB_preservesPullbacks B E hG'
  have := uB_hasPullbacks B E hG'
  have := hterm
  have : HasFiniteLimits (E.pt : Type (max u v)) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  obtain ⟨S, hSM⟩ := hex.regular.exists_ofs
  have hSE : S.E = extremalEpi (B.c : Type (max u v)) := S.e_eq_extremalEpi hSM
  have hFreg := nonempty_regularEpi_map_of_preserves (B.f).toFunctor hF
  have horth' : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 ((B.f').toFunctor.map e)
        ((B.g').toFunctor.map m) := by
    intro a b c d e m he _ _ _ _ k k' h1 _ h1' _
    rw [hSE] at he
    have := hF' e (regularEpi_of_extremalEpi_of_regular hex.regular he)
    exact (cancel_epi _).1 (h1.trans h1'.symm)
  have hreg' :=
      (thm_6_6_2 B E S hSM hterm hFreg horth' hG').1
  -- `U` is conservative, via the lifted factorization system of Theorem 6.6 (1)
  have horth : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      Orthogonal ((B.f).toFunctor.map e) ((B.g).toFunctor.map m) := by
    intro a b c d e m he hm
    rw [hSE] at he
    rw [hSM] at hm
    have : Mono m := hm
    obtain ⟨hr⟩ := regularEpi_of_extremalEpi_of_regular hex.regular he
    obtain ⟨hFr⟩ := hFreg e ⟨hr⟩
    exact extremalEpi_of_regularEpi' hFr _ (by
      rw [MorphismProperty.monomorphisms.iff]; infer_instance)
  obtain ⟨P, hPE, hPM, -⟩ := thm_6_6_1 B E S horth horth'
  have hPmono : P.M = MorphismProperty.monomorphisms (E.pt : Type (max u v)) := by
    ext x y f
    rw [hPM f, hSM, MorphismProperty.monomorphisms.iff, MorphismProperty.monomorphisms.iff]
    exact ⟨fun h => Functor.mono_of_mono_map _ h, fun _ => inferInstance⟩
  have hcons : (B.uB E).toFunctor.ReflectsIsomorphisms := by
    constructor
    intro x y f hf
    have h1 : P.E f := (hPE f).2 (by rw [hSE]; exact extremalEpi_of_isIso _)
    rw [P.e_eq_extremalEpi hPmono] at h1
    have := hf
    exact isIso_of_extremalEpi_of_mono h1
      ((B.uB E).toFunctor.mono_of_mono_map inferInstance)
  refine (regular_exact_transfer_of_preservesPullbacks (B.uB E).toFunctor
    (fun _ _ _ h => Functor.mono_of_mono_map _ h)).2.2 ?_ hcons hex
  exact fun R x r s hrs => coeq_equivRel_uB B E hex hF hF' hG' r s hrs

/-- **Theorem 6.6 (3), creation clause** ([forsman2026syntactic], §6): under the hypotheses of
Theorem 6.6 (3) without the terminal object, `U_B` strictly creates the coequalizer of every
kernel pair, for each presentation `J` of the walking parallel pair. -/
theorem thm_6_6_3_coeq (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    [BarrExact (B.c : Type (max u v))]
    (hF : PreservesCoequalizersOfKernelPairs (B.f).toFunctor)
    (hF' : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Epi ((B.f').toFunctor.map e))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor)
    ⦃R a b : (E.pt : Type (max u v))⦄ (f : a ⟶ b) (r s : R ⟶ a) (hk : IsKernelPair f r s) :
    ∀ (J : Cat.{v, max u v}) (e : WalkingParallelPair ≌ (J : Type (max u v))),
      StrictlyCreatesLeftKan (toOne J) (e.inverse ⋙ parallelPair r s).toCatHom (B.uB E) := by
  intro J e
  have hex : BarrExact (B.c : Type (max u v)) := inferInstance
  let U : (E.pt : Type (max u v)) ⥤ (B.c : Type (max u v)) := (B.uB E).toFunctor
  have : HasFiniteLimits (B.c : Type (max u v)) := hex.regular.hasFiniteLimits
  have : PreservesLimit (cospan f f) U := uB_preservesLimit_cospan B E hG' f f
  have hkU : IsKernelPair (U.map f) (U.map r) (U.map s) := hk.map U
  exact uB_strictlyCreates_coeq B E hex hF hF' r s (IsKernelPair.isEquivRel hkU) J e

end UlmerBialgebras.Paper
