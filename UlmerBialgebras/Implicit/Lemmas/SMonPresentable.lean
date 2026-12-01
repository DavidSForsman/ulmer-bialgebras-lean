module

public import UlmerBialgebras.Sec4.Lemmas.FieldAccessibility
public import UlmerBialgebras.Sec6.Lemmas.LocModel
public import UlmerBialgebras.Sec2.Proofs
public import UlmerBialgebras.Sec3.Proofs
public import UlmerBialgebras.Sec4.Proofs
public import UlmerBialgebras.Sec5.ProofsViaSec7
public import UlmerBialgebras.Sec2.Basic.PresentablePi
public import UlmerBialgebras.Sec4.Kan.ColimKanCreates
public import Foundations.CategoryTheory.Presentable.Complete

/-!
# Local presentability of the models of a theory over `Σ_SMon`

Not a result of the paper. Let `A` be a symmetric monoidal category, `M` its `Σ_SMon`-model
(`UlmerBialgebras.Paper.Loc.smonModel`), and `T` a theory over `Σ_SMon` whose sorts, function
symbols and equations form types in `Type`.

* **Accessibility** (Theorem 5.11). If `A` is locally presentable and every `X ⊗ -` is
  `κ`-accessible for one regular cardinal `κ`, the category `M^T` is accessible. This is the first
  clause of Theorem 5.11 for the bialgebraic datum `B_{M,T}` (Proposition 3.15): the powers of `A`
  are locally presentable, and the supports of `B_{M,T}` are accessible because every term
  preserves `κ`-filtered colimits (Lemma 4.16).
* **Filtered colimits.** If `A` has filtered colimits and every `X ⊗ -` preserves them, the
  forgetful functor `U : M^T → M₀` strictly creates them, since filtered categories are sifted
  (Corollary 4.17). So `M^T` has them.
* **Coalgebraic theories.** Under the hypotheses of the first item, `M^T` is locally presentable
  for a coalgebraic theory `T`: the forgetful functor `U` then strictly creates all colimits (the
  paragraph after Corollary 4.11), so `M^T` is cocomplete, and a cocomplete accessible category is
  locally presentable. The theories of comonoids and of cocommutative comonoids are coalgebraic.

## Main results

* `UlmerBialgebras.Paper.Loc.smon_isAccessibleCategory_thyObj`: `M^T` is accessible.
* `UlmerBialgebras.Paper.Loc.smon_hasFilteredColimits_thyObj`: `M^T` has filtered colimits.
* `UlmerBialgebras.Paper.Loc.smon_isLocallyPresentable_thyObj_of_isCoalgebraic`: `M^T` is locally
  presentable for a coalgebraic theory `T`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Proposition 3.15, the paragraph after Corollary 4.11, Lemma 4.16, Corollary 4.17 and Theorem 5.11
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory Limits MonoidalCategory

/-- The object of bialgebras is accessible if the model's sorts and terms are accessible and
the product of the carrier sorts is locally presentable. -/
theorem isAccessibleCategory_thyObj_of_tm {Sg : TwoSig}
    (M : Model Sg Cat.{v, max u v}) (sg : OneSig.{_, _, _, 0, 0} Sg)
    (T : Theory.{_, _, _, 0, 0, 0} sg)
    [IsLocallyPresentable.{v} ((modelDatum M sg T).c : Type (max u v))]
    [∀ c, IsAccessibleCategory.{v} (M.obj c : Type (max u v))]
    (hTm : ∀ {c : Sg.Cat} (t : sg.CTrm c),
      Functor.IsAccessible.{v} (M.tm sg t).toFunctor) :
    IsAccessibleCategory.{v} (M.thyObj sg T : Type (max u v)) := by
  obtain ⟨E, hpt, -⟩ := (prop_3_15 M sg T).2
  have : IsAccessibleCategory.{v} ((modelDatum M sg T).x : Type (max u v)) :=
    smallIndexPi_isAccessibleCategory (fun f => (M.obj (sg.fnty f) : Type (max u v)))
  have : IsAccessibleCategory.{v} ((modelDatum M sg T).y : Type (max u v)) :=
    smallIndexPi_isAccessibleCategory (fun r => (M.obj (T.eqty r) : Type (max u v)))
  have : ∀ {c : Sg.Cat} (t : sg.CTrm c), Functor.IsAccessible.{v} (M.tm sg t).toFunctor := hTm
  have : Functor.IsAccessible.{v} (modelDatum M sg T).f.toFunctor :=
    smallIndexPi_isAccessible fun f => (M.tm sg (sg.fndom f)).toFunctor
  have : Functor.IsAccessible.{v} (modelDatum M sg T).g.toFunctor :=
    smallIndexPi_isAccessible fun f => (M.tm sg (sg.fncod f)).toFunctor
  have : Functor.IsAccessible.{v} (modelDatum M sg T).f'.toFunctor :=
    smallIndexPi_isAccessible fun r => (M.tm sg (T.dom r)).toFunctor
  have : Functor.IsAccessible.{v} (modelDatum M sg T).g'.toFunctor :=
    smallIndexPi_isAccessible fun r => (M.tm sg (T.cod r)).toFunctor
  exact hpt ▸ (thm_5_11 (modelDatum M sg T) E).1.1

variable (A : Type (max u v)) [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A]

/-- If every functor `X ⊗ -` is `κ`-accessible, every term over `Σ_SMon` is interpreted in `A` by a
`κ`-accessible functor: `κ`-filtered categories are sifted (Lemma 4.16). -/
theorem smon_tm_isCardinalAccessible (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (hA : ∀ X : A, (tensorLeft X).IsCardinalAccessible κ)
    (sg : OneSig.{_, _, _, 0, 0} SigEx.smonSig) {c : SigEx.smonSig.Cat} (t : sg.CTrm c) :
    ((smonModel A).tm sg t).toFunctor.IsCardinalAccessible κ := ⟨fun J _ _ =>
  have := isFiltered_of_isCardinalFiltered J κ
  have : IsSifted J := IsFiltered.isSifted
  preservesColimitsOfShape_tm (smonModel A) sg J
    (smon_colimitsComponentwise J fun X =>
      have := hA X
      Functor.preservesColimitsOfShape_of_isCardinalAccessible (tensorLeft X) κ J) t⟩

/-- **`M^T` is accessible** for the `Σ_SMon`-model `M` of a locally presentable symmetric monoidal
category `A` whose functors `X ⊗ -` are `κ`-accessible for a regular cardinal `κ`: the
accessibility clause of Theorem 5.11 for the bialgebraic datum `B_{M,T}`, whose object of
bialgebras is `M^T` (Proposition 3.15). -/
theorem smon_isAccessibleCategory_thyObj [IsLocallyPresentable.{v} A] (κ : Cardinal.{v})
    [Fact κ.IsRegular] (hA : ∀ X : A, (tensorLeft X).IsCardinalAccessible κ)
    (sg : OneSig.{_, _, _, 0, 0} SigEx.smonSig) (T : Theory.{_, _, _, 0, 0, 0} sg) :
    IsAccessibleCategory.{v} ((smonModel A).thyObj sg T : Type (max u v)) := by
  have : IsLocallyPresentable.{v} ((modelDatum (smonModel A) sg T).c : Type (max u v)) :=
    Pi.isLocallyPresentable_const (ι := sg.Srt) A
  have : ∀ c, IsAccessibleCategory.{v} ((smonModel A).obj c : Type (max u v)) :=
    fun _ => inferInstanceAs (IsAccessibleCategory.{v} A)
  exact isAccessibleCategory_thyObj_of_tm (smonModel A) sg T fun t =>
    have := smon_tm_isCardinalAccessible A κ hA sg t
    Functor.isAccessible_of_isCardinalAccessible _ κ

/-- The accessibility criterion when tensoring preserves filtered colimits. -/
theorem smon_isAccessibleCategory_thyObj_of_preservesFilteredColimits
    [IsLocallyPresentable.{v} A]
    (hA : ∀ X : A, PreservesFilteredColimitsOfSize.{v, v} (tensorLeft X))
    (sg : OneSig.{_, _, _, 0, 0} SigEx.smonSig) (T : Theory.{_, _, _, 0, 0, 0} sg) :
    IsAccessibleCategory.{v} ((smonModel A).thyObj sg T : Type (max u v)) := by
  have : Fact (Cardinal.aleph0.{v}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  apply smon_isAccessibleCategory_thyObj A Cardinal.aleph0 _ sg T
  intro X
  constructor
  intro J _ _
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0
  have := hA X
  infer_instance

private theorem smon_hasColimitsOfShape_thyObj (J : Type v) [Category.{v} J]
    [HasColimitsOfShape J A] (sg : OneSig.{_, _, _, 0, 0} SigEx.smonSig)
    (T : Theory.{_, _, _, 0, 0, 0} sg)
    (h : ∀ (J' : Type (max u v)) [Category.{v} J'], (J ≌ J') →
      ∀ d : Cat.of J' ⟶ (smonModel A).thyObj sg T,
        StrictlyCreatesLeftKan (toOne (Cat.of J')) d ((smonModel A).thyForget sg T)) :
    HasColimitsOfShape J ((smonModel A).thyObj sg T : Type (max u v)) := by
  obtain ⟨_⟩ := nonempty_createsColimitsOfShape_of_strictlyCreatesLeftKan
    ((smonModel A).thyForget sg T) J fun J' _ e _ d => h J' e d
  have : HasColimitsOfShape J (((smonModel A).P0 sg).pt : Type (max u v)) :=
    inferInstanceAs (HasColimitsOfShape J (sg.Srt → A))
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    ((smonModel A).thyForget sg T).toFunctor

/-- **`M^T` has filtered colimits** for the `Σ_SMon`-model `M` of a symmetric monoidal category `A`
with filtered colimits preserved by every functor `X ⊗ -`: the forgetful functor `U : M^T → M₀`
strictly creates them, filtered categories being sifted (Corollary 4.17). -/
theorem smon_hasFilteredColimits_thyObj [HasFilteredColimitsOfSize.{v, v} A]
    (hA : ∀ X : A, PreservesFilteredColimitsOfSize.{v, v} (tensorLeft X))
    (sg : OneSig.{_, _, _, 0, 0} SigEx.smonSig) (T : Theory.{_, _, _, 0, 0, 0} sg) :
    HasFilteredColimitsOfSize.{v, v} ((smonModel A).thyObj sg T : Type (max u v)) :=
  ⟨fun J _ _ => smon_hasColimitsOfShape_thyObj A J sg T fun J' _ e d =>
    have : IsFiltered (Cat.of J' : Type (max u v)) := IsFiltered.of_equivalence e
    have : IsSifted (Cat.of J' : Type (max u v)) := IsFiltered.isSifted
    cor_4_17.{u, v} (smonModel A) sg T (Cat.of J')
      (smon_colimitsComponentwise _ fun X =>
        have := hA X
        preservesColimitsOfShape_of_equiv e (tensorLeft X)) d⟩

/-- **`M^T` is locally presentable for a coalgebraic theory `T`** over `Σ_SMon`, when `A` is locally
presentable with `κ`-accessible functors `X ⊗ -`. It is accessible
(`smon_isAccessibleCategory_thyObj`) and cocomplete, as the forgetful functor `U : M^T → M₀`
strictly creates all colimits for a coalgebraic theory (the paragraph after Corollary 4.11). -/
theorem smon_isLocallyPresentable_thyObj_of_isCoalgebraic [IsLocallyPresentable.{v} A]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (hA : ∀ X : A, (tensorLeft X).IsCardinalAccessible κ)
    (sg : OneSig.{_, _, _, 0, 0} SigEx.smonSig) (T : Theory.{_, _, _, 0, 0, 0} sg)
    (hT : T.IsCoalgebraic) :
    IsLocallyPresentable.{v} ((smonModel A).thyObj sg T : Type (max u v)) := by
  have := smon_isAccessibleCategory_thyObj A κ hA sg T
  have : HasColimitsOfSize.{v, v} ((smonModel A).thyObj sg T : Type (max u v)) :=
    ⟨fun J _ => smon_hasColimitsOfShape_thyObj A J sg T fun J' _ _ d =>
      (after_4_11_creates (smonModel A) sg T (toOne (Cat.of J')) d).2 hT⟩
  exact IsAccessibleCategory.isLocallyPresentable_of_hasColimits _

end UlmerBialgebras.Paper.Loc
