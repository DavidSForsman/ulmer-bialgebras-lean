module

public import UlmerBialgebras.Basic.PresentablePi
public import UlmerBialgebras.Proofs.Sec6.CatCardinalMonadicityExtra
public import UlmerBialgebras.Proofs.Sec5.ModelDatumMonadicity

/-!
# Corollary 5.8 at a fixed regular cardinal

Let `M` be a model in `CAT` of a 2-signature, `T` an algebraic theory over a 1-signature `σ`, and
`κ` a regular cardinal. Assume that every category `M_c` is locally `κ`-presentable, and that the
interpretation of every functor symbol is `κ`-accessible in each variable separately (the other
variables being fixed). Then the category of models `M^T` is locally `κ`-presentable, for the
same `κ`, and the forgetful functor `U : M^T → M₀` is monadic and `κ`-accessible. There is no
bound on the number of sorts, function symbols or equations.

The proof reduces to the fixed-cardinal Theorem 5.7
(`UlmerBialgebras.Paper.uB_isCardinalLocallyPresentable_of_relLeftAdjoint`) through the
bialgebraic datum `B_{M,T}` (`UlmerBialgebras.Paper.modelDatum`), as Corollary 5.8 reduces to
Theorem 5.7 (`UlmerBialgebras.Paper.ModelDatumMonadicity.hasLeftKanExtension_of_thyForget`):

1. `M₀ = ∏_s M_{c_s}` is locally `κ`-presentable by the product lemma
   `UlmerBialgebras.Pi.isCardinalLocallyPresentable`, which needs no bound on the number of sorts.
2. A `κ`-filtered category is filtered, hence sifted, so the term supports preserve `κ`-filtered
   colimits (Lemma 4.16 and Corollary 4.17, `UlmerBialgebras.preservesColimitsOfShape_tm`). Hence
   the arity 1-cell is `κ`-accessible, and so is the relative left adjoint
   `L₁ = l ∘ M(t₁)`, where `l` is the left adjoint of the coarity 1-cell (built from coproducts in
   `M₀`, `UlmerBialgebras.isRightAdjoint_codCell`).
3. The arity of the equations preserves `κ`-filtered colimits, hence the joint epicness of their
   colimiting cocones.

## Main results

* `UlmerBialgebras.Paper.ModelDatumMonadicity.domCell_isCardinalAccessible`,
  `UlmerBialgebras.Paper.ModelDatumMonadicity.preservesColimitsOfShape_tm_of_isCardinalAccessible`:
  the arity 1-cell and the term supports preserve `κ`-filtered colimits.
* `UlmerBialgebras.Paper.ModelDatumMonadicity.isCardinalLocallyPresentable_thyObj`: Corollary 5.8
  at a fixed regular `κ`: `M^T` is locally `κ`-presentable, and `U : M^T → M₀` is monadic and
  `κ`-accessible.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 5.8, Theorem 5.7, Lemma 4.16 and Corollary 4.17
* [Adámek, J. and Rosický, J., *Locally presentable and accessible
  categories*][LPC], Theorem 1.20
-/

@[expose] public section

universe u

namespace UlmerBialgebras.Paper.ModelDatumMonadicity

open CategoryTheory Limits Functor

variable {Sg : TwoSig.{0, 0, 0}} (sg : OneSig.{0, 0, 0, 0, 0} Sg) (M : Model Sg Cat.{u, u})
  (κ : Cardinal.{u})
  [Fact κ.IsRegular]

/-- A `κ`-filtered category, for a regular `κ`, is sifted (it is filtered). -/
lemma isSifted_of_isCardinalFiltered (J : Type u) [SmallCategory J] [IsCardinalFiltered J κ] :
    IsSifted ((Cat.of J : Cat.{u, u}) : Type u) :=
  have := isFiltered_of_isCardinalFiltered J κ
  IsFiltered.isSifted (C := J)

/-- If the interpretation of the functor symbol `B` is `κ`-accessible in each variable, then it
preserves the colimits of every small `κ`-filtered shape `J` componentwise. -/
lemma preservesColimitsComponentwise_of_isCardinalAccessible (B : Sg.Fun)
    (hB : ∀ (i : Fin (Sg.arn B)) (x : ∀ j, (M.obj (Sg.art B j) : Type u)),
      (updateFunctor x i ⋙ (M.fn B).toFunctor).IsCardinalAccessible
        κ)
    (J : Type u) [SmallCategory J] [IsCardinalFiltered J κ] :
    PreservesColimitsComponentwise M J B := fun i x =>
  ⟨(updateFunctor x i ⋙ (M.fn B).toFunctor).preservesColimitsOfShape_of_isCardinalAccessible κ J⟩

/-- If every functor symbol is interpreted by a functor that is `κ`-accessible in each variable,
then every term support `M.tm sg t` preserves colimits of small `κ`-filtered shapes. -/
lemma preservesColimitsOfShape_tm_of_isCardinalAccessible
    (hB : ∀ (B : Sg.Fun) (i : Fin (Sg.arn B)) (x : ∀ j, (M.obj (Sg.art B j) : Type u)),
      (updateFunctor x i ⋙ (M.fn B).toFunctor).IsCardinalAccessible
        κ)
    (J : Type u) [SmallCategory J] [IsCardinalFiltered J κ] {c : Sg.Cat} (t : sg.CTrm c) :
    PreservesColimitsOfShape J (M.tm sg t).toFunctor :=
  have := isSifted_of_isCardinalFiltered κ J
  preservesColimitsOfShape_tm M sg (Cat.of J)
    (fun B => preservesColimitsComponentwise_of_isCardinalAccessible M κ B (hB B) J) t

/-- If every functor symbol is interpreted by a functor that is `κ`-accessible in each variable,
then the arity 1-cell `M(t₁) : M₀ → ∏_f M_{c_f}` is `κ`-accessible. -/
lemma domCell_isCardinalAccessible
    (hB : ∀ (B : Sg.Fun) (i : Fin (Sg.arn B)) (x : ∀ j, (M.obj (Sg.art B j) : Type u)),
      (updateFunctor x i ⋙ (M.fn B).toFunctor).IsCardinalAccessible
        κ) :
    (M.domCell sg).toFunctor.IsCardinalAccessible
      κ := ⟨fun J _ _ =>
  have := isSifted_of_isCardinalFiltered κ J
  preservesColimitsOfShape_domCell M sg (Cat.of J)
    (fun B => preservesColimitsComponentwise_of_isCardinalAccessible M κ B (hB B) J)⟩

/-- **Corollary 5.8 at a fixed regular cardinal** (fixed-cardinal form of Corollary 5.8 of
[forsman2026syntactic]). Let `κ` be a regular cardinal, `M` a model in `CAT` whose categories
`M_c` are locally `κ`-presentable, and such that the interpretation of every functor symbol is
`κ`-accessible in each variable, the others being fixed. Then for every algebraic theory `T`, the
category `M^T` is locally `κ`-presentable, and the forgetful functor `U : M^T → M₀` is monadic and
`κ`-accessible. -/
theorem isCardinalLocallyPresentable_thyObj (T : Theory sg)
    (halg : T.IsAlgebraic)
    [∀ c : Sg.Cat, IsCardinalLocallyPresentable (M.obj c : Type u) κ]
    (hB : ∀ (B : Sg.Fun) (i : Fin (Sg.arn B)) (x : ∀ j, (M.obj (Sg.art B j) : Type u)),
      (updateFunctor x i ⋙ (M.fn B).toFunctor).IsCardinalAccessible
        κ) :
    IsCardinalLocallyPresentable (M.thyObj sg T : Type u) κ ∧
      Nonempty (MonadicRightAdjoint
        (M.thyForget sg T).toFunctor) ∧
      (M.thyForget sg T).toFunctor.IsCardinalAccessible
        κ := by
  -- `M₀` is locally `κ`-presentable and has the coproducts and adjoints used below
  have hP0 : IsCardinalLocallyPresentable ((M.P0 sg).pt : Type u) κ :=
    Pi.isCardinalLocallyPresentable (fun s : sg.Srt => (M.obj (sg.sty s) : Type u)) κ
  have : ∀ s : sg.Srt, HasInitial (M.obj (sg.sty s) : Type u) := fun s =>
    have := hasColimitsOfSizeShrink.{0, 0, u, u} (M.obj (sg.sty s) : Type u)
    inferInstance
  have : HasCoproductsOfShape sg.Fn ((M.P0 sg).pt : Type u) :=
    hasCoproductsOfShape_of_small.{u} _ _
  have : HasCoproductsOfShape T.Eqn ((M.P0 sg).pt : Type u) :=
    hasCoproductsOfShape_of_small.{u} _ _
  have := isRightAdjoint_codCell M sg halg.1
  have : ∀ r : T.Eqn, (M.tm sg (T.cod r)).toFunctor.IsRightAdjoint :=
    fun r => isRightAdjoint_tm_of_isVar M sg _ (halg.2 r)
  have : (Functor.pi' fun r : T.Eqn => (M.tm sg (T.cod r)).toFunctor).IsRightAdjoint :=
    pi'_isRightAdjoint _
  -- the equifier presenting `M^T` and the two relative left adjoints it needs
  let E := Paper.Equifier.conj (M.thyEquif sg T) (M.sigCell_eq sg T T.dom)
    (M.sigCell_eq sg T T.cod).symm
  let adj₁ := Adjunction.ofIsRightAdjoint
    (M.codCell sg).toFunctor
  let r₁ := RelLeftAdjoint.ofAdjunction adj₁
    (M.domCell sg).toFunctor
  let r₂ := RelLeftAdjoint.ofAdjunction (Adjunction.ofIsRightAdjoint (Functor.pi'
      fun r : T.Eqn => (M.tm sg (T.cod r)).toFunctor))
    (Functor.pi' fun r : T.Eqn => (M.tm sg (T.dom r)).toFunctor)
  have := domCell_isCardinalAccessible sg M κ hB
  -- the hypotheses of the general theorem: `κ`-accessibility and joint epis
  have hF' : ∀ (J : Type u) [SmallCategory J] [IsCardinalFiltered J κ],
      PreservesJointEpiOfShape J (Functor.pi' fun r : T.Eqn =>
        (M.tm sg (T.dom r)).toFunctor) :=
    fun J _ _ => by
      have := fun r : T.Eqn =>
        preservesColimitsOfShape_tm_of_isCardinalAccessible sg M κ hB J (T.dom r)
      exact jointEpi_of_preserves _
  have : (M.codCell sg).toFunctor.leftAdjoint.IsCardinalAccessible κ := by
    have := adj₁.leftAdjoint_preservesColimits
    infer_instance
  have hL₁ : ((M.domCell sg).toFunctor ⋙ (M.codCell sg).toFunctor.leftAdjoint).IsCardinalAccessible
      κ := inferInstance
  exact @uB_isCardinalLocallyPresentable_of_relLeftAdjoint κ _ (modelDatum M sg T) E _ _ r₁ r₂
    hP0 hL₁ hF'

end UlmerBialgebras.Paper.ModelDatumMonadicity
