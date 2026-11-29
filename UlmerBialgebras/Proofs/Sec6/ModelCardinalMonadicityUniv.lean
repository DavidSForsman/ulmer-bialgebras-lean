module

public import UlmerBialgebras.Proofs.Sec6.ModelCardinalMonadicity

/-!
# Corollary 5.8 at a fixed regular cardinal, for models in `Cat.{max s v, max s v w}`

`UlmerBialgebras.Paper.ModelDatumMonadicity.isCardinalLocallyPresentable_thyObj` is stated for
models in `Cat.{u, u}` with `κ : Cardinal.{u}`. A locally `κ`-presentable category whose objects
and morphisms both live in `Type u` is a preorder, so that statement only covers thin categories
`M_c`. This file proves the same result for models in `Cat.{max s v, max s v w}` with
`κ : Cardinal.{max s v}`, for a 1-signature whose sorts, function symbols and equations lie in
`Type s`. This covers the usual large, locally small categories (for instance `Cat.{v, v + 1}`,
with `s = 0`), and signatures in any universe `s` below the hom-sets.

The 2-category `Cat.{max s v, max s v w}` has products of size `s` (`UlmerBialgebras.catOfSizeHom`,
the products of `Theory.cartThy`) and is PIE-complete by the instance
`UlmerBialgebras.catPIEComplete` (Example 2.3 (1)). The proof is that of the `Cat.{u, u}` version:
the term supports preserve `κ`-filtered colimits (`UlmerBialgebras.preservesColimitsOfShape_tm`, by
induction on terms with Lemma 4.16 for each functor symbol), and the fixed-cardinal Theorem 5.7
(`UlmerBialgebras.Paper.uB_isCardinalLocallyPresentable_of_relLeftAdjoint`, already stated for
`Cat.{v, u}`) applies to the bialgebraic datum `B_{M,T}`.

## Main results

* `UlmerBialgebras.Paper.ModelDatumMonadicity.isCardinalLocallyPresentable_thyObj_univ`:
  Corollary 5.8 at a fixed regular `κ : Cardinal.{max s v}`, for models in
  `Cat.{max s v, max s v w}` and a 1-signature in `Type s`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Example 2.3 (1), Corollary 5.8, Theorem 5.7 and Lemma 4.16
* [Adámek, J. and Rosický, J., *Locally presentable and accessible
  categories*][LPC], Theorem 1.20
-/

@[expose] public section

universe v w s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits Functor

namespace ModelDatumMonadicity

variable {Sg : TwoSig.{0, 0, 0}} (sg : OneSig.{0, 0, 0, s, s} Sg)
  (M : Model Sg Cat.{max s v, max s v w})

attribute [local instance] catOfSizeHom

/-- The reduction of `isCardinalLocallyPresentable_thyObj_univ` to the fixed-cardinal
Theorem 5.7: if `M₀` is locally `κ`-presentable, the term supports preserve `κ`-filtered colimits,
and the coarity terms of the function symbols and of the equations are interpreted by right
adjoints, then `M^T` is locally `κ`-presentable, and `U : M^T → M₀` is monadic and
`κ`-accessible. -/
lemma isCardinalLocallyPresentable_thyObj_of_tm (κ : Cardinal.{max s v}) [Fact κ.IsRegular]
    (T : Theory.{0, 0, 0, s, s, s} sg)
    [HasCoproductsOfShape sg.Fn ((M.P0 sg).pt : Type (max s v w))]
    [HasCoproductsOfShape T.Eqn ((M.P0 sg).pt : Type (max s v w))]
    (hP0 : IsCardinalLocallyPresentable ((M.P0 sg).pt : Type (max s v w)) κ)
    (htm : ∀ (J : Type (max s v)) [SmallCategory J] [IsCardinalFiltered J κ] {c : Sg.Cat}
      (t : sg.CTrm c), PreservesColimitsOfShape J
        (M.tm sg t).toFunctor)
    (hfn : ∀ f : sg.Fn, (M.tm sg (sg.fncod f)).toFunctor.IsRightAdjoint)
    (heq : ∀ r : T.Eqn, (M.tm sg (T.cod r)).toFunctor.IsRightAdjoint) :
    IsCardinalLocallyPresentable (M.thyObj sg T : Type (max s v w)) κ ∧
      Nonempty (MonadicRightAdjoint (M.thyForget sg T).toFunctor) ∧
      (M.thyForget sg T).toFunctor.IsCardinalAccessible κ := by
  let P0 := ((M.P0 sg).pt : Type (max s v w))
  -- the codomain functors are right adjoints
  have : (M.codCell sg).toFunctor.IsRightAdjoint :=
    pi'_isRightAdjoint (fun f : sg.Fn => (M.tm sg (sg.fncod f)).toFunctor)
  have : (Functor.pi' fun r : T.Eqn =>
      (M.tm sg (T.cod r)).toFunctor).IsRightAdjoint :=
    pi'_isRightAdjoint _
  -- the equifier presenting `M^T` and the two relative left adjoints it needs
  let E := Paper.Equifier.conj (M.thyEquif sg T) (M.sigCell_eq sg T T.dom)
    (M.sigCell_eq sg T T.cod).symm
  let adj₁ := Adjunction.ofIsRightAdjoint (M.codCell sg).toFunctor
  let r₁ := RelLeftAdjoint.ofAdjunction adj₁
    (M.domCell sg).toFunctor
  let r₂ := RelLeftAdjoint.ofAdjunction (Adjunction.ofIsRightAdjoint (Functor.pi'
      fun r : T.Eqn => (M.tm sg (T.cod r)).toFunctor))
    (Functor.pi' fun r : T.Eqn => (M.tm sg (T.dom r)).toFunctor)
  have : (M.domCell sg).toFunctor.IsCardinalAccessible κ :=
    ⟨fun J _ _ =>
      have := fun f : sg.Fn => htm J (sg.fndom f)
      pi'PreservesColimitsOfShape (fun f : sg.Fn => (M.tm sg (sg.fndom f)).toFunctor)⟩
  -- the hypotheses of the general theorem: `κ`-accessibility and joint epis
  have hF' : ∀ (J : Type (max s v)) [SmallCategory J] [IsCardinalFiltered J κ],
      PreservesJointEpiOfShape J (Functor.pi' fun r : T.Eqn =>
        (M.tm sg (T.dom r)).toFunctor) :=
    fun J _ _ =>
      have := fun r : T.Eqn => htm J (T.dom r)
      jointEpi_of_preserves _
  have : (M.codCell sg).toFunctor.leftAdjoint.IsCardinalAccessible
      κ := by
    have := adj₁.leftAdjoint_preservesColimits
    infer_instance
  have hL₁ : ((M.domCell sg).toFunctor ⋙ (M.codCell sg).toFunctor.leftAdjoint).IsCardinalAccessible
      κ := inferInstance
  exact @uB_isCardinalLocallyPresentable_of_relLeftAdjoint κ _ (modelDatum M sg T) E _ _ r₁ r₂
    hP0 hL₁ hF'

/-- **Corollary 5.8 at a fixed regular cardinal, for models in `Cat.{max s v, max s v w}`**
(fixed-cardinal form of Corollary 5.8 of [forsman2026syntactic]). Let `κ : Cardinal.{max s v}` be
regular, `sg` a 1-signature whose sorts and function symbols lie in `Type s`, and `M` a model in
`Cat.{max s v, max s v w}` (with its products of size `s`) whose categories `M_c` are locally
`κ`-presentable, and such that the interpretation of every functor symbol is `κ`-accessible in
each variable, the others being fixed. Then for every algebraic theory `T` with equations in
`Type s`, the category `M^T` is locally `κ`-presentable, and the forgetful functor
`U : M^T → M₀` is monadic and `κ`-accessible. -/
theorem isCardinalLocallyPresentable_thyObj_univ (κ : Cardinal.{max s v}) [Fact κ.IsRegular]
    (T : Theory.{0, 0, 0, s, s, s} sg) (halg : T.IsAlgebraic)
    [∀ c : Sg.Cat, IsCardinalLocallyPresentable (M.obj c : Type (max s v w)) κ]
    (hB : ∀ (B : Sg.Fun) (i : Fin (Sg.arn B)) (x : ∀ j, (M.obj (Sg.art B j) : Type (max s v w))),
      (updateFunctor x i ⋙ (M.fn B).toFunctor).IsCardinalAccessible κ) :
    IsCardinalLocallyPresentable (M.thyObj sg T : Type (max s v w)) κ ∧
      Nonempty (MonadicRightAdjoint (M.thyForget sg T).toFunctor) ∧
      (M.thyForget sg T).toFunctor.IsCardinalAccessible κ := by
  have hP0 : IsCardinalLocallyPresentable ((M.P0 sg).pt : Type (max s v w)) κ :=
    Pi.isCardinalLocallyPresentable (fun s : sg.Srt => (M.obj (sg.sty s) : Type (max s v w))) κ
  have : ∀ s : sg.Srt, HasInitial (M.obj (sg.sty s) : Type (max s v w)) := fun s =>
    have := hasColimitsOfSizeShrink.{0, 0, max s v, max s v} (M.obj (sg.sty s) : Type (max s v w))
    inferInstance
  have : HasCoproductsOfShape sg.Fn ((M.P0 sg).pt : Type (max s v w)) :=
    hasCoproductsOfShape_of_small.{max s v} _ _
  have : HasCoproductsOfShape T.Eqn ((M.P0 sg).pt : Type (max s v w)) :=
    hasCoproductsOfShape_of_small.{max s v} _ _
  have htm : ∀ (J : Type (max s v)) [SmallCategory J] [IsCardinalFiltered J κ] {c : Sg.Cat}
      (t : sg.CTrm c), PreservesColimitsOfShape J
        (M.tm sg t).toFunctor :=
    fun J _ _ _ t =>
      have := isFiltered_of_isCardinalFiltered J κ
      have := IsFiltered.isSifted (C := J)
      preservesColimitsOfShape_tm M sg J
        (fun B i x =>
          have := hB B i x
          ⟨Functor.preservesColimitsOfShape_of_isCardinalAccessible _ κ J⟩) t
  have hvar : ∀ {c : Sg.Cat} (t : sg.CTrm c), t.IsVar →
      (M.tm sg t).toFunctor.IsRightAdjoint
    | _, .var s, _ => by
      classical
      exact UlmerBialgebras.Pi.eval_isRightAdjoint
        (fun s : sg.Srt => (M.obj (sg.sty s) : Type (max s v w))) s
    | _, .app _ _, h => h.elim
  exact isCardinalLocallyPresentable_thyObj_of_tm sg M κ T hP0 htm (fun f => hvar _ (halg.1 f))
    (fun r => hvar _ (halg.2 r))

end ModelDatumMonadicity

end UlmerBialgebras.Paper
