module

public import UlmerBialgebras.Sec6.Lemmas.SMonLax
public import UlmerBialgebras.Sec3.Models.Induced

/-!
# Induced functors of `Σ_SMon`-bialgebras from braided monoidal functors

A braided strong monoidal functor `F : C ⥤ D` between symmetric monoidal categories induces a
strong morphism of `Σ_SMon`-models (`smonLaxMor F`, `smonLaxMor_strong F`), hence by Corollary 3.23
(3) (`LaxMor.exists_unique_thyMor_of_strong`) a unique induced functor `F^T : C^T ⥤ D^T` on the
categories of `T`-bialgebras for every theory `T` over `Σ_SMon`, compatible with the forgetful
functors.

Likewise, a lax braided monoidal functor `F : C ⥤ D` induces `F^T : C^T ⥤ D^T` for every algebraic
theory `T` over `Σ_SMon` by Corollary 3.23 (1) (`LaxMor.exists_unique_thyMor_of_algebraic`).

## Main results

* `UlmerBialgebras.Paper.Loc.braidedThyMor`: the induced functor `F^T : C^T ⥤ D^T` for a braided
  strong monoidal functor `F` and any theory `T` over `Σ_SMon`, with `braidedThyMor_e`,
  `braidedThyMor_forget`, and `braidedThyMor_unique`.
* `UlmerBialgebras.Paper.Loc.laxBraidedThyMor`: the induced functor `F^T : C^T ⥤ D^T` for a lax
  braided monoidal functor `F` and an algebraic theory `T` over `Σ_SMon`, with
  `laxBraidedThyMor_e`, `laxBraidedThyMor_forget`, and `laxBraidedThyMor_unique`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Theorem 3.22, Corollary 3.23 (1), (3), and Lemma 6.10
-/

@[expose] public section

universe v u s₁ s₂ s₃

namespace UlmerBialgebras.Paper.Loc

open CategoryTheory MonoidalCategory

section Braided

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  [HasChosenInserters Cat.{v, u}]
  [HasChosenEquifiers Cat.{v, u}]
  [HasChosenProductsOfSize.{s₁} Cat.{v, u}]
  [HasChosenProductsOfSize.{s₂} Cat.{v, u}]
  [HasChosenProductsOfSize.{s₃} Cat.{v, u}]

/-- A braided strong monoidal functor `F : C ⥤ D` induces `F^T : C^T ⥤ D^T` on the categories of
models of any theory `T` over `Σ_SMon` (Corollary 3.23 (3) of [forsman2026syntactic]). -/
noncomputable def braidedThyMor (F : C ⥤ D) [F.Braided]
    (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig) (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg) :
    (smonModel C).thyObj sg T ⟶ (smonModel D).thyObj sg T :=
  ((smonLaxMor F).exists_unique_thyMor_of_strong sg T (smonLaxMor_strong F)).exists.choose

/-- `braidedThyMor F sg T` commutes with the equifier inclusions `e` over
`(smonLaxMor F).sigMor`. -/
theorem braidedThyMor_e (F : C ⥤ D) [F.Braided]
    (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig) (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg) :
    braidedThyMor F sg T ≫ (smonModel D).e sg T =
      (smonModel C).e sg T ≫
        (smonLaxMor F).sigMor sg
          (fun f => (smonLaxMor F).toLaxData.eta_isIso_of_strong (smonLaxMor_strong F) _
            (sg.fncod f)) :=
  ((smonLaxMor F).exists_unique_thyMor_of_strong sg T (smonLaxMor_strong F)).exists.choose_spec

/-- `braidedThyMor F sg T` lies over the componentwise functor `(smonLaxMor F).prod0 sg` along the
forgetful functors `thyForget`. -/
theorem braidedThyMor_forget (F : C ⥤ D) [F.Braided]
    (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig) (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg) :
    braidedThyMor F sg T ≫ (smonModel D).thyForget sg T =
      (smonModel C).thyForget sg T ≫ (smonLaxMor F).prod0 sg := by
  dsimp only [Model.thyForget]
  rw [← Category.assoc, braidedThyMor_e F sg T, Category.assoc, LaxMor.sigMor_u, ← Category.assoc]

/-- `braidedThyMor F sg T` is the unique morphism commuting with the equifier inclusions `e` over
`(smonLaxMor F).sigMor`. -/
theorem braidedThyMor_unique (F : C ⥤ D) [F.Braided]
    (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig) (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg)
    (G : (smonModel C).thyObj sg T ⟶ (smonModel D).thyObj sg T)
    (hG : G ≫ (smonModel D).e sg T =
      (smonModel C).e sg T ≫
        (smonLaxMor F).sigMor sg
          (fun f => (smonLaxMor F).toLaxData.eta_isIso_of_strong (smonLaxMor_strong F) _
            (sg.fncod f))) :
    G = braidedThyMor F sg T :=
  ((smonLaxMor F).exists_unique_thyMor_of_strong sg T (smonLaxMor_strong F)).unique hG
    (braidedThyMor_e F sg T)

end Braided

section LaxBraided

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  [HasChosenInserters Cat.{v, u}]
  [HasChosenEquifiers Cat.{v, u}]
  [HasChosenProductsOfSize.{s₁} Cat.{v, u}]
  [HasChosenProductsOfSize.{s₂} Cat.{v, u}]
  [HasChosenProductsOfSize.{s₃} Cat.{v, u}]

/-- A lax braided monoidal functor `F : C ⥤ D` induces `F^T : C^T ⥤ D^T` on the categories of
models of any algebraic theory `T` over `Σ_SMon` (Corollary 3.23 (1) of [forsman2026syntactic]). -/
noncomputable def laxBraidedThyMor (F : C ⥤ D) [F.LaxBraided]
    (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig) (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg)
    (halg : T.IsAlgebraic) :
    (smonModel C).thyObj sg T ⟶ (smonModel D).thyObj sg T :=
  ((smonLaxMor F).exists_unique_thyMor_of_algebraic sg T halg).exists.choose

/-- `laxBraidedThyMor F sg T halg` commutes with the equifier inclusions `e` over
`(smonLaxMor F).sigMor`. -/
theorem laxBraidedThyMor_e (F : C ⥤ D) [F.LaxBraided]
    (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig) (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg)
    (halg : T.IsAlgebraic) :
    laxBraidedThyMor F sg T halg ≫ (smonModel D).e sg T =
      (smonModel C).e sg T ≫
        (smonLaxMor F).sigMor sg
          (fun f => (smonLaxMor F).toLaxData.eta_isVar _ (halg.1 f)) :=
  ((smonLaxMor F).exists_unique_thyMor_of_algebraic sg T halg).exists.choose_spec

/-- `laxBraidedThyMor F sg T halg` lies over the componentwise functor `(smonLaxMor F).prod0 sg`
along the forgetful functors `thyForget`. -/
theorem laxBraidedThyMor_forget (F : C ⥤ D) [F.LaxBraided]
    (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig) (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg)
    (halg : T.IsAlgebraic) :
    laxBraidedThyMor F sg T halg ≫ (smonModel D).thyForget sg T =
      (smonModel C).thyForget sg T ≫ (smonLaxMor F).prod0 sg := by
  dsimp only [Model.thyForget]
  rw [← Category.assoc, laxBraidedThyMor_e F sg T halg, Category.assoc, LaxMor.sigMor_u,
    ← Category.assoc]

/-- `laxBraidedThyMor F sg T halg` is the unique morphism commuting with the equifier inclusions `e`
over `(smonLaxMor F).sigMor`. -/
theorem laxBraidedThyMor_unique (F : C ⥤ D) [F.LaxBraided]
    (sg : OneSig.{0, 0, 0, s₁, s₂} SigEx.smonSig) (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg)
    (halg : T.IsAlgebraic)
    (G : (smonModel C).thyObj sg T ⟶ (smonModel D).thyObj sg T)
    (hG : G ≫ (smonModel D).e sg T =
      (smonModel C).e sg T ≫
        (smonLaxMor F).sigMor sg
          (fun f => (smonLaxMor F).toLaxData.eta_isVar _ (halg.1 f))) :
    G = laxBraidedThyMor F sg T halg :=
  ((smonLaxMor F).exists_unique_thyMor_of_algebraic sg T halg).unique hG
    (laxBraidedThyMor_e F sg T halg)

end LaxBraided

end UlmerBialgebras.Paper.Loc
