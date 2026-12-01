module

public import UlmerBialgebras.Sec5.Lemmas.Sec57General
public import UlmerBialgebras.Sec4.Defs
public import UlmerBialgebras.Sec5.Defs
public import UlmerBialgebras.Sec6.Defs
public import UlmerBialgebras.Sec5.DefsCart
public import UlmerBialgebras.Sec5.DefsKanIns
public import UlmerBialgebras.Sec6.Lemmas.LocModel
public import UlmerBialgebras.Sec4.Kan.SiftedModel
public import Foundations.CategoryTheory.Presentable.PIE
public import UlmerBialgebras.Sec6.Factorization.LiftOFS
public import Foundations.CategoryTheory.Presentable.AdjointFunctorTheorem
public import Foundations.CategoryTheory.Presentable.Complete
public import UlmerBialgebras.Sec6.Lemmas.KernelPairs
public import UlmerBialgebras.Sec6.Lemmas.RegularTransfer
public import Foundations.CategoryTheory.Factorization.ExactCategory
public import UlmerBialgebras.Sec6.Factorization.LPMonoFactorization
public import Foundations.CategoryTheory.Factorization.Malcev
public import Foundations.CategoryTheory.Factorization.RegularMathlib
public import AffineGroupSchemes.CoexactTheorem
public import Foundations.CategoryTheory.Factorization.FunctorOFS
public import UlmerBialgebras.Sec4.Kan.CosiftedModel
public import Foundations.CategoryTheory.Limits.SiftedShapes
public import UlmerBialgebras.Sec6.Lemmas.ModelOFS
public import UlmerBialgebras.Sec5.Lemmas.EquifJointEpi
public import UlmerBialgebras.Sec5.Lemmas.CastHomConservative
public import UlmerBialgebras.Sec5.Lemmas.CoMonadic
public import UlmerBialgebras.Sec5.Lemmas.BialgDatumCo
public import UlmerBialgebras.Sec5.Lemmas.InsKanAbstract
public import UlmerBialgebras.Sec5.Lemmas.InsKanIso
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Monad.Monadicity
public import UlmerBialgebras.Sec5.Monadicity.SplitCreate
public import Foundations.CategoryTheory.Presentable.Equivalence
public import UlmerBialgebras.Sec5.Lemmas.ModelDatumMonadicity
public import UlmerBialgebras.Sec5.Lemmas.ChainCofinality
public import UlmerBialgebras.Sec7.Density.CellCompatDense
public import UlmerBialgebras.Sec7.Density.RetractDense
public import UlmerBialgebras.Sec5.Lemmas.BiDense
public import UlmerBialgebras.Sec7.Lemmas.InserterKanExtension
public import UlmerBialgebras.Sec6.Lemmas.SubSigExact
public import UlmerBialgebras.Sec4.Kan.ColimKanCreates

/-!
# Section 5: lemmas for the proofs of Corollaries 5.3 and 5.9

The steps of the proofs in `UlmerBialgebras/Sec5/Proofs.lean`.

## Main results

* `UlmerBialgebras.Paper.eqToHom_co`: casting along an equality of objects commutes with reversal
  of 2-cells (Corollary 5.3, bialgebraic data).
* `UlmerBialgebras.Paper.cartThy_monadic`: Corollary 5.9 for the `Σ_Cart`-theories, from which
  `cor_5_9_small` and the universal-algebra form follow.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollaries 5.3 and 5.9
-/

@[expose] public section

universe u v w u' v' w₀ w₁ u₁ v₁ u₂ v₂ s₁ s₂ s₃ t₁ t₂ t₃

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

section Strict

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

/-- Casting along an equality of objects commutes with reversal of 2-cells. -/
lemma eqToHom_co {a b : Obj} (h : a = b) :
    (eqToHom (congrArg Co.op h) : Co.op a ⟶ Co.op b) = Co.hom (eqToHom h) := by
  cases h
  rfl

end Strict

section Cor59

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

/-- For a cartesian closed `C`, the functor symbols `⊗` and `𝟙` of the cartesian model preserve
    `I`-colimits componentwise: `x × -` and `- × x` are left adjoints (used for Corollary 5.9). -/
theorem cart_colimitsComponentwise {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (I : Type w₀) [Category.{w} I] :
    ∀ B, PreservesColimitsComponentwise (Cart.cartModel C) I B := by
  open MonoidalCategory CartesianMonoidalCategory in
  intro B
  cases B with
  | tens =>
    intro i x
    refine ⟨?_⟩
    have key : ∀ (i : Fin 2) (x : ∀ _ : Fin 2, C),
        PreservesColimitsOfShape (I : Type w₀) (updateFunctor x i ⋙ MonEx.tensFunctor C) := by
      intro i x
      fin_cases i
      · have : PreservesColimitsOfShape (I : Type w₀) (tensorRight (x 1)) :=
          preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (x 1))
        exact preservesColimitsOfShape_of_natIso (MonEx.updateTensZero x).symm
      · exact preservesColimitsOfShape_of_natIso (MonEx.updateTensOne x).symm
    exact key i x
  | unit => exact fun i _ => i.elim0

/-- **Corollary 5.9, the `Σ_Cart` form** ([forsman2026syntactic]): for a cartesian closed category
`C` with countable colimits and any algebraic single-sorted `Σ_Cart`-theory `T` with a countable
signature, the category `C^T` has countable colimits, the forgetful functor `U : C^T → C` is
monadic, and `U` strictly creates countable sifted colimits. The checked statements of
Corollary 5.9 (`UniversalAlgebra.modelCat_monadic`, `UniversalAlgebra.modelCat_strictlyCreates`)
are proved from it. -/
theorem cartThy_monadic {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C]
    (hcol : HasColimitsOfSizeLE Cardinal.aleph0.{v} C)
    (sg : OneSig.{0, 0, 0, s₁, s₂} Cart.sigCart) [HasChosenProductsOfSize.{s₁} Cat.{v, u}]
    [HasChosenProductsOfSize.{s₂} Cat.{v, u}] (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃} Cat.{v, u}] [HasChosenInserters Cat.{v, u}]
    [HasChosenEquifiers Cat.{v, u}]
    (hsingle : Cardinal.mk sg.Srt = 1)
    (hsize : Cardinal.mk sg.Fn ≤ Cardinal.aleph0)
    (halg : T.IsAlgebraic) :
    Nonempty (MonadicRightAdjoint
        ((Cart.cartModel C).thyForget sg T).toFunctor) ∧
      HasColimitsOfSizeLE Cardinal.aleph0.{v} ((Cart.cartModel C).thyObj sg T : Type u) ∧
      ∀ (I : Cat.{v, u}) [IsSifted (I : Type u)]
        (_hI : Cardinal.mk (I : Type u) ≤ Cardinal.aleph0)
        (d : I ⟶ (Cart.cartModel C).thyObj sg T),
        StrictlyCreatesLeftKan (toOne I) d ((Cart.cartModel C).thyForget sg T) := by
  have hcol' : ∀ c : Unit, HasColimitsOfSizeLE (max Cardinal.aleph0.{v} Cardinal.aleph0.{v})
      ((Cart.cartModel C).obj c : Type u) := by
    intro c
    rw [max_self]
    exact hcol
  have hfin : ∀ (X : Type) [Countable X], Cardinal.lift.{v} (Cardinal.mk X) ≤
      Cardinal.lift.{0} Cardinal.aleph0.{v} := fun X _ => by
    rw [Cardinal.lift_aleph0, Cardinal.lift_le_aleph0]
    exact Cardinal.mk_le_aleph0
  have hsize' :
      Cardinal.lift.{v} (Cardinal.mk Unit) ≤ Cardinal.lift.{0} Cardinal.aleph0.{v} ∧
      Cardinal.lift.{v} (Cardinal.mk Cart.CartFun) ≤ Cardinal.lift.{0} Cardinal.aleph0.{v} ∧
      Cardinal.lift.{v} (Cardinal.mk Cart.CartTr) ≤ Cardinal.lift.{0} Cardinal.aleph0.{v} ∧
      Cardinal.lift.{v} (Cardinal.mk sg.Srt) ≤ Cardinal.lift.{s₁} Cardinal.aleph0.{v} ∧
      Cardinal.lift.{v} (Cardinal.mk sg.Fn) ≤ Cardinal.lift.{s₂} Cardinal.aleph0.{v} := by
    refine ⟨hfin Unit, hfin _, hfin _, ?_, ?_⟩
    · rw [hsingle, Cardinal.lift_one, Cardinal.lift_aleph0]
      exact Cardinal.one_le_aleph0
    · rw [Cardinal.lift_aleph0, Cardinal.lift_le_aleph0]
      exact hsize
  have h58 := ModelDatumMonadicity.hasLeftKanExtension_of_thyForget.{v, u, 0, 0, 0, 0, 0, 0, 0,
      s₁, s₂, s₃}
      Cardinal.aleph0.{v}
      Cardinal.aleph0.{v} le_rfl le_rfl sg T (Cart.cartModel C) hsize' halg hcol'
      (cart_colimitsComponentwise _)
  refine ⟨h58.1, ?_, ?_⟩
  · rw [max_self] at h58
    exact h58.2.1
  · intro I hIsifted _ d
    exact thy_strictlyCreates_colimits (Cart.cartModel C) sg T I (cart_colimitsComponentwise I) d

end Cor59

end UlmerBialgebras.Paper
