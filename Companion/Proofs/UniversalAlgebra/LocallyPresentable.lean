module

public import UlmerBialgebras.Proofs.Sec5.UniversalAlgebra.Monadicity
public import UlmerBialgebras.Proofs.Sec6.ModelCardinalMonadicityUniv

/-!
# Models of a theory in a locally presentable cartesian closed category

Let `C` be a cartesian closed category that is locally `κ`-presentable, and `T` an equational
theory over a language `L : MSLanguage.{0, 0}`, with any number of sorts and of function symbols.
Then the category `T.ModelCat C` of models of `T` in `C` is locally `κ`-presentable, and its
forgetful functor to `C^S` is monadic and `κ`-accessible.

The language lives in `Type`, as the signatures of Corollary 5.8 do, while `C` and `κ` live in
any universe. The theory of `R`-semimodules is such a language for every semiring `R : Type`.

This is the fixed-cardinal form of Corollary 5.8 for the `Σ_Cart`-model `C`
(`UlmerBialgebras.Paper.ModelDatumMonadicity.isCardinalLocallyPresentable_thyObj_univ`),
transported along the isomorphism `T.ModelCat C ≅ C^{T'}`
(`UlmerBialgebras.Paper.UniversalAlgebra.modelCatEquivCartThy`). Its hypothesis on the functor
symbols holds because `x ⊗ -` and `- ⊗ x` are left adjoints in a cartesian closed category
(`UlmerBialgebras.Paper.cart_colimitsComponentwise`). Unlike Corollary 5.9
(`UlmerBialgebras.Paper.UniversalAlgebra.modelCat_monadic`), it puts no bound on the number of
function symbols: the theory of `R`-semimodules has one for each element of `R`.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_isCardinalLocallyPresentable`: the category of
  models is locally `κ`-presentable, and the forgetful functor is monadic and `κ`-accessible.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_isLocallyPresentable`: the same without a
  fixed cardinal.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Corollary 5.8
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC], Theorem 3.36
-/

@[expose] public section

universe v w

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits Cart MSLanguage

variable {L : MSLanguage.{0, 0}} (C : Type (max v w)) [Category.{v} C]
  [CartesianMonoidalCategory C] [MonoidalClosed C]

attribute [local instance] catOfSizeHom in
/-- **Models in a locally presentable cartesian closed category.** Let `C` be cartesian closed
and locally `κ`-presentable, and `T` an equational theory over a language `L` in `Type`. Then
`T.ModelCat C` is locally `κ`-presentable, and the forgetful functor `T.ModelCat C ⥤ C^S` is
monadic and `κ`-accessible. -/
theorem modelCat_isCardinalLocallyPresentable (κ : Cardinal.{v}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] (T : L.Theory) :
    IsCardinalLocallyPresentable (T.ModelCat C) κ ∧
      Nonempty (MonadicRightAdjoint (Theory.ModelCat.forget C T)) ∧
      (Theory.ModelCat.forget C T).IsCardinalAccessible κ := by
  have hobj : ∀ c, IsCardinalLocallyPresentable ((cartModel C).obj c : Type (max v w)) κ :=
    fun _ => inferInstanceAs (IsCardinalLocallyPresentable C κ)
  obtain ⟨hlp, ⟨hmon⟩, hacc⟩ :=
    ModelDatumMonadicity.isCardinalLocallyPresentable_thyObj_univ.{v, w, 0}
      L.toCartSig (cartModel C) κ T.toCartTheory (toCartTheory_isAlgebraic T)
      (fun B i x => ⟨fun J _ _ => (cart_colimitsComponentwise J B i x).some⟩)
  set e := modelCatEquivCartThy.{v, w, 0} C T
  have : IsCardinalLocallyPresentable (Theory.cartThy.{v, w, 0} C T) κ := hlp
  refine ⟨e.symm.isCardinalLocallyPresentable κ, ?_, ?_⟩
  · rw [← modelCatEquivCartThy_forget]
    have : MonadicRightAdjoint (Theory.cartThyForget.{v, w, 0} C T) := hmon
    exact ColimitsOfAlgebras.monadic_comp e _
  · rw [← modelCatEquivCartThy_forget]
    have : (Theory.cartThyForget.{v, w, 0} C T).IsCardinalAccessible κ := hacc
    infer_instance

/-- **Models in a locally presentable cartesian closed category**, without a fixed cardinal:
`T.ModelCat C` is locally presentable, and its forgetful functor is monadic and accessible. -/
theorem modelCat_isLocallyPresentable [IsLocallyPresentable.{v} C] (T : L.Theory) :
    IsLocallyPresentable.{v} (T.ModelCat C) ∧
      Nonempty (MonadicRightAdjoint (Theory.ModelCat.forget C T)) ∧
      (Theory.ModelCat.forget C T).IsAccessible.{v} := by
  obtain ⟨κ, hκ, hC⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  obtain ⟨hlp, hmon, hacc⟩ := modelCat_isCardinalLocallyPresentable C κ T
  exact ⟨⟨κ, hκ, hlp⟩, hmon, ⟨κ, hκ, hacc⟩⟩

end UlmerBialgebras.Paper.UniversalAlgebra
