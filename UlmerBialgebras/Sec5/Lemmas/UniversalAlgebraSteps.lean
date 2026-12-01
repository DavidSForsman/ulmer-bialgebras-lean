module

public import Foundations.CategoryTheory.EqToHom
public import UlmerBialgebras.Implicit.AlgTheory
public import UlmerBialgebras.Sec5.Proofs
public import UlmerBialgebras.Sec5.Lemmas.ColimitsOfAlgebras
public import UlmerBialgebras.Sec4.Kan.KanInverse

/-!
# Corollary 5.9 for universal algebra: lemmas for the proofs

The equivalence between the models of an equational theory and those of its `Σ_Cart`-theory, used
by `modelCat_monadic` and `modelCat_strictlyCreates`
(`UlmerBialgebras/Sec5/ProofsUniversalAlgebra.lean`).

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.toCartTheory_isAlgebraic`
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCatEquivCartThy`,
  `UlmerBialgebras.Paper.UniversalAlgebra.modelCatEquivCartThy_forget`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Corollary 5.9
-/

@[expose] public section

universe v w s

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits Cart MSLanguage

variable {L : MSLanguage.{s, s}}

/-- The `Σ_Cart`-theory of an equational theory is algebraic: the codomain of every function
symbol and of every equation is a sort. -/
theorem toCartTheory_isAlgebraic (T : L.Theory) : T.toCartTheory.IsAlgebraic :=
  ⟨fun _ => trivial, fun _ => trivial⟩

/-- The isomorphism of `modelCat_iso_cartThy_univ`, as an equivalence. -/
noncomputable def modelCatEquivCartThy (C : Type (max s v w)) [Category.{max s v} C]
    [CartesianMonoidalCategory C] (T : L.Theory) : T.ModelCat C ≌ Theory.cartThy.{v, w, s} C T :=
  let h := modelCat_iso_cartThy_univ.{v, w, s} C T
  equivOfInverse h.choose h.choose_spec.choose h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2.1

/-- The equivalence `modelCatEquivCartThy` lies over `C^S`. -/
theorem modelCatEquivCartThy_forget (C : Type (max s v w)) [Category.{max s v} C]
    [CartesianMonoidalCategory C] (T : L.Theory) :
    (modelCatEquivCartThy.{v, w, s} C T).functor ⋙ Theory.cartThyForget.{v, w, s} C T =
      Theory.ModelCat.forget C T :=
  (modelCat_iso_cartThy_univ.{v, w, s} C T).choose_spec.choose_spec.2.2

end UlmerBialgebras.Paper.UniversalAlgebra
