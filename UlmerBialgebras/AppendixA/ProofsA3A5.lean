module

public import UlmerBialgebras.Sec2.Proofs
public import UlmerBialgebras.Sec3.Proofs
public import UlmerBialgebras.AppendixA.Lemmas.Reverse
public import UlmerBialgebras.AppendixA.Lemmas.Forest
public import UlmerBialgebras.AppendixA.Lemmas.Linear
public import UlmerBialgebras.AppendixA.Lemmas.LinearDensity

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Appendix A: the arrow and three-object probes, and Theorem A.5 in any universe (proofs)

Proofs of the checked statements in `UlmerBialgebras.AppendixA.StatementsA3A5`.

## Main results

* `UlmerBialgebras.Paper.appendix_arrow_classification`
* `UlmerBialgebras.Paper.appendix_linear_biDense`
* `UlmerBialgebras.Paper.appendix_three_classification`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Appendix A (Lemma A.3 and Theorem A.5)
-/

namespace UlmerBialgebras.Paper

section Appendix

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-- **Lemma A.3** ([forsman2026syntactic]) for the one-edge forest: the arrow probe is free on its
label. -/
theorem appendix_arrow_classification (Z : MonoidalInitial V) (x : V)
    (C : VCat.{w, v, u} V) :
    Function.Bijective (fun F : arrowVCat.{w, v, u} Z x ⟶ C =>
      (⟨F.obj .src, F.obj .tgt, F.emap .src .tgt⟩ :
        Σ c : C.carrier, Σ c' : C.carrier, x ⟶ (c ⟶[V] c'))) := by
  exact (Appendix.arrowFunctorDataEquiv Z x C).bijective

/-- **Theorem A.5** ([forsman2026syntactic]) for carriers in any universe `u`: the linear probes
(the point, arrow and three-object `V`-categories) are bi-dense in `V-CAT`.

The proof is `UlmerBialgebras.Paper.Appendix.Linear.isBiDense_paperLinear`, in
`UlmerBialgebras/AppendixA/Lemmas/LinearDensity.lean`. -/
theorem appendix_linear_biDense (Z : MonoidalInitial V) :
    IsBiDense (Obj := Appendix.PaperVCat.{w, v, u} V)
      (Appendix.IsPaperLinearProbe.{w, v, u} Z) :=
  Appendix.Linear.isBiDense_paperLinear Z

/-- **Lemma A.3** ([forsman2026syntactic]) for a two-edge linear forest, in the paper's tensor
order. This is the universal property of the three-object probe of Definition A.4. -/
theorem appendix_three_classification (Z : MonoidalInitial V) (x y : V)
    (C : Appendix.PaperVCat.{w, v, u} V) :
    Function.Bijective (fun F : Appendix.paperThreeVCat.{w, v, u} Z x y ⟶ C =>
      (⟨F.obj .zero, F.obj .one, F.obj .two,
        (F.emap .zero .one).unmop, (F.emap .one .two).unmop⟩ :
        Σ c₀ : C.carrier, Σ c₁ : C.carrier, Σ c₂ : C.carrier,
          (x ⟶ MonoidalOpposite.unmop (c₀ ⟶[Vᴹᵒᵖ] c₁)) ×
            (y ⟶ MonoidalOpposite.unmop (c₁ ⟶[Vᴹᵒᵖ] c₂)))) := by
  exact (Appendix.paperThreeFunctorDataEquiv Z x y C).bijective

end Appendix

end UlmerBialgebras.Paper
