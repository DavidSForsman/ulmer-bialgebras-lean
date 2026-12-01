module

public import UlmerBialgebras.AppendixA.DefsForest

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Appendix A: the arrow and three-object probes, and Theorem A.5 in any universe (statements)

Checked statements for Appendix A of [forsman2026syntactic]: two cases of Lemma A.3, the enriched
functors out of the arrow and the three-object probes (the notation after Definition A.4), and
Theorem A.5 for carriers in any universe.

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

/-- **Appendix A, arrow probe** ([forsman2026syntactic], Appendix A).

```latex
\item $H\colon\mathbf{2}_x\to\C$ is equivalently described as a choice of objects $c,c'$ and a
morphism $f\colon x\to\C(c,c')$. Motivated by this, we write $H=H_f$.
```

**Reading.**
* $H\colon\mathbf{2}_x\to\C$ is choice of objects and morphism ↦ bijective correspondence of
  enriched functors `arrowVCat Z x ⟶ C` with triples of two objects `c, c'` and a morphism
  `x ⟶ (c ⟶[V] c')`: the arrow probe is free on its label.

**Deviations.** none recorded.
-/
theorem appendix_arrow_classification (Z : MonoidalInitial V) (x : V)
    (C : VCat.{w, v, u} V) :
    Function.Bijective (fun F : arrowVCat.{w, v, u} Z x ⟶ C =>
      (⟨F.obj .src, F.obj .tgt, F.emap .src .tgt⟩ :
        Σ c : C.carrier, Σ c' : C.carrier, x ⟶ (c ⟶[V] c'))) := sorry

/-- **Appendix A, bi-density of linear probes, for carriers in any universe**
([forsman2026syntactic], Appendix A).

```latex
We show that 
$$
\K(\C,\D)\to[\K(-,\C)|_{\A^{\op}},\K(-,\D)|_{\A^{\op}}]_\Psd, F\mapsto F_*,
$$
is fully faithful and essentially surjective on objects.
```

**Reading.**
* monoidal category $\V$ with absorbing initial object ↦ `V : Type v` with
  `[Category.{w} V] [MonoidalCategory V]` and `Z : MonoidalInitial V`.
* $2$-category $\K \coloneqq \V\text{-}\CAT$ ↦ `Appendix.PaperVCat.{w, v, u} V`:
  `V`-categories whose composition is written in the paper's order `Hom(b,c) ⊗ Hom(a,b)`, with
  their objects in a separate universe `u`.
* Theorem A.5, fully faithful and essentially surjective ↦ `IsBiDense` for the class
  `Appendix.IsPaperLinearProbe.{w, v, u} Z` of linear probes $\{\mathbf{1}, \mathbf{2}_x,
  \mathbf{3}_{x,y}\}$ in `Appendix.PaperVCat.{w, v, u} V`, for carriers in any universe `u`
  (`appendix_biDense` is the case of carriers in `Type (max u w)`).

**Deviations.** none recorded.
-/
theorem appendix_linear_biDense (Z : MonoidalInitial V) :
    IsBiDense (Obj := Appendix.PaperVCat.{w, v, u} V)
      (Appendix.IsPaperLinearProbe.{w, v, u} Z) := sorry

/-- **Appendix A, three-object probe** ([forsman2026syntactic], Appendix A).

```latex
\item $L\colon \mathbf{3}_{x,y}\to\C$ amounts to a choice of objects $c_0,c_1,c_2$ and
morphisms $f\colon x\to\C(c_0,c_1)$, $g\colon y\to\C(c_1,c_2)$, with $L_{0,2}\colon y\otimes
x\to \C(c_0, c_2)$ being $\mu_{c_0,c_1,c_2}\circ(g\otimes f)$, where $\mu$ denotes the
composition of $\C$. We denote by $j_c\colon I\to \C(c,c)$ the identity of an object $c$ in
$\C$.
```

**Reading.**
* "$L\colon \mathbf{3}_{x,y}\to\C$ amounts to a choice of objects $c_0,c_1,c_2$ and morphisms
  $f\colon x\to\C(c_0,c_1)$, $g\colon y\to\C(c_1,c_2)$" ↦ the map
  `F ↦ ⟨F.obj .zero, F.obj .one, F.obj .two, (F.emap .zero .one).unmop, (F.emap .one .two).unmop⟩`
  is a bijection from the enriched functors `Appendix.paperThreeVCat Z x y ⟶ C` onto the triples of
  objects $c_0, c_1, c_2$ of `C` with morphisms $f\colon x \to \C(c_0, c_1)$ and
  $g\colon y \to \C(c_1, c_2)$ of `V`; the hom-objects are `unmop (c₀ ⟶[Vᴹᵒᵖ] c₁)`, in the
  paper's tensor convention.
* "with $L_{0,2}$ being $\mu_{c_0,c_1,c_2}\circ(g\otimes f)$" ↦ not a separate clause: it holds for
  every enriched functor, by functoriality.

**Deviations.** none recorded.
-/
theorem appendix_three_classification (Z : MonoidalInitial V) (x y : V)
    (C : Appendix.PaperVCat.{w, v, u} V) :
    Function.Bijective (fun F : Appendix.paperThreeVCat.{w, v, u} Z x y ⟶ C =>
      (⟨F.obj .zero, F.obj .one, F.obj .two,
        (F.emap .zero .one).unmop, (F.emap .one .two).unmop⟩ :
        Σ c₀ : C.carrier, Σ c₁ : C.carrier, Σ c₂ : C.carrier,
          (x ⟶ MonoidalOpposite.unmop (c₀ ⟶[Vᴹᵒᵖ] c₁)) ×
            (y ⟶ MonoidalOpposite.unmop (c₁ ⟶[Vᴹᵒᵖ] c₂)))) := sorry

end Appendix

end UlmerBialgebras.Paper
