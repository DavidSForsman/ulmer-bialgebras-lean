module

public import UlmerBialgebras.AppendixA.DefsReverse
public import UlmerBialgebras.AppendixA.DefsForest
public import UlmerBialgebras.AppendixA.Lemmas.Reverse
public import UlmerBialgebras.AppendixA.Lemmas.Forest
public import UlmerBialgebras.AppendixA.Lemmas.Linear
public import UlmerBialgebras.AppendixA.Lemmas.LinearDensity

/-!
# Appendix A: Lemma A.3, Definition A.4 and Theorem A.5 (proofs)

`UlmerBialgebras/AppendixA/ProofsA3A5.lean` proves two cases of Lemma A.3, for the arrow and the
three-object probes (`appendix_arrow_classification`, `appendix_three_classification`), and
Theorem A.5 for carriers in any universe (`appendix_linear_biDense`). The classification of the
point probe, the transformations out of the arrow probe and the bi-density of two larger classes
are proved in `UlmerBialgebras/Implicit/RepresentablesAndProbes.lean`.

## Main results

* `UlmerBialgebras.Paper.appendix_biDense`: Theorem A.5: the class of point, arrow and three-object
  linear probes is bi-dense in `V-Cat`, in the paper's tensor convention.
* `UlmerBialgebras.Paper.lem_A_3`: Lemma A.3: a labelled forest has a free enriched category, whose
  hom-objects are the labels of paths and initial objects where there is no path.
* `UlmerBialgebras.Paper.def_A_4_isForest`: Definition A.4: the linear graph `0 → 1 → ⋯ → n-1` is a
  forest.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Appendix A
* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal categories in
  particular*][hofstraInnerAutoequivalencesGeneral2024], Lemma 7.1
* [H. Wolff, *V-cat and V-graph*][wolffVcatVgraph1974]
-/

@[expose] public section

universe t w v u

namespace UlmerBialgebras.Paper

open CategoryTheory MonoidalCategory MonoidalOpposite

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-- **Theorem A.5** ([forsman2026syntactic]; cf. Hofstra–Karvonen
[hofstraInnerAutoequivalencesGeneral2024], Lemma 7.1): the exact class of the point, arrow and
three-object linear probes is bi-dense, in the paper's tensor convention.

The proof is `UlmerBialgebras.Paper.Appendix.Linear.isBiDense_paperLinear`, in
`UlmerBialgebras/AppendixA/Lemmas/LinearDensity.lean`. -/
theorem appendix_biDense (Z : MonoidalInitial V) :
    IsBiDense (Obj := Appendix.PaperVCat.{w, v, max u w} V)
      (Appendix.IsPaperLinearProbe.{w, v, max u w} Z) := by
  exact Appendix.Linear.isBiDense_paperLinear Z


/-- **Lemma A.3** ([forsman2026syntactic]): a labelled forest `G` has a free enriched category `Ḡ_ℓ`
(paper convention). Its objects are the vertices (`ι`). Its hom-object `Ḡ_ℓ(a,b)` is identified by
`θ` with `ℓ(p)` when `p : a → b` is a path, and it is initial when there is no path. Its composition
`Ḡ_ℓ(b,c) ⊗ Ḡ_ℓ(a,b) → Ḡ_ℓ(a,c)` is the unique morphism out of an initial object when there is no
path `a → b` or no path `b → c`. For paths `p : a → b` and `q : b → c` it corresponds under `θ` to
the canonical isomorphism `ℓ(q) ⊗ ℓ(p) ≅ ℓ(qp)` (`pathLabelCompIso`). The identities correspond to
the identity of `ℓ(empty path) = I`, and the edge inclusions `incl` to `ℓ(e) ≅ ℓ(e) ⊗ I`, the label
of the one-edge path. Enriched functors out of `Ḡ_ℓ` correspond bijectively, through `incl`, to
vertex maps with edge maps `ℓ(e) → D(f a, f b)`.

The proof is `UlmerBialgebras.Paper.Appendix.Forest.exists_paperVCat_free_of_isForest`, in
`UlmerBialgebras/AppendixA/Lemmas/Forest.lean`. -/
theorem lem_A_3 (Z : MonoidalInitial V) (G : Type u) [Quiver.{t} G] (hG : Appendix.IsForest G)
    (ℓ : Appendix.Labelling G V) :
    ∃ (C : Appendix.PaperVCat.{w, v, u} V) (ι : G ≃ C.carrier)
      (θ : ∀ (a b : G) (p : Quiver.Path a b),
        unmop (ι a ⟶[Vᴹᵒᵖ] ι b) ≅ Appendix.pathLabel ℓ p)
      (incl : ∀ ⦃a b : G⦄ (e : a ⟶ b), ℓ e ⟶ unmop (ι a ⟶[Vᴹᵒᵖ] ι b)),
      (∀ a b : G, IsEmpty (Quiver.Path a b) →
        Nonempty (Limits.IsInitial (unmop (ι a ⟶[Vᴹᵒᵖ] ι b)))) ∧
      (∀ a b c : G, IsEmpty (Quiver.Path a b) ∨ IsEmpty (Quiver.Path b c) →
        Nonempty (Limits.IsInitial (unmop (ι b ⟶[Vᴹᵒᵖ] ι c) ⊗ unmop (ι a ⟶[Vᴹᵒᵖ] ι b)))) ∧
      (∀ (a b c : G) (p : Quiver.Path a b) (q : Quiver.Path b c),
        (eComp Vᴹᵒᵖ (ι a) (ι b) (ι c)).unmop ≫ (θ a c (p.comp q)).hom =
          ((θ b c q).hom ⊗ₘ (θ a b p).hom) ≫ (Appendix.pathLabelCompIso ℓ p q).hom) ∧
      (∀ a : G, (eId Vᴹᵒᵖ (ι a)).unmop ≫ (θ a a Quiver.Path.nil).hom = 𝟙 (𝟙_ V)) ∧
      (∀ ⦃a b : G⦄ (e : a ⟶ b),
        incl e ≫ (θ a b ((Quiver.Path.nil : Quiver.Path a a).cons e)).hom = (ρ_ (ℓ e)).inv) ∧
      ∀ D : Appendix.PaperVCat.{w, v, u} V, Function.Bijective (fun F : C ⟶ D =>
        (⟨fun a => F.obj (ι a), fun a b e => incl e ≫ (F.emap (ι a) (ι b)).unmop⟩ :
          Σ f : G → D.carrier,
            ∀ ⦃a b : G⦄ (e : a ⟶ b), ℓ e ⟶ unmop (f a ⟶[Vᴹᵒᵖ] f b))) :=
  Appendix.Forest.exists_paperVCat_free_of_isForest Z G hG ℓ

/-- **Definition A.4** ([forsman2026syntactic]): the linear graph `0 → 1 → ⋯ → n-1` is a forest, so
Lemma A.3 gives the linear enriched category `n_{x_1,…,x_{n-1}}` for every labelling.

The proof is `UlmerBialgebras.Paper.Appendix.linearGraph_isForest`, in
`UlmerBialgebras/AppendixA/Lemmas/Linear.lean`. -/
theorem def_A_4_isForest (n : ℕ) : Appendix.IsForest (Appendix.LinearGraph.{u} n) :=
  Appendix.linearGraph_isForest n

end UlmerBialgebras.Paper
