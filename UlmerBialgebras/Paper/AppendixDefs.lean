module

public import UlmerBialgebras.Paper.Sec3Defs
public import UlmerBialgebras.Paper.Sec7Defs
public import UlmerBialgebras.Appendix.VCatTinyDense

/-!
# Definitions for the appendix

The paper's directed graphs (Definition A.1) are Mathlib's quivers: a type `G` of vertices with
`[Quiver.{t} G]`, edges `a ⟶ b` and paths `Quiver.Path a b`. A forest has at most one directed
path between any two vertices, including the empty paths.

The existing enriched-category library composes in the order `Hom(a,b) ⊗ Hom(b,c)`. The paper writes
the factors in the opposite order. The point and arrow `V`-categories (`unitVCat`, `arrowVCat`, from
the library) do not involve two nonidentity factors; the general forest and three-object
constructions must account for this convention explicitly.

## Main results

* `UlmerBialgebras.Paper.Appendix.IsForest`: at most one directed path between any two vertices
  of a quiver (Definition A.1).
* `UlmerBialgebras.Paper.Appendix.EnrichedGraph`: the enriched graphs of Definition A.1.
* `UlmerBialgebras.Paper.Appendix.Labelling`: a labelling of the edges by objects of the monoidal
  base (Definition A.2).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions A.1, A.2
-/

@[expose] public section

universe t w v u

namespace UlmerBialgebras.Paper.Appendix

open CategoryTheory MonoidalCategory

/-- Definition A.1 ([forsman2026syntactic]): a directed graph, here Mathlib's quiver `G`, is a
forest if it has at most one directed path between any two vertices. Mathlib has no such notion;
its `Quiver.Arborescence` is a rooted tree. -/
def IsForest (G : Type u) [Quiver.{t} G] : Prop :=
  ∀ a b : G, Subsingleton (Quiver.Path a b)

/-- The `V`-graphs of Definition A.1: an object of `V` for each ordered pair of vertices. -/
abbrev EnrichedGraph (V : Type v) (Vertices : Type u) :=
  Vertices → Vertices → V

/-- Definition A.2 ([forsman2026syntactic]): an object of the monoidal base labels each edge of the
quiver `G`. -/
abbrev Labelling (G : Type u) [Quiver.{t} G] (V : Type v) :=
  ∀ ⦃a b : G⦄, (a ⟶ b) → V

end UlmerBialgebras.Paper.Appendix
