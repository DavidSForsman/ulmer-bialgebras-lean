module

public import UlmerBialgebras.Sec6.DefsAlgTheory

/-!
# Corollary 5.9 for theories of universal algebra (statements)

Corollary 5.9 quantifies over "single-sorted theories of universal algebra with a countable
signature". Here such a theory is an equational theory `T : L.Theory` over a many-sorted language
`L : MSLanguage` with one sort and countably many function symbols, and `C^T` is the category
`T.ModelCat C` of its models in `C`, with the forgetful functor `Theory.ModelCat.forget C T`
(`Foundations/CategoryTheory/UniversalAlgebra/Basic.lean`). The companion statement for shapes of
any size, `cor_5_9_small`, is in `UlmerBialgebras/Sec5/Statements.lean`.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_monadic`: `T.ModelCat C` has countable
  colimits and its forgetful functor is monadic.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_strictlyCreates`: the forgetful functor
  strictly creates countable sifted colimits.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Corollary 5.9
-/

@[expose] public section

universe v w s

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MSLanguage

/-- **Corollary 5.9** ([forsman2026syntactic], §5): monadicity and countable colimits.

```latex
Let $\C$ be a cartesian closed category with countable colimits. Then for any single-sorted theory
$T$ of universal algebra with a countable signature, the category $\C^T$ has countable colimits and
the forgetful functor $U\colon \C^T\to \C$ is monadic and $U$ strictly creates countable sifted
colimits.
```

**Reading.**
* cartesian closed category with countable colimits ↦
  `[Category.{max s v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]` and
  `HasColimitsOfSizeLE Cardinal.aleph0.{max s v} C`.
* single-sorted theory of universal algebra with a countable signature ↦ an equational theory
  `T : L.Theory` over a many-sorted language `L : MSLanguage` with one sort (`[Unique L.Sorts]`)
  and countably many function symbols (`Cardinal.mk L.Functions ≤ Cardinal.aleph0`).
* sizes: `L : MSLanguage.{s, s}` has its sorts and symbols in one universe `s`, and `C` has its
  morphisms in `Type (max s v)`. A single-sorted countable language is isomorphic to one with
  `s = 0`, and at `s = 0` the statement applies to every `C : Type (max v w)`, and to other `C`
  through `ULift`.
* `$\C^T$` ↦ `T.ModelCat C`, the category of models of `T` in `C`, with its forgetful functor
  `Theory.ModelCat.forget C T`. That functor lands in `L.Sorts → C`, the families of objects
  indexed by the sorts; with one sort (`[Unique L.Sorts]`) this category is isomorphic to `C`, so
  the functor is the paper's $U\colon \C^T\to \C$.
* "$\C^T$ has countable colimits and $U$ is monadic" ↦ the two conjuncts. The strict creation of
  countable sifted colimits is `modelCat_strictlyCreates`.

**Deviations.**
- size: `C` has objects in `Type (max s v w)` and morphisms in `Type (max s v)`
  (docs/CHALLENGE.md, *Size migration*).
-/
theorem modelCat_monadic {L : MSLanguage.{s, s}} (C : Type (max s v w))
    [Category.{max s v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (hcol : HasColimitsOfSizeLE Cardinal.aleph0.{max s v} C) [Unique L.Sorts]
    (hsize : Cardinal.mk L.Functions ≤ Cardinal.aleph0) (T : L.Theory) :
    Nonempty (MonadicRightAdjoint (Theory.ModelCat.forget C T)) ∧
      HasColimitsOfSizeLE Cardinal.aleph0.{max s v} (T.ModelCat C) := sorry

/-- **Corollary 5.9** ([forsman2026syntactic], §5): strict creation of countable sifted
colimits.

```latex
the forgetful functor $U\colon \C^T\to \C$ is monadic and $U$ strictly creates countable sifted
colimits.
```

**Reading.**
* the hypotheses ↦ those of `modelCat_monadic`.
* "$U$ strictly creates countable sifted colimits" ↦ `StrictlyCreatesLeftKan` along `toOne I` for
  every sifted `I : Cat` with countably many objects and every diagram `d : I ⟶ T.ModelCat C`.

**Deviations.**
- size: as for `modelCat_monadic`.
- stronger: the creation clause bounds the objects of `I` only, not its morphisms.
-/
theorem modelCat_strictlyCreates {L : MSLanguage.{s, s}} (C : Type (max s v w))
    [Category.{max s v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    (hcol : HasColimitsOfSizeLE Cardinal.aleph0.{max s v} C) [Unique L.Sorts]
    (hsize : Cardinal.mk L.Functions ≤ Cardinal.aleph0) (T : L.Theory)
    (I : Cat.{max s v, max s v w}) [IsSifted (I : Type (max s v w))]
    (hI : Cardinal.mk (I : Type (max s v w)) ≤ Cardinal.aleph0)
    (d : I ⟶ Cat.of (T.ModelCat C)) :
    StrictlyCreatesLeftKan (toOne I) d (Theory.ModelCat.forget C T).toCatHom := sorry


end UlmerBialgebras.Paper.UniversalAlgebra
