module

public import Foundations.CategoryTheory.UniversalAlgebra.Basic

/-!
# Single-sorted languages and commutative theories

A single-sorted algebraic language, as an `MSLanguage` whose sorts are `PUnit`
(`MSLanguage.single`). For a carrier `M : PUnit → C`, the argument and result objects
`M (argSorts f i)` and `M (resSort f)` are `M ⟨⟩` by definition, so no cast appears.

Two operations `f` and `g` of a structure **commute** (`MSLanguage.Structure.OpsCommute`) if
applying `f` to a matrix of generalized elements row by row and then `g`, or `g` column by
column and then `f`, gives the same result. A theory is **commutative in `C`**
(`MSLanguage.Theory.IsCommutativeIn`) if any two operations commute in each of its models in `C`.

## Main results

* `UlmerBialgebras.Paper.MSLanguage.single`: the single-sorted language with function symbols
  `Fn` of arities `arity`.
* `UlmerBialgebras.Paper.MSLanguage.Structure.OpsCommute`: two operations of a structure commute.
* `UlmerBialgebras.Paper.MSLanguage.Theory.IsCommutativeIn`: a theory is commutative in `C`.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v u s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

namespace MSLanguage

/-- The **single-sorted** algebraic language with function symbols `Fn` of arities `arity`: its
sorts are `PUnit`, and every argument and the result of a function symbol have the one sort. -/
abbrev single (Fn : Type s) (arity : Fn → ℕ) : MSLanguage.{s, s} where
  Sorts := PUnit.{s + 1}
  Functions := Fn
  arity := arity
  argSorts := fun _ _ => ⟨⟩
  resSort := fun _ => ⟨⟩

variable {Fn : Type s} {arity : Fn → ℕ} {C : Type u} [Category.{v} C] [HasFiniteProducts C]

/-- The operations `f` and `g` of the `single Fn arity`-structure `M` **commute**: for every
matrix `x` of generalized elements of `M ⟨⟩` with `arity f` rows and `arity g` columns, applying
`f` to each column and then `g` to the results equals applying `g` to each row and then `f`. -/
def Structure.OpsCommute (M : PUnit.{s + 1} → C) [(single Fn arity).Structure M]
    (f g : Fn) : Prop :=
  ∀ ⦃Y : C⦄ (x : Fin (arity f) → Fin (arity g) → (Y ⟶ M ⟨⟩)),
    Pi.lift (fun j => Pi.lift (fun i => x i j) ≫ funMap (L := single Fn arity) f) ≫
        funMap (L := single Fn arity) g =
      Pi.lift (fun i => Pi.lift (fun j => x i j) ≫ funMap (L := single Fn arity) g) ≫
        funMap (L := single Fn arity) f

variable (C) in
/-- The theory `T` is **commutative in `C`**: in every model of `T` in `C`, any two operations
commute. -/
def Theory.IsCommutativeIn (T : (single Fn arity).Theory) : Prop :=
  ∀ (m : T.ModelCat C) (f g : Fn), Structure.OpsCommute (arity := arity) m.Carrier f g

end MSLanguage

end UlmerBialgebras.Paper
