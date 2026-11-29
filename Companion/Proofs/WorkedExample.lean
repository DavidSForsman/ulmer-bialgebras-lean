module

public import Foundations.CategoryTheory.Presentable.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Companion.Proofs.MonoidsPresentable
public import UlmerBialgebras.Proofs.Sec2.Sec2
public import UlmerBialgebras.Proofs.Sec3.Sec3

/-!
# A worked example: algebras over a field form a locally presentable category

This file shows, in four steps, how the paper's framework is applied to a concrete case. The
result, `algCat_isLocallyPresentable`, is a statement about Mathlib's own `AlgCat k`, which
mentions none of the framework.

1. **The theory.** `MonEx.oneSig` is the one-sorted signature of monoids over `Σ_Mon`
   (a multiplication `x ⊗ x → x` and a unit `I → x`), and `MonEx.monTheory` adds the
   associativity and unit equations (Example 3.20 (1)).
2. **The model.** `MonEx.monModel V` interprets `Σ_Mon` in a monoidal category `V`: `⊗` is `V`'s
   tensor product and `I` its unit. Its object of bialgebras `M^T` is the equifier
   `MonoidsPresentable.monEquifier V`.
3. **Theorem 5.11.** For `V = ModuleCat k`, every hypothesis of Theorem 5.11 (1) holds: `V` is
   locally presentable (`ModuleCat.isLocallyFinitelyPresentable`), and `⊗` preserves colimits in
   each variable, since `ModuleCat k` is monoidal closed and symmetric. So `M^T` is locally
   presentable (`MonoidsPresentable.monEquifier_isLocallyPresentable`).
4. **Back to Mathlib.** Example 3.20 (1) (`ex_3_20_1`) identifies `M^T` with `Mon V`, and Mathlib
   identifies `Mon (ModuleCat k)` with `AlgCat k` (`ModuleCat.monModuleEquivalenceAlgebra`).
   Local presentability is invariant under equivalence (`Equivalence.isLocallyPresentable`).

The file adds no checked statement: it only combines results that the release states and proves.

## Main results

* `UlmerBialgebras.Paper.WorkedExample.algCat_isLocallyPresentable`: the category of algebras
  over a field is locally presentable, by Theorem 5.11 (1).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Example
  3.20 (1) and Theorem 5.11
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits UlmerBialgebras UlmerBialgebras.Paper

namespace UlmerBialgebras.Paper.WorkedExample

variable (k : Type u) [Field k]

/-- `X ⊗ -` and `- ⊗ X` agree on the symmetric category `ModuleCat k`, so `- ⊗ X` preserves
colimits too (step 3). -/
instance (X : ModuleCat.{u} k) : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- Step 4: **the object of bialgebras of the theory of monoids in `ModuleCat k` is Mathlib's
`AlgCat k`**, by Example 3.20 (1) and `ModuleCat.monModuleEquivalenceAlgebra`. -/
noncomputable def thyObjEquivAlgCat :
    MonEx.ThyObj.{u, u + 1} (ModuleCat.{u} k) ≌ AlgCat.{u} k :=
  let h := ex_3_20_1.{u + 1, u} (ModuleCat.{u} k)
  let F := Classical.choose h
  let hG := Classical.choose_spec h
  let G := Classical.choose hG
  have hFG := (Classical.choose_spec hG).1
  have hGF := (Classical.choose_spec hG).2.1
  (⟨F, G, eqToIso hFG.symm, eqToIso hGF, by intro X; simp [eqToHom_map]⟩ :
      MonEx.ThyObj.{u, u + 1} (ModuleCat.{u} k) ≌ Mon (ModuleCat.{u} k)).trans
    ModuleCat.monModuleEquivalenceAlgebra

/-- **The category of `k`-algebras is locally presentable**, by Theorem 5.11 (1) applied to the
theory of monoids in `ModuleCat k` (step 3), transported along `M^T ≌ AlgCat k` (step 4). -/
theorem algCat_isLocallyPresentable : IsLocallyPresentable.{u} (AlgCat.{u} k) :=
  have : IsLocallyPresentable.{u} (MonEx.ThyObj.{u, u + 1} (ModuleCat.{u} k)) :=
    (MonoidsPresentable.monEquifier_isLocallyPresentable (ModuleCat.{u} k)).2.1
  (thyObjEquivAlgCat k).isLocallyPresentable

end UlmerBialgebras.Paper.WorkedExample
