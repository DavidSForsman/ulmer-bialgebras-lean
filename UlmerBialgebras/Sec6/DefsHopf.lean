module

public import UlmerBialgebras.Sec6.DefsGrp
public import UlmerBialgebras.Sec3.DefsLoc
public import UlmerBialgebras.Sec6.DefsLoc
public import Foundations.CategoryTheory.Monoidal.CocommProducts
public import Foundations.CategoryTheory.Factorization.RegularExact
public import Foundations.CategoryTheory.Exact.SemiAbelian
public import Foundations.CategoryTheory.Monoidal.MonadReflexive
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

/-!
# Corollary 6.11: definitions

The objects of the statement of Corollary 6.11 are already available:

* `CategoryTheory.CommComon A` (Mathlib): the cocommutative comonoids `Comon_A^coc` in a symmetric
  monoidal category `A`, with Fox's cartesian structure (the product of two cocommutative comonoids
  is their tensor product in `A`) from `Foundations.CategoryTheory.Monoidal.CocommProducts`;
* `UlmerBialgebras.Paper.UniversalAlgebra.grpExtLanguage` and
  `UlmerBialgebras.Paper.UniversalAlgebra.grpInl` (`UlmerBialgebras/Sec6/DefsTheoryMorphism.lean`):
  the many-sorted language of groups in each sort with further function symbols, and the inclusion
  of the language of groups into it;
* `UlmerBialgebras.Paper.grpEqTheory` (`UlmerBialgebras/Sec6/DefsAlgTheory.lean`): the theory of
  groups in each sort;
* `MSLanguage.Theory.ModelCat` (`Foundations/CategoryTheory/UniversalAlgebra/Basic.lean`): the
  category `(Comon_A^coc)^T` of models of a theory;
* `ModuleCat.{u} R`: the symmetric monoidal category `Mod_R`.

The proof also uses `Grp (CategoryTheory.CommComon A)`, the cocommutative Hopf monoids
`Hopf_A^coc`, and the `Σ_Cart` forms of the theory of groups of `UlmerBialgebras/Sec6/DefsGrp.lean`.

The only new definition is the symmetric structure on `Cᵒᵖ`. Mathlib provides the braiding
`β_X,Y = (β_{Y,X})ᵒᵖ`; we record that it is symmetric when `C` is. This makes
`Comon^coc_{Mod_R^op} = CommComon (ModuleCat R)ᵒᵖ` (affine `R`-schemes) a cartesian category.

## Main results

* `UlmerBialgebras.symmetricCategoryOp`: the opposite of a symmetric monoidal category is symmetric.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Corollary 6.11
* [M. Gran, F. Sterck, J. Vercruysse, *A semi-abelian extension of a theorem by Takeuchi*]
  [GRAN20194171]
* [D. Forsman, *On the semi-abelianness of affine group schemes*]
  [forsman2026semiabeliannessaffinegroupschemes]
-/

@[expose] public section

universe v u

namespace UlmerBialgebras

open CategoryTheory MonoidalCategory Opposite

/-- The opposite of a symmetric monoidal category is symmetric, with the braiding provided by
Mathlib (`β_X,Y = (β_{Y,X})ᵒᵖ`). -/
instance symmetricCategoryOp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : SymmetricCategory Cᵒᵖ where
  toBraidedCategory := inferInstance
  symmetry X Y := Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)

end UlmerBialgebras
