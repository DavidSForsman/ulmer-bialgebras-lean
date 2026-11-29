module

public import UlmerBialgebras.Proofs.Sec6.HopfExactness
public import UlmerBialgebras.Proofs.Sec6.HopfOpLoc
public import UlmerBialgebras.Proofs.Sec6.HopfCocExactness
public import UlmerBialgebras.Proofs.Sec5.ExactnessBridge

/-!
# Corollary 6.11

* `grpExt_barrExact_reduction`: Fox's products and the created coreflexive equalizers give
  `Comon_A^coc` finite limits, and the reflexive coequalizers of `A` lift to it with the product
  preserving them (`Cor611.cocomm_*`). The abstract core
  `Cart.barrExact_grpExtTheory` then applies: the dictionary `M^{T_Grp} ≌ (S → Grp B)` and
  Corollary 6.9. The statements and the proofs use Barr-exactness `CategoryTheory.BarrExact`.
* `grpExt_barrExact_moduleCat`: `Mod_R` and `Mod_R^op` satisfy the hypotheses of the reduction
  when `R` is von Neumann regular (`UlmerBialgebras/Proofs/Sec6/HopfExactness.lean`).
  `Hopf^coc_{Mod_R}` and `Hopf^coc_{Mod_R^op}` are Barr-exact by Lemma 6.10, localizing at the
  maximal ideals through Theorem 3.22, as in the paper (`Loc.isBarrExact_grp_commComon_moduleCat`,
  `Loc.isBarrExact_grp_commComon_moduleCat_op`).

## Main results

* `UlmerBialgebras.Paper.grpExt_barrExact_reduction`: the reduction step of the proof of
  Corollary 6.11 (not a numbered result), in its `Σ_Cart` form: for a symmetric monoidal `A`
  with coreflexive equalizers and reflexive coequalizers, both preserved by the tensor product in
  each variable, if `Hopf_A^coc = Grp(Comon_A^coc)` is Barr-exact, then `(Comon_A^coc)^T` is
  Barr-exact for every algebraic theory `T` extending the theory of groups in each sort.
* `UlmerBialgebras.Paper.grpExt_barrExact_moduleCat`: Corollary 6.11 in its `Σ_Cart` form: for
  a commutative von Neumann regular ring `R`, `(Comon_A^coc)^T` is Barr-exact for
  `A = Mod_R^op` and for `A = Mod_R`, with `Mod_R = ModuleCat.{u} R`. The checked statement of
  Corollary 6.11 (`UniversalAlgebra.modelCat_barrExact_moduleCat`,
  `UlmerBialgebras/Proofs/Sec6/UniversalAlgebra/Exactness.lean`) does not use it: it is proved by
  `modelCat_barrExact_reduction` → `barrExact_modelCat` → `barrExact_cartThy_of_grp` →
  `barrExact_thyObj_of_restrict` (Corollary 6.9).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Corollaries 6.9
  and 6.11
* [M. Gran, F. Sterck, J. Vercruysse, *A semi-abelian extension of a theorem by
  Takeuchi*][GRAN20194171]
* [D. Forsman, *On the semi-abelianness of affine group
  schemes*][forsman2026semiabeliannessaffinegroupschemes]
-/

@[expose] public section

universe u v

namespace UlmerBialgebras.Paper

open CategoryTheory Limits MonoidalCategory Cart Loc

/-- **The reduction step of Corollary 6.11 to groups** ([forsman2026syntactic]). Let `A` be a
symmetric monoidal category with coreflexive equalizers, preserved by the tensor product in each
variable, and reflexive coequalizers, preserved by `Z ⊗ -` (so, by the symmetry, by `- ⊗ Z`).
If `Hopf_A^coc = Grp(Comon_A^coc)` is Barr-exact, then
`(Comon_A^coc)^T` is exact for every multi-sorted theory `T` of universal algebra extending the
theory of groups in each sort. -/
theorem grpExt_barrExact_reduction (A : Type u) [Category.{v} A] [MonoidalCategory A]
    [SymmetricCategory A] [HasCoreflexiveEqualizers A] [HasReflexiveCoequalizers A]
    [∀ Z : A, Comonad.PreservesLimitOfIsCoreflexivePair (tensorLeft Z)]
    [∀ Z : A, Comonad.PreservesLimitOfIsCoreflexivePair (tensorRight Z)]
    [∀ Z : A, CategoryTheory.PreservesReflexiveCoeq (tensorLeft Z)]
    [BarrExact (Grp (CategoryTheory.CommComon A))]
    (S Fn' : Type) (dom' cod' : Fn' → Trm cartFunSig (fun _ : S => ()) ()) {E' : Type}
    (edom ecod : E' → (grpExtSig S Fn' dom' cod').CTrm ())
    (elhs erhs : ∀ e, (grpExtSig S Fn' dom' cod').Path (edom e) (ecod e))
    (halg : (grpExtTheory S Fn' dom' cod' edom ecod elhs erhs).IsAlgebraic) :
    BarrExact ((cartModel (CategoryTheory.CommComon A)).thyObj (grpExtSig S Fn' dom' cod')
      (grpExtTheory S Fn' dom' cod' edom ecod elhs erhs) : Type (max u v)) := by
  have := Cor611.cocomm_hasFiniteLimits A
  have := UlmerBialgebras.CommComon.hasReflexiveCoequalizers (V := A)
  have := fun X => (Cor611.cocomm_standing A X).1
  have := fun X => (Cor611.cocomm_standing A X).2
  exact (barrExact_grpExtTheory_univ.{v, u}
    inferInstance S Fn' dom' cod' edom ecod elhs erhs halg)

/-- **Corollary 6.11, for `ModuleCat R`** ([forsman2026syntactic]): let `R` be a commutative
von Neumann regular ring and `T` a multi-sorted theory of universal algebra extending the theory of
groups in each sort. Then `(Comon_A^coc)^T` is exact for `A = Mod_R^op` (where `Comon_A^coc` is
the category of affine `R`-schemes) and for `A = Mod_R`, with `Mod_R = ModuleCat.{u} R`.
-/
theorem grpExt_barrExact_moduleCat (R : Type u) [CommRing R] (hR : IsVonNeumannRegularRing R)
    (S Fn' : Type) (dom' cod' : Fn' → Trm cartFunSig (fun _ : S => ()) ()) {E' : Type}
    (edom ecod : E' → (grpExtSig S Fn' dom' cod').CTrm ())
    (elhs erhs : ∀ e, (grpExtSig S Fn' dom' cod').Path (edom e) (ecod e))
    (halg : (grpExtTheory S Fn' dom' cod' edom ecod elhs erhs).IsAlgebraic) :
    BarrExact ((cartModel (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ)).thyObj
      (grpExtSig S Fn' dom' cod') (grpExtTheory S Fn' dom' cod' edom ecod elhs erhs) :
        Type (u + 1)) ∧
    BarrExact ((cartModel (CategoryTheory.CommComon (ModuleCat.{u} R))).thyObj
      (grpExtSig S Fn' dom' cod') (grpExtTheory S Fn' dom' cod' edom ecod elhs erhs) :
        Type (u + 1)) := by
  refine ⟨?_, ?_⟩
  · have := fun Z => Loc.moduleCatOp_preservesReflexiveCoeq_tensorLeft R hR Z
    have := fun Z => Loc.moduleCatOp_preservesReflexiveCoeq_tensorRight R hR Z
    have := Loc.isBarrExact_grp_commComon_moduleCat_op R hR
    exact grpExt_barrExact_reduction (ModuleCat.{u} R)ᵒᵖ S Fn' dom' cod' edom ecod elhs erhs halg
  · have := fun Z => Loc.moduleCat_preservesCoreflexiveEq_tensorLeft R hR Z
    have := fun Z => Loc.moduleCat_preservesCoreflexiveEq_tensorRight R hR Z
    have := Loc.isBarrExact_grp_commComon_moduleCat R hR
    exact grpExt_barrExact_reduction (ModuleCat.{u} R) S Fn' dom' cod' edom ecod elhs erhs halg

end UlmerBialgebras.Paper
