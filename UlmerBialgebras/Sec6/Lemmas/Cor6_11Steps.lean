module

public import UlmerBialgebras.Sec5.ProofsUniversalAlgebra
public import UlmerBialgebras.Sec6.Lemmas.Paths
public import UlmerBialgebras.Sec6.Lemmas.CartSmall
public import UlmerBialgebras.Implicit.AlgTheory
public import UlmerBialgebras.Sec5.Lemmas.AlgTheoryTransport
public import Foundations.CategoryTheory.EqToHom
public import UlmerBialgebras.Sec6.Lemmas.HopfOpLoc
public import UlmerBialgebras.Sec6.ProofsCor6_7to6_9
public import UlmerBialgebras.Sec6.Lemmas.CommComonOp
public import UlmerBialgebras.Sec3.Lemmas.LaxLimitEquivSMon
public import UlmerBialgebras.Sec4.Kan.CatModelLimits
public import UlmerBialgebras.Sec6.DefsTheoryMorphism

/-!
# Corollary 6.11: lemmas for the proof

The steps of the proof of `modelCat_barrExact_moduleCat` (`UlmerBialgebras/Sec6/ProofsHopf.lean`).

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.barrExact_cartThy_of_grp`: if `Grp B` is Barr-exact, the
  models of a theory over `grpExtLanguage S Fn' …` that contains the group axioms form an exact
  category (by Corollary 6.9).
* `UlmerBialgebras.Paper.UniversalAlgebra.barrExact_modelCat`: the same for `T.ModelCat B`, for `B`
  in any universes.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_barrExact_reduction`: the reduction step of
  Corollary 6.11, for `B = Comon_A^coc`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Corollary 6.11
-/

@[expose] public section

universe u v u₁

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory Cart MSLanguage

variable {S Fn' : Type u₁} {arity' : Fn' → ℕ} {argSorts' : ∀ f, Fin (arity' f) → S}
  {resSort' : Fn' → S}

section Core

variable {B : Type (max u₁ u)} [Category.{max u₁ u} B] [CartesianMonoidalCategory B]
  [HasFiniteLimits B]
  [HasReflexiveCoequalizers B] [∀ Z : B, CategoryTheory.PreservesReflexiveCoeq (tensorLeft Z)]
  [∀ Z : B, CategoryTheory.PreservesReflexiveCoeq (tensorRight Z)]

include B in
/-- The models of the translation of the equational theory of groups form an exact category, when
`Grp B` is Barr-exact. -/
theorem barrExact_cartThy_grpEqTheory (h : CategoryTheory.BarrExact (Grp B)) :
    BarrExact (Theory.cartThy.{u, u, u₁} B (grpEqTheory S)) := by
  obtain ⟨F, G, h₁, h₂, -⟩ := grp_modelCat_iso.{u, u, u₁} B S
  have := barrExact_grpModel S h
  exact (this.of_equivalence (equivOfInverse F G h₁ h₂).symm).of_equivalence
    (modelCatEquivCartThy.{u, u, u₁} B (grpEqTheory S))

variable (Fn' arity' argSorts' resSort') in
/-- The translated group axioms in `T`, as equations of `T.toCartTheory`. -/
def grpAxiomEqn (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T)
    (φ : grpEqTheory S) : T.toCartTheory.Eqn :=
  ⟨(grpInl S Fn' arity' argSorts' resSort').translateEquation φ.1, hT φ.1 φ.2⟩

attribute [local instance] catOfSizeHom in
include B in
/-- If `Grp B` is Barr-exact, the models in `B` of the translation `T.toCartTheory` of a theory `T`
over `grpExtLanguage S Fn' …` that contains the translated group axioms form an exact category. -/
theorem barrExact_cartThy_of_grp (h : CategoryTheory.BarrExact (Grp B))
    (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T) :
    BarrExact (Theory.cartThy.{u, u, u₁} B T) := by
  refine @cor_6_9 _ (cartModel B)
    (grpExtLanguage S Fn' arity' argSorts' resSort').toCartSig _ _ (S × GrpFn) Sum.inl
    T.toCartTheory _ _
    (grpAxiomEqn Fn' arity' argSorts' resSort' T hT)
    (fun φ => φ.1.lhs.toPath) (fun φ => φ.1.rhs.toPath)
    (fun φ => pushGrp_toPath φ.1.lhs) (fun φ => pushGrp_toPath φ.1.rhs)
    (toCartTheory_isAlgebraic T)
    (fun _ => (inferInstance : HasFiniteLimits B))
    (fun _ => (inferInstance : HasReflexiveCoequalizers B))
    cartModel_preservesReflexiveCoeqComponentwise.{max u₁ u} ?_
  change BarrExact (Theory.cartThy.{u, u, u₁} B (grpEqTheory S))
  exact barrExact_cartThy_grpEqTheory h

end Core

section Univ

universe vB uB

/-- **The core of Corollary 6.11 for a theory of universal algebra.** Let `B` be a cartesian
category, in any universes, with finite limits and reflexive coequalizers preserved by the tensor
product in each variable. If `Grp B` is Barr-exact, the models in `B` of a theory `T` over
`grpExtLanguage S Fn' …` (sorts and symbols in any universe) that contains the translated group
axioms form an exact category. The proof applies `barrExact_cartThy_of_grp` to `CartSmall B`,
the copy of `B` with objects and hom-sets lifted to `Type (max u₁ uB vB)`, and transports the
models back along `AsSmall.up` (`modelCat_transport`). -/
theorem barrExact_modelCat {B : Type uB} [Category.{vB} B]
    [CartesianMonoidalCategory B] [HasFiniteLimits B] [HasReflexiveCoequalizers B]
    [∀ Z : B, CategoryTheory.PreservesReflexiveCoeq (tensorLeft Z)]
    [∀ Z : B, CategoryTheory.PreservesReflexiveCoeq (tensorRight Z)]
    (h : CategoryTheory.BarrExact (Grp B))
    (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T) :
    BarrExact (T.ModelCat B) := by
  let e := cartSmallEquiv.{max u₁ uB vB} B
  have : HasFiniteLimits (CartSmall.{max u₁ uB vB} B) := hasFiniteLimits_of_equivalence e.symm
  have : HasReflexiveCoequalizers (CartSmall.{max u₁ uB vB} B) := by
    have := (hasReflexiveCoequalizers_iff (C := B)).2 inferInstance
    exact hasReflexiveCoequalizers_iff.1
      (Adjunction.hasColimitsOfShape_of_equivalence e.inverse)
  have : CategoryTheory.PreservesReflexiveCoeq e.inverse := ⟨fun _ _ _ _ _ => inferInstance⟩
  have : CategoryTheory.PreservesReflexiveCoeq e.functor := ⟨fun _ _ _ _ _ => inferInstance⟩
  have : ∀ Z : CartSmall.{max u₁ uB vB} B, CategoryTheory.PreservesReflexiveCoeq (tensorLeft Z) :=
    fun Z => inferInstanceAs (CategoryTheory.PreservesReflexiveCoeq
      (e.inverse ⋙ tensorLeft (e.inverse.obj Z) ⋙ e.functor))
  have : ∀ Z : CartSmall.{max u₁ uB vB} B, CategoryTheory.PreservesReflexiveCoeq (tensorRight Z) :=
    fun Z => inferInstanceAs (CategoryTheory.PreservesReflexiveCoeq
      (e.inverse ⋙ tensorRight (e.inverse.obj Z) ⋙ e.functor))
  have h' : CategoryTheory.BarrExact (Grp (CartSmall.{max u₁ uB vB} B)) :=
    isBarrExact_of_equivalence e.mapGrp.symm
  have hU := barrExact_cartThy_of_grp.{max uB vB, u₁} (B := CartSmall.{max u₁ uB vB} B) h' T hT
  have hM : BarrExact (T.ModelCat (CartSmall.{max u₁ uB vB} B)) :=
    hU.of_equivalence (modelCatEquivCartThy.{max uB vB, max uB vB, u₁} _ T).symm
  obtain ⟨F, G, h₁, h₂, -⟩ :=
    modelCat_transport (D := CartSmall.{max u₁ uB vB} B) e.functor e.inverse rfl rfl T
  exact hM.of_equivalence (equivOfInverse F G h₁ h₂).symm

end Univ

section Cor611

open Loc

/-- **The reduction step of Corollary 6.11, for a theory of universal algebra.** Let `A` be a
symmetric monoidal category with coreflexive equalizers, preserved by the tensor product in each
variable, and reflexive coequalizers, preserved by `Z ⊗ -` (so, by the symmetry, by `- ⊗ Z`).
If `Hopf_A^coc = Grp(Comon_A^coc)` is Barr-exact, then the
models in `Comon_A^coc` of a theory `T` over `grpExtLanguage S Fn' …` that contains the translated
group axioms form a Barr-exact category. -/
theorem modelCat_barrExact_reduction {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S}
    (A : Type u) [Category.{v} A] [MonoidalCategory A]
    [SymmetricCategory A] [HasCoreflexiveEqualizers A] [HasReflexiveCoequalizers A]
    [∀ Z : A, Comonad.PreservesLimitOfIsCoreflexivePair (tensorLeft Z)]
    [∀ Z : A, Comonad.PreservesLimitOfIsCoreflexivePair (tensorRight Z)]
    [∀ Z : A, Monad.PreservesColimitOfIsReflexivePair (tensorLeft Z)]
    [BarrExact (Grp (CategoryTheory.CommComon A))]
    (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T) :
    BarrExact (T.ModelCat (CategoryTheory.CommComon A)) := by
  have := Cor611.cocomm_hasFiniteLimits A
  have := UlmerBialgebras.CommComon.hasReflexiveCoequalizers (V := A)
  have := fun X => (Cor611.cocomm_standing A X).1
  have := fun X => (Cor611.cocomm_standing A X).2
  exact (barrExact_modelCat inferInstance T hT)

end Cor611

end UlmerBialgebras.Paper.UniversalAlgebra
