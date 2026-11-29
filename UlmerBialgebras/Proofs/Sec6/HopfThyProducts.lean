module

public import Foundations.CategoryTheory.Grp.GrpLimits
public import Foundations.CategoryTheory.EqToHom
public import Foundations.CategoryTheory.Grp.GrpReflexiveCoeq
public import Foundations.CategoryTheory.Monoidal.CommComonLimitCriteria
public import UlmerBialgebras.Proofs.Sec6.CocommStructure
public import UlmerBialgebras.Proofs.Sec6.SMonHopfModelEquiv

/-!
# Products of cocommutative Hopf monoids as `Σ_SMon`-bialgebras

`M^{T_cocHopf} = ThyObj C (· ≠ .mulComm)` is isomorphic to the category of cocommutative Hopf
monoids of `C` (`SMonHopfModel.cocComparison`), which is equivalent to `Grp (CommComon C)`. This
file makes the equivalence `Ψ C : ThyObj C (· ≠ .mulComm) ≌ Grp (CommComon C)` explicit: its
functor keeps the underlying object, the comultiplication, the counit and the underlying
morphisms, by definition.

## Main results

* `UlmerBialgebras.Paper.SMonHopfModel.cocEquiv`: the isomorphism of categories
  `M^{T_cocHopf} ≅ CocommHopf C`, as an equivalence.
* `UlmerBialgebras.Paper.SMonHopfModel.thyGrpEquiv`, the equivalence `Ψ`:
  `ThyObj C (· ≠ .mulComm) ≌ Grp (CommComon C)`.
* `UlmerBialgebras.Paper.SMonHopfModel.thy_nonempty_isLimit_iff`: a binary fan of `M^{T_cocHopf}`
  is a product if and only if `comul ≫ (p₁ ⊗ p₂)` is an isomorphism.
* `UlmerBialgebras.Paper.SMonHopfModel.thy_nonempty_isTerminal_iff`: an object is terminal if and
  only if its counit is an isomorphism.
* `UlmerBialgebras.Paper.SMonHopfModel.hasFiniteProducts_thyObj`,
  `UlmerBialgebras.Paper.SMonHopfModel.hasFiniteLimits_thyObj`,
  `UlmerBialgebras.Paper.SMonHopfModel.hasReflexiveCoequalizers_thyObj`: finite products, finite
  limits and reflexive coequalizers of `M^{T_cocHopf}`, transported along `Ψ`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Examples 3.19, Lemma 6.10
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.SMonHopfModel

open CategoryTheory Limits MonoidalCategory ComonObj SMonHopfEx
open Loc.SigCalc (ob bs)

variable (C : Type (max u v)) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The isomorphism of categories `M^{T_cocHopf} ≅ CocommHopf C` (`cocComparison`,
`cocInverse`), as an equivalence. -/
noncomputable def cocEquiv : ThyObj.{v, u} C (· ≠ .mulComm) ≌ GrpHopf.CocommHopf C :=
  equivOfInverse (cocComparison.{v, u} C) (cocInverse.{v, u} C)
    (cocComparison_comp_cocInverse.{v, u} C)
    (cocInverse_comp_cocComparison.{v, u} C)

/-- **`M^{T_cocHopf}` is equivalent to the group objects of `CommComon C`**, by an equivalence
whose functor is `cocComparison ⋙ ofCocommHopf`: it keeps the underlying object and morphisms. -/
noncomputable def thyGrpEquiv : ThyObj.{v, u} C (· ≠ .mulComm) ≌ Grp (CommComon C) :=
  (cocEquiv.{v, u} C).trans (GrpHopf.ofCocommHopf (V := C)).asEquivalence

variable {C}

/-- The underlying object of `Ψ.functor.obj t` is that of `t`. -/
lemma thyGrpEquiv_obj_ob (t : ThyObj.{v, u} C (· ≠ .mulComm)) :
    ((thyGrpEquiv.{v, u} C).functor.obj t).X.X = ob t.obj := rfl

/-- The comultiplication of `Ψ.functor.obj t` is that of `t`. -/
lemma thyGrpEquiv_obj_comul (t : ThyObj.{v, u} C (· ≠ .mulComm)) :
    Δ[((thyGrpEquiv.{v, u} C).functor.obj t).X.X] = comul t.obj := rfl

/-- The counit of `Ψ.functor.obj t` is that of `t`. -/
lemma thyGrpEquiv_obj_counit (t : ThyObj.{v, u} C (· ≠ .mulComm)) :
    ε[((thyGrpEquiv.{v, u} C).functor.obj t).X.X] = counit t.obj := rfl

/-- The underlying morphism of `Ψ.functor.map f` is that of `f`. -/
lemma thyGrpEquiv_map_bs {t t' : ThyObj.{v, u} C (· ≠ .mulComm)} (f : t ⟶ t') :
    ((thyGrpEquiv.{v, u} C).functor.map f).hom.hom.hom.hom = bs f.hom := rfl

/-! ## Binary products and terminal objects -/

/-- **A binary fan of `M^{T_cocHopf}` is a product if and only if the comultiplication of its apex,
followed by the two legs, is an isomorphism.** -/
theorem thy_nonempty_isLimit_iff {t₁ t₂ : ThyObj.{v, u} C (· ≠ .mulComm)} (c : BinaryFan t₁ t₂) :
    Nonempty (IsLimit c) ↔ IsIso (comul c.pt.obj ≫ (bs c.fst.hom ⊗ₘ bs c.snd.hom)) := by
  refine Iff.trans ?_ ((CommComon.grp_nonempty_isLimit_iff
    (BinaryFan.mk ((thyGrpEquiv.{v, u} C).functor.map c.fst)
      ((thyGrpEquiv.{v, u} C).functor.map c.snd))).trans Iff.rfl)
  constructor
  · rintro ⟨h⟩
    exact ⟨(isLimitMapConeBinaryFanEquiv (thyGrpEquiv.{v, u} C).functor _ _)
      (isLimitOfPreserves (thyGrpEquiv.{v, u} C).functor (h.ofIsoLimit (isoBinaryFanMk c)))⟩
  · rintro ⟨h⟩
    exact ⟨(isLimitOfReflects (thyGrpEquiv.{v, u} C).functor
      ((isLimitMapConeBinaryFanEquiv _ _ _).symm h)).ofIsoLimit (isoBinaryFanMk c).symm⟩

/-- **An object of `M^{T_cocHopf}` is terminal if and only if its counit is an isomorphism.** -/
theorem thy_nonempty_isTerminal_iff (t : ThyObj.{v, u} C (· ≠ .mulComm)) :
    Nonempty (IsTerminal t) ↔ IsIso (counit t.obj) := by
  refine Iff.trans ?_
    ((CommComon.grp_nonempty_isTerminal_iff ((thyGrpEquiv.{v, u} C).functor.obj t)).trans Iff.rfl)
  exact ⟨fun ⟨h⟩ => ⟨h.isTerminalObj (thyGrpEquiv.{v, u} C).functor⟩,
    fun ⟨h⟩ => ⟨IsTerminal.isTerminalOfObj (thyGrpEquiv.{v, u} C).functor t h⟩⟩

/-! ## Finite limits and reflexive coequalizers -/

variable (C)

/-- `M^{T_cocHopf}` has finite products. -/
instance hasFiniteProducts_thyObj : HasFiniteProducts (ThyObj.{v, u} C (· ≠ .mulComm)) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (thyGrpEquiv.{v, u} C).functor⟩

/-- `M^{T_cocHopf}` has finite limits when `C` has coreflexive equalizers that the tensor product
preserves in each variable. -/
instance hasFiniteLimits_thyObj [HasCoreflexiveEqualizers C]
    [∀ Z : C, Comonad.PreservesLimitOfIsCoreflexivePair (tensorLeft Z)]
    [∀ Z : C, Comonad.PreservesLimitOfIsCoreflexivePair (tensorRight Z)] :
    HasFiniteLimits (ThyObj.{v, u} C (· ≠ .mulComm)) :=
  have := Cor611.cocomm_hasFiniteLimits C
  ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence (thyGrpEquiv.{v, u} C).functor⟩

/-- `M^{T_cocHopf}` has reflexive coequalizers when `C` has reflexive coequalizers that the tensor
product preserves in each variable. -/
instance hasReflexiveCoequalizers_thyObj [HasReflexiveCoequalizers C]
    [∀ Z : C, CategoryTheory.PreservesReflexiveCoeq (tensorLeft Z)] :
    HasReflexiveCoequalizers (ThyObj.{v, u} C (· ≠ .mulComm)) where
  has_coeq {_ _} u v h := by
    have : ∀ A : CategoryTheory.CommComon C,
        CategoryTheory.PreservesReflexiveCoeq (tensorLeft A) :=
      Cor611.cocomm_product_preservesReflexiveCoeq C
    have : ∀ A : CategoryTheory.CommComon C,
        CategoryTheory.PreservesReflexiveCoeq (tensorRight A) := fun A =>
      have := Cor611.cocomm_productRight_preservesWalkingReflexivePair C A
      ⟨fun _ _ u v h => have := h; preservesColimit_parallelPair_of_reflexive _ u v⟩
    have : IsReflexivePair ((thyGrpEquiv.{v, u} C).functor.map u)
        ((thyGrpEquiv.{v, u} C).functor.map v) :=
      isReflexivePair_map _ h
    have : HasColimit (parallelPair ((parallelPair u v ⋙ (thyGrpEquiv.{v, u} C).functor).map .left)
        ((parallelPair u v ⋙ (thyGrpEquiv.{v, u} C).functor).map .right)) :=
      (HasReflexiveCoequalizers.has_coeq ((thyGrpEquiv.{v, u} C).functor.map u)
        ((thyGrpEquiv.{v, u} C).functor.map v) :)
    have : HasColimit (parallelPair u v ⋙ (thyGrpEquiv.{v, u} C).functor) :=
      hasColimit_of_iso (diagramIsoParallelPair _)
    exact Adjunction.hasColimit_of_comp_equivalence _ (thyGrpEquiv.{v, u} C).functor

end UlmerBialgebras.Paper.SMonHopfModel
