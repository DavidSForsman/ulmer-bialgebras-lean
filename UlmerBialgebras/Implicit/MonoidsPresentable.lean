module

public import UlmerBialgebras.Sec5.ProofsViaSec7
public import UlmerBialgebras.Sec7.Proofs
public import UlmerBialgebras.Sec5.Lemmas.ModelDatumMonadicity
public import UlmerBialgebras.Sec5.Lemmas.CatAccessibleMonadicity
public import UlmerBialgebras.Sec5.Lemmas.CatOneDense
public import Foundations.CategoryTheory.Presentable.Complete
public import Foundations.CategoryTheory.Presentable.PIE
public import UlmerBialgebras.Sec3.Examples.MonModelUpdate
public import Foundations.CategoryTheory.Presentable.Equivalence

/-!
# Monoids in a locally presentable monoidal category, by Theorems 5.11 and 7.7

Let `V` be a locally presentable monoidal category whose tensor product preserves colimits in each
variable. The theory of monoids `T_Mon` in `V` (`MonEx.monModel`) gives the bialgebraic datum
`B_{M,T}`, whose `M^T` is the category of monoids in `V` (`ex_3_20_1`). Every hypothesis of
Theorems 5.11 (1) and 7.7 holds (`monDatum_hyps`), so monoids in `V` form an accessible, locally
presentable category, whose forgetful functor to `V` is accessible and monadic, also in `CAT`.

Instances are `V = ModuleCat k` (algebras), `V = Comon (ModuleCat k)` (bialgebras, Ulmer's case),
and the models of a commutative theory under their tensor product
(`UlmerBialgebras/Extras/UniversalAlgebra/HopfRings.lean`).

How the hypotheses are met:
* `c`, `x`, `y` are products in `CAT` of copies of `V`: accessible
  (`product_const_isAccessible`, from `Pi.isAccessibleCategory` along `ULift`), complete and
  cocomplete;
* `f` (`x ⊗ x`, `I`), `f'` and `g` preserve filtered colimits, since `⊗` preserves colimits in
  each variable (`monModel_componentwise`), and so they are accessible
  (`isAccessible_of_preservesSiftedColimits`);
* `g`, `g'` are right adjoints (the theory is algebraic), so they are continuous and preserve the
  joint monicness of limit cones.

## Main results

* `UlmerBialgebras.Paper.MonoidsPresentable.monEquifier_isLocallyPresentable`: monoids in `V` form
  an accessible, locally presentable category, and the forgetful functor to `V` is accessible and
  monadic (Theorem 5.11 (1));
* `UlmerBialgebras.Paper.MonoidsPresentable.monEquifier_isMonadic2`: the forgetful functor is
  monadic in `CAT` (Theorem 7.7, with `A = {1}`).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Examples
  3.20 (1), Theorems 5.11 and 7.7
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits UlmerBialgebras UlmerBialgebras.Paper Cardinal MonEx

attribute [local instance] fact_isRegular_aleph0

namespace UlmerBialgebras.Paper.MonoidsPresentable

variable (V : Type (u + 1)) [Category.{u} V] [MonoidalCategory V] [IsLocallyPresentable.{u} V]
  [∀ X : V, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- The bialgebraic datum `B_{M,T}` of the theory of monoids in `V`. -/
noncomputable abbrev monDatum := modelDatum (monModel V) oneSig monTheory

/-- The object of bialgebras of `monDatum V`: the chosen `M^{T_Mon}`, as an equifier. -/
noncomputable def monEquifier : Equifier (monDatum V).α (monDatum V).β :=
  Paper.Equifier.conj ((monModel V).thyEquif oneSig monTheory)
    ((monModel V).sigCell_eq oneSig monTheory monTheory.dom)
    ((monModel V).sigCell_eq oneSig monTheory monTheory.cod).symm

variable {V}

omit [MonoidalCategory V] [∀ X : V, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{u, u} (tensorRight X)] in
/-- A product in `CAT` of copies of `V`, indexed by a type in `Type`, is accessible. -/
lemma product_const_isAccessible {ι : Type} (P : Product (fun _ : ι => Cat.of V)) :
    IsAccessibleCategory.{u} (P.pt : Type (u + 1)) := by
  have : IsAccessibleCategory.{u} (ULift.{u} ι → V) := CategoryTheory.Pi.isAccessibleCategory
  have : IsAccessibleCategory.{u} (ι → (Cat.of V : Type (u + 1))) :=
    (Pi.equivalenceOfEquiv (fun _ : ι => V) Equiv.ulift).isAccessibleCategory
  exact (Product.toPi P).asEquivalence.symm.isAccessibleCategory

omit [IsLocallyPresentable.{u} V] in
/-- `⊗` and `I` of the `Σ_Mon`-model `V` preserve small colimits componentwise. -/
theorem monModel_componentwise (J : Type u) [SmallCategory J] :
    ∀ B, PreservesColimitsComponentwise (monModel V) J B := by
  intro B
  cases B with
  | tens =>
    intro i x
    refine ⟨?_⟩
    have key : ∀ (i : Fin 2) (x : ∀ _ : Fin 2, V),
        PreservesColimitsOfShape J (updateFunctor x i ⋙ tensFunctor (V)) := by
      intro i x
      fin_cases i
      · exact preservesColimitsOfShape_of_natIso (updateTensZero x).symm
      · exact preservesColimitsOfShape_of_natIso (updateTensOne x).symm
    exact key i x
  | unit => exact fun i _ => i.elim0

/-- A functor that preserves small sifted colimits is accessible (at `ℵ₀`). -/
lemma isAccessible_of_preservesSiftedColimits {C D : Type*} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D)
    (h : ∀ (J : Type u) [SmallCategory J] [IsSifted J], PreservesColimitsOfShape J F) :
    Functor.IsAccessible.{u} F := by
  refine ⟨ℵ₀, fact_isRegular_aleph0, ⟨fun J _ _ => ?_⟩⟩
  have : IsFiltered J := by rwa [← isCardinalFiltered_aleph0_iff]
  have : IsSifted J := IsFiltered.isSifted
  exact h J

omit [∀ X : V, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{u, u} (tensorRight X)] in
variable (V) in
/-- The base `c = ∏_s V` of the datum is cocomplete, complete and locally
presentable. -/
lemma monDatum_base :
    HasColimitsOfSize.{u, u} (((monModel V).P0 oneSig).pt : Type (u + 1)) ∧
      IsLocallyPresentable.{u} ((monDatum V).c : Type (u + 1)) ∧
      HasLimitsOfSize.{u, u} ((monDatum V).c : Type (u + 1)) := by
  have : HasColimitsOfSize.{u, u} V := inferInstance
  have := IsLocallyPresentable.hasLimitsOfSize V
  have hcol : ∀ (J : Type u) [SmallCategory J],
      HasColimitsOfShape J (((monModel V).P0 oneSig).pt : Type (u + 1)) := fun J _ =>
    hasColimitsOfShape_P0 (monModel V) oneSig J
      (fun _ => (inferInstance : HasColimitsOfShape J (V)))
  have : HasColimitsOfSize.{u, u} (((monModel V).P0 oneSig).pt : Type (u + 1)) :=
    ⟨fun J _ => hcol J⟩
  have : IsAccessibleCategory.{u} ((monDatum V).c : Type (u + 1)) := product_const_isAccessible _
  have : HasColimitsOfSize.{u, u} ((monDatum V).c : Type (u + 1)) :=
    inferInstanceAs (HasColimitsOfSize.{u, u} (((monModel V).P0 oneSig).pt : Type (u + 1)))
  have : HasLimitsOfSize.{u, u} (((monModel V).P0 oneSig).pt : Type (u + 1)) := by
    have : HasLimitsOfSize.{u, u}
        ((i : oneSig.Srt) → ((monModel V).obj (oneSig.sty i) : Type (u + 1))) :=
      ⟨fun J _ => by
        have : ∀ i, HasLimitsOfShape J ((monModel V).obj (oneSig.sty i) : Type (u + 1)) :=
          fun _ => (inferInstance : HasLimitsOfShape J (V))
        infer_instance⟩
    have : (Product.toPi ((monModel V).P0 oneSig)).IsEquivalence := inferInstance
    exact Adjunction.has_limits_of_equivalence (Product.toPi ((monModel V).P0 oneSig))
  have hlim : HasLimitsOfSize.{u, u} ((monDatum V).c : Type (u + 1)) :=
    inferInstanceAs (HasLimitsOfSize.{u, u} (((monModel V).P0 oneSig).pt : Type (u + 1)))
  exact ⟨inferInstance, IsAccessibleCategory.isLocallyPresentable_of_hasColimits _, hlim⟩

variable (V) in
/-- **The hypotheses of Theorems 5.11 and 7.7 for monoids in `V`**: `c` is locally presentable and
complete, `x` and `y` are accessible, the four supports are accessible, and `g`, `g'` are right
adjoints. -/
theorem monDatum_hyps :
    IsLocallyPresentable.{u} ((monDatum V).c : Type (u + 1)) ∧
      HasLimitsOfSize.{u, u} ((monDatum V).c : Type (u + 1)) ∧
      IsAccessibleCategory.{u} ((monDatum V).x : Type (u + 1)) ∧
      IsAccessibleCategory.{u} ((monDatum V).y : Type (u + 1)) ∧
      Functor.IsAccessible.{u} (monDatum V).f.toFunctor ∧
      Functor.IsAccessible.{u} (monDatum V).g.toFunctor ∧
      Functor.IsAccessible.{u} (monDatum V).f'.toFunctor ∧
      Functor.IsAccessible.{u} (monDatum V).g'.toFunctor ∧
      (monDatum V).g.toFunctor.IsRightAdjoint ∧ (monDatum V).g'.toFunctor.IsRightAdjoint := by
  obtain ⟨_, hlp, hlim⟩ := monDatum_base V
  have : HasColimitsOfSize.{u, u} V := inferInstance
  -- Initial objects and coproducts in the product of copies of `V`.
  have : ∀ s : oneSig.Srt, HasInitial ((monModel V).obj (oneSig.sty s) : Type (u + 1)) :=
    fun _ => (inferInstance : HasInitial (V))
  have : HasCoproductsOfShape oneSig.Fn (((monModel V).P0 oneSig).pt : Type (u + 1)) :=
    inferInstance
  have : HasCoproductsOfShape monTheory.Eqn
      (((monModel V).P0 oneSig).pt : Type (u + 1)) := inferInstance
  -- The theory of monoids is algebraic, so `g` and `g'` are right adjoints.
  have halg : monTheory.IsAlgebraic := ⟨fun _ => trivial, fun _ => trivial⟩
  have hg := isRightAdjoint_codCell (monModel V) oneSig halg.1
  have : ∀ r : monTheory.Eqn,
      ((monModel V).tm oneSig (monTheory.cod r)).toFunctor.IsRightAdjoint :=
    fun r => isRightAdjoint_tm_of_isVar (monModel V) oneSig _ (halg.2 r)
  have hg' : (((monModel V).Peq oneSig monTheory).lift
      fun r => (monModel V).tm oneSig (monTheory.cod r)).toFunctor.IsRightAdjoint :=
    Product.lift_isRightAdjoint _ _
  -- The supports preserve sifted colimits, hence are accessible.
  have hlift : ∀ (t : monTheory.Eqn → oneSig.CTrm ()),
      Functor.IsAccessible.{u} (((monModel V).Peq oneSig monTheory).lift
        fun r => (monModel V).tm oneSig (t r)).toFunctor := fun t =>
    isAccessible_of_preservesSiftedColimits _ fun J _ _ => ⟨fun {K} => by
      have : ∀ r, PreservesColimit K ((monModel V).tm oneSig (t r)).toFunctor :=
        fun r => (preservesColimitsOfShape_tm (monModel V) oneSig J (monModel_componentwise J)
          (t r)).preservesColimit
      exact Product.lift_preservesColimit _ _ K⟩
  refine ⟨hlp, hlim, product_const_isAccessible _,
    product_const_isAccessible _, ?_, ?_, hlift _, hlift _, hg, hg'⟩
  · exact isAccessible_of_preservesSiftedColimits _
      fun J _ _ => preservesColimitsOfShape_domCell (monModel V) oneSig J (monModel_componentwise J)
  · exact isAccessible_of_preservesSiftedColimits _ fun J _ _ => ⟨fun {K} => by
      have : ∀ f, PreservesColimit K ((monModel V).tm oneSig (oneSig.fncod f)).toFunctor :=
        fun f => (preservesColimitsOfShape_tm (monModel V) oneSig J (monModel_componentwise J)
          _).preservesColimit
      exact Product.lift_preservesColimit ((monModel V).Pfn oneSig) _ K⟩

variable (V) in
/-- **Monoids in `V` by Theorem 5.11 (1)**: the category `M^{T_Mon}` of monoids in `V` is
accessible and locally presentable, and the forgetful functor `u_B` to `V` is accessible and
monadic. -/
theorem monEquifier_isLocallyPresentable :
    (IsAccessibleCategory.{u} ((monEquifier V).pt : Type (u + 1)) ∧
        Functor.IsAccessible.{u} ((monDatum V).uB (monEquifier V)).toFunctor) ∧
      IsLocallyPresentable.{u} ((monEquifier V).pt : Type (u + 1)) ∧
      Nonempty (MonadicRightAdjoint ((monDatum V).uB (monEquifier V)).toFunctor) := by
  obtain ⟨_, -, _, _, _, _, _, _, _, _⟩ := monDatum_hyps V
  obtain ⟨hacc, h1, -⟩ := thm_5_11 (monDatum V) (monEquifier V)
  exact ⟨hacc, h1 ⟨inferInstance, fun _ _ _ _ hc _ _ _ h =>
    (isLimitOfPreserves (monDatum V).g'.toFunctor hc).hom_ext h⟩⟩

variable (V) in
/-- **Monoids in `V` by Theorem 7.7** (monadic clause, in `CAT` with the bi-dense class
`A = {1}`): `u_B : M^{T_Mon} → ∏_s V` is monadic in the strict 2-category `CAT`. -/
theorem monEquifier_isMonadic2 : IsMonadic2 ((monDatum V).uB (monEquifier V)) := by
  obtain ⟨_, hlim, hx, hy, hf, hg, hf', hg', _, _⟩ := monDatum_hyps V
  have hc : IsAccessibleCategory.{u} ((monDatum V).c : Type (u + 1)) := inferInstance
  exact (thm_7_7_monadic (fun X => X = UlmerBialgebras.One.{u, u + 1}) isBiDense_one (monDatum V)
    (monEquifier V)
    ((CatTwo.isAAccessibleMor'_one_iff _).2 ⟨hc, hx, hf⟩)
    ((CatTwo.isAAccessibleMor'_one_iff _).2 ⟨hc, hy, hf'⟩)
    ((CatTwo.isAAccessibleMor'_one_iff _).2 ⟨hc, hx, hg⟩)
    ((CatTwo.isAAccessibleMor'_one_iff _).2 ⟨hc, hy, hg'⟩)).1
    ⟨(CatTwo.isAComplete_one_iff _).2 hlim, CatTwo.hasARightKan_one _⟩
    ⟨(CatTwo.isAContinuous_one_iff _).2 inferInstance, CatTwo.preservesRightKan_one _⟩
    ⟨(CatTwo.isAContinuous_one_iff _).2 inferInstance, CatTwo.preservesRightKan_one _⟩

end UlmerBialgebras.Paper.MonoidsPresentable
