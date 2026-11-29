module

public import UlmerBialgebras.Proofs.Sec6.UniversalAlgebra.ExactnessPresentable
public import UlmerBialgebras.Proofs.Sec6.CommComonOp
public import UlmerBialgebras.Proofs.Sec3.LaxLimitEquivSMon
public import Foundations.CategoryTheory.Presentable.Opposite
public import UlmerBialgebras.Kan.CatModelLimits

/-!
# Local presentability of the comodels of Corollary 6.11 over `Mod_R^op`

Corollary 6.11 of [forsman2026syntactic]
(`UlmerBialgebras/Proofs/Sec6/UniversalAlgebra/Exactness.lean`) concerns the models `T.ModelCat
(CommComon (ModuleCat R)ᵒᵖ)` of an equational theory `T` over `grpExtLanguage S Fn' …`. Since
`CommComon (ModuleCat R)ᵒᵖ` is the opposite of the category of commutative `R`-algebras, the
opposite `(T.ModelCat (CommComon (ModuleCat R)ᵒᵖ))ᵒᵖ` is the category of `T`-comodels in commutative
`R`-algebras. This file shows that it is locally presentable when the sorts and further function
symbols are `u`-small.

The proof dualizes the presentation of `M^T` by products, an inserter and an equifier (Example
2.3 (2), Proposition 3.15). For a `Σ`-model `M` in `CAT` whose categories `M_c` have locally
presentable opposites and whose functor symbols are interpreted by functors preserving all small
limits, every term support preserves small limits, so its opposite is accessible
(`CategoryTheory.Functor.isAccessible_op`). The opposite of `M^T` is then an equifier of an
inserter of accessible data over powers of the `M_cᵒᵖ`, hence accessible
(`CategoryTheory.Equifier.isAccessibleCategory_op`). It is cocomplete because `M^T` is complete,
its limits being computed in the powers of the `M_c` (as in
`UlmerBialgebras.Model.cat_hasLimitsOfShape_thyObj`). A cocomplete accessible category is
locally presentable. A cartesian category interprets the product and the terminal object of
`Σ_Cart` by right adjoints. Finally `(CommComon (Mod_R)ᵒᵖ)ᵒᵖ` is equivalent to
`CommMon (Mod_R)`, the models of the lax-limit theory of `Σ_SMon` in `Mod_R` (Examples 3.20 (4)),
which is locally presentable by Corollary 5.8.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.isLocallyPresentable_thyObj_op`: the opposite of `M^T`
  is locally presentable for a model `M` in `CAT` with continuous functor symbols over categories
  with locally presentable opposites.
* `UlmerBialgebras.Paper.UniversalAlgebra.isLocallyPresentable_modelCat_op`: the opposite of the
  category of models of an equational theory in a cartesian category `C` with locally
  presentable `Cᵒᵖ` is locally presentable.
* `UlmerBialgebras.Paper.UniversalAlgebra.isLocallyPresentable_commMon_moduleCat`: commutative
  monoids in `Mod_R` form a locally presentable category.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_isLocallyPresentable_moduleCat_op`: the
  comodels of a theory of Corollary 6.11 in commutative `R`-algebras form a locally presentable
  category.
* `UlmerBialgebras.Paper.UniversalAlgebra.modelCat_isLocallyPresentable_moduleCat_both`: both
  categories of Corollary 6.11 are locally presentable.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Example 2.3,
  Proposition 3.15, Examples 3.20 (4), Corollaries 5.8 and 6.11
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC], 2.47, 2.72
  and 2.76
-/

@[expose] public section

universe v w s u u₁

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Cart MSLanguage

/-! ## Term supports preserving limits -/

section Interp

/-- The interpretation `M.interp ρ t` of a term preserves the `J`-limits which the functor
symbols preserve, as soon as every component of the environment `ρ` preserves them. -/
theorem preservesLimitsOfShape_interp {Sg : TwoSig} (M : Model Sg Cat.{v, u}) (J : Type*)
    [Category J] (hB : ∀ B : Sg.Fun, PreservesLimitsOfShape J (M.fn B).toFunctor)
    {V : Type*} {vty : V → Sg.Cat} {X : Cat.{v, u}} (ρ : ∀ x, X ⟶ M.obj (vty x))
    (hρ : ∀ x, PreservesLimitsOfShape J (ρ x).toFunctor) {c : Sg.Cat}
    (t : Trm Sg.toFunSig vty c) :
    PreservesLimitsOfShape J (M.interp ρ t).toFunctor := by
  induction t with
  | var x => exact hρ x
  | app B args ih =>
    have : ∀ i, PreservesLimitsOfShape J (M.interp ρ (args i)).toFunctor := ih
    exact @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _
      (Functor.pi' fun i => (M.interp ρ (args i)).toFunctor) (M.fn B).toFunctor inferInstance
      (hB B)

end Interp

/-! ## Cartesian categories -/

section Cartesian

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- Pairs of morphisms `X ⟶ p 0`, `X ⟶ p 1` are morphisms `X ⟶ p 0 ⊗ p 1`. -/
@[simps]
def tensHomEquiv (X : C) (p : Fin 2 → C) :
    ((Functor.pi' fun _ : Fin 2 => 𝟭 C).obj X ⟶ p) ≃
      (X ⟶ (MonEx.tensFunctor C).obj p) where
  toFun f := lift (f 0) (f 1)
  invFun g i := match i with
    | 0 => g ≫ fst _ _
    | 1 => g ≫ snd _ _
  left_inv f := by
    funext i
    fin_cases i
    exacts [lift_fst _ _, lift_snd _ _]
  right_inv g := hom_ext _ _ (lift_fst _ _) (lift_snd _ _)

/-- The diagonal `C ⥤ C × C` is left adjoint to the product functor `MonEx.tensFunctor C`. -/
def tensAdjunction : Functor.pi' (fun _ : Fin 2 => 𝟭 C) ⊣ MonEx.tensFunctor C :=
  Adjunction.mkOfHomEquiv
    { homEquiv X p := tensHomEquiv C X p
      homEquiv_naturality_left_symm {_ _ _} f g := by
        funext i
        fin_cases i
        exacts [Category.assoc _ _ _, Category.assoc _ _ _]
      homEquiv_naturality_right {_ _ _} f g := (lift_map _ _ _ _).symm }

/-- The functor `C ⥤ C⁰` to the empty product is left adjoint to the terminal object
`MonEx.unitFunctor C`. -/
def unitAdjunction : Functor.pi' (fun i : Fin 0 => i.elim0) ⊣ MonEx.unitFunctor C :=
  Adjunction.mkOfHomEquiv
    { homEquiv X _ :=
        { toFun _ := toUnit X
          invFun _ i := i.elim0
          left_inv _ := funext fun i => i.elim0
          right_inv _ := toUnit_unique _ _ }
      homEquiv_naturality_left_symm _ _ := funext fun i => i.elim0
      homEquiv_naturality_right _ _ := toUnit_unique _ _ }

end Cartesian

/-! ## The opposite of `M^T` -/

section ModelOp

/-- A product of categories with accessible opposites, indexed by a type in `Type s`, has an
accessible opposite. -/
theorem isAccessibleCategory_pi_op {ι : Type s} (C : ι → Type u)
    [∀ i, Category.{max s v} (C i)] [∀ i, IsAccessibleCategory.{max s v} (C i)ᵒᵖ] :
    IsAccessibleCategory.{max s v} (∀ i, C i)ᵒᵖ :=
  have : IsAccessibleCategory.{max s v} (∀ j : ULift.{max s v} ι, (C (Equiv.ulift j))ᵒᵖ) :=
    CategoryTheory.Pi.isAccessibleCategory
  have : IsAccessibleCategory.{max s v} (∀ i, (C i)ᵒᵖ) :=
    (Pi.equivalenceOfEquiv (fun i => (C i)ᵒᵖ) Equiv.ulift).isAccessibleCategory
  (OpTranslate.piOpEquiv C).symm.isAccessibleCategory

attribute [local instance] catOfSizeHom

variable {Sg : TwoSig.{0, 0, 0}} (sg : OneSig.{0, 0, 0, s, s} Sg)
  (M : Model Sg Cat.{max s v, max s v w}) (T : Theory.{0, 0, 0, s, s, s} sg)
  (hB : ∀ B : Sg.Fun, PreservesLimitsOfSize.{max s v, max s v} (M.fn B).toFunctor)
  (hlim : ∀ c : Sg.Cat, HasLimitsOfSize.{max s v, max s v} (M.obj c : Type (max s v w)))

include hB in
/-- The term supports `M(t) : M₀ → M_c` preserve all small limits, when the functor symbols
do. -/
theorem preservesLimitsOfSize_tm {c : Sg.Cat} (t : sg.CTrm c) :
    PreservesLimitsOfSize.{max s v, max s v} (M.tm sg t).toFunctor :=
  ⟨fun {J} _ => preservesLimitsOfShape_interp M J (fun B => (hB B).preservesLimitsOfShape) _
    (fun _ => ⟨fun {K} => Product.π_preservesLimit (M.P0 sg) K _⟩) t⟩

include hB in
/-- The arity and coarity supports `M₀ → ∏_f M_{c_f}` preserve all small limits, when the
functor symbols do. -/
theorem preservesLimitsOfSize_dom_cod :
    PreservesLimitsOfSize.{max s v, max s v} (M.domCell sg).toFunctor ∧
      PreservesLimitsOfSize.{max s v, max s v} (M.codCell sg).toFunctor := by
  have := fun {c : Sg.Cat} (t : sg.CTrm c) => preservesLimitsOfSize_tm sg M hB t
  exact ⟨⟨fun {J} _ => inferInstanceAs (PreservesLimitsOfShape J
      (Functor.pi' (fun f : sg.Fn => (M.tm sg (sg.fndom f)).toFunctor)))⟩,
    ⟨fun {J} _ => inferInstanceAs (PreservesLimitsOfShape J
      (Functor.pi' (fun f : sg.Fn => (M.tm sg (sg.fncod f)).toFunctor)))⟩⟩

include hB hlim in
/-- The equational supports `M^σ → ∏_r M_{c_r}` of `M^T` preserve all small limits, when the
functor symbols do and the `M_c` are complete. -/
theorem preservesLimitsOfSize_eqn (t : ∀ r : T.Eqn, sg.CTrm (T.eqty r)) :
    PreservesLimitsOfSize.{max s v, max s v}
      ((M.Peq sg T).lift fun r => M.sigTm sg (t r)).toFunctor := by
  have := (preservesLimitsOfSize_dom_cod sg M hB).2
  have : HasLimitsOfSize.{max s v, max s v} ((M.P0 sg).pt : Type (max s v w)) :=
    ⟨fun {J} _ => have := fun c => (hlim c).has_limits_of_shape J
      inferInstanceAs (HasLimitsOfShape J
        (∀ i : sg.Srt, (M.obj (sg.sty i) : Type (max s v w))))⟩
  have hsig : ∀ r, PreservesLimitsOfSize.{max s v, max s v} (M.sigTm sg (t r)).toFunctor :=
    fun r => by
      rw [M.sigTm_eq sg (t r)]
      have := preservesLimitsOfSize_tm sg M hB (t r)
      have : PreservesLimitsOfSize.{max s v, max s v} (CategoryTheory.Inserter.proj
          (M.domCell sg).toFunctor (M.codCell sg).toFunctor) := ⟨fun {J} _ => inferInstance⟩
      exact inferInstanceAs (PreservesLimitsOfSize (CategoryTheory.Inserter.proj
        (M.domCell sg).toFunctor (M.codCell sg).toFunctor ⋙ (M.tm sg (t r)).toFunctor))
  exact ⟨fun {J} _ => inferInstanceAs (PreservesLimitsOfShape J
    (Functor.pi' (fun r : T.Eqn => (M.sigTm sg (t r)).toFunctor)))⟩

include hB in
/-- **The opposite of `M^T` is locally presentable** for a `Σ`-model `M` in `CAT` whose categories
`M_c` have locally presentable opposites and whose functor symbols are interpreted by functors
preserving all small limits. `M^T` is the equifier of an inserter over powers of the `M_c`
(Proposition 3.15) whose supports preserve all small limits; so its opposite is an equifier of
an inserter of accessible data, hence accessible, and it is cocomplete since `M^T` is complete. -/
theorem isLocallyPresentable_thyObj_op
    [∀ c : Sg.Cat, IsLocallyPresentable.{max s v} (M.obj c : Type (max s v w))ᵒᵖ] :
    IsLocallyPresentable.{max s v} (M.thyObj sg T : Type (max s v w))ᵒᵖ := by
  have hlim : ∀ c : Sg.Cat, HasLimitsOfSize.{max s v, max s v} (M.obj c : Type (max s v w)) :=
    fun _ => hasLimits_of_hasColimits_op
  -- The powers of the `M_c` have accessible opposites.
  have : IsAccessibleCategory.{max s v} ((M.P0 sg).pt : Type (max s v w))ᵒᵖ :=
    isAccessibleCategory_pi_op fun i : sg.Srt => (M.obj (sg.sty i) : Type (max s v w))
  have : IsAccessibleCategory.{max s v} ((M.Pfn sg).pt : Type (max s v w))ᵒᵖ :=
    isAccessibleCategory_pi_op fun f : sg.Fn => (M.obj (sg.fnty f) : Type (max s v w))
  have : IsAccessibleCategory.{max s v} ((M.Peq sg T).pt : Type (max s v w))ᵒᵖ :=
    isAccessibleCategory_pi_op fun r : T.Eqn => (M.obj (T.eqty r) : Type (max s v w))
  -- The supports are continuous, so their opposites are accessible.
  obtain ⟨hdom, hcod⟩ := preservesLimitsOfSize_dom_cod sg M hB
  have hl := preservesLimitsOfSize_eqn sg M T hB hlim T.dom
  have hr := preservesLimitsOfSize_eqn sg M T hB hlim T.cod
  have := (M.domCell sg).toFunctor.isAccessible_op
  have := (M.codCell sg).toFunctor.isAccessible_op
  have := ((M.Peq sg T).lift fun r => M.sigTm sg (T.dom r)).toFunctor.isAccessible_op
  have := ((M.Peq sg T).lift fun r => M.sigTm sg (T.cod r)).toFunctor.isAccessible_op
  -- The opposites of the inserter `M^σ` and of the equifier `M^T` are accessible.
  have : IsAccessibleCategory.{max s v} (M.sigObj sg : Type (max s v w))ᵒᵖ :=
    CategoryTheory.Inserter.isAccessibleCategory_op _ _
  have : IsAccessibleCategory.{max s v} (M.thyObj sg T : Type (max s v w))ᵒᵖ :=
    CategoryTheory.Equifier.isAccessibleCategory_op (M.lhsCell sg T).toNatTrans
      (M.rhsCell sg T).toNatTrans
  -- `M^T` is complete, its limits being computed in `M₀`; so its opposite is cocomplete.
  have : HasLimitsOfSize.{max s v, max s v} ((M.P0 sg).pt : Type (max s v w)) :=
    ⟨fun {J} _ => have := fun c => (hlim c).has_limits_of_shape J
      inferInstanceAs (HasLimitsOfShape J
        (∀ i : sg.Srt, (M.obj (sg.sty i) : Type (max s v w))))⟩
  have : HasLimitsOfSize.{max s v, max s v} (M.thyObj sg T : Type (max s v w)) :=
    ⟨fun {J} _ =>
      have : HasLimitsOfShape J (M.sigObj sg : Type (max s v w)) := inferInstanceAs
        (HasLimitsOfShape J
          (CategoryTheory.Inserter (M.domCell sg).toFunctor (M.codCell sg).toFunctor))
      have : PreservesLimitsOfShape J
          ((M.Peq sg T).lift fun r => M.sigTm sg (T.cod r)).toFunctor := inferInstance
      UlmerBialgebras.Equif.hasLimitsOfShape (η := (M.lhsCell sg T).toNatTrans)
        (θ := (M.rhsCell sg T).toNatTrans)⟩
  exact IsAccessibleCategory.isLocallyPresentable_of_hasColimits _

end ModelOp

/-! ## Models of an equational theory in a cartesian category -/

section CartOp

attribute [local instance] catOfSizeHom

variable (C : Type (max s v w)) [Category.{max s v} C] [CartesianMonoidalCategory C]
  [IsLocallyPresentable.{max s v} Cᵒᵖ] {L : MSLanguage.{s, s}} (T : L.Theory)

/-- **The opposite of `C^{T'}` is locally presentable** for a cartesian category `C` with locally
presentable opposite and an equational theory `T` over a language in `Type s`: the product and
the terminal object of `C` are right adjoints, hence continuous. -/
theorem isLocallyPresentable_cartThy_op :
    IsLocallyPresentable.{max s v} (T.cartThy.{v, w, s} C)ᵒᵖ :=
  have : ∀ c,
      IsLocallyPresentable.{max s v} ((Cart.cartModel C).obj c : Type (max s v w))ᵒᵖ :=
    fun _ => inferInstanceAs (IsLocallyPresentable.{max s v} Cᵒᵖ)
  isLocallyPresentable_thyObj_op.{v, w, s} L.toCartSig (Cart.cartModel C) T.toCartTheory
    fun B => match B with
      | .tens => (tensAdjunction C).rightAdjoint_preservesLimits
      | .unit => (unitAdjunction C).rightAdjoint_preservesLimits

/-- **The comodels of an equational theory form a locally presentable category**: the opposite of
the category of models of `T` in a cartesian category `C` with locally presentable opposite, for
a language in `Type s`. -/
theorem isLocallyPresentable_modelCat_op :
    IsLocallyPresentable.{max s v} (T.ModelCat C)ᵒᵖ :=
  have := isLocallyPresentable_cartThy_op.{v, w, s} C T
  (modelCatEquivCartThy.{v, w, s} C T).op.symm.isLocallyPresentable

end CartOp

/-! ## Commutative `R`-algebras and the comodels of Corollary 6.11 -/

section ModuleCatOp

open Cardinal

attribute [local instance] fact_isRegular_aleph0

variable (R : Type u) [CommRing R]

/-- The functor symbols of the `Σ_SMon`-model `Mod_R` are finitely accessible in each variable. -/
lemma smon_fn_isCardinalAccessible (B : SigEx.smonSig.Fun) (i : Fin (SigEx.smonSig.arn B))
    (x : ∀ j, ((Loc.smonModel (ModuleCat.{u} R)).obj (SigEx.smonSig.art B j) : Type (u + 1))) :
    (updateFunctor x i ⋙ ((Loc.smonModel (ModuleCat.{u} R)).fn B).toFunctor).IsCardinalAccessible
      ℵ₀ := by
  cases B with
  | tens =>
    fin_cases i
    · have := HopfPresentable.modCat_tensorLeft_isCardinalAccessible R (x 1)
      exact Functor.isCardinalAccessible_of_natIso
        (BraidedCategory.tensorLeftIsoTensorRight (C := ModuleCat.{u} R) (x 1) ≪≫
          (MonEx.updateTensZero x).symm) ℵ₀
    · have := HopfPresentable.modCat_tensorLeft_isCardinalAccessible R (x 0)
      exact Functor.isCardinalAccessible_of_natIso (MonEx.updateTensOne x).symm ℵ₀
  | unit => exact i.elim0

/-- **Commutative monoids in `Mod_R` form a locally presentable category**: they are the models of
the lax-limit theory of `Σ_SMon` in `Mod_R` (Examples 3.20 (4)), an algebraic theory, so
Corollary 5.8 applies. -/
theorem isLocallyPresentable_commMon_moduleCat :
    IsLocallyPresentable.{u} (CommMon (ModuleCat.{u} R)) := by
  have : ∀ c, IsCardinalLocallyPresentable
      ((Loc.smonModel (ModuleCat.{u} R)).obj c : Type (u + 1)) ℵ₀ :=
    fun _ => inferInstanceAs (IsCardinalLocallyPresentable (ModuleCat.{u} R) ℵ₀)
  have := (ModelDatumMonadicity.isCardinalLocallyPresentable_thyObj_univ.{u, u + 1, 0}
    (LaxEx.oneSig SigEx.smonSig) (Loc.smonModel (ModuleCat.{u} R)) ℵ₀
    (LaxEx.theory SigEx.smonSig) (LaxEx.theory_isAlgebraic _)
    (smon_fn_isCardinalAccessible R)).1
  let e : LaxLimit.ThyObj (Loc.smonModel (ModuleCat.{u} R)) ≌ CommMon (ModuleCat.{u} R) :=
    equivOfInverse (LaxLimit.Internal.SMonCase.comparison _)
      (LaxLimit.Internal.SMonCase.inverseFunctor _)
      (LaxLimit.Internal.SMonCase.comparison_comp_inverseFunctor _)
      (LaxLimit.Internal.SMonCase.inverseFunctor_comp_comparison _)
  exact ⟨ℵ₀, inferInstance, e.isCardinalLocallyPresentable ℵ₀⟩

/-- **The opposite of `Comon^coc(Mod_R^op)` is locally presentable**: it is equivalent to the
category of commutative monoids in `Mod_R`, that is of commutative `R`-algebras. -/
theorem isLocallyPresentable_commComon_moduleCat_op_op :
    IsLocallyPresentable.{u} (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ)ᵒᵖ :=
  have := isLocallyPresentable_commMon_moduleCat R
  ((CommComonOp.commMonOpEquiv (ModuleCat.{u} R)).op.trans
    (opOpEquivalence _)).symm.isLocallyPresentable

/-- **The comodels of a theory of Corollary 6.11 in commutative `R`-algebras form a locally
presentable category**: for every commutative ring `R` and every equational theory `T` over
`grpExtLanguage S Fn' …` whose sorts and further function symbols are `u`-small, the opposite of
the category of models of `T` in `Comon^coc(Mod_R^op)` is locally presentable. The language is
shrunk into `Type u` (`MSLanguage.shrinkEquiv`), and `isLocallyPresentable_modelCat_op` applies
to `Comon^coc(Mod_R^op)`, whose opposite is locally presentable. -/
theorem modelCat_isLocallyPresentable_moduleCat_op {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S} [Small.{u} S] [Small.{u} Fn']
    (R : Type u) [CommRing R] (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory) :
    IsLocallyPresentable.{u}
      (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ))ᵒᵖ := by
  have : Small.{u} (grpExtLanguage S Fn' arity' argSorts' resSort').Functions :=
    inferInstanceAs (Small.{u} ((S × GrpFn) ⊕ Fn'))
  have : Small.{u} (grpExtLanguage S Fn' arity' argSorts' resSort').Sorts :=
    inferInstanceAs (Small.{u} S)
  have := isLocallyPresentable_commComon_moduleCat_op_op R
  have := isLocallyPresentable_modelCat_op.{u, u + 1, u}
    (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ) T.shrink
  exact (shrinkEquiv (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ) T).op.isLocallyPresentable

/-- **Both categories of Corollary 6.11 are locally presentable**, for every commutative ring `R`
and every equational theory `T` over `grpExtLanguage S Fn' …` whose sorts and further function
symbols are `u`-small: the opposite of the category of models of `T` in `Comon^coc(Mod_R^op)`
(the comodels of `T` in commutative `R`-algebras), and the category of models of `T` in
`Comon^coc(Mod_R)`. -/
theorem modelCat_isLocallyPresentable_moduleCat_both {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S} [Small.{u} S] [Small.{u} Fn']
    (R : Type u) [CommRing R] (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory) :
    IsLocallyPresentable.{u}
        (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ))ᵒᵖ ∧
      IsLocallyPresentable.{u} (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R))) :=
  ⟨modelCat_isLocallyPresentable_moduleCat_op R T, modelCat_isLocallyPresentable_moduleCat R T⟩

end ModuleCatOp

end UlmerBialgebras.Paper.UniversalAlgebra
