module

public import UlmerBialgebras.Sec5.Lemmas.Sec57General
public import UlmerBialgebras.Sec4.Defs
public import UlmerBialgebras.Sec5.Defs
public import UlmerBialgebras.Sec6.Defs
public import UlmerBialgebras.Sec5.DefsCart
public import UlmerBialgebras.Sec5.DefsKanIns
public import UlmerBialgebras.Sec6.Lemmas.LocModel
public import UlmerBialgebras.Sec4.Kan.SiftedModel
public import Foundations.CategoryTheory.Presentable.PIE
public import UlmerBialgebras.Sec6.Factorization.LiftOFS
public import Foundations.CategoryTheory.Presentable.AdjointFunctorTheorem
public import Foundations.CategoryTheory.Presentable.Complete
public import UlmerBialgebras.Sec6.Lemmas.KernelPairs
public import UlmerBialgebras.Sec6.Lemmas.RegularTransfer
public import Foundations.CategoryTheory.Factorization.ExactCategory
public import UlmerBialgebras.Sec6.Factorization.LPMonoFactorization
public import Foundations.CategoryTheory.Factorization.Malcev
public import Foundations.CategoryTheory.Factorization.RegularMathlib
public import AffineGroupSchemes.CoexactTheorem
public import Foundations.CategoryTheory.Factorization.FunctorOFS
public import UlmerBialgebras.Sec4.Kan.CosiftedModel
public import Foundations.CategoryTheory.Limits.SiftedShapes
public import UlmerBialgebras.Sec6.Lemmas.ModelOFS
public import UlmerBialgebras.Sec5.Lemmas.EquifJointEpi
public import UlmerBialgebras.Sec5.Lemmas.CastHomConservative
public import UlmerBialgebras.Sec5.Lemmas.CoMonadic
public import UlmerBialgebras.Sec5.Lemmas.BialgDatumCo
public import UlmerBialgebras.Sec5.Lemmas.InsKanAbstract
public import UlmerBialgebras.Sec5.Lemmas.InsKanIso
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Monad.Monadicity
public import UlmerBialgebras.Sec5.Monadicity.SplitCreate
public import Foundations.CategoryTheory.Presentable.Equivalence
public import UlmerBialgebras.Sec5.Lemmas.ModelDatumMonadicity
public import UlmerBialgebras.Sec5.Lemmas.ChainCofinality
public import UlmerBialgebras.Sec7.Density.CellCompatDense
public import UlmerBialgebras.Sec7.Density.RetractDense
public import UlmerBialgebras.Sec5.Lemmas.BiDense
public import UlmerBialgebras.Sec7.Lemmas.InserterKanExtension
public import UlmerBialgebras.Sec6.Lemmas.SubSigExact
public import UlmerBialgebras.Sec4.Kan.ColimKanCreates
public import UlmerBialgebras.Sec5.Lemmas.Cor5_9Steps

/-!
# Section 5: monadicity and accessibility (proofs)

Proofs of the numbered results of Section 5. Theorem 5.7 (`UlmerBialgebras.Paper.thm_5_7`)
is assembled in `UlmerBialgebras.Sec5.ProofsViaSec7` from the relative inserter/equifier proof of
Theorem 5.5 and Lemma 5.6. Theorem 5.11 (`UlmerBialgebras.Paper.thm_5_11`) uses the sharpened
Theorem 7.7.

Definition 5.1 (monadicity in a 2-category) is `UlmerBialgebras.Paper.IsMonadic2` in
`UlmerBialgebras/Sec5/Defs.lean`.

## Main results

* `UlmerBialgebras.Paper.lem_5_2`: Lemma 5.2, a characterization of monadic 1-cells.
* `UlmerBialgebras.Paper.cor_5_3`: Corollary 5.3, for `u = v g` with `g` a right adjoint, every
  `v_x` conservative and every `u_x` creating coequalizers of `u_x`-split pairs, `g` is monadic.
* `UlmerBialgebras.Paper.thm_5_5_1`: Theorem 5.5 (1), if `G` has an `F`-relative left adjoint, `C`
  has chain colimits up to `κ` and finite coproducts, and `F` preserves colimits of `κ`-chains, then
  `Ins(F, G) → C` is monadic.
* `UlmerBialgebras.Paper.thm_5_5_2`: Theorem 5.5 (2), the corresponding monadicity of
  `Eq(α, β) → C`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Sections 5, 6
  and 7
* [F. Ulmer, *Properties of dense and relative adjoint functors*][ulmerPropertiesDenseRelative1968]
* [J. Adámek, *Free algebras and automata realizations in the language of categories*][Adamek1974]
* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC], Corollary 2.47,
  2.72 Theorem, 2.76 Lemma
* [M. Makkai, R. Paré, *Accessible categories: The foundations of categorical model
  theory*][MakkaiPare1989AccessibleCategories]
* [S. Mac Lane, *Categories for the Working Mathematician*][MacLane1998]
* [E. Riehl, *Categorical homotopy theory*][Riehl2014CategoricalHomotopyTheory], Lemma 11.2.3
* [F. E. J. Linton, *Coequalizers in categories of algebras*][Linton1969]
* [T. Wißmann, *Minimality notions via factorization systems and examples*][Wissmann2022Minimality]
* [R. Houston, *Linear Logic without Units*][houstonLinearLogicUnits2013], Proposition 2.35
* [P. Hofstra, M. Karvonen, *Inner autoequivalences in general and those of monoidal categories in
  particular*][hofstraInnerAutoequivalencesGeneral2024], Definition 6.2
* [R. Street, *Fibrations in bicategories*][Street1980FibrationsBicategories], (1.9)
-/

@[expose] public section

universe u v w u' v' w₀ w₁ u₁ v₁ u₂ v₂ s₁ s₂ s₃ t₁ t₂ t₃

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-! ## Section 5: free algebras, monadicity, local presentability -/

section ChainColimits

end ChainColimits

section Sec51

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- **Lemma 5.2** ([forsman2026syntactic]): a 1-cell `g : d ⟶ c` is monadic if and only if it is a
right adjoint and each `g_x : K(x, d) → K(x, c)` creates the coequalizers of `g_x`-split pairs. -/
theorem lem_5_2 {c d : Obj} (g : d ⟶ c) :
    IsMonadic2 g ↔ (∃ f : c ⟶ d, Nonempty (Bicategory.Adjunction f g)) ∧
      ∀ (x : Obj) ⦃A B : x ⟶ d⦄ (h₁ h₂ : A ⟶ B), (postcomp x g).IsSplitPair h₁ h₂ →
        Nonempty (CreatesColimit (parallelPair h₁ h₂) (postcomp x g)) := by
  constructor
  · rintro ⟨f, A, heq⟩
    refine ⟨⟨f, ⟨A⟩⟩, fun x _ _ h₁ h₂ hsp => ?_⟩
    let : MonadicRightAdjoint (postcomp x g) := ⟨postcomp x f, A.postcompAdj x, heq x⟩
    exact ⟨Monad.createsGSplitCoequalizersOfMonadic (postcomp x g) h₁ h₂⟩
  · rintro ⟨⟨f, ⟨A⟩⟩, hcr⟩
    refine ⟨f, A, fun x => ?_⟩
    let : Monad.CreatesColimitOfIsSplitPair (postcomp x g) :=
      ⟨fun h₁ h₂ hsp => (hcr x h₁ h₂ hsp).some⟩
    exact (Monad.monadicOfCreatesGSplitCoequalizers (A.postcompAdj x)).eqv

/-- **Corollary 5.3** ([forsman2026syntactic]): for a commutative triangle `u = v g` with `g` a
right adjoint, every `v_x` conservative and every `u_x` creating the coequalizers of `u_x`-split
pairs, the 1-cell `g` is monadic. -/
theorem cor_5_3 {a b c : Obj} (g : a ⟶ b) (u : a ⟶ c) (v : b ⟶ c) (htri : g ≫ v = u)
    (hg : ∃ f : b ⟶ a, Nonempty (Bicategory.Adjunction f g))
    (hv : ∀ x : Obj, (postcomp x v).ReflectsIsomorphisms)
    (hu : ∀ (x : Obj) ⦃A B : x ⟶ a⦄ (h₁ h₂ : A ⟶ B), (postcomp x u).IsSplitPair h₁ h₂ →
      Nonempty (CreatesColimit (parallelPair h₁ h₂) (postcomp x u))) :
    IsMonadic2 g := by
  -- By Lemma 5.2 it suffices that `g_x` creates the coequalizers of `g_x`-split pairs. Such a pair
  -- is `u_x`-split, so `u_x = g_x ⋙ v_x` creates its coequalizer; `v_x` preserves the split
  -- coequalizer and reflects isomorphisms, so `g_x` creates it too.
  refine (lem_5_2 g).2 ⟨hg, fun x A B h₁ h₂ hsp => ?_⟩
  subst htri
  have := hv x
  obtain ⟨Z, π, ⟨q⟩⟩ := hsp.splittable
  have hspV : (postcomp x g ⋙ postcomp x v).IsSplitPair h₁ h₂ := ⟨⟨_, _, ⟨q.map (postcomp x v)⟩⟩⟩
  obtain ⟨hcrU⟩ := hu x h₁ h₂ (isSplitPair_of_iso (postcompCompAssocIso x g v) hspV)
  have := hcrU
  have : CreatesColimit (parallelPair h₁ h₂) (postcomp x g ⋙ postcomp x v) :=
    createsColimitOfNatIso (postcompCompAssocIso x g v)
  have hq := q.isCoequalizer
  have hqV : IsColimit ((postcomp x v).mapCocone (Cofork.ofπ π q.condition)) :=
    (isColimitMapCoconeCoforkEquiv (postcomp x v) q.condition).symm
        (q.map (postcomp x v)).isCoequalizer
  have : HasColimit (parallelPair ((postcomp x g).map h₁) ((postcomp x g).map h₂)) :=
    ⟨⟨⟨_, hq⟩⟩⟩
  have : PreservesColimit (parallelPair ((postcomp x g).map h₁) ((postcomp x g).map h₂))
      (postcomp x v) := preservesColimit_of_preserves_colimit_cocone hq hqV
  have : HasColimit (parallelPair ((parallelPair h₁ h₂ ⋙ postcomp x g).map
      WalkingParallelPairHom.left) ((parallelPair h₁ h₂ ⋙ postcomp x g).map
        WalkingParallelPairHom.right)) :=
    (inferInstance : HasColimit (parallelPair ((postcomp x g).map h₁) ((postcomp x g).map h₂)))
  have : PreservesColimit (parallelPair ((parallelPair h₁ h₂ ⋙ postcomp x g).map
      WalkingParallelPairHom.left) ((parallelPair h₁ h₂ ⋙ postcomp x g).map
        WalkingParallelPairHom.right)) (postcomp x v) :=
    (inferInstance : PreservesColimit (parallelPair ((postcomp x g).map h₁)
      ((postcomp x g).map h₂)) (postcomp x v))
  have : HasColimit (parallelPair h₁ h₂ ⋙ postcomp x g) :=
    hasColimit_of_iso (diagramIsoParallelPair (parallelPair h₁ h₂ ⋙ postcomp x g))
  have : PreservesColimit (parallelPair h₁ h₂ ⋙ postcomp x g) (postcomp x v) :=
    preservesColimit_of_iso_diagram _
        (diagramIsoParallelPair (parallelPair h₁ h₂ ⋙ postcomp x g)).symm
  exact ⟨createsColimitOfCompConservative (postcomp x g) (postcomp x v) _⟩

section Strict

variable [Bicategory.Strict Obj]

/-- The monadic half of Corollary 5.3 for bialgebraic data. -/
private theorem bialg_monadic_of_rightAdjoint (B B' : BialgDatum (Obj := Obj)) (hc : B'.c = B.c)
    (E : Equifier B.α B.β) (E' : Equifier B'.α B'.β) (g : E.pt ⟶ E'.pt)
    (htri : g ≫ (B'.uB E' ≫ eqToHom hc) = B.uB E)
    (hg : ∃ f : E'.pt ⟶ E.pt, Nonempty (Bicategory.Adjunction f g)) : IsMonadic2 g := by
  have hv : ∀ x : Obj, (postcomp x (B'.uB E' ≫ eqToHom hc)).ReflectsIsomorphisms := fun x => by
    have := postcomp_eqToHom_reflectsIsomorphisms hc x
    rw [postcomp_comp₁]
    infer_instance
  exact cor_5_3 g (B.uB E) _ htri hg hv
    (fun x _ _ h₁ h₂ hsp => B.uB_createsColimit_of_isSplitPair E x h₁ h₂ hsp)

end Strict

/-- **Corollary 5.3** ([forsman2026syntactic]), bialgebraic data: for bialgebraic data `B`, `B'`
over the same object `c`, a 1-cell `g : Bialg(B) → Bialg(B')` with `u_{B'} g = u_B` is monadic if it
is a right adjoint and comonadic if it is a left adjoint. The comonadic half is the dual of the
monadic half, via `K^co`. -/
theorem cor_5_3_bialg [Bicategory.Strict Obj] (B B' : BialgDatum (Obj := Obj)) (hc : B'.c = B.c)
    (E : Equifier B.α B.β) (E' : Equifier B'.α B'.β) (g : E.pt ⟶ E'.pt)
    (htri : g ≫ (B'.uB E' ≫ eqToHom hc) = B.uB E) :
    ((∃ f : E'.pt ⟶ E.pt, Nonempty (Bicategory.Adjunction f g)) → IsMonadic2 g) ∧
      ((∃ h : E'.pt ⟶ E.pt, Nonempty (Bicategory.Adjunction g h)) → IsComonadic2 g) := by
  refine ⟨bialg_monadic_of_rightAdjoint B B' hc E E' g htri, fun hg => ?_⟩
  refine (isComonadic2_iff_monadic_co g).2 ?_
  refine bialg_monadic_of_rightAdjoint (Obj := Co Obj) B.co B'.co (congrArg Co.op hc)
    (Equifier.co (Obj := Obj) E) (Equifier.co (Obj := Obj) E')
    (Co.hom (Obj := Obj) g) ?_ ?_
  · have h : Co.hom g ≫ (Co.hom (B'.uB E') ≫ Co.hom (eqToHom hc)) = Co.hom (B.uB E) := htri
    rw [← eqToHom_co hc] at h
    rw [BialgDatum.uB_co, BialgDatum.uB_co]
    exact h
  · obtain ⟨h, ⟨A⟩⟩ := hg
    exact ⟨Co.hom (Obj := Obj) h, ⟨Co.adj (Obj := Obj) A⟩⟩

end Sec51

section Thm55

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **Theorem 5.5 (1)** ([forsman2026syntactic]): if `G` has an `F`-relative left adjoint, `C` is
`κ_≤`-cocomplete with finite coproducts and `F` preserves colimits of `κ`-chains, then
`Ins(F, G) → C` is monadic. -/
theorem thm_5_5_1 (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ) (F G : C ⥤ D) (L : C ⥤ C)
    (ra : RelLeftAdjoint F G L) (hC : HasChainColimitsUpTo κ C) [HasFiniteCoproducts C]
    (hF : PreservesColimitsOfShape κ.ord.ToType F) :
    Nonempty (MonadicRightAdjoint (CategoryTheory.Inserter.proj F G)) :=
  ⟨Ins.monadicRightAdjointForget hκ ra (hasChainColimitsLE_of_upTo hC) hF⟩

/-- **Theorem 5.5 (2)** ([forsman2026syntactic]): if `G` has an `F`-relative left adjoint, `C` is
`κ_≤`-cocomplete with coequalizers and `F` preserves the joint epicness of colimiting cocones of
`κ`-chains, then `Eq(α, β) → C` is monadic. -/
theorem thm_5_5_2 (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ) (F G : C ⥤ D) (L : C ⥤ C)
    (ra : RelLeftAdjoint F G L) (α β : F ⟶ G) (hC : HasChainColimitsUpTo κ C)
    [HasCoequalizers C] (hF : PreservesJointEpiOfShape κ.ord.ToType F) :
    Nonempty (MonadicRightAdjoint (CategoryTheory.Equifier.proj α β)) :=
  ⟨Equif.monadicRightAdjointForgetOfJointEpi hκ ra α β (hasChainColimitsLE_of_upTo hC) hF⟩

end Thm55

section Lem56

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- **Lemma 5.6** ([forsman2026syntactic]) ("in particular" clause): for `f : c ⟶ c`, if `K(X, c)`
has pushouts and `κ_≤`-colimits, `K(X, f)` preserves colimits of `κ`-chains and the left Kan
extensions of `u d` and `f u d` along `k` exist, then `u_* : LE(d, k) → LE(ud, k)` has a left
adjoint and `d` has a left Kan extension along `k`.

The proof is `UlmerBialgebras.Paper.AbsKan.isRightAdjoint_push_and_exists_initial_leftExt`, in
`UlmerBialgebras/Sec5/Lemmas/InsKanAbstract.lean`. -/
theorem lem_5_6 {c : Obj} (f : c ⟶ c) (Ins : Inserter f (𝟙 c)) {I X : Obj} (k : I ⟶ X)
    (d : I ⟶ Ins.pt) (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    [HasPushouts (X ⟶ c)] (hch : HasChainColimitsUpTo κ (X ⟶ c))
    (hf : PreservesColimitsOfShape κ.ord.ToType (postcomp X f))
    (h1 : ∃ L : LeftExt k (d ≫ Ins.u), Nonempty (IsInitial L))
    (h2 : ∃ L : LeftExt k ((d ≫ Ins.u) ≫ f), Nonempty (IsInitial L)) :
    (Bicategory.LeftExtension.whiskering (f := k) (g := d) Ins.u).IsRightAdjoint ∧
      ∃ L : LeftExt k d, Nonempty (IsInitial L) :=
  AbsKan.isRightAdjoint_push_and_exists_initial_leftExt f Ins k d κ hκ hch hf h1 h2

/-- **Lemma 5.6** ([forsman2026syntactic]) (isomorphism and preservation): for `f : c ⟶ c`, if
`K(X, c)` has pushouts and `e₁ = (l₁, η₁)`, `e₂ = (l₂, η₂)` are left Kan extensions of `u d` and
`f u d` along `k`, let `H = (l₁, η₁) +_{l₂} f_*(-) : LE(ud, k) → LE(ud, k)` be the pushout
endofunctor (`LeftExt.pushoutStep`, with `φ d = Ins.phiAtId d`). There is an isomorphism of
categories `LE(d, k) ≅ Ins(H, id)` over `LE(ud, k)`, where `Ins(H, id)` is the category of
`H`-algebras, and `H` preserves those connected colimits that exist in `K(X, c)` and are preserved
by `f_X = K(X, f)`.

The proof is `UlmerBialgebras.Paper.AbsKan.exists_leftExt_iso_algebra_pushoutStep`, in
`UlmerBialgebras/Sec5/Lemmas/InsKanIso.lean`. -/
theorem lem_5_6_iso {c : Obj} (f : c ⟶ c) (Ins : Inserter f (𝟙 c)) {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ Ins.pt) [HasPushouts (X ⟶ c)]
    (e₁ : LeftExt k (d ≫ Ins.u)) (he₁ : IsInitial e₁)
    (e₂ : LeftExt k ((d ≫ Ins.u) ≫ f)) (he₂ : IsInitial e₂) :
    (∃ F : LeftExt k d ⥤ Endofunctor.Algebra (LeftExt.pushoutStep k (Ins.phiAtId d) e₁ he₂),
      Function.Bijective F.obj ∧ F.Full ∧ F.Faithful ∧
        F ⋙ Endofunctor.Algebra.forget _ =
          Bicategory.LeftExtension.whiskering (f := k) (g := d) Ins.u) ∧
    ∀ {J : Type u'} [Category.{v'} J] [IsConnected J] (W : J ⥤ LeftExt k (d ≫ Ins.u)),
      HasColimit (W ⋙ LeftExt.forget k (d ≫ Ins.u)) →
        PreservesColimit (W ⋙ LeftExt.forget k (d ≫ Ins.u)) (postcomp X f) →
          PreservesColimit W (LeftExt.pushoutStep k (Ins.phiAtId d) e₁ he₂) :=
  AbsKan.exists_leftExt_iso_algebra_pushoutStep f Ins k d e₁ he₁ e₂ he₂

end Lem56

section Cor58

/-- **Corollary 5.8** ([forsman2026syntactic]): for an algebraic theory with at most `λ` symbols,
over a categorical model whose categories have colimits of size at most `max lam κ` and whose
functor symbols preserve `κ`-chain colimits componentwise, `U : M^T → M₀` is monadic, `M^T` has
colimits of size at most `max lam κ`, and `M^T` has the left Kan extensions detected by `U` via the
function arity supports.

The proof is `UlmerBialgebras.Paper.ModelDatumMonadicity.hasLeftKanExtension_of_thyForget`, in
`UlmerBialgebras/Sec5/Lemmas/ModelDatumMonadicity.lean`. -/
theorem cor_5_8 (κ lam : Cardinal.{v}) (hκ : Cardinal.aleph0 ≤ κ) (hlam : Cardinal.aleph0 ≤ lam)
    {Sg : TwoSig.{t₁, t₂, t₃}} (sg : OneSig.{t₁, t₂, t₃, s₁, s₂} Sg)
    [HasChosenProductsOfSize.{s₁} Cat.{v, u}] [HasChosenProductsOfSize.{s₂} Cat.{v, u}]
    (T : Theory.{t₁, t₂, t₃, s₁, s₂, s₃} sg) [HasChosenProductsOfSize.{s₃} Cat.{v, u}]
    (M : Model Sg Cat.{v, u}) [HasChosenInserters Cat.{v, u}] [HasChosenEquifiers Cat.{v, u}]
    (hsize : Cardinal.lift.{v} (Cardinal.mk Sg.Cat) ≤ Cardinal.lift.{t₁} lam ∧
      Cardinal.lift.{v} (Cardinal.mk Sg.Fun) ≤ Cardinal.lift.{t₂} lam ∧
      Cardinal.lift.{v} (Cardinal.mk Sg.Tr) ≤ Cardinal.lift.{t₃} lam ∧
      Cardinal.lift.{v} (Cardinal.mk sg.Srt) ≤ Cardinal.lift.{s₁} lam ∧
      Cardinal.lift.{v} (Cardinal.mk sg.Fn) ≤ Cardinal.lift.{s₂} lam)
    (halg : T.IsAlgebraic)
    (hcol : ∀ c : Sg.Cat, HasColimitsOfSizeLE (max lam κ) (M.obj c : Type u))
    (hB : ∀ B : Sg.Fun, PreservesColimitsComponentwise M κ.ord.ToType B) :
    Nonempty (MonadicRightAdjoint
        (M.thyForget sg T).toFunctor) ∧
      HasColimitsOfSizeLE (max lam κ) (M.thyObj sg T : Type u) ∧
      ∀ {I : Type u₁} {Kc : Type u₂} [Category.{v₁} I] [Category.{v₂} Kc]
        (d : I ⥤ (M.thyObj sg T : Type u))
        (k : I ⥤ Kc), k.HasLeftKanExtension (d ⋙ (M.thyForget sg T).toFunctor) →
          (∀ f : sg.Fn, k.HasLeftKanExtension
            ((d ⋙ (M.thyForget sg T).toFunctor) ⋙
              (M.funArity sg f).toFunctor)) →
            k.HasLeftKanExtension d :=
  ModelDatumMonadicity.hasLeftKanExtension_of_thyForget κ lam hκ hlam sg T M hsize halg hcol hB

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

/-- **Corollary 5.9, small shapes** ([forsman2026syntactic]): under the hypotheses of
`cartThy_monadic`, `U` creates the colimits of any countable sifted shape that is small with
respect to `C`.

The proof is `UlmerBialgebras.nonempty_createsColimitsOfShape_of_strictlyCreatesLeftKan`, in
`UlmerBialgebras/Sec4/Kan/ColimKanCreates.lean`. -/
theorem cor_5_9_small {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] (hcol : HasColimitsOfSizeLE Cardinal.aleph0.{v} C)
    (sg : OneSig.{0, 0, 0, s₁, s₂} Cart.sigCart) [HasChosenProductsOfSize.{s₁} Cat.{v, u}]
    [HasChosenProductsOfSize.{s₂} Cat.{v, u}] (T : Theory.{0, 0, 0, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃} Cat.{v, u}] [HasChosenInserters Cat.{v, u}]
    [HasChosenEquifiers Cat.{v, u}]
    (hsingle : Cardinal.mk sg.Srt = 1)
    (hsize : Cardinal.mk sg.Fn ≤ Cardinal.aleph0)
    (halg : T.IsAlgebraic) (J : Type w) [Category.{w₁} J] [Small.{u} J] [LocallySmall.{v} J]
    [IsSifted J] (hJ : Cardinal.mk J ≤ Cardinal.aleph0) :
    Nonempty (CreatesColimitsOfShape J ((Cart.cartModel C).thyForget sg T).toFunctor) :=
  nonempty_createsColimitsOfShape_of_strictlyCreatesLeftKan _ J fun J' _ e σ d =>
    have : IsSifted (Cat.of J' : Type u) := IsSifted.isSifted_of_equiv e.symm
    have : Countable J := Cardinal.mk_le_aleph0_iff.mp hJ
    have : Countable J' := Countable.of_equiv J σ
    (cartThy_monadic hcol sg T hsingle hsize halg).2.2 (Cat.of J')
      (Cardinal.mk_le_aleph0 (α := J')) d

end Cor58

section AAFT

/-- **Theorem 5.10 (1)** ([forsman2026syntactic]) (accessible adjoint functor theorem): a colimit
preserving functor out of a locally presentable category into a locally small category is a left
adjoint.

The proof is `CategoryTheory.Functor.isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable`, in
`Foundations/CategoryTheory/Presentable/AdjointFunctorTheorem.lean`. -/
theorem thm_5_10_1 {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [LocallySmall.{w} D] (F : C ⥤ D)
    [PreservesColimitsOfSize.{w, w} F] : F.IsLeftAdjoint :=
  F.isLeftAdjoint_of_preservesColimits_of_isLocallyPresentable

/-- **Theorem 5.10 (2)** ([forsman2026syntactic]): a continuous accessible functor from a locally
presentable category to an accessible category is a right adjoint. -/
theorem thm_5_10_2 {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsLocallyPresentable.{w} C] [IsAccessibleCategory.{w} D] (F : C ⥤ D)
    [PreservesLimitsOfSize.{w, w} F] [Functor.IsAccessible.{w} F] : F.IsRightAdjoint := by
  have := IsLocallyPresentable.hasLimitsOfSize C
  exact Functor.isRightAdjoint_of_isAccessible_of_preservesLimits F

/-- An accessible limit-preserving functor from a locally presentable category has a left
adjoint preserving presentability at the accessibility rank of `F`. -/
theorem thm_5_10_2_cardinal {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (κ κ' κ'' : Cardinal.{w}) [Fact κ.IsRegular] [Fact κ'.IsRegular] [Fact κ''.IsRegular]
    [IsCardinalLocallyPresentable C κ] [IsCardinalAccessibleCategory D κ'] (F : C ⥤ D)
    [PreservesLimitsOfSize.{w, w} F] [F.IsCardinalAccessible κ''] :
    ∃ (G : D ⥤ C) (_ : G ⊣ F), G.PreservesCardinalPresentable κ'' := by
  have : IsLocallyPresentable.{w} C := ⟨κ, inferInstance, inferInstance⟩
  have : IsAccessibleCategory.{w} D := ⟨κ', inferInstance, inferInstance⟩
  have : Functor.IsAccessible.{w} F := Functor.isAccessible_of_isCardinalAccessible F κ''
  have : F.IsRightAdjoint := thm_5_10_2 F
  refine ⟨Functor.leftAdjoint F, Adjunction.ofIsRightAdjoint F, ⟨?_⟩⟩
  intro X hX
  have : IsCardinalPresentable X κ'' := hX
  exact (Adjunction.ofIsRightAdjoint F).isCardinalPresentable_leftAdjoint_obj κ'' X

end AAFT

end UlmerBialgebras.Paper
