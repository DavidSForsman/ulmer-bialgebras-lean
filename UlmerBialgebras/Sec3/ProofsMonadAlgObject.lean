module

public import UlmerBialgebras.Sec3.DefsMonadAlgObject
public import UlmerBialgebras.Sec3.Lemmas.MonadAlgObject

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Remark 3.17: the universal property of `M^T` (proofs)

* `rem_3_17_exists`: the canonical algebra on `M^T` is universal
  (`Model.canonAlg_isUniversal`), so its comparison functors are isomorphisms of categories
  (`Model.algComparison_iso_iff`); they are natural (`Model.algComparison_natural`).
* `rem_3_17_unique`: the strict 2-categorical Yoneda argument, on objects and, by 2-naturality, on
  morphisms.
* `rem_3_17_em`: the `T_Lax`-algebras of the monad over `x` are the pairs `(h', ψ)` satisfying the
  algebra equations (`MndK.eqn_iff_isAlg`), and the paper's (1) and (2) are the universal property
  of `MndK.emAlg` (`Model.Alg.IsUniversalAt`).

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Remark 3.17
-/

universe u v w u₁ u₂ u₃ s₁ s₂ s₃

namespace UlmerBialgebras.Paper

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

variable [HasChosenFinProducts.{u, v, w} Obj]

section General

variable {Sg : TwoSig.{u₁, u₂, u₃}} (M : Model Sg Obj) (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg)
  [HasChosenProductsOfSize.{s₁} Cat.{w, v}] [HasChosenProductsOfSize.{s₂} Cat.{w, v}]
  [HasChosenInserters Cat.{w, v}] (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg)
  [HasChosenProductsOfSize.{s₃} Cat.{w, v}] [HasChosenEquifiers Cat.{w, v}]

/-- Remark 3.17, uniqueness: two objects `E`, `E'` representing the `T`-algebras in `M` via `Φ` and
`Φ'` are isomorphic, by an isomorphism compatible with `Φ` and `Φ'`. -/
theorem rem_3_17_unique {E E' : Obj} {Φ : ∀ x : Obj, Cat.of (x ⟶ E) ⟶ (M.homModel x).thyObj sg T}
    {Φ' : ∀ x : Obj, Cat.of (x ⟶ E') ⟶ (M.homModel x).thyObj sg T}
    (h : IsThyRep M sg T E Φ) (h' : IsThyRep M sg T E' Φ') :
    ∃ (i : E ⟶ E') (j : E' ⟶ E), i ≫ j = 𝟙 E ∧ j ≫ i = 𝟙 E' ∧
      ∀ x : Obj, (postcomp x i).toCatHom ≫ Φ' x = Φ x := by
  have nat : ∀ {D : Obj} {Ψ : ∀ x : Obj, Cat.of (x ⟶ D) ⟶ (M.homModel x).thyObj sg T},
      IsThyRep M sg T D Ψ → ∀ {x y : Obj} (k : x ⟶ y) (g : y ⟶ D),
        (Ψ x).toFunctor.obj (k ≫ g) =
          (M.homThyMap y sg T k).toFunctor.obj ((Ψ y).toFunctor.obj g) :=
    fun hΨ _ _ k g => congr(($(hΨ.2.1 k)).toFunctor.obj g)
  obtain ⟨i, hi⟩ := (h'.1 E).1.2 ((Φ E).toFunctor.obj (𝟙 E))
  obtain ⟨j, hj⟩ := (h.1 E').1.2 ((Φ' E').toFunctor.obj (𝟙 E'))
  have key : ∀ (x : Obj) (k : x ⟶ E), (Φ' x).toFunctor.obj (k ≫ i) = (Φ x).toFunctor.obj k :=
    fun x k => by rw [nat h' k i, hi, ← nat h k (𝟙 E), Category.comp_id]
  have key' : ∀ (x : Obj) (k : x ⟶ E'), (Φ x).toFunctor.obj (k ≫ j) = (Φ' x).toFunctor.obj k :=
    fun x k => by rw [nat h k j, hj, ← nat h' k (𝟙 E'), Category.comp_id]
  refine ⟨i, j, (h.1 E).1.1 ?_, (h'.1 E').1.1 ?_, fun x => ?_⟩
  · rw [key' E i]
    exact hi
  · rw [key E' j]
    exact hj
  -- On morphisms: both sides send `β : k ⇒ k'` to the component of `K(β, M)^T` at `Φ_E(𝟙_E)`.
  have happ : ∀ {k k' : x ⟶ E} (β : k ⟶ k') {y y' : (M.homModel E).thyObj sg T}, y = y' →
      ConjEq ((M.homThyMap₂ E sg T β).toNatTrans.app y)
        ((M.homThyMap₂ E sg T β).toNatTrans.app y') := by
    rintro _ _ β _ _ rfl
    exact ConjEq.of_eq rfl
  have hmap : ∀ {k k' : x ⟶ E} (β : k ⟶ k'),
      ConjEq ((Φ' x).toFunctor.map (β ▷ i)) ((Φ x).toFunctor.map β) := fun {k k'} β =>
    ((h'.2.2 β i).trans (happ β hi)).trans ((h.2.2 β (𝟙 E)).symm.trans
      (map_conjEq (Φ x).toFunctor (conjEq_whiskerRight_id β)))
  refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun k => key x k) fun k k' β => ?_)
  obtain ⟨p, q, e⟩ := hmap β
  exact e

/-- Remark 3.17, existence: the object `M.thyObjOf sg P₀ Pfn I T Peq Q` built from products, an
inserter and an equifier represents the `T`-algebras in `M`, via the comparison functors of its
canonical algebra. -/
theorem rem_3_17_exists (P₀ : Product (fun s : sg.Srt => M.obj (sg.sty s)))
    (Pfn : Product (fun f : sg.Fn => M.obj (sg.fnty f)))
    (I : Inserter (M.domCellOf sg P₀ Pfn) (M.codCellOf sg P₀ Pfn))
    (Peq : Product (fun r : T.Eqn => M.obj (T.eqty r)))
    (Q : Equifier (M.lhsCellOf sg P₀ Pfn I T Peq) (M.rhsCellOf sg P₀ Pfn I T Peq)) :
    IsThyRep M sg T (M.thyObjOf sg P₀ Pfn I T Peq Q)
      (fun x => M.algComparison x sg T (M.canonAlg sg T P₀ Pfn I Peq Q)) :=
  ⟨fun x => (M.algComparison_iso_iff x sg T _).mpr
      (M.canonAlg_isUniversal sg T P₀ Pfn I Peq Q x),
    fun k => M.algComparison_natural _ sg T _ k,
    fun α a => M.algComparison_natural₂ _ sg T _ α a⟩

end General

section MonadAlgebrasStatement

variable [HasChosenProductsOfSize.{0} Cat.{w, v}] [HasChosenInserters Cat.{w, v}]
  [HasChosenEquifiers Cat.{w, v}] {c : Obj} (t : c ⟶ c) (m : t ≫ t ⟶ t) (e : 𝟙 c ⟶ t)

/-- Remark 3.17, algebras of a monad: for an algebra `(u, η)` of the monad `(t, m, e)`, conditions
(1) and (2) hold if and only if `d` represents the `T_Lax`-algebras of the monad via the comparison
functors of `MndK.emAlg t m e u η hη`. -/
theorem rem_3_17_em {d : Obj} (u : d ⟶ c) (η : u ≫ t ⟶ u) (hη : MndK.IsAlg t m e u η) :
    ((∀ {x : Obj} (h' : x ⟶ c) (ψ : h' ≫ t ⟶ h'), MndK.IsAlg t m e h' ψ →
        ∃! h : x ⟶ d, ∃ hh : h ≫ u = h',
          ψ = eqToHom (by rw [← hh, Category.assoc]) ≫ h ◁ η ≫ eqToHom hh) ∧
      ∀ {x : Obj} (h₁ h₂ : x ⟶ d) (β : h₁ ≫ u ⟶ h₂ ≫ u),
        β ▷ t ≫ eqToHom (Category.assoc _ _ _) ≫ h₂ ◁ η =
          eqToHom (Category.assoc _ _ _) ≫ h₁ ◁ η ≫ β →
        ∃! θ : h₁ ⟶ h₂, θ ▷ u = β) ↔
      IsThyRep (MndK.model t m e) MndK.σL MndK.TL d
        (fun x => (MndK.model t m e).algComparison x MndK.σL MndK.TL
          (MndK.emAlg t m e u η hη)) := by
  constructor
  · rintro ⟨hone, htwo⟩
    exact ⟨fun x => ((MndK.model t m e).algComparison_iso_iff x MndK.σL MndK.TL _).mpr
        ⟨(em_one_iff u η hη x).mp fun h' ψ hψ => hone h' ψ hψ,
          (em_two_iff u η hη x).mp fun a b β hβ => htwo a b β hβ⟩,
      fun k => (MndK.model t m e).algComparison_natural _ MndK.σL MndK.TL _ k,
      fun α a => (MndK.model t m e).algComparison_natural₂ _ MndK.σL MndK.TL _ α a⟩
  · rintro ⟨hiso, -, -⟩
    refine ⟨fun {x} h' ψ hψ => ?_, fun {x} a b β hβ => ?_⟩
    · exact (em_one_iff u η hη x).mpr
        (((MndK.model t m e).algComparison_iso_iff x MndK.σL MndK.TL _).mp (hiso x)).1 h' ψ hψ
    · exact (em_two_iff u η hη x).mpr
        (((MndK.model t m e).algComparison_iso_iff x MndK.σL MndK.TL _).mp (hiso x)).2 a b β hβ

end MonadAlgebrasStatement

end UlmerBialgebras.Paper
