module

public import UlmerBialgebras.Sec3.DefsMonadAlgObject

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Remark 3.17: lemmas for the proofs

The lemmas behind `rem_3_17_em` (`UlmerBialgebras/Sec3/ProofsMonadAlgObject.lean`): conjugation
of 2-cells along unitors, and the Eilenberg–Moore algebras of a monad in a strict 2-category, with
their universal property (`MndK.emAlg`, `emHom`, `em_one_iff`, `em_two_iff`).

## Main results

* `UlmerBialgebras.Paper.conjEq_whiskerRight_id`, `UlmerBialgebras.Paper.map_conjEq`
* `UlmerBialgebras.Paper.em_one_iff`, `UlmerBialgebras.Paper.em_comm_iff`,
  `UlmerBialgebras.Paper.em_two_iff`: the one- and two-dimensional universal property of the
  Eilenberg–Moore algebra.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Remark 3.17
-/

universe u v w u₁ u₂ u₃ s₁ s₂ s₃

namespace UlmerBialgebras.Paper

open CategoryTheory

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

/-- In a strict bicategory, `β ▷ 𝟙` is `β` up to the unitor identifications. -/
lemma conjEq_whiskerRight_id {a b : Obj} {f g : a ⟶ b} (β : f ⟶ g) : ConjEq (β ▷ 𝟙 b) β :=
  ⟨Category.comp_id f, (Category.comp_id g).symm, by
    rw [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso]
    simp⟩

/-- Functors preserve `ConjEq`. -/
lemma map_conjEq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y X' Y' : C}
    {u : X ⟶ Y} {v : X' ⟶ Y'} (h : ConjEq u v) : ConjEq (F.map u) (F.map v) := by
  obtain ⟨p, q, rfl⟩ := h
  subst p q
  exact ConjEq.of_eq (by simp)


variable [HasChosenFinProducts.{u, v, w} Obj]

section MonadAlgebras

open MndK SigEx

variable {c : Obj} {t : c ⟶ c} {m : t ≫ t ⟶ t} {e : 𝟙 c ⟶ t}

/-- Two `T_Lax`-algebras over `x` are equal if their carriers are equal and their algebra 2-cells
`psiAlg` are `ConjEq`. -/
lemma em_alg_ext {x : Obj} {B B' : (model t m e).Alg σL TL x} (he : B.env () = B'.env ())
    (hψ : ConjEq (psiAlg B.env B.cell) (psiAlg B'.env B'.cell)) : B = B' := by
  have he' : B.env = B'.env := funext fun s => by cases s; exact he
  refine Model.Alg.ext' he' fun f => ?_
  cases f
  exact (psi_conjEq B.env B.cell).trans (hψ.trans (psi_conjEq B'.env B'.cell).symm)

/-- The algebra 2-cell of `emAlg t m e u η hη` is `ConjEq` to `η`. -/
lemma psiAlg_emAlg {d : Obj} (u : d ⟶ c) (η : u ≫ t ⟶ u) (hη : IsAlg t m e u η) :
    ConjEq (psiAlg (emAlg t m e u η hη).env (emAlg t m e u η hη).cell) η :=
  ((ConjEq.of_eq (rfl : η = η)).eqToHom_comp _).eqToHom_comp _

/-- The algebra 2-cell of the precomposition of `A` with `h` is `ConjEq` to the whiskering by `h` of
the algebra 2-cell of `A`. -/
lemma psiAlg_precomp {d x : Obj} (A : (model t m e).Alg σL TL d) (h : x ⟶ d) :
    ConjEq (psiAlg (A.precomp h).env (A.precomp h).cell) (h ◁ psiAlg A.env A.cell) :=
  ((ConjEq.conj _ _ _).eqToHom_comp _).trans (ConjEq.whiskerLeft h (psi_conjEq A.env A.cell))

/-- The carrier and the algebra 2-cell of a `T_Lax`-algebra satisfy the algebra equations `IsAlg`.
-/
lemma isAlg_of_alg {x : Obj} (B : (model t m e).Alg σL TL x) :
    IsAlg t m e (B.env ()) (psiAlg B.env B.cell) :=
  (eqn_iff_isAlg B.env B.cell).mp B.eqn

/-- Every `T_Lax`-algebra is the algebra `emAlg` given by its carrier and its algebra 2-cell. -/
lemma alg_eq_emAlg {x : Obj} (B : (model t m e).Alg σL TL x) :
    B = emAlg t m e (B.env ()) (psiAlg B.env B.cell) (isAlg_of_alg B) :=
  em_alg_ext rfl (psiAlg_emAlg _ _ _).symm

variable {d : Obj} (u : d ⟶ c) (η : u ≫ t ⟶ u) (hη : IsAlg t m e u η)

/-- The structure cell of the precomposition of `emAlg t m e u η hη` with `h` is `ConjEq` to
`h ◁ η`. -/
lemma cell_precomp_emAlg {x : Obj} (h : x ⟶ d) :
    ConjEq (((emAlg t m e u η hη).precomp h).cell MndFun.T) (h ◁ η) :=
  (psi_conjEq _ _).trans ((psiAlg_precomp _ h).trans
    (ConjEq.whiskerLeft h (psiAlg_emAlg u η hη)))

/-- The precomposition of `emAlg t m e u η hη` with `h` is `emAlg t m e h' ψ hψ` if and only if
`h ≫ u = h'` and `ψ` is `h ◁ η` up to the induced `eqToHom`s. -/
lemma precomp_emAlg_eq_iff {x : Obj} (h : x ⟶ d) (h' : x ⟶ c) (ψ : h' ≫ t ⟶ h')
    (hψ : IsAlg t m e h' ψ) :
    (emAlg t m e u η hη).precomp h = emAlg t m e h' ψ hψ ↔
      ∃ hh : h ≫ u = h', ψ = eqToHom (congr($hh ≫ t).symm.trans (Category.assoc h u t)) ≫
        h ◁ η ≫ eqToHom hh := by
  constructor
  · intro hA
    have hh : h ≫ u = h' := congr(($hA).env ())
    have hc : ConjEq ψ (h ◁ η) := (psiAlg_emAlg h' ψ hψ).symm.trans ((psi_conjEq _ _).symm.trans
      ((Model.Alg.cell_conjEq_of_eq σL TL hA MndFun.T).symm.trans
        (cell_precomp_emAlg u η hη h)))
    obtain ⟨p, q, hpq⟩ := hc
    exact ⟨hh, hpq⟩
  · rintro ⟨hh, hψe⟩
    refine em_alg_ext hh ?_
    refine (psi_conjEq _ _).symm.trans ((cell_precomp_emAlg u η hη h).trans ?_)
    exact (ConjEq.intro hψe : ConjEq ψ (h ◁ η)).symm.trans (psiAlg_emAlg h' ψ hψ).symm

/-- Condition (1) of Remark 3.17 at `x` holds if and only if every `T_Lax`-algebra over `x` is the
precomposition of `emAlg t m e u η hη` with a unique `h : x ⟶ d`. -/
lemma em_one_iff (x : Obj) :
    (∀ (h' : x ⟶ c) (ψ : h' ≫ t ⟶ h'), IsAlg t m e h' ψ →
        ∃! h : x ⟶ d, ∃ hh : h ≫ u = h',
          ψ = eqToHom (congr($hh ≫ t).symm.trans (Category.assoc h u t)) ≫
            h ◁ η ≫ eqToHom hh) ↔
      ∀ B : (model t m e).Alg σL TL x, ∃! h : x ⟶ d, (emAlg t m e u η hη).precomp h = B := by
  constructor
  · intro P B
    obtain ⟨h, hp, hu⟩ := P (B.env ()) (psiAlg B.env B.cell) (isAlg_of_alg B)
    refine ⟨h, ?_, fun h₂ e₂ => hu h₂ ?_⟩
    · rw [alg_eq_emAlg B]
      exact (precomp_emAlg_eq_iff u η hη h _ _ _).mpr hp
    · exact (precomp_emAlg_eq_iff u η hη h₂ _ _ (isAlg_of_alg B)).mp
        (e₂.trans (alg_eq_emAlg B))
  · intro R h' ψ hψ
    obtain ⟨h, hh, hu⟩ := R (emAlg t m e h' ψ hψ)
    exact ⟨h, (precomp_emAlg_eq_iff u η hη h h' ψ hψ).mp hh,
      fun h₂ h₂p => hu h₂ ((precomp_emAlg_eq_iff u η hη h₂ h' ψ hψ).mpr h₂p)⟩

/-- A 2-cell `β : h₁ ≫ u ⟶ h₂ ≫ u` commutes with the structure cells of the precompositions of
`emAlg t m e u η hη` with `h₁` and `h₂` if and only if it satisfies the compatibility with `η` of
condition (2). -/
lemma em_comm_iff {x : Obj} (h₁ h₂ : x ⟶ d) (β : h₁ ≫ u ⟶ h₂ ≫ u) :
    (((emAlg t m e u η hη).precomp h₁).cell MndFun.T ≫
        (model t m e).interpCell (fun _ : Unit => β) (σL.fncod MndFun.T) =
      (model t m e).interpCell (fun _ : Unit => β) (σL.fndom MndFun.T) ≫
        ((emAlg t m e u η hη).precomp h₂).cell MndFun.T) ↔
      (β ▷ t ≫ eqToHom (Category.assoc _ _ _) ≫ h₂ ◁ η =
        eqToHom (Category.assoc _ _ _) ≫ h₁ ◁ η ≫ β) := by
  have hu₁ : ConjEq (((emAlg t m e u η hη).precomp h₁).cell MndFun.T ≫
      (model t m e).interpCell (fun _ : Unit => β) (σL.fncod MndFun.T)) (h₁ ◁ η ≫ β) :=
    ConjEq.comp (cell_precomp_emAlg u η hη h₁) (ConjEq.of_eq rfl)
  have hu : ConjEq (((emAlg t m e u η hη).precomp h₁).cell MndFun.T ≫
      (model t m e).interpCell (fun _ : Unit => β) (σL.fncod MndFun.T))
      (eqToHom (Category.assoc h₁ u t) ≫ h₁ ◁ η ≫ β) :=
    hu₁.trans ((ConjEq.of_eq (rfl : h₁ ◁ η ≫ β = h₁ ◁ η ≫ β)).eqToHom_comp
      (Category.assoc h₁ u t)).symm
  have hv : ConjEq ((model t m e).interpCell (fun _ : Unit => β) (σL.fndom MndFun.T) ≫
      ((emAlg t m e u η hη).precomp h₂).cell MndFun.T)
      (β ▷ t ≫ eqToHom (Category.assoc h₂ u t) ≫ h₂ ◁ η) :=
    ConjEq.comp (appCell_T_conjEq t m e _)
      ((cell_precomp_emAlg u η hη h₂).trans ((ConjEq.of_eq rfl).eqToHom_comp _).symm)
  rw [ConjEq.eq_iff hu hv]
  exact eq_comm

/-- The 2-cell of `T_Lax`-algebras given by `β` satisfying the condition of (2). -/
def emHom {x : Obj} {h₁ h₂ : x ⟶ d} (β : h₁ ≫ u ⟶ h₂ ≫ u)
    (hβ : β ▷ t ≫ eqToHom (Category.assoc _ _ _) ≫ h₂ ◁ η =
      eqToHom (Category.assoc _ _ _) ≫ h₁ ◁ η ≫ β) :
    Model.Alg.Hom ((emAlg t m e u η hη).precomp h₁) ((emAlg t m e u η hη).precomp h₂) where
  app _ := β
  comm f := by
    cases f
    exact (em_comm_iff u η hη h₁ h₂ β).mpr hβ

/-- Condition (2) of Remark 3.17 at `x` holds if and only if every morphism of `T_Lax`-algebras
between precompositions of `emAlg t m e u η hη` is induced by a unique 2-cell `θ : h₁ ⟶ h₂`. -/
lemma em_two_iff (x : Obj) :
    (∀ (h₁ h₂ : x ⟶ d) (β : h₁ ≫ u ⟶ h₂ ≫ u),
        β ▷ t ≫ eqToHom (Category.assoc _ _ _) ≫ h₂ ◁ η =
          eqToHom (Category.assoc _ _ _) ≫ h₁ ◁ η ≫ β →
        ∃! θ : h₁ ⟶ h₂, θ ▷ u = β) ↔
      ∀ (h₁ h₂ : x ⟶ d) (γ : Model.Alg.Hom ((emAlg t m e u η hη).precomp h₁)
          ((emAlg t m e u η hη).precomp h₂)),
        ∃! θ : h₁ ⟶ h₂, ∀ s, θ ▷ (emAlg t m e u η hη).env s = γ.app s := by
  constructor
  · intro P h₁ h₂ γ
    have hβ := (em_comm_iff u η hη h₁ h₂ (γ.app ())).mp (γ.comm MndFun.T)
    obtain ⟨θ, hθ, hu⟩ := P h₁ h₂ (γ.app ()) hβ
    exact ⟨θ, fun s => hθ, fun θ' h' => hu θ' (h' ())⟩
  · intro R h₁ h₂ β hβ
    obtain ⟨θ, hθ, hu⟩ := R h₁ h₂ (emHom u η hη β hβ)
    exact ⟨θ, hθ (), fun θ' h' => hu θ' fun _ => h'⟩

-- The binders are restated so that their order is that of the checked statement.
end MonadAlgebras

end UlmerBialgebras.Paper
