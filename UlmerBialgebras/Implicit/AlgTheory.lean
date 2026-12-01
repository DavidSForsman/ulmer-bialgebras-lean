module

public import UlmerBialgebras.Sec6.Lemmas.AlgTheoryGrp

/-!
# Equational theories as `Σ_Cart`-theories

The paper reads a theory of universal algebra as an algebraic theory whose 2-signature is
`Σ_Cart` (a footnote in Section 4.2). This file shows that both have the same models: the models
of an equational theory `T` in a cartesian category are the models of its translation `T'` over
`Σ_Cart`. The proofs of Corollaries 5.9 and 6.11 use it.

* `modelCat_iso_cartThy_univ` is the isomorphism for a cartesian category `C : Type (max s v w)`
  with `Category.{max s v} C` (`CartIso.modelCat_iso_cartThy`). For a category in other universes,
  `modelCat_transport` (`UlmerBialgebras/Sec5/Lemmas/AlgTheoryTransport.lean`) moves models along
  an equivalence, such as `AsSmall.up`.
* `modelCat_type_iso_cartThy` is the instance `C := Type u` of `modelCat_iso_cartThy_univ`.
* `grp_modelCat_iso` composes these with the isomorphism of the translated theory of groups with
  `grpTheory S` (`GrpIso.cartThy_iso_grpModel`).
* `ofLanguage_model_iff` and `ofLanguage_isHom_iff`, which compare realizations and
  homomorphisms with Mathlib's, are in the companion file
  `UlmerBialgebras/Implicit/FirstOrderSemantics.lean`.

## Main results

* `UlmerBialgebras.Paper.modelCat_iso_cartThy_univ`
* `UlmerBialgebras.Paper.modelCat_type_iso_cartThy`
* `UlmerBialgebras.Paper.grp_modelCat_iso`

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale]
* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 3.14, Corollary 6.11
-/

@[expose] public section

universe v u w uF uR s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits Cart MSLanguage

/-- **Models of an equational theory are `Σ_Cart`-models** ([forsman2026syntactic], a footnote in
Section 4.2: a theory of universal algebra is an algebraic theory over `Σ_Cart`): for a cartesian
monoidal category `C` (objects in `Type (max s v w)`, morphisms in `Type (max s v)`), the category
of models of a theory `T` over a language `L : MSLanguage.{s, s}` in `C` is isomorphic to `C^{T'}`,
over `C^S`. -/
theorem modelCat_iso_cartThy_univ (C : Type (max s v w)) [Category.{max s v} C]
    [CartesianMonoidalCategory C] {L : MSLanguage.{s, s}} (T : L.Theory) :
    ∃ (F : T.ModelCat C ⥤ Theory.cartThy.{v, w, s} C T)
      (G : Theory.cartThy.{v, w, s} C T ⥤ T.ModelCat C),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧
        F ⋙ Theory.cartThyForget.{v, w, s} C T = Theory.ModelCat.forget C T :=
  CartIso.modelCat_iso_cartThy.{s, v, w} C T

/-- **The Set case** ([forsman2026syntactic], a footnote in Section 4.2: a theory of universal
algebra is an algebraic theory over `Σ_Cart`): the category of models of `T` in
`Set = Type (max s u)` is isomorphic to `Set^{T'}`, over `Set^S`. -/
theorem modelCat_type_iso_cartThy {L : MSLanguage.{s, s}} (T : L.Theory) :
    ∃ (F : T.ModelCat (Type (max s u)) ⥤ Theory.cartThy.{u, max s u + 1, s} (Type (max s u)) T)
      (G : Theory.cartThy.{u, max s u + 1, s} (Type (max s u)) T ⥤ T.ModelCat (Type (max s u))),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧
        F ⋙ Theory.cartThyForget.{u, max s u + 1, s} (Type (max s u)) T =
          Theory.ModelCat.forget (Type (max s u)) T :=
  CartIso.modelCat_iso_cartThy.{s, u, max s u + 1} (Type (max s u)) T

attribute [local instance] catOfSizeHom in
/-- **The theory of groups, reconciled** (the theory of groups of Corollary 6.11 of
[forsman2026syntactic], in both forms): for a set of
sorts `S : Type s` and a cartesian monoidal category `C` (objects in `Type (max s v w)`, morphisms
in `Type (max s v)`), the models of the equational theory of groups in each sort of `S` form a
category isomorphic, over `C^S`, to the category of models of the `Σ_Cart`-theory of groups
`grpTheory S` in `C`. -/
theorem grp_modelCat_iso (C : Type (max s v w)) [Category.{max s v} C]
    [CartesianMonoidalCategory C] (S : Type s) :
    ∃ (F : (grpEqTheory S).ModelCat C ⥤
        ((cartModel C).thyObj (grpSig S) (grpTheory S) : Cat.{max s v, max s v w}))
      (G : ((cartModel C).thyObj (grpSig S) (grpTheory S) : Cat.{max s v, max s v w}) ⥤
        (grpEqTheory S).ModelCat C),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧
        F ⋙ ((cartModel C).e (grpSig S) (grpTheory S) ≫ (cartModel C).u (grpSig S)).toFunctor =
          Theory.ModelCat.forget C (grpEqTheory S) := by
  obtain ⟨F₂, G₂, hFG₂, hGF₂, hforget₂⟩ := CartIso.modelCat_iso_cartThy.{s, v, w} C (grpEqTheory S)
  obtain ⟨F₃, G₃, hFG₃, hGF₃, hforget₃⟩ := GrpIso.cartThy_iso_grpModel.{v, w, s} C S
  refine ⟨F₂ ⋙ F₃, G₃ ⋙ G₂, ?_, ?_, ?_⟩
  · rw [Functor.assoc, ← Functor.assoc F₃, hFG₃, Functor.id_comp, hFG₂]
  · rw [Functor.assoc, ← Functor.assoc G₂, hGF₂, Functor.id_comp, hGF₃]
  · rw [Functor.assoc, hforget₃]
    exact hforget₂

end UlmerBialgebras.Paper
