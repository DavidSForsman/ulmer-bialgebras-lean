module

public import UlmerBialgebras.Sec3.ProofsExBicat
public import UlmerBialgebras.Implicit.TwoFunBridge

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Example 3.12 for strict 2-functors

`A` is a 2-category, `K` a 2-category with chosen finite products, and `F G : A → K` strict
2-functors with their `Σ_A`-models `M_F`, `M_G` (Examples 3.4 and 3.9,
`UlmerBialgebras/Sec3/Lemmas/TwoFun.lean`). Lax morphisms `M_F → M_G` and their
transformations correspond to lax natural transformations `F ⇒ G` and modifications, keeping the
components; on structure 2-cells the bijection sends `σ_f` to `σ_f` whiskered by the unary product
projection. Pseudo transformations correspond to strong morphisms and strict transformations to
strict morphisms.

This is the strict case of the checked statement `ex_3_12_lax_bicat`, for pseudofunctors out of a
bicategory, and it is derived from it: a strict 2-functor is a pseudofunctor with identity
compositors (`StrictTwoFunctor.toPsd`), its lax natural transformations and their modifications
are Mathlib's (`LaxNat.equivLaxTrans`, `LaxModif.equivModification`), and the lax morphisms and
their transformations over the two forms of `Σ_A` agree (`laxMorEquiv`, `laxTwoCellEquiv`). No
proof of a numbered result uses this form; the proof of Theorem 7.4 goes through the doctrinal
adjunction for lax transformations (`laxTrans_adjunction`,
`UlmerBialgebras/Implicit/DoctrinalBicat.lean`).

## Main results

* `UlmerBialgebras.Paper.exists_laxNat_equiv_laxMor`: Example 3.12 for strict 2-functors, lax
  morphisms `M_F → M_G` and their transformations correspond to lax natural transformations
  `F ⇒ G` and modifications, with pseudo and strict transformations matching strong and strict
  morphisms.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Examples 3.4,
  3.9 and 3.12
-/

universe u v w ua va wa

namespace UlmerBialgebras.Paper

open CategoryTheory TwoFun

variable {A : Type ua} [Bicategory.{wa, va} A] [Bicategory.Strict A]
variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] [HasChosenFinProducts.{u, v, w} K]

/-- **Example 3.12** ([forsman2026syntactic]) (lax, pseudo and strict): lax morphisms `M_F → M_G` of
`Σ_A`-models and their transformations are lax natural transformations `F ⇒ G` and modifications;
strong morphisms are the pseudo-natural transformations and strict morphisms the strict ones. -/
theorem exists_laxNat_equiv_laxMor (F G : StrictTwoFunctor K A) :
    ∃ e : LaxNat F G ≃ LaxMor F.model G.model,
      (∀ σ a, (e σ).cell a = σ.app a) ∧
      (∀ σ {a b : A} (f : a ⟶ b),
        HEq ((e σ).str ⟨a, b, f⟩)
          ((HasChosenFinProducts.finProd (fun _ : Fin 1 => F.obj a)).π 0 ◁ σ.nat f)) ∧
      (∀ σ τ, ∃ m : LaxModif σ τ ≃ LaxTwoCell (e σ).toLaxData (e τ).toLaxData,
        ∀ Γ a, HEq ((m Γ).app a) (Γ.app a)) ∧
      (∀ σ, σ.IsPseudo ↔ ∀ B, IsIso ((e σ).str B)) ∧
      (∀ σ, σ.IsStrict ↔ ∀ B, ∃ h, (e σ).str B = eqToHom h)  := by
  obtain ⟨e', hcell, hstr, hmod, hpsd, hstrict⟩ := ex_3_12_lax_bicat F.toPsd G.toPsd
  refine ⟨LaxNat.equivLaxTrans.trans (e'.trans laxMorEquiv.symm), fun σ a => hcell σ.toLaxTrans a,
    fun σ _ _ f => hstr σ.toLaxTrans f, fun σ τ => ?_, fun σ => hpsd σ.toLaxTrans,
    fun σ => hstrict σ.toLaxTrans⟩
  obtain ⟨m', hm⟩ := hmod σ.toLaxTrans τ.toLaxTrans
  exact ⟨(LaxModif.equivModification σ τ).trans (m'.trans
    (laxTwoCellEquiv (laxMorOfPs (e' σ.toLaxTrans)) (laxMorOfPs (e' τ.toLaxTrans)))),
    fun Γ a => hm _ a⟩

end UlmerBialgebras.Paper
