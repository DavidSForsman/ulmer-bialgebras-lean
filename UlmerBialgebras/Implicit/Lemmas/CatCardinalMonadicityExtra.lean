module

public import UlmerBialgebras.Sec5.Lemmas.CatCardinalMonadicity
public import UlmerBialgebras.Implicit.Lemmas.CardinalMonadicityExtra

/-!
# Fixed-cardinal cocompleteness and local presentability in `CAT`

This companion file to `UlmerBialgebras/Sec5/Lemmas/CatCardinalMonadicity.lean` packages the `K =
CAT`, `A = {1}` consequences of `UlmerBialgebras/Implicit/Lemmas/CardinalMonadicityExtra.lean`
(`hasColimitsOfSize_bialg_of_relLeftAdjoint`,
`uB_isCardinalLocallyPresentable_of_relLeftAdjoint`, and
`uB_isCardinalLocallyPresentable_of_rightAdjoint`).

## Main results

* `UlmerBialgebras.Paper.hasColimitsOfSize_bialg_of_relLeftAdjoint`: `Bialg(B)` is cocomplete.
* `UlmerBialgebras.Paper.uB_isCardinalLocallyPresentable_of_relLeftAdjoint`: Theorem 5.7 with
  local `κ`-presentability at a fixed regular `κ`.
* `UlmerBialgebras.Paper.uB_isCardinalLocallyPresentable_of_rightAdjoint`: the same with `g` a
  right adjoint and `f` `κ`-accessible.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 5.7,
  Remark 3.2 and Theorem 7.6
* [Adámek, J. and Rosický, J., *Locally presentable and accessible
  categories*][LPC], Theorem 1.20 and Chapter 2
-/

@[expose] public section

universe w v u

namespace UlmerBialgebras.Paper

open CategoryTheory UlmerBialgebras Limits CatTwo

/-- `Bialg(B)` is cocomplete under the hypotheses of the fixed-cardinal Theorem 5.7: `B.c`
cocomplete, `κ` regular, `L₁, L₂` relative left adjoints of `g, g'` with `L₁` preserving
`κ`-filtered colimits, and `f'` preserving the joint epicness of colimiting `κ`-filtered cocones.
It is Theorem 5.7 applied at every regular `μ ≥ κ`. -/
theorem hasColimitsOfSize_bialg_of_relLeftAdjoint (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (B : BialgDatum (Obj := Cat.{v, u})) (E : Equifier B.α B.β) (L₁ L₂ : (B.c : Type u) ⥤ B.c)
    (r₁ : RelLeftAdjoint (B.f).toFunctor B.g.toFunctor L₁)
    (r₂ : RelLeftAdjoint (B.f').toFunctor B.g'.toFunctor L₂)
    [HasColimitsOfSize.{v, v} (B.c : Type u)] [L₁.IsCardinalAccessible κ]
    (hF' : ∀ (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ],
      PreservesJointEpiOfShape J (B.f').toFunctor) :
    HasColimitsOfSize.{v, v} (E.pt : Type u) := by
  have : L₁.toCatHom.toFunctor.IsCardinalAccessible κ :=
    inferInstanceAs (L₁.IsCardinalAccessible κ)
  have hcolim : ∀ a (_ : a = One.{v, u}), HasColimitsOfSize.{v, v} (a ⟶ B.c) := by
    rintro _ rfl
    exact ⟨fun J _ => Adjunction.hasColimitsOfShape_of_equivalence (homOneEval B.c)⟩
  have := B.hasColimitsOfSize_postcomp_of_relLeftAdj2 E (fun X => X = One.{v, u})
    (relLeftAdj2OfRelLeftAdjoint (f := B.f) (g := B.g) (L := L₁.toCatHom) r₁)
    (relLeftAdj2OfRelLeftAdjoint (f := B.f') (g := B.g') (L := L₂.toCatHom) r₂)
    (fun _ (_ : _ = One.{v, u}) => κ) hcolim
    (fun _ ha => ha ▸ postcomp_one_isCardinalAccessible κ L₁.toCatHom)
    (fun _ ha J _ _ => ha ▸ postcomp_one_preservesJointEpiOfShape B.f' (hF' J)) rfl
  exact ⟨fun J _ =>
    Adjunction.hasColimitsOfShape_of_equivalence (homOneEval E.pt).asEquivalence.inverse⟩

/-- Theorem 5.7 with local `κ`-presentability, at a fixed regular `κ` (fixed-cardinal form
of Theorem 5.7 of [forsman2026syntactic]). Let `B` be a bialgebraic datum in `CAT`, `κ` a regular
cardinal, `B.c` locally `κ`-presentable, `L₁, L₂` relative left adjoints of `g, g'` (relative to
`f, f'`) with `L₁` `κ`-accessible, and let `f'` preserve the joint epicness of colimiting
`κ`-filtered cocones. Then `Bialg(B)` is locally `κ`-presentable, and `u_B` is monadic and
`κ`-accessible. It is the case `K = CAT`, `A = {1}` of
`UlmerBialgebras.Paper.uB_isCardinalLocallyPresentable_of_relLeftAdj2`. -/
theorem uB_isCardinalLocallyPresentable_of_relLeftAdjoint (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (B : BialgDatum (Obj := Cat.{v, u})) (E : Equifier B.α B.β) (L₁ L₂ : (B.c : Type u) ⥤ B.c)
    (r₁ : RelLeftAdjoint (B.f).toFunctor B.g.toFunctor L₁)
    (r₂ : RelLeftAdjoint (B.f').toFunctor B.g'.toFunctor L₂)
    [IsCardinalLocallyPresentable (B.c : Type u) κ] [L₁.IsCardinalAccessible κ]
    (hF' : ∀ (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ],
      PreservesJointEpiOfShape J (B.f').toFunctor) :
    IsCardinalLocallyPresentable (E.pt : Type u) κ ∧
      Nonempty (MonadicRightAdjoint (B.uB E).toFunctor) ∧
      (B.uB E).toFunctor.IsCardinalAccessible κ := by
  have : L₁.toCatHom.toFunctor.IsCardinalAccessible κ :=
    inferInstanceAs (L₁.IsCardinalAccessible κ)
  obtain ⟨hE, hu, hmon⟩ := uB_isCardinalLocallyPresentable_of_relLeftAdj2
    (fun X => X = One.{v, u}) isBiDense_one B E
    (relLeftAdj2OfRelLeftAdjoint (f := B.f) (g := B.g) (L := L₁.toCatHom) r₁)
    (relLeftAdj2OfRelLeftAdjoint (f := B.f') (g := B.g') (L := L₂.toCatHom) r₂)
    (fun _ (_ : _ = One.{v, u}) => κ)
    (fun _ ha => ha ▸ isCardinalLocallyPresentable_homOne κ) (hasARightKan_one B.c)
    (fun _ ha => ha ▸ postcomp_one_isCardinalAccessible κ L₁.toCatHom)
    (fun _ ha J _ _ => ha ▸ postcomp_one_preservesJointEpiOfShape B.f' (hF' J))
  have := hE One.{v, u} rfl
  have := hu One.{v, u} rfl
  exact ⟨(homOneEval E.pt).asEquivalence.isCardinalLocallyPresentable κ,
    (isMonadic2_iff _).1 hmon, isCardinalAccessible_of_postcomp_one κ (B.uB E)⟩

/-- Theorem 5.7 with local `κ`-presentability, for right adjoints `g` (fixed-cardinal form of
Theorem 5.7 of [forsman2026syntactic]): as
`uB_isCardinalLocallyPresentable_of_relLeftAdjoint`, with `g` a right adjoint and `f`
`κ`-accessible in place of a `κ`-accessible relative left adjoint `L₁`. -/
theorem uB_isCardinalLocallyPresentable_of_rightAdjoint (κ : Cardinal.{v}) [Fact κ.IsRegular]
    (B : BialgDatum (Obj := Cat.{v, u})) (E : Equifier B.α B.β) (L₂ : (B.c : Type u) ⥤ B.c)
    (r₂ : RelLeftAdjoint (B.f').toFunctor B.g'.toFunctor L₂)
    [IsCardinalLocallyPresentable (B.c : Type u) κ]
    [(B.f).toFunctor.IsCardinalAccessible κ]
    [(B.g).toFunctor.IsRightAdjoint]
    (hF' : ∀ (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ],
      PreservesJointEpiOfShape J (B.f').toFunctor) :
    IsCardinalLocallyPresentable (E.pt : Type u) κ ∧
      Nonempty (MonadicRightAdjoint (B.uB E).toFunctor) ∧
      (B.uB E).toFunctor.IsCardinalAccessible κ :=
  uB_isCardinalLocallyPresentable_of_relLeftAdjoint κ B E _ L₂
    (RelLeftAdjoint.ofAdjunction (Adjunction.ofIsRightAdjoint (B.g).toFunctor) _)
    r₂ hF'

end UlmerBialgebras.Paper
