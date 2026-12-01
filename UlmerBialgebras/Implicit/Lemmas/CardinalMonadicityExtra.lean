module

public import UlmerBialgebras.Sec5.Lemmas.CardinalMonadicity
public import UlmerBialgebras.Implicit.Lemmas.BoundedMonadicity

/-!
# Fixed-cardinal cocompleteness and local presentability in a 2-category

This companion file to `UlmerBialgebras/Sec5/Lemmas/CardinalMonadicity.lean` derives cocompleteness
and local `κ_a`-presentability of `K(a, Bialg(B))` from the sharpened bounded-colimit theorem
`UlmerBialgebras/Implicit/Lemmas/BoundedMonadicity.lean`.

## Main results

* `UlmerBialgebras.Paper.BialgDatum.hasColimitsOfSize_postcomp_of_relLeftAdj2`: `K(a, Bialg(B))`
  is cocomplete.
* `UlmerBialgebras.Paper.uB_isCardinalLocallyPresentable_of_relLeftAdj2`: Theorems 7.6 and 7.7 (1)
  at fixed regular cardinals `κ_a`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Theorems 7.6, 7.7, 5.7, Definition 5.1 and Remark 3.2
* [Adámek, J. and Rosický, J., *Locally presentable and accessible
  categories*][LPC], Theorem 1.20 and Chapter 2
-/

@[expose] public section

universe u v w w₀

namespace UlmerBialgebras.Paper

open CategoryTheory UlmerBialgebras Limits

section HomWise

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

namespace BialgDatum

variable (B : BialgDatum (Obj := Obj)) (E : Equifier B.α B.β)

/-- `K(a, Bialg(B))` is cocomplete. Let `r, r'` be relative left adjoints of `B.g, B.g'`
(relative to `B.f, B.f'`) and, for each `b ∈ A`, let `κ_b` be regular, `b ⟶ B.c` cocomplete,
`K(b, r)` `κ_b`-accessible and `K(b, B.f')` preserve the joint epicness of colimiting
`κ_b`-filtered cocones. Then `a ⟶ E.pt` is cocomplete for each `a ∈ A`. It is the sharpened
Theorem 7.6 applied at regular cardinals `μ_b ≥ κ_b`. -/
theorem hasColimitsOfSize_postcomp_of_relLeftAdj2 (A : ObjectProperty Obj) {r r' : B.c ⟶ B.c}
    (R : RelLeftAdj2 B.f B.g r) (R' : RelLeftAdj2 B.f' B.g' r')
    (κ : ∀ a, A a → Cardinal.{w₀}) [∀ a ha, Fact (κ a ha).IsRegular]
    (hc : ∀ a (_ : A a), HasColimitsOfSize.{w₀, w₀} (a ⟶ B.c))
    (hr : IsACardinalAccessibleMor A κ r)
    (hf' : ∀ a (ha : A a) (J : Type w₀) [SmallCategory J] [IsCardinalFiltered J (κ a ha)],
      PreservesJointEpiOfShape J (postcomp a B.f'))
    {a : Obj} (ha : A a) : HasColimitsOfSize.{w₀, w₀} (a ⟶ E.pt) := by
  refine ⟨fun J _ => ?_⟩
  let m : Cardinal.{w₀} := Cardinal.mk (Σ X Y : J, X ⟶ Y)
  let μ : ∀ b, A b → Cardinal.{w₀} := fun b hb => Order.succ (max (κ b hb) m)
  have h0 : ∀ b (hb : A b), Cardinal.aleph0 ≤ max (κ b hb) m := fun b hb =>
    (Fact.out : (κ b hb).IsRegular).aleph0_le.trans (le_max_left _ _)
  have hμ : ∀ b (hb : A b), (μ b hb).IsRegular := fun b hb => Cardinal.isRegular_succ (h0 b hb)
  have hκμ : ∀ b (hb : A b), κ b hb ≤ μ b hb := fun b hb =>
    (le_max_left _ _).trans (Order.le_succ _)
  have hJμ : m ≤ μ a ha := (le_max_right _ _).trans (Order.le_succ _)
  have hpres : ∀ b (hb : A b),
      PreservesColimitsOfShape (μ b hb).ord.ToType (postcomp b r) := by
    intro b hb
    have := isCardinalFiltered_ord_toType (hμ b hb) (hκμ b hb)
    have := hr b hb
    exact (postcomp b r).preservesColimitsOfShape_of_isCardinalAccessible (κ b hb) _
  have hjoint : ∀ b (hb : A b),
      PreservesJointEpiOfShape (μ b hb).ord.ToType (postcomp b B.f') := by
    intro b hb
    have := isCardinalFiltered_ord_toType (hμ b hb) (hκμ b hb)
    exact hf' b hb _
  obtain ⟨-, hE, -⟩ := isMonadic2_uB_of_relLeftAdj2_sizeLE B R R' E A μ
    (fun b hb => (h0 b hb).trans (Order.le_succ _))
    (fun b hb => have := hc b hb; fun _ _ _ => inferInstance)
    hpres hjoint
  exact hE a ha J hJμ

end BialgDatum

/-- Theorems 7.6 and 7.7 (1) at fixed regular cardinals (fixed-cardinal form of the sharpened
Theorems 7.6 and 7.7 (1) of [forsman2026syntactic]), in any strict 2-category. Let `A` be a
bi-dense class, `B` a bialgebraic datum such that `B.c` has right Kan extensions along `𝒜`, `r, r'`
relative left adjoints of `B.g, B.g'` (relative to `B.f, B.f'`) and, for each `a ∈ A`, let `κ_a`
be regular, `a ⟶ B.c` locally `κ_a`-presentable, `K(a, r)` `κ_a`-accessible and `K(a, B.f')`
preserve the joint epicness of colimiting `κ_a`-filtered cocones. Then each `a ⟶ E.pt`, `a ∈ A`,
is locally `κ_a`-presentable, each `K(a, u_B)` is `κ_a`-accessible, and `u_B` is monadic. -/
theorem uB_isCardinalLocallyPresentable_of_relLeftAdj2 (A : ObjectProperty Obj) (hA : IsBiDense A)
    (B : BialgDatum (Obj := Obj)) (E : Equifier B.α B.β) {r r' : B.c ⟶ B.c}
    (R : RelLeftAdj2 B.f B.g r) (R' : RelLeftAdj2 B.f' B.g' r')
    (κ : ∀ a, A a → Cardinal.{w₀}) [∀ a ha, Fact (κ a ha).IsRegular]
    (hc : ∀ a (ha : A a), IsCardinalLocallyPresentable (a ⟶ B.c) (κ a ha))
    (hRan : ∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (e : i ⟶ B.c),
      HasTerminal (Bicategory.RightExtension k e))
    (hr : IsACardinalAccessibleMor A κ r)
    (hf' : ∀ a (ha : A a) (J : Type w₀) [SmallCategory J] [IsCardinalFiltered J (κ a ha)],
      PreservesJointEpiOfShape J (postcomp a B.f')) :
    (∀ a (ha : A a), IsCardinalLocallyPresentable (a ⟶ E.pt) (κ a ha)) ∧
      IsACardinalAccessibleMor A κ (B.uB E) ∧ IsMonadic2 (B.uB E) := by
  have hacc : IsACardinalAccessibleMor A κ (B.uB E) := by
    intro a ha
    have := hc a ha
    have := hr a ha
    exact B.postcomp_uB_isCardinalAccessible_of_relLeftAdj2 E R a (κ a ha) (hf' a ha)
  have hpres : ∀ a (ha : A a),
      PreservesColimitsOfShape (κ a ha).ord.ToType (postcomp a r) := by
    intro a ha
    have := hr a ha
    exact (postcomp a r).preservesColimitsOfShape_of_isCardinalAccessible (κ a ha) _
  have hmon : IsMonadic2 (B.uB E) := (isMonadic2_uB_of_relLeftAdj2_sizeLE B R R' E A κ
    (fun a ha => (Fact.out : (κ a ha).IsRegular).aleph0_le)
    (fun a ha => have := hc a ha; fun _ _ _ => inferInstance)
    hpres (fun a ha => hf' a ha _)).1 hA hRan
  refine ⟨fun a ha => ?_, hacc, hmon⟩
  obtain ⟨l, adj, h⟩ := hmon
  have := hc a ha
  have := hacc a ha
  have : HasColimitsOfSize.{w₀, w₀} (a ⟶ E.pt) :=
    B.hasColimitsOfSize_postcomp_of_relLeftAdj2 E A R R' κ
      (fun b hb => (hc b hb).toHasColimitsOfSize) hr hf' ha
  let _ : MonadicRightAdjoint (postcomp a (B.uB E)) := ⟨postcomp a l, adj.postcompAdj a, h a⟩
  exact MonadicRightAdjoint.isCardinalLocallyPresentable (postcomp a (B.uB E)) (κ a ha)

end HomWise

end UlmerBialgebras.Paper
