module

public import UlmerBialgebras.Sec4.Lemmas.ModelKanRoute
public import UlmerBialgebras.Sec4.Kan.KanBialgebra
public import UlmerBialgebras.Sec4.Kan.CoKan
public import UlmerBialgebras.Sec4.Kan.CoKanBicat
public import UlmerBialgebras.Sec4.Lemmas.RegEpiWidePushoutModel
public import UlmerBialgebras.Sec4.Lemmas.FieldAccessibility
public import UlmerBialgebras.Sec4.Lemmas.SiftedSingle
public import UlmerBialgebras.Sec4.Lemmas.ProductQuotient
public import UlmerBialgebras.Sec4.Lemmas.ConcreteInserters
public import UlmerBialgebras.Sec4.Lemmas.MonadEquifier
public import UlmerBialgebras.Sec4.Defs
public import UlmerBialgebras.Sec5.Defs
public import UlmerBialgebras.Sec6.Defs
public import UlmerBialgebras.Sec4.Lemmas.ExtensionCategories
public import UlmerBialgebras.Sec4.Lemmas.RegEpiWidePushoutPi
public import UlmerBialgebras.Sec4.Kan.ColimKan
public import Foundations.CategoryTheory.Limits.PiColimits
public import UlmerBialgebras.Sec4.Kan.SiftedModel
public import UlmerBialgebras.Sec3.Examples.FieldEquiv
public import UlmerBialgebras.Sec4.Kan.KanComp
public import UlmerBialgebras.Sec4.Kan.KanInserter
public import UlmerBialgebras.Sec4.Kan.KanEquifier

/-!
# Theorem 4.7: a lemma for the proof

The projections of a product jointly strictly create quotient initiality of left extensions, the
step of `thm_4_7_1_quotient` (`UlmerBialgebras/Sec4/Proofs.lean`).

## Main results

* `UlmerBialgebras.Paper.product_jointlyStrictlyCreatesQuotientInitial`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Theorem 4.7
-/

@[expose] public section

universe s u v w

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- The projections of a product jointly strictly create quotient initiality of left
extensions: a family of left extensions of the components lifts uniquely (Lemma 4.6 (1)), and
the lift is quotient initial when every member is. -/
lemma product_jointlyStrictlyCreatesQuotientInitial {ι : Type s} {c : ι → Obj} (P : Product c)
    {I X : Obj} (k : I ⟶ X) (d : I ⟶ P.pt) :
    JointlyStrictlyCreatesQuotientInitial
      (fun i : ι => Bicategory.LeftExtension.whiskering (f := k) (g := d) (P.π i)) := by
  intro b hb
  refine ⟨Product.existsUnique_leftExt P k d b, fun L hL => ?_⟩
  exact (product_quotientInitial_iff P k d L).2 (fun i => by
    have hi : L.whisker (P.π i) = b i := hL i
    rw [hi]
    exact hb i)

end UlmerBialgebras.Paper
