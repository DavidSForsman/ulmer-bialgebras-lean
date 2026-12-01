module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Bicategory.Kan.HasKan
public import UlmerBialgebras.Sec3.Models.Induced
public import UlmerBialgebras.Sec3.Models.LaxComp
public import UlmerBialgebras.Sec3.Models.OplaxComp
public import UlmerBialgebras.Sec4.Kan.Kan
public import UlmerBialgebras.Sec2.Basic.HomCat
public import UlmerBialgebras.Sec3.Models.CatPIE
public import UlmerBialgebras.Sec2.Basic.InsEqCat
public import UlmerBialgebras.Sec5.Monadicity.RelAdjoint
public import Foundations.CategoryTheory.Factorization.OFS
public import Foundations.CategoryTheory.Factorization.RegularExact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import UlmerBialgebras.Sec2.Basic.PIE
public import UlmerBialgebras.Sec3.Models.BicatTwoCat
public import UlmerBialgebras.Sec7.Density.ADense
public import UlmerBialgebras.Sec4.Kan.KanModel

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Section 7: bi-dense classes and `A`-relative notions

Definitions for Section 7 of [forsman2026syntactic]: pseudonatural families (`PsFamily`),
bi-dense classes (`IsBiDense`), and the `A`-relative completeness, accessibility, continuity,
adjointness, and local presentability predicates.

## Main results

* `UlmerBialgebras.Paper.PsFamily`, `UlmerBialgebras.Paper.IsBiDense`
* `UlmerBialgebras.Paper.IsAComplete`, `UlmerBialgebras.Paper.IsACocomplete`
* `UlmerBialgebras.Paper.IsAAccessibleObj`, `UlmerBialgebras.Paper.IsAAccessibleMor'`
* `UlmerBialgebras.Paper.IsARightAdjoint`, `UlmerBialgebras.Paper.IsALeftAdjoint`
* `UlmerBialgebras.Paper.IsRightALocPres`, `UlmerBialgebras.Paper.IsLeftALocPres`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 7
-/

universe u v w u₁ v₁ u₂ v₂ uu₁ uu₂ uu₃ sι s₁ s₂ s₃

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-! ## Definition 7.1: bi-density -/

section BiDense

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- A pseudonatural transformation `K(-, d)|_{A^op} ⟹ K(-, c)|_{A^op}` between the
representables restricted to the full sub-2-category spanned by `A`, written out componentwise: an
`UlmerBialgebras.AHomFamily` (components and pseudonaturality isomorphisms for 1-cells, with the
unit and cocycle conditions) whose pseudonaturality isomorphisms are moreover natural in the
2-cells of `A`. -/
structure PsFamily (A : ObjectProperty Obj) (d c : Obj) extends AHomFamily A d c where
  /-- Compatibility with 2-cells `σ : u ⟹ u'` between 1-cells of `A`. -/
  nat₂ : ∀ ⦃x y : Obj⦄ (hx : A x) (hy : A y) {u u' : x ⟶ y} (σ : u ⟶ u') (k : y ⟶ d),
    (toAHomFamily.fn hx).map (σ ▷ k) ≫ (toAHomFamily.nat hx hy u').hom.app k
      = (toAHomFamily.nat hx hy u).hom.app k ≫ (σ ▷ (toAHomFamily.fn hy).obj k)

/-- **Definition 7.1** ([forsman2026syntactic]; cf. Hofstra–Karvonen
[hofstraInnerAutoequivalencesGeneral2024], Definition 6.2, and Street
[Street1980FibrationsBicategories], (1.9)). A class `A` of objects is **bi-dense** in `K` if for all
objects `c, d` the functor `K(c, d) → [K(-, c)|_{A^op}, K(-, d)|_{A^op}]_Psd`, `f ↦ f_*`, is an
equivalence of categories: it is fully faithful (2-cells correspond bijectively to
modifications, `UlmerBialgebras.IsACellDense`) and essentially surjective (every pseudonatural
transformation is isomorphic, by an invertible modification, to one induced by a 1-cell). -/
structure IsBiDense (A : ObjectProperty Obj) : Prop where
  /-- Full faithfulness. -/
  cell : IsACellDense A
  /-- Essential surjectivity. -/
  hom : ∀ ⦃d c : Obj⦄ (G : PsFamily A d c), Nonempty G.toAHomFamily.Representation

end BiDense

/-! ## Definitions 7.2 and 7.3: `A`-properties and `𝒜`-local presentability

The properties of the hom-categories `K(a, c)` refer to `w₀`-small (co)limits and to
`w₀`-accessibility, for a size universe `w₀` that is independent of the universes of `K`:
the paper's "small" is the Grothendieck universe `U`, while `K(a, c)` is in general a large,
locally small category. (Tying `w₀` to the universe of 2-cells would make every complete
hom-category thin, by Freyd's argument, in the 2-categories `CAT` and `V-CAT`.)

Here `𝒜` is the full sub-bicategory of `K` spanned by `A`. An object `c` is `𝒜`-complete, or has
`𝒜`-limits, if `c` is `A`-complete and has right Kan extensions along each 1-cell of `𝒜`; dually
for `𝒜`-cocomplete. -/

section AProperties

variable {Obj : Type u} [Bicategory.{w, v} Obj]

/-- **Definition 7.2** ([forsman2026syntactic]) for completeness: `K(a, c)` has all `w₀`-small
limits for every `a ∈ A`. -/
def IsAComplete.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃, v₃} Obj]
    (A : ObjectProperty Obj) (c : Obj) : Prop :=
  ∀ ⦃a : Obj⦄, A a → HasLimitsOfSize.{w₀, w₀} (a ⟶ c)

/-- **Definition 7.2** ([forsman2026syntactic]) for cocompleteness: `K(a, c)` has all `w₀`-small
colimits for every `a ∈ A`. -/
def IsACocomplete.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃, v₃} Obj]
    (A : ObjectProperty Obj) (c : Obj) : Prop :=
  ∀ ⦃a : Obj⦄, A a → HasColimitsOfSize.{w₀, w₀} (a ⟶ c)

/-- **Definition 7.2** ([forsman2026syntactic]) for accessibility of an object: `K(a, c)` is
accessible for every `a ∈ A`: `κ`-accessible for some regular cardinal `κ` in the universe `w₀`
(`IsAccessibleCategory.{w₀}`). -/
def IsAAccessibleObj.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) (c : Obj) : Prop :=
  ∀ ⦃a : Obj⦄, A a → IsAccessibleCategory.{w₀} (a ⟶ c)

/-- **Definition 7.2** ([forsman2026syntactic]) for accessibility of a 1-cell: each `K(a, f)`,
`a ∈ A`, is an accessible functor between accessible categories (Section 5.3: an accessible functor
has accessible domain and codomain). -/
def IsAAccessibleMor'.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d) : Prop :=
  ∀ ⦃a : Obj⦄, A a → IsAccessibleCategory.{w₀} (a ⟶ c) ∧ IsAccessibleCategory.{w₀} (a ⟶ d) ∧
    Functor.IsAccessible.{w₀} (postcomp a f)

/-- **Definition 7.2** ([forsman2026syntactic]) for continuity of a 1-cell: each `K(a, f)`, `a ∈ A`,
preserves `w₀`-small limits. -/
def IsAContinuous.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃, v₃} Obj]
    (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d) : Prop :=
  ∀ ⦃a : Obj⦄, A a → PreservesLimitsOfSize.{w₀, w₀} (postcomp a f)

/-- **Definition 7.2** ([forsman2026syntactic]) for cocontinuity of a 1-cell: each `K(a, f)`,
`a ∈ A`, preserves `w₀`-small colimits. -/
def IsACocontinuous.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d) : Prop :=
  ∀ ⦃a : Obj⦄, A a → PreservesColimitsOfSize.{w₀, w₀} (postcomp a f)

/-- **Definition 7.2** ([forsman2026syntactic]) for having left adjoints: every `K(a, f)`, `a ∈ A`,
is a right adjoint (`f` is an `A`-right adjoint). -/
def IsARightAdjoint (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d) : Prop :=
  ∀ ⦃a : Obj⦄, A a → (postcomp a f).IsRightAdjoint

/-- **Definition 7.2** ([forsman2026syntactic]) for having right adjoints: every `K(a, f)`,
`a ∈ A`, is a left adjoint (`f` is an `A`-left adjoint). -/
def IsALeftAdjoint (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d) : Prop :=
  ∀ ⦃a : Obj⦄, A a → (postcomp a f).IsLeftAdjoint

/-- **Definition 7.3** ([forsman2026syntactic]): `c` is `𝒜`-complete. -/
def IsCalAComplete.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) (c : Obj) : Prop :=
  IsAComplete.{w₀} A c ∧
    ∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (d : i ⟶ c),
      Limits.HasTerminal (Bicategory.RightExtension k d)

/-- **Definition 7.3** ([forsman2026syntactic]): `c` is `𝒜`-cocomplete. -/
def IsCalACocomplete.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) (c : Obj) : Prop :=
  IsACocomplete.{w₀} A c ∧
    ∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (d : i ⟶ c),
      Bicategory.HasLeftKanExtension k d

/-- **Definition 7.3** ([forsman2026syntactic]): `c` is right `𝒜`-locally presentable. -/
def IsRightALocPres.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) (c : Obj) : Prop :=
  IsAAccessibleObj.{w₀} A c ∧ IsCalAComplete.{w₀} A c

/-- **Definition 7.3** ([forsman2026syntactic]): `c` is left `𝒜`-locally presentable. -/
def IsLeftALocPres.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) (c : Obj) : Prop :=
  IsAAccessibleObj.{w₀} A c ∧ IsCalACocomplete.{w₀} A c

/-- **Definition 7.3** ([forsman2026syntactic]): `f` is `𝒜`-continuous (preserves `𝒜`-limits). -/
def IsCalAContinuous.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d) : Prop :=
  IsAContinuous.{w₀} A f ∧ ∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (e : i ⟶ c),
    PreservesRightKan k e f

/-- **Definition 7.3** ([forsman2026syntactic]): `f` is `𝒜`-cocontinuous
(preserves `𝒜`-colimits). -/
def IsCalACocontinuous.{w₀, u₃, v₃, w₃} {Obj : Type u₃} [Bicategory.{w₃,
  v₃} Obj]
    (A : ObjectProperty Obj) {c d : Obj} (f : c ⟶ d) : Prop :=
  IsACocontinuous.{w₀} A f ∧ ∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (e : i ⟶ c),
    PreservesLeftKan k e f

end AProperties

end UlmerBialgebras.Paper
