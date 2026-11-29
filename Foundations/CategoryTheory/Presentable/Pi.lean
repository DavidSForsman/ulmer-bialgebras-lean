module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Foundations.CategoryTheory.Limits.PiColimits

/-!
# Products of accessible categories

A product `∀ i, C i` of `κ`-accessible categories, indexed by a type `ι` with
`HasCardinalLT ι κ`, is `κ`-accessible (`CategoryTheory.Pi.isCardinalAccessibleCategory`): a family
of `κ`-presentable objects is `κ`-presentable in the product, because `κ`-filtered colimits of sets
commute with products of fewer than `κ` factors, and a family of `κ`-filtered colimit presentations
is a `κ`-filtered colimit presentation in the product, indexed by the product of the index
categories. The bound on `ι` is what makes the statement hold at the same cardinal `κ`. A product
of accessible categories indexed by any small type is accessible
(`CategoryTheory.Pi.isAccessibleCategory`): one first replaces the cardinals of the factors and the
cardinality of `ι` by a single regular cardinal, using Mathlib's index raising along sharply
smaller cardinals
(`CategoryTheory.IsAccessibleCategory.exists_isCardinalAccessibleCategory_forall`).
The projections, and the functor into the product induced by a family of functors, are
`κ`-accessible, and accessible, in both forms.

## Main results

* `CategoryTheory.Pi.isCardinalPresentable_of_forall`: a family of `κ`-presentable objects is
  `κ`-presentable in the product, provided `HasCardinalLT ι κ`;
* `CategoryTheory.Pi.isCardinalAccessibleCategory` and `CategoryTheory.Pi.isAccessibleCategory`:
  products of accessible categories, with the cardinal and without;
* `CategoryTheory.Pi.isCardinalAccessible_eval` and `CategoryTheory.Pi.isAccessible_eval`: the
  projections are accessible;
* `CategoryTheory.Pi.isCardinalAccessible_pi'` and `CategoryTheory.Pi.isAccessible_pi'`: the
  functor induced by a family of accessible functors is accessible.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC],
  2.67 (products, p. 116)
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory Limits

/-- A small family of cardinals admits a regular upper bound. -/
lemma Cardinal.exists_isRegular_forall_le {ι : Type v} [Small.{w} ι] (S : ι → Cardinal.{w}) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), ∀ i, S i ≤ κ := by
  obtain ⟨c, hc⟩ := Cardinal.exists_le_of_small S
  exact ⟨Order.succ (max c Cardinal.aleph0), ⟨isRegular_succ (le_max_right _ _)⟩,
    fun i => (hc i).trans ((le_max_left _ _).trans (Order.le_succ _))⟩

namespace CategoryTheory

/-- **A single cardinal of accessibility for a small family of accessible categories.**
The cardinal can be chosen above the cardinalities of a prescribed small family of small types. -/
theorem IsAccessibleCategory.exists_isCardinalAccessibleCategory_forall {ι : Type v}
    [Small.{w} ι] (C : ι → Type u) [∀ i, Category.{v'} (C i)]
    [∀ i, IsAccessibleCategory.{w} (C i)] {ι' : Type v} [Small.{w} ι'] (X : ι' → Type w) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      (∀ i, IsCardinalAccessibleCategory.{w} (C i) κ) ∧ ∀ i, HasCardinalLT (X i) κ := by
  have h : ∀ i, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalAccessibleCategory.{w} (C i) κ := fun i => IsAccessibleCategory.exists_cardinal _
  choose S hSreg hSacc using h
  obtain ⟨κX, hκX, hX⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w} X
  have : Fact κX.IsRegular := ⟨hκX⟩
  obtain ⟨κS, _, hS⟩ := Cardinal.SharplyLT.exists_of_small S
  obtain ⟨κ, hreg, h₁, h₂⟩ := Cardinal.SharplyLT.exists_of_pair κS κX
  refine ⟨κ, hreg, fun i => ?_, fun i => (hX i).of_le h₂.le⟩
  have := hSacc i
  exact ((hS i).trans h₁).isCardinalAccessibleCategory (C i)

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]

/-- The property of objects of a product category which holds componentwise. -/
def ObjectProperty.pi (P : ∀ i, ObjectProperty (C i)) : ObjectProperty (∀ i, C i) :=
  fun X => ∀ i, P i (X i)

/-- The componentwise property on a `w`-small product is `w`-small when each factor
property is. -/
instance ObjectProperty.small_pi [Small.{w} ι] (P : ∀ i, ObjectProperty (C i))
    [∀ i, ObjectProperty.Small.{w} (P i)] : ObjectProperty.Small.{w} (ObjectProperty.pi P) := by
  have : Small.{w} (∀ i, Subtype (P i)) := inferInstance
  exact small_of_injective
    (f := fun (X : Subtype (ObjectProperty.pi P)) => (fun i => ⟨X.1 i, X.2 i⟩))
    (fun X Y h => Subtype.ext (funext fun i => Subtype.ext_iff.mp (funext_iff.mp h i)))

/-- A componentwise colimit presentation in a product of categories. -/
@[simps toColimitPresentation]
def ObjectProperty.ColimitOfShape.pi {X : ∀ i, C i} {J : Type w} [SmallCategory J]
    (P : ∀ i, ObjectProperty (C i)) (q : ∀ i, (P i).ColimitOfShape J (X i)) :
    (ObjectProperty.pi P).ColimitOfShape J X where
  diag := Functor.pi' (fun i => (q i).diag)
  ι :=
    { app := fun j i => (q i).ι.app j
      naturality := fun _ _ f => by funext i; exact (q i).ι.naturality f }
  isColimit := UlmerBialgebras.piIsColimitOfEval (fun i => (q i).isColimit)
  prop_diag_obj j i := (q i).prop_diag_obj j

namespace Pi

/-- A product of locally `w`-small categories, indexed by a `w`-small type, is
locally `w`-small. -/
instance locallySmall [Small.{w} ι] [∀ i, LocallySmall.{w} (C i)] :
    LocallySmall.{w} (∀ i, C i) where
  hom_small X Y := by
    have : Small.{w} (∀ i, (X i ⟶ Y i)) := inferInstance
    exact small_of_injective (f := fun (f : X ⟶ Y) => (fun i => f i))
      (fun _ _ h => h)

section

variable (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- A product of categories with `κ`-filtered colimits has `κ`-filtered colimits. -/
instance hasCardinalFilteredColimits [∀ i, HasCardinalFilteredColimits.{w} (C i) κ] :
    HasCardinalFilteredColimits.{w} (∀ i, C i) κ where
  hasColimitsOfShape' J _ _ := by
    have (i : ι) : HasColimitsOfShape J (C i) :=
      HasCardinalFilteredColimits.hasColimitsOfShape (C i) (κ := κ) J
    infer_instance

/-- The projections of a product of categories are `κ`-accessible. -/
instance isCardinalAccessible_eval (i : ι) : (Pi.eval C i).IsCardinalAccessible κ := by
  classical
  have : PreservesColimitsOfSize.{w, w} (Pi.eval C i) :=
    ⟨fun {J} _ => UlmerBialgebras.piEvalPreservesColimitsOfShape i⟩
  infer_instance

/-- The functor into a product of categories induced by a family of `κ`-accessible
functors is `κ`-accessible. -/
instance isCardinalAccessible_pi' {A : Type*} [Category A] (f : ∀ i, A ⥤ C i)
    [∀ i, (f i).IsCardinalAccessible κ] : (Functor.pi' f).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have (i : ι) : PreservesColimitsOfShape J (f i) :=
      (f i).preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

variable {κ}

/-- A family of `κ`-presentable objects, indexed by a type of cardinality `< κ`,
is `κ`-presentable in the product category. -/
lemma isCardinalPresentable_of_forall (hι : HasCardinalLT ι κ) (X : ∀ i, C i)
    (hX : ∀ i, IsCardinalPresentable (X i) κ) : IsCardinalPresentable X κ := by
  classical
  constructor
  intro J _ _
  constructor
  intro D
  constructor
  intro c hc
  have hfilt := isFiltered_of_isCardinalFiltered J κ
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩
  · intro f
    have H : ∀ (i : ι), ∃ (j : J) (g : X i ⟶ (D ⋙ Pi.eval C i).obj j),
        g ≫ ((Pi.eval C i).mapCocone c).ι.app j = f i := by
      intro i
      have := hX i
      exact IsCardinalPresentable.exists_hom_of_isColimit κ
        (UlmerBialgebras.piEvalIsColimit hc i) (f i)
    choose j g hg using H
    refine ⟨IsCardinalFiltered.max j hι, fun i =>
      g i ≫ (D ⋙ Pi.eval C i).map (IsCardinalFiltered.toMax j hι i), ?_⟩
    funext i
    have hw := ((Pi.eval C i).mapCocone c).w (IsCardinalFiltered.toMax j hι i)
    have h2 := hg i
    -- `f i` factors through the stage `j i`, hence through the later stage `max j`.
    exact h2.symm.trans ((g i ≫= hw.symm).trans (Category.assoc _ _ _).symm)
  · intro j f g h
    have H : ∀ (i : ι), ∃ (k : J) (u : j ⟶ k), (f i) ≫ (D.map u) i = (g i) ≫ (D.map u) i := by
      intro i
      have := hX i
      exact IsCardinalPresentable.exists_eq_of_isColimit' κ
        (UlmerBialgebras.piEvalIsColimit hc i) (f i) (g i) (funext_iff.mp h i)
    choose k u hu using H
    obtain ⟨m, a, b, hab⟩ := IsCardinalFiltered.wideSpan (κ := κ) u hι
    refine ⟨m, b, ?_⟩
    funext i
    dsimp
    rw [← hab i, D.map_comp, Pi.comp_apply]
    exact (reassoc_of% (hu i)) (D.map (a i) i)

/-- **A product of `κ`-accessible categories, indexed by a type of cardinality `< κ`,
is `κ`-accessible.** -/
theorem isCardinalAccessibleCategory (hι : HasCardinalLT ι κ)
    [∀ i, IsCardinalAccessibleCategory.{w} (C i) κ] :
    IsCardinalAccessibleCategory.{w} (∀ i, C i) κ := by
  have : Small.{w} ι := hι.small
  have hgen : ∀ i, ∃ (P : ObjectProperty (C i)) (_ : ObjectProperty.Small.{w} (P)),
      P.IsCardinalFilteredGenerator κ :=
    fun i => HasCardinalFilteredGenerator.exists_small_generator (C i) κ
  choose P hPsmall hP using hgen
  have : ∀ i, ObjectProperty.Small.{w} (P i) := hPsmall
  have hle : ObjectProperty.pi P ≤ isCardinalPresentable (∀ i, C i) κ := by
    intro X hX
    exact isCardinalPresentable_of_forall hι X (fun i => (hP i).le_isCardinalPresentable _ (hX i))
  have hgen' : (ObjectProperty.pi P).IsCardinalFilteredGenerator κ := by
    refine ⟨hle, fun X => ?_⟩
    have h : ∀ i, ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ),
        (P i).colimitsOfShape J (X i) := fun i => (hP i).exists_colimitsOfShape (X i)
    choose J hJcat hJfilt hJ using h
    refine ⟨∀ i, J i, inferInstance, inferInstance, ?_⟩
    have hfin : ∀ i, (Pi.eval J i).Final := by
      intro i
      have : ∀ k, IsFiltered (J k) := fun k => isFiltered_of_isCardinalFiltered (J k) κ
      infer_instance
    exact ⟨ObjectProperty.ColimitOfShape.pi P (fun i => ((hJ i).some.reindex (Pi.eval J i)))⟩
  exact
    { toHasCardinalFilteredGenerator := hgen'.hasCardinalFilteredGenerator
      toHasCardinalFilteredColimits := inferInstance }

end

/-- **A product of accessible categories, indexed by a small type, is accessible.** -/
instance isAccessibleCategory [∀ i, IsAccessibleCategory.{w} (C i)] :
    IsAccessibleCategory.{w} (∀ i, C i) := by
  obtain ⟨κ, hreg, hacc, hX⟩ :=
    IsAccessibleCategory.exists_isCardinalAccessibleCategory_forall (C := C)
      (ι' := PUnit.{w + 1}) (fun _ => ι)
  have := hacc
  exact ⟨κ, hreg, isCardinalAccessibleCategory (hX PUnit.unit)⟩

/-- The projections of a product of categories are accessible. -/
instance isAccessible_eval (i : ι) : Functor.IsAccessible.{w} (Pi.eval C i) := by
  have : Fact (Cardinal.aleph0.{w}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  exact Functor.isAccessible_of_isCardinalAccessible _ Cardinal.aleph0.{w}

/-- The functor into a product of categories induced by a family of accessible functors is
accessible. -/
instance isAccessible_pi' {A : Type u'} [Category.{v'} A] (f : ∀ i, A ⥤ C i)
    [∀ i, Functor.IsAccessible.{w} (f i)] : Functor.IsAccessible.{w} (Functor.pi' f) := by
  have h : ∀ i, ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), (f i).IsCardinalAccessible κ :=
    fun i => Functor.IsAccessible.exists_cardinal (f i)
  choose S hSreg hSacc using h
  obtain ⟨κ, hreg, hle⟩ := Cardinal.exists_isRegular_forall_le S
  have : ∀ i, (f i).IsCardinalAccessible κ := fun i =>
    have := hSreg i
    have := hSacc i
    Functor.isCardinalAccessible_of_le (f i) (hle i)
  exact Functor.isAccessible_of_isCardinalAccessible _ κ

end Pi

end CategoryTheory
