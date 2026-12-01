module

public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Foundations.CategoryTheory.Limits.PiAdjoint
public import Foundations.CategoryTheory.Limits.PiColimits
public import Foundations.CategoryTheory.Presentable.StrongGeneratorAdjunction

/-!
# Products of locally `κ`-presentable categories

Let `κ` be a regular cardinal and `C i`, for `i` in a `w`-small type `ι`, locally
`κ`-presentable categories. Then the product `∀ i, C i` is locally `κ`-presentable, for the same
`κ` and without any bound on the size of `ι`.

The proof uses strong generators (Adámek–Rosický 1.20, Mathlib's
`IsCardinalLocallyPresentable.iff_exists_isStrongGenerator`). The projection `Pi.eval C i` has a
left adjoint `L i` (`x ↦ x` in the coordinate `i` and initial elsewhere,
`UlmerBialgebras.Pi.eval_isRightAdjoint`). If `P i` is a strong generator of `C i` by
`κ`-presentable objects, the objects `L i G`, for `G` in `P i` and `i : ι`, form a strong
generator of the product by `κ`-presentable objects. Unlike
`CategoryTheory.Pi.isCardinalAccessibleCategory`, no bound `HasCardinalLT ι κ` is needed.

## Main results

* `UlmerBialgebras.Pi.locallySmall_of_small`: a `w`-small product of `w`-locally small categories
  is `w`-locally small;
* `UlmerBialgebras.Pi.isStrongGenerator_iSup_strictMap`: the images of strong generators of the
  factors under left adjoints of the projections form a strong generator of the product;
* `UlmerBialgebras.Pi.isCardinalLocallyPresentable`: a `w`-small product of locally
  `κ`-presentable categories is locally `κ`-presentable;
* `UlmerBialgebras.Pi.isLocallyPresentable_const`: a `w`-small power of a locally presentable
  category is locally presentable.

## References

* [Adámek, J. and Rosický, J., *Locally presentable and accessible
  categories*][LPC], Theorem 1.20
-/

@[expose] public section

universe w w' v u

namespace UlmerBialgebras.Pi

open CategoryTheory Limits

variable {ι : Type w'} (C : ι → Type u) [∀ i, Category.{v} (C i)]

/-- A product of `w`-locally small categories, indexed by a `w`-small type, is `w`-locally
small. -/
lemma locallySmall_of_small [Small.{w} ι] [∀ i, LocallySmall.{w} (C i)] :
    LocallySmall.{w} (∀ i, C i) where
  hom_small X Y :=
    small_of_injective (f := fun (f : X ⟶ Y) (i : ι) => f i)
      (fun _ _ h => h)

variable {C} in
/-- Let `adj i : L i ⊣ Pi.eval C i` and let `P i` be a strong generator of `C i`, for each `i`.
The objects `(L i).obj G`, for `i : ι` and `G` satisfying `P i`, form a strong generator of
`∀ i, C i`. -/
lemma isStrongGenerator_iSup_strictMap (L : ∀ i, C i ⥤ ∀ j, C j)
    (adj : ∀ i, L i ⊣ Pi.eval C i) (P : ∀ i, ObjectProperty (C i))
    (hP : ∀ i, (P i).IsStrongGenerator) :
    (⨆ i, (P i).strictMap (L i)).IsStrongGenerator := by
  have hmem : ∀ i {G : C i}, P i G → (⨆ i, (P i).strictMap (L i)) ((L i).obj G) :=
    fun i _ hG => (ObjectProperty.prop_iSup_iff _ _).2 ⟨i, (P i).strictMap_obj _ hG⟩
  have e : ∀ i {G : C i} {X Y : ∀ j, C j} (k : (L i).obj G ⟶ X) (f : X ⟶ Y),
      (adj i).homEquiv _ _ (k ≫ f) = (adj i).homEquiv _ _ k ≫ f i :=
    fun i _ _ _ k f => (adj i).homEquiv_naturality_right k f
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h => funext fun i => (hP i).isSeparating _ _ fun G hG a => ?_,
    fun X Y m _ hm => ?_⟩
  · obtain ⟨a, rfl⟩ := ((adj i).homEquiv G X).surjective a
    exact (e i a f).symm.trans (congr((adj i).homEquiv _ _ $(h _ (hmem i hG) a)).trans (e i a g))
  · rw [CategoryTheory.isIso_pi_iff]
    intro i
    have : (Pi.eval C i).IsRightAdjoint := (adj i).isRightAdjoint
    have : Mono (m i) := (Pi.eval C i).map_mono m
    refine (hP i).isIso_of_mono (m i) fun G hG a => ?_
    obtain ⟨a, rfl⟩ := ((adj i).homEquiv G Y).surjective a
    obtain ⟨b, hb⟩ := hm _ (hmem i hG) a
    exact ⟨(adj i).homEquiv _ _ b, (e i b m).symm.trans congr((adj i).homEquiv _ _ $hb)⟩

/-- **A product of locally `κ`-presentable categories is locally `κ`-presentable**, for a regular
`κ : Cardinal.{w}` and any `w`-small index type, without a bound on its size. -/
theorem isCardinalLocallyPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular] [Small.{w} ι]
    [∀ i, IsCardinalLocallyPresentable (C i) κ] :
    IsCardinalLocallyPresentable (∀ i, C i) κ := by
  classical
  have := locallySmall_of_small.{w} C
  have : HasColimitsOfSize.{w, w} (∀ i, C i) := ⟨fun _ _ => inferInstance⟩
  have : ∀ i, (CategoryTheory.Pi.eval C i).IsCardinalAccessible κ :=
    fun _ => ⟨fun _ _ _ => inferInstance⟩
  have : ∀ i, HasInitial (C i) := fun i =>
    have := hasColimitsOfSizeShrink.{0, 0, w, w} (C i)
    inferInstance
  have := fun i => UlmerBialgebras.Pi.eval_isRightAdjoint C i
  let adj := fun i => Adjunction.ofIsRightAdjoint (Pi.eval C i)
  choose P _ hP hPκ using fun i =>
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (C i) κ).1 inferInstance
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ κ).2
    ⟨_, inferInstance, isStrongGenerator_iSup_strictMap _ adj P hP, ?_⟩
  simp only [iSup_le_iff]
  exact fun i => (adj i).strictMap_le_isCardinalPresentable κ (hPκ i)

/-- **A power of a locally presentable category**, by a `w`-small index type, is locally
presentable. -/
theorem isLocallyPresentable_const (A : Type u) [Category.{v} A] [IsLocallyPresentable.{w} A]
    [Small.{w} ι] : IsLocallyPresentable.{w} (ι → A) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} A
  exact ⟨κ, inferInstance, isCardinalLocallyPresentable (fun _ : ι => A) κ⟩

end UlmerBialgebras.Pi
