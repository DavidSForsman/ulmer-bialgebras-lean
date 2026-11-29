module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# The category of modules is locally finitely presentable

For a ring `R`, the category `ModuleCat R` is locally `ℵ₀`-presentable. By Adámek–Rosický 1.20
(`IsCardinalLocallyPresentable.iff_exists_isStrongGenerator`), it is enough that:
* `ModuleCat R` is cocomplete and locally small;
* the module `R` is a strong generator: a monomorphism `i : X ⟶ Y` through which every map
  `R ⟶ Y` factors is surjective, hence an isomorphism (`ModuleCat R` is balanced);
* `R` is finitely presentable: `Hom(R, -)` is the forgetful functor (`coyonedaSelfIso`), which
  preserves filtered colimits.

## Main results

* `ModuleCat.isFinitelyPresentable_self`: `R` is a finitely presentable object of `ModuleCat R`.
* `ModuleCat.isFinitelyPresentable_pi`, `ModuleCat.isFinitelyPresentable_of_finiteDimensional`:
  `R^n`, and a finite-dimensional vector space, are finitely presentable.
* `ModuleCat.isStrongGenerator_self`: `{R}` is a strong generator of `ModuleCat R`.
* `ModuleCat.isLocallyFinitelyPresentable`: `ModuleCat R` is locally `ℵ₀`-presentable.
* `ModuleCat.isLocallyPresentable`: `ModuleCat R` is locally presentable.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC], 1.20 and
  Example 1.12
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Cardinal

namespace ModuleCat

variable (R : Type u) [Ring R]

attribute [local instance] fact_isRegular_aleph0

/-- `Hom(R, -)` is the forgetful functor of `ModuleCat R`: a linear map out of `R` is its value
at `1`. -/
noncomputable def coyonedaSelfIso :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun M => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
      left_inv := fun f => ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
      right_inv := fun m => by simp })
    (fun _ => rfl)

instance : PreservesFilteredColimits (coyoneda.obj (op (ModuleCat.of R R))) :=
  ⟨fun _ _ _ => preservesColimitsOfShape_of_natIso (coyonedaSelfIso R).symm⟩

/-- The module `R` is a finitely presentable object of `ModuleCat R`. -/
lemma isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  infer_instance

/-- `R^n` is a finitely presentable object of `ModuleCat R`: a finite coproduct of copies of
`R`. -/
lemma isFinitelyPresentable_pi (n : ℕ) :
    IsFinitelyPresentable.{u} (ModuleCat.of R (Fin n → R)) := by
  have hP := isClosedUnderColimitsOfShape_isCardinalPresentable (ModuleCat.{u} R)
    (κ := Cardinal.aleph0.{u}) (J := Discrete (Fin n))
    (by rw [hasCardinalLT_aleph0_iff]; infer_instance)
  have : IsFinitelyPresentable.{u} (⨁ fun _ : Fin n => ModuleCat.of R R) :=
    (isCardinalPresentable (ModuleCat.{u} R) Cardinal.aleph0.{u}).prop_of_isColimit
      (biproduct.isColimit _) (fun _ => isFinitelyPresentable_self R)
  exact isCardinalPresentable_of_iso (biproductIsoPi fun _ : Fin n => ModuleCat.of R R) _

/-- A finite-dimensional vector space is a finitely presentable object of `ModuleCat k`. -/
lemma isFinitelyPresentable_of_finiteDimensional {k : Type u} [DivisionRing k]
    (V : ModuleCat.{u} k) [FiniteDimensional k V] : IsFinitelyPresentable.{u} V :=
  have := isFinitelyPresentable_pi (R := k) (Module.finrank k V)
  isCardinalPresentable_of_iso ((Module.finBasis k V).equivFun.toModuleIso.symm) _

/-- The module `R` is a strong generator of `ModuleCat R`. -/
lemma isStrongGenerator_self :
    (ObjectProperty.singleton (ModuleCat.of R R)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g hfg => ?_, fun X Y i _ h => ?_⟩
  · ext x
    simpa using congr(($(hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)))).hom 1)
  · have : Epi i := by
      rw [ModuleCat.epi_iff_surjective]
      intro y
      obtain ⟨f, hf⟩ := h _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y))
      exact ⟨f.hom 1, by simpa using congr(($(hf)).hom 1)⟩
    exact isIso_of_mono_of_epi i

/-- **`ModuleCat R` is locally finitely presentable.** -/
instance isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable.{u} (ModuleCat.{u} R) ℵ₀ := by
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_self R, fun X hX => ?_⟩
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hX
  exact isFinitelyPresentable_self R

/-- **`ModuleCat R` is locally presentable.** -/
instance isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} R) :=
  ⟨ℵ₀, fact_isRegular_aleph0, inferInstance⟩

end ModuleCat
