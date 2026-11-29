module

public import Foundations.CategoryTheory.Factorization.ExactCategory
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Abelian categories are the additive Barr-exact categories

A category is abelian if and only if it is additive (preadditive with finite biproducts) and
Barr-exact (`CategoryTheory.BarrExact`). This is Tierney's theorem.

**From abelian to exact.** An abelian category has finite limits and coequalizers, and its
regular epimorphisms are its epimorphisms, which are stable under pullback; so it is regular. A
reflexive relation `p₁, p₂ : R ⇉ X` is the kernel pair of the cokernel `π` of `p₁ - p₂`. If
`a, b : W ⟶ X` have `a ≫ π = b ≫ π`, then `a - b` factors through the image of `p₁ - p₂`. Pulling
the epimorphism `R ⟶ image (p₁ - p₂)` back gives an epimorphism `e : P ⟶ W` and `r : P ⟶ R` with
`r ≫ (p₁ - p₂) = e ≫ (a - b)`. Then `r + (e ≫ b - r ≫ p₂) ≫ ρ`, with `ρ` the reflexivity map, is
a map `P ⟶ R` over `(e ≫ a, e ≫ b)`, and it descends along the strong epimorphism `e`, since
`⟨p₁, p₂⟩` is a monomorphism.

**From exact to abelian.** For a monomorphism `m : I ⟶ Y`, the pair
`p₁ = fst ≫ m + snd, p₂ = snd : I ⊞ Y ⇉ Y` is an equivalence relation (`y ~ y'` iff `y - y'`
lies in `I`). Its quotient `π : Y ⟶ Q` is a cokernel of `m`, and `m` is a kernel of `π`, by the
pushout and the pullback squares of the effective relation. So every monomorphism is normal.
Factoring a morphism `f = e ≫ m` with `e` a regular epimorphism and `m` a monomorphism, the
cokernel of `m` is a cokernel of `f`. A monomorphism that is also an epimorphism is an
isomorphism (it is the kernel of its cokernel, which is zero), so every epimorphism is extremal,
hence regular; and in a preadditive category with kernels a regular epimorphism is the cokernel
of its kernel.

## Main results

* `CategoryTheory.Abelian.barrExact`: an abelian category is Barr-exact.
* `CategoryTheory.Abelian.ofBarrExact`: a preadditive Barr-exact category with finite biproducts
  is abelian.
* `CategoryTheory.nonempty_abelian_iff`: a category is abelian if and only if it is additive and
  Barr-exact.

## References

* [M. Barr, *Exact categories*][Ba]
* [F. Borceux, *Handbook of Categorical Algebra 2*][Borceux:Cats2]
* <https://ncatlab.org/nlab/show/additive+and+abelian+categories>
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits Preadditive

variable {C : Type u} [Category.{v} C]

/-- A commutative square whose projections are jointly monic is a pullback square as soon as
every pair of morphisms with equal composites factors through it. -/
lemma IsPullback.of_jointlyMono₂ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} [JointlyMono₂ fst snd] (w : fst ≫ f = snd ≫ g)
    (h : ∀ {W : C} (a : W ⟶ X) (b : W ⟶ Y), a ≫ f = b ≫ g →
      ∃ u : W ⟶ P, u ≫ fst = a ∧ u ≫ snd = b) :
    IsPullback fst snd f g :=
  IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w
    (fun s => (h s.fst s.snd s.condition).choose)
    (fun s => (h s.fst s.snd s.condition).choose_spec.1)
    (fun s => (h s.fst s.snd s.condition).choose_spec.2)
    (fun s _ h₁ h₂ => JointlyMono₂.right_cancellation _ _
      (h₁.trans (h s.fst s.snd s.condition).choose_spec.1.symm)
      (h₂.trans (h s.fst s.snd s.condition).choose_spec.2.symm)))

/-! ## Abelian categories are Barr-exact -/

namespace Abelian

variable [Abelian C]

/-- In an abelian category, if `a ≫ π = b ≫ π` for the cokernel `π` of `p₁ - p₂`, where
`p₁, p₂` is a reflexive relation, then `(a, b)` factors through the relation. -/
lemma exists_lift_of_comp_cokernel_π_eq {R X W : C} {p₁ p₂ : R ⟶ X} [JointlyMono₂ p₁ p₂]
    (ρ : X ⟶ R) (h₁ : ρ ≫ p₁ = 𝟙 X) (h₂ : ρ ≫ p₂ = 𝟙 X) (a b : W ⟶ X)
    (hab : a ≫ cokernel.π (p₁ - p₂) = b ≫ cokernel.π (p₁ - p₂)) :
    ∃ u : W ⟶ R, u ≫ p₁ = a ∧ u ≫ p₂ = b := by
  have : Mono (prod.lift p₁ p₂) := ⟨fun f g h => JointlyMono₂.right_cancellation f g
    (by simpa using h =≫ prod.fst) (by simpa using h =≫ prod.snd)⟩
  -- `a - b` factors through the image of `p₁ - p₂`
  let w : W ⟶ kernel (cokernel.π (p₁ - p₂)) :=
    kernel.lift _ (a - b) (by rw [sub_comp, hab, sub_self])
  let e := pullback.snd (Abelian.factorThruImage (p₁ - p₂)) w
  let r := pullback.fst (Abelian.factorThruImage (p₁ - p₂)) w
  have hr : r ≫ p₁ - r ≫ p₂ = e ≫ a - e ≫ b := by
    have h₃ : r ≫ Abelian.factorThruImage (p₁ - p₂) = e ≫ w := pullback.condition
    calc r ≫ p₁ - r ≫ p₂
        = r ≫ Abelian.factorThruImage (p₁ - p₂) ≫ Abelian.image.ι (p₁ - p₂) := by
          rw [Abelian.image.fac, comp_sub]
      _ = e ≫ w ≫ Abelian.image.ι (p₁ - p₂) := by rw [← Category.assoc, h₃, Category.assoc]
      _ = e ≫ a - e ≫ b := by rw [kernel.lift_ι, comp_sub]
  let u := r + (e ≫ b - r ≫ p₂) ≫ ρ
  have hu₁ : u ≫ p₁ = e ≫ a := by
    simp only [u, add_comp, sub_comp, Category.assoc, h₁, Category.comp_id]
    rw [sub_eq_iff_eq_add] at hr
    rw [hr]
    abel
  have hu₂ : u ≫ p₂ = e ≫ b := by
    simp [u, h₂]
  have : StrongEpi e := strongEpi_of_epi e
  have sq : CommSq u e (prod.lift p₁ p₂) (prod.lift a b) := ⟨by ext <;> simp [hu₁, hu₂]⟩
  exact ⟨sq.lift, by simpa using sq.fac_right =≫ prod.fst,
    by simpa using sq.fac_right =≫ prod.snd⟩

/-- In an abelian category, a reflexive relation `p₁, p₂` is the kernel pair of the cokernel of
`p₁ - p₂`. -/
lemma isKernelPair_cokernel_π {R X : C} {p₁ p₂ : R ⟶ X} [JointlyMono₂ p₁ p₂]
    (ρ : X ⟶ R) (h₁ : ρ ≫ p₁ = 𝟙 X) (h₂ : ρ ≫ p₂ = 𝟙 X) :
    IsKernelPair (cokernel.π (p₁ - p₂)) p₁ p₂ :=
  IsPullback.of_jointlyMono₂ (by rw [← sub_eq_zero, ← sub_comp, cokernel.condition])
    (fun a b hab => exists_lift_of_comp_cokernel_π_eq ρ h₁ h₂ a b hab)

/-- **An abelian category is regular.** -/
instance (priority := 100) regular : Regular C where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _} {a b a' b'} sq hb => by
    have : IsRegularEpi b := hb
    have : Epi (sq.cone.snd) := Abelian.epi_snd_of_isLimit b a sq.isLimit
    have : Epi b' := this
    exact IsRegularEpiCategory.regularEpiOfEpi b'⟩

/-- **An abelian category is Barr-exact**: a reflexive relation `p₁, p₂` is effective, with
quotient the cokernel of `p₁ - p₂`. -/
instance (priority := 100) barrExact : BarrExact C where
  isEffectiveEquivalenceRelation p₁ p₂ h := by
    obtain ⟨e⟩ := h.nonempty_equivalenceRelation
    have : JointlyMono₂ p₁ p₂ := e.toJointlyMono₂
    exact ⟨⟨{ e with
      B := cokernel (p₁ - p₂)
      π := cokernel.π (p₁ - p₂)
      isKernelPair := isKernelPair_cokernel_π e.r e.reflexivity₁ e.reflexivity₂
      isPushout := IsPushout.of_isColimit_cofork_of_reflexive
        (isColimitCoforkOfCokernelCofork (colimit.isColimit _)) e.r e.reflexivity₁
        e.reflexivity₂ }⟩⟩

end Abelian

/-! ## Additive Barr-exact categories are abelian -/

namespace BarrExact

variable [Preadditive C] [HasBinaryBiproducts C] [BarrExact C]

section Mono

variable {I Y : C} (m : I ⟶ Y) [Mono m]

/-- The first projection `I ⊞ Y ⟶ Y`, `(i, y) ↦ m i + y`, of the relation on `Y` whose classes
are the cosets of `m`. -/
noncomputable abbrev cosetFst : I ⊞ Y ⟶ Y := biprod.fst ≫ m + biprod.snd

/-- The relation `y ~ y'` iff `y - y'` lies in `I`, as the pair `cosetFst m, snd : I ⊞ Y ⇉ Y`,
is an equivalence relation. -/
noncomputable def cosetEquivalenceRelation :
    EquivalenceRelation (cosetFst m) (biprod.snd : I ⊞ Y ⟶ Y) where
  right_cancellation _ f g h₁ h₂ := by
    have h : (f ≫ biprod.fst) ≫ m = (g ≫ biprod.fst) ≫ m := by
      simp only [cosetFst, comp_add, h₂] at h₁
      simpa using add_right_cancel h₁
    exact biprod.hom_ext _ _ ((cancel_mono m).1 h) h₂
  r := biprod.lift 0 (𝟙 Y)
  reflexivity₁ := by simp [cosetFst]
  reflexivity₂ := by simp
  s := biprod.lift (-biprod.fst) (cosetFst m)
  symmetry₁ := by simp [cosetFst]
  symmetry₂ := by simp
  c := PullbackCone.mk _ _ (pullback.condition (f := (biprod.snd : I ⊞ Y ⟶ Y)) (g := cosetFst m))
  isLimit := pullbackIsPullback _ _
  t := biprod.lift (pullback.fst _ _ ≫ biprod.fst + pullback.snd _ _ ≫ biprod.fst)
    (pullback.snd _ _ ≫ biprod.snd)
  transitivity₁ := by
    have h := pullback.condition (f := (biprod.snd : I ⊞ Y ⟶ Y)) (g := cosetFst m)
    simp only [cosetFst, comp_add] at h
    simp only [cosetFst, PullbackCone.mk_fst, comp_add, add_comp, biprod.lift_fst_assoc,
      biprod.lift_snd, Category.assoc, h]
    abel
  transitivity₂ := by simp

/-- The quotient of the coset relation of `m`, an effective equivalence relation. -/
noncomputable def cosetEffective :
    EffectiveEquivalenceRelation (cosetFst m) (biprod.snd : I ⊞ Y ⟶ Y) :=
  haveI := (cosetEquivalenceRelation m).isEquivalenceRelation
  (BarrExact.isEffectiveEquivalenceRelation (cosetFst m)
    biprod.snd).nonempty_effectiveEquivalenceRelation.some

/-- The quotient map of the coset relation of `m` kills `m`. -/
lemma comp_cosetEffective_π : m ≫ (cosetEffective m).π = 0 := by
  simpa [cosetFst] using biprod.inl ≫= (cosetEffective m).isPushout.w

/-- The quotient map of the coset relation of `m` is a cokernel of `m`. -/
noncomputable def isColimitCosetCokernelCofork :
    IsColimit (CokernelCofork.ofπ (cosetEffective m).π (comp_cosetEffective_π m)) :=
  have hc := EffectiveEquivalenceRelation.isCoequalizer _ _ (cosetEffective m)
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => Cofork.IsColimit.desc hc g (by simp [cosetFst, add_comp, hg]))
    (fun _ _ => Cofork.IsColimit.π_desc' hc _ _)
    (fun g hg n hn => Cofork.IsColimit.hom_ext hc (by
      rw [Cofork.IsColimit.π_desc']
      exact hn))

/-- `m` is a kernel of the quotient map of its coset relation. -/
noncomputable def isLimitCosetKernelFork :
    IsLimit (KernelFork.ofι m (comp_cosetEffective_π m)) :=
  KernelFork.IsLimit.ofι' _ _ fun k hk =>
    ⟨(cosetEffective m).isKernelPair.lift k 0 (by simp [hk]) ≫ biprod.fst, by
      have h₁ := (cosetEffective m).isKernelPair.lift_fst k 0 (by simp [hk])
      have h₂ := (cosetEffective m).isKernelPair.lift_snd k 0 (by simp [hk])
      simp only [cosetFst, comp_add, h₂, add_zero] at h₁
      rwa [Category.assoc]⟩

/-- In an additive Barr-exact category every monomorphism is normal. -/
@[instance_reducible]
noncomputable def normalMono : NormalMono m where
  Z := (cosetEffective m).B
  g := (cosetEffective m).π
  w := comp_cosetEffective_π m
  isLimit := isLimitCosetKernelFork m

end Mono

/-- In an additive Barr-exact category a monomorphism which is an epimorphism is an
isomorphism. -/
lemma isIso_of_mono_of_epi {X Y : C} (f : X ⟶ Y) [Mono f] [Epi f] : IsIso f := by
  have hπ : (cosetEffective f).π = 0 := by
    rw [← cancel_epi f, comp_cosetEffective_π, comp_zero]
  exact KernelFork.IsLimit.isIso_ι _ (isLimitCosetKernelFork f) hπ

/-- In an additive Barr-exact category every epimorphism is extremal. -/
lemma extremalEpi_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : ExtremalEpi f where
  isIso p i fac _ := by
    have : Epi i := epi_of_epi_fac fac
    exact isIso_of_mono_of_epi i

/-- In a preadditive category, a regular epimorphism which has a kernel is a cokernel of its
kernel. -/
@[instance_reducible]
noncomputable def _root_.CategoryTheory.normalEpiOfRegularEpi {C : Type u} [Category.{v} C]
    [Preadditive C] {X Y : C} (f : X ⟶ Y) (h : RegularEpi f) [HasKernel f] : NormalEpi f where
  W := kernel f
  g := kernel.ι f
  w := kernel.condition f
  isColimit := CokernelCofork.IsColimit.ofπ _ _
    (fun k hk => Cofork.IsColimit.desc h.isColimit k (by
      have hw : (h.left - h.right) ≫ f = 0 := by rw [sub_comp, h.w, sub_self]
      rw [← sub_eq_zero, ← sub_comp, ← kernel.lift_ι f _ hw, Category.assoc, hk, comp_zero]))
    (fun _ _ => Cofork.IsColimit.π_desc' h.isColimit _ _)
    (fun k hk n hn => by
      have := RegularEpi.epi f h
      rw [← cancel_epi f, hn]
      exact (Cofork.IsColimit.π_desc' h.isColimit _ _).symm)

end BarrExact

open BarrExact in
/-- **Tierney's theorem**, one direction: a preadditive Barr-exact category with finite biproducts
is abelian. -/
@[instance_reducible]
noncomputable def Abelian.ofBarrExact [Preadditive C] [HasFiniteBiproducts C] [BarrExact C] :
    Abelian C :=
  haveI : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  { has_cokernels := ⟨fun f => by
      let F := Regular.strongEpiMonoFactorisation f
      exact HasColimit.mk ⟨_, isCokernelEpiComp (isColimitCosetCokernelCofork F.m) F.e
        F.fac.symm⟩⟩
    normalMonoOfMono m _ := ⟨normalMono m⟩
    normalEpiOfEpi f _ := by
      have := extremalEpi_of_epi f
      exact ⟨normalEpiOfRegularEpi f (Regular.regularEpiOfExtremalEpi f)⟩ }

/-- **Tierney's theorem**: a category is abelian if and only if it is additive (preadditive with
finite biproducts) and Barr-exact. -/
theorem nonempty_abelian_iff :
    Nonempty (Abelian C) ↔ ∃ _ : Preadditive C, HasFiniteBiproducts C ∧ BarrExact C := by
  constructor
  · rintro ⟨h⟩
    exact ⟨inferInstance, Abelian.hasFiniteBiproducts, inferInstance⟩
  · rintro ⟨_, _, _⟩
    exact ⟨Abelian.ofBarrExact⟩

end CategoryTheory
