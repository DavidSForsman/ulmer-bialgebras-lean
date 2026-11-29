module

public import Hopf.Cocommutative.GrpCocommHopf
public import Foundations.CategoryTheory.Grp.GrpRegular
public import Hopf.Basic.IsSubHopfAlgebra

/-!
# Morphisms of group objects of `Comon_k^coc` are bialgebra maps

The cartesian structure on `Comon_k^coc = CommComon (ModuleCat k)` is given by Fox's product cones
(`Foundations/CategoryTheory/Monoidal/CocommProducts.lean`). So the categorical product `A ⊗ B` *is*
the
tensor product of coalgebras and the projections are the counit projections, by definition. A group
object `H` is therefore a cocommutative Hopf algebra on the nose
(`Hopf/Cocommutative/GrpCocommHopf.lean`), and this file reads off morphisms. The general facts
(Fox's product of morphisms is their tensor product, `mulHom` and `unitHom` are `μ` and `η`, and
morphisms of group objects intertwine them) are the case `V = ModuleCat k` of
`Hopf/Cocommutative/GrpConvolution.lean`.

## Main results

* `HopfAlgebra.Cocommutative.GrpDict.map_mul`: the underlying linear map of a morphism of group
  objects is multiplicative.
* `HopfAlgebra.Cocommutative.GrpDict.map_one`: the underlying linear map of a morphism of group
  objects is unital.
* `HopfAlgebra.Cocommutative.GrpDict.elemLinearMap`: the underlying linear map of a generalized
  element `T ⟶ H`, typed so that its values carry the Hopf algebra structure of `H`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 6.3 (`Hopf_k^coc = Grp(Comon_k^coc)`) and Corollary 6.11
* [K. Newman, *A correspondence between bi-ideals and sub-Hopf algebras*][Newman1975]
* [T. F. Fox, *Coalgebras and cartesian categories*][foxCoalgebrasCartesianCategories1976]
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory TensorProduct
open scoped MonObj ComonObj

namespace HopfAlgebra.Cocommutative.GrpDict

open UlmerBialgebras

attribute [local instance_reducible] CommComon.toComon

variable {k : Type u} [CommRing k]

/-! The categorical product of two morphisms is their tensor product (`tensorHom_hom_hom`), the
multiplication and the unit are `μ` and `η` (`mulHom_eq`, `unitHom_eq`), and a morphism of group
objects intertwines them (`mulHom_comp`, `unitHom_comp`): the case `V = ModuleCat k` of
`Hopf/Cocommutative/GrpConvolution.lean`. -/

open UlmerBialgebras.GrpHopf

section Hom

variable {G H : Grp (CommComon (ModuleCat.{u} k))} (f : G ⟶ H)

/-- The underlying linear map of a morphism of group objects. -/
abbrev linearMap : (G.X.X : ModuleCat.{u} k) →ₗ[k] (H.X.X : ModuleCat.{u} k) := (underlying f).hom

/-- The underlying linear map of a morphism `f : G ⟶ H` of group objects in `Comon_k^coc` is
multiplicative for the Hopf algebra multiplications: `f (a * b) = f a * f b`. -/
lemma map_mul (a b : (G.X.X : ModuleCat.{u} k)) :
    linearMap f (a * b) = linearMap f a * linearMap f b := by
  simpa [mul_def] using congr(($(mulHom_comp f)).hom (a ⊗ₜ[k] b))

/-- The underlying linear map of a morphism `f : G ⟶ H` of group objects in `Comon_k^coc` is unital:
`f 1 = 1`. -/
lemma map_one : linearMap f 1 = 1 := by
  simpa [one_def] using congr(($(unitHom_comp f)).hom (1 : k))

/-- The underlying linear map of a morphism of group objects commutes with the antipodes. -/
lemma map_antipode (a : (G.X.X : ModuleCat.{u} k)) :
    linearMap f (HopfAlgebra.antipode k a) = HopfAlgebra.antipode k (linearMap f a) := by
  have hinv : ι[G.X] ≫ f.hom.hom = f.hom.hom ≫ ι[H.X] := by
    have := GrpObj.inv_comp (𝟙 G.X) f.hom.hom
    rwa [Category.id_comp, CategoryTheory.Hom.inv_def, CategoryTheory.Hom.inv_def,
      Category.id_comp] at this
  have h := congr(($hinv).hom.hom.hom a)
  simp only [CommComon.comp_hom, ModuleCat.hom_comp] at h
  exact h

/-- The underlying linear map of a morphism of group objects commutes with the comultiplications. -/
lemma map_comul (a : (G.X.X : ModuleCat.{u} k)) :
    Coalgebra.comul (R := k) (linearMap f a) =
      TensorProduct.map (linearMap f) (linearMap f) (Coalgebra.comul (R := k) a) :=
  congr(($(IsComonHom.hom_comul (f := f.hom.hom.hom.hom))).hom a)

/-- **The image of a morphism of group objects**, as a subalgebra of the underlying Hopf algebra
of its codomain. -/
noncomputable def rangeSubalgebra : Subalgebra k (H.X.X : ModuleCat.{u} k) :=
  Submodule.toSubalgebra (LinearMap.range (linearMap f)) ⟨1, map_one f⟩
    fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [map_mul, ha, hb]⟩

/-- The underlying submodule of `rangeSubalgebra f` is the range of `f`. -/
lemma toSubmodule_rangeSubalgebra :
    Subalgebra.toSubmodule (rangeSubalgebra f) = LinearMap.range (linearMap f) :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- The comultiplication sends the image of a morphism of group objects into the image of its
tensor square. -/
lemma comul_mem_range {b : (H.X.X : ModuleCat.{u} k)} (hb : b ∈ LinearMap.range (linearMap f)) :
    Coalgebra.comul (R := k) b ∈ LinearMap.range
      (TensorProduct.mapIncl (LinearMap.range (linearMap f)) (LinearMap.range (linearMap f))) := by
  obtain ⟨a, rfl⟩ := hb
  refine ⟨TensorProduct.map (linearMap f).rangeRestrict (linearMap f).rangeRestrict
    (Coalgebra.comul (R := k) a), ?_⟩
  rw [map_comul, TensorProduct.mapIncl, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

/-- **The image of a morphism of group objects is a sub-Hopf algebra.** -/
theorem isSubHopf_rangeSubalgebra : HopfAlgebra.IsSubHopfAlgebra k (rangeSubalgebra f) where
  comul_mem _ hb := comul_mem_range f hb
  antipode_mem := by
    rintro _ ⟨a, rfl⟩
    exact ⟨HopfAlgebra.antipode k a, map_antipode f a⟩

end Hom

section Elem

variable {T : CommComon (ModuleCat.{u} k)} {H : Grp (CommComon (ModuleCat.{u} k))}

/-- The underlying linear map of a generalized element `x : T ⟶ H` of a group object, that is, of
a morphism of cocommutative coalgebras into the underlying coalgebra of `H`. Its codomain is
stated as `H.X.X`, so that its values carry the Hopf algebra structure of the dictionary. -/
abbrev elemLinearMap (x : T ⟶ H.X) : (T.X : ModuleCat.{u} k) →ₗ[k] (H.X.X : ModuleCat.{u} k) :=
  x.hom.hom.hom

end Elem

end HopfAlgebra.Cocommutative.GrpDict
