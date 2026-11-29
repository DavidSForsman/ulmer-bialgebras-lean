module

public import Foundations.CategoryTheory.UniversalAlgebra.SingleSorted
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Finite-product-preserving functors map models to models

Let `F : C ⥤ D` preserve finite products, between categories with finite products. An
`L`-structure `M` in `C` gives an `L`-structure `F ∘ M` in `D` (`MSLanguage.Structure.map`), whose
operations are `F.map (funMap f)` precomposed with the inverse of the comparison
`piComparison F : F (∏ᵢ Mᵢ) ⟶ ∏ᵢ F Mᵢ`. Terms realize in `F ∘ M` as the image under `F` of
their realization in `M`, so models of a theory `T` go to models of `T`, and homomorphisms to
homomorphisms: this is the functor `Functor.mapModel F : Mod_C(T) ⥤ Mod_D(T)`.

Applied to the functors `C(Y, -) : C ⥤ Type v`, this transfers commutativity of a single-sorted
theory from `Type v` to any category with finite products
(`MSLanguage.Theory.IsCommutativeIn.of_type`): the operations of a model `m` in `C` applied to a
matrix of generalized elements `Y ⟶ m` are the operations of the `Type v`-model `C(Y, m)`.

## Main results

* `UlmerBialgebras.Paper.MSLanguage.Structure.map`: the structure on `F ∘ M`.
* `UlmerBialgebras.Paper.MSLanguage.Term.realize_map`: realization in `F ∘ M`.
* `UlmerBialgebras.Paper.MSLanguage.Theory.Model.map`: `F ∘ M` is a model of `T` when `M` is.
* `UlmerBialgebras.Paper.MSLanguage.Functor.mapModel`: the functor `Mod_C(T) ⥤ Mod_D(T)`.
* `UlmerBialgebras.Paper.MSLanguage.Theory.IsCommutativeIn.of_type`: a single-sorted theory that
  is commutative in `Type v` is commutative in every category with finite products and morphisms
  in `Type v`.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapter 1
-/

@[expose] public section

universe v v' u u' u₄ u₅ s

namespace UlmerBialgebras.Paper

open CategoryTheory Limits Opposite

namespace MSLanguage

section Map

variable {L : MSLanguage.{u₄, u₅}} {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {D : Type u'} [Category.{v'} D] [HasFiniteProducts D] (F : C ⥤ D) [PreservesFiniteProducts F]

/-- The `L`-structure on `fun s => F.obj (M s)` induced by a finite-product-preserving functor
`F`: a function symbol `f` is interpreted by `inv (piComparison F _) ≫ F.map (funMap f)`. -/
@[instance_reducible]
noncomputable def Structure.map (M : L.Sorts → C) [L.Structure M] :
    L.Structure (fun s => F.obj (M s)) where
  funMap f := inv (piComparison F _) ≫ F.map (funMap f)

attribute [local instance] Structure.map

/-- The interpretation of a function symbol in `Structure.map F M` is
`inv (piComparison F _) ≫ F.map (funMap f)`. -/
lemma Structure.map_funMap (M : L.Sorts → C) [L.Structure M] (f : L.Functions) :
    (Structure.map F M).funMap f = inv (piComparison F _) ≫ F.map (funMap f) := rfl

/-- A term realizes in `Structure.map F M` as the image under `F` of its realization in `M`,
precomposed with the inverse of the comparison `piComparison F _`. -/
theorem Term.realize_map (M : L.Sorts → C) [L.Structure M] {n : ℕ} {Γ : Fin n → L.Sorts} :
    ∀ {s : L.Sorts} (t : L.Term Γ s),
      @Term.realize _ _ _ _ (fun s => F.obj (M s)) (Structure.map F M) _ _ _ t =
        inv (piComparison F _) ≫ F.map (t.realize M)
  | _, .var i => (inv_piComparison_comp_map_π F _ i).symm
  | _, .func f ts => by
    rw [Term.realize_func, Term.realize_func, Structure.map_funMap, Functor.map_comp,
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [IsIso.comp_inv_eq, Category.assoc, map_lift_piComparison, IsIso.eq_inv_comp]
    ext i
    simp [Term.realize_map M (ts i)]

/-- If `M` is a model of `T`, then so is `fun s => F.obj (M s)`, with the structure
`Structure.map F M`. -/
theorem Theory.Model.map {T : L.Theory} (M : L.Sorts → C) [L.Structure M] [M ⊨ T] :
    @Theory.Model _ _ _ _ (fun s => F.obj (M s)) (Structure.map F M) T :=
  @Theory.Model.mk _ _ _ _ _ (Structure.map F M) T fun φ hφ => by
    rw [Equation.realize_iff, Term.realize_map, Term.realize_map,
      (Theory.Model.realize_of_mem φ hφ : φ.Realize M)]

/-- The image under `F` of a homomorphism `h : M ⟶ N` of `L`-structures, a homomorphism between
the structures `Structure.map F M` and `Structure.map F N`, with components `F.map (h.toFun s)`. -/
noncomputable def Hom.map {M N : L.Sorts → C} [L.Structure M] [L.Structure N] (h : L.Hom M N) :
    @Hom _ _ _ _ (fun s => F.obj (M s)) (Structure.map F M) (fun s => F.obj (N s))
      (Structure.map F N) :=
  @Hom.mk _ _ _ _ _ (Structure.map F M) _ (Structure.map F N) (fun s => F.map (h.toFun s))
    fun f => by
      rw [Structure.map_funMap, Structure.map_funMap, Category.assoc, ← F.map_comp, h.map_fun',
        F.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      ext i
      simp [← Functor.map_comp]

/-- The components of `Hom.map F h` are `F.map (h.toFun s)`. -/
@[simp]
lemma Hom.map_toFun {M N : L.Sorts → C} [L.Structure M] [L.Structure N] (h : L.Hom M N)
    (s : L.Sorts) : (Hom.map F h).toFun s = F.map (h.toFun s) := rfl

variable (T : L.Theory)

/-- The functor `Mod_C(T) ⥤ Mod_D(T)` induced by a finite-product-preserving functor `F`: a model
`A` goes to `fun s => F.obj (A.Carrier s)` with the structure `Structure.map F A.Carrier`, and a
homomorphism `h` to the homomorphism with components `F.map (h.toFun s)`. -/
noncomputable def Functor.mapModel : T.ModelCat C ⥤ T.ModelCat D where
  obj A := @Theory.ModelCat.mk _ _ _ _ T (fun s => F.obj (A.Carrier s))
    (Structure.map F A.Carrier) (Theory.Model.map F A.Carrier)
  map h := Hom.map F h
  map_id _ := Hom.ext (funext fun _ => F.map_id _)
  map_comp _ _ := Hom.ext (funext fun _ => F.map_comp _ _)

/-- The carrier of the image of a model `A` under `Functor.mapModel F T` is
`fun s => F.obj (A.Carrier s)`. -/
@[simp]
lemma Functor.mapModel_obj_carrier (A : T.ModelCat C) :
    ((Functor.mapModel F T).obj A).Carrier = fun s => F.obj (A.Carrier s) := rfl

/-- The component at a sort `s` of the image of a homomorphism `h` under `Functor.mapModel F T` is
`F.map (h.toFun s)`. -/
@[simp]
lemma Functor.mapModel_map_toFun {A B : T.ModelCat C} (h : A ⟶ B) (s : L.Sorts) :
    Hom.toFun ((Functor.mapModel F T).map h) s = F.map (Hom.toFun h s) := rfl

end Map

section Coyoneda

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

/-- For a finite family `M` in `C` and `Y : C`, the inverse of the comparison
`piComparison (coyoneda.obj (op Y)) M : (Y ⟶ ∏ᵢ Mᵢ) ⟶ ∏ᵢ (Y ⟶ Mᵢ)` sends a tuple `p` of
generalized elements `Y ⟶ Mⱼ` to `Pi.lift` of its components. -/
lemma inv_piComparison_coyoneda_apply (Y : C) {J : Type} [Finite J] (M : J → C)
    (p : ∏ᶜ fun j => (coyoneda.obj (op Y)).obj (M j)) :
    inv (piComparison (coyoneda.obj (op Y)) M) p =
      Pi.lift (fun j => (Pi.π (fun j => (coyoneda.obj (op Y)).obj (M j)) j p : Y ⟶ M j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, piComparison (coyoneda.obj (op Y)) M q = p :=
    ⟨inv (piComparison (coyoneda.obj (op Y)) M) p, by simp⟩
  rw [IsIso.hom_inv_id_apply]
  refine Pi.hom_ext _ _ fun j => ?_
  simp only [limit.lift_π, Fan.mk_π_app]
  rw [← types_comp_apply, piComparison_comp_π]
  simp

end Coyoneda

section Commutative

variable {Fn : Type s} {arity : Fn → ℕ} {C : Type u} [Category.{v} C] [HasFiniteProducts C]

/-- A theory in the single-sorted language `single Fn arity` that is commutative in `Type v` is
commutative in every category `C` with finite products and morphisms in `Type v`. -/
theorem Theory.IsCommutativeIn.of_type {T : (single Fn arity).Theory}
    (h : T.IsCommutativeIn (Type v)) : T.IsCommutativeIn C := by
  intro m f g Y x
  have := types_congr_hom (h (@ModelCat.mk _ _ _ _ T
    (fun s => (coyoneda.obj (op Y)).obj (m.Carrier s)) (Structure.map _ m.Carrier)
    (Theory.Model.map _ m.Carrier)) f g (Y := PUnit.{v + 1})
    (fun i j => TypeCat.ofHom fun _ => x i j)) PUnit.unit
  dsimp only at this
  simp only [types_comp_apply, Structure.map_funMap, inv_piComparison_coyoneda_apply,
    Types.pi_lift_π_apply] at this
  simpa using this

end Commutative

end MSLanguage

end UlmerBialgebras.Paper
