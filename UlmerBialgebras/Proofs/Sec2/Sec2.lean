module

public import UlmerBialgebras.Kan.KanBialgebra
public import UlmerBialgebras.Paper.Sec4Defs2
public import UlmerBialgebras.Paper.Sec5Defs2
public import UlmerBialgebras.Paper.Sec6Defs2
public import UlmerBialgebras.Examples.MonEquiv
public import UlmerBialgebras.Examples.FieldEquiv
public import Foundations.CategoryTheory.Presentable.PIE
public import UlmerBialgebras.Proofs.Sec3.TransposedDatum
public import UlmerBialgebras.Proofs.Sec3.MonModelCalc
public import UlmerBialgebras.Proofs.Sec3.MonoidalLaxInduced
public import UlmerBialgebras.Models.CoMor
public import UlmerBialgebras.Models.CoBialgebra
public import UlmerBialgebras.Models.CoInduced

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Section 2: 2-categorical preliminaries and PIE limits (proofs)

Proofs of the checked statements in `UlmerBialgebras.Paper.Sec2`.

## Main results

* `UlmerBialgebras.Paper.rem_2_2_prod`, `UlmerBialgebras.Paper.rem_2_2_ins`,
  `UlmerBialgebras.Paper.rem_2_2_equif`
* `UlmerBialgebras.Paper.ex_2_3_1`
* `UlmerBialgebras.Paper.ex_2_3_2_prod`, `UlmerBialgebras.Paper.ex_2_3_2_prod_lift`,
  `UlmerBialgebras.Paper.ex_2_3_2_ins`, `UlmerBialgebras.Paper.ex_2_3_2_equif`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 2 (Remark 2.2 and Example 2.3)
-/

universe u v w u' v' u'' v'' u₁ u₂ u₃ s₁ s₂ s₃ uᵥ u𝓌

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-! ## Section 2 -/

/-- **Example 2.3 (1)** ([forsman2026syntactic]): the 2-category `CAT` has all PIE limits. A family
of categories indexed by a type in `Type w` has a strict product, in `Cat.{max w v, max w u}`
(for `w = 0` this stays in `Cat.{v, u}`), `Cat.{v, max u v}` has strict inserters, and
`Cat.{v, u}` has strict equifiers. -/
theorem ex_2_3_1 :
    Nonempty (HasChosenProductsOfSize.{w} Cat.{max w v, max w u}) ∧
      Nonempty (HasChosenInserters Cat.{v, max u v}) ∧
      Nonempty (HasChosenEquifiers Cat.{v, u}) :=
  ⟨⟨⟨fun c => catProduct c⟩⟩, ⟨⟨fun F G => catInserter F G⟩⟩, ⟨⟨fun η θ => catEquifier η θ⟩⟩⟩

/-- **Remark 2.2** ([forsman2026syntactic]), products: in `CAT`, a family of categories indexed by
a type in `Type w` has a strict product whose apex is the category of families `∀ i, c i` and whose
projections are the evaluation functors. -/
theorem rem_2_2_prod {ι : Type w} (c : ι → Cat.{max w v, max w u}) :
    ∃ P : Product c, P.pt = Cat.of (∀ i, (c i : Type (max w u))) ∧
      HEq P.π (fun i => (Pi.eval (fun j => (c j : Type (max w u))) i).toCatHom) := 
  exists_product_cat_eq_pi c

/-- **Remark 2.2** ([forsman2026syntactic]), inserters: in `CAT`, the inserter of `F, G : C ⥤ D` is
the category of pairs `(c, Fc ⟶ Gc)` with its forgetful functor and the tautological
transformation. -/
theorem rem_2_2_ins {C D : Cat.{v, max u v}} (F G : C ⟶ D) :
    ∃ I : Inserter F G, I.pt = Cat.of (CategoryTheory.Inserter F.toFunctor G.toFunctor) ∧
      HEq I.u ((CategoryTheory.Inserter.proj F.toFunctor G.toFunctor).toCatHom) ∧
      HEq I.φ ((CategoryTheory.Inserter.τ F.toFunctor G.toFunctor).toCatHom₂) :=
  ⟨catInserter F G, rfl, HEq.rfl, HEq.rfl⟩

/-- **Remark 2.2** ([forsman2026syntactic]), equifiers: in `CAT`, the equifier of `η, θ : F ⟹ G` is
the full subcategory of objects `c` with `η_c = θ_c`. -/
theorem rem_2_2_equif {C D : Cat.{v, u}} {F G : C ⟶ D} (η θ : F ⟶ G) :
    ∃ E : Equifier η θ, E.pt = Cat.of (CategoryTheory.Equifier η.toNatTrans θ.toNatTrans) ∧
      HEq E.e ((CategoryTheory.Equifier.proj η.toNatTrans θ.toNatTrans).toCatHom) :=
  ⟨catEquifier η θ, rfl, HEq.rfl⟩

section Representables

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

/-- Helper: an equality in the inserter category determines its structure morphism up to
isomorphism on the base. -/
lemma ins_obj_eq {C : Type*} [Category C] {D : Type*} [Category D]
    {F G : C ⥤ D} {x₁ x₂ : C} {c₁ : F.obj x₁ ⟶ G.obj x₁} {c₂ : F.obj x₂ ⟶ G.obj x₂}
    (h : Ins.mk x₁ c₁ = (Ins.mk x₂ c₂ : Ins F G)) :
    c₁ = eqToHom congr(F.obj ($h).pt) ≫ c₂ ≫ eqToHom congr(G.obj ($h).pt).symm := by
  cases h
  simp

end Representables

section AccPIE

/-- **Example 2.3 (2)** ([forsman2026syntactic]), products: a small product of accessible categories
is accessible, and the projections are accessible functors. -/
theorem ex_2_3_2_prod {ι : Type w} (C : ι → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, IsAccessibleCategory.{w} (C i)] :
    IsAccessibleCategory.{w} (∀ i, C i) ∧
      ∀ i, Functor.IsAccessible.{w} (Pi.eval C i) :=
  ⟨CategoryTheory.Pi.isAccessibleCategory, fun i => CategoryTheory.Pi.isAccessible_eval i⟩

/-- **Example 2.3 (2)** ([forsman2026syntactic]), products, universal property in `ACC`: the functor
into a product induced by accessible functors is accessible; the `C i` and `X` need not be
accessible. -/
theorem ex_2_3_2_prod_lift {ι : Type w} (C : ι → Type u) [∀ i, Category.{v} (C i)]
    {X : Type u''} [Category.{v''} X] (g : ∀ i, X ⥤ C i) [∀ i, Functor.IsAccessible.{w} (g i)] :
    Functor.IsAccessible.{w} (Functor.pi' g) :=
  CategoryTheory.Pi.isAccessible_pi' g

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **Example 2.3 (2)** ([forsman2026syntactic]), inserters: the inserter of two accessible functors
between accessible categories is accessible, its forgetful functor is accessible, and the functor
into it induced by an accessible functor is accessible. -/
theorem ex_2_3_2_ins [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    (F G : C ⥤ D) [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] :
    IsAccessibleCategory.{w} (CategoryTheory.Inserter F G) ∧
      Functor.IsAccessible.{w} (CategoryTheory.Inserter.proj F G) ∧
      ∀ {X : Type u''} [Category.{v''} X] [IsAccessibleCategory.{w} X] (h : X ⥤ C)
        (α : h ⋙ F ⟶ h ⋙ G), Functor.IsAccessible.{w} h →
          Functor.IsAccessible.{w} (CategoryTheory.Inserter.lift h α) :=
  ⟨CategoryTheory.Inserter.isAccessibleCategory, CategoryTheory.Inserter.isAccessible_proj,
    fun h α hh => by have := hh; exact CategoryTheory.Inserter.isAccessible_lift h α⟩

/-- **Example 2.3 (2)** ([forsman2026syntactic]), equifiers. -/
theorem ex_2_3_2_equif [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    {F G : C ⥤ D} [Functor.IsAccessible.{w} F] [Functor.IsAccessible.{w} G] (η θ : F ⟶ G) :
    IsAccessibleCategory.{w} (CategoryTheory.Equifier η θ) ∧
      Functor.IsAccessible.{w} (CategoryTheory.Equifier.proj η θ) ∧
      ∀ {X : Type u''} [Category.{v''} X] [IsAccessibleCategory.{w} X] (h : X ⥤ C)
        (H : Functor.whiskerLeft h η = Functor.whiskerLeft h θ), Functor.IsAccessible.{w} h →
          Functor.IsAccessible.{w} (CategoryTheory.Equifier.lift h H) :=
  ⟨CategoryTheory.Equifier.isAccessibleCategory, CategoryTheory.Equifier.isAccessible_proj,
    fun h H hh => by have := hh; exact CategoryTheory.Equifier.isAccessible_lift h H⟩

end AccPIE

end UlmerBialgebras.Paper
