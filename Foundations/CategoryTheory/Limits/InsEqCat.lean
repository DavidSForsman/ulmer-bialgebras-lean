module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Foundations.CategoryTheory.Equifier.Basic
public import Foundations.CategoryTheory.Inserter.Lift

/-!
# Inserter and equifier categories

The 1-categorical PIE limits of *A Syntactic Approach to Ulmer's Bialgebras* (Remark 2.2),
used throughout Sections 4–7: for a parallel pair of functors `F, G : C ⥤ D` we introduce

* the inserter category `UlmerBialgebras.Ins F G`, whose objects are pairs `(x, φ : F x ⟶ G x)`,
  together with its forgetful functor `UlmerBialgebras.Ins.forget : Ins F G ⥤ C`;
* the equifier category `UlmerBialgebras.Equif η θ` of two natural transformations `η, θ : F ⟶ G`,
  the full subcategory of `C` on the objects where `η` and `θ` agree, with its forgetful
  functor `UlmerBialgebras.Equif.forget`.

Products are Mathlib's product of categories `∀ i, C i` with the projections
`CategoryTheory.Pi.eval`.

`Ins F G` is the same category as Mathlib's inserter `CategoryTheory.Inserter F G`
(`Mathlib/CategoryTheory/Inserter/Basic.lean`), up to a strict isomorphism of categories that
carries the forgetful functor and the universal 2-cell of each to those of the other.

We record the basic structural facts (faithfulness, fullness of the equifier inclusion,
and the strict lifting properties of objects and morphisms) which encode that these
categories really are the strict 2-dimensional limits in `CAT`.

## Main definitions

* `UlmerBialgebras.Ins`: the inserter category of `F, G : C ⥤ D`, with objects `(x, φ : F x ⟶ G x)`.
* `UlmerBialgebras.Ins.forget`, `UlmerBialgebras.Ins.liftFunctor`: its forgetful functor to `C` and
  the functor into it induced by `h : X ⥤ C` and `α : h ⋙ F ⟶ h ⋙ G`.
* `UlmerBialgebras.Equif`: the equifier of `η, θ : F ⟶ G`, the full subcategory where `η` and `θ`
  agree.
* `UlmerBialgebras.Equif.forget`, `UlmerBialgebras.Equif.liftFunctor`: its inclusion into `C` and
  the induced functors into it.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definition 2.1 and Remark 2.2
* [S. Lack, *A 2-Categories Companion*][lack2CategoriesCompanion2010]
* [G. J. Bird, G. M. Kelly, A. J. Power, R. Street,
  *Flexible limits for 2-categories*][birdFlexibleLimits2categories1989]
-/

@[expose] public section

universe v v' u u'

namespace UlmerBialgebras

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-! ## The inserter category -/

/-! The names `Ins` and `Equif` and their API, as aliases of Mathlib's `CategoryTheory.Inserter`
and of `CategoryTheory.Equifier`. -/

/-- The inserter category of `F, G : C ⥤ D`: Mathlib's `CategoryTheory.Inserter F G`. -/
abbrev Ins (F G : C ⥤ D) := CategoryTheory.Inserter F G

namespace Ins

variable {F G : C ⥤ D}

/-- The object of the inserter with underlying object `pt` and structure morphism `cell`. -/
abbrev mk (pt : C) (cell : F.obj pt ⟶ G.obj pt) : Ins F G :=
  CategoryTheory.Inserter.mk (obj := pt) cell

/-- The underlying object: the field `obj` of `CategoryTheory.Inserter`. -/
abbrev pt (x : Ins F G) : C := x.obj

/-- The structure morphism: `CategoryTheory.Inserter.hom`. -/
abbrev cell (x : Ins F G) : F.obj x.pt ⟶ G.obj x.pt := x.hom

/-- The morphisms of the inserter. -/
abbrev Hom (x y : Ins F G) := x ⟶ y

/-- A morphism from one of the underlying objects compatible with the structure morphisms, with
the old orientation of the square (`Inserter.Hom.mk` takes it reversed). -/
abbrev homMk {x y : Ins F G} (base : x.pt ⟶ y.pt)
    (w : x.cell ≫ G.map base = F.map base ≫ y.cell) : x ⟶ y :=
  ⟨base, w.symm⟩

/-- The underlying morphism: `CategoryTheory.Inserter.Hom.hom`. -/
abbrev Hom.base {x y : Ins F G} (f : x ⟶ y) : x.pt ⟶ y.pt := f.hom

/-- The compatibility of a morphism with the structure morphisms, `Inserter.comm` reversed. -/
lemma Hom.w {x y : Ins F G} (f : x ⟶ y) : x.cell ≫ G.map f.hom = F.map f.hom ≫ y.cell :=
  f.comm.symm

/-- The underlying morphism of an identity is the identity. -/
@[simp] lemma id_base (x : Ins F G) : (𝟙 x : x ⟶ x).hom = 𝟙 x.pt := rfl

/-- The underlying morphism of a composite: `CategoryTheory.Inserter.comp_hom`. -/
@[simp] lemma comp_base {x y z : Ins F G} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- `CategoryTheory.Inserter.hom_ext`. -/
lemma hom_ext {x y : Ins F G} {f g : x ⟶ y} (h : f.hom = g.hom) : f = g :=
  CategoryTheory.Inserter.hom_ext h

/-- Deprecated alias of `CategoryTheory.Inserter.hom_ext`. -/
lemma Hom.ext {x y : Ins F G} {f g : x ⟶ y} (h : f.hom = g.hom) : f = g :=
  hom_ext h

/-- Morphisms are equal exactly when their underlying morphisms are. -/
lemma Hom.ext_iff {x y : Ins F G} {f g : x ⟶ y} : f = g ↔ f.hom = g.hom :=
  ⟨fun h ↦ h ▸ rfl, hom_ext⟩

/-- The forgetful functor: `CategoryTheory.Inserter.proj`. -/
abbrev forget (F G : C ⥤ D) : Ins F G ⥤ C := CategoryTheory.Inserter.proj F G

/-- `CategoryTheory.Inserter.proj_obj`. -/
lemma forget_obj (x : Ins F G) : (forget F G).obj x = x.pt := rfl

/-- `CategoryTheory.Inserter.proj_map`. -/
@[simp] lemma forget_map {x y : Ins F G} (f : x ⟶ y) : (forget F G).map f = f.hom := rfl

/-- The universal 2-cell: `CategoryTheory.Inserter.τ`. -/
abbrev cellNat (F G : C ⥤ D) : forget F G ⋙ F ⟶ forget F G ⋙ G := CategoryTheory.Inserter.τ F G

/-- The functor into the inserter: `CategoryTheory.Inserter.lift`. -/
abbrev liftFunctor {X : Type*} [Category X] (h : X ⥤ C) (α : h ⋙ F ⟶ h ⋙ G) : X ⥤ Ins F G :=
  CategoryTheory.Inserter.lift h α

/-- The object component of the lift. -/
@[simp] lemma liftFunctor_obj {X : Type*} [Category X] (h : X ⥤ C) (α : h ⋙ F ⟶ h ⋙ G)
    (x : X) : (liftFunctor h α).obj x = Ins.mk (h.obj x) (α.app x) := rfl

/-- `CategoryTheory.Inserter.eqToHom_hom`. -/
lemma eqToHom_base {x y : Ins F G} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg Ins.pt h) :=
  CategoryTheory.Inserter.eqToHom_hom h

/-- `CategoryTheory.Inserter.obj_ext`. -/
lemma obj_ext {x y : Ins F G} (h : x.pt = y.pt)
    (h' : x.cell = eqToHom (by rw [h]) ≫ y.cell ≫ eqToHom (by rw [h])) : x = y :=
  CategoryTheory.Inserter.obj_ext h h'

end Ins

end UlmerBialgebras

/-! The old field names, on Mathlib's inserter itself, so that the field notation `x.pt`, `x.cell`,
`f.base` and `f.w` keeps working where Lean sees `CategoryTheory.Inserter`. -/

namespace CategoryTheory.Inserter

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F G : C ⥤ D}

/-- Alias of the field `obj` of `CategoryTheory.Inserter`. -/
abbrev pt (x : Inserter F G) : C := x.obj

/-- Alias of `CategoryTheory.Inserter.hom` on objects. -/
abbrev cell (x : Inserter F G) : F.obj x.obj ⟶ G.obj x.obj := x.hom

/-- Alias of `CategoryTheory.Inserter.Hom.hom`. -/
abbrev Hom.base {x y : Inserter F G} (f : Inserter.Hom x y) : x.obj ⟶ y.obj := f.hom

/-- The commutativity equation `CategoryTheory.Inserter.Hom.comm` with the sides swapped. -/
lemma Hom.w {x y : Inserter F G} (f : Inserter.Hom x y) :
    x.hom ≫ G.map f.hom = F.map f.hom ≫ y.hom :=
  f.comm.symm

end CategoryTheory.Inserter

namespace UlmerBialgebras

open CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- The property of an object of equifying `η` and `θ`: `CategoryTheory.Equifier.objectProperty`. -/
abbrev equifProp {F G : C ⥤ D} (η θ : F ⟶ G) : ObjectProperty C :=
  CategoryTheory.Equifier.objectProperty η θ

/-- The equifier of `η, θ : F ⟶ G`: `CategoryTheory.Equifier η θ`. -/
abbrev Equif {F G : C ⥤ D} (η θ : F ⟶ G) := CategoryTheory.Equifier η θ

namespace Equif

variable {F G : C ⥤ D} {η θ : F ⟶ G}

/-- The forgetful functor: `CategoryTheory.Equifier.proj`. -/
abbrev forget (η θ : F ⟶ G) : Equif η θ ⥤ C := CategoryTheory.Equifier.proj η θ

/-- The functor into the equifier: `CategoryTheory.Equifier.lift`. -/
@[simps]
def liftFunctor {X : Type*} [Category X] (h : X ⥤ C)
    (H : Functor.whiskerLeft h η = Functor.whiskerLeft h θ) : X ⥤ Equif η θ where
  obj x := ⟨h.obj x, congr_app H x⟩
  map f := ⟨h.map f⟩

end Equif

end UlmerBialgebras
