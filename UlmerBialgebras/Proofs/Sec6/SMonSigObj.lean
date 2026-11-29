module

public import UlmerBialgebras.Proofs.Sec6.SMonSigCalc

/-!
# The objects and morphisms of `M^σ` for a one-sorted signature over `Σ_SMon`

For a symmetric monoidal category `C`, viewed as the `Σ_SMon`-model `M = Loc.smonModel C`, and a
1-signature `σ` relative to `Σ_SMon` with a single sort, an object `z` of `M^σ` is an object of
`C` with one structure morphism for each function symbol, and a morphism of `M^σ` is a morphism of
`C` compatible with them. This file gives the accessors shared by the models of the one-sorted
signatures, the Hopf monoids and the comonoids over `Σ_SMon`:

* the underlying object `ob z` and the underlying morphism `bs f`, with `bs` functorial by `rfl`,
  and the morphisms of `M^σ` underlying identities and composites of `M^T` (`thy_comp_hom`);
* a morphism of `M^σ` (or of `M^T`) is determined by its underlying morphism (`bs_injective`,
  `thyHom_ext`);
* a morphism of `M^σ` built from a family of morphisms of `C` over the sorts, compatible with the
  structure morphisms at every function symbol (`sigHomMk`);
* two objects of `M^σ` with the same family of objects and the same structure morphisms are
  equal (`sigObj_ext`).

## Main results

* `UlmerBialgebras.Paper.Loc.SigCalc.ob`, `bs`: the underlying object and morphism.
* `UlmerBialgebras.Paper.Loc.SigCalc.bs_injective`, `thyHom_ext`: morphisms of `M^σ` and `M^T`
  are determined by their underlying morphisms.
* `UlmerBialgebras.Paper.Loc.SigCalc.sigHomMk`: a morphism of `M^σ` from a compatible family of
  morphisms of `C`.
* `UlmerBialgebras.Paper.Loc.SigCalc.sigObj_ext`: equality of objects of `M^σ`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Definitions 3.13 and 3.14
-/

@[expose] public section

universe v u

namespace UlmerBialgebras.Paper.Loc.SigCalc

open CategoryTheory SigEx

variable {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {sg : OneSig smonSig}

variable (C sg) in
/-- The category `M^T` of bialgebras of a theory `T` over `σ` in the `Σ_SMon`-model of `C`. -/
abbrev ThyObj (T : Theory sg) : Type (max u v) := ((smonModel C).thyObj sg T : Type (max u v))

/-- The morphism of `M^σ` underlying an identity of `M^T` is the identity. -/
@[simp] lemma thy_id_hom {T : Theory sg} (t : ThyObj C sg T) : (𝟙 t : t ⟶ t).hom = 𝟙 t.obj :=
  rfl

/-- The morphism of `M^σ` underlying a composite of `M^T` is the composite. -/
@[simp] lemma thy_comp_hom {T : Theory sg} {t t' t'' : ThyObj C sg T} (f : t ⟶ t')
    (g : t' ⟶ t'') : (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- Two objects of `M^σ` with the same family of objects and the same structure morphisms are
equal. -/
lemma sigObj_ext {z z' : SigObj C sg} (hpt : Ins.pt z = Ins.pt z')
    (hcell : Ins.cell z ≍ Ins.cell z') : z = z' := by
  cases z
  cases z'
  cases hpt
  cases hcell
  rfl

/-- A morphism of `M^σ`, built from a family `g` of morphisms of `C` over the sorts that is
compatible with the structure morphisms at every function symbol. -/
def sigHomMk {z z' : SigObj C sg} (g : Ins.pt z ⟶ Ins.pt z')
    (w : ∀ f, Ins.cell z f ≫ ((smonModel C).codCell sg).toFunctor.map g f =
      ((smonModel C).domCell sg).toFunctor.map g f ≫ Ins.cell z' f) : z ⟶ z' :=
  Ins.homMk g (funext w)

/-! ## One-sorted signatures -/

variable [Unique sg.Srt]

/-- The underlying object of `z ∈ M^σ`: its component at the sort of `σ`. -/
def ob (z : SigObj C sg) : C := Ins.pt z default

/-- The underlying morphism of `C` of a morphism of `M^σ`: its component at the sort of `σ`. -/
def bs {z z' : SigObj C sg} (f : z ⟶ z') : ob z ⟶ ob z' := f.hom default

/-- `bs` sends identities of `M^σ` to identities of `C`. -/
@[simp] lemma bs_id (z : SigObj C sg) : bs (𝟙 z) = 𝟙 (ob z) := rfl

/-- `bs` sends composites of `M^σ` to composites of `C`. -/
@[simp] lemma bs_comp {z z' z'' : SigObj C sg} (f : z ⟶ z') (g : z' ⟶ z'') :
    bs (f ≫ g) = bs f ≫ bs g := rfl

/-- A morphism of `M^σ` is determined by its underlying morphism of `C`. -/
@[ext] lemma bs_injective {z z' : SigObj C sg} {f g : z ⟶ z'} (h : bs f = bs g) : f = g := by
  apply Ins.hom_ext
  funext s
  obtain rfl : s = default := Unique.eq_default s
  exact h

/-- A morphism of `M^T` is determined by its underlying morphism of `C`. -/
lemma thyHom_ext {T : Theory sg} {t t' : ThyObj C sg T} {f g : t ⟶ t'}
    (h : bs f.hom = bs g.hom) : f = g :=
  ObjectProperty.hom_ext _ (bs_injective h)

/-- The underlying morphism of `sigHomMk g w` is the component of `g` at the sort. -/
@[simp] lemma bs_sigHomMk {z z' : SigObj C sg} (g : Ins.pt z ⟶ Ins.pt z') (w) :
    bs (sigHomMk g w : z ⟶ z') = g default := rfl

end UlmerBialgebras.Paper.Loc.SigCalc
