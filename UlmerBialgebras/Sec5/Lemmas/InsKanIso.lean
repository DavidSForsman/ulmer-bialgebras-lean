module

public import UlmerBialgebras.Sec5.Lemmas.InsKanAbstract

/-!
# Lemma 5.6: extensions into `Ins(f, id)` as algebras of the pushout endofunctor

Let `N` be an inserter of `f : c ⟶ c` and `𝟙 c`, let `X ←k— I —d→ N.pt` be a span, and let
`e₁ = (l₁, η₁)` and `e₂ = (l₂, η₂)` be initial extensions of `A = u d` and of `f A` along `k`.
For `H = LeftExt.pushoutStep k (φ d) e₁ e₂`, the composite

  `LE(d, k) ≅ Ins(f_*, α^*) ≅ Alg(H)`

is an isomorphism of categories over `LE(A, k)`
(`UlmerBialgebras.Paper.AbsKan.exists_leftExt_iso_algebra_pushoutStep`), in any bicategory:

* the first factor is Lemma 4.6 (2) for `Ins(f, id)`, `AbsKan.toIns`, with
  `α^* = LeftExt.pull k (φ d)`;
* the second transposes the structure maps along the relative adjunction `H ⊣_{f_*} α^*`
  (`AbsKan.stepRel`, `Internal.insToAlgebra`).

As a relative left adjoint, `H` preserves the colimits that `f_*` preserves, among them the
connected colimits that exist in `K(X, c)` and are preserved by `K(X, f)`.

## Main results

* `UlmerBialgebras.Paper.AbsKan.exists_leftExt_iso_algebra_pushoutStep`: Lemma 5.6, a functor
  `LE(d, k) ⥤ Alg(H)` that is bijective on objects, full and faithful and lies over `LE(u d, k)`,
  and `H` preserves the connected colimits whose underlying colimits exist and are preserved by
  `postcomp X f`.
* `UlmerBialgebras.Paper.AbsKan.Internal.insToAlgebra`: for an `F`-relative left adjoint `L` of `G`,
  the functor `Ins F G ⥤ Alg(L)` transposing the structure maps.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Lemma 4.6 (2) and Lemma 5.6
* [G. M. Kelly, *A unified treatment of transfinite constructions for free algebras, free
  monoids, colimits, associated sheaves, and so on*][kellyUnifiedTreatmentTransfinite1980]
-/

@[expose] public section

universe u v w u' v'

open scoped CategoryTheory.Bicategory

namespace UlmerBialgebras.Paper.AbsKan

open CategoryTheory Limits

variable {Obj : Type u} [Bicategory.{w, v} Obj]

namespace Internal

section Generic

variable {C : Type*} [Category C] {D : Type*} [Category D] {F G : C ⥤ D}

variable {L : C ⥤ C} (ra : RelLeftAdjoint F G L)

/-- Transposing the structure maps along an `F`-relative left adjoint `L` of `G`: the
isomorphism of categories `Ins(F, G) ≅ Alg(L)` over `C`. -/
@[simps, reducible]
def insToAlgebra : Ins F G ⥤ Endofunctor.Algebra L where
  obj x := ⟨x.pt, (ra.homEquiv x.pt x.pt).symm x.cell⟩
  map {x y} g := ⟨g.base, by
    rw [← ra.homEquiv_symm_naturality_left, ← ra.homEquiv_symm_naturality_right, g.w]⟩

/-- `insToAlgebra : Ins(F, G) ⥤ Alg(L)` is bijective on objects; the inverse transposes back
along the relative adjunction. -/
lemma insToAlgebra_obj_bijective : Function.Bijective (insToAlgebra ra).obj :=
  Function.bijective_iff_has_inverse.mpr ⟨fun A => Ins.mk A.a (ra.homEquiv A.a A.a A.str),
    fun x => by cases x; simp [Ins.mk, Ins.pt, Ins.cell], fun ⟨a, s⟩ => by
      simp [Ins.mk, Ins.pt, Ins.cell]⟩

/-- `insToAlgebra : Ins(F, G) ⥤ Alg(L)` is faithful. -/
instance : (insToAlgebra ra).Faithful where
  map_injective h := Ins.hom_ext (congr(Endofunctor.Algebra.Hom.f $(h)))

/-- `insToAlgebra : Ins(F, G) ⥤ Alg(L)` is full. -/
instance : (insToAlgebra ra).Full where
  map_surjective {_ _} g := ⟨Ins.homMk g.f (ra.isHom_of_cellT g.f g.h.symm), rfl⟩

end Generic

end Internal

open Internal

/-- **Lemma 5.6** ([forsman2026syntactic]), the isomorphism `LE(d, k) ≅ Alg(H)` over `LE(u d, k)`
and the preservation of connected colimits by `H`. -/
theorem exists_leftExt_iso_algebra_pushoutStep {c : Obj} (f : c ⟶ c) (Ins : Inserter f (𝟙 c))
    {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ Ins.pt) [HasPushouts (X ⟶ c)]
    (e₁ : LeftExt k (d ≫ Ins.u)) (he₁ : IsInitial e₁)
    (e₂ : LeftExt k ((d ≫ Ins.u) ≫ f)) (he₂ : IsInitial e₂) :
    (∃ F : LeftExt k d ⥤ Endofunctor.Algebra (LeftExt.pushoutStep k (Ins.phiAtId d) e₁ he₂),
      Function.Bijective F.obj ∧ F.Full ∧ F.Faithful ∧
        F ⋙ Endofunctor.Algebra.forget _ =
          Bicategory.LeftExtension.whiskering (f := k) (g := d) Ins.u) ∧
    ∀ {J : Type u'} [Category.{v'} J] [IsConnected J] (W : J ⥤ LeftExt k (d ≫ Ins.u)),
      HasColimit (W ⋙ LeftExt.forget k (d ≫ Ins.u)) →
        PreservesColimit (W ⋙ LeftExt.forget k (d ≫ Ins.u)) (postcomp X f) →
          PreservesColimit W (LeftExt.pushoutStep k (Ins.phiAtId d) e₁ he₂) := by
  let ra := stepRel k (Ins.phiAtId d) e₁ he₁ he₂
  refine ⟨⟨toIns Ins k d ⋙ insToAlgebra ra,
    (insToAlgebra_obj_bijective ra).comp (toIns_obj_bijective Ins k d), inferInstance,
    inferInstance, rfl⟩, ?_⟩
  intro J _ _ W hW hf
  have := push_preservesColimit k W f
  exact ra.preservesColimit W

end UlmerBialgebras.Paper.AbsKan
