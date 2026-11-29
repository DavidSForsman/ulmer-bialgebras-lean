module

public import UlmerBialgebras.Proofs.Sec6.ExtrasTheoryMorphism
public import Foundations.CategoryTheory.UniversalAlgebra.HomModel

/-!
# Relabelling the sorts and function symbols of a language

Let `L` be a many-sorted language, and `e : L.Sorts ≃ S'`, `g : L.Functions ≃ F'` bijections onto
types in other universes. The language `L.relabel e g` has sorts `S'` and function symbols `F'`,
with the arities and sorts of `L` carried along `e` and `g`. Each symbol `f` of `L` is the symbol
`g f` of the relabelled language (`MSLanguage.relabelMorphism`), and an equational theory `T`
over `L` translates to `T.relabel e g`. The functor induced on models,
`(T.relabel e g).ModelCat C ⥤ T.ModelCat C`, is an equivalence (`MSLanguage.relabelEquiv`).

With `e` and `g` the bijections onto `Shrink`, this moves a language whose sorts and function
symbols are `w`-small into `Type w`, without changing its categories of models
(`MSLanguage.shrinkEquiv`).

## Main results

* `UlmerBialgebras.Paper.MSLanguage.relabelEquiv`: the equivalence
  `(T.relabel e g).ModelCat C ≌ T.ModelCat C`.
* `UlmerBialgebras.Paper.MSLanguage.shrinkEquiv`: the same for `Shrink`, a language in `Type w`.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapters 1 and 14
-/

@[expose] public section

universe v u u₁ u₂ u₃ u₄ w

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

namespace MSLanguage

variable (L : MSLanguage.{u₁, u₂}) {S' : Type u₃} {F' : Type u₄} (e : L.Sorts ≃ S')
  (g : L.Functions ≃ F')

/-- **The relabelled language**: sorts `S'` and function symbols `F'`, the symbol `f'` having the
arity and sorts of `g.symm f'`, carried along `e`. -/
def relabel : MSLanguage.{u₃, u₄} where
  Sorts := S'
  Functions := F'
  arity f := L.arity (g.symm f)
  argSorts f i := e (L.argSorts (g.symm f) i)
  resSort f := e (L.resSort (g.symm f))

/-- The term `f'(x₀, …)` of the relabelled language, typed by a symbol `x` of `L` with
`g.symm f' = x`. -/
def relabelTerm (x : L.Functions) (f : F') (h : g.symm f = x) :
    (L.relabel e g).Term (fun i : Fin (L.arity x) => e (L.argSorts x i)) (e (L.resSort x)) := by
  subst h
  exact Term.func (L := L.relabel e g) f fun i => .var i

/-- **The relabelling morphism** `L → L.relabel e g`: sorts along `e`, and the symbol `f` to the
symbol `g f`. -/
def relabelMorphism : LangMorphism L (L.relabel e g) where
  sortMap := e
  funMap x := L.relabelTerm e g x (g x) (g.symm_apply_apply x)

variable {L}

/-- **The relabelled theory**: the translation of the equations of `T`. -/
def Theory.relabel (T : L.Theory) : (L.relabel e g).Theory :=
  (L.relabelMorphism e g).translateEquation '' T

/-- The relabelling morphism, as a morphism of theories `T → T.relabel e g`. -/
def relabelTheoryMorphism (T : L.Theory) : TheoryMorphism T (T.relabel e g) :=
  TheoryMorphism.ofMem (L.relabelMorphism e g) fun φ hφ => ⟨φ, hφ, rfl⟩

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

section Realize

variable {M : S' → C} [(L.relabel e g).Structure M]

/-- The realization of `relabelTerm` is the interpretation of the symbol. -/
lemma realize_relabelTerm (x : L.Functions) (f : F') (h : g.symm f = x) :
    HEq ((L.relabelTerm e g x f h).realize M) (funMap (L := L.relabel e g) (M := M) f) := by
  subst h
  exact heq_of_eq ((Pi.lift_π =≫ _).trans (Category.id_comp _))

/-- The reindexed structure interprets `g.symm f'` as `f'`. -/
lemma reindex_funMap (f : F') :
    @funMap L C _ _ (fun s => M (e s)) ((L.relabelMorphism e g).reindexStructure M) (g.symm f) =
      funMap (L := L.relabel e g) (M := M) f := by
  obtain ⟨f₁, h⟩ : ∃ f₁, g f₁ = f := ⟨_, g.apply_symm_apply f⟩
  subst h
  refine eq_of_heq ((realize_relabelTerm e g _ _ _).trans ?_)
  rw [g.apply_symm_apply]
  exact HEq.rfl

end Realize

section Iso

variable {L' : MSLanguage.{u₁, u₂}} {M N : L'.Sorts → C} [L'.Structure M] [L'.Structure N]

/-- The inverse of a homomorphism whose components are isomorphisms. -/
noncomputable def Hom.inv (ι : L'.Hom M N) [∀ s, IsIso (ι.toFun s)] : L'.Hom N M where
  toFun s := CategoryTheory.inv (ι.toFun s)
  map_fun' f := by
    rw [IsIso.comp_inv_eq, Category.assoc, ι.map_fun', ← Category.assoc, Limits.Pi.map_comp_map]
    simp

/-- A homomorphism of models whose components are isomorphisms is an isomorphism. -/
lemma isIso_of_toFun {T : L'.Theory} {A B : T.ModelCat C} (ι : A ⟶ B)
    [∀ s, IsIso (Hom.toFun ι s)] : IsIso ι :=
  ⟨Hom.inv ι, Hom.ext (funext fun s => IsIso.hom_inv_id (Hom.toFun ι s)),
    Hom.ext (funext fun s => IsIso.inv_hom_id (Hom.toFun ι s))⟩

end Iso

section Equivalence

variable (T : L.Theory)

variable (C) in
/-- **The functor induced by relabelling**, `(T.relabel e g).ModelCat C ⥤ T.ModelCat C`. -/
noncomputable abbrev relabelFunctor : (T.relabel e g).ModelCat C ⥤ T.ModelCat C :=
  (relabelTheoryMorphism e g T).modelFunctor C

/-- A family of morphisms over `S'` from one over `L.Sorts`, through `e.symm`. -/
def relabelFun {P Q : S' → C} (k : ∀ s, P (e s) ⟶ Q (e s)) (s' : S') : P s' ⟶ Q s' :=
  eqToHom (by rw [e.apply_symm_apply]) ≫ k (e.symm s') ≫ eqToHom (by rw [e.apply_symm_apply])

omit [HasFiniteProducts C] in
/-- `relabelFun` at `e s` is the component at `s`. -/
lemma relabelFun_apply {P Q : S' → C} (k : ∀ s, P (e s) ⟶ Q (e s)) (s : L.Sorts) :
    relabelFun e k (e s) = k s := by
  have key : ∀ y (_ : y = s) (p₁ : P (e s) = P (e y)) (p₂ : Q (e y) = Q (e s)),
      eqToHom p₁ ≫ k y ≫ eqToHom p₂ = k s := by
    rintro y rfl p₁ p₂
    simp
  exact key _ (e.symm_apply_apply s) _ _

instance : (relabelFunctor e g C T).Faithful where
  map_injective {_ _} {k₁ k₂} h := Hom.ext (funext fun s' => by
    obtain ⟨s, rfl⟩ := e.surjective s'
    exact congrFun (Hom.ext_iff.1 h) s)

instance : (relabelFunctor e g C T).Full where
  map_surjective {A B} k := by
    refine ⟨⟨relabelFun e k.toFun, fun f => ?_⟩, Hom.ext (funext (relabelFun_apply e k.toFun))⟩
    have h₁ : relabelFun e k.toFun ((L.relabel e g).resSort f) = k.toFun (L.resSort (g.symm f)) :=
      relabelFun_apply e k.toFun _
    have h₂ : (fun i => relabelFun e k.toFun ((L.relabel e g).argSorts f i)) =
        fun i => k.toFun (L.argSorts (g.symm f) i) :=
      funext fun i => relabelFun_apply e k.toFun _
    rw [h₁, h₂]
    exact (((reindex_funMap (M := A.Carrier) e g f).symm =≫ _).trans (k.map_fun' (g.symm f))).trans
      (_ ≫= reindex_funMap (M := B.Carrier) e g f)

variable {T} (A : T.ModelCat C)

/-- The objects of `A` at `e.symm (e s)` and at `s` agree. -/
lemma relabel_carrier_eq (s : L.Sorts) : A.Carrier (e.symm (e s)) = A.Carrier s := by
  rw [e.symm_apply_apply]

/-- The relabelled structure on `A.Carrier ∘ e.symm`: the symbol `f'` is `g.symm f'`, conjugated
by `relabel_carrier_eq`. -/
@[implicit_reducible]
noncomputable def relabelStructure : (L.relabel e g).Structure fun s' => A.Carrier (e.symm s') :=
  ⟨fun f => Limits.Pi.map (fun i => eqToHom (relabel_carrier_eq e A (L.argSorts (g.symm f) i))) ≫
    funMap (M := A.Carrier) (g.symm f) ≫ eqToHom (relabel_carrier_eq e A _).symm⟩

/-- The interpretation of `f'` in `relabelStructure`. -/
lemma relabelStructure_funMap (f : F') :
    @funMap _ C _ _ _ (relabelStructure e g A) f =
      Limits.Pi.map (fun i => eqToHom (relabel_carrier_eq e A (L.argSorts (g.symm f) i))) ≫
        funMap (M := A.Carrier) (g.symm f) ≫ eqToHom (relabel_carrier_eq e A _).symm :=
  rfl

/-- The relabelled structure on `A.Carrier ∘ e.symm`, reindexed along `e`. -/
@[implicit_reducible]
noncomputable def relabelReindex : L.Structure fun s => A.Carrier (e.symm (e s)) :=
  @LangMorphism.reindexStructure _ _ C _ _ (L.relabelMorphism e g)
    (fun s' => A.Carrier (e.symm s')) (relabelStructure e g A)

/-- The comparison `A.Carrier ∘ e.symm ∘ e → A.Carrier`, a homomorphism for the reindexed
relabelled structure. -/
noncomputable def relabelComparison :
    @Hom L C _ _ (fun s => A.Carrier (e.symm (e s))) (relabelReindex e g A) A.Carrier _ :=
  letI := relabelStructure e g A
  letI := relabelReindex e g A
  { toFun s := eqToHom (relabel_carrier_eq e A s)
    map_fun' x := by
      have key : ∀ (f : F') (h : g.symm f = x),
          (L.relabelTerm e g x f h).realize (fun s' => A.Carrier (e.symm s')) ≫
            eqToHom (relabel_carrier_eq e A _) =
          Limits.Pi.map (fun i => eqToHom (relabel_carrier_eq e A _)) ≫ funMap x := by
        rintro f rfl
        refine (eq_of_heq (realize_relabelTerm e g _ f rfl) =≫ _).trans ?_
        rw [relabelStructure_funMap]
        simp
      exact key _ _ }

/-- The components of `relabelComparison` are `eqToHom`s. -/
lemma relabelComparison_toFun (s : L.Sorts) :
    @Hom.toFun L C _ _ _ (relabelReindex e g A) A.Carrier _ (relabelComparison e g A) s =
      eqToHom (relabel_carrier_eq e A s) :=
  rfl

/-- The reindexed relabelled structure is a model of `T`, through `relabelComparison`. -/
lemma relabelReindex_model :
    @Theory.Model L C _ _ (fun s => A.Carrier (e.symm (e s))) (relabelReindex e g A) T :=
  @Theory.Model.of_hom_mono L C _ _ _ A.Carrier (relabelReindex e g A) _ T
    (relabelComparison e g A) (fun s => by
      rw [relabelComparison_toFun]
      infer_instance) _

/-- **The relabelled model** of `T.relabel e g` on `A.Carrier ∘ e.symm`. -/
noncomputable def relabelModel : (T.relabel e g).ModelCat C :=
  letI := relabelStructure e g A
  { Carrier := fun s' => A.Carrier (e.symm s')
    is_model := ⟨by
      rintro _ ⟨φ, hφ, rfl⟩
      have h := (relabelReindex_model e g A).realize_of_mem φ hφ
      rw [Equation.realize_iff] at h ⊢
      exact ((LangMorphism.realize_translate (L.relabelMorphism e g) _ φ.lhs).trans h).trans
        (LangMorphism.realize_translate (L.relabelMorphism e g)
          (fun s' => A.Carrier (e.symm s')) φ.rhs).symm⟩ }

instance : (relabelFunctor e g C T).EssSurj where
  mem_essImage A := by
    let ι : (relabelFunctor e g C T).obj (relabelModel e g A) ⟶ A := relabelComparison e g A
    have : ∀ s, IsIso (Hom.toFun ι s) := fun s =>
      inferInstanceAs (IsIso (eqToHom (relabel_carrier_eq e A s)))
    have := isIso_of_toFun ι
    exact ⟨relabelModel e g A, ⟨asIso ι⟩⟩

instance : (relabelFunctor e g C T).IsEquivalence where

variable (C T) in
/-- **Relabelling a language does not change its models**: the functor induced by the relabelling
morphism is an equivalence `(T.relabel e g).ModelCat C ≌ T.ModelCat C`. -/
noncomputable def relabelEquiv : (T.relabel e g).ModelCat C ≌ T.ModelCat C :=
  (relabelFunctor e g C T).asEquivalence

end Equivalence

section Shrink

variable (L) [Small.{w} L.Sorts] [Small.{w} L.Functions]

/-- **The shrunk language**: `L` relabelled onto `Shrink.{w} L.Sorts` and
`Shrink.{w} L.Functions`, a language in `Type w`. -/
noncomputable def shrink : MSLanguage.{w, w} :=
  L.relabel (equivShrink L.Sorts) (equivShrink L.Functions)

variable {L}

/-- The theory `T` over the shrunk language. -/
noncomputable def Theory.shrink (T : L.Theory) : L.shrink.Theory :=
  T.relabel (equivShrink L.Sorts) (equivShrink L.Functions)

variable (C) in
/-- **Shrinking a language does not change its models**: for a language whose sorts and function
symbols are `w`-small, `T.shrink.ModelCat C ≌ T.ModelCat C`. -/
noncomputable def shrinkEquiv (T : L.Theory) : T.shrink.ModelCat C ≌ T.ModelCat C :=
  relabelEquiv (equivShrink L.Sorts) (equivShrink L.Functions) C T

end Shrink

end MSLanguage

end UlmerBialgebras.Paper
