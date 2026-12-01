module

public import UlmerBialgebras.Implicit.FirstOrderSemantics
public import UlmerBialgebras.Implicit.TheoryMorphism
public import UlmerBialgebras.Implicit.DefsAlgTranslations

/-!
# Mathlib's single-sorted languages: the isomorphism of categories of models

For a single-sorted algebraic Mathlib language `L'` and an equational theory `T` over
`MSLanguage.ofLanguage L'`, the bridges `ofLanguage_model_iff` and `ofLanguage_isHom_iff` say
that the models of `T` in `Type w` and their homomorphisms are Mathlib's models of
`T.toFOTheory` and Mathlib's homomorphisms. This file makes them an isomorphism of categories
`T.ModelCat (Type w) ≅ FOModelCat L' T.toFOTheory`, over `Type w`.

## Main results

* `UlmerBialgebras.Paper.UniversalAlgebra.ofLanguage_modelCat_iso`: the isomorphism of
  categories, as a pair of mutually inverse functors that commute with the forgetful functors.

## References

* [J. Adámek, J. Rosický, E. M. Vitale, *Algebraic Theories*][Adamek-Rosicky-Vitale],
  Chapters 1 and 14
-/

@[expose] public section

universe w uF uR

namespace UlmerBialgebras.Paper.UniversalAlgebra

open CategoryTheory Limits MSLanguage FirstOrder

variable {L' : FirstOrder.Language.{uF, uR}}

section General

/-- Two first-order models on the same carrier with equal structures are equal. -/
lemma foModelCat_mk_eq {T : L'.Theory} {X : Type w} (s₁ s₂ : L'.Structure X) (h : s₁ = s₂)
    (m₁ m₂) : @FOModelCat.mk _ T X s₁ m₁ = @FOModelCat.mk _ T X s₂ m₂ := by
  subst h
  rfl

/-- Mathlib homomorphisms commute with the interpretation of `ofStructure`. -/
lemma ofML_map_fun {N N' : Type w} [L'.Structure N] [L'.Structure N'] (h : L'.Hom N N')
    (f : (ofLanguage L').Functions) :
    funMap (M := fun _ : Unit => N) f ≫ TypeCat.ofHom h =
      Limits.Pi.map (fun _ => TypeCat.ofHom h) ≫ funMap (M := fun _ : Unit => N') f :=
  (funMap_comm_iff f h).2 fun x => h.map_fun' f.2 x

variable (T : (ofLanguage L').Theory)

/-- A morphism of first-order models as a function. -/
abbrev foApp {A B : FOModelCat.{w} L' (Theory.toFOTheory T)} (f : A ⟶ B) :
    A.Carrier → B.Carrier :=
  (show L'.Hom A.Carrier B.Carrier from f)

/-- Two morphisms of first-order models are equal if their functions agree. -/
lemma foApp_ext {A B : FOModelCat.{w} L' (Theory.toFOTheory T)} {f g : A ⟶ B}
    (h : ∀ x, foApp T f x = foApp T g x) : f = g :=
  DFunLike.ext (F := L'.Hom A.Carrier B.Carrier) _ _ h

/-- The function of a composite of morphisms of first-order models is the composite of their
functions. -/
lemma foApp_comp {A B D : FOModelCat.{w} L' (Theory.toFOTheory T)} (f : A ⟶ B) (g : B ⟶ D)
    (x : A.Carrier) : foApp T (f ≫ g) x = foApp T g (foApp T f x) := rfl

/-- The function of an `eqToHom` between first-order models is a cast. -/
lemma foApp_eqToHom {A B : FOModelCat.{w} L' (Theory.toFOTheory T)} (h : A = B)
    (x : A.Carrier) : foApp T (eqToHom h) x = cast (congrArg FOModelCat.Carrier h) x := by
  subst h
  rfl

end General

variable [L'.IsAlgebraic]


/-- The Mathlib `L'`-structure on the value at the one sort of an `ofLanguage L'`-structure:
`funMap` precomposed with `(Fin n → M) ≅ ∏ᶜ`. -/
@[implicit_reducible]
noncomputable def mlStructure (M : Unit → Type w) [(ofLanguage L').Structure (C := Type w) M] :
    L'.Structure (M ()) where
  funMap {n} f x := MSLanguage.Structure.funMap (L := ofLanguage L') (C := Type w) (M := M)
    (⟨n, f⟩ : Σ n, L'.Functions n) ((Types.productIso.{0, w} fun _ : Fin n => M ()).inv x)
  RelMap r := isEmptyElim r

/-- The function symbols of `mlStructure M` are those of `M`, precomposed with
`(Types.productIso _).inv`. -/
lemma mlStructure_funMap (M : Unit → Type w) [(ofLanguage L').Structure (C := Type w) M] {n : ℕ}
    (f : L'.Functions n) (x : Fin n → M ()) :
    @FirstOrder.Language.Structure.funMap L' (M ()) (mlStructure M) n f x =
      MSLanguage.Structure.funMap (L := ofLanguage L') (C := Type w) (M := M)
        (⟨n, f⟩ : Σ n, L'.Functions n) ((Types.productIso.{0, w} fun _ : Fin n => M ()).inv x) :=
  rfl

/-- `ofStructure` undoes `mlStructure`. -/
lemma ofStructure_mlStructure (M : Unit → Type w) [s : (ofLanguage L').Structure (C := Type w) M] :
    @ofStructure L' (M ()) (mlStructure M) = s := by
  obtain ⟨F⟩ := s
  exact congrArg Structure.mk (funext fun f =>
    ConcreteCategory.hom_ext _ _ fun p =>
      congrArg (F f) (Iso.hom_inv_id_apply (Types.productIso.{0, w} fun _ : Fin f.1 => M ()) p))

/-- `mlStructure` undoes `ofStructure`. -/
lemma mlStructure_ofStructure (N : Type w) [s : L'.Structure N] :
    @mlStructure L' _ (fun _ : Unit => N) (@ofStructure L' N s) = s := by
  obtain ⟨F, R⟩ := s
  refine FirstOrder.Language.Structure.ext ?_ ?_
  · funext n f x
    exact congrArg (F f) (Iso.inv_hom_id_apply (Types.productIso.{0, w} fun _ : Fin n => N) x)
  · funext n r
    exact isEmptyElim r

/-- A product of maps applied to the tuple of `x` is the tuple of `g ∘ x`. -/
lemma piMap_productIso_inv {n : ℕ} {M N : Type w} (g : M → N) (x : Fin n → M) :
    Limits.Pi.map (fun _ => TypeCat.ofHom g)
        ((Types.productIso.{0, w} fun _ : Fin n => M).inv x) =
      (Types.productIso.{0, w} fun _ : Fin n => N).inv (g ∘ x) := by
  conv_rhs => rw [← Iso.inv_hom_id_apply (Types.productIso.{0, w} fun _ : Fin n => M) x,
    ← productIso_hom_piMap, Iso.hom_inv_id_apply]

variable (T : (ofLanguage L').Theory)

/-- A model of `T` in `Type w` is a Mathlib model of `T.toFOTheory`. -/
lemma mlStructure_model (A : T.ModelCat (Type w)) :
    @FirstOrder.Language.Theory.Model L' (A.Carrier ()) (mlStructure (L' := L') A.Carrier)
      (Theory.toFOTheory T) := by
  let _ := mlStructure (L' := L') A.Carrier
  refine (ofLanguage_model_iff (L' := L') T (A.Carrier ())).2 ?_
  have h := ofStructure_mlStructure (L' := L') A.Carrier
  have hm := A.is_model
  rw [← h] at hm
  exact hm

/-- A homomorphism of models of `T`, as a Mathlib homomorphism. -/
noncomputable def mlHom {A B : T.ModelCat (Type w)} (g : A ⟶ B) :
    @FirstOrder.Language.Hom L' (A.Carrier ()) (B.Carrier ()) (mlStructure (L' := L') A.Carrier)
      (mlStructure (L' := L') B.Carrier) :=
  letI := mlStructure (L' := L') A.Carrier
  letI := mlStructure (L' := L') B.Carrier
  { toFun := g.toFun ()
    map_fun' := fun {n} f x =>
      (ConcreteCategory.congr_hom (g.map_fun' ⟨n, f⟩) _).trans
        congr(MSLanguage.Structure.funMap (L := ofLanguage L') (M := B.Carrier)
          (⟨n, f⟩ : Σ n, L'.Functions n) $(piMap_productIso_inv (g.toFun ()) x))
    map_rel' := fun r => isEmptyElim r }

/-- Models of `T` in `Type w` to Mathlib models of `T.toFOTheory`. -/
noncomputable def toML : T.ModelCat (Type w) ⥤ FOModelCat.{w} L' (Theory.toFOTheory T) where
  obj A :=
    letI := mlStructure (L' := L') A.Carrier
    haveI := mlStructure_model T A
    ⟨A.Carrier ()⟩
  map g := mlHom T g
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Mathlib models of `T.toFOTheory` to models of `T` in `Type w`. -/
noncomputable def ofML : FOModelCat.{w} L' (Theory.toFOTheory T) ⥤ T.ModelCat (Type w) where
  obj N :=
    haveI := (ofLanguage_model_iff T N.Carrier).1 N.is_model
    ⟨fun _ : Unit => N.Carrier⟩
  map {N N'} h :=
    (⟨fun _ => TypeCat.ofHom (show L'.Hom N.Carrier N'.Carrier from h),
      fun f => ofML_map_fun (show L'.Hom N.Carrier N'.Carrier from h) f⟩ :
      (ofLanguage L').Hom (C := Type w) (fun _ : Unit => N.Carrier) (fun _ : Unit => N'.Carrier))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On a model whose family is constant, `toML T` followed by `ofML T` gives back the model. -/
lemma toML_ofML_const (X : Type w) [(ofLanguage L').Structure (C := Type w) fun _ : Unit => X]
    [(fun _ : Unit => X) ⊨ T] :
    (ofML T).obj ((toML T).obj ⟨fun _ : Unit => X⟩) = ⟨fun _ : Unit => X⟩ :=
  MSLanguage.modelCat_mk_eq _ _
    (fun f => congrArg (fun s' => @funMap _ _ _ _ _ s' f)
      (ofStructure_mlStructure (L' := L') fun _ : Unit => X))
    _ _

/-- On objects, `toML T` followed by `ofML T` is the identity. -/
lemma toML_ofML_obj (A : T.ModelCat (Type w)) : (ofML T).obj ((toML T).obj A) = A := by
  obtain ⟨M⟩ := A
  rename_i s hm
  exact @toML_ofML_const L' _ T (M ()) s hm

/-- `toML T` followed by `ofML T` is the identity functor. -/
lemma toML_ofML : toML T ⋙ ofML T = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun A => toML_ofML_obj T A)
  (fun A B g => MSLanguage.Hom.ext (funext fun s => by
    refine Eq.trans ?_ (MSLanguage.comp_toFun _ _ s).symm
    refine Eq.trans ?_ ((MSLanguage.modelCat_eqToHom_toFun _ s).symm =≫ _)
    refine Eq.trans ?_ (_ ≫= (MSLanguage.comp_toFun _ _ s).symm)
    refine Eq.trans ?_ (_ ≫= _ ≫= (MSLanguage.modelCat_eqToHom_toFun _ s).symm)
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- On objects, `ofML T` followed by `toML T` is the identity. -/
lemma ofML_toML_obj (N : FOModelCat.{w} L' (Theory.toFOTheory T)) :
    (toML T).obj ((ofML T).obj N) = N := by
  obtain ⟨X⟩ := N
  rename_i s hm
  refine foModelCat_mk_eq _ _ ?_ _ _
  exact mlStructure_ofStructure (L' := L') X

/-- `ofML T` followed by `toML T` is the identity functor. -/
lemma ofML_toML : ofML T ⋙ toML T = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun N => ofML_toML_obj T N)
  (fun N N' h => foApp_ext T fun x => by
    rw [foApp_comp, foApp_comp, foApp_eqToHom, foApp_eqToHom]
    rfl)

/-- **Mathlib's single-sorted models, as an isomorphism of categories** (not stated in
[forsman2026syntactic]). For an algebraic single-sorted Mathlib language `L'` and an equational
theory `T` over `ofLanguage L'`, the category of models of `T` in `Type w` is isomorphic to the
category of Mathlib models of `T.toFOTheory` with Mathlib homomorphisms, over `Type w`. -/
theorem ofLanguage_modelCat_iso :
    ∃ (F : T.ModelCat (Type w) ⥤ FOModelCat.{w} L' (Theory.toFOTheory T))
      (G : FOModelCat.{w} L' (Theory.toFOTheory T) ⥤ T.ModelCat (Type w)),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧
        F ⋙ FOModelCat.forget L' (Theory.toFOTheory T) =
          Theory.ModelCat.forget (Type w) T ⋙ Pi.eval (fun _ => Type w) () :=
  ⟨toML T, ofML T, toML_ofML T, ofML_toML T, rfl⟩

end UlmerBialgebras.Paper.UniversalAlgebra
