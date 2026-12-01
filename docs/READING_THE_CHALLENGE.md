# Reading the Challenge Statements

For mathematicians who do not read Lean: eight results of D. Forsman, *A Syntactic Approach to
Ulmer's Bialgebras* (arXiv:2607.19587v2; its GitHub version is in `paper/`), each with the paper's statement
next to the Lean one. They are Theorems 4.7, 4.19, 5.7, 5.11 and 6.6, Corollary 6.11, and Theorems
7.6 and 7.7. The heading of Theorem 4.7 is the paper's title; the other headings summarize their
results.

Lean's Comparator checks that the proofs (`UlmerBialgebras/Sec*/Proofs*.lean`) prove
exactly the statements (`UlmerBialgebras/Sec*/Statements*.lean`), using only the axioms
`propext`, `Quot.sound` and `Classical.choice`, and likewise for Appendix A
(`UlmerBialgebras/AppendixA/`). Whether the statements say what the paper says is for you to
judge. For each notion this project defines, this page gives its file and, where there
is one, the result that relates it to Mathlib's version.

---

## A short guide to Lean's notation

- **Brackets around a parameter** say how it is supplied:
  - `(x : T)`: given explicitly.
  - `{x : T}`: implicit; Lean infers it from the later arguments.
  - `⦃x : T⦄`: strictly implicit; Lean infers it only once the statement is applied to a later
    argument.
  - `[C]`: a hypothesis that Lean fills in by itself where it can: structure
    (`[Category.{v} C]`, `[MonoidalCategory A]`) or a hypothesis of the paper (`[BarrExact …]`,
    `[Regular …]`, `[IsLocallyPresentable …]`, `[Nontrivial K]`).
- **Other notation** (diagram-order composition `≫` and `⋙`, whiskering, the argument order of
  `LeftExt` and `RightExt`, `Nonempty`, `toOne`, `.toFunctor` and `.toCatHom` in `Cat`, chosen PIE
  limits and sizes, $A$- and $\mathcal{A}$-predicates, universes): see the table *How to read the
  Lean* in `docs/CHALLENGE.md`.
- **`:= sorry`** means "proof omitted". The statement files end every theorem with it. The proof
  files repeat each statement with a proof, and the Comparator checks that the two copies have
  identical types in Lean's kernel.

---

## 1. Theorem 4.7 — Lifting Kan Extensions Along PIE Limits

**Paper (Section 4.2):** in a strict 2-category $\mathcal{K}$,
1. the projections of a product preserve left and right Kan extensions and jointly strictly create
   them; they also preserve and jointly strictly create the quotient initiality of left extensions
   and the subterminality of right extensions;
2. the inserter $u : \operatorname{Ins}(f,g) \to a$ strictly creates a left Kan extension of
   $u \circ d$ along $k$ that $f$ preserves, and dually a right one that $g$ preserves;
3. the equifier $u : \operatorname{Eq}(\eta,\theta) \to c$ of
   $\eta, \theta : f \Rightarrow g : c \to c'$ strictly creates a left Kan extension of
   $u \circ d$ along $k$ whose quotient initiality $f$ preserves; dually for $g$ and the
   subterminality of right Kan extensions.

**Lean (`UlmerBialgebras/Sec4/Statements.lean`),** in any bicategory `Obj`, more general than a strict
2-category:

```lean
theorem thm_4_7_1_preserves {ι : Type s} {c : ι → Obj} (P : Product c) {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ P.pt) (i : ι) :
    PreservesLeftKan k d (P.π i) ∧ PreservesRightKan k d (P.π i) := sorry
```

```lean
theorem thm_4_7_1_creates {ι : Type s} {c : ι → Obj} (P : Product c) {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ P.pt) :
    JointlyStrictlyCreatesInitial
        (fun i : ι => Bicategory.LeftExtension.whiskering (f := k) (g := d) (P.π i)) ∧
      JointlyStrictlyCreatesTerminal
        (fun i : ι => Bicategory.RightExtension.whiskering (f := k) (g := d) (P.π i)) := sorry
```

```lean
theorem thm_4_7_1_quotient {ι : Type s} {c : ι → Obj} (P : Product c) {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ P.pt) :
    (∀ L : LeftExt k d, QuotientInitial L ↔ ∀ i, QuotientInitial (L.whisker (P.π i))) ∧
    JointlyStrictlyCreatesQuotientInitial
      (fun i : ι => Bicategory.LeftExtension.whiskering (f := k) (g := d) (P.π i)) ∧
    (∀ R : RightExt k d, Subterminal R ↔ ∀ i, Subterminal (R.whisker (P.π i))) ∧
    JointlyStrictlyCreatesSubterminal
      (fun i : ι => Bicategory.RightExtension.whiskering (f := k) (g := d) (P.π i)) := sorry
```

```lean
theorem thm_4_7_2_left {a b : Obj} {f g : a ⟶ b} (Ins : Inserter f g) {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ Ins.pt) (hf : PreservesLeftKan k (d ≫ Ins.u) f) :
    StrictlyCreatesLeftKan k d Ins.u := sorry
```

```lean
theorem thm_4_7_2_right {a b : Obj} {f g : a ⟶ b} (Ins : Inserter f g) {I X : Obj}
    (k : I ⟶ X) (d : I ⟶ Ins.pt) (hg : PreservesRightKan k (d ≫ Ins.u) g) :
    StrictlyCreatesRightKan k d Ins.u := sorry
```

```lean
theorem thm_4_7_3_left {a b : Obj} {f g : a ⟶ b} {η θ : f ⟶ g} (E : Equifier η θ)
    {I X : Obj} (k : I ⟶ X) (d : I ⟶ E.pt)
    (hf : ∀ L : LeftExt k (d ≫ E.e), Nonempty (IsInitial L) → QuotientInitial (L.whisker f)) :
    StrictlyCreatesLeftKan k d E.e := sorry
```

```lean
theorem thm_4_7_3_right {a b : Obj} {f g : a ⟶ b} {η θ : f ⟶ g} (E : Equifier η θ)
    {I X : Obj} (k : I ⟶ X) (d : I ⟶ E.pt)
    (hg : ∀ R : RightExt k (d ≫ E.e), Nonempty (IsTerminal R) → Subterminal (R.whisker g)) :
    StrictlyCreatesRightKan k d E.e := sorry
```

**How to read it:**
- `P.pt`, `Ins.pt`, `E.pt` are the apexes; `P.π i`, `Ins.u`, `E.e` the canonical 1-cells (the
  paper's $\pi_i$, and $u$ for both the inserter and the equifier).
- `d ≫ Ins.u` is the paper's $u \circ d$: first `d`, then `Ins.u`.
- `LeftExt k d` is the category of left extensions of `d` along `k`;
  `Bicategory.LeftExtension.whiskering u` (`L.whisker u` on objects) post-composes with `u`.
- `Nonempty (IsInitial L)`: `L` is a left Kan extension (initial in `LeftExt k d`).

**Where the notions come from:**
- **Mathlib:** `CategoryTheory.Bicategory`, `Limits.IsInitial`, `Limits.IsTerminal`.
- **This project:**
  - `Product`, `Inserter`, `Equifier` (`Foundations/CategoryTheory/Bicategory/PIE.lean`): PIE
    limits with the paper's strict universal properties.
  - In `UlmerBialgebras/Sec4/Kan/Kan.lean`: `UlmerBialgebras.LeftExt` and `UlmerBialgebras.RightExt`,
    other names for Mathlib's `Bicategory.LeftExtension` and `Bicategory.RightExtension`;
    `QuotientInitial` and `Subterminal`; and the usual preservation and creation predicates
    (`PreservesLeftKan`, `StrictlyCreatesLeftKan`, `JointlyStrictlyCreatesInitial`, …), on the
    extension categories.
  - `UlmerBialgebras.subterminal_iff_isSubterminal` and dually `UlmerBialgebras.quotientInitial_iff`
    (`UlmerBialgebras/Implicit/SubterminalMathlib.lean`) match `Subterminal` with Mathlib's
    `CategoryTheory.IsSubterminal`.

---

## 2. Theorem 4.19 — Lifting Wide Pushouts of Regular Epimorphisms to $\Sigma$-Models

**Paper (Section 4.3):** let $M$ be a model of a 2-signature in $\mathrm{CAT}$, $T$ a theory over a
1-signature on it, and $I$ a set with at least two elements. Assume that in each category $M_c$
every regular epimorphism is a reflexive coequalizer, and that each functor $M(B)$ preserves
$I$-indexed wide pushouts of regular epimorphisms componentwise. Let $f_i : a \to b_i$ ($i \in I$)
be morphisms in $M^T$ such that each $U f_i$ is a regular epimorphism. Then the forgetful functor
$U : M^T \to M_0$ strictly creates the $I$-indexed wide pushout of $(f_i)_{i \in I}$.

**Lean (`UlmerBialgebras/Sec4/Statements.lean`):**

```lean
theorem thm_4_19 [HasChosenInserters Cat.{v, u}]
    [HasChosenEquifiers Cat.{v, u}] {Sg : TwoSig.{uu₁, uu₂, uu₃}} (M : Model Sg Cat.{v, u})
    (sg : OneSig.{uu₁, uu₂, uu₃, s₁, s₂} Sg) [HasChosenProductsOfSize.{s₁} Cat.{v, u}]
    [HasChosenProductsOfSize.{s₂} Cat.{v, u}] (T : Theory.{uu₁, uu₂, uu₃, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃} Cat.{v, u}] (K : Type w) [Nontrivial K]
    (hreg : ∀ c : Sg.Cat, RegEpisAreReflexiveCoequalizers (M.obj c : Type u))
    (hB : ∀ (B : Sg.Fun) (i : Fin (Sg.arn B)) (x : ∀ j, (M.obj (Sg.art B j) : Type u)),
      PreservesWidePushoutsOfRegEpis K (updateFunctor x i ⋙
        (M.fn B).toFunctor))
    (J : Cat.{v, u}) (e : WidePushoutShape K ≌ (J : Type u))
    (d : J ⟶ M.thyObj sg T)
    (hd : ∀ j, Nonempty (RegularEpi ((d ≫ M.thyForget sg T).toFunctor.map
        (e.functor.map (WidePushoutShape.Hom.init j))))) :
    StrictlyCreatesLeftKan (toOne J) d (M.thyForget sg T) := sorry
```

**How to read it:**
- `M.thyObj sg T` is the category $M^T$ of $T$-models, `M.thyForget sg T` its forgetful functor
  $U$ to $M_0$, the product of the carriers.
- `K` with `[Nontrivial K]` is the index set $I$ with at least two elements; `hd` says that $U$
  sends the legs $f_i$ of the diagram (the images of the arrows `init j` of the shape) to regular
  epimorphisms.
- `updateFunctor x i ⋙ (M.fn B).toFunctor` is `B` with every variable fixed but the `i`-th.
- `J` with `e : WidePushoutShape K ≌ J` is a $K$-wide pushout shape in `Cat.{v, u}`.
- `StrictlyCreatesLeftKan (toOne J) d U` is the paper's form of "`U` strictly creates the colimit
  of `d`": a colimit is a left Kan extension along `toOne J : J ⟶ 1`.

**Where the notions come from:**
- **Mathlib:** `Limits.WidePushoutShape`, `RegularEpi`, `CategoryTheory.Equivalence` (`≌`), `Cat`.
- **This project:**
  - `HasChosenInserters`, `HasChosenEquifiers`, `HasChosenProductsOfSize`
    (`Foundations/CategoryTheory/Bicategory/PIE.lean`): the chosen PIE limits that build
    `M.thyObj sg T`.
  - `TwoSig`, `OneSig`, `Theory` (`UlmerBialgebras/Sec3/Syntax/Syntax.lean`), `Model`
    (`UlmerBialgebras/Sec3/Models/Semantics.lean`): Ulmer's signatures, equational theories, and
    models in a 2-category with chosen PIE limits.
  - `RegEpisAreReflexiveCoequalizers`, `PreservesWidePushoutsOfRegEpis`
    (`UlmerBialgebras/Sec4/Defs.lean`): the paper's two hypotheses.
  - `toOne` (`UlmerBialgebras/Sec4/Kan/ColimKan.lean`): the functor to the terminal category.
    `UlmerBialgebras.nonempty_createsColimitsOfShape_of_strictlyCreatesLeftKan`
    (`UlmerBialgebras/Sec4/Kan/ColimKanCreates.lean`) derives Mathlib's `CreatesColimitsOfShape`.

---

## 3. Theorem 5.7 — Monadicity and Left Kan Extensions for Bialgebraic Data

**Paper (Section 5.2):** let $B = (c, f, g, f', g', \alpha, \beta)$ be a bialgebraic datum in
$\mathrm{CAT}$, $E = \mathrm{Bialg}(B)$ its equifier, $U_B : E \to c$ the forgetful functor, and
$\kappa$ an infinite cardinal. Assume: $g$ has a relative left adjoint $L_1$ along $f$, and $g'$ has
a relative left adjoint $L_2$ along $f'$; $c$ has colimits of size $\le \kappa$; $f$ preserves $\kappa$-chain
colimits; $f'$ preserves the joint epicness of their colimiting cocones. Then $U_B$ is monadic, $E$
has colimits of size $\le \kappa$, and $E$ has the left Kan extension of $d : I \to E$ along
$k : I \to K$ whenever $U_B d$ and $L_1 U_B d$ have one.

**Lean (`UlmerBialgebras/Sec5/Statements.lean`):**

```lean
theorem thm_5_7 (κ : Cardinal.{w}) (hκ : Cardinal.aleph0 ≤ κ)
    (B : BialgDatum (Obj := Cat.{w, max u w})) (E : Equifier B.α B.β)
    (L₁ L₂ : (B.c : Type (max u w)) ⥤ B.c)
    (r₁ : RelLeftAdjoint (B.f).toFunctor B.g.toFunctor L₁)
    (r₂ : RelLeftAdjoint (B.f').toFunctor B.g'.toFunctor L₂)
    (hC : HasColimitsOfSizeLE κ (B.c : Type (max u w)))
    (hF : PreservesColimitsOfShape κ.ord.ToType (B.f).toFunctor)
    (hF' : PreservesJointEpiOfShape κ.ord.ToType (B.f').toFunctor) :
    Nonempty (MonadicRightAdjoint (B.uB E).toFunctor) ∧
      HasColimitsOfSizeLE κ (E.pt : Type (max u w)) ∧
      ∀ {I : Type u₁} {Kc : Type u₂} [Category.{v₁} I] [Category.{v₂} Kc]
        (d : I ⥤ (E.pt : Type (max u w)))
        (k : I ⥤ Kc), k.HasLeftKanExtension (d ⋙ (B.uB E).toFunctor) →
          k.HasLeftKanExtension ((d ⋙ (B.uB E).toFunctor) ⋙ L₁) →
            k.HasLeftKanExtension d := sorry
```

**How to read it:** `κ.ord.ToType` is the chain of the ordinals below the initial ordinal of `κ`.
The conclusions (`∧`): `B.uB E` is monadic (`MonadicRightAdjoint`); `E.pt` has colimits of size
`≤ κ`; for any `k : I ⥤ Kc` (in any universes `u₁, v₁, u₂, v₂`), a diagram `d` in `E.pt` has a
left Kan extension along `k` when `d ⋙ B.uB E` and its composite with `L₁` have one.

**Where the notions come from:**
- **Mathlib:** `Cardinal`, `Cardinal.aleph0`, `MonadicRightAdjoint`, `PreservesColimitsOfShape`,
  `Functor.HasLeftKanExtension`.
- **This project:**
  - `BialgDatum` (`UlmerBialgebras/Sec3/Defs.lean`): $(c, x, y, f, g, f', g', \alpha,
    \beta)$, with its forgetful 1-cell `B.uB E`.
  - `RelLeftAdjoint` (`UlmerBialgebras/Sec5/Monadicity/RelAdjoint.lean`): $L \dashv_f g$, that is,
    $\mathrm{Hom}(L a, b) \cong \mathrm{Hom}(f a, g b)$ naturally.
  - `HasColimitsOfSizeLE`, `PreservesJointEpiOfShape` (`UlmerBialgebras/Sec5/Defs.lean`):
    colimits of size $\le \kappa$; preservation of the joint epicness of colimiting cocones.

---

## 4. Theorem 5.11 — Local Presentability and (Co)Monadicity of Bialgebras

**Paper (Section 5.3):** let $B$ be a bialgebraic datum in $\mathrm{CAT}$ with $c$ locally
presentable and $f, g, f', g'$ accessible (in the paper, an accessible functor goes between
accessible categories). Then $U_B : \mathrm{Bialg}(B) \to c$ is accessible. Moreover:
1. if $g$ is continuous and $g'$ preserves the joint monicness of limiting cones, then
   $\mathrm{Bialg}(B)$ is locally presentable and $U_B$ is monadic;
2. if $f$ preserves colimiting cocones and $f'$ their joint epicness, then $\mathrm{Bialg}(B)$ is
   locally presentable and $U_B$ is comonadic.

**Lean (`UlmerBialgebras/Sec5/Statements.lean`):**

```lean
theorem thm_5_11 (B : BialgDatum (Obj := Cat.{w, u})) (E : Equifier B.α B.β)
    [IsLocallyPresentable.{w} (B.c : Type u)]
    [IsAccessibleCategory.{w} (B.x : Type u)] [IsAccessibleCategory.{w} (B.y : Type u)]
    [Functor.IsAccessible.{w} (B.f).toFunctor]
    [Functor.IsAccessible.{w} (B.g).toFunctor]
    [Functor.IsAccessible.{w} (B.f').toFunctor]
    [Functor.IsAccessible.{w} (B.g').toFunctor] :
    (IsAccessibleCategory.{w} (E.pt : Type u) ∧
      Functor.IsAccessible.{w} (B.uB E).toFunctor) ∧
    ((PreservesLimitsOfSize.{w, w} (B.g).toFunctor ∧
        ∀ (J : Type w) [SmallCategory J],
          PreservesJointMonoOfShape J (B.g').toFunctor) →
      IsLocallyPresentable.{w} (E.pt : Type u) ∧
        Nonempty (MonadicRightAdjoint (B.uB E).toFunctor)) ∧
    ((PreservesColimitsOfSize.{w, w} (B.f).toFunctor ∧
        ∀ (J : Type w) [SmallCategory J],
          PreservesJointEpiOfShape J (B.f').toFunctor) →
      IsLocallyPresentable.{w} (E.pt : Type u) ∧
        Nonempty (ComonadicLeftAdjoint (B.uB E).toFunctor)) := sorry
```

**How to read it:** `Cat.{w, u}` has hom-sets in `Type w` and objects in any universe `Type u`. The paper's accessible functors go
between accessible categories (*Same content, different form* in `docs/CHALLENGE.md`), but Mathlib's
`Functor.IsAccessible.{w}` does not say so; hence the hypotheses `IsAccessibleCategory.{w}` on the
codomains `B.x`, `B.y` (the domain `B.c`, locally presentable, is accessible). The three
conclusions (`∧`) are accessibility, then the limit and colimit clauses.

**Where the notions come from:**
- **Mathlib:** `IsLocallyPresentable`, `IsAccessibleCategory`, `Functor.IsAccessible`,
  `PreservesLimitsOfSize`, `PreservesColimitsOfSize`, `MonadicRightAdjoint`,
  `ComonadicLeftAdjoint`.
- **This project:** `BialgDatum`, `Equifier` (under Theorems 5.7 and 4.7); `PreservesJointMonoOfShape`,
  `PreservesJointEpiOfShape` (`UlmerBialgebras/Sec5/Defs.lean`).

---

## 5. Theorem 6.6 — Factorization Systems, Regularity, and Barr-Exactness of Bialgebras

**Paper (Section 6.2):** let $B$ be a bialgebraic datum in $\mathrm{CAT}$, $E = \mathrm{Bialg}(B)$,
and $(\mathcal{E}', \mathcal{M}')$ an orthogonal factorization system on $c$; let
$\mathcal{E} = U_B^{-1}(\mathcal{E}')$ and $\mathcal{M} = U_B^{-1}(\mathcal{M}')$.
1. If $f(\mathcal{E}') \perp g(\mathcal{M}')$ and $f'(\mathcal{E}') \perp_! g'(\mathcal{M}')$, then
   $(\mathcal{E}, \mathcal{M})$ is the unique orthogonal factorization system on $E$ that $U_B$
   preserves.
2. If $c$ is regular, $\mathcal{M}'$ is the class of monomorphisms, $E$ has a terminal object, $f$
   preserves regular epimorphisms, $f'(\mathcal{E}') \perp_! g'(\mathcal{M}')$, $g$ preserves
   pullbacks and $g'$ the joint monicness of pullback projections, then $E$ is regular, and $U_B$
   strictly creates pullbacks and preserves regular epimorphisms.
3. If $c$ is exact, $E$ has a terminal object, $f$ preserves coequalizers of kernel pairs, $f'$
   maps regular epimorphisms to epimorphisms, $g$ preserves pullbacks and $g'$ the joint monicness
   of pullback projections, then $E$ is exact and $U_B$ strictly creates coequalizers of kernel
   pairs.

**Lean (`UlmerBialgebras/Sec6/Statements.lean`):**

```lean
theorem thm_6_6_1 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    (S : OFS (B.c : Type (max u v)))
    (horth : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      Orthogonal ((B.f).toFunctor.map e) ((B.g).toFunctor.map m))
    (horth' : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 ((B.f').toFunctor.map e)
        ((B.g').toFunctor.map m)) :
    ∃ P : OFS (E.pt : Type (max u v)),
      (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
        P.E f ↔ S.E ((B.uB E).toFunctor.map f)) ∧
      (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
        P.M f ↔ S.M ((B.uB E).toFunctor.map f)) ∧
      ∀ P' : OFS (E.pt : Type (max u v)),
        (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
          P'.E f → S.E ((B.uB E).toFunctor.map f)) →
        (∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y),
          P'.M f → S.M ((B.uB E).toFunctor.map f)) → P' = P := sorry
```

```lean
theorem thm_6_6_2 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    (S : OFS (B.c : Type (max u v))) [Regular (B.c : Type (max u v))]
    (hM : S.M = MorphismProperty.monomorphisms (B.c : Type (max u v)))
    (hterm : HasTerminal (E.pt : Type (max u v)))
    (hF : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Nonempty (RegularEpi ((B.f).toFunctor.map e)))
    (horth' : ∀ ⦃a b c d : (B.c : Type (max u v))⦄ (e : a ⟶ b) (m : c ⟶ d), S.E e → S.M m →
      OrthogonalLE1 ((B.f').toFunctor.map e)
        ((B.g').toFunctor.map m))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor) :
    Regular (E.pt : Type (max u v)) ∧
      (∀ (J : Cat.{v, max u v}) (_ : WalkingCospan ≌ (J : Type (max u v)))
        (d : J ⟶ E.pt), StrictlyCreatesRightKan (toOne J) d (B.uB E)) ∧
      ∀ ⦃x y : (E.pt : Type (max u v))⦄ (f : x ⟶ y), Nonempty (RegularEpi f) →
        Nonempty (RegularEpi ((B.uB E).toFunctor.map f)) := sorry
```

```lean
theorem thm_6_6_3 (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    [BarrExact (B.c : Type (max u v))] (hterm : HasTerminal (E.pt : Type (max u v)))
    (hF : PreservesCoequalizersOfKernelPairs (B.f).toFunctor)
    (hF' : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Epi ((B.f').toFunctor.map e))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor) :
    BarrExact (E.pt : Type (max u v)) := sorry
```

```lean
theorem thm_6_6_3_coeq (B : BialgDatum (Obj := Cat.{v, max u v})) (E : Equifier B.α B.β)
    [BarrExact (B.c : Type (max u v))]
    (hF : PreservesCoequalizersOfKernelPairs (B.f).toFunctor)
    (hF' : ∀ ⦃a b : (B.c : Type (max u v))⦄ (e : a ⟶ b), Nonempty (RegularEpi e) →
      Epi ((B.f').toFunctor.map e))
    [PreservesLimitsOfShape WalkingCospan (B.g).toFunctor]
    (hG' : PreservesJointMonoOfShape WalkingCospan (B.g').toFunctor)
    ⦃R a b : (E.pt : Type (max u v))⦄ (f : a ⟶ b) (r s : R ⟶ a) (hk : IsKernelPair f r s) :
    ∀ (J : Cat.{v, max u v}) (e : WalkingParallelPair ≌ (J : Type (max u v))),
      StrictlyCreatesLeftKan (toOne J) (e.inverse ⋙ parallelPair r s).toCatHom
        (B.uB E) := sorry
```

**How to read it:** `WalkingCospan` is the shape of a pullback, `WalkingParallelPair` that of a
coequalizer. `IsKernelPair f r s`: `(r, s)` is the kernel pair of `f`. In `thm_6_6_1`, `P` is the
system $(\mathcal{E}, \mathcal{M})$ of morphisms that $U_B$ sends into $\mathcal{E}'$ and
$\mathcal{M}'$, and every system `P'` that $U_B$ preserves equals it. `OrthogonalLE1` is the
paper's $\perp_!$. "Exact" is Barr-exact (`BarrExact`).

**Where the notions come from:**
- **Mathlib:** `CategoryTheory.Regular`, `RegularEpi`, `Epi`, `HasTerminal`, `WalkingCospan`,
  `WalkingParallelPair`, `IsKernelPair`, `MorphismProperty.monomorphisms`.
- **This project:**
  - `OFS`, `Orthogonal` (`Foundations/CategoryTheory/Factorization/OFS.lean`): orthogonal
    factorization systems. `UlmerBialgebras.orthogonal_iff_hasLiftingProperty`
    (`Foundations/CategoryTheory/Factorization/OrthogonalLifting.lean`): `Orthogonal` is
    Mathlib's `CategoryTheory.HasLiftingProperty` with unique lifts.
  - `OrthogonalLE1` (`UlmerBialgebras/Sec6/Defs.lean`): $\perp_!$, at most one diagonal
    filler.
  - `BarrExact` (`Foundations/CategoryTheory/Factorization/ExactCategory.lean`): regular, with
    every equivalence relation in Mathlib's sense (`IsEquivalenceRelation`) effective. In a
    category with pullbacks, `UlmerBialgebras.isEquivRel_iff_isEquivalenceRelation`
    (`Foundations/CategoryTheory/Factorization/RegularMathlib.lean`) matches the paper's internal
    equivalence relations (`IsEquivRel`) with Mathlib's.
  - `PreservesCoequalizersOfKernelPairs`
    (`Foundations/CategoryTheory/Factorization/RegularExact.lean`).

---

## 6. Corollary 6.11 — Barr-Exactness of Universal Algebra Models in Cocommutative Comonoids

**Paper (Section 6.3):** let $R$ be a commutative regular ring and $T$ a multi-sorted theory of
universal algebra extending the theory of groups in each sort. Then
$(\mathrm{Comon}^{\mathrm{coc}}_A)^T$ is exact for $A = \mathrm{Mod}_R$ and
$A = \mathrm{Mod}_R^{\mathrm{op}}$. For $A = \mathrm{Mod}_R$, its objects are cocommutative Hopf
algebras over $R$ with extra operations. For $A = \mathrm{Mod}_R^{\mathrm{op}}$,
$\mathrm{Comon}^{\mathrm{coc}}_A$ is the category of affine schemes over $R$, and its objects are
affine group schemes over $R$ with extra operations, that is, the opposite of commutative Hopf
algebras over $R$ with extra co-operations.

**Lean (`UlmerBialgebras/Sec6/StatementsHopf.lean`),** for `ModuleCat.{u} R`, with "commutative
regular ring" read as commutative von Neumann regular ring. The proof reduces the statement to
internal groups (`UniversalAlgebra.modelCat_barrExact_reduction`: for a symmetric monoidal `A` with
coreflexive equalizers and reflexive coequalizers that the tensor product preserves, the models of
`T` in `CommComon A` form a Barr-exact category if `Grp (CommComon A)` is Barr-exact). The reduction
is a step of the proof, not a checked statement.

```lean
theorem modelCat_barrExact_moduleCat {S Fn' : Type u₁} {arity' : Fn' → ℕ}
    {argSorts' : ∀ f, Fin (arity' f) → S} {resSort' : Fn' → S}
    (R : Type u) [CommRing R] (hR : IsVonNeumannRegularRing R)
    (T : (grpExtLanguage S Fn' arity' argSorts' resSort').Theory)
    (hT : ∀ φ ∈ grpEqTheory S, (grpInl S Fn' arity' argSorts' resSort').translateEquation φ ∈ T) :
    BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R)ᵒᵖ)) ∧
      BarrExact (T.ModelCat (CategoryTheory.CommComon (ModuleCat.{u} R))) := sorry
```

**How to read it:**
- `S` is the set of sorts, `Fn'` the extra operation symbols (with their arities and sorts as
  implicit parameters); `grpExtLanguage ...` adds them to the signature of groups on `S`.
- `hT`: `T` contains the group axioms in every sort.
- `CategoryTheory.CommComon A` and `Grp (CategoryTheory.CommComon A)` are Mathlib's cocommutative
  comonoids in `A` and the internal groups in them.

**Where the notions come from:**
- **Mathlib:** `MonoidalCategory`, `SymmetricCategory`, `CommComon`, `Grp`, `CommRing`,
  `ModuleCat`.
- **This project:**
  - `BarrExact` (under Theorem 6.6).
  - `IsVonNeumannRegularRing` (`AffineGroupSchemes/VonNeumannRegular.lean`): each $a \in R$ has
    an $x$ with $a x a = a$; the author confirmed this reading of "commutative regular ring".
  - Many-sorted theories and their models in a cartesian monoidal category: `MSLanguage`,
    `MSLanguage.Theory` and `T.ModelCat` (`Foundations/CategoryTheory/UniversalAlgebra/Basic.lean`);
    the language of groups with the extra symbols, `grpExtLanguage`, and its inclusion `grpInl` of
    the language of groups (`UlmerBialgebras/Sec6/DefsTheoryMorphism.lean`); the theory of groups
    on the sorts `S`, `grpEqTheory` (`UlmerBialgebras/Sec6/DefsAlgTheory.lean`); and the
    translation of equations along a morphism of languages, `translateEquation`
    (`UlmerBialgebras/Sec6/UniversalAlgebra/TheoryMorphism.lean`).
    They match the paper's theories over `Σ_Cart` by
    `UlmerBialgebras.Paper.modelCat_iso_cartThy_univ`.

---

## 7. Theorem 7.6 — Representable Cocompleteness and Monadicity

**Paper (Section 7.2):** the section assumes throughout that $\mathcal{K}$ is a PIE-complete
2-category with a bi-dense class $A$ of objects; $\mathcal{A}$ is the full sub-2-category spanned
by $A$. Let $B$ be a bialgebraic datum in $\mathcal{K}$, $E = \mathrm{Bialg}(B)$, and assume:
1. $g$ and $g'$ are right adjoints;
2. $c$ is $A$-cocomplete and has all right Kan extensions along morphisms in $\mathcal{A}$;
3. for each $a \in A$, $\mathcal{K}(a, f)$ and $\mathcal{K}(a, f')$ preserve $\kappa_a$-colimits
   (colimits of $\kappa_a$-chains), for an infinite cardinal $\kappa_a$.

Then $u_B$ is monadic. Furthermore, $E$ has the left Kan extension of $d : I \to E$ along
$k : I \to K$, with $K \in A$, whenever $u_B d$ and $f u_B d$ have one; in particular $E$ is
$A$-cocomplete.

**Lean (`UlmerBialgebras/Sec7/Statements.lean`):**

```lean
theorem thm_7_6 (A : ObjectProperty Obj)
    (B : BialgDatum (Obj := Obj)) (E : Equifier B.α B.β)
    (hg : ∃ l, Nonempty (Bicategory.Adjunction l B.g))
    (hg' : ∃ l, Nonempty (Bicategory.Adjunction l B.g')) (hcoc : IsACocomplete.{w₀} A B.c)
    (κ : ∀ a, A a → Cardinal.{w₀}) (hκ : ∀ a ha, Cardinal.aleph0 ≤ κ a ha)
    (hf : ∀ a (ha : A a), PreservesColimitsOfShape (κ a ha).ord.ToType (postcomp a B.f))
    (hf' : ∀ a (ha : A a), PreservesColimitsOfShape (κ a ha).ord.ToType (postcomp a B.f')) :
    (∀ {I X : Obj} (k : I ⟶ X) (d : I ⟶ E.pt), A X →
      (∃ L : LeftExt k (d ≫ B.uB E), Nonempty (IsInitial L)) →
      (∃ L : LeftExt k ((d ≫ B.uB E) ≫ B.f), Nonempty (IsInitial L)) →
        ∃ L : LeftExt k d, Nonempty (IsInitial L)) ∧
      IsACocomplete.{w₀} A E.pt := sorry
```

```lean
theorem thm_7_6_monadic (A : ObjectProperty Obj) (hA : IsBiDense A)
    (B : BialgDatum (Obj := Obj)) (E : Equifier B.α B.β)
    (hg : ∃ l, Nonempty (Bicategory.Adjunction l B.g))
    (hg' : ∃ l, Nonempty (Bicategory.Adjunction l B.g')) (hcoc : IsACocomplete.{w₀} A B.c)
    (hRan : ∀ ⦃i x : Obj⦄, A i → A x → ∀ (k : i ⟶ x) (e : i ⟶ B.c),
      HasTerminal (Bicategory.RightExtension k e))
    (κ : ∀ a, A a → Cardinal.{w₀}) (hκ : ∀ a ha, Cardinal.aleph0 ≤ κ a ha)
    (hf : ∀ a (ha : A a), PreservesColimitsOfShape (κ a ha).ord.ToType (postcomp a B.f))
    (hf' : ∀ a (ha : A a), PreservesColimitsOfShape (κ a ha).ord.ToType (postcomp a B.f')) :
    IsMonadic2 (B.uB E) := sorry
```

**How to read it:**
- **Lean against the paper:** `thm_7_6` states the Kan extensions and the cocompleteness without
  bi-density and without the right Kan extensions of hypothesis 2. Only `thm_7_6_monadic` takes
  them (`hA : IsBiDense A`, `hRan`). Both hold in any strict 2-category, not only a PIE-complete
  one.
- `A : ObjectProperty Obj` is the class $A$ of objects, as a predicate. The 1-cells of
  $\mathcal{A}$ are those between objects `i`, `x` with `A i` and `A x`.
- `hRan` is hypothesis 2's right Kan extensions: for every `k : i ⟶ x` in $\mathcal{A}$ and every
  `e : i ⟶ B.c`, `Bicategory.RightExtension k e` has a terminal object.
- `postcomp a f` is $\mathcal{K}(a, f) : \mathcal{K}(a, c) \to \mathcal{K}(a, x)$.
- `∃ l, Nonempty (Bicategory.Adjunction l B.g)`: `B.g` has a left 2-adjoint.

**Where the notions come from:**
- **Mathlib:** `ObjectProperty`, `Cardinal`, `PreservesColimitsOfShape`, `Limits.IsInitial`,
  `Limits.HasTerminal`, `Bicategory.RightExtension`, `Bicategory.Adjunction` (an adjunction of
  1-cells).
- **This project:**
  - `postcomp` (`UlmerBialgebras/Sec2/Basic/HomCat.lean`): post-composition with a 1-cell.
  - `IsBiDense` (Definition 7.1) and `IsACocomplete` ($A$-cocompleteness, Definition 7.2: each
    $\mathcal{K}(a, c)$, $a \in A$, has all `w₀`-small colimits) (`UlmerBialgebras/Sec7/Defs.lean`).
  - `IsMonadic2 g` (`UlmerBialgebras/Sec5/Defs.lean`, Definition 5.1): `g` has a left adjoint `l`,
    and for each object `x` the comparison functor of the adjunction
    $\mathcal{K}(x, l) \dashv \mathcal{K}(x, g)$ is an equivalence.

---

## 8. Theorem 7.7 — Representable Local Presentability and (Co)Monadicity

**Paper (Section 7.2),** under the same standing assumption ($\mathcal{K}$ PIE-complete, $A$
bi-dense): let $B$ be a bialgebraic datum in $\mathcal{K}$, $E = \mathrm{Bialg}(B)$, with
$f, f', g, g'$ $A$-accessible.
1. If $c$ has and $g, g'$ preserve $\mathcal{A}$-limits, then $u_B$ is monadic and $A$-accessible,
   and $E$ is right $\mathcal{A}$-locally presentable ($A$-accessible and $\mathcal{A}$-complete).
2. If $c$ has and $f, f'$ preserve $\mathcal{A}$-colimits, then $E$ is left $\mathcal{A}$-locally
   presentable ($A$-accessible and $\mathcal{A}$-cocomplete), with $u_B$ comonadic and
   $A$-accessible.

By Definition 7.3, $c$ has $\mathcal{A}$-limits when it is $A$-complete and has the right Kan
extensions along the morphisms of $\mathcal{A}$; a morphism preserves $\mathcal{A}$-limits when it
is $A$-continuous and preserves these Kan extensions. Dually for colimits.

**Lean (`UlmerBialgebras/Sec7/Statements.lean`):**

```lean
theorem thm_7_7 (A : ObjectProperty Obj)
    (B : BialgDatum (Obj := Obj)) (E : Equifier B.α B.β)
    (hf : IsAAccessibleMor'.{w₀} A B.f) (hf' : IsAAccessibleMor'.{w₀} A B.f')
    (hg : IsAAccessibleMor'.{w₀} A B.g) (hg' : IsAAccessibleMor'.{w₀} A B.g') :
    (IsCalAComplete.{w₁} A B.c → IsCalAContinuous.{w₁} A B.g → IsCalAContinuous.{w₁} A B.g' →
      IsAAccessibleMor'.{w₀} A (B.uB E) ∧ IsAAccessibleObj.{w₀} A E.pt ∧
        IsCalAComplete.{w₁} A E.pt) ∧
    (IsCalACocomplete.{w₁} A B.c → IsCalACocontinuous.{w₁} A B.f →
      IsCalACocontinuous.{w₁} A B.f' →
      IsAAccessibleMor'.{w₀} A (B.uB E) ∧ IsAAccessibleObj.{w₀} A E.pt ∧
        IsCalACocomplete.{w₁} A E.pt) := sorry
```

```lean
theorem thm_7_7_monadic (A : ObjectProperty Obj) (hA : IsBiDense A)
    (B : BialgDatum (Obj := Obj)) (E : Equifier B.α B.β)
    (hf : IsAAccessibleMor'.{w₀} A B.f) (hf' : IsAAccessibleMor'.{w₀} A B.f')
    (hg : IsAAccessibleMor'.{w₀} A B.g) (hg' : IsAAccessibleMor'.{w₀} A B.g') :
    (IsCalAComplete.{w₀} A B.c → IsCalAContinuous.{w₀} A B.g → IsCalAContinuous.{w₀} A B.g' →
      IsMonadic2 (B.uB E)) ∧
    (IsCalACocomplete.{w₀} A B.c → IsCalACocontinuous.{w₀} A B.f → IsCalACocontinuous.{w₀} A B.f' →
      IsComonadic2 (B.uB E)) := sorry
```

**How to read it:**
- **Lean against the paper:** `thm_7_7` states the accessibility and (co)completeness without
  bi-density; only `thm_7_7_monadic` takes `hA : IsBiDense A`, for the (co)monadicity. In
  `thm_7_7` the (co)limit size `w₁` is independent of the accessibility size `w₀` (the paper: one
  size). Both hold in any strict 2-category, not only a PIE-complete one.
- `IsAAccessibleMor'.{w₀} A f`: each $\mathcal{K}(a, f)$, $a \in A$, is `w₀`-accessible between
  accessible hom-categories, as the paper's accessible functors are.
- `IsAAccessibleObj.{w₀} A x`: each $\mathcal{K}(a, x)$, $a \in A$, is `w₀`-accessible.
- `IsCalAComplete A c`: `IsAComplete A c` (each $\mathcal{K}(a, c)$, $a \in A$, has all `w₁`-small
  limits) and, for every `k : i ⟶ x` with `A i`, `A x` and every `d : i ⟶ c`, a terminal object of
  `Bicategory.RightExtension k d` (a right Kan extension of `d` along `k`).
  `IsCalAContinuous A f`: `IsAContinuous A f`, and `f` preserves those right Kan extensions. The
  `Co` duals use the left Kan extensions (`Bicategory.LeftExtension k d`).

**Where the notions come from:**
- **Mathlib:** `ObjectProperty`.
- **This project:** `IsBiDense`, `IsAAccessibleObj`, `IsAAccessibleMor'`, `IsCalAComplete`,
  `IsCalACocomplete`, `IsCalAContinuous`, `IsCalACocontinuous` (`UlmerBialgebras/Sec7/Defs.lean`);
  `IsMonadic2`, `IsComonadic2` (`UlmerBialgebras/Sec5/Defs.lean`); `BialgDatum`, `Equifier`
  (under Theorems 5.7 and 4.7).
