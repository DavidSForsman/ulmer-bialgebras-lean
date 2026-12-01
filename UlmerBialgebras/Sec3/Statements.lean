module

public import UlmerBialgebras.Sec3.DefsMonModel
public import UlmerBialgebras.Sec3.Models.OplaxInduced
public import UlmerBialgebras.Sec3.DefsTransposedDatum

@[expose] public section

open scoped CategoryTheory.Bicategory

/-!
# Section 3: bialgebras (statements)

Checked statements for Section 3 of [forsman2026syntactic]: transposed data (Remark 3.2),
composition of morphisms (Proposition 3.11), `M^T` as bialgebras (Proposition 3.15),
substitution (Lemma 3.18), example theories (Examples 3.20), and the Induced Functor of
Algebras Theorem (Lemma 3.21, Theorem 3.22, Corollaries 3.23 and 3.24).

## Main results

* `UlmerBialgebras.Paper.rem_3_2_adj`, `UlmerBialgebras.Paper.rem_3_2_rel`
* `UlmerBialgebras.Paper.prop_3_11_lax`, `UlmerBialgebras.Paper.prop_3_11_strong`,
  `UlmerBialgebras.Paper.prop_3_11_oplax`
* `UlmerBialgebras.Paper.prop_3_15`
* `UlmerBialgebras.Paper.lem_3_18_1`, `UlmerBialgebras.Paper.lem_3_18_2`
* `UlmerBialgebras.Paper.ex_3_20_1`, `UlmerBialgebras.Paper.ex_3_20_1_magma`,
  `UlmerBialgebras.Paper.ex_3_20_1_iff`, `UlmerBialgebras.Paper.ex_3_20_3`
* `UlmerBialgebras.Paper.lem_3_21_1`, `UlmerBialgebras.Paper.lem_3_21_2`
* `UlmerBialgebras.Paper.thm_3_22`
* `UlmerBialgebras.Paper.cor_3_23_1`, `UlmerBialgebras.Paper.cor_3_23_2`,
  `UlmerBialgebras.Paper.cor_3_23_3`, `UlmerBialgebras.Paper.cor_3_24`

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic],
  Section 3
-/

universe u v w u' v' u'' v'' u₁ u₂ u₃ s₁ s₂ s₃ uᵥ u𝓌

namespace UlmerBialgebras.Paper

open CategoryTheory Limits

/-! ## Section 3 -/

section Sec3

section

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]

/-- **Remark 3.2, adjoint case** ([forsman2026syntactic], §3).

```latex
Consider a bialgebraic datum $\B = (c,\ f,g,\ f',g',\ \alpha,\beta)$ in $\K$ with $g,g'$ having left
adjoints $l$ and $l'$, respectively. Note that $\BialgB$ is isomorphic to $\Bialg(\B')$ over $c$,
where $\B' = (c,\ c\xrightarrow{lf,\id_c} c,\ c\xrightarrow{l'f',\id_c}c,\
l'f'u''\xRightarrow{\alpha',\beta'} u''\colon \Ins(lf,\id_c)\to c)$ and $\alpha'$ and $\beta'$ are
transformations induced by the adjunctions: Notice first that the adjunction $l\dashv g$ induces an
isomorphism $\Ins(f,g)\cong \Ins(lf,\id_c)$ over $c$. This allows one to consider
$\alpha'',\beta''\colon f'u''\Rightarrow g'u''$, where $u''\colon \Ins(lf,\id_c)\to c$ is the
inserter, and whose mates we denote by $\alpha',\beta'\colon l'f'u''\Rightarrow u''$.
```

**Reading.**
* "$g,g'$ having left adjoints $l$ and $l'$" ↦ `A : Bicategory.Adjunction l B.g` and
  `A' : Bicategory.Adjunction l' B.g'`.
* $\Ins(lf,\id_c)$ ↦ any inserter `I'` of `B.f ≫ l` and `𝟙 B.c`.
* "the adjunction $l\dashv g$ induces an isomorphism $\Ins(f,g)\cong \Ins(lf,\id_c)$ over $c$" ↦
  the canonical comparison `Rem32.comparison (Rem32.relOfAdj A B.f) B.ins I' : I'.pt ⟶ B.ins.pt`
  has an inverse `ψ` and commutes with the projections to `c`.
* $\B'$ ↦ `Rem32.transposedDatum B (Rem32.relOfAdj A B.f) (Rem32.relOfAdj A' B.f') I'`
  (`UlmerBialgebras/Sec3/DefsTransposedDatum.lean`): inserter `I'`, function supports $lf$,
  $\id_c$, equational supports $l'f'$, $\id_c$, and equations $\alpha'$, $\beta'$, the mates of
  $\alpha$, $\beta$ restricted along the comparison.
* "$\BialgB$ is isomorphic to $\Bialg(\B')$ over $c$" ↦ an equifier `E'` of $\alpha'$, $\beta'$
  exists, and every one is isomorphic to `E` over $c$:
  `Nonempty (Over.mk (B.uB E) ≅ Over.mk (B'.uB E'))`.

**Deviations.** none recorded.
-/
theorem rem_3_2_adj (B : BialgDatum (Obj := Obj)) {l : B.x ⟶ B.c} {l' : B.y ⟶ B.c}
    (A : Bicategory.Adjunction l B.g) (A' : Bicategory.Adjunction l' B.g')
    (I' : Inserter (B.f ≫ l) (𝟙 B.c))
    (E : Equifier B.α B.β) :
    let B' := Rem32.transposedDatum B (Rem32.relOfAdj A B.f) (Rem32.relOfAdj A' B.f') I'
    (∃ ψ : B.ins.pt ⟶ I'.pt,
      Rem32.comparison (Rem32.relOfAdj A B.f) B.ins I' ≫ ψ = 𝟙 I'.pt ∧
      ψ ≫ Rem32.comparison (Rem32.relOfAdj A B.f) B.ins I' = 𝟙 B.ins.pt ∧
      Rem32.comparison (Rem32.relOfAdj A B.f) B.ins I' ≫ B.ins.u = I'.u) ∧
    (∃ E' : Equifier B'.α B'.β, Nonempty (Over.mk (B.uB E) ≅ Over.mk (B'.uB E'))) ∧
      ∀ E' : Equifier B'.α B'.β, Nonempty (Over.mk (B.uB E) ≅ Over.mk (B'.uB E')) := sorry

/-- **Remark 3.2, relative left adjoints** ([forsman2026syntactic], §3).

```latex
The previous construction also works in the case that $g$ and $g'$ only have $f$- and $f'$-relative
left adjoints $r,r'\colon c\to c$, respectively.
```

**Reading.**
* "$f$- and $f'$-relative left adjoints $r,r'$" ↦ `R : RelLeftAdj2 B.f B.g r` and
  `R' : RelLeftAdj2 B.f' B.g' r'`, relative adjunctions in the 2-category (the remark's footnote).
* "the previous construction" ↦ for any inserter `I'` of `r` and `𝟙 B.c`, the comparison
  `Rem32.comparison R B.ins I' : I'.pt ⟶ B.ins.pt` is an isomorphism over $c$, an equifier of the
  transposed datum `B' = Rem32.transposedDatum B R R' I'` (supports $r$, $\id_c$ and $r'$,
  $\id_c$) exists, and every one is isomorphic over $c$ to `E`.

**Deviations.** none recorded.
-/
theorem rem_3_2_rel (B : BialgDatum (Obj := Obj)) {r r' : B.c ⟶ B.c}
    (R : RelLeftAdj2 B.f B.g r) (R' : RelLeftAdj2 B.f' B.g' r') (I' : Inserter r (𝟙 B.c))
    (E : Equifier B.α B.β) :
    let B' := Rem32.transposedDatum B R R' I'
    (∃ ψ : B.ins.pt ⟶ I'.pt, Rem32.comparison R B.ins I' ≫ ψ = 𝟙 I'.pt ∧
      ψ ≫ Rem32.comparison R B.ins I' = 𝟙 B.ins.pt ∧
      Rem32.comparison R B.ins I' ≫ B.ins.u = I'.u) ∧
    (∃ E' : Equifier B'.α B'.β, Nonempty (Over.mk (B.uB E) ≅ Over.mk (B'.uB E'))) ∧
      ∀ E' : Equifier B'.α B'.β, Nonempty (Over.mk (B.uB E) ≅ Over.mk (B'.uB E')) := sorry

variable [HasChosenFinProducts.{u, v, w} Obj] {Sg : TwoSig.{u₁, u₂, u₃}}

/-- **Proposition 3.11, lax morphisms** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ and $(G,\theta) \colon N \to P$ be lax morphisms of $\Sigma$-models in
$\K$. Then the composite $G \circ F$ is a lax morphism. Furthermore, oplax and strong morphisms are
closed under composition.
```

**Reading.**
* "the composite $G \circ F$" ↦ the composite data `F.toLaxData.comp G.toLaxData` (`LaxData.comp`),
  with the structure 2-cells `φ^B = (G_d * η^B) • (θ^B * F_c̄)`.
* "is a lax morphism" ↦ `∃ H : LaxMor M P, H.toLaxData = F.toLaxData.comp G.toLaxData`: the
  composite data satisfies the axioms of a lax morphism.

**Deviations.** none recorded.
-/
theorem prop_3_11_lax {M N P : Model Sg Obj} (F : LaxMor M N) (G : LaxMor N P) :
    ∃ H : LaxMor M P, H.toLaxData = F.toLaxData.comp G.toLaxData := sorry

/-- **Proposition 3.11, oplax morphisms** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ and $(G,\theta) \colon N \to P$ be lax morphisms of $\Sigma$-models in
$\K$. Then the composite $G \circ F$ is a lax morphism. Furthermore, oplax and strong morphisms are
closed under composition.
```

**Reading.**
* "oplax ... morphisms are closed under composition" ↦
  `∃ H : OplaxMor M P, H.toOplaxData = F.toOplaxData.comp G.toOplaxData`: the composite data
  (`OplaxData.comp`) of two oplax morphisms satisfies the axioms of an oplax morphism.

**Deviations.** none recorded.
-/
theorem prop_3_11_oplax {M N P : Model Sg Obj} (F : OplaxMor M N) (G : OplaxMor N P) :
    ∃ H : OplaxMor M P, H.toOplaxData = F.toOplaxData.comp G.toOplaxData := sorry

/-- **Proposition 3.15** ([forsman2026syntactic], §3).

```latex
Let $M$ be a $\Sigma$-model in a PIE-complete $\K$. Then $M^\sigma$ is the object of pre-bialgebras
and $M^T$ the object of bialgebras of $\B_{M,T}$ over $M_0$.
```

**Reading.**
* "PIE-complete $\K$" ↦ the chosen inserters, equifiers and products that build `M^σ` and `M^T`
  (instance arguments).
* $\B_{M,T}$ ↦ `modelDatum M sg T`; the rest of the proposition, its supports and 2-cells, is the
  definition of `modelDatum`.
* "$M^\sigma$ is the object of pre-bialgebras" ↦ `(modelDatum M sg T).ins = M.sigIns sg`: the
  inserter of the datum is the one that defines `M^σ`.
* "$M^T$ the object of bialgebras" ↦ an equifier `E` of the datum's `α`, `β` with apex
  `M.thyObj sg T` and 1-cell `M.e sg T` (`HEq`: the two 1-cells have the same type only through
  `E.pt = M.thyObj sg T`).

**Deviations.** none recorded.
-/
theorem prop_3_15 [HasChosenInserters.{u, v, w} Obj]
    [HasChosenEquifiers.{u, v, w} Obj] (M : Model Sg Obj) (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg)
    [HasChosenProductsOfSize.{s₁, u, v, w} Obj] [HasChosenProductsOfSize.{s₂, u, v, w} Obj]
    (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg) [HasChosenProductsOfSize.{s₃, u, v, w} Obj] :
    (modelDatum M sg T).ins = M.sigIns sg ∧
      ∃ E : Equifier (modelDatum M sg T).α (modelDatum M sg T).β,
        E.pt = M.thyObj sg T ∧ HEq E.e (M.e sg T) := sorry

end

section

variable {Obj : Type u} [Bicategory.{w, v} Obj] [HasChosenFinProducts.{u, v, w} Obj]
  {Sg : TwoSig.{u₁, u₂, u₃}}

/-- **Proposition 3.11, strong morphisms** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ and $(G,\theta) \colon N \to P$ be lax morphisms of $\Sigma$-models in
$\K$. Then the composite $G \circ F$ is a lax morphism. Furthermore, oplax and strong morphisms are
closed under composition.
```

**Reading.**
* "strong morphisms are closed under composition" ↦ for lax morphisms `F`, `G` whose structure
  2-cells are invertible (`hF`, `hG`), the structure 2-cells of the composite data
  `F.toLaxData.comp G.toLaxData` are invertible. The statement says only this, and it holds in any
  bicategory. That the composite data is a lax morphism is `prop_3_11_lax`, in a strict
  2-category; the two statements together give the paper's claim there.

**Deviations.** none recorded.
-/
theorem prop_3_11_strong {M N P : Model Sg Obj} (F : LaxMor M N) (G : LaxMor N P)
    (hF : ∀ B, IsIso (F.str B)) (hG : ∀ B, IsIso (G.str B)) :
    ∀ B, IsIso ((F.toLaxData.comp G.toLaxData).str B) := sorry

/-- **Lemma 3.18, equation (3.2)** ([forsman2026syntactic], §3).

```latex
Let $t\in \Term_V^\Sigma$ be a term of type $c$ in a context $\bar{x} = x_1\cdots x_n$, where
$x_i\colon c_i$ for $i\leq n$. Let $t_1\colon c_1,\ldots, t_n\colon c_n\in \Term_S^\Sigma$. Then we
have the following factorizations:
```

```latex
M(t^{\bar{x}}(t_1,\ldots, t_n)) &\colon M_0\xrightarrow{(M(t_1),\ldots,
M(t_n))}M_{\bar{x}}\xrightarrow{M_{\bar{x}}(t)} M_c
```

**Reading.**
* $t$ in the context $\bar{x}$ ↦ `t : Trm Sg.toFunSig vty c`, in the context `vty : V → Sg.Cat`.
* $t_1, \ldots, t_n$ ↦ the substitution `sub : ∀ v : V, Trm Sg.toFunSig wty (vty v)`, by terms in a
  second context `wty : W → Sg.Cat` (the paper: the sorts $S$); $t^{\bar{x}}(t_1, \ldots, t_n)$ ↦
  `t.subst sub`.
* the factorization ↦ in environment form,
  `M.interp ρ (t.subst sub) = M.interp (fun v => M.interp ρ (sub v)) t`, at any environment
  `ρ : ∀ w, x ⟶ M.obj (wty w)` (the paper: the projections of $M_0$). In a strict 2-category,
  `PreModel.interp_lift` turns the right side into the paper's composite of the tupling
  $(M(t_1), \ldots, M(t_n))$ with $M_{\bar{x}}(t)$ (proved, not checked).

**Deviations.**
- stronger: for any substitution `sub : V → Trm wty` between arbitrary contexts, at any
  environment `ρ`, in any bicategory; the paper evaluates at `M_0` in a strict 2-category. This
  statement is (3.2) in environment form; in a strict 2-category it gives the paper's composite
  form by `PreModel.interp_lift` (proved, not checked).
-/
theorem lem_3_18_1 (M : Model Sg Obj) {V : Type uᵥ} {W : Type u𝓌} {vty : V → Sg.Cat}
    {wty : W → Sg.Cat} {x : Obj} (ρ : ∀ w, x ⟶ M.obj (wty w))
    (sub : ∀ v : V, Trm Sg.toFunSig wty (vty v)) {c : Sg.Cat} (t : Trm Sg.toFunSig vty c) :
    M.interp ρ (t.subst sub) = M.interp (fun v => M.interp ρ (sub v)) t := sorry

/-- **Lemma 3.18, equation (3.3)** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ be a lax morphism of $\Sigma$-models in $\K$. Let us denote by $V$ and
$S$ the sets of variable symbols of $\Sigma$ and sorts of $\sigma$, respectively. Let $t\in
\Term_V^\Sigma$ be a term of type $c$ in a context $\bar{x} = x_1\cdots x_n$, where $x_i\colon c_i$
for $i\leq n$. Let $t_1\colon c_1,\ldots, t_n\colon c_n\in \Term_S^\Sigma$. Then we have the
following factorizations:
```

```latex
\eta_{t^{\bar{x}}(t_1,\ldots, t_n)} &\colon N(t^{\bar{x}}(t_1,\ldots,t_n))F_0\xRightarrow{
N_{\bar{x}}(t)(\eta_{t_1},\ldots, \eta_{t_n})}N_{\bar{x}}(t)F_{\bar{x}}(M(t_1),\ldots, M(t_n))
\nonumber\\ &\quad \xRightarrow{\eta_{t,\bar{x}}(M(t_1),\ldots, M(t_n))}F_cM(t^{\bar{x}}(t_1,\ldots,
t_n))
```

**Reading.**
* $(F,\eta)$ ↦ `F : LaxMor M N`; $\eta_t$ at the environment `ρ` ↦ `F.toLaxData.eta ρ t`.
* $t$, $t_1, \ldots, t_n$, $t^{\bar{x}}(t_1,\ldots,t_n)$ ↦ `t`, `sub` and `t.subst sub`, as in
  `lem_3_18_1`.
* $N_{\bar{x}}(t)(\eta_{t_1},\ldots, \eta_{t_n})$ ↦
  `N.interpCell (fun v => F.toLaxData.eta ρ (sub v)) t`.
* $\eta_{t,\bar{x}}(M(t_1),\ldots, M(t_n))$ ↦ `F.toLaxData.eta (fun v => M.interp ρ (sub v)) t`.
* the two casts `eqToHom` rewrite the source and the target along (3.2) (`interp_subst`).

**Deviations.**
- stronger: for any substitution `sub : V → Trm wty` between arbitrary contexts, at any
  environment `ρ`, in any bicategory; the paper evaluates at `M_0` in a strict 2-category.
-/
theorem lem_3_18_2 {M N : Model Sg Obj} (F : LaxMor M N) {V : Type uᵥ} {W : Type u𝓌}
    {vty : V → Sg.Cat} {wty : W → Sg.Cat} {x : Obj} (ρ : ∀ w, x ⟶ M.obj (wty w))
    (sub : ∀ v : V, Trm Sg.toFunSig wty (vty v)) {c : Sg.Cat} (t : Trm Sg.toFunSig vty c) :
    F.toLaxData.eta ρ (t.subst sub) =
      eqToHom (by rw [N.interp_subst]) ≫
        N.interpCell (fun v => F.toLaxData.eta ρ (sub v)) t ≫
        F.toLaxData.eta (fun v => M.interp ρ (sub v)) t ≫
        eqToHom (by rw [← M.interp_subst]) := sorry

end

variable {Obj : Type u} [Bicategory.{w, v} Obj] [Bicategory.Strict Obj]
  [HasChosenFinProducts.{u, v, w} Obj] {Sg : TwoSig.{u₁, u₂, u₃}}

/-- **Lemma 3.21 (1)** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ be a lax morphism of $\Sigma$-models in $\K$. Assume that
$\eta_t\colon N(t)F_0\Rightarrow F_c M(t)\colon M_0\to N_c$ is an isomorphism for each function
coarity term $t\colon c$. Then the following hold:
```

```latex
\item There exists a unique morphism $F^\sigma\colon M^\sigma\to N^\sigma$ satisfying the equations
\begin{align} u_N \circ F^\sigma &= F_0 \circ u_M \nonumber \\ \phi_N * F^\sigma &=
(\eta_{t_2}^{-1}*u_M)_f \bullet ((\prod_{f\colon t_1\to t_2\colon c} F_{c}) * \phi_M) \bullet
(\eta_{t_1}*u_M)_f\label{eq:2}
```

**Reading.**
* "$\eta_t$ is an isomorphism for each function coarity term" ↦
  `hiso : ∀ f : sg.Fn, IsIso (F.etaTm sg (sg.fncod f))`.
* "unique $F^\sigma$" ↦ `∃! G : M.sigObj sg ⟶ N.sigObj sg`.
* $u_N \circ F^\sigma = F_0 \circ u_M$ ↦ `hu : G ≫ N.u sg = M.u sg ≫ F.prod0 sg`.
* equation (3.4) ↦ `G ◁ (N.sigIns sg).φ = eqToHom _ ≫ F.sigStr sg hiso ≫ eqToHom _`:
  `F.sigStr sg hiso` is the right side of (3.4), and the casts use `hu`.

**Deviations.** none recorded.
-/
theorem lem_3_21_1 [HasChosenInserters.{u, v, w} Obj]
    {M N : Model Sg Obj} (F : LaxMor M N) (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg)
    [HasChosenProductsOfSize.{s₁, u, v, w} Obj] [HasChosenProductsOfSize.{s₂, u, v, w} Obj]
    (hiso : ∀ f : sg.Fn, IsIso (F.etaTm sg (sg.fncod f))) :
    ∃! G : M.sigObj sg ⟶ N.sigObj sg, ∃ hu : G ≫ N.u sg = M.u sg ≫ F.prod0 sg,
      G ◁ (N.sigIns sg).φ =
        eqToHom (by rw [← Category.assoc, hu]) ≫ F.sigStr sg hiso ≫
          eqToHom (by rw [← Category.assoc, hu]) :=
  sorry

/-- **Lemma 3.21 (2)** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ be a lax morphism of $\Sigma$-models in $\K$. Assume that
$\eta_t\colon N(t)F_0\Rightarrow F_c M(t)\colon M_0\to N_c$ is an isomorphism for each function
coarity term $t\colon c$. Then the following hold:
```

```latex
\item For every path $p\colon t_1\to t_2$ in the term graph $G_\sigma$, the following diagram
commutes:
```

```latex
In other words, \begin{equation}\label{eq:3} \eta_{t_2}u_M\bullet \bar{p}_NF^\sigma =
F_c\bar{p}_M\bullet \eta_{t_1}u_M \end{equation}
```

**Reading.**
* $p\colon t_1\to t_2$ ↦ `p : sg.Path t t'`; $F^\sigma$ ↦ `F.sigMor sg hiso` (`lem_3_21_1`).
* $\bar{p}_N F^\sigma$ ↦ `F.sigMor sg hiso ◁ N.pathCell sg p`, between casts `eqToHom` along
  `F.sigMor_sigTm`; $F_c\bar{p}_M$ ↦ `M.pathCell sg p ▷ F.cell c`.
* $\eta_{t} u_M$ ↦ `F.Psi sg t`.
* (3.5) ↦ the equation in diagrammatic order: `… ≫ F.Psi sg t' = F.Psi sg t ≫ …`.

**Deviations.** none recorded.
-/
theorem lem_3_21_2 [HasChosenInserters.{u, v, w} Obj]
    {M N : Model Sg Obj} (F : LaxMor M N) (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg)
    [HasChosenProductsOfSize.{s₁, u, v, w} Obj] [HasChosenProductsOfSize.{s₂, u, v, w} Obj]
    (hiso : ∀ f : sg.Fn, IsIso (F.etaTm sg (sg.fncod f))) {c : Sg.Cat} {t t' : sg.CTrm c}
    (p : sg.Path t t') :
    eqToHom (F.sigMor_sigTm sg hiso t).symm ≫ (F.sigMor sg hiso ◁ N.pathCell sg p) ≫
        eqToHom (F.sigMor_sigTm sg hiso t') ≫ F.Psi sg t'
      = F.Psi sg t ≫ (M.pathCell sg p ▷ F.cell c) := sorry

/-- **Theorem 3.22 (Induced Functor of Algebras Theorem)** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta)\colon M\to N$ be a lax morphism of $\Sigma$-models in $\K$. Assume the following:
\begin{enumerate}
   \item $\eta_t\colon N(t)F_0\Rightarrow F_cM(t)$ is an isomorphism for all function coarity
   terms $t\colon c$.
   \item $\eta_t*u_Me_M\colon N(t)F_0u_Me_M\Rightarrow F_cM(t)u_Me_M$ is a monomorphism in
   $\K(M^T,N_c)$ for every equational coarity term $t\colon c$.
\end{enumerate}
Then there is a unique morphism $F^T\colon M^T\to N^T$ such that $e_N F^T = F^\sigma e_M$.
```

**Reading.**
* "PIE-complete $\K$" ↦ the chosen inserters, equifiers and products that $M^\sigma$ and $M^T$
  are built from (`HasChosenInserters`, `HasChosenEquifiers`, `HasChosenProductsOfSize.{s₁}`,
  `.{s₂}`, `.{s₃}`), for the 1-signature `sg` and the theory `T`.
* "$(F,\eta)\colon M\to N$ a lax morphism" ↦ `F : LaxMor M N`; $\eta_t$ is `F.etaTm sg` at the
  term $t$.
* item 1 ↦ `hiso : ∀ f : sg.Fn, IsIso (F.etaTm sg (sg.fncod f))`: the function coarity terms are
  the coarities `sg.fncod f` of the function symbols.
* item 2 ↦ `hmono : ∀ r : T.Eqn, Mono ((M.e sg T ≫ M.u sg) ◁ F.etaTm sg (T.cod r))`: the
  equational coarity terms are the coarities `T.cod r` of the equations, and $u_M e_M$ is
  `M.e sg T ≫ M.u sg`.
* "$F^\sigma$" ↦ `F.sigMor sg hiso`, the morphism of Lemma 3.21 (1) (`lem_3_21_1`); "$e_M$",
  "$M^T$" ↦ `M.e sg T : M.thyObj sg T ⟶ M.sigObj sg`.
* "unique $F^T$ with $e_N F^T = F^\sigma e_M$" ↦
  `∃! G, G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg hiso`.

**Deviations.** none recorded.
-/
theorem thm_3_22 [HasChosenInserters.{u, v, w} Obj]
    [HasChosenEquifiers.{u, v, w} Obj] {M N : Model Sg Obj} (F : LaxMor M N)
    (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg) [HasChosenProductsOfSize.{s₁, u, v, w} Obj]
    [HasChosenProductsOfSize.{s₂, u, v, w} Obj]
    (hiso : ∀ f : sg.Fn, IsIso (F.etaTm sg (sg.fncod f))) (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃, u, v, w} Obj]
    (hmono : ∀ r : T.Eqn, Mono ((M.e sg T ≫ M.u sg) ◁ F.etaTm sg (T.cod r))) :
    ∃! G : M.thyObj sg T ⟶ N.thyObj sg T, G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg hiso :=
  sorry

/-- **Corollary 3.23 (1)** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ be a morphism of $\Sigma$-models in $\K$.
```

```latex
\item If $F$ is lax and $T$ is algebraic, then $F$ induces a $1$-cell $F^T \colon M^T \to N^T$ in
$\K$.
```

**Reading.**
* "$F$ is lax and $T$ is algebraic" ↦ `F : LaxMor M N` and `halg : T.IsAlgebraic`.
* "$F$ induces a 1-cell $F^T$" ↦ a 1-cell `G : M.thyObj sg T ⟶ N.thyObj sg T` with
  `G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg _`, the paper's $e_N F^T = F^\sigma e_M$ of Theorem 3.22.
  `F.sigMor` needs $\eta_t$ invertible at the function coarity terms; here it is an identity, since
  these terms are sorts (`LaxData.eta_isVar`).

**Deviations.** none recorded.
-/
theorem cor_3_23_1 [HasChosenInserters.{u, v, w} Obj]
    [HasChosenEquifiers.{u, v, w} Obj] {M N : Model Sg Obj} (F : LaxMor M N)
    (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg) [HasChosenProductsOfSize.{s₁, u, v, w} Obj]
    [HasChosenProductsOfSize.{s₂, u, v, w} Obj] (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃, u, v, w} Obj]
    (halg : T.IsAlgebraic) : ∃ G : M.thyObj sg T ⟶ N.thyObj sg T,
      G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg (fun f => F.toLaxData.eta_isVar _ (halg.1 f)) :=
  sorry

/-- **Corollary 3.23 (2)** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ be a morphism of $\Sigma$-models in $\K$.
```

```latex
\item If $F$ is oplax and $T$ is coalgebraic, then $F$ induces a $1$-cell $F^T \colon M^T \to N^T$
in $\K$.
```

**Reading.**
* "$F$ is oplax and $T$ is coalgebraic" ↦ `F : OplaxMor M N` and `hcoalg : T.IsCoalgebraic`.
* "$F$ induces a 1-cell $F^T$" ↦ a 1-cell `G : M.thyObj sg T ⟶ N.thyObj sg T` with
  `G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg _`, for the 1-cell `F.sigMor sg _ : M^σ → N^σ` of the
  oplax form of Lemma 3.21 (1) (`UlmerBialgebras.OplaxMor.sigMor`); $\eta_t$ is an identity at the
  function arity terms, which are sorts.

**Deviations.** none recorded.
-/
theorem cor_3_23_2 [HasChosenInserters.{u, v, w} Obj]
    [HasChosenEquifiers.{u, v, w} Obj] {M N : Model Sg Obj} (F : OplaxMor M N)
    (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg) [HasChosenProductsOfSize.{s₁, u, v, w} Obj]
    [HasChosenProductsOfSize.{s₂, u, v, w} Obj] (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃, u, v, w} Obj]
    (hcoalg : T.IsCoalgebraic) : ∃ G : M.thyObj sg T ⟶ N.thyObj sg T,
      G ≫ N.e sg T =
        M.e sg T ≫ F.sigMor sg (fun f => F.toOplaxData.eta_isVar _ (hcoalg.1 f)) := sorry

/-- **Corollary 3.23 (3)** ([forsman2026syntactic], §3).

```latex
Let $(F,\eta) \colon M \to N$ be a morphism of $\Sigma$-models in $\K$.
```

```latex
\item If $F$ is strong, then $F$ induces a $1$-cell $F^T \colon M^T \to N^T$ in $\K$.
```

**Reading.**
* "$F$ is strong" ↦ `F : LaxMor M N` with `hstrong : ∀ B : Sg.Fun, IsIso (F.str B)`.
* "$F$ induces a 1-cell $F^T$" ↦ a 1-cell `G : M.thyObj sg T ⟶ N.thyObj sg T` with
  `G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg _`; $\eta_t$ is invertible at every term
  (`eta_isIso_of_strong`).

**Deviations.** none recorded.
-/
theorem cor_3_23_3 [HasChosenInserters.{u, v, w} Obj]
    [HasChosenEquifiers.{u, v, w} Obj] {M N : Model Sg Obj} (F : LaxMor M N)
    (sg : OneSig.{u₁, u₂, u₃, s₁, s₂} Sg) [HasChosenProductsOfSize.{s₁, u, v, w} Obj]
    [HasChosenProductsOfSize.{s₂, u, v, w} Obj] (T : Theory.{u₁, u₂, u₃, s₁, s₂, s₃} sg)
    [HasChosenProductsOfSize.{s₃, u, v, w} Obj]
    (hstrong : ∀ B : Sg.Fun, IsIso (F.str B)) : ∃ G : M.thyObj sg T ⟶ N.thyObj sg T,
      G ≫ N.e sg T = M.e sg T ≫ F.sigMor sg
        (fun f => F.toLaxData.eta_isIso_of_strong hstrong _ (sg.fncod f)) := sorry

end Sec3

/-- **Corollary 3.24** ([forsman2026syntactic], §3).

```latex
As the theory of monoids is algebraic, we recover the following classical result:
```

```latex
Let $F\colon M\to N$ be a lax monoidal functor between monoidal categories. Then there is an induced
functor $\bar{F}\colon \Mon(M)\to \Mon(N)$ between the categories of internal monoids.
```

**Reading.**
* "a lax monoidal functor $F\colon M\to N$" ↦ `(F : C ⥤ D) [F.LaxMonoidal]`.
* "an induced functor $\bar{F}\colon \Mon(M)\to \Mon(N)$" ↦ `∃ G : Mon C ⥤ Mon D` over `F`
  (`G ⋙ Mon.forget D = Mon.forget C ⋙ F`) that gives $F X$ the multiplication $F(m)\circ\mu^F$ and
  the unit $F(e)\circ\varepsilon^F$ (`HEq`: the objects agree through the first conjunct).
* Mathlib's `CategoryTheory.Functor.mapMon` is such a functor, so the statement also follows from
  Mathlib alone; the proof goes through Corollary 3.23 (1), as the paper does.

**Deviations.**
- size: holds for categories in any universes (docs/CHALLENGE.md, *Size migration*).
-/
theorem cor_3_24 (C : Type u) [Category.{v} C] [MonoidalCategory C] (D : Type u')
    [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] :
    ∃ G : Mon C ⥤ Mon D, G ⋙ Mon.forget D = Mon.forget C ⋙ F ∧
      ∀ M : Mon C,
        HEq (MonObj.mul (X := (G.obj M).X))
            (Functor.LaxMonoidal.μ F M.X M.X ≫ F.map (MonObj.mul (X := M.X))) ∧
          HEq (MonObj.one (X := (G.obj M).X))
            (Functor.LaxMonoidal.ε F ≫ F.map (MonObj.one (X := M.X))) := sorry

/-- **Examples 3.20 (1)** ([forsman2026syntactic], §3).

```latex
We give the theories of monoids, Hopf algebras and fields, and a family of theories generalizing lax
limits:
```

```latex
Let $M$ be a $\Sigma$-model in $\CAT$, for instance a monoidal category.
```

```latex
The internal monoids in $M$ form the full subcategory $M^T$ of $M^\sigma$.
```

**Reading.**
* "a monoidal category" ↦ its model `MonEx.monModel C`, for
  `(C : Type (max u v)) [Category.{v} C] [MonoidalCategory C]`; $M^T$ ↦ `MonEx.ThyObj C`.
* "the internal monoids in $M$ form ... $M^T$" ↦ mutually inverse functors
  `F : MonEx.ThyObj C ⥤ Mon C` and `G : Mon C ⥤ MonEx.ThyObj C` (an isomorphism of categories),
  with Mathlib's `Mon C`.
* The statement adds that `F` lies over `C` (docs/CHALLENGE.md, *Same content, different form*):
  `F ⋙ Mon.forget C` is the forgetful 1-cell $u_M e_M\colon M^T \to M_0$ followed by the projection
  of $M_0 = \prod_s C$ onto the unique sort $s$ of $\sigma_{\mathrm{Mon}}$.

**Deviations.** none recorded.
-/
theorem ex_3_20_1 (C : Type (max u v)) [Category.{v} C] [MonoidalCategory C] :
    ∃ (F : MonEx.ThyObj C ⥤ Mon C) (G : Mon C ⥤ MonEx.ThyObj C),
      F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧
        F ⋙ Mon.forget C = ((MonEx.monModel C).thyForget MonEx.oneSig MonEx.monTheory).toFunctor ⋙
          (((MonEx.monModel C).P0 MonEx.oneSig).π ()).toFunctor := sorry

section MonModel

open MonModel

/-- **Examples 3.20 (1), pointed magmas** ([forsman2026syntactic], §3).

```latex
Let $M$ be a $\Sigma$-model in $\CAT$, for instance a monoidal category. We write $\otimes\coloneqq
M(\square)$ and $I$ for $M(I)(*)$, where $*$ is the unique object of the terminal category.
```

```latex
Thus $M^\sigma$ consists of objects $(x,m\colon x\otimes x\to x, e\colon I\to x)$, and $M^\sigma$
can be understood as the category of pointed magmas of $M$.
```

**Reading.**
* $M$ ↦ any `M : Model MonEx.twoSig Cat.{v, max u v}`; $x \otimes y$ ↦ `tensObj`, $I$ ↦
  `unitObj M` (`UlmerBialgebras/Sec3/DefsMonModel.lean`).
* "objects $(x, m, e)$" ↦ `z ↦ ⟨ob z, mul z, one z⟩` is a bijection from the objects of
  `M.sigObj MonEx.oneSig` onto the triples.
* "the category of pointed magmas" ↦ a morphism `f : z ⟶ z'` is determined by its underlying
  morphism `CategoryTheory.Inserter.Hom.hom f () : ob z ⟶ ob z'`, and `g : ob z ⟶ ob z'` underlies
  one if and only if `mul z ≫ g = tensHom g g ≫ mul z'` and `one z ≫ g = one z'` (the magma maps
  $g \circ m = m' \circ (g \otimes g)$, $g \circ e = e'$, in diagrammatic order).

**Deviations.** none recorded.
-/
theorem ex_3_20_1_magma (M : Model MonEx.twoSig Cat.{v, max u v}) :
    Function.Bijective (fun z : M.sigObj MonEx.oneSig =>
        (⟨ob z, mul z, one z⟩ : Σ x : M.obj (), (tensObj x x ⟶ x) × (unitObj M ⟶ x))) ∧
      ∀ z z' : M.sigObj MonEx.oneSig,
        Function.Injective (fun f : z ⟶ z' => CategoryTheory.Inserter.Hom.hom f ()) ∧
          ∀ g : ob z ⟶ ob z', (∃ f : z ⟶ z', CategoryTheory.Inserter.Hom.hom f () = g) ↔
            mul z ≫ g = tensHom g g ≫ mul z' ∧ one z ≫ g = one z' := sorry

/-- **Examples 3.20 (1), the monoid laws** ([forsman2026syntactic], §3).

```latex
This means an object $(x, m, e)$ of $M^\sigma$ is in $M^T$ if and only if
```

```latex
that is, if and only if the following three equations hold in $M_c$: \begin{align*} m \circ (m
\otimes x) &= m \circ (x \otimes m) \circ M(\alpha)_{x,x,x} \\ m \circ (x \otimes e) &= M(\rho)_x \\
m \circ (e \otimes x) &= M(\lambda)_x \end{align*} } These are precisely the classical associativity
and unit laws for a monoid in $M$.
```

**Reading.**
* $M$, $\otimes$, $(x, m, e)$ ↦ as in `ex_3_20_1_magma`: any $\Sigma_{\mathrm{Mon}}$-model `M` in
  $\mathrm{CAT}$ and an object `z` of `M.sigObj MonEx.oneSig`, with `ob z`, `mul z`, `one z`.
* "is in $M^T$" ↦ `z` is in the image of the inclusion `M.e MonEx.oneSig MonEx.monTheory`
  ($e_M\colon M^T \to M^\sigma$).
* the three equations ↦ in diagrammatic order, with $m \otimes x$ as
  `tensHom (mul z) (𝟙 (ob z))` and $M(\alpha)$, $M(\rho)$, $M(\lambda)$ as `assocApp`, `runitApp`,
  `lunitApp`.

**Deviations.** none recorded.
-/
theorem ex_3_20_1_iff (M : Model MonEx.twoSig Cat.{v, max u v}) (z : M.sigObj MonEx.oneSig) :
    (∃ t : M.thyObj MonEx.oneSig MonEx.monTheory,
        (M.e MonEx.oneSig MonEx.monTheory).toFunctor.obj t = z) ↔
      (tensHom (mul z) (𝟙 (ob z)) ≫ mul z =
          assocApp (ob z) (ob z) (ob z) ≫ tensHom (𝟙 (ob z)) (mul z) ≫ mul z ∧
        tensHom (𝟙 (ob z)) (one z) ≫ mul z = runitApp (ob z) ∧
        tensHom (one z) (𝟙 (ob z)) ≫ mul z = lunitApp (ob z)) := sorry

end MonModel

/-- **Examples 3.20 (3)** ([forsman2026syntactic], §3).

```latex
We give the theories of monoids, Hopf algebras and fields, and a family of theories generalizing lax
limits:
```

```latex
We choose the categorical $\Sigma$-model $M = (\Set, \times, 1, (-)+1)$ where $M(\eta)$ is the unit
of the maybe monad $(-)+1$. Then $M^T$ is equivalent to the category of fields.
```

**Reading.**
* $M = (\Set, \times, 1, (-)+1)$ ↦ `FieldEx.model`, a model in `Cat`, with `Set = Type u`; $M^T$ ↦
  `FieldEx.ThyObj.{u}`.
* "the category of fields" ↦ `FieldEx.FieldCat.{u}`: fields in `Type u`, with ring homomorphisms.
* "equivalent" ↦ `Nonempty (FieldEx.ThyObj.{u} ≌ FieldEx.FieldCat.{u})`.

**Deviations.** none recorded.
-/
theorem ex_3_20_3 : Nonempty (FieldEx.ThyObj.{u} ≌ FieldEx.FieldCat.{u}) := sorry

end UlmerBialgebras.Paper
