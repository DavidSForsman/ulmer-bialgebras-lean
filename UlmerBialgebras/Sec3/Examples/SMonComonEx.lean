module

public import UlmerBialgebras.Sec3.Examples.SMonPaths
public import UlmerBialgebras.Sec3.Syntax.CoTheory

/-!
# The theories of comonoids over `Σ_SMon`

This file gives two coalgebraic theories relative to the symmetric monoidal 2-signature `Σ_SMon`
(`UlmerBialgebras.SigEx.smonSig`, Examples 3.19): the theory `T_comon` of comonoids and the theory
`T_cocComon` of cocommutative comonoids. In a symmetric monoidal category their bialgebras are the
comonoids and the cocommutative comonoids
(`UlmerBialgebras/Implicit/Lemmas/SMonComonModelEquiv.lean`). They are not theories of the paper.

Both have the relative 1-signature `σ_comon = (s : c, δ : s → s□s, ε : s → I)`. Their equations
are those of the theory of Hopf algebras (`UlmerBialgebras.Sec3.Examples.SMonHopfEx`) that only
involve `δ` and `ε`:

* coassociativity `δ ; s□δ = δ ; δ□s ; α` and the two counit laws `δ ; ε□s = λ⁻¹` and
  `δ ; s□ε = ρ⁻¹`;
* cocommutativity `δ ; σ = δ`, where `σ` is the symmetry.

`T_comon` has the first three and `T_cocComon` has all four. Each is `theoryOn P` for a predicate
`P` on the four equations. The arity of every function symbol and of every equation is the sort
`s`, so the theories are coalgebraic (Definition 3.7, `theoryOn_isCoalgebraic`). Their duals
(`UlmerBialgebras.Theory.co`), over the dual 2-signature `Σ_SMon^co`, are theories of monoids, with
function symbols `δ : s□s → s` and `ε : I → s`, and are algebraic (`theoryOn_co_isAlgebraic`).

## Main definitions

* `UlmerBialgebras.SMonComonEx.oneSig`: the relative 1-signature `σ_comon` over `Σ_SMon`.
* `UlmerBialgebras.SMonComonEx.theoryOn`: the theory whose equations are those satisfying a
  predicate.
* `UlmerBialgebras.SMonComonEx.comonTheory`, `cocComonTheory`: the theories `T_comon` and
  `T_cocComon`.

## Main results

* `UlmerBialgebras.SMonComonEx.theoryOn_isCoalgebraic`: the theories `theoryOn P` are coalgebraic.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definitions 3.5
  to 3.7, Examples 3.19
-/

@[expose] public section

namespace UlmerBialgebras

namespace SMonComonEx

open SigEx SMonPaths

/-- The function symbols of `σ_comon`. -/
inductive FnSym | comul | counit
  deriving DecidableEq

/-- The four equations: coassociativity, the two counit laws and cocommutativity. -/
inductive EqnSym | comulAssoc | counitComul | comulCounit | comulComm
  deriving DecidableEq

/-- **The relative 1-signature `σ_comon` over `Σ_SMon`.** -/
@[reducible] def oneSig : OneSig smonSig where
  Srt := Unit
  sty := fun _ => ()
  Fn := FnSym
  fnty := fun _ => ()
  fndom := fun _ => sTm
  fncod := fun f => match f with
    | .comul => monTens sTm sTm
    | .counit => monUnit

/-- Closed terms over the sort of `σ_comon`. -/
abbrev CTm : Type := oneSig.CTrm ()

/-- The arrow attached to a function symbol. -/
def fnArr (f : FnSym) : oneSig.Arr (oneSig.fndom f) (oneSig.fncod f) :=
  OneSig.Arr.fn (sg := oneSig) f

/-! ## The theory -/

/-- `δ`, as a path. -/
def comulP : oneSig.Path sTm (monTens sTm sTm) := arrPath (fnArr FnSym.comul)

/-- `ε`, as a path. -/
def counitP : oneSig.Path sTm monUnit := arrPath (fnArr FnSym.counit)

/-- The codomain of an equation. Every equation has the sort `s` as its domain. -/
@[reducible] def eqnCod : EqnSym → CTm
  | .comulAssoc => monTens sTm (monTens sTm sTm)
  | .counitComul => monTens monUnit sTm
  | .comulCounit => monTens sTm monUnit
  | .comulComm => monTens sTm sTm

open OneSig.Path in
/-- The first path of an equation. -/
def eqnLhs : ∀ r : EqnSym, oneSig.Path sTm (eqnCod r)
  | .comulAssoc => comp comulP (rightPath sTm comulP)
  | .counitComul => comp comulP (leftPath sTm counitP)
  | .comulCounit => comp comulP (rightPath sTm counitP)
  | .comulComm => comp comulP (arrPath (symArr oneSig sTm sTm))

open OneSig.Path in
/-- The second path of an equation. -/
def eqnRhs : ∀ r : EqnSym, oneSig.Path sTm (eqnCod r)
  | .comulAssoc =>
      comp comulP (comp (leftPath sTm comulP) (arrPath (assocArr oneSig sTm sTm sTm)))
  | .counitComul => arrPath (lunitInvArr oneSig sTm)
  | .comulCounit => arrPath (runitInvArr oneSig sTm)
  | .comulComm => comulP

/-- The theory over `Σ_SMon` whose equations are those `r : EqnSym` with `P r`. -/
def theoryOn (P : EqnSym → Prop) : Theory oneSig where
  Eqn := Subtype P
  eqty := fun _ => ()
  dom := fun _ => sTm
  cod := fun r => eqnCod r.1
  lhs := fun r => eqnLhs r.1
  rhs := fun r => eqnRhs r.1

/-- The three equations of a comonoid: all but cocommutativity. -/
abbrev IsComonEqn (r : EqnSym) : Prop := r ≠ .comulComm

/-- **The theory `T_comon` of comonoids over `Σ_SMon`**: coassociativity and the two counit
laws. -/
def comonTheory : Theory oneSig := theoryOn IsComonEqn

/-- **The theory `T_cocComon` of cocommutative comonoids over `Σ_SMon`**: the equations of
`T_comon` and cocommutativity. -/
def cocComonTheory : Theory oneSig := theoryOn fun _ => True

/-- **The theories of comonoids are coalgebraic**: the arity of every function symbol and of every
equation is the sort `s`. -/
theorem theoryOn_isCoalgebraic (P : EqnSym → Prop) : (theoryOn P).IsCoalgebraic :=
  ⟨fun _ => trivial, fun _ => trivial⟩

/-- The duals of the theories of comonoids, over `Σ_SMon^co`, are algebraic. -/
theorem theoryOn_co_isAlgebraic (P : EqnSym → Prop) : (theoryOn P).co.IsAlgebraic :=
  (theoryOn_isCoalgebraic P).co

end SMonComonEx

end UlmerBialgebras
