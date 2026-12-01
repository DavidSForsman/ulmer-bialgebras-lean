module

public import UlmerBialgebras.Sec3.Examples.SMonPaths

/-!
# The theories of Hopf algebras over `Σ_SMon`

This file gives four bialgebraic theories relative to the symmetric monoidal 2-signature `Σ_SMon`
(`UlmerBialgebras.SigEx.smonSig`, Examples 3.19):

* the theory `T_Hopf` of Hopf algebras;
* the theory `T_cocHopf` of cocommutative Hopf algebras;
* the theory `T_commHopf` of commutative Hopf algebras;
* the theory `T_coccomHopf` of commutative and cocommutative Hopf algebras.

In a symmetric monoidal category their bialgebras are the Hopf monoids, the cocommutative ones, the
commutative ones and the commutative and cocommutative ones. These are not theories of the paper:
`T_Hopf` is the theory of Examples 3.20 (2), written over `Σ_SMon` instead of the Hopf 2-signature,
and the other three add equations to it.

The four theories share the relative 1-signature `σ_Hopf = (s : c, µ : s□s → s, u : I → s,
δ : s → s□s, ε : s → I, S : s → s)`. Since `Σ_SMon` has the associator, the unitors, their
inverses and the symmetry, each of their fourteen equations is a parallel pair of paths whose
evaluation is, on the nose, an axiom of Mathlib's `MonObj`, `ComonObj`, `BimonObj`, `HopfObj`,
`IsCommMonObj` or `IsCommComonObj`:

* associativity and the two unit laws of `µ`;
* coassociativity and the two counit laws of `δ`;
* the four compatibilities of `(µ, u)` with `(δ, ε)`; the interchange law of the first is the path
  `interchangeP` of Mathlib's `tensorμ`;
* the two antipode laws;
* commutativity `µ ∘ σ = µ` and cocommutativity `σ ∘ δ = δ`, where `σ` is the symmetry.

`T_Hopf` has the first twelve. `T_cocHopf` adds cocommutativity, `T_commHopf` adds commutativity
and `T_coccomHopf` has all fourteen. Each is `theoryOn P` for a predicate `P` on the fourteen
equations. The arrows and paths of the coherence symbols, and `interchangeP`, are those of
`UlmerBialgebras.Sec3.Examples.SMonPaths`.

## Main definitions

* `UlmerBialgebras.SMonHopfEx.oneSig`: the relative 1-signature `σ_Hopf` over `Σ_SMon`.
* `UlmerBialgebras.SMonHopfEx.theoryOn`: the theory whose equations are those satisfying a
  predicate.
* `UlmerBialgebras.SMonHopfEx.hopfTheory`, `cocHopfTheory`, `commHopfTheory`, `coccomHopfTheory`:
  the theories `T_Hopf`, `T_cocHopf`, `T_commHopf` and `T_coccomHopf`.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definitions 3.5
  to 3.7, Examples 3.19 and 3.20 (2)
-/

@[expose] public section

namespace UlmerBialgebras

namespace SMonHopfEx

open SigEx SMonPaths

/-- The function symbols of `σ_Hopf`. -/
inductive FnSym | mul | one | comul | counit | antipode
  deriving DecidableEq

/-- The fourteen equations: the twelve of a Hopf monoid, commutativity and cocommutativity. -/
inductive EqnSym
  | mulAssoc | oneMul | mulOne
  | comulAssoc | counitComul | comulCounit
  | mulComul | oneComul | mulCounit | oneCounit
  | antipodeLeft | antipodeRight
  | mulComm | comulComm
  deriving DecidableEq

/-- **The relative 1-signature `σ_Hopf` over `Σ_SMon`.** -/
@[reducible] def oneSig : OneSig smonSig where
  Srt := Unit
  sty := fun _ => ()
  Fn := FnSym
  fnty := fun _ => ()
  fndom := fun f => match f with
    | .mul => monTens sTm sTm
    | .one => monUnit
    | .comul => sTm
    | .counit => sTm
    | .antipode => sTm
  fncod := fun f => match f with
    | .mul => sTm
    | .one => sTm
    | .comul => monTens sTm sTm
    | .counit => monUnit
    | .antipode => sTm

/-! ## Arrows and paths of the term graph -/

/-- Closed terms over the sort of `σ_Hopf`. -/
abbrev CTm : Type := oneSig.CTrm ()

/-- The arrow attached to a function symbol. -/
def fnArr (f : FnSym) : oneSig.Arr (oneSig.fndom f) (oneSig.fncod f) :=
  OneSig.Arr.fn (sg := oneSig) f

/-! ## The theory -/

/-- `µ`, as a path. -/
def mulP : oneSig.Path (monTens sTm sTm) sTm := arrPath (fnArr FnSym.mul)

/-- `u`, as a path. -/
def oneP : oneSig.Path monUnit sTm := arrPath (fnArr FnSym.one)

/-- `δ`, as a path. -/
def comulP : oneSig.Path sTm (monTens sTm sTm) := arrPath (fnArr FnSym.comul)

/-- `ε`, as a path. -/
def counitP : oneSig.Path sTm monUnit := arrPath (fnArr FnSym.counit)

/-- `S`, as a path. -/
def antipodeP : oneSig.Path sTm sTm := arrPath (fnArr FnSym.antipode)

/-- The domain of an equation. -/
@[reducible] def eqnDom : EqnSym → CTm
  | .mulAssoc => monTens (monTens sTm sTm) sTm
  | .oneMul => monTens monUnit sTm
  | .mulOne => monTens sTm monUnit
  | .comulAssoc => sTm
  | .counitComul => sTm
  | .comulCounit => sTm
  | .mulComul => monTens sTm sTm
  | .oneComul => monUnit
  | .mulCounit => monTens sTm sTm
  | .oneCounit => monUnit
  | .antipodeLeft => sTm
  | .antipodeRight => sTm
  | .mulComm => monTens sTm sTm
  | .comulComm => sTm

/-- The codomain of an equation. -/
@[reducible] def eqnCod : EqnSym → CTm
  | .mulAssoc => sTm
  | .oneMul => sTm
  | .mulOne => sTm
  | .comulAssoc => monTens sTm (monTens sTm sTm)
  | .counitComul => monTens monUnit sTm
  | .comulCounit => monTens sTm monUnit
  | .mulComul => monTens sTm sTm
  | .oneComul => monTens sTm sTm
  | .mulCounit => monUnit
  | .oneCounit => monUnit
  | .antipodeLeft => sTm
  | .antipodeRight => sTm
  | .mulComm => sTm
  | .comulComm => monTens sTm sTm

open OneSig.Path in
/-- The first path of an equation. -/
def eqnLhs : ∀ r : EqnSym, oneSig.Path (eqnDom r) (eqnCod r)
  | .mulAssoc => comp (leftPath sTm mulP) mulP
  | .oneMul => comp (leftPath sTm oneP) mulP
  | .mulOne => comp (rightPath sTm oneP) mulP
  | .comulAssoc => comp comulP (rightPath sTm comulP)
  | .counitComul => comp comulP (leftPath sTm counitP)
  | .comulCounit => comp comulP (rightPath sTm counitP)
  | .mulComul => comp mulP comulP
  | .oneComul => comp oneP comulP
  | .mulCounit => comp mulP counitP
  | .oneCounit => comp oneP counitP
  | .antipodeLeft => comp comulP (comp (leftPath sTm antipodeP) mulP)
  | .antipodeRight => comp comulP (comp (rightPath sTm antipodeP) mulP)
  | .mulComm => comp (arrPath (symArr oneSig sTm sTm)) mulP
  | .comulComm => comp comulP (arrPath (symArr oneSig sTm sTm))

open OneSig.Path in
/-- The second path of an equation. -/
def eqnRhs : ∀ r : EqnSym, oneSig.Path (eqnDom r) (eqnCod r)
  | .mulAssoc => comp (arrPath (assocArr oneSig sTm sTm sTm)) (comp (rightPath sTm mulP) mulP)
  | .oneMul => arrPath (lunitArr oneSig sTm)
  | .mulOne => arrPath (runitArr oneSig sTm)
  | .comulAssoc =>
      comp comulP (comp (leftPath sTm comulP) (arrPath (assocArr oneSig sTm sTm sTm)))
  | .counitComul => arrPath (lunitInvArr oneSig sTm)
  | .comulCounit => arrPath (runitInvArr oneSig sTm)
  | .mulComul =>
      comp (tensPath comulP comulP)
        (comp (interchangeP oneSig sTm sTm sTm sTm) (tensPath mulP mulP))
  | .oneComul => comp (arrPath (lunitInvArr oneSig monUnit)) (tensPath oneP oneP)
  | .mulCounit => comp (tensPath counitP counitP) (arrPath (lunitArr oneSig monUnit))
  | .oneCounit => .nil _
  | .antipodeLeft => comp counitP oneP
  | .antipodeRight => comp counitP oneP
  | .mulComm => mulP
  | .comulComm => comulP

/-- The theory over `Σ_SMon` whose equations are those `r : EqnSym` with `P r`. -/
def theoryOn (P : EqnSym → Prop) : Theory oneSig where
  Eqn := Subtype P
  eqty := fun _ => ()
  dom := fun r => eqnDom r.1
  cod := fun r => eqnCod r.1
  lhs := fun r => eqnLhs r.1
  rhs := fun r => eqnRhs r.1

/-- The twelve equations of a Hopf monoid: all but commutativity and cocommutativity. -/
abbrev IsHopfEqn (r : EqnSym) : Prop := r ≠ .mulComm ∧ r ≠ .comulComm

/-- **The theory `T_Hopf` of Hopf algebras over `Σ_SMon`**: the twelve equations of a Hopf
monoid. -/
def hopfTheory : Theory oneSig := theoryOn IsHopfEqn

/-- **The theory `T_cocHopf` of cocommutative Hopf algebras over `Σ_SMon`**: the equations of
`T_Hopf` and cocommutativity. -/
def cocHopfTheory : Theory oneSig := theoryOn (· ≠ .mulComm)

/-- **The theory `T_commHopf` of commutative Hopf algebras over `Σ_SMon`**: the equations of
`T_Hopf` and commutativity. -/
def commHopfTheory : Theory oneSig := theoryOn (· ≠ .comulComm)

/-- **The theory `T_coccomHopf` of commutative and cocommutative Hopf algebras over `Σ_SMon`**:
the equations of `T_Hopf`, commutativity and cocommutativity. -/
def coccomHopfTheory : Theory oneSig := theoryOn fun _ => True

end SMonHopfEx

end UlmerBialgebras
