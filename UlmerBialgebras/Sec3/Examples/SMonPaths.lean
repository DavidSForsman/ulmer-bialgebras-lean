module

public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import UlmerBialgebras.Sec3.Syntax.PathOps
public import UlmerBialgebras.Sec3.Examples.SignatureEx

/-!
# Arrows and paths of the term graph over `Σ_SMon`

Let `σ` be a 1-signature relative to the symmetric monoidal 2-signature `Σ_SMon`
(`UlmerBialgebras.SigEx.smonSig`, Examples 3.19). This file names the arrows and paths of the term
graph `G_σ` (Definition 3.6) from which theories over `Σ_SMon` are written:

* the images `g □ b` and `a □ g` of an arrow `g` in one slot of `□`, and the images of paths;
* the instances `α`, `α⁻¹`, `λ`, `λ⁻¹`, `ρ`, `ρ⁻¹` and `σ` of the transformation symbols of
  `Σ_SMon` at closed terms;
* the interchange path `(t₁ □ t₂) □ (t₃ □ t₄) → (t₁ □ t₃) □ (t₂ □ t₄)` of Mathlib's `tensorμ`.

The theories of Hopf algebras (`UlmerBialgebras.Sec3.Examples.SMonHopfEx`) and of comonoids are
written with them. Their values in the
`Σ_SMon`-model of a symmetric monoidal category are computed in
`UlmerBialgebras/Sec6/Lemmas/SMonSigCalc.lean`.

## Main definitions

* `UlmerBialgebras.SMonPaths.sTm`: the sort of a one-sorted signature, as a term.
* `UlmerBialgebras.SMonPaths.leftPath`, `rightPath`, `tensPath`: the images of paths under `□`.
* `UlmerBialgebras.SMonPaths.assocArr`, `lunitArr`, `runitArr`, `symArr`, and `assocInvArr`,
  `lunitInvArr`, `runitInvArr`: the instances of the transformation symbols.
* `UlmerBialgebras.SMonPaths.interchangeP`: the interchange path.

## References

* [D. Forsman, *A Syntactic Approach to Ulmer's Bialgebras*][forsman2026syntactic], Definition 3.6,
  Examples 3.19 and 3.20
-/

@[expose] public section

namespace UlmerBialgebras

namespace SMonPaths

open SigEx

/-! ## Terms -/

/-- Substitution into a variable `v` returns `sub v`. -/
@[simp] lemma subst_var {V W : Type} {vty : V → Unit} {wty : W → Unit}
    (sub : ∀ v : V, Trm monFunSig wty (vty v)) (v : V) :
    (Trm.var v : Trm monFunSig vty (vty v)).subst sub = sub v := rfl

/-- Substitution commutes with the term `a □ b`. -/
@[simp] lemma subst_monTens {V W : Type} {vty : V → Unit} {wty : W → Unit}
    (sub : ∀ v : V, Trm monFunSig wty (vty v)) (a b : Trm monFunSig vty ()) :
    (monTens a b).subst sub = monTens (a.subst sub) (b.subst sub) := by
  rw [Trm.subst]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Substitution fixes the term `I`. -/
@[simp] lemma subst_monUnit {V W : Type} {vty : V → Unit} {wty : W → Unit}
    (sub : ∀ v : V, Trm monFunSig wty (vty v)) : (monUnit (vty := vty)).subst sub = monUnit := by
  rw [Trm.subst]
  congr 1
  funext i
  exact i.elim0

/-- The sort `s` of a one-sorted signature, as a term. -/
@[reducible] def sTm : Trm monFunSig (fun _ : Unit => ()) () := .var ()

/-! ## Arrows and paths of the term graph -/

variable {sg : OneSig smonSig}

/-- The image `g □ b` of an arrow in the left slot of `□`. -/
def leftArr {a a' : sg.CTrm ()} (b : sg.CTrm ()) (g : sg.Arr a a') :
    sg.Arr (monTens a b) (monTens a' b) :=
  OneSig.Arr.app (sg := sg) MonFun.tens 0 ![a, b] ![a', b]
    (fun j hj => by fin_cases j <;> simp_all) g

/-- The image `a □ g` of an arrow in the right slot of `□`. -/
def rightArr (a : sg.CTrm ()) {b b' : sg.CTrm ()} (g : sg.Arr b b') :
    sg.Arr (monTens a b) (monTens a b') :=
  OneSig.Arr.app (sg := sg) MonFun.tens 1 ![a, b] ![a, b']
    (fun j hj => by fin_cases j <;> simp_all) g

/-- A single arrow, as a path. -/
def arrPath {t t' : sg.CTrm ()} (g : sg.Arr t t') : sg.Path t t' := .cons g (.nil _)

/-- The image `p □ b` of a path in the left slot of `□`. -/
def leftPath (b : sg.CTrm ()) :
    ∀ {a t : sg.CTrm ()}, sg.Path a t → sg.Path (monTens a b) (monTens t b)
  | _, _, .nil _ => .nil _
  | _, _, .cons g p => .cons (leftArr b g) (leftPath b p)

/-- The image `a □ p` of a path in the right slot of `□`. -/
def rightPath (a : sg.CTrm ()) :
    ∀ {b t : sg.CTrm ()}, sg.Path b t → sg.Path (monTens a b) (monTens a t)
  | _, _, .nil _ => .nil _
  | _, _, .cons g p => .cons (rightArr a g) (rightPath a p)

/-- The image `p □ q` of a pair of paths: it changes the left slot first. -/
def tensPath {a a' b b' : sg.CTrm ()} (p : sg.Path a a') (q : sg.Path b b') :
    sg.Path (monTens a b) (monTens a' b') :=
  OneSig.Path.comp (leftPath b p) (rightPath a' q)

/-! ### Instances of the transformation symbols -/

/-- The source of `α`, instantiated at `t₁, t₂, t₃`, is `(t₁ □ t₂) □ t₃`. -/
lemma subst_assoc_src (t₁ t₂ t₃ : sg.CTrm ()) :
    (smonSig.trsrc SMonTr.assoc).subst ![t₁, t₂, t₃] = monTens (monTens t₁ t₂) t₃ := by
  simp [smonSig]

/-- The target of `α`, instantiated at `t₁, t₂, t₃`, is `t₁ □ (t₂ □ t₃)`. -/
lemma subst_assoc_tgt (t₁ t₂ t₃ : sg.CTrm ()) :
    (smonSig.trtgt SMonTr.assoc).subst ![t₁, t₂, t₃] = monTens t₁ (monTens t₂ t₃) := by
  simp [smonSig]

/-- The source of `α⁻¹`, instantiated at `t₁, t₂, t₃`, is `t₁ □ (t₂ □ t₃)`. -/
lemma subst_assocInv_src (t₁ t₂ t₃ : sg.CTrm ()) :
    (smonSig.trsrc SMonTr.assocInv).subst ![t₁, t₂, t₃] = monTens t₁ (monTens t₂ t₃) := by
  simp [smonSig]

/-- The target of `α⁻¹`, instantiated at `t₁, t₂, t₃`, is `(t₁ □ t₂) □ t₃`. -/
lemma subst_assocInv_tgt (t₁ t₂ t₃ : sg.CTrm ()) :
    (smonSig.trtgt SMonTr.assocInv).subst ![t₁, t₂, t₃] = monTens (monTens t₁ t₂) t₃ := by
  simp [smonSig]

/-- The source of `λ`, instantiated at `t`, is `I □ t`. -/
lemma subst_lunit_src (t : sg.CTrm ()) :
    (smonSig.trsrc SMonTr.lunit).subst ![t] = monTens monUnit t := by
  simp [smonSig]

/-- The target of `λ`, instantiated at `t`, is `t`. -/
lemma subst_lunit_tgt (t : sg.CTrm ()) : (smonSig.trtgt SMonTr.lunit).subst ![t] = t := rfl

/-- The source of `λ⁻¹`, instantiated at `t`, is `t`. -/
lemma subst_lunitInv_src (t : sg.CTrm ()) : (smonSig.trsrc SMonTr.lunitInv).subst ![t] = t :=
  rfl

/-- The target of `λ⁻¹`, instantiated at `t`, is `I □ t`. -/
lemma subst_lunitInv_tgt (t : sg.CTrm ()) :
    (smonSig.trtgt SMonTr.lunitInv).subst ![t] = monTens monUnit t := by
  simp [smonSig]

/-- The source of `ρ`, instantiated at `t`, is `t □ I`. -/
lemma subst_runit_src (t : sg.CTrm ()) :
    (smonSig.trsrc SMonTr.runit).subst ![t] = monTens t monUnit := by
  simp [smonSig]

/-- The target of `ρ`, instantiated at `t`, is `t`. -/
lemma subst_runit_tgt (t : sg.CTrm ()) : (smonSig.trtgt SMonTr.runit).subst ![t] = t := rfl

/-- The source of `ρ⁻¹`, instantiated at `t`, is `t`. -/
lemma subst_runitInv_src (t : sg.CTrm ()) : (smonSig.trsrc SMonTr.runitInv).subst ![t] = t :=
  rfl

/-- The target of `ρ⁻¹`, instantiated at `t`, is `t □ I`. -/
lemma subst_runitInv_tgt (t : sg.CTrm ()) :
    (smonSig.trtgt SMonTr.runitInv).subst ![t] = monTens t monUnit := by
  simp [smonSig]

/-- The source of the symmetry, instantiated at `t₁, t₂`, is `t₁ □ t₂`. -/
lemma subst_sym_src (t₁ t₂ : sg.CTrm ()) :
    (smonSig.trsrc SMonTr.sym).subst ![t₁, t₂] = monTens t₁ t₂ := by
  simp [smonSig]

/-- The target of the symmetry, instantiated at `t₁, t₂`, is `t₂ □ t₁`. -/
lemma subst_sym_tgt (t₁ t₂ : sg.CTrm ()) :
    (smonSig.trtgt SMonTr.sym).subst ![t₁, t₂] = monTens t₂ t₁ := by
  simp [smonSig]

variable (sg)

/-- The instance `α_{t₁,t₂,t₃}` of the associator. -/
def assocArr (t₁ t₂ t₃ : sg.CTrm ()) :
    sg.Arr (monTens (monTens t₁ t₂) t₃) (monTens t₁ (monTens t₂ t₃)) :=
  OneSig.Arr.transport (subst_assoc_src t₁ t₂ t₃) (subst_assoc_tgt t₁ t₂ t₃)
    (OneSig.Arr.tr (sg := sg) SMonTr.assoc ![t₁, t₂, t₃])

/-- The instance `α⁻¹_{t₁,t₂,t₃}` of the inverse associator. -/
def assocInvArr (t₁ t₂ t₃ : sg.CTrm ()) :
    sg.Arr (monTens t₁ (monTens t₂ t₃)) (monTens (monTens t₁ t₂) t₃) :=
  OneSig.Arr.transport (subst_assocInv_src t₁ t₂ t₃) (subst_assocInv_tgt t₁ t₂ t₃)
    (OneSig.Arr.tr (sg := sg) SMonTr.assocInv ![t₁, t₂, t₃])

/-- The instance `λ_t` of the left unitor. -/
def lunitArr (t : sg.CTrm ()) : sg.Arr (monTens monUnit t) t :=
  OneSig.Arr.transport (subst_lunit_src t) (subst_lunit_tgt t)
    (OneSig.Arr.tr (sg := sg) SMonTr.lunit ![t])

/-- The instance `λ⁻¹_t` of the inverse left unitor. -/
def lunitInvArr (t : sg.CTrm ()) : sg.Arr t (monTens monUnit t) :=
  OneSig.Arr.transport (subst_lunitInv_src t) (subst_lunitInv_tgt t)
    (OneSig.Arr.tr (sg := sg) SMonTr.lunitInv ![t])

/-- The instance `ρ_t` of the right unitor. -/
def runitArr (t : sg.CTrm ()) : sg.Arr (monTens t monUnit) t :=
  OneSig.Arr.transport (subst_runit_src t) (subst_runit_tgt t)
    (OneSig.Arr.tr (sg := sg) SMonTr.runit ![t])

/-- The instance `ρ⁻¹_t` of the inverse right unitor. -/
def runitInvArr (t : sg.CTrm ()) : sg.Arr t (monTens t monUnit) :=
  OneSig.Arr.transport (subst_runitInv_src t) (subst_runitInv_tgt t)
    (OneSig.Arr.tr (sg := sg) SMonTr.runitInv ![t])

/-- The instance `σ_{t₁,t₂}` of the symmetry. -/
def symArr (t₁ t₂ : sg.CTrm ()) : sg.Arr (monTens t₁ t₂) (monTens t₂ t₁) :=
  OneSig.Arr.transport (subst_sym_src t₁ t₂) (subst_sym_tgt t₁ t₂)
    (OneSig.Arr.tr (sg := sg) SMonTr.sym ![t₁, t₂])

/-- **The interchange path** `(t₁ □ t₂) □ (t₃ □ t₄) → (t₁ □ t₃) □ (t₂ □ t₄)`: the associator,
then `t₁ □ (α⁻¹ ; σ □ t₄ ; α)`, then the inverse associator, as in Mathlib's `tensorμ`. -/
def interchangeP (t₁ t₂ t₃ t₄ : sg.CTrm ()) :
    sg.Path (monTens (monTens t₁ t₂) (monTens t₃ t₄)) (monTens (monTens t₁ t₃) (monTens t₂ t₄)) :=
  .cons (assocArr sg t₁ t₂ (monTens t₃ t₄)) <|
    .cons (rightArr t₁ (assocInvArr sg t₂ t₃ t₄)) <|
      .cons (rightArr t₁ (leftArr t₄ (symArr sg t₂ t₃))) <|
        .cons (rightArr t₁ (assocArr sg t₃ t₂ t₄)) <|
          .cons (assocInvArr sg t₁ t₃ (monTens t₂ t₄)) (.nil _)

end SMonPaths

end UlmerBialgebras
