module

public import Mathlib.CategoryTheory.Presentable.SharplyLT.Basic

/-!
# Directed subsets closed under witnesses

Let `λ ⊲ κ` be regular cardinals (Mathlib's `Cardinal.SharplyLT`; in the code `κ₁` and `κ₂`) and
let `J` be a `λ`-directed partially ordered type. Mathlib's
`Cardinal.SharplyLT.exists_isCardinalFiltered_set` says that every `κ`-small subset of `J` is
contained in a `κ`-small `λ`-directed subset. This file adds a closure condition: given *witness
sets* `wit j k` of cardinality `< κ` for all `j, k : J`, the subset can be chosen so that
`wit j k ⊆ S` for all `j, k ∈ S` (`Cardinal.SharplyLT.exists_isCardinalFiltered_set_closed₂`). The
subset is the union of a transfinite chain of length `λ`: at each step the current subset is first
enlarged by Mathlib's lemma, and then the witnesses of all pairs of its elements are added.
Regularity of `λ` makes the union `λ`-directed; regularity of `κ`, together with `λ < κ`, makes it
`κ`-small. Consequently the `κ`-small `λ`-directed subsets closed under the witnesses
(`Cardinal.SharplyLT.witnessClosedSubsets`) cover `J` and form a `κ`-directed family; this is the
family over which an object presented by a `λ`-directed diagram is regrouped when a structure on it
is repaired at later stages of the diagram.

## Main results

* `Cardinal.SharplyLT.exists_isCardinalFiltered_set_closed₂`: witnesses attached to pairs;
* `Cardinal.SharplyLT.exists_isCardinalFiltered_set_closed`: witnesses attached to elements;
* `Cardinal.SharplyLT.witnessClosedSubsets`: the `κ`-small `λ`-directed subsets closed under the
  witnesses, with `witnessClosedSubsets.exists_mem` (they cover `J`) and
  `isCardinalFiltered_witnessClosedSubsets` (they form a `κ`-directed poset);
* `CategoryTheory.IsCardinalAccessibleCategory.exists_directed_colimitPresentation`: every object of
  a `λ`-accessible category is the colimit of a `λ`-directed diagram, indexed by a partial order,
  of `λ`-presentable objects.

## References

* [J. Adámek, J. Rosický, *Locally Presentable and Accessible Categories*][LPC]
-/

@[expose] public section

universe w v u

open CategoryTheory Limits

namespace Cardinal.SharplyLT

section WitnessClosure

/-! Auxiliary definitions for the proof of `exists_isCardinalFiltered_set_closed₂`. -/

variable {J : Type w}

/-- One step of the closure: enlarge `V` to `dir V` and add the witnesses `wit j k` of all
pairs of elements of `dir V`. -/
private def step (dir : Set J → Set J) (wit : J → J → Set J) (V : Set J) : Set J :=
  dir V ∪ ⋃ (p : dir V × dir V), wit p.1.1 p.2.1

private lemma dir_subset_step (dir : Set J → Set J) (wit : J → J → Set J) (V : Set J) :
    dir V ⊆ step dir wit V :=
  Set.subset_union_left

private lemma wit_subset_step (dir : Set J → Set J) (wit : J → J → Set J) (V : Set J)
    {j k : J} (hj : j ∈ dir V) (hk : k ∈ dir V) : wit j k ⊆ step dir wit V :=
  (Set.subset_iUnion (fun (p : dir V × dir V) ↦ wit p.1.1 p.2.1) ⟨⟨j, hj⟩, ⟨k, hk⟩⟩).trans
    Set.subset_union_right

/-- The transfinite iteration of `step`, of length `κ₁`, starting from `U`. -/
private noncomputable def seq (κ₁ : Cardinal.{w}) (dir : Set J → Set J) (wit : J → J → Set J)
    (U : Set J) : κ₁.ord.ToType → Set J
  | a => U ∪ ⋃ (b : {b : κ₁.ord.ToType // b < a}), step dir wit (seq κ₁ dir wit U b.1)
  termination_by a => a
  decreasing_by exact b.2

variable {κ₁ : Cardinal.{w}} {dir : Set J → Set J} {wit : J → J → Set J} {U : Set J}

private lemma seq_eq (a : κ₁.ord.ToType) :
    seq κ₁ dir wit U a =
      U ∪ ⋃ (b : {b : κ₁.ord.ToType // b < a}), step dir wit (seq κ₁ dir wit U b.1) := by
  rw [seq]

private lemma subset_seq (a : κ₁.ord.ToType) : U ⊆ seq κ₁ dir wit U a := by
  rw [seq_eq]
  exact Set.subset_union_left

private lemma step_seq_subset {a b : κ₁.ord.ToType} (hb : b < a) :
    step dir wit (seq κ₁ dir wit U b) ⊆ seq κ₁ dir wit U a := by
  rw [seq_eq (a := a)]
  exact Set.subset_union_of_subset_right
    (Set.subset_iUnion (fun (c : {b' : κ₁.ord.ToType // b' < a}) ↦
      step dir wit (seq κ₁ dir wit U c.1)) ⟨b, hb⟩) _

private lemma seq_mono (hdir : ∀ V, V ⊆ dir V) {a b : κ₁.ord.ToType} (hb : b ≤ a) :
    seq κ₁ dir wit U b ⊆ seq κ₁ dir wit U a := by
  rcases eq_or_lt_of_le hb with rfl | h
  · exact subset_rfl
  · exact (hdir _).trans ((dir_subset_step dir wit _).trans (step_seq_subset h))

end WitnessClosure

variable {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]

/-- **Directed subsets closed under witnesses.** Let `κ₁ ⊲ κ₂` and let `J` be a `κ₁`-directed
partially ordered type with a set `wit j k` of fewer than `κ₂` witnesses for all `j, k : J`.
Then every subset `U` of `J` of cardinality `< κ₂` is contained in a `κ₁`-directed subset `S` of
cardinality `< κ₂` with `wit j k ⊆ S` for all `j, k ∈ S`. -/
theorem exists_isCardinalFiltered_set_closed₂ (hsharp : κ₁.SharplyLT κ₂) {J : Type w}
    [PartialOrder J] [IsCardinalFiltered J κ₁] (wit : J → J → Set J)
    (hwit : ∀ j k, HasCardinalLT (wit j k) κ₂) (U : Set J) (hU : HasCardinalLT U κ₂) :
    ∃ S : Set J, U ⊆ S ∧ IsCardinalFiltered S κ₁ ∧ HasCardinalLT S κ₂ ∧
      ∀ j ∈ S, ∀ k ∈ S, wit j k ⊆ S := by
  classical
  have hκ : Cardinal.aleph0 ≤ κ₂ := Cardinal.IsRegular.aleph0_le Fact.out
  -- A choice of a `κ₁`-directed superset of each small set.
  have hdir (V : Set J) : ∃ (B : Set J), V ⊆ B ∧
      (HasCardinalLT V κ₂ → IsCardinalFiltered B κ₁ ∧ HasCardinalLT B κ₂) := by
    by_cases hV : HasCardinalLT V κ₂
    · obtain ⟨B, h₁, h₂, h₃⟩ := hsharp.exists_isCardinalFiltered_set V hV
      exact ⟨B, h₁, fun _ ↦ ⟨h₂, h₃⟩⟩
    · exact ⟨V, subset_rfl, fun h' ↦ (hV h').elim⟩
  choose dir hdir₁ hdir₂ using hdir
  have hκ₁ : HasCardinalLT κ₁.ord.ToType κ₂ := by
    simpa [hasCardinalLT_iff_cardinal_mk_lt] using hsharp.lt
  -- One step (directed hull plus witnesses) and the transfinite sequence stay small.
  have hstep (V : Set J) (hV : HasCardinalLT V κ₂) :
      HasCardinalLT (step dir wit V) κ₂ :=
    hasCardinalLT_union hκ (hdir₂ V hV).2
      (hasCardinalLT_iUnion _ (hasCardinalLT_prod hκ (hdir₂ V hV).2 (hdir₂ V hV).2)
        (fun _ ↦ hwit _ _))
  have hseq (a : κ₁.ord.ToType) : HasCardinalLT (seq κ₁ dir wit U a) κ₂ := by
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      rw [seq_eq]
      exact hasCardinalLT_union hκ hU (hasCardinalLT_iUnion _
        (hκ₁.of_injective _ Subtype.val_injective) (fun b ↦ hstep _ (ih b.1 b.2)))
  have : NoMaxOrder κ₁.ord.ToType := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  have hne : Nonempty κ₁.ord.ToType := IsCardinalFiltered.nonempty κ₁.ord.ToType κ₁
  -- `S` is the union of the sequence: it contains `U`, is small, directed and closed.
  refine ⟨⋃ a, seq κ₁ dir wit U a, ?_, ?_, hasCardinalLT_iUnion _ hκ₁ hseq, ?_⟩
  · exact (subset_seq hne.some).trans (Set.subset_iUnion _ hne.some)
  · refine isCardinalFiltered_preorder _ _ (fun K s hK ↦ ?_)
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    choose a ha using fun k ↦ Set.mem_iUnion.1 (s k).2
    let c := IsCardinalFiltered.max a hK
    have hc (k : K) : (s k).1 ∈ dir (seq κ₁ dir wit U c) :=
      hdir₁ _ (seq_mono hdir₁ (leOfHom (IsCardinalFiltered.toMax a hK k)) (ha k))
    have := (hdir₂ _ (hseq c)).1
    let m := IsCardinalFiltered.max (fun k ↦ (⟨(s k).1, hc k⟩ : dir (seq κ₁ dir wit U c))) hK
    obtain ⟨c', hc'⟩ := exists_gt c
    refine ⟨⟨m.1, Set.mem_iUnion.2 ⟨c', step_seq_subset hc' (dir_subset_step _ _ _ m.2)⟩⟩,
      fun k ↦ ?_⟩
    exact leOfHom (IsCardinalFiltered.toMax
      (fun k ↦ (⟨(s k).1, hc k⟩ : dir (seq κ₁ dir wit U c))) hK k)
  · intro j hj k hk
    obtain ⟨a₁, ha₁⟩ := Set.mem_iUnion.1 hj
    obtain ⟨a₂, ha₂⟩ := Set.mem_iUnion.1 hk
    obtain ⟨a', ha'⟩ := exists_gt (max a₁ a₂)
    exact (wit_subset_step dir wit _ (hdir₁ _ (seq_mono hdir₁ (le_max_left _ _) ha₁))
      (hdir₁ _ (seq_mono hdir₁ (le_max_right _ _) ha₂))).trans
        ((step_seq_subset ha').trans (Set.subset_iUnion _ a'))

/-- Let `κ₁ ⊲ κ₂` and let `J` be a `κ₁`-directed partially ordered type in which each element `j`
has a set `wit j` of fewer than `κ₂` witnesses. Then any subset `U` of `J` of cardinality `< κ₂`
is contained in a `κ₁`-directed subset `A` of cardinality `< κ₂` that is closed under
witnesses. -/
theorem exists_isCardinalFiltered_set_closed (hsharp : κ₁.SharplyLT κ₂) {J : Type w}
    [PartialOrder J] [IsCardinalFiltered J κ₁] (wit : J → Set J)
    (hwit : ∀ j, HasCardinalLT (wit j) κ₂) (U : Set J) (hU : HasCardinalLT U κ₂) :
    ∃ (A : Set J), U ⊆ A ∧ IsCardinalFiltered A κ₁ ∧ HasCardinalLT A κ₂ ∧
      ∀ j ∈ A, wit j ⊆ A := by
  obtain ⟨A, hUA, hA, hAκ, hclosed⟩ :=
    exists_isCardinalFiltered_set_closed₂ hsharp (fun j _ => wit j) (fun j _ => hwit j) U hU
  exact ⟨A, hUA, hA, hAκ, fun j hj => hclosed j hj j hj⟩

/-! ## The family of witness-closed subsets -/

variable {α : Type w} [PartialOrder α]

variable (κ₁ κ₂) in
/-- The `κ₂`-small `κ₁`-directed subsets of a partially ordered type (Mathlib's
`Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT`) which are closed under a family of
witnesses. -/
def witnessClosedSubsets (α : Type w) [PartialOrder α] (wit : α → α → Set α) : Set (Set α) :=
  {S | IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ α S ∧ ∀ j ∈ S, ∀ k ∈ S, wit j k ⊆ S}

variable {wit : α → α → Set α}

namespace witnessClosedSubsets

omit [Fact κ₂.IsRegular] in
/-- A witness-closed subset contains the witnesses `wit j k` of any two of its elements. -/
lemma wit_subset (S : witnessClosedSubsets κ₁ κ₂ α wit) {j : α} (hj : j ∈ S.1) {k : α}
    (hk : k ∈ S.1) : wit j k ⊆ S.1 := S.2.2 j hj k hk

/-- A witness-closed `κ₂`-small `κ₁`-directed subset is `κ₁`-filtered as a full subposet. -/
instance isCardinalFiltered (S : witnessClosedSubsets κ₁ κ₂ α wit) :
    IsCardinalFiltered {x : α // x ∈ S.1} κ₁ :=
  S.2.1.1

/-- A witness-closed `κ₂`-small `κ₁`-directed subset has fewer than `κ₂` arrows. -/
lemma hasCardinalLT_arrow (S : witnessClosedSubsets κ₁ κ₂ α wit) :
    HasCardinalLT (Arrow {x : α // x ∈ S.1}) κ₂ :=
  (hasCardinalLT_arrow_iff_of_isThin _ _ (Cardinal.IsRegular.aleph0_le Fact.out)).2 S.2.1.2

variable [IsCardinalFiltered α κ₁]

/-- Every subset `U` of cardinality `< κ₂` of a `κ₁`-directed partially ordered type lies in some
witness-closed `κ₂`-small `κ₁`-directed subset (for `κ₁ ⊲ κ₂` and `κ₂`-small witness sets). -/
lemma exists_superset (hsharp : κ₁.SharplyLT κ₂)
    (hwit : ∀ j k, HasCardinalLT (wit j k) κ₂) (U : Set α) (hU : HasCardinalLT U κ₂) :
    ∃ S : witnessClosedSubsets κ₁ κ₂ α wit, U ⊆ S.1 := by
  obtain ⟨S, hUS, hS, hSκ, hclosed⟩ :=
    exists_isCardinalFiltered_set_closed₂ hsharp wit hwit U hU
  exact ⟨⟨S, ⟨hS, hSκ⟩, hclosed⟩, hUS⟩

/-- Every element of a `κ₁`-directed partially ordered type lies in some witness-closed
`κ₂`-small `κ₁`-directed subset (for `κ₁ ⊲ κ₂` and `κ₂`-small witness sets). -/
lemma exists_mem (hsharp : κ₁.SharplyLT κ₂)
    (hwit : ∀ j k, HasCardinalLT (wit j k) κ₂) (j : α) :
    ∃ S : witnessClosedSubsets κ₁ κ₂ α wit, j ∈ S.1 := by
  obtain ⟨S, hS⟩ := exists_superset hsharp hwit {j}
    (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))
  exact ⟨S, hS rfl⟩

end witnessClosedSubsets

/-- The witness-closed `κ₂`-small `κ₁`-directed subsets form a `κ₂`-directed poset (for
`κ₁ ⊲ κ₂` and `κ₂`-small witness sets). -/
lemma isCardinalFiltered_witnessClosedSubsets [IsCardinalFiltered α κ₁]
    (hsharp : κ₁.SharplyLT κ₂) (hwit : ∀ j k, HasCardinalLT (wit j k) κ₂) :
    IsCardinalFiltered (witnessClosedSubsets κ₁ κ₂ α wit) κ₂ := by
  refine isCardinalFiltered_preorder _ _ (fun {K} s hs => ?_)
  rw [← hasCardinalLT_iff_cardinal_mk_lt] at hs
  obtain ⟨R, hR⟩ := witnessClosedSubsets.exists_superset hsharp hwit (⋃ k : K, (s k).1)
    (hasCardinalLT_iUnion _ hs (fun k => (s k).2.1.2))
  exact ⟨R, fun k x hx => hR (Set.mem_iUnion.2 ⟨k, hx⟩)⟩

end Cardinal.SharplyLT

namespace CategoryTheory.IsCardinalAccessibleCategory

/-- Every object of a `κ`-accessible category is the colimit of a `κ`-directed diagram, indexed by
a partial order, of `κ`-presentable objects. -/
theorem exists_directed_colimitPresentation {C : Type u} [Category.{v} C] (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ] (X : C) :
    ∃ (α : Type w) (_ : PartialOrder α) (_ : IsCardinalFiltered α κ) (D : α ⥤ C)
      (c : Cocone D) (_ : IsColimit c), c.pt = X ∧ ∀ j, IsCardinalPresentable (D.obj j) κ := by
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape X
  obtain ⟨α, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ
  let p := p₀.reindex F
  exact ⟨α, _, inferInstance, p.diag, p.cocone, p.isColimit, rfl, p.prop_diag_obj⟩

end CategoryTheory.IsCardinalAccessibleCategory
