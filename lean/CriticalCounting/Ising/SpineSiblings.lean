import CriticalCounting.Ising.SpineAssemble

/-!
# Exact separation of direct siblings at a fixed parent allocation

The sequence of child launch events is ordinal. All children launched by one
position see the same blocked set. A position adds its label only after its
whole batch; earlier equal labels remain in the set. Both signs and masks
are retained in each child. The factorization here is pointwise, before
taking expectations or replacing any row.

Integration notes (review). Scope (review 2026-12-13). This module proves pointwise algebraic identities on device candidates. No law, sampling, micro-slot or integral appears. `signal (v,D) t = Device.obs H ord w v 0 t · avoid D ((treeRows ord v t).image label)` is the observation of a child tree with an inherited obstacle set D. It keeps the signed edge ratios t/w and the ancestor mask, but not the order sign (k = 0). With D = ∅, signal equals Device.obs at k = 0. `schedule D vs rs` lists one (launch label, inherited set) pair per child occurrence. The inherited set is D plus the labels of strictly earlier root positions, and a position's own label is added only after its whole batch (`schedule_at`, `schedule_bump`). `schedule_starts` identifies the labels with `starts vs F`. Under H.IsOrientation ord and an Unmasked root forest, `sibling_product` and `tree_product` prove signal(x,D,T) = (∏_{e∈T.1} t_e/w_e) · avoid(D, {x} ∪ root sites) · ∏_j signal(schedule (insert x D) (ord x T.1) (batches T.2))_j applied to (parts T.2)_j. In words, once the parent allocation is fixed, the masked signed test factorizes exactly into one factor per direct child occurrence. This is consistent with AncestorMask: siblings never mask one another, and earlier slot labels mask later-slot subtrees. `abs_signal` gives |signal| ≤ 1 under |t| ≤ w. The orientation hypothesis holds on the canonical model, since PortEvents.ToWord shows that Polymer.ordered is an IsOrientation (subcubic, loopless, injective rank). The module is an ingredient for the law-side identity, which would combine it with SpineMicroFibre.physical_regroup to integrate child IDs one occurrence at a time. That composition is not stated. Nothing here connects `evaluate` to graphTests, readChild packets, Micro.physical or SpineWitness.realized, and no expectation is taken. The module closes no recorded open item by itself. It does not discharge Supported, hm or the pool-support premise, and it does not touch Pool.Hybrid. `graph_swap`, cited in the tree_product docstring, is not in this repository. Related: SpineWindow.obs_split/safe_cut split the same mask along a preorder slice with a denied set, and `flag` restates `avoid` as an indicator. `schedule_len` and `schedule_at` are not used downstream. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-siblings (sha256 99dff4bd...); rechecked here.
-/
noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Siblings
open AncestorMask WeightedMultigraph Retain Station Bundle Device

variable {V E : Type} [DecidableEq V]

/-- A parent-local schedule: the second field records the inherited set
plus labels of positions strictly before this event. -/
def schedule : Finset V → List V → List ℕ → List (V × Finset V)
  | D, v :: vs, r :: rs => List.replicate r (v,D) ++ schedule (insert v D) vs rs
  | _, _, _ => []

theorem schedule_len (D : Finset V) (vs : List V) (rs : List ℕ)
    (hl : vs.length = rs.length) : (schedule D vs rs).length = rs.sum := by
  induction vs generalizing D rs with
  | nil => cases rs <;> simp [schedule] at hl ⊢
  | cons v vs ih =>
    cases rs with
    | nil => simp at hl
    | cons r rs =>
      rw [schedule, List.length_append, List.length_replicate,
        ih (insert v D) rs (by simpa using hl), List.sum_cons]

theorem schedule_bump (D : Finset V) (v : V) (vs : List V) (rs : List ℕ) (h : rs ≠ []) :
    schedule D (v::vs) (bump rs) = (v,D) :: schedule D (v::vs) rs := by
  cases rs with
  | nil => contradiction
  | cons r rs => simp [schedule, bump, List.replicate_succ]

/-- Exact launch test at every member of a batch, including same-label
sites and any number of earlier zero batches. No lookup by label. -/
theorem schedule_at (D : Finset V) (xs : List V) (cs : List ℕ)
    (hl : xs.length = cs.length) (v : V) (vs : List V) (r : ℕ) (rs : List ℕ)
    (j : ℕ) (h : j < r) :
    (schedule D (xs ++ v::vs) (cs ++ r::rs))[cs.sum + j]? =
      some (v,D ∪ xs.toFinset) := by
  induction xs generalizing D cs with
  | nil =>
    cases cs with
    | cons => simp at hl
    | nil =>
      simp only [List.nil_append, List.sum_nil, zero_add, schedule,
        List.toFinset_nil, union_empty]
      rw [List.getElem?_append_left (by simpa using h)]
      rw [List.getElem?_replicate, if_pos h]
  | cons u xs ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.cons_append, List.sum_cons, schedule]
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        show c + cs.sum + j - c = cs.sum + j by omega,
        ih (insert u D) cs (by simpa using hl)]
      simp [insert_union, union_insert]

theorem schedule_starts {ord : V → Finset E → List V}
    [Fintype V] [Fintype E] [DecidableEq E] {H : WeightedMultigraph V E} {W : Finset V}
    {vs : List V} {F : CycleForest E} (hu : Unmasked ord H W vs F) (D : Finset V) :
    (schedule D vs (batches F)).map Prod.fst = starts vs F := by
  induction F generalizing D vs with
  | nil => cases vs <;> simp [batches, schedule, starts]
  | skip F ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      simpa [batches, schedule, starts] using ih hu (insert v D)
  | cons C K F _ ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      have hn : batches F ≠ [] := by
        intro h
        have ht := batches_length hu.2.2
        simp [h] at ht
      rw [batches, schedule_bump D v vs _ hn, List.map_cons, ih hu.2.2 D, starts]

open Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_and (P R : Prop) : flag (P ∧ R) = flag P * flag R := by
  unfold flag
  by_cases hp : P
  · by_cases hr : R
    · rw [if_pos (And.intro hp hr), if_pos hp, if_pos hr, one_mul]
    · rw [if_neg (fun h : P ∧ R => hr h.2), if_neg hr, mul_zero]
  · rw [if_neg (fun h : P ∧ R => hp h.1), if_neg hp, zero_mul]

theorem inherited (D : Finset V) (R : Finset (Row V)) :
    Good D 0 R ↔ Safe R ∧ Disjoint D (R.image Row.label) := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs, Finset.disjoint_right.mpr ?_⟩
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact h a ha (Nat.zero_le _)
  · rintro ⟨hs,h⟩
    exact ⟨hs,fun a ha _ => Finset.disjoint_right.mp h (mem_image_of_mem _ ha)⟩

variable [Fintype V] [Fintype E] [DecidableEq E]
  {H : WeightedMultigraph V E} {ord : V → Finset E → List V} {W : Finset V}
  {vs : List V} {F : CycleForest E} {D : Finset V}

/-- The entire root polygon sees the external obstacle. Strict descendants
also see its entry label immediately. -/
theorem root_good (hu : Unmasked ord H W vs F) (v : V) (s : ℕ) :
    Good D s (insert ⟨v,s,s+1,s+1+F.size⟩ (rows ord s (s+1) vs F)) ↔
    Disjoint D (insert v vs.toFinset) ∧ Good (insert v D) (s+1) (rows ord s (s+1) vs F) := by
  rw [good_open (rows_bounds ord s (s+1) vs F), front_iff ord H (Nat.lt_succ_self s) hu]
  constructor
  · rintro ⟨hx,hs,hf⟩
    refine ⟨Finset.disjoint_right.mpr ?_, hf⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | h
    · exact hx
    · exact hs w (List.mem_toFinset.mp h)
  · rintro ⟨h,hf⟩
    exact ⟨Finset.disjoint_right.mp h (mem_insert_self _ _),
      fun w hw => Finset.disjoint_right.mp h (mem_insert_of_mem (List.mem_toFinset.mpr hw)),hf⟩

/-- Convert the preorder interval of a real child back to its local
zero-based observation. The residual set is the same on both sides. -/
theorem child_origin (ho : H.IsOrientation ord) (v : V) (C : Finset E) (s : ℕ)
    (hu : Unmasked ord H W (ord v C) F) :
    Good D s (insert ⟨v,s,s+1,s+1+F.size⟩ (rows ord s (s+1) (ord v C) F)) ↔
      Good D 0 (treeRows ord v ⟨C,F⟩) := by
  have hs := stack_iff ord H ho W (insert v D) (ord v C) F (Nat.lt_succ_self s)
  have hz := stack_iff ord H ho W (insert v D) (ord v C) F (Nat.lt_succ_self 0)
  rw [and_iff_right hu] at hs hz
  change _ ↔ Good D 0 (insert ⟨v,0,0+1,0+1+F.size⟩ (rows ord 0 (0+1) (ord v C) F))
  rw [root_good hu v s, root_good hu v 0, ← hs, ← hz]

variable (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (w : E → ℝ)

def signal (a : V × Finset V) (t : Retain.Tree E) : ℝ :=
  Device.obs H ord w a.1 0 t * avoid a.2 ((treeRows ord a.1 t).image Row.label)

theorem signal_good (v : V) (D : Finset V) (t : Retain.Tree E) :
    signal H ord w (v,D) t = flag (Good D 0 (treeRows ord v t)) * ratioW H w t := by
  classical
  by_cases h : Safe (treeRows ord v t)
  · by_cases hd : Disjoint D ((treeRows ord v t).image Row.label) <;>
      simp [signal, obs, avoid, flag, inherited, h, hd]
  · simp [signal, obs, avoid, flag, inherited, h]

theorem abs_signal (hw : ∀ f, |H.t f| ≤ w f) (a : V × Finset V) (t : Retain.Tree E) :
    |signal H ord w a t| ≤ 1 := by
  rw [signal, abs_mul]
  exact mul_le_one₀ (abs_obs_le H ord hw a.1 0 t) (abs_nonneg _) (abs_avoid_le _ _)

/-- Ordered child test, one term per child occurrence, not per label. -/
def evaluate : List (V × Finset V) → List (Retain.Tree E) → ℝ
  | a :: l, t :: r => signal H ord w a t * evaluate l r
  | _, _ => 1

theorem evaluate_ofFn {m : ℕ} (f : Fin m → V × Finset V) (g : Fin m → Retain.Tree E) :
    evaluate H ord w (List.ofFn f) (List.ofFn g) =
      ∏ j, signal H ord w (f j) (g j) := by
  induction m with
  | zero => simp [evaluate]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, evaluate, Fin.prod_univ_succ, ih]

/-- The current inherited set passes unchanged to every child of a
single launch position. Only a skip advances to the next launch position. -/
theorem sibling_product (ho : H.IsOrientation ord) (hu : Unmasked ord H W vs F)
    (D : Finset V) {p s : ℕ} (hp : p < s) :
    flag (Good D s (rows ord p s vs F)) * F.weight (fun e => H.t e / w e) =
      evaluate H ord w (schedule D vs (batches F)) (parts F) := by
  induction F generalizing vs D p s with
  | nil =>
    cases vs with
    | nil => simp [rows, AncestorMask.Good, Safe, flag, CycleForest.weight, schedule, parts, evaluate]
    | cons => simp [Unmasked] at hu
  | skip F ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      rw [rows, good_close hp (rows_bounds ord p s vs F), CycleForest.weight, batches, parts]
      simpa [schedule] using ih hu (insert v D) hp
  | cons C K F _ ih =>
    cases vs with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      have hn : batches F ≠ [] := by
        intro h
        have ht := batches_length hu.2.2
        simp [h] at ht
      have hb := rows_bounds ord s (s+1) (ord v C) K
      rw [rows, good_join hp (by omega : s ≤ s+1+K.size)
        (bounds_open (x := v) hb (Nat.le_add_right ..))
        (rows_bounds ord p (s+1+K.size) (v::vs) F),
        child_origin ho v C s hu.2.1, flag_and, batches, schedule_bump D v vs _ hn, parts,
        evaluate, signal_good, ← ih hu.2.2 D (p := p) (s := s+1+K.size) (by omega),
        CycleForest.weight, ratioW]
      change _ = _ * ((∏ e ∈ C, H.t e / w e) * K.weight (fun e => H.t e / w e)) * _
      ring

/-- The exact one-level identity for the same signed test as graph_swap.
There is no product of child marginals until the parent allocation, all
earlier positions, and the inherited set D are fixed. -/
theorem tree_product (ho : H.IsOrientation ord) (x : V) (T : Retain.Tree E)
    (hu : Unmasked ord H W (ord x T.1) T.2) (D : Finset V) :
    signal H ord w (x,D) T =
      ((∏ e ∈ T.1, H.t e / w e) * avoid D (insert x (ord x T.1).toFinset)) *
        evaluate H ord w (schedule (insert x D) (ord x T.1) (batches T.2)) (parts T.2) := by
  rw [signal_good, treeRows, root_good hu x 0, flag_and, ratioW,
    ← sibling_product H ord w ho hu (insert x D) (Nat.lt_succ_self 0)]
  have he : flag (Disjoint D (insert x (ord x T.1).toFinset)) =
      avoid D (insert x (ord x T.1).toFinset) := by
    unfold avoid flag
    split_ifs <;> rfl
  rw [he]
  ring

end CriticalCounting.Ising.Spine.Siblings
