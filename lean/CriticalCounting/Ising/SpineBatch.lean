import CriticalCounting.Ising.SpineRetain
import CriticalCounting.Ising.Proposal.Batch

/-!
# Bernoulli-capped allocation law on the actual component slots

For a fixed batch vector the consumed-child index, and hence all row
denominators, are fixed independently of the Bernoulli bits. The restored
bit weight `thin` may depend on the whole vector. We identify the actual
discounted local mass in SpineRetain with Proposal.Batch.proposal and the
omission with Proposal.Batch.omitted, not merely an upper bound.

This uses sites in the given order. Identifying these sites, weights, and
the multiplicity of stopped paths with the polymer enumeration is separate.

Integration notes (review). Scope (review 2026-12-13). This module uses the Bernoulli-bit counter from Proposal.Batch and the spine route, not the paper's §1.4 rounded-logarithm counter. It proves the route's identity (1) for the batch/bit part only (component_slice), with `thin` playing the role of R(C,r). It also identifies the unrounded local mass `pre` with Σ_C ξ w(C) 2^B Batch.proposal (pre_proposal), and its deficit against ξ·compHat(b) with Σ_C ξ w(C) Batch.omitted (pre_omitted). These are identities between real numbers. `run` is not yet realized as a stochastic kernel or Appendix A Markov tree, the walk factors (3d, 1/(d h(last))) and the record-to-candidate bijection are not covered, and no lemma states that Σ over allocations of `paid` equals `proposal`. In `capped_query` the Valid hypotheses (`ht`: T ≤ 1/8, `hb`: every b a v ≤ T v) are assumed, not derived. Deriving them from Down and a PolymerSupersolution needs a strong induction on shape nodes, which is not provided. capped_query is query_error with Capped supplied, so it does not use the Batch identification. Its bias term Σ_s (exactMass − ξ^-(k+1) b) is not bounded here. Still open: combining pre_omitted with Batch.omitted_exp, propagating the deficit through the tree (Device.place_deficit, after converting discounted to undiscounted masses), bounding the rounding loss b vs pre, and the bridge to WalkNorm.RetainedBudget.Tilted, which lives on the port graph. Nothing here is a statement about computability.

Open (review majors): (i) the `Valid` premises `0 ≤ T ≤ 1/8`, `0 ≤ b ≤ T` of `capped_query` are assumed; deriving them from `Down` and a supersolution needs a strong induction on `s.nodes` (`Capped capLaw` needs `hb`, and `tree_bound` needs `Capped`); (ii) the bias term `Σ_s (exactMass − ξ^{−(k+1)} b s x)` is not bounded here: `pre_omitted` is never combined with `Batch.omitted_exp`, and deficit propagation, the rounding loss and the bridge to `RetainedBudget.Tilted` are missing.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-batch (sha256 7960a98d...); rechecked here.
-/

noncomputable section
open Finset PowerSeries
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Retain
open WeightedMultigraph AncestorMask PlaneShape Device Proposal

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Only direct children count for the batch index. -/
def arity : PlaneShape → ℕ
  | .nil => 0
  | .branch _ t => arity t + 1

def leave : PlaneShape → ℕ → PlaneShape
  | s, 0 => s
  | .nil, _ + 1 => .nil
  | .branch _ t, r + 1 => leave t r

/-- Each occurrence retains its own position; zero outside the sibling list. -/
def table (b : PlaneShape → V → ℝ) : PlaneShape → V → ℕ → ℝ
  | .nil, _, _ => 0
  | .branch a _, v, 0 => b a v
  | .branch _ t, v, i + 1 => table b t v i

lemma arity_leave (s : PlaneShape) (r : ℕ) : arity (leave s r) = arity s - r := by
  induction r generalizing s with
  | zero => simp [leave]
  | succ r ih => cases s <;> simp [arity, leave, ih]

lemma table_leave (b : PlaneShape → V → ℝ) (s : PlaneShape) (v : V) (r j : ℕ) :
    table b (leave s r) v j = table b s v (r+j) := by
  induction r generalizing s with
  | zero => simp [leave]
  | succ r ih => cases s <;> simp [leave, table, Nat.succ_add, ih]

lemma batches_sum (F : CycleForest E) : (batches F).sum = arity (PlaneShape.erase F) := by
  induction F with
  | nil => simp [batches, arity, PlaneShape.erase]
  | skip F ih => simp [batches, PlaneShape.erase, ih]
  | cons C K F _ ih =>
    rw [batches, PlaneShape.erase, arity, ← ih]
    cases batches F <;> simp [bump]
    omega

lemma batches_length {ord : V → Finset E → List V} {H : WeightedMultigraph V E}
    {W : Finset V} {l : List V} {F : CycleForest E} (hF : Unmasked ord H W l F) :
    (batches F).length = l.length := by
  induction F generalizing l with
  | nil => cases l <;> simp_all [Unmasked, batches]
  | skip F ih =>
    cases l with
    | nil => simp [Unmasked] at hF
    | cons v vs => rw [Unmasked] at hF; simp [batches, ih hF]
  | cons C K F _ ih =>
    cases l with
    | nil => simp [Unmasked] at hF
    | cons v vs =>
      rw [Unmasked] at hF
      have hf := ih hF.2.2
      rw [batches]
      cases h : batches F <;> simp [h, bump] at hf ⊢
      omega

/-- Split the cons/skip recursion at the first *whole batch*. -/
theorem slots_head (b : PlaneShape → V → ℝ) (s : PlaneShape) (v : V)
    (vs : List V) (g : List ℕ → ℝ) :
    slots b s (v :: vs) g =
    ∑ r ∈ range (arity s + 1), Batch.weight (table b s v) 0 r *
      slots b (leave s r) vs (fun rs => g (r :: rs)) := by
  induction s generalizing g with
  | nil => simp [slots, arity, leave, Batch.weight, List.replicate_succ]
  | branch a t _ ih =>
    rw [slots, arity, sum_range_succ', add_comm]
    have hz : Batch.weight (table b (.branch a t) v) 0 0 = 1 := by simp [Batch.weight]
    rw [hz, one_mul, leave, ih (fun rs => g (bump rs)), mul_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [leave]
    simp only [bump, Batch.weight, Nat.zero_add, prod_range_succ', table]
    ring

/-- Linearity is only in the terminal test, not in the child-mass table. -/
lemma slots_scale (b : PlaneShape → V → ℝ) (s : PlaneShape) (vs : List V)
    (c : ℝ) (g : List ℕ → ℝ) :
    slots b s vs (fun rs => c * g rs) = c * slots b s vs g := by
  induction vs generalizing s g with
  | nil => cases s <;> simp [slots]
  | cons v vs ih =>
    rw [slots_head, slots_head, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [ih (leave s r) (fun rs => g (r :: rs))]
    ring

lemma slots_blend (b : PlaneShape → V → ℝ) (s : PlaneShape) (vs : List V)
    (D : ℝ) (f g : List ℕ → ℝ) :
    slots b s vs (fun rs => Batch.blend D (f rs) (g rs) / D) =
    Batch.blend D (slots b s vs f) (slots b s vs g) / D := by
  induction vs generalizing s f g with
  | nil => cases s <;> simp [slots, Batch.blend]
  | cons v vs ih =>
    rw [slots_head, slots_head, slots_head]
    unfold Batch.blend
    rw [mul_sum, mul_sum, ← sum_add_distrib, Finset.sum_div]
    refine sum_congr rfl fun r _ => ?_
    have h := ih (leave s r) (fun rs => f (r :: rs)) (fun rs => g (r :: rs))
    unfold Batch.blend at h
    rw [h]
    ring

/-- An indicator that all prescribed children have been placed. -/
def doneCount (m i : ℕ) : ℝ := if i = m then 1 else 0

/-- The expectation of 2^h after all remaining bits, divided by the product
of all remaining denominators. Extended beyond the cap using zero terminal
weight; virtual continuation never restores a rejected branch. -/
def thin (m B : ℕ) (z : V → ℕ → ℝ) : List V → List ℕ → ℕ → ℕ → ℝ
  | [], _, _, h => if h ≤ B then 2 ^ h else 0
  | _ :: _, [], _, _ => 0
  | v :: vs, r :: rs, i, h =>
      Batch.blend (Batch.row m (z v) i)
        (thin m B z vs rs (i+r) h) (thin m B z vs rs (i+r) (h+1)) / Batch.row m (z v) i

theorem overflow (m B : ℕ) (z : V → ℕ → ℝ) (vs : List V) (rs : List ℕ) (i h : ℕ)
    (hh : B < h) : thin m B z vs rs i h = 0 := by
  induction vs generalizing rs i h with
  | nil => simp [thin, not_le.mpr hh]
  | cons v vs ih =>
    cases rs with
    | nil => rw [thin]
    | cons r rs =>
      rw [thin, ih rs (i+r) h hh, ih rs (i+r) (h+1) (by omega)]
      simp [Batch.blend]

theorem thin_bound {z : V → ℕ → ℝ} {T : V → ℝ}
    (hz : ∀ v, Batch.Valid (z v) (T v)) (m B : ℕ) (vs : List V) (rs : List ℕ) (i h : ℕ) :
    0 ≤ thin m B z vs rs i h ∧ thin m B z vs rs i h ≤ 2 ^ h := by
  induction vs generalizing rs i h with
  | nil => rw [thin]; split_ifs <;> simp
  | cons v vs ih =>
    cases rs with
    | nil => rw [thin]; exact ⟨le_rfl, by positivity⟩
    | cons r rs =>
      obtain ⟨hl, hu, _⟩ := (hz v).bounds m i
      have hp := zero_lt_one.trans_le hl
      obtain ⟨u0, u1⟩ := ih rs (i+r) h
      obtain ⟨v0, v1⟩ := ih rs (i+r) (h+1)
      rw [thin]
      refine ⟨div_nonneg ?_ hp.le, (div_le_iff₀ hp).mpr ?_⟩
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) u0) (mul_nonneg (sub_nonneg.mpr hl) v0)
      · refine (Batch.blend_mono hl hu u1 v1).trans_eq ?_
        rw [pow_succ, Batch.blend]
        ring

/-- Batch weights on a fixed allocation, including the masses of children. -/
def launchMass (z : V → ℕ → ℝ) : List V → List ℕ → ℕ → ℝ
  | [], _, _ => 1
  | _ :: _, [], _ => 0
  | v :: vs, r :: rs, i => Batch.weight (z v) i r * launchMass z vs rs (i+r)

/-- Fixed allocation slice of the actual capped offer/bit process.
An over-cap count rejects immediately. No bit is drawn on padding. -/
def paid (m B : ℕ) (z : V → ℕ → ℝ) : List V → List ℕ → ℕ → ℕ → ℝ
  | [], _, i, h => Batch.accept B (doneCount m) i h
  | _ :: _, [], _, _ => 0
  | v :: vs, r :: rs, i, h =>
    if h ≤ B ∧ i+r ≤ m then
      Batch.offer m (z v) i r * Batch.blend (Batch.row m (z v) i)
        (paid m B z vs rs (i+r) h) (paid m B z vs rs (i+r) (h+1))
    else 0

/-- Restoration for one allocation, even with zero batch weights and
overflow. The external stopped-walk acceptance factor is not part of paid. -/
theorem fixed_allocation (m B : ℕ) (z : V → ℕ → ℝ) (vs : List V) (rs : List ℕ) (i h : ℕ)
    (hlen : rs.length = vs.length) (hcomplete : i + rs.sum = m) :
    2 ^ B * paid m B z vs rs i h = launchMass z vs rs i * thin m B z vs rs i h := by
  induction vs generalizing rs i h with
  | nil =>
    have hr : rs = [] := List.eq_nil_of_length_eq_zero hlen
    subst rs
    simp only [List.sum_nil, Nat.add_zero] at hcomplete
    subst i
    rw [paid, launchMass, thin, Batch.accept, doneCount, if_pos rfl, mul_one, one_mul]
    split_ifs
    · exact mul_div_cancel₀ _ (by positivity)
    · exact mul_zero _
  | cons v vs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      rw [List.length_cons, List.length_cons, Nat.succ.injEq] at hlen
      rw [List.sum_cons] at hcomplete
      have he : i+r+rs.sum = m := by omega
      by_cases hh : h ≤ B
      · have hg : h ≤ B ∧ i+r ≤ m := ⟨hh, by omega⟩
        rw [paid, if_pos hg, launchMass, thin, Batch.offer]
        calc _ = (Batch.weight (z v) i r / Batch.row m (z v) i) *
              Batch.blend (Batch.row m (z v) i)
                (2^B * paid m B z vs rs (i+r) h) (2^B * paid m B z vs rs (i+r) (h+1)) := by
                  unfold Batch.blend; ring
          _ = _ := by
            rw [ih rs (i+r) h hlen he, ih rs (i+r) (h+1) hlen he]
            simp only [Batch.blend, div_eq_mul_inv]
            ring
      · rw [paid, if_neg (fun p : h ≤ B ∧ i+r ≤ m => hh p.1), overflow m B z _ _ i h (not_le.mp hh),
          mul_zero, mul_zero]

/-- After i launches, the remaining sibling list, not its physical site
labels, identifies the entries of all future batch rows. -/
structure Tracks (b : PlaneShape → V → ℝ) (m : ℕ) (z : V → ℕ → ℝ) (s : PlaneShape)
    (i : ℕ) : Prop where
  count : i + arity s = m
  entry : ∀ v j, z v (i+j) = table b s v j

variable {b : PlaneShape → V → ℝ} {m : ℕ} {z : V → ℕ → ℝ} {s : PlaneShape} {i : ℕ}

lemma Tracks.start (b : PlaneShape → V → ℝ) (s : PlaneShape) :
    Tracks b (arity s) (table b s) s 0 :=
  ⟨Nat.zero_add _, fun v j => by rw [Nat.zero_add]⟩

lemma Tracks.consume (h : Tracks b m z s i) {r : ℕ} (hr : r ∈ range (arity s + 1)) :
    Tracks b m z (leave s r) (i+r) := by
  constructor
  · rw [arity_leave]
    have := h.count
    rw [mem_range] at hr
    omega
  · intro v j
    rw [Nat.add_assoc, h.entry, table_leave]

lemma Tracks.weight (h : Tracks b m z s i) (v : V) (r : ℕ) :
    Batch.weight (table b s v) 0 r = Batch.weight (z v) i r := by
  unfold Batch.weight
  exact prod_congr rfl fun j _ => by rw [Nat.zero_add, h.entry]

/-- The all-ones tally is exactly Device.place. -/
lemma slots_one (b : PlaneShape → V → ℝ) (s : PlaneShape) (vs : List V) :
    slots b s vs (fun _ => 1) = place b s vs := by
  induction s generalizing vs with
  | nil => rw [slots, place_nil]
  | branch a t _ iht =>
    induction vs with
    | nil => rw [slots, place_branch_nil]
    | cons v vs ih => rw [slots, place_branch_cons, ih, iht]

lemma slots_raw (vs : List V) (ht : Tracks b m z s i) :
    slots b s vs (fun _ => 1) = Batch.raw m z (doneCount m) vs i := by
  induction vs generalizing s i with
  | nil =>
    have hc := ht.count
    cases s with
    | nil => simp [arity] at hc; simp [slots, Batch.raw, doneCount, hc]
    | branch a t =>
      have hne : i ≠ m := by rw [arity] at hc; omega
      simp [slots, Batch.raw, doneCount, hne]
  | cons v vs ih =>
    have he : m - i = arity s := by have := ht.count; omega
    rw [slots_head, Batch.raw, he]
    refine sum_congr rfl fun r hr => ?_
    rw [ht.weight, ih (ht.consume hr)]

/-- The slot recursion and bit recursion give the *same* total at every
consumed-child count i and every current counter h, including overflow. -/
theorem slots_sweep (B : ℕ) (vs : List V) (h : ℕ) (ht : Tracks b m z s i) :
    slots b s vs (fun rs => thin m B z vs rs i h) =
      2 ^ B * Batch.sweep m z (Batch.accept B (doneCount m)) vs i h := by
  induction vs generalizing s i h with
  | nil =>
    have hc := ht.count
    cases s with
    | nil =>
      simp only [arity, Nat.add_zero] at hc
      rw [slots, thin, Batch.sweep, Batch.accept, doneCount, if_pos hc, mul_one]
      split_ifs
      · exact (mul_div_cancel₀ _ (by positivity)).symm
      · exact (mul_zero _).symm
    | branch a t =>
      have hne : i ≠ m := by rw [arity] at hc; omega
      simp [slots, Batch.sweep, Batch.accept, doneCount, hne]
  | cons v vs ih =>
    have he : m - i = arity s := by have := ht.count; omega
    rw [slots_head, Batch.sweep, he, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [ht.weight, Batch.offer]
    simp only [thin]
    rw [slots_blend, ih h (ht.consume hr), ih (h+1) (ht.consume hr)]
    simp only [Batch.blend, div_eq_mul_inv]
    ring

theorem slots_proposal (b : PlaneShape → V → ℝ) (s : PlaneShape) (B : ℕ) (vs : List V) :
    slots b s vs (fun rs => thin (arity s) B (table b s) vs rs 0 0) =
      2 ^ B * Batch.proposal (arity s) B (table b s) (doneCount (arity s)) vs := by
  rw [Batch.proposal, Batch.run_eq _ _ _ _ _ _ _ (Nat.zero_le _)]
  exact slots_sweep B vs 0 (Tracks.start b s)

theorem slots_omitted (b : PlaneShape → V → ℝ) (s : PlaneShape) (B : ℕ) (vs : List V) :
    place b s vs - slots b s vs (fun rs => thin (arity s) B (table b s) vs rs 0 0) =
      Batch.omitted (arity s) B (table b s) (doneCount (arity s)) vs := by
  rw [← slots_one, slots_raw vs (Tracks.start b s), slots_proposal, Batch.omitted]

theorem table_valid {T : V → ℝ} (ht : ∀ v, 0 ≤ T v ∧ T v ≤ 1/8)
    (hb : ∀ a v, 0 ≤ b a v ∧ b a v ≤ T v) (s : PlaneShape) (v : V) :
    Batch.Valid (table b s v) (T v) := by
  refine ⟨(ht v).2, ?_⟩
  intro i
  induction s generalizing i with
  | nil => rw [table]; exact ⟨le_rfl, (ht v).1⟩
  | branch a t _ ih => cases i with
    | zero => rw [table]; exact hb a v
    | succ j => rw [table]; exact ih j

/-- The counter-capped local functional inspects only the full direct
allocation, not any child's sampled outcome. -/
def capLaw (ord : V → Finset E → List V) (b : PlaneShape → V → ℝ)
    (w : E → ℝ) (ξ : ℝ) (B : ℕ) : Local V E :=
  fun s x C rs => (ξ * ∏ e ∈ C, w e) * thin (arity s) B (table b s) (ord x C) rs 0 0

variable {ord : V → Finset E → List V} {H : WeightedMultigraph V E} {W : Finset V}
  {ξ : ℝ} {w : E → ℝ} {B : ℕ}

theorem capLaw_capped {T : V → ℝ} (ht : ∀ v, 0 ≤ T v ∧ T v ≤ 1/8)
    (hb : ∀ a v, 0 ≤ b a v ∧ b a v ≤ T v) (hw : ∀ e, 0 ≤ w e) (hξ : 0 ≤ ξ) :
    Capped (capLaw ord b w ξ B) ξ w := by
  intro s x C rs
  have hd := thin_bound (table_valid ht hb s) (arity s) B (ord x C) rs 0 0
  rw [pow_zero] at hd
  have hp := mul_nonneg hξ (prod_nonneg (s := C) (fun e _ => hw e))
  exact ⟨mul_nonneg hp hd.1, mul_le_of_le_one_right hp hd.2⟩

/-- The fixed-allocation equality on the actual slots of a candidate: the
factor on the right is the very L used by tree_bound and query_error. -/
theorem component_slice {x : V} {t : Tree E} (h : t ∈ candidates H ord W x s)
    (b : PlaneShape → V → ℝ) (w : E → ℝ) (ξ : ℝ) (B : ℕ) :
    (ξ * ∏ e ∈ t.1, w e) *
        (2^B * paid (arity s) B (table b s) (ord x t.1) (batches t.2) 0 0) =
      capLaw ord b w ξ B s x t.1 (batches t.2) *
        launchMass (table b s) (ord x t.1) (batches t.2) 0 := by
  have hc := (mem_candidates H ord).1 h
  have hlen := batches_length hc.1.2.1
  have hcnt : 0 + (batches t.2).sum = arity s := by
    rw [Nat.zero_add, batches_sum, hc.2]
  rw [fixed_allocation (arity s) B _ _ _ 0 0 hlen hcnt, capLaw]
  ring

theorem pre_proposal (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (W : Finset V) (b : PlaneShape → V → ℝ) (w : E → ℝ) (ξ : ℝ) (B : ℕ)
    (s : PlaneShape) (x : V) :
    pre H ord W (capLaw ord b w ξ B) b s x =
      ∑ C ∈ H.polymersThrough x W, (ξ * ∏ e ∈ C, w e) *
        (2^B * Batch.proposal (arity s) B (table b s) (doneCount (arity s)) (ord x C)) := by
  unfold pre
  refine sum_congr rfl fun C _ => ?_
  have hL : capLaw ord b w ξ B s x C = fun rs =>
      (ξ * ∏ e ∈ C, w e) * thin (arity s) B (table b s) (ord x C) rs 0 0 := rfl
  rw [hL, slots_scale, slots_proposal]

theorem pre_omitted (H : WeightedMultigraph V E) (ord : V → Finset E → List V)
    (W : Finset V) (b : PlaneShape → V → ℝ) (w : E → ℝ) (ξ : ℝ) (B : ℕ)
    (s : PlaneShape) (x : V) :
    ξ * compHat H ord W w b s x - pre H ord W (capLaw ord b w ξ B) b s x =
      ∑ C ∈ H.polymersThrough x W, (ξ * ∏ e ∈ C, w e) *
        Batch.omitted (arity s) B (table b s) (doneCount (arity s)) (ord x C) := by
  rw [compHat, pre, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun C _ => ?_
  have hL : capLaw ord b w ξ B s x C = fun rs =>
      (ξ * ∏ e ∈ C, w e) * thin (arity s) B (table b s) (ord x C) rs 0 0 := rfl
  rw [hL, slots_scale, ← slots_omitted]
  ring

/-- A ready-to-use signed coefficient inequality at the actual capped law.
The positive-row accuracy premise refers to that law, not Device.retφ. -/
theorem capped_query (hord : H.IsOrientation ord) (hd : Down H ord W (capLaw ord b w ξ B) b)
    {T : V → ℝ} (ht : ∀ v, 0 ≤ T v ∧ T v ≤ 1/8) (hb : ∀ a v, 0 ≤ b a v ∧ b a v ≤ T v)
    (hw : ∀ e, |H.t e| ≤ w e) (hw0 : ∀ e, 0 < w e) (hξ : 0 < ξ)
    (x : V) (k : ℕ) (est : PlaneShape → ℝ) (δ : ℝ)
    (ha : ∀ s ∈ layer k, 0 < b s x →
      |est s - mean H ord W (capLaw ord b w ξ B) b w s x| ≤ δ) :
    |query b ξ est x k - coeff (k+1) (H.Bser W x)| ≤
    (∑ s ∈ layer k, (ξ⁻¹) ^ (k+1) * b s x * δ) +
      ∑ s ∈ layer k, (exactMass H ord W w s x - (ξ⁻¹) ^ (k+1) * b s x) :=
  query_error hord hd (capLaw_capped ht hb (fun e => (hw0 e).le) hξ.le) hw hw0 hξ x k est δ ha

end CriticalCounting.Ising.Spine.Retain

