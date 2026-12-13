import CriticalCounting.HardCore.Walk.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.Infix

/-!
# Darts: the simple-path kernels `B_j`, the nonbacktracking kernel `P`, middle split

Paper, Appendix C.1 ("Heat"):

> On darts of the regular graph let `P` be the raw nonbacktracking kernel and `B_j` its
> simple-path kernel including the initial dart. [...] By reversal and the middle split,
> `B_j(e, f) ≤ C M² / (j + 1)²`. For `t ≥ 16` average `B_t ≤ B_j P^{t−j}` [...]

This file defines, on the darts of a finite simple graph,

* `dpaths G j e = ext G j [e.snd, e.fst]`: the vertex-simple paths `v₋₁ v₀ … v_j` whose first
  dart is `e = (v₋₁, v₀)` (stored head first);
* `kerB G d j e f = B_j(e, f)`: `d^{−j}` times the number of those whose last dart is `f`;
* `nbK G d = P`: the raw nonbacktracking kernel `P(e, f) = d^{−1} [e.snd = f.fst, f.snd ≠ e.fst]`,

and proves:

* `kerB_succ_le`: `B_{j+1}(e, f) ≤ Σ_g B_j(e, g) P(g, f)` (drop the avoidance of the last step),
  and its iterate `kerB_add_le_vecMul`: `B_{j+m}(e, ·) ≤ B_j(e, ·) P^m` entrywise;
* `sum_kerB_le_one`: rows of `B_j` have mass `≤ 1` (maximum degree `≤ d + 1`);
* `kerB_add_le`: **the middle split with reversal**,
  `B_{a+b}(e, f) ≤ Σ_g B_a(e, g) B_b(f̄, ḡ)` (`ē` the reversed dart);
* `greenJ_succ_eq`: `G_{j+1}(x, y) = d^{−1} Σ_{e : e.fst = x} Σ_{f : f.snd = y} B_j(e, f)`.

No deviation from the paper: here the graph need not be regular (missing slots simply have no
dart); regularity is only used for the spectral input in `Walk/Spectral.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- Simple paths whose first dart is `e` (stored head first; the last two entries are
`e.snd, e.fst`). -/
def dpaths (j : ℕ) (e : G.Dart) : Finset (List V) := ext G j [e.snd, e.fst]

/-- `B_j(e, f)`: `d^{−j}` times the number of vertex-simple paths with first dart `e` and last
dart `f` and `j` steps after `e`. -/
def kerB (j : ℕ) (e f : G.Dart) : ℝ :=
  ∑ p ∈ dpaths G j e, if p.take 2 = [f.snd, f.fst] then ((d : ℝ) ^ j)⁻¹ else 0

/-- The raw nonbacktracking kernel on darts: `P(e, f) = 1/d` if `f` continues `e` without
reversing it. -/
def nbK : Matrix G.Dart G.Dart ℝ := fun e f =>
  if e.snd = f.fst ∧ f.snd ≠ e.fst then (d : ℝ)⁻¹ else 0

variable {G d}

lemma dart_pair_ne_nil (e : G.Dart) : [e.snd, e.fst] ≠ [] := List.cons_ne_nil _ _

lemma dart_pair_nodup (e : G.Dart) : [e.snd, e.fst].Nodup := by
  simp [e.adj.ne.symm]

lemma dart_pair_chain (e : G.Dart) : [e.snd, e.fst].IsChain G.Adj :=
  List.isChain_pair.2 e.adj.symm

theorem mem_dpaths {j : ℕ} {e : G.Dart} {l : List V} :
    l ∈ dpaths G j e ↔
      l.length = j + 2 ∧ [e.snd, e.fst] <:+ l ∧ l.Nodup ∧ l.IsChain G.Adj :=
  mem_ext (dart_pair_ne_nil e) (dart_pair_nodup e) (dart_pair_chain e)

lemma nbK_nonneg (e f : G.Dart) : 0 ≤ nbK G d e f := by
  unfold nbK; split_ifs <;> positivity

lemma kerB_nonneg (j : ℕ) (e f : G.Dart) : 0 ≤ kerB G d j e f :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma kerB_eq_card (j : ℕ) (e f : G.Dart) :
    kerB G d j e f =
      ((dpaths G j e).filter (fun p => p.take 2 = [f.snd, f.fst])).card * ((d : ℝ) ^ j)⁻¹ := by
  rw [kerB, ← sum_filter, sum_const, nsmul_eq_mul]

/-- Every list of length `≥ 2` that is an adjacency chain starts with a dart. -/
lemma exists_first_dart {l : List V} (hl : 2 ≤ l.length) (hc : l.IsChain G.Adj) :
    ∃ g : G.Dart, l.take 2 = [g.snd, g.fst] := by
  match l, hl, hc with
  | v :: u :: r, _, hc =>
    exact ⟨⟨(u, v), (List.isChain_cons_cons.1 hc).1.symm⟩, rfl⟩

lemma dart_eq_of_take {l : List V} {g g' : G.Dart} (h : l.take 2 = [g.snd, g.fst])
    (h' : l.take 2 = [g'.snd, g'.fst]) : g = g' := by
  rw [h] at h'
  simp only [List.cons.injEq, and_true] at h'
  exact SimpleGraph.Dart.ext _ _ (Prod.ext h'.2 h'.1)

/-- Summing a function of the last dart over all darts picks out the actual last dart. -/
lemma sum_dart_take {l : List V} {g : G.Dart} (hg : l.take 2 = [g.snd, g.fst])
    (F : G.Dart → ℝ) :
    ∑ f, (if l.take 2 = [f.snd, f.fst] then F f else 0) = F g := by
  rw [sum_eq_single g]
  · rw [if_pos hg]
  · intro f _ hf
    rw [if_neg]
    intro h
    exact hf (dart_eq_of_take h hg)
  · intro h; exact absurd (mem_univ g) h

/-- Rows of `B_j` have mass at most one when all degrees are `≤ d + 1`. -/
theorem sum_kerB_le_one (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (e : G.Dart) :
    ∑ f, kerB G d j e f ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold kerB
  rw [sum_comm]
  have h1 : ∀ p ∈ dpaths G j e,
      ∑ f : G.Dart, (if p.take 2 = [f.snd, f.fst] then ((d : ℝ) ^ j)⁻¹ else 0) =
        ((d : ℝ) ^ j)⁻¹ := by
    intro p hp
    obtain ⟨hlen, -, -, hc⟩ := mem_dpaths.1 hp
    obtain ⟨g, hg⟩ := exists_first_dart (by omega) hc
    exact sum_dart_take hg (fun _ => ((d : ℝ) ^ j)⁻¹)
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have hc : ((dpaths G j e).card : ℝ) ≤ (d : ℝ) ^ j := by
    exact_mod_cast card_ext_le hdeg (dart_pair_ne_nil e) (dart_pair_nodup e) (dart_pair_chain e)
      (by simp) j
  calc ((dpaths G j e).card : ℝ) * ((d : ℝ) ^ j)⁻¹ ≤ (d : ℝ) ^ j * ((d : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-! ### One step: `B_{j+1} ≤ B_j P` -/

/-- Summing over the first dart: `Σ_g B_j(e, g) F(g) = Σ_p d^{−j} F(first dart of p)`. -/
lemma sum_kerB_mul (j : ℕ) (e : G.Dart) (F : G.Dart → ℝ) (Φ : List V → ℝ)
    (hΦ : ∀ p ∈ dpaths G j e, ∀ g : G.Dart, p.take 2 = [g.snd, g.fst] → Φ p = F g) :
    ∑ g, kerB G d j e g * F g = ∑ p ∈ dpaths G j e, ((d : ℝ) ^ j)⁻¹ * Φ p := by
  unfold kerB
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hlen, -, -, hc⟩ := mem_dpaths.1 hp
  obtain ⟨g, hg⟩ := exists_first_dart (by omega) hc
  have := sum_dart_take hg (fun f => ((d : ℝ) ^ j)⁻¹ * F f)
  simp only [ite_mul, zero_mul]
  rw [this, hΦ p hp g hg]

theorem kerB_succ_le (hd : 1 ≤ d) (j : ℕ) (e f : G.Dart) :
    kerB G d (j + 1) e f ≤ ∑ g, kerB G d j e g * nbK G d g f := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_kerB_mul j e (fun g => nbK G d g f)
    (fun q => ∑ g, if q.take 2 = [g.snd, g.fst] then nbK G d g f else 0)
    (fun q _ g hg => sum_dart_take hg _)]
  unfold kerB
  rw [dpaths, ext_succ, sum_biUnion (step_pairwiseDisjoint _)]
  refine sum_le_sum fun q hq => ?_
  have hq' : q ∈ dpaths G j e := hq
  obtain ⟨hlen, -, hnd, hc⟩ := mem_dpaths.1 hq'
  obtain ⟨g, hg⟩ := exists_first_dart (by omega) hc
  rw [sum_dart_take hg (fun g => nbK G d g f)]
  match q, hlen, hnd, hc, hg with
  | v :: u :: r, _, hnd, hc, hg =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hg
    obtain ⟨hv, hu⟩ := hg
    simp only [nbK]
    by_cases h : g.snd = f.fst ∧ f.snd ≠ g.fst
    · rw [if_pos h]
      -- at most one extension has last dart `f`
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hsub : (step G (v :: u :: r)).filter (fun p => p.take 2 = [f.snd, f.fst]) ⊆
          {f.snd :: v :: u :: r} := by
        intro p hp
        rw [mem_filter] at hp
        obtain ⟨v', p', w, -, -, -, rfl⟩ := mem_step.1 hp.1
        have h2 := hp.2
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h2
        rw [mem_singleton, h2.1]
      have := card_le_card hsub
      rw [card_singleton] at this
      have hc1 : (((step G (v :: u :: r)).filter
          (fun p => p.take 2 = [f.snd, f.fst])).card : ℝ) ≤ 1 := by exact_mod_cast this
      rw [pow_succ, mul_inv]
      calc (((step G (v :: u :: r)).filter
            (fun p => p.take 2 = [f.snd, f.fst])).card : ℝ) * (((d : ℝ) ^ j)⁻¹ * (d : ℝ)⁻¹)
          ≤ 1 * (((d : ℝ) ^ j)⁻¹ * (d : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = _ := one_mul _
    · rw [if_neg h, mul_zero]
      refine (sum_eq_zero fun p hp => ?_).le
      rw [if_neg]
      intro hpt
      obtain ⟨v', p', w, h1, -, hw, rfl⟩ := mem_step.1 hp
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hpt
      apply h
      refine ⟨hv.symm.trans hpt.2, ?_⟩
      rw [← hpt.1, ← hu]
      intro hwu
      exact hw (by rw [hwu]; simp)

/-- Entries of powers of `P` are nonnegative. -/
lemma nbK_pow_nonneg (m : ℕ) (g f : G.Dart) : 0 ≤ (nbK G d ^ m) g f := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun h _ => mul_nonneg (ih h) (nbK_nonneg _ _)

/-- **`B_{j+m}(e, ·) ≤ B_j(e, ·) P^m`** entrywise. -/
theorem kerB_add_le_vecMul (hd : 1 ≤ d) (j m : ℕ) (e f : G.Dart) :
    kerB G d (j + m) e f ≤ Matrix.vecMul (kerB G d j e) (nbK G d ^ m) f := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero, Matrix.vecMul_one, add_zero]
  | succ m ih =>
    rw [← add_assoc, pow_succ, ← Matrix.vecMul_vecMul]
    refine (kerB_succ_le hd _ e f).trans ?_
    simp only [Matrix.vecMul, dotProduct]
    exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (ih g) (nbK_nonneg _ _)

/-! ### The middle split -/

/-- Reversing the first `b + 2` entries of a `b`-step extension of a dart path. -/
lemma rev_take_mem {a b : ℕ} {e f : G.Dart} {q p : List V} (hq : q ∈ dpaths G a e)
    (hp : p ∈ ext G b q) (hpf : p.take 2 = [f.snd, f.fst]) {g : G.Dart}
    (hg : q.take 2 = [g.snd, g.fst]) :
    (p.take (b + 2)).reverse ∈ dpaths G b f.symm ∧
      (p.take (b + 2)).reverse.take 2 = [g.symm.snd, g.symm.fst] := by
  obtain ⟨hqlen, hqsuf, hqnd, hqc⟩ := mem_dpaths.1 hq
  have hqne : q ≠ [] := by intro h; simp [h] at hqlen
  obtain ⟨hplen, hpsuf, hpnd, hpc⟩ := (mem_ext hqne hqnd hqc).1 hp
  obtain ⟨u, rfl⟩ := hpsuf
  have hulen : u.length = b := by simp at hplen; omega
  have htake : (u ++ q).take (b + 2) = u ++ [g.snd, g.fst] := by
    rw [List.take_append, List.take_of_length_le (by omega), hulen,
      show b + 2 - b = 2 by omega, hg]
  rw [htake]
  refine ⟨?_, ?_⟩
  · rw [mem_dpaths]
    refine ⟨by simp [hulen], ?_, ?_, ?_⟩
    · -- the suffix is the reversed last dart `f`
      have hpre : [f.snd, f.fst] <+: u ++ [g.snd, g.fst] := by
        rw [← htake, ← hpf]
        have := List.take_prefix 2 (List.take (b + 2) (u ++ q))
        rwa [List.take_take, min_eq_left (by omega)] at this
      have := List.reverse_suffix.2 hpre
      simpa [SimpleGraph.Dart.symm] using this
    · rw [List.nodup_reverse, ← htake]
      exact hpnd.sublist (List.take_sublist _ _)
    · rw [List.isChain_reverse, ← htake]
      exact (hpc.take _).imp fun a b h => h.symm
  · simp [SimpleGraph.Dart.symm]

/-- **Middle split with reversal:** `B_{a+b}(e, f) ≤ Σ_g B_a(e, g) B_b(f̄, ḡ)`. -/
theorem kerB_add_le (a b : ℕ) (e f : G.Dart) :
    kerB G d (a + b) e f ≤ ∑ g, kerB G d a e g * kerB G d b f.symm g.symm := by
  rw [sum_kerB_mul a e (fun g => kerB G d b f.symm g.symm)
    (fun q => ∑ g : G.Dart, if q.take 2 = [g.snd, g.fst] then kerB G d b f.symm g.symm else 0)
    (fun q _ g hg => sum_dart_take hg _)]
  unfold kerB
  rw [dpaths, ext_add, sum_biUnion (ext_pairwiseDisjoint _ _)]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hqlen, -, -, hqc⟩ := mem_dpaths.1 hq
  obtain ⟨g, hg⟩ := exists_first_dart (by omega) hqc
  rw [sum_dart_take hg (fun g : G.Dart => ∑ p ∈ dpaths G b f.symm,
    if p.take 2 = [g.symm.snd, g.symm.fst] then ((d : ℝ) ^ b)⁻¹ else 0)]
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, pow_add,
    mul_inv, ← mul_assoc, mul_comm _ ((d : ℝ) ^ a)⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine card_le_card_of_injOn (fun p => (p.take (b + 2)).reverse) ?_ ?_
  · intro p hp
    rw [coe_filter] at hp
    obtain ⟨hp, hpf⟩ := hp
    have := rev_take_mem hq hp hpf hg
    rw [coe_filter]
    exact ⟨this.1, this.2⟩
  · intro p hp p' hp' h
    rw [coe_filter] at hp hp'
    simp only [List.reverse_inj] at h
    have d1 := drop_of_mem_ext hp.1
    have d2 := drop_of_mem_ext hp'.1
    have l1 := length_of_mem_ext hp.1
    have l2 := length_of_mem_ext hp'.1
    have hdrop : p.drop (b + 2) = p'.drop (b + 2) := by
      rw [← List.drop_drop, ← List.drop_drop, d1, d2]
    rw [← List.take_append_drop (b + 2) p, ← List.take_append_drop (b + 2) p', h, hdrop]

/-! ### Vertices from darts -/

/-- `G_{j+1}(x, y) = d^{−1} Σ_{e.fst = x} Σ_{f.snd = y} B_j(e, f)`. -/
theorem greenJ_succ_eq (j : ℕ) (x y : V) :
    greenJ G d (j + 1) x y =
      (d : ℝ)⁻¹ * ∑ e ∈ univ.filter (fun e : G.Dart => e.fst = x),
        ∑ f ∈ univ.filter (fun f : G.Dart => f.snd = y), kerB G d j e f := by
  -- the left side, split after the first step
  have hL : greenJ G d (j + 1) x y = ∑ w ∈ G.neighborFinset x,
      ∑ p ∈ ext G j [w, x], if p.head? = some y then ((d : ℝ) ^ (j + 1))⁻¹ else 0 := by
    unfold greenJ spaths
    rw [add_comm j 1, ext_add, sum_biUnion (ext_pairwiseDisjoint _ _)]
    simp only [ext_succ, ext_zero, singleton_biUnion, step]
    rw [sum_image (fun w _ w' _ h => by simpa using h)]
    rw [sum_filter]
    refine sum_congr rfl fun w hw => ?_
    rw [if_pos]
    simp only [List.mem_singleton]
    rintro rfl
    exact G.ne_of_adj ((G.mem_neighborFinset _ _).1 hw) rfl
  rw [hL, mul_sum]
  symm
  refine sum_bij (fun e _ => e.snd) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_filter] at he
    rw [G.mem_neighborFinset, ← he.2]
    exact e.adj
  · intro e he e' he' h
    rw [mem_filter] at he he'
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (he.2.trans he'.2.symm) h)
  · intro w hw
    exact ⟨⟨(x, w), (G.mem_neighborFinset _ _).1 hw⟩, by simp, rfl⟩
  · intro e he
    rw [mem_filter] at he
    unfold kerB
    rw [sum_comm, mul_sum]
    have hpair : [e.snd, e.fst] = [e.snd, x] := by rw [he.2]
    rw [dpaths, hpair]
    refine sum_congr rfl fun p hp => ?_
    have hp' : p ∈ dpaths G j e := by rw [dpaths, hpair]; exact hp
    obtain ⟨hlen, -, -, hc⟩ := mem_dpaths.1 hp'
    obtain ⟨g, hg⟩ := exists_first_dart (by omega) hc
    rw [sum_filter]
    have := sum_dart_take hg (fun f => if f.snd = y then ((d : ℝ) ^ j)⁻¹ else 0)
    rw [show (∑ f : G.Dart, if f.snd = y then
          (if p.take 2 = [f.snd, f.fst] then ((d : ℝ) ^ j)⁻¹ else 0) else 0) =
        ∑ f : G.Dart, if p.take 2 = [f.snd, f.fst] then
          (if f.snd = y then ((d : ℝ) ^ j)⁻¹ else 0) else 0 from
      sum_congr rfl fun f _ => by split_ifs <;> rfl]
    rw [this]
    match p, hlen, hg with
    | v :: u :: r, _, hg =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hg
      simp only [List.head?_cons, Option.some.injEq, hg.1]
      split_ifs <;> simp [pow_succ, mul_comm]

end CriticalCounting.HardCore.Walk
