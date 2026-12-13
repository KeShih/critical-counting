import CriticalCounting.HardCore.Walk.Visits.Window
import CriticalCounting.HardCore.Walk.Bubble

/-!
# Restricted visits: the tail `C e^{−c k²/m}` (Appendix C.1)

Paper, Appendix C.1:

> Restricted visits. The number of vertices of any fixed `m`-set visited before the first repeat
> has tail `C e^{−c k²/m}` at `k`. [...] For `l = ⌈C_Δ m/k⌉` this is `Ω_Δ(k)` when
> `k ≥ C'_Δ √m`. The law conditioned on survival to `k`, of mass `p > 0`, has relative entropy
> `log(1/p)` against the raw law. [...] The tail follows, and conditioning on the first visit to
> the `m`-set gives the original claim.

## Main results

* `gm_le_exp`: from a simple path `q₀` with head in `S` and at most two vertices of `S`, the raw
  mass of `T` more vertices of `S` before the first repeat is at most `e^{−β/l}`, with the
  window bound `β` of `Visits/Window.lean` (entropy step `gm_le_exp_of_windows`).
* `visitMass_le`: conditioning on the first step: `visitMass ≤ [k ≤ 1] + d⁻¹ Σ_{y ~ x} gm(…)[y, x]`.
* `restrictedVisitsTail`: **`RestrictedVisitsTail G d (3 e^{12}) (1/(16(4d + 5)))`** for every finite
  simple graph of maximum degree `≤ d + 1`, `d ≥ 2`.
* `restrictedVisitsTail_regular`: the same for `(d + 1)`-regular graphs (the task's form).

## Deviations

* Proved for every graph of maximum degree `≤ d + 1` (missing slots kill the walk and count as
  collisions); no completion to a regular graph is needed.
* `d ≥ 2` is necessary: for `d = 1` (a cycle) the walk visits all `m` vertices of the cycle
  before repeating with weight one, so no bound `C e^{−c k²/m}` uniform in `m` holds.
* Explicit choice `l = ⌊4(d + 1)m/k⌋ + 1`, main regime `k ≥ 48`, `k² ≥ 64(d + 1)m`.

Integration notes (review, 2026-12-13). `restrictedVisitsTail` proves the pre-existing Prop `Walk.RestrictedVisitsTail G d (3e^{12}) (1/(16(4d+5)))` for every finite simple graph of maximum degree ≤ d+1 with d ≥ 2. The constants depend only on d. The Prop's `visitMass` is the d^{-j}-weighted mass of simple paths from x that end at their k-th vertex of S. This is exactly the paper's event 'at least k vertices of the m-set are visited before the first repeat', with the raw unnormalized weights of Appendix C (the first step from a vertex start has total mass (d+1)/d, which is absorbed in C). The hypothesis d ≥ 2 is the paper's standing scope Δ ≥ 3 (Scope paragraph, d = Δ − 1 ≥ 2), not a correction to the paper. It is also necessary: for d = 1 the cycle visits all m vertices with weight one. The proof is a path-level substitute for the port-matrix argument. Every 'mass at most one' step is Kraft's inequality in the tree of simple non-backtracking extensions. Symmetry is list reversal. Trials are stopped at Γ, at their own repeats (the lost mass counts as collision), or at their l-th vertex of S∖Γ. The traced walk has excursions as letters, filtered by the raw history, and is fed to `Walk/Entropy.entropy_step`. The modified discard count (d+1)(c₀+1) + (T−1), with c₀ ≤ 2, and the handling of self-returns come from conditioning on the first step [y,x]. They are not gaps in the paper, which conditions on the first visit to S. No completion to a regular graph is used. Combined with `HeatProof.G1_of_completion_tail_regular` (which discharges `HeatBound` via `heatBound_regular_242`) applied to `cube G d`, this gives (G1) unconditionally for d ≥ 2 (`Visits.G1_unconditional`, `Walk/Visits/G1.lean`). `G1_of_heat` in this directory is the older form, conditional on `HeatBound`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk.Visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The window bound used for the tail, with `T + c₀ = k`, `c₀ ≤ 2`. -/
def betaK (d : ℕ) (m k l : ℕ) : ℝ :=
  (((d : ℝ) - 1) * ((k : ℝ) - 3) - 3 * ((d : ℝ) + 1) - ((d : ℝ) + 1) * m / l) / (2 * d) -
    ((l : ℝ) - 1)

/-- **The survival tail from a start in `S`.** -/
theorem gm_le_exp (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) {q₀ : List V}
    (hq₀ : Inv G S q₀) (hc₀ : q₀.countP (· ∈ S) ≤ 2) {T k l : ℕ} (hk : T + q₀.countP (· ∈ S) = k)
    (hl : 1 ≤ l) : gm G d S T q₀ ≤ exp (-(betaK d S.card k l / l)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set β := (((d : ℝ) - 1) * ((T : ℝ) - 1) - ((d : ℝ) + 1) * (q₀.countP (· ∈ S) + 1) -
    ((d : ℝ) + 1) * S.card / l) / (2 * d) - ((l : ℝ) - 1) with hβ
  have h1 := gm_le_exp_of_windows (d := d) hd hdeg hq₀ hl T β (fun c hc0 hc => by
    have := window_sum_ge (l := l) hd hdeg hl (⟨hc0 ▸ hq₀, hc⟩ : IsTrace G S T c)
    rw [hc0] at this
    exact this)
  refine h1.trans (exp_le_exp.2 ?_)
  rw [neg_le_neg_iff]
  refine div_le_div_of_nonneg_right ?_ hl0.le
  simp only [betaK, hβ]
  have hdm : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hTk : ((k : ℝ) - 3) ≤ (T : ℝ) - 1 := by
    have : (k : ℝ) = T + q₀.countP (· ∈ S) := by rw [← hk]; push_cast; ring
    have h2 : (q₀.countP (· ∈ S) : ℝ) ≤ 2 := by exact_mod_cast hc₀
    linarith
  have hc : ((d : ℝ) + 1) * (q₀.countP (· ∈ S) + 1) ≤ 3 * ((d : ℝ) + 1) := by
    have h2 : (q₀.countP (· ∈ S) : ℝ) ≤ 2 := by exact_mod_cast hc₀
    nlinarith
  have := mul_le_mul_of_nonneg_left hTk hdm
  have h2d : (0 : ℝ) < 2 * d := by positivity
  have : ((d : ℝ) - 1) * ((k : ℝ) - 3) - 3 * ((d : ℝ) + 1) - ((d : ℝ) + 1) * S.card / l ≤
      ((d : ℝ) - 1) * ((T : ℝ) - 1) - ((d : ℝ) + 1) * (q₀.countP (· ∈ S) + 1) -
        ((d : ℝ) + 1) * S.card / l := by linarith
  have := div_le_div_of_nonneg_right this h2d.le
  linarith

/-- The raw mass of `T` more vertices of `S` after a first step `x → y`, `k = T + |[y, x] ∩ S|`,
`k ≥ 2`. -/
theorem gm_pair_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) {x y : V}
    (hxy : G.Adj x y) {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    gm G d S (k - [y, x].countP (· ∈ S)) [y, x] ≤ exp (-(betaK d S.card k l / l)) := by
  have hyx : G.Adj y x := hxy.symm
  have hnd : [y, x].Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact hyx.ne
  have hch : [y, x].IsChain G.Adj := List.isChain_pair.2 hyx
  have hc2 : [y, x].countP (· ∈ S) ≤ 2 := (List.countP_le_length).trans (by simp)
  by_cases hyS : y ∈ S
  · exact gm_le_exp hd hdeg S ⟨hnd, hch, le_refl _, hyS⟩ hc2 (by omega) hl
  · have hc1 : [y, x].countP (· ∈ S) ≤ 1 := by
      rw [List.countP_cons_of_neg (by simpa using hyS)]
      exact (List.countP_le_length).trans (by simp)
    obtain ⟨n, hn⟩ : ∃ n, k - [y, x].countP (· ∈ S) = n + 1 := ⟨k - [y, x].countP (· ∈ S) - 1,
      by omega⟩
    rw [hn, gm_succ]
    calc ∑ c ∈ Good G S 1 [y, x], wt d [y, x] c * gm G d S n c
        ≤ ∑ c ∈ Good G S 1 [y, x], wt d [y, x] c * exp (-(betaK d S.card k l / l)) := by
          refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _)
          have hlt := length_lt_of_mem_Good_succ (n := 0) hc
          rw [mem_Good] at hc
          refine gm_le_exp hd hdeg S ⟨hc.1.2.1, hc.1.2.2, by simp at hlt ⊢; omega, hc.2.1⟩
            (by rw [hc.2.2]; omega) (by rw [hc.2.2]; omega) hl
      _ = gm G d S 1 [y, x] * exp (-(betaK d S.card k l / l)) := by rw [gm, sum_mul]
      _ ≤ 1 * exp (-(betaK d S.card k l / l)) :=
          mul_le_mul_of_nonneg_right (gm_le_one hd hdeg S 1 (by simp)) (exp_pos _).le
      _ = _ := one_mul _

/-! ### Conditioning on the first step -/

lemma headIn_iff {A : Finset V} {p : List V} : HeadIn A p ↔ ∃ y ∈ A, p.head? = some y := by
  cases p with
  | nil => simp
  | cons a p => simp

/-- **Conditioning on the first step.** -/
theorem visitMass_le (x : V) (S : Finset V) (k : ℕ) :
    visitMass G d x S k ≤ (if k ≤ 1 then 1 else 0) +
      (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, gm G d S (k - [y, x].countP (· ∈ S)) [y, x] := by
  set cond : List V → Prop := fun p => (∃ y ∈ S, p.head? = some y) ∧ p.countP (· ∈ S) = k
    with hcond
  set P := (range (Fintype.card V)).biUnion (fun j => (spaths G j x).filter cond) with hP
  have hdisj : ((range (Fintype.card V) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => (spaths G j x).filter cond) := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro p h1 h2
    have := (mem_spaths.1 (mem_filter.1 h1).1).1
    have := (mem_spaths.1 (mem_filter.1 h2).1).1
    exact hij (by omega)
  have hmemP : ∀ p ∈ P, SExt G [x] p ∧ HeadIn S p ∧ p.countP (· ∈ S) = k := by
    intro p hp
    obtain ⟨j, _, hp⟩ := mem_biUnion.1 hp
    rw [mem_filter] at hp
    obtain ⟨_, hsuf, hnd, hch⟩ := mem_spaths.1 hp.1
    exact ⟨⟨hsuf, hnd, hch⟩, headIn_iff.2 hp.2.1, hp.2.2⟩
  have h1 : visitMass G d x S k = ∑ p ∈ P, wt d [x] p := by
    rw [hP, sum_biUnion hdisj, visitMass]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun p hp => ?_
    have hlen := (mem_spaths.1 hp).1
    split_ifs
    · simp [wt, hlen]
    · rfl
  rw [h1, ← sum_filter_add_sum_filter_not P (fun p => p = [x])]
  have hcov : ∀ p ∈ P.filter (fun p => ¬ p = [x]), ∃ y ∈ G.neighborFinset x, [y, x] <:+ p := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨c, hc, hcp⟩ := exists_child (List.cons_ne_nil x []) (hmemP p hp.1).1 hp.2
    obtain ⟨v, p', w, hv, hvw, _, rfl⟩ := mem_step.1 hc
    obtain ⟨rfl, rfl⟩ := List.cons.inj hv
    exact ⟨w, (G.mem_neighborFinset _ _).2 hvw, hcp⟩
  have h2 := sum_le_sum_cover (P.filter (fun p => ¬ p = [x])) (G.neighborFinset x)
    (fun y p => [y, x] <:+ p) (wt d [x]) (fun _ _ => wt_nonneg _ _) hcov
  refine add_le_add ?_ (h2.trans ?_)
  · -- the trivial path `[x]`
    by_cases hk : k ≤ 1
    · rw [if_pos hk]
      calc _ ≤ ∑ p ∈ ({[x]} : Finset (List V)), wt d [x] p :=
            sum_le_sum_of_subset_of_nonneg (fun p hp => by
              rw [mem_filter] at hp; rw [mem_singleton]; exact hp.2)
              (fun _ _ _ => wt_nonneg _ _)
        _ = 1 := by rw [sum_singleton, wt_self]
    · rw [if_neg hk]
      refine le_of_eq (sum_eq_zero fun p hp => ?_)
      rw [mem_filter] at hp
      exfalso
      have h3 := (hmemP p hp.1).2.2
      rw [hp.2] at h3
      have : [x].countP (· ∈ S) ≤ 1 := List.countP_le_length.trans (by simp)
      omega
  · rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have hsub : (P.filter (fun p => ¬ p = [x])).filter (fun p => [y, x] <:+ p) ⊆
        Good G S (k - [y, x].countP (· ∈ S)) [y, x] := by
      intro p hp
      rw [mem_filter, mem_filter] at hp
      obtain ⟨hs, hh, hcnt⟩ := hmemP p hp.1.1
      have hyx : [y, x] <:+ p := hp.2
      rw [mem_Good]
      refine ⟨⟨hyx, hs.2.1, hs.2.2⟩, hh, ?_⟩
      have := countP_le_of_suffix S hyx
      omega
    calc _ = ∑ p ∈ (P.filter (fun p => ¬ p = [x])).filter (fun p => [y, x] <:+ p),
          (d : ℝ)⁻¹ * wt d [y, x] p := by
          refine sum_congr rfl fun p hp => ?_
          rw [mem_filter] at hp
          have hyx : [y, x] <:+ p := hp.2
          rw [wt_mul (c := [y, x]) (by simp) hyx.length_le]
          simp [wt]
      _ = (d : ℝ)⁻¹ * ∑ p ∈ (P.filter (fun p => ¬ p = [x])).filter (fun p => [y, x] <:+ p),
          wt d [y, x] p := by rw [mul_sum]
      _ ≤ (d : ℝ)⁻¹ * gm G d S (k - [y, x].countP (· ∈ S)) [y, x] := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wt_nonneg _ _

/-! ### The tail -/

/-- The trivial bound `visitMass ≤ 3`. -/
lemma visitMass_le_three (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (S : Finset V)
    (k : ℕ) : visitMass G d x S k ≤ 3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine (visitMass_le x S k).trans ?_
  have h1 : (if k ≤ 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h2 : ∑ y ∈ G.neighborFinset x, gm G d S (k - [y, x].countP (· ∈ S)) [y, x] ≤ d + 1 := by
    calc _ ≤ ∑ _y ∈ G.neighborFinset x, (1 : ℝ) :=
          sum_le_sum fun y _ => gm_le_one hd hdeg S _ (by simp)
      _ = G.degree x := by rw [sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
      _ ≤ d + 1 := by exact_mod_cast hdeg x
  have h3 : (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, gm G d S (k - [y, x].countP (· ∈ S)) [y, x]
      ≤ (d : ℝ)⁻¹ * (d + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (d : ℝ)⁻¹ * (d + 1) ≤ 2 := by
    rw [inv_mul_le_iff₀ hd0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  linarith

/-- No simple path contains more than `|S|` vertices of `S`. -/
lemma visitMass_eq_zero (x : V) (S : Finset V) {k : ℕ} (hk : S.card < k) :
    visitMass G d x S k = 0 := by
  refine sum_eq_zero fun j _ => sum_eq_zero fun p hp => ?_
  rw [if_neg]
  rintro ⟨-, hc⟩
  have := countP_le_card (mem_spaths.1 hp).2.2.1 S
  omega

/-- The main-regime bound: for `k ≥ 2` and any `l ≥ 1`,
`visitMass ≤ d⁻¹ (d + 1) e^{−β/l}`. -/
lemma visitMass_le_exp (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (S : Finset V)
    {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    visitMass G d x S k ≤ (d : ℝ)⁻¹ * (d + 1) * exp (-(betaK d S.card k l / l)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine (visitMass_le x S k).trans ?_
  rw [if_neg (by omega), zero_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∑ _y ∈ G.neighborFinset x, exp (-(betaK d S.card k l / l)) :=
        sum_le_sum fun y hy =>
          gm_pair_le hd hdeg S ((G.mem_neighborFinset _ _).1 hy) hk hl
    _ = G.degree x * exp (-(betaK d S.card k l / l)) := by
        rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    _ ≤ (d + 1) * exp (-(betaK d S.card k l / l)) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        exact_mod_cast hdeg x

/-- The arithmetic of the choice `l = ⌊4(d + 1)m/k⌋ + 1`. -/
lemma key_ineq {d m k : ℕ} (hd : 2 ≤ d) (hk48 : 48 ≤ k) (hkm : 64 * (d + 1) * m ≤ k ^ 2)
    (hmk : k ≤ m) :
    1 / (16 * (4 * (d : ℝ) + 5)) * (k : ℝ) ^ 2 / m ≤
      betaK d m k (4 * (d + 1) * m / k + 1) / ((4 * (d + 1) * m / k + 1 : ℕ) : ℝ) := by
  set l := 4 * (d + 1) * m / k + 1 with hl
  have hk0 : 0 < k := by omega
  -- integer facts about `l`
  have hLK1 : 4 * (d + 1) * m < l * k := by
    rw [hl, add_mul, one_mul]; exact Nat.lt_div_mul_add hk0
  have hLK2 : l * k ≤ 4 * (d + 1) * m + k := by
    rw [hl, add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hl1 : 1 ≤ l := Nat.le_add_left 1 _
  -- real versions
  have hD2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK48 : (48 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk48
  have hKM : 64 * ((d : ℝ) + 1) * (m : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hkm
  have hMK : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmk
  have hR1 : 4 * ((d : ℝ) + 1) * (m : ℝ) ≤ (l : ℝ) * (k : ℝ) := by exact_mod_cast hLK1.le
  have hR2 : (l : ℝ) * (k : ℝ) ≤ 4 * ((d : ℝ) + 1) * (m : ℝ) + (k : ℝ) := by
    exact_mod_cast hLK2
  have hL0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  set D : ℝ := (d : ℝ) with hD
  set M : ℝ := (m : ℝ) with hM
  set K : ℝ := (k : ℝ) with hK
  set L : ℝ := (l : ℝ) with hL
  have hK0 : (0 : ℝ) < K := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  -- `(d + 1)m/l ≤ k/4`
  have h1 : (D + 1) * M / L ≤ K / 4 := by
    rw [div_le_iff₀ hL0]; nlinarith
  -- `l − 1 ≤ k/16`
  have h2 : L - 1 ≤ K / 16 := by
    have : (L - 1) * K ≤ K ^ 2 / 16 := by nlinarith
    have : (L - 1) * K ≤ K / 16 * K := by nlinarith
    exact le_of_mul_le_mul_right this hK0
  -- `β ≥ k/16`
  have h3 : K / 16 ≤ betaK d m k l := by
    simp only [betaK]
    rw [← hD, ← hM, ← hK, ← hL]
    have h4 : (D - 1) * (K - 3) - 3 * (D + 1) - K / 4 ≥ D * K / 4 := by nlinarith
    have h5 : ((D - 1) * (K - 3) - 3 * (D + 1) - (D + 1) * M / L) / (2 * D) ≥ K / 8 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  -- conclusion
  rw [div_le_div_iff₀ hM0 hL0]
  have h6 : L * K ≤ (4 * D + 5) * M := by nlinarith
  have h7 : 1 / (16 * (4 * D + 5)) * K ^ 2 * L ≤ K * M / 16 := by
    rw [show 1 / (16 * (4 * D + 5)) * K ^ 2 * L = K * (L * K) / (16 * (4 * D + 5)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc 1 / (16 * (4 * D + 5)) * K ^ 2 * L ≤ K * M / 16 := h7
    _ ≤ betaK d m k l * M := by nlinarith

/-- **Restricted visits, tail form (Appendix C.1).** On every finite simple graph of maximum
degree `≤ d + 1`, `d ≥ 2`: the `d^{−j}`-mass of the simple paths from `x` ending at their `k`-th
vertex of `S` is at most `3 e^{12} · e^{−k²/(16(4d + 5)|S|)}`. -/
theorem restrictedVisitsTail (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    RestrictedVisitsTail G d (3 * exp 12) (1 / (16 * (4 * (d : ℝ) + 5))) := by
  intro x S k
  have hd1 : 1 ≤ d := by omega
  set c : ℝ := 1 / (16 * (4 * (d : ℝ) + 5)) with hc
  have hc0 : 0 < c := by positivity
  have hD2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hkm : S.card < k
  · rw [visitMass_eq_zero x S hkm]; positivity
  replace hkm : k ≤ S.card := not_lt.1 hkm
  by_cases hmain : 48 ≤ k ∧ 64 * (d + 1) * S.card ≤ k ^ 2
  · set l := 4 * (d + 1) * S.card / k + 1 with hl
    have hl1 : 1 ≤ l := Nat.le_add_left 1 _
    have h1 := visitMass_le_exp hd1 hdeg x S (by omega : 2 ≤ k) hl1
    have h2 := key_ineq hd hmain.1 hmain.2 hkm
    rw [← hl] at h2
    have h3 : exp (-(betaK d S.card k l / l)) ≤ exp (-(c * k ^ 2 / S.card)) := by
      rw [exp_le_exp, neg_le_neg_iff]
      rw [hc]; exact h2
    have h4 : (d : ℝ)⁻¹ * (d + 1) ≤ 3 * exp 12 := by
      have hd0 : (0 : ℝ) < d := by positivity
      have : (d : ℝ)⁻¹ * (d + 1) ≤ 2 := by
        rw [inv_mul_le_iff₀ hd0]; linarith
      have : (1 : ℝ) ≤ exp 12 := one_le_exp (by norm_num)
      linarith
    calc visitMass G d x S k ≤ (d : ℝ)⁻¹ * (d + 1) * exp (-(betaK d S.card k l / l)) := h1
      _ ≤ (3 * exp 12) * exp (-(c * k ^ 2 / S.card)) :=
          mul_le_mul h4 h3 (exp_pos _).le (by positivity)
  · -- trivial regime: `c k²/m ≤ 12`
    have hsmall : c * (k : ℝ) ^ 2 / S.card ≤ 12 := by
      rcases Nat.eq_zero_or_pos S.card with h0 | h0
      · rw [h0]; simp
      have hm : (1 : ℝ) ≤ S.card := by exact_mod_cast h0
      have hm0 : (0 : ℝ) < S.card := by linarith
      rw [div_le_iff₀ hm0]
      have hc' : c ≤ 1 / 208 := by
        rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rcases not_and_or.1 hmain with h | h
      · have hk : (k : ℝ) ≤ 47 := by exact_mod_cast (by omega : k ≤ 47)
        have hk0 : (0 : ℝ) ≤ k := by positivity
        have : (k : ℝ) ^ 2 ≤ 2209 := by nlinarith
        nlinarith
      · replace h : k ^ 2 < 64 * (d + 1) * S.card := not_le.1 h
        have h' : (k : ℝ) ^ 2 ≤ 64 * ((d : ℝ) + 1) * S.card := by exact_mod_cast h.le
        have : c * (k : ℝ) ^ 2 ≤ c * (64 * ((d : ℝ) + 1) * S.card) :=
          mul_le_mul_of_nonneg_left h' hc0.le
        have : c * (64 * ((d : ℝ) + 1)) ≤ 1 := by
          rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
        nlinarith
    calc visitMass G d x S k ≤ 3 := visitMass_le_three hd1 hdeg x S k
      _ = 3 * exp 12 * exp (-12) := by rw [mul_assoc, ← exp_add]; simp
      _ ≤ 3 * exp 12 * exp (-(c * k ^ 2 / S.card)) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by positivity)

/-- **Restricted visits on `(d + 1)`-regular graphs** (the form requested for Appendix C.1). -/
theorem restrictedVisitsTail_regular (hd : 2 ≤ d) (hreg : G.IsRegularOfDegree (d + 1)) :
    RestrictedVisitsTail G d (3 * exp 12) (1 / (16 * (4 * (d : ℝ) + 5))) :=
  restrictedVisitsTail hd fun v => (hreg v).le

/-- Expected restricted visits are `O(√m)` (from the tail, `Walk/Bubble.lean`). -/
theorem restrictedVisitsMean (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    RestrictedVisitsMean G d (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) :=
  restrictedVisitsMean_of_tail (by positivity) (by positivity) (restrictedVisitsTail hd hdeg)

end CriticalCounting.HardCore.Walk.Visits
