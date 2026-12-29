import CritFPTAS.SCChainDefs
import CritFPTAS.SCProbMart
import CritFPTAS.SCSparseEmitDefs

/-!
# SC-CHAIN node `r4_window` (`proof/chain.md:71–81`)

`(R4)` from `(R1)` (`r1_cube`), `(R3)` (`r3_chain`) and `win_cov_bound`: apply `(R3)` for each
window coefficient `c = winC R b` and for `c ≡ 1`, then compare the log Bernoulli average of
`exp Q(c_b)` with `E_b Q(c_b)` (Jensen below, `SCProb.mcdiarmid` above) and `E_b Q(c_b)` with
`(1 - s^R) Q(1)` (`win_cov_bound` and the lag sum `(S6)`).

Reuse: `SCProb.mcdiarmid` (`SCProbMart.lean:279`), `SCSparseEmit.abs_NMat_le_KMat`
(`SCSparseEmitDefs.lean:382`), `AH.statLaw_sum`/`AH.statLaw_nonneg` (`AHPivotIds.lean:472–500`),
`AH.p0_pos`/`AH.p0_lt_one` (`AHBias.lean:62–68`). Searches run (`grep` in `CritFPTAS`,
`CriticalCounting`, Mathlib): `mcdiarmid|azuma|hoeffding`, `bernBitLaw|winC|winB`,
`statExp|statLaw_sum`, `NMat.*KMat`, `idxDist`, `geom_sum`; the `statExp`/`boolSeq` helpers of
`SCChainN_r3_chain.lean` are private, so small local versions are re-proved here.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

private lemma r4w_bern_nonneg {N : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b : Fin N → Bool) :
    0 ≤ bernBitLaw s b :=
  prod_nonneg fun q _ => by
    by_cases h : b q <;> simp [h, hs0, sub_nonneg.2 hs1]

private lemma r4w_bern_sum {N : ℕ} (s : ℝ) : ∑ b : Fin N → Bool, bernBitLaw s b = 1 := by
  have h := (Fintype.prod_sum (fun (q : Fin N) (x : Bool) => if x then s else 1 - s)).symm
  have h2 : ∀ q : Fin N, (∑ x : Bool, if x then s else 1 - s) = 1 := by
    intro q; rw [Fintype.sum_bool]; simp
  unfold bernBitLaw
  rw [h]
  exact prod_eq_one fun q _ => h2 q

/-- Jensen below and McDiarmid above for the log average over Bernoulli bits (`chain.md:79`). -/
private lemma r4w_conc {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (f : (Fin n → Bool) → ℝ)
    (c : Fin n → ℝ) (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) :
    0 < ∑ b, bernBitLaw s b * Real.exp (f b) ∧
    ∑ b, bernBitLaw s b * f b ≤ Real.log (∑ b, bernBitLaw s b * Real.exp (f b)) ∧
      Real.log (∑ b, bernBitLaw s b * Real.exp (f b)) ≤
        ∑ b, bernBitLaw s b * f b + (∑ i, c i ^ 2) / 2 := by
  have hb0 := r4w_bern_nonneg (N := n) hs0 hs1
  have hb1 := r4w_bern_sum (N := n) s
  set E := ∑ b, bernBitLaw s b * f b with hE
  have hmc := SCProb.mcdiarmid (fun (_ : Fin n) (a : Bool) => if a then s else 1 - s)
    (fun i a => by by_cases h : a <;> simp [h, hs0, sub_nonneg.2 hs1])
    (fun i => by rw [Fintype.sum_bool]; simp) f c hf 1
  change ∑ x, bernBitLaw s x * Real.exp (1 * (f x - E)) ≤ Real.exp (1 ^ 2 * (∑ i, c i ^ 2) / 2)
    at hmc
  have hsplit : ∑ b, bernBitLaw s b * Real.exp (f b) =
      Real.exp E * ∑ b, bernBitLaw s b * Real.exp (1 * (f b - E)) := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [one_mul, show f b = E + (f b - E) by ring, Real.exp_add]
    simp only [add_sub_cancel_left]
    ring
  have hlow : 1 ≤ ∑ b, bernBitLaw s b * Real.exp (1 * (f b - E)) := by
    have h1 : ∑ b, bernBitLaw s b * ((f b - E) + 1) ≤
        ∑ b, bernBitLaw s b * Real.exp (1 * (f b - E)) :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (by rw [one_mul]; exact Real.add_one_le_exp _) (hb0 b)
    have h2 : ∑ b, bernBitLaw s b * ((f b - E) + 1) = 1 := by
      have : ∑ b, bernBitLaw s b * ((f b - E) + 1) =
          E - E * ∑ b : Fin n → Bool, bernBitLaw s b + ∑ b : Fin n → Bool, bernBitLaw s b := by
        rw [mul_sum, hE, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun b _ => ?_
        ring
      rw [this, hb1]; ring
    linarith
  have hZpos : 0 < ∑ b, bernBitLaw s b * Real.exp (f b) := by
    rw [hsplit]; exact mul_pos (Real.exp_pos _) (by linarith)
  refine ⟨hZpos, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hZpos, hsplit]
    nlinarith [Real.exp_pos E]
  · rw [Real.log_le_iff_le_exp hZpos, hsplit, Real.exp_add]
    rw [one_pow, one_mul] at hmc
    exact mul_le_mul_of_nonneg_left hmc (Real.exp_pos _).le

private lemma r4w_fiber {V : Type*} [DecidableEq V] (Y : Finset V) (t d : ℕ) (kFun : V → ℕ)
    (hk : ∀ i ∈ Y, kFun i < t) (hm : ∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ i ∈ Y, f (kFun i) ≤ d * ∑ k ∈ range t, f k := by
  rw [← sum_fiberwise_of_maps_to (g := kFun) (t := range t)
    (fun i hi => mem_range.2 (hk i hi)), mul_sum]
  refine sum_le_sum fun k _ => ?_
  have : ∑ i ∈ Y.filter (fun i => kFun i = k), f (kFun i) =
      (Y.filter (fun i => kFun i = k)).card * f k := by
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2] : ∀ i ∈ Y.filter (fun i => kFun i = k),
      f (kFun i) = f k), sum_const, nsmul_eq_mul]
  rw [this]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm k) (hf k)

private lemma r4w_geom_range {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ n ∈ range N, x ^ n ≤ 1 / (1 - x) := by
  have h := mul_neg_geom_sum x N
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos, mul_comm, h]
  linarith [pow_nonneg hx0 N]

private lemma r4w_idx_comm (a b : ℕ) : idxDist a b = idxDist b a := by
  unfold idxDist; omega

private lemma r4w_geom {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (t k0 : ℕ) :
    ∑ k ∈ range t, x ^ idxDist k k0 ≤ 2 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [← sum_filter_add_sum_filter_not (range t) (fun k => k0 ≤ k)]
  have h1 : ∑ k ∈ (range t).filter (fun k => k0 ≤ k), x ^ idxDist k k0 ≤ 1 / (1 - x) := by
    calc ∑ k ∈ (range t).filter (fun k => k0 ≤ k), x ^ idxDist k k0
        ≤ ∑ k ∈ Ico k0 (k0 + t), x ^ idxDist k k0 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hx0 _
          intro k hk
          simp only [mem_filter, mem_range] at hk
          simp only [mem_Ico]; omega
      _ = ∑ n ∈ range t, x ^ n := by
          rw [sum_Ico_eq_sum_range, show k0 + t - k0 = t by omega]
          refine sum_congr rfl fun n _ => ?_
          congr 1; unfold idxDist; omega
      _ ≤ 1 / (1 - x) := r4w_geom_range hx0 hx1 t
  have h2 : ∑ k ∈ (range t).filter (fun k => ¬ k0 ≤ k), x ^ idxDist k k0 ≤ 1 / (1 - x) := by
    calc ∑ k ∈ (range t).filter (fun k => ¬ k0 ≤ k), x ^ idxDist k k0
        ≤ ∑ k ∈ range k0, x ^ idxDist k k0 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hx0 _
          intro k hk
          simp only [mem_filter, mem_range] at hk
          simp only [mem_range]; omega
      _ = ∑ n ∈ range k0, x ^ (n + 1) := by
          rw [← sum_range_reflect]
          refine sum_congr rfl fun n hn => ?_
          have := mem_range.1 hn
          congr 1; unfold idxDist; omega
      _ ≤ ∑ n ∈ range k0, x ^ n :=
          sum_le_sum fun n _ => pow_le_pow_of_le_one hx0 hx1.le (by omega)
      _ ≤ 1 / (1 - x) := r4w_geom_range hx0 hx1 k0
  calc _ ≤ 1 / (1 - x) + 1 / (1 - x) := add_le_add h1 h2
    _ = 2 / (1 - x) := by ring

private lemma r4w_win_count_k (R t q : ℕ) :
    ∑ k ∈ range t, (if k ≤ q ∧ q < k + R then (1 : ℝ) else 0) ≤ R := by
  rw [sum_boole]
  have : ((range t).filter (fun k => k ≤ q ∧ q < k + R)).card ≤ R := by
    calc _ ≤ (Ico (q + 1 - R) (q + 1)).card := by
          refine card_le_card fun k hk => ?_
          simp only [mem_filter, mem_range] at hk
          simp only [mem_Ico]; omega
      _ ≤ R := by rw [Nat.card_Ico]; omega
  exact_mod_cast this

private lemma r4w_win_count_q (R t k : ℕ) :
    ∑ q : Fin (t + R), (if k ≤ q.val ∧ q.val < k + R then (1 : ℝ) else 0) ≤ R := by
  rw [sum_boole]
  have : ((univ : Finset (Fin (t + R))).filter (fun q => k ≤ q.val ∧ q.val < k + R)).card ≤ R := by
    calc _ ≤ (Ico k (k + R)).card := by
          refine card_le_card_of_injOn (fun q => q.val) (fun q hq => ?_) (fun a _ b _ h => Fin.ext h)
          have hq' := (mem_filter.1 (mem_coe.1 hq)).2
          simp only [coe_Ico, Set.mem_Ico]; omega
      _ = R := by rw [Nat.card_Ico]; omega
  exact_mod_cast this

private lemma r4w_boolSeq_update {n : ℕ} (b : Fin n → Bool) (q : Fin n) (a : Bool) (m : ℕ)
    (hm : m ≠ q.val) : boolSeq (Function.update b q a) m = boolSeq b m := by
  unfold boolSeq
  by_cases h : m < n
  · rw [dif_pos h, dif_pos h, Function.update_of_ne]
    intro h'; exact hm (congrArg Fin.val h')
  · rw [dif_neg h, dif_neg h]

private lemma r4w_winC_mem {N : ℕ} (R : ℕ) (b : Fin N → Bool) (k : ℕ) :
    0 ≤ winC R b k ∧ winC R b k ≤ 1 := by
  unfold winC winB
  have h0 : 0 ≤ ∏ q ∈ range R, boolSeq b (k + q) :=
    prod_nonneg fun q _ => by unfold boolSeq; split_ifs <;> simp
  have h1 : ∏ q ∈ range R, boolSeq b (k + q) ≤ 1 :=
    prod_le_one₀ (fun q _ => by unfold boolSeq; split_ifs <;> simp) fun q _ => by
      unfold boolSeq; split_ifs <;> simp
  constructor <;> linarith

private lemma r4w_winC_diff {N : ℕ} (R : ℕ) (b : Fin N → Bool) (q : Fin N) (a : Bool) (k : ℕ) :
    |winC R (Function.update b q a) k - winC R b k| ≤
      if k ≤ q.val ∧ q.val < k + R then (1 : ℝ) else 0 := by
  split_ifs with h
  · have h1 := r4w_winC_mem R (Function.update b q a) k
    have h2 := r4w_winC_mem R b k
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have : winC R (Function.update b q a) k = winC R b k := by
      unfold winC winB
      congr 1
      refine prod_congr rfl fun r hr => ?_
      refine r4w_boolSeq_update b q a (k + r) ?_
      have := mem_range.1 hr
      intro h'; exact h ⟨by omega, by omega⟩
    rw [this]; simp

/-- The quadratic main term of `(R3)` with weights `D` and window coefficients `c`. -/
private def r4wT {V : Type*} [DecidableEq V] (d : ℕ) (D : V → V → ℝ) (Y : Finset V)
    (kFun : V → ℕ) (c : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y.erase i, D i j * c (kFun i) * c (kFun j) *
    (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))

private lemma r4w_pd {d : ℕ} (hd : 2 ≤ d) : 0 < pd d ∧ pd d ≤ 1 / 2 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold pd
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

private lemma r4w_hpow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (h : ℕ) :
    (h : ℝ) * p ^ h ≤ 2 * ((1 + p) / 2) ^ h := by
  induction h with
  | zero => simp
  | succ n ih =>
    have hq : p ≤ (1 + p) / 2 := by linarith
    have h1 : p ^ n ≤ ((1 + p) / 2) ^ n := pow_le_pow_left₀ hp0 hq n
    have hq0 : 0 ≤ ((1 + p) / 2) ^ n := by positivity
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hp0, mul_le_mul_of_nonneg_left h1 hp0,
      mul_nonneg (by linarith : 0 ≤ 1 - 2 * p) hq0]

private lemma r4w_rho {d : ℕ} (hd : 2 ≤ d) (h : ℕ) :
    |p0 d * (1 - p0 d) * (-(pd d)) ^ h| ≤ ((1 + pd d) / 2) ^ h ∧
    |p0 d * (1 - p0 d) * (-(pd d)) ^ h| * (h : ℝ) ≤ 2 * ((1 + pd d) / 2) ^ h := by
  obtain ⟨hp0, hp1⟩ := r4w_pd hd
  have hp0' := p0_pos d
  have hp1' := p0_lt_one (d := d) (by omega)
  have habs : |p0 d * (1 - p0 d) * (-(pd d)) ^ h| ≤ (pd d) ^ h := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hp0, abs_of_pos hp0',
      abs_of_pos (by linarith : 0 < 1 - p0 d)]
    have : p0 d * (1 - p0 d) ≤ 1 := by nlinarith
    calc _ ≤ 1 * pd d ^ h := by gcongr
      _ = _ := one_mul _
  have hq : (pd d) ^ h ≤ ((1 + pd d) / 2) ^ h := pow_le_pow_left₀ hp0.le (by linarith) h
  refine ⟨habs.trans hq, ?_⟩
  calc _ ≤ pd d ^ h * (h : ℝ) := by gcongr
    _ ≤ _ := by rw [mul_comm]; exact r4w_hpow hp0.le hp1 h

private lemma r4w_term {D ρ ci cj ci' cj' χi χj w : ℝ} (hw : |D * ρ| ≤ w)
    (hi : 0 ≤ ci ∧ ci ≤ 1) (hj' : 0 ≤ cj' ∧ cj' ≤ 1) (hχi : |ci' - ci| ≤ χi) (hχj : |cj' - cj| ≤ χj) :
    |D * ci' * cj' * ρ - D * ci * cj * ρ| ≤ w * (χi + χj) := by
  have e : D * ci' * cj' * ρ - D * ci * cj * ρ =
      (D * ρ) * ((ci' - ci) * cj' + ci * (cj' - cj)) := by ring
  rw [e, abs_mul]
  have h1 : |(ci' - ci) * cj' + ci * (cj' - cj)| ≤ χi + χj := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hj'.1]
      nlinarith [mul_nonneg (abs_nonneg (ci' - ci)) (sub_nonneg.2 hj'.2)]
    · rw [abs_mul, abs_of_nonneg hi.1]
      nlinarith [mul_nonneg (abs_nonneg (cj' - cj)) (sub_nonneg.2 hi.2)]
  exact mul_le_mul hw h1 (abs_nonneg _) ((abs_nonneg _).trans hw)

private lemma r4w_swap {V : Type*} [DecidableEq V] (Y : Finset V) (g : V → V → ℝ) :
    ∑ i ∈ Y, ∑ j ∈ Y.erase i, g i j = ∑ j ∈ Y, ∑ i ∈ Y.erase j, g i j := by
  refine sum_comm' ?_
  intro x y
  simp only [mem_erase]
  constructor
  · rintro ⟨hx, hyx, hy⟩
    exact ⟨⟨fun h => hyx h.symm, hx⟩, hy⟩
  · rintro ⟨⟨hxy, hx⟩, hy⟩
    exact ⟨hx, fun h => hxy h.symm, hy⟩

/-- Exchange a Bernoulli average with the off-diagonal double sum. -/
private lemma r4w_avg_swap {V : Type*} [DecidableEq V] (Y : Finset V) {N : ℕ}
    (π : (Fin N → Bool) → ℝ) (g : (Fin N → Bool) → V → V → ℝ) :
    ∑ b, π b * ∑ i ∈ Y, ∑ j ∈ Y.erase i, g b i j =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ b, π b * g b i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- Graph-free core of `(R4)`: Jensen/McDiarmid over the bits plus `win_cov_bound` (`chain.md:75–79`). -/
private lemma r4w_core {d : ℕ} (hd : 2 ≤ d) (H_wc : WinCovBoundStmt)
    {V : Type*} [DecidableEq V] (Y : Finset V) (t : ℕ) (kFun : V → ℕ)
    (hk : ∀ i ∈ Y, kFun i < t) (hm : ∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d)
    (D : V → V → ℝ) (hsym : ∀ i ∈ Y, ∀ j ∈ Y, D i j = D j i)
    (G : (ℕ → ℝ) → ℝ) (e a S : ℝ) (ha : 0 ≤ a)
    (hG : ∀ c : ℕ → ℝ, (∀ k, 0 ≤ c k ∧ c k ≤ 1) →
      0 < G c ∧ |Real.log (G c) - r4wT d D Y kFun c| ≤ e)
    (hS : ∑ i ∈ Y, ∑ j ∈ Y.erase i,
      |D i j| * ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) ≤ S)
    (hrow : ∀ i ∈ Y, ∑ j ∈ Y.erase i,
      |D i j| * ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) ≤ a)
    (R : ℕ) (hR : 1 ≤ R) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |Real.log (∑ b : Fin (t + R) → Bool, bernBitLaw s b * G (winC R b)) -
        (1 - s ^ R) * Real.log (G (fun _ => 1))| ≤
      2 * e + (R : ℝ) * R * d * a * S / 2 + S / ((R : ℝ) + 1) := by
  classical
  have hq0 : 0 ≤ (1 + pd d) / 2 := by linarith [(r4w_pd hd).1]
  obtain ⟨w, hw⟩ : ∃ w : V → V → ℝ, ∀ i j, w i j =
      |D i j| * ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : V → ℝ, ∀ i, r i = ∑ j ∈ Y.erase i, w i j := ⟨_, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : V → Fin (t + R) → ℝ, ∀ i q, χ i q =
      if kFun i ≤ q.val ∧ q.val < kFun i + R then (1 : ℝ) else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨cq, hcq⟩ : ∃ cq : Fin (t + R) → ℝ, ∀ q, cq q = ∑ i ∈ Y, χ i q * r i :=
    ⟨_, fun _ => rfl⟩
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => by
    rw [hw]; exact mul_nonneg (abs_nonneg _) (pow_nonneg hq0 _)
  have hr0 : ∀ i, 0 ≤ r i := fun i => by rw [hr]; exact sum_nonneg fun j _ => hw0 i j
  have hχ0 : ∀ i q, 0 ≤ χ i q := fun i q => by rw [hχ]; split_ifs <;> norm_num
  have hwsym : ∀ i ∈ Y, ∀ j ∈ Y, w i j = w j i := by
    intro i hi j hj; rw [hw, hw, hsym i hi j hj, r4w_idx_comm]
  have hra : ∀ i ∈ Y, r i ≤ a := fun i hi => by
    rw [hr]
    exact le_trans (le_of_eq (sum_congr rfl fun j _ => hw i j)) (hrow i hi)
  have hrS : ∑ i ∈ Y, r i ≤ S := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hS
    rw [hr]; exact sum_congr rfl fun j _ => hw i j
  have hb0 := r4w_bern_nonneg (N := t + R) hs0 hs1
  have hb1 := r4w_bern_sum (N := t + R) s
  obtain ⟨f, hf⟩ : ∃ f : (Fin (t + R) → Bool) → ℝ,
      ∀ b, f b = r4wT d D Y kFun (winC R b) := ⟨_, fun _ => rfl⟩
  -- bounded differences
  have hdiff : ∀ x q a', |f (Function.update x q a') - f x| ≤ cq q := by
    intro x q a'
    have hterm : ∀ i ∈ Y, ∀ j ∈ Y.erase i,
        |D i j * winC R (Function.update x q a') (kFun i) *
            winC R (Function.update x q a') (kFun j) *
              (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)) -
          D i j * winC R x (kFun i) * winC R x (kFun j) *
            (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))| ≤
        w i j * (χ i q + χ j q) := by
      intro i hi j hj
      refine r4w_term ?_ (r4w_winC_mem R x _) (r4w_winC_mem R _ _) ?_ ?_
      · rw [hw, abs_mul]
        exact mul_le_mul_of_nonneg_left (r4w_rho hd _).1 (abs_nonneg _)
      · rw [hχ]; exact r4w_winC_diff R x q a' _
      · rw [hχ]; exact r4w_winC_diff R x q a' _
    have hsum : |f (Function.update x q a') - f x| ≤
        (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y.erase i, w i j * (χ i q + χ j q) := by
      rw [hf, hf]
      unfold r4wT
      rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => hterm i hi j hj)
    have hsplit : ∑ i ∈ Y, ∑ j ∈ Y.erase i, w i j * (χ i q + χ j q) = 2 * cq q := by
      have h1 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, w i j * (χ i q + χ j q) =
          ∑ i ∈ Y, ∑ j ∈ Y.erase i, w i j * χ i q +
            ∑ i ∈ Y, ∑ j ∈ Y.erase i, w i j * χ j q := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      have h2 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, w i j * χ i q = cq q := by
        rw [hcq]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_mul, ← hr]; exact mul_comm _ _
      have h3 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, w i j * χ j q = cq q := by
        refine (r4w_swap Y (fun i j => w i j * χ j q)).trans ?_
        rw [hcq]
        refine sum_congr rfl fun j hj => ?_
        have : ∀ i ∈ Y.erase j, w i j * χ j q = w j i * χ j q := fun i hi => by
          rw [hwsym i (mem_of_mem_erase hi) j hj]
        rw [sum_congr rfl this, ← sum_mul, ← hr]; exact mul_comm _ _
      rw [h1, h2, h3]; ring
    linarith
  have hcq0 : ∀ q, 0 ≤ cq q := fun q => by
    rw [hcq]; exact sum_nonneg fun i _ => mul_nonneg (hχ0 i q) (hr0 i)
  have hcount : ∀ q : Fin (t + R), ∑ i ∈ Y, χ i q ≤ d * R := by
    intro q
    have h1 := r4w_fiber Y t d kFun hk hm
      (fun k => if k ≤ q.val ∧ q.val < k + R then (1 : ℝ) else 0)
      (fun k => by split_ifs <;> norm_num)
    have h2 := r4w_win_count_k R t q.val
    calc ∑ i ∈ Y, χ i q = ∑ i ∈ Y, (fun k => if k ≤ q.val ∧ q.val < k + R then (1 : ℝ) else 0)
          (kFun i) := by simp only [hχ]
      _ ≤ _ := h1
      _ ≤ d * R := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
  have hcqle : ∀ q, cq q ≤ a * (d * R) := by
    intro q
    rw [hcq]
    calc ∑ i ∈ Y, χ i q * r i ≤ ∑ i ∈ Y, χ i q * a :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hra i hi) (hχ0 i q)
      _ = (∑ i ∈ Y, χ i q) * a := by rw [sum_mul]
      _ ≤ (d * R) * a := mul_le_mul_of_nonneg_right (hcount q) ha
      _ = a * (d * R) := by ring
  have hsumcq : ∑ q, cq q ≤ R * S := by
    calc ∑ q, cq q = ∑ i ∈ Y, r i * ∑ q : Fin (t + R), χ i q := by
          simp_rw [hcq]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
      _ ≤ ∑ i ∈ Y, r i * R := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (by have := r4w_win_count_q R t (kFun i); simpa [hχ] using this) (hr0 i)
      _ = R * ∑ i ∈ Y, r i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ R * S := mul_le_mul_of_nonneg_left hrS (Nat.cast_nonneg R)
  have hsq : ∑ q, cq q ^ 2 ≤ a * (d * R) * (R * S) := by
    calc ∑ q, cq q ^ 2 ≤ ∑ q, (a * (d * R)) * cq q :=
          sum_le_sum fun q _ => by nlinarith [hcq0 q, hcqle q]
      _ = (a * (d * R)) * ∑ q, cq q := by rw [mul_sum]
      _ ≤ (a * (d * R)) * (R * S) := mul_le_mul_of_nonneg_left hsumcq (by positivity)
  obtain ⟨hZpos, hlo, hup⟩ := r4w_conc hs0 hs1 f cq hdiff
  -- compare `W = E_b G` with `Z = E_b exp f`
  have hGb : ∀ b : Fin (t + R) → Bool,
      0 < G (winC R b) ∧ |Real.log (G (winC R b)) - f b| ≤ e := fun b => by
    rw [hf]; exact hG _ (fun k => r4w_winC_mem R b k)
  have hWup : ∑ b : Fin (t + R) → Bool, bernBitLaw s b * G (winC R b) ≤
      Real.exp e * ∑ b, bernBitLaw s b * Real.exp (f b) := by
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    obtain ⟨hp, hl⟩ := hGb b
    have h1 : G (winC R b) ≤ Real.exp e * Real.exp (f b) := by
      calc G _ = Real.exp (Real.log (G (winC R b))) := (Real.exp_log hp).symm
        _ ≤ Real.exp (e + f b) := Real.exp_le_exp.2 (by linarith [(abs_le.1 hl).2])
        _ = _ := Real.exp_add _ _
    calc bernBitLaw s b * G (winC R b) ≤ bernBitLaw s b * (Real.exp e * Real.exp (f b)) :=
          mul_le_mul_of_nonneg_left h1 (hb0 b)
      _ = _ := by ring
  have hWlo : Real.exp (-e) * ∑ b, bernBitLaw s b * Real.exp (f b) ≤
      ∑ b : Fin (t + R) → Bool, bernBitLaw s b * G (winC R b) := by
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    obtain ⟨hp, hl⟩ := hGb b
    have h1 : Real.exp (-e) * Real.exp (f b) ≤ G (winC R b) := by
      calc Real.exp (-e) * Real.exp (f b) = Real.exp (-e + f b) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.log (G (winC R b))) :=
          Real.exp_le_exp.2 (by linarith [(abs_le.1 hl).1])
        _ = _ := Real.exp_log hp
    calc Real.exp (-e) * (bernBitLaw s b * Real.exp (f b)) =
          Real.exp (-e) * Real.exp (f b) * bernBitLaw s b := by ring
      _ ≤ G (winC R b) * bernBitLaw s b := mul_le_mul_of_nonneg_right h1 (hb0 b)
      _ = bernBitLaw s b * G (winC R b) := by ring
  -- logs
  have hEZ := mul_pos (Real.exp_pos (-e)) hZpos
  have hWpos : 0 < ∑ b : Fin (t + R) → Bool, bernBitLaw s b * G (winC R b) := lt_of_lt_of_le hEZ hWlo
  have hlogup : Real.log (∑ b : Fin (t + R) → Bool, bernBitLaw s b * G (winC R b)) ≤
      e + Real.log (∑ b, bernBitLaw s b * Real.exp (f b)) := by
    have h := Real.log_le_log hWpos hWup
    rwa [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at h
  have hloglo : -e + Real.log (∑ b, bernBitLaw s b * Real.exp (f b)) ≤
      Real.log (∑ b : Fin (t + R) → Bool, bernBitLaw s b * G (winC R b)) := by
    have h := Real.log_le_log hEZ hWlo
    rwa [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at h
  -- the constant coefficient `c ≡ 1`
  obtain ⟨-, hG1⟩ := hG (fun _ => 1) (fun _ => ⟨by norm_num, le_rfl⟩)
  have he0 : 0 ≤ e := (abs_nonneg _).trans hG1
  have hsR0 : 0 ≤ s ^ R := pow_nonneg hs0 R
  have hsR1 : s ^ R ≤ 1 := pow_le_one₀ hs0 hs1
  have hG1' : |(1 - s ^ R) * Real.log (G (fun _ => 1)) -
      (1 - s ^ R) * r4wT d D Y kFun (fun _ => 1)| ≤ e := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s ^ R)]
    calc (1 - s ^ R) * |Real.log (G fun _ => 1) - r4wT d D Y kFun fun _ => 1|
        ≤ 1 * e := mul_le_mul (by linarith) hG1 (abs_nonneg _) zero_le_one
      _ = e := one_mul e
  -- the mean over the bits
  have hmean : |∑ b, bernBitLaw s b * f b - (1 - s ^ R) * r4wT d D Y kFun (fun _ => 1)| ≤
      S / ((R : ℝ) + 1) := by
    have hR0 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hEf : ∑ b, bernBitLaw s b * f b - (1 - s ^ R) * r4wT d D Y kFun (fun _ => 1) =
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, (1 / 2 : ℝ) * (D i j *
          (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)) *
          (∑ b : Fin (t + R) → Bool, bernBitLaw s b * (winC R b (kFun i) * winC R b (kFun j)) - (1 - s ^ R))) := by
      have h1 : ∑ b, bernBitLaw s b * f b = ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ b : Fin (t + R) → Bool, bernBitLaw s b *
          ((1 / 2 : ℝ) * (D i j * winC R b (kFun i) * winC R b (kFun j) *
            (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)))) := by
        rw [← r4w_avg_swap]
        refine sum_congr rfl fun b _ => ?_
        rw [hf]; unfold r4wT
        rw [mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
      have h2 : (1 - s ^ R) * r4wT d D Y kFun (fun _ => 1) = ∑ i ∈ Y, ∑ j ∈ Y.erase i,
          (1 - s ^ R) * ((1 / 2 : ℝ) * (D i j * 1 * 1 *
            (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)))) := by
        unfold r4wT
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum]
      rw [h1, h2, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h3 : ∑ b : Fin (t + R) → Bool, bernBitLaw s b * ((1 / 2 : ℝ) * (D i j * winC R b (kFun i) *
          winC R b (kFun j) * (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)))) =
          (1 / 2 : ℝ) * (D i j * (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))) *
            ∑ b : Fin (t + R) → Bool, bernBitLaw s b * (winC R b (kFun i) * winC R b (kFun j)) := by
        rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
      rw [h3]; ring
    rw [hEf]
    have hterm : ∀ i ∈ Y, ∀ j ∈ Y.erase i, |(1 / 2 : ℝ) * (D i j *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)) *
        (∑ b : Fin (t + R) → Bool, bernBitLaw s b * (winC R b (kFun i) * winC R b (kFun j)) - (1 - s ^ R)))| ≤
        w i j / ((R : ℝ) + 1) := by
      intro i hi j hj
      have hj' := mem_of_mem_erase hj
      have hwc := H_wc t R hR s hs0 hs1 (kFun i) (kFun j) (hk i hi) (hk j hj')
      have hrho := (r4w_rho hd (idxDist (kFun i) (kFun j))).2
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hw]
      have h1 := mul_le_mul_of_nonneg_left hwc
        (abs_nonneg (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)))
      have h2 : |p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)| *
          ((idxDist (kFun i) (kFun j) : ℝ) / ((R : ℝ) + 1)) ≤
          2 * ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) / ((R : ℝ) + 1) := by
        rw [← mul_div_assoc]; gcongr
      calc 1 / 2 * (|D i j| * |p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)| *
            |∑ b : Fin (t + R) → Bool, bernBitLaw s b * (winC R b (kFun i) * winC R b (kFun j)) - (1 - s ^ R)|)
          = 1 / 2 * |D i j| * (|p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)| *
            |∑ b : Fin (t + R) → Bool, bernBitLaw s b * (winC R b (kFun i) * winC R b (kFun j)) - (1 - s ^ R)|) := by
            ring
        _ ≤ 1 / 2 * |D i j| *
            (2 * ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) / ((R : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ i ∈ Y, |∑ j ∈ Y.erase i, (1 / 2 : ℝ) * (D i j *
          (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)) *
          (∑ b : Fin (t + R) → Bool, bernBitLaw s b * (winC R b (kFun i) * winC R b (kFun j)) - (1 - s ^ R)))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Y, ∑ j ∈ Y.erase i, w i j / ((R : ℝ) + 1) :=
          sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => hterm i hi j hj)
      _ = (∑ i ∈ Y, r i) / ((R : ℝ) + 1) := by
          rw [sum_div]; exact sum_congr rfl fun i _ => by rw [hr, sum_div]
      _ ≤ S / ((R : ℝ) + 1) := by gcongr
  have hS0 : 0 ≤ S := le_trans (sum_nonneg fun i _ => hr0 i) hrS
  have hsq2 : (∑ q, cq q ^ 2) / 2 ≤ (R : ℝ) * R * d * a * S / 2 := by
    have : a * (d * R) * (R * S) = (R : ℝ) * R * d * a * S := by ring
    linarith
  have hRS : 0 ≤ (R : ℝ) * R * d * a * S / 2 := by positivity
  obtain ⟨hm1, hm2⟩ := abs_le.1 hmean
  obtain ⟨hg1, hg2⟩ := abs_le.1 hG1'
  rw [abs_le]; constructor <;> linarith

/-- `statExp` of a positive function is positive (`AH.statLaw_sum`, `AH.statLaw_nonneg`). -/
private lemma r4w_sE_pos {d : ℕ} (hd : 2 ≤ d) (t : ℕ) (f : (Fin t → Bool) → ℝ)
    (hf : ∀ I, 0 < f I) : 0 < statExp d t f := by
  unfold statExp
  obtain ⟨I, hI⟩ : ∃ I, 0 < statLaw d t I := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h0 : ∑ I, statLaw d t I = 0 :=
      sum_eq_zero fun I _ => le_antisymm (h I) (statLaw_nonneg hd t I)
    rw [statLaw_sum hd] at h0
    exact one_ne_zero h0
  exact sum_pos' (fun I _ => mul_nonneg (statLaw_nonneg hd t I) (hf I).le)
    ⟨I, mem_univ _, mul_pos hI (hf I)⟩

/-- Chain-modulated labels `p₀ + c (I - p₀)` stay in the unit cube on `Y` (`chain.md:51`). -/
private lemma r4w_chainY_mem {V : Type*} [DecidableEq V] (d : ℕ) (u : V → ℝ) (Y : Finset V)
    (kFun : V → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) {t : ℕ} (I : Fin t → Bool) :
    ∀ i ∈ Y, 0 ≤ chainY d u Y kFun c I i ∧ chainY d u Y kFun c I i ≤ 1 := by
  intro i hi
  have hb : 0 ≤ boolSeq I (kFun i) ∧ boolSeq I (kFun i) ≤ 1 := by
    unfold boolSeq; split_ifs <;> norm_num
  have hp0 := p0_pos d
  have hp1 : p0 d ≤ 1 := by
    unfold p0; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨hc0, hc1⟩ := hc (kFun i)
  rw [chainY, if_pos hi]
  constructor <;> nlinarith [mul_nonneg hc0 hb.1, mul_nonneg (sub_nonneg.2 hc1) hp0.le,
    mul_nonneg hc0 (sub_nonneg.2 hb.2), mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hp1)]

/-- AM–GM for an off-diagonal sum with symmetric nonnegative weights of bounded row sums. -/
private lemma r4w_gg {V : Type*} [DecidableEq V] (Y : Finset V) (γ : V → ℝ) (ψ : V → V → ℝ)
    (hψ0 : ∀ i j, 0 ≤ ψ i j) (hψs : ∀ i j, ψ i j = ψ j i) (K : ℝ)
    (hK : ∀ i ∈ Y, ∑ j ∈ Y.erase i, ψ i j ≤ K) :
    ∑ i ∈ Y, ∑ j ∈ Y.erase i, γ i * γ j * ψ i j ≤ K * ∑ i ∈ Y, γ i ^ 2 := by
  have h1 : ∀ i j, γ i * γ j * ψ i j ≤ γ i ^ 2 / 2 * ψ i j + γ j ^ 2 / 2 * ψ i j := by
    intro i j
    have := two_mul_le_add_sq (γ i) (γ j)
    nlinarith [hψ0 i j]
  have h2 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, γ j ^ 2 / 2 * ψ i j =
      ∑ j ∈ Y, ∑ i ∈ Y.erase j, γ j ^ 2 / 2 * ψ j i := by
    rw [r4w_swap Y (fun i j => γ j ^ 2 / 2 * ψ i j)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hψs]
  have h3 : ∀ i ∈ Y, ∑ j ∈ Y.erase i, γ i ^ 2 / 2 * ψ i j ≤ γ i ^ 2 / 2 * K := fun i hi => by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hK i hi) (by positivity)
  calc ∑ i ∈ Y, ∑ j ∈ Y.erase i, γ i * γ j * ψ i j
      ≤ ∑ i ∈ Y, ∑ j ∈ Y.erase i, (γ i ^ 2 / 2 * ψ i j + γ j ^ 2 / 2 * ψ i j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = ∑ i ∈ Y, ∑ j ∈ Y.erase i, γ i ^ 2 / 2 * ψ i j +
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, γ j ^ 2 / 2 * ψ i j := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => sum_add_distrib
    _ ≤ ∑ i ∈ Y, γ i ^ 2 / 2 * K + ∑ i ∈ Y, γ i ^ 2 / 2 * K := by
        rw [h2]; exact add_le_add (sum_le_sum h3) (sum_le_sum h3)
    _ = K * ∑ i ∈ Y, γ i ^ 2 := by
        rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring

private lemma r4w_pt_row {D h a b q : ℝ} (hD : |D| ≤ h + a * b) (hh : 0 ≤ h) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : |D| * q ≤ h + a * (b * q) := by
  have h1 := mul_le_mul_of_nonneg_right hD hq0
  have h2 : h * q ≤ h := mul_le_of_le_one_right hh hq1
  calc |D| * q ≤ (h + a * b) * q := h1
    _ = h * q + a * (b * q) := by ring
    _ ≤ h + a * (b * q) := by linarith

private lemma r4w_pt_tot {D h a b q E K : ℝ} (hD : |D| ≤ h + a * b) (hhK : h ≤ E + K) (hE : 0 ≤ E)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : |D| * q ≤ q * K + E + a * b * q := by
  have h1 := mul_le_mul_of_nonneg_right hD hq0
  have h2 := mul_le_mul_of_nonneg_right hhK hq0
  have h3 : E * q ≤ E := mul_le_of_le_one_right hE hq1
  calc |D| * q ≤ (h + a * b) * q := h1
    _ = h * q + a * b * q := by ring
    _ ≤ (E + K) * q + a * b * q := by linarith
    _ = E * q + q * K + a * b * q := by ring
    _ ≤ q * K + E + a * b * q := by linarith

/-- The scalar budget: `2 e + R² d a S / 2 ≤ η A` once `η₁ m ≤ δ²` (`chain.md:79–81`). -/
private lemma r4w_final {x sx δ C₃ P Kg η : ℝ} (hx0 : 0 ≤ x) (hxδ : x ≤ δ) (hx1 : x ≤ 1)
    (hs : sx ≤ δ) (hC : 0 ≤ C₃) (hP : 0 ≤ P) (hKg : 0 ≤ Kg)
    (hδM : δ * (2 + 4 * C₃ + P * (1 + Kg)) ≤ η) :
    2 * (x + C₃ * (x + sx)) + P * (x + x * (x * Kg)) / 2 ≤ η := by
  have h1 : x * x ≤ x := mul_le_of_le_one_left hx0 hx1
  have h2 : x + x * (x * Kg) ≤ δ * (1 + Kg) := by
    have e : x * (x * Kg) = (x * x) * Kg := by ring
    have h3 : x * x * Kg ≤ δ * Kg := mul_le_mul_of_nonneg_right (h1.trans hxδ) hKg
    linarith
  have h3 : P * (x + x * (x * Kg)) ≤ P * (δ * (1 + Kg)) := mul_le_mul_of_nonneg_left h2 hP
  have h4 : 0 ≤ P * (x + x * (x * Kg)) := mul_nonneg hP (by positivity)
  have h5 : C₃ * (x + sx) ≤ C₃ * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) hC
  have e2 : δ * (2 + 4 * C₃ + P * (1 + Kg)) = 2 * δ + 2 * (C₃ * (2 * δ)) + P * (δ * (1 + Kg)) := by
    ring
  linarith

/-- Row and total lag sums of the `(R3)` weights at `q = (1 + p)/2` (`chain.md:76–78`, `(S6)`). -/
private lemma r4w_weights {d : ℕ} (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (Y : Finset V)
    (t : ℕ) (kFun : V → ℕ) (hk : ∀ i ∈ Y, kFun i < t)
    (hm : ∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d)
    (Hs : V → V → ℂ) (g : V → ℂ) (E K : V → V → ℝ) (x Bω A Clag Ccore : ℝ)
    (hx0 : 0 ≤ x) (hClag : 0 ≤ Clag)
    (hHK : ∀ i ∈ Y, ∀ j ∈ Y, ‖Hs i j‖ ≤ E i j + K i j) (hE0 : ∀ i j, 0 ≤ E i j)
    (hEsum : ∑ i ∈ Y, ∑ j ∈ Y, E i j ≤ Ccore * A)
    (hlag : ∑ i ∈ Y, ∑ j ∈ Y.erase i,
      ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) * K i j ≤ Clag * Bω)
    (hg : ∀ i ∈ Y, ‖g i‖ ≤ x) (hrowH : ∀ i ∈ Y, ∑ j ∈ Y.erase i, ‖Hs i j‖ ≤ x)
    (hgA : ∑ i ∈ Y, ‖g i‖ ^ 2 ≤ A) (hBA : Bω ≤ A) :
    (∀ i ∈ Y, ∑ j ∈ Y.erase i, |(Hs i j).re + (g i).re * (g j).re| *
      ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) ≤
        x + x * (x * ((d : ℝ) * (2 / (1 - (1 + pd d) / 2))))) ∧
    ∑ i ∈ Y, ∑ j ∈ Y.erase i, |(Hs i j).re + (g i).re * (g j).re| *
      ((1 + pd d) / 2) ^ idxDist (kFun i) (kFun j) ≤
        (Clag + Ccore + (d : ℝ) * (2 / (1 - (1 + pd d) / 2))) * A := by
  obtain ⟨hp0, hp1⟩ := r4w_pd hd
  have hq0 : 0 ≤ (1 + pd d) / 2 := by linarith
  have hq1 : (1 + pd d) / 2 < 1 := by linarith
  set q := (1 + pd d) / 2 with hq
  set Kg := (d : ℝ) * (2 / (1 - q)) with hKg
  have hKg0 : 0 ≤ Kg := mul_nonneg (Nat.cast_nonneg d) (div_nonneg (by norm_num) (by linarith))
  have hDabs : ∀ i j, |(Hs i j).re + (g i).re * (g j).re| ≤ ‖Hs i j‖ + ‖g i‖ * ‖g j‖ := by
    intro i j
    refine (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) ?_)
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _) (abs_nonneg _)
      (norm_nonneg _)
  have hgeo : ∀ i ∈ Y, ∑ j ∈ Y.erase i, q ^ idxDist (kFun i) (kFun j) ≤ Kg := by
    intro i hi
    calc ∑ j ∈ Y.erase i, q ^ idxDist (kFun i) (kFun j)
        ≤ ∑ j ∈ Y, q ^ idxDist (kFun i) (kFun j) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset i Y) fun _ _ _ => pow_nonneg hq0 _
      _ ≤ d * ∑ k ∈ range t, q ^ idxDist (kFun i) k :=
          r4w_fiber Y t d kFun hk hm (fun k => q ^ idxDist (kFun i) k) (fun k => pow_nonneg hq0 _)
      _ = d * ∑ k ∈ range t, q ^ idxDist k (kFun i) := by
          congr 1; exact sum_congr rfl fun k _ => by rw [r4w_idx_comm]
      _ ≤ Kg := mul_le_mul_of_nonneg_left (r4w_geom hq0 hq1 t (kFun i)) (Nat.cast_nonneg d)
  refine ⟨fun i hi => ?_, ?_⟩
  · have hgsum : ∑ j ∈ Y.erase i, ‖g j‖ * q ^ idxDist (kFun i) (kFun j) ≤ x * Kg := by
      calc _ ≤ ∑ j ∈ Y.erase i, x * q ^ idxDist (kFun i) (kFun j) :=
            sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hg j (mem_of_mem_erase hj))
              (pow_nonneg hq0 _)
        _ ≤ x * Kg := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hgeo i hi) hx0
    calc _ ≤ ∑ j ∈ Y.erase i, (‖Hs i j‖ + ‖g i‖ * (‖g j‖ * q ^ idxDist (kFun i) (kFun j))) :=
          sum_le_sum fun j _ => r4w_pt_row (hDabs i j) (norm_nonneg _) (pow_nonneg hq0 _)
            (pow_le_one₀ hq0 hq1.le)
      _ = ∑ j ∈ Y.erase i, ‖Hs i j‖ +
          ‖g i‖ * ∑ j ∈ Y.erase i, ‖g j‖ * q ^ idxDist (kFun i) (kFun j) := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ x + x * (x * Kg) :=
          add_le_add (hrowH i hi) (mul_le_mul (hg i hi) hgsum
            (sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hq0 _)) hx0)
  · have hgg := r4w_gg Y (fun i => ‖g i‖) (fun i j => q ^ idxDist (kFun i) (kFun j))
      (fun i j => pow_nonneg hq0 _) (fun i j => by rw [r4w_idx_comm]) Kg hgeo
    have hEo : ∑ i ∈ Y, ∑ j ∈ Y.erase i, E i j ≤ Ccore * A :=
      le_trans (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset i Y)
        fun j _ _ => hE0 i j) hEsum
    calc _ ≤ ∑ i ∈ Y, ∑ j ∈ Y.erase i, (q ^ idxDist (kFun i) (kFun j) * K i j + E i j +
          ‖g i‖ * ‖g j‖ * q ^ idxDist (kFun i) (kFun j)) :=
          sum_le_sum fun i hi => sum_le_sum fun j hj =>
            r4w_pt_tot (hDabs i j) (hHK i hi j (mem_of_mem_erase hj)) (hE0 i j)
              (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1.le)
      _ = ∑ i ∈ Y, ∑ j ∈ Y.erase i, q ^ idxDist (kFun i) (kFun j) * K i j +
            ∑ i ∈ Y, ∑ j ∈ Y.erase i, E i j +
          ∑ i ∈ Y, ∑ j ∈ Y.erase i, ‖g i‖ * ‖g j‖ * q ^ idxDist (kFun i) (kFun j) := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by rw [← sum_add_distrib, ← sum_add_distrib]
      _ ≤ Clag * Bω + Ccore * A + Kg * ∑ i ∈ Y, ‖g i‖ ^ 2 :=
          add_le_add (add_le_add hlag hEo) hgg
      _ ≤ (Clag + Ccore + Kg) * A := by
          have h1 : Clag * Bω ≤ Clag * A := mul_le_mul_of_nonneg_left hBA hClag
          have h2 : Kg * ∑ i ∈ Y, ‖g i‖ ^ 2 ≤ Kg * A := mul_le_mul_of_nonneg_left hgA hKg0
          have e : (Clag + Ccore + Kg) * A = Clag * A + Ccore * A + Kg * A := by ring
          linarith

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 12 (`proof/chain.md:71–81`): `(R4)` window-average log comparison. -/
theorem r4_window_proof (H_r1 : R1CubeStmt d) (H_r3 : R3ChainStmt d)
    (H_wc : WinCovBoundStmt) : R4WindowStmt d := by
  classical
  intro Ccore κ Cμ Clag hCcore hκ hCμ hClag
  obtain ⟨η₁, hη₁0, hη₁lim, hR1⟩ := H_r1 Ccore κ Cμ hCcore hκ hCμ
  obtain ⟨C₃, hC₃, hR3⟩ := H_r3
  obtain ⟨hp0, hp1⟩ := r4w_pd hd
  have hq0 : 0 ≤ (1 + pd d) / 2 := by linarith
  have hq1 : (1 + pd d) / 2 < 1 := by linarith
  obtain ⟨Kg, hKg⟩ : ∃ Kg : ℝ, Kg = (d : ℝ) * (2 / (1 - (1 + pd d) / 2)) := ⟨_, rfl⟩
  have hKg0 : 0 ≤ Kg := by
    rw [hKg]; exact mul_nonneg (Nat.cast_nonneg d) (div_nonneg (by norm_num) (by linarith))
  obtain ⟨CS, hCS⟩ : ∃ CS : ℝ, CS = Clag + Ccore + Kg := ⟨_, rfl⟩
  have hCS0 : 0 ≤ CS := by rw [hCS]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, ∀ R : ℕ,
      M R = 2 + 4 * C₃ + (R : ℝ) * R * d * (1 + Kg) * CS := ⟨_, fun _ => rfl⟩
  have hMpos : ∀ R, 0 < M R := fun R => by rw [hM]; positivity
  have hδpos : ∀ (R : ℕ) (η : ℝ), 0 < η → 0 < min 1 (η / M R) ^ 2 := fun R η hη =>
    pow_pos (lt_min one_pos (div_pos hη (hMpos R))) 2
  refine ⟨CS, fun R η => if h : 0 < η then Classical.choose (hη₁lim _ (hδpos R η h)) else 0,
    hCS0, ?_⟩
  intro V _ _ H _ X par u Y D ω kFun t τ Bω m hYX hk hm hCF hFD hu hext hτ hB hcore hμ hlag
    R η hR hη hm₀ s hs0 hs1
  obtain ⟨hMA, hF1, hpos, hHsym, hg, hrowH, hsqH, ⟨Mv, hMv0, hMv, hMvsum⟩, -⟩ :=
    hR1 V H X par u Y D ω τ Bω m hYX hCF hFD hu hext hτ hB hcore hμ
  obtain ⟨-, -, -, ⟨E, sv, hS4, -⟩, -⟩ := hcore
  obtain ⟨hE0, -, -, hEsum, hEH, -⟩ := hS4
  set F := SCSparse.Fw H X d u Y D ω with hFdef
  set A := Bω + ∑ i ∈ Y, ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 with hAdef
  -- the smallness parameter `x = η₁ m ≤ δ²`
  have hm₀' : Classical.choose (hη₁lim _ (hδpos R η hη)) ≤ m := by simpa [hη] using hm₀
  have hxδ : η₁ m ≤ min 1 (η / M R) ^ 2 :=
    Classical.choose_spec (hη₁lim _ (hδpos R η hη)) m hm₀'
  set δ := min 1 (η / M R) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hη (hMpos R))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M R ≤ η := by
    calc δ * M R ≤ η / M R * M R := mul_le_mul_of_nonneg_right (min_le_right _ _) (hMpos R).le
      _ = η := div_mul_cancel₀ η (hMpos R).ne'
  set x := η₁ m with hxdef
  have hx0 : 0 ≤ x := hη₁0 m
  have hxδ' : x ≤ δ := hxδ.trans (by nlinarith)
  have hx1 : x ≤ 1 := hxδ'.trans hδ1
  have hsx : Real.sqrt x ≤ δ := by
    calc Real.sqrt x ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hxδ
      _ = δ := Real.sqrt_sq hδ0.le
  have hgsq0 : 0 ≤ ∑ i ∈ Y, ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ A := add_nonneg hB hgsq0
  have hgA : ∑ i ∈ Y, ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 ≤ A := by
    rw [hAdef]; linarith
  -- `(R3)` for every coefficient sequence `c ∈ [0, 1]^ℕ`
  have hR3' := hR3 V Y t kFun F u Mv A x x hk hm hu hMA hF1 hpos hA0 hx0 hx0 hx1 hMv0 hMv hMvsum
    hg hgA hsqH hHsym
  -- Hessian entries bounded by `E + K` (`S4Shape` at `cl u`, `|N| ≤ K`)
  have hdom : SCSparse.InDom τ Y (SCSparse.cl u) := by
    intro i hi
    show ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ ‖SCSparse.cl u i - (y : ℂ)‖ ≤ τ
    refine ⟨u i, ?_, ?_, ?_⟩
    · rw [hu i hi]; exact (p0_pos d).le
    · rw [hu i hi]; exact (p0_lt_one (by omega)).le
    · simp [SCSparse.cl, hτ.le]
  have hHK : ∀ i ∈ Y, ∀ j ∈ Y, ‖SCSparse.hessLog F i j (SCSparse.cl u)‖ ≤
      E i j + SCSparse.KMat H X d par 0 i j := by
    intro i hi j hj
    have h1 := hEH (SCSparse.cl u) hdom i hi j hj
    have h2 := SCSparseEmit.abs_NMat_le_KMat H X d par i j
    have h3 : ‖((SCForest.NMat H X d par i j : ℝ) : ℂ)‖ = |SCForest.NMat H X d par i j| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h4 := norm_sub_norm_le (SCSparse.hessLog F i j (SCSparse.cl u))
      ((SCForest.NMat H X d par i j : ℝ) : ℂ)
    linarith
  obtain ⟨hrow, hS⟩ := r4w_weights hd Y t kFun hk hm (fun i j => SCSparse.hessLog F i j (SCSparse.cl u))
    (fun i => SCSparse.gradLog F i (SCSparse.cl u)) E (SCSparse.KMat H X d par 0) x Bω A Clag Ccore
    hx0 hClag hHK hE0 hEsum hlag hg hrowH hgA (by linarith)
  rw [← hKg, ← hCS] at hS
  rw [← hKg] at hrow
  -- the graph-free core
  have hcoreR := r4w_core hd H_wc Y t kFun hk hm
    (fun i j => (SCSparse.hessLog F i j (SCSparse.cl u)).re +
      (SCSparse.gradLog F i (SCSparse.cl u)).re * (SCSparse.gradLog F j (SCSparse.cl u)).re)
    (fun i hi j hj => by rw [hHsym i hi j hj]; ring)
    (fun c => statExp d t (fun I => (F (SCSparse.cl (chainY d u Y kFun c I))).re))
    ((x + C₃ * (x + Real.sqrt x)) * A) (x + x * (x * Kg)) (CS * A) (by positivity)
    (fun c hc => ⟨r4w_sE_pos hd t _ fun I => (hpos _ (r4w_chainY_mem d u Y kFun c hc I)).2,
      hR3' c hc⟩)
    hS hrow R hR s hs0 hs1
  refine hcoreR.trans ?_
  have hδM' : δ * (2 + 4 * C₃ + (R : ℝ) * R * d * CS * (1 + Kg)) ≤ η := by
    rw [hM R] at hδM
    linarith [show δ * (2 + 4 * C₃ + (R : ℝ) * R * d * CS * (1 + Kg)) =
      δ * (2 + 4 * C₃ + (R : ℝ) * R * d * (1 + Kg) * CS) by ring]
  have hZ := r4w_final (P := (R : ℝ) * R * d * CS) (η := η) hx0 hxδ' hx1 hsx hC₃ (by positivity)
    hKg0 hδM'
  have hfin := mul_le_mul_of_nonneg_left hZ hA0
  calc 2 * ((x + C₃ * (x + Real.sqrt x)) * A) +
        (R : ℝ) * R * d * (x + x * (x * Kg)) * (CS * A) / 2 + CS * A / ((R : ℝ) + 1)
      = A * (2 * (x + C₃ * (x + Real.sqrt x)) +
          (R : ℝ) * R * d * CS * (x + x * (x * Kg)) / 2) + CS / ((R : ℝ) + 1) * A := by ring
    _ ≤ A * η + CS / ((R : ℝ) + 1) * A := by linarith
    _ = (CS / ((R : ℝ) + 1) + η) * A := by ring

end N
end SCChain
end CritFPTAS
