import DegreeFree.Ising.Depth
import Mathlib.Data.Nat.Log

/-! An active step removes a fresh edge. At a frozen step the take
branch stops with conditional probability at least 1/d. Thus a budget of
m + kd individual scans has survival mass at most 2^(-k). -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset Slot
noncomputable section

def rate (d : ℕ) := ((d:ℝ)-1)/d
def remainder (d n c : ℕ) := rate d ^ (n-c)

variable {d n c : ℕ}

theorem rate_bounds (hd : 2 ≤ d) : 0 ≤ rate d ∧ rate d ≤ 1 := by
  have hh : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold rate
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem rem_nonneg (hd : 2 ≤ d) (n c : ℕ) : 0 ≤ remainder d n c :=
  pow_nonneg (rate_bounds hd).1 _

theorem live_decr (hd : 2 ≤ d) {c' : ℕ} (h : c' < c) :
    remainder d n c' ≤ remainder d (n+1) c :=
  pow_le_pow_of_le_one (rate_bounds hd).1 (rate_bounds hd).2 (by omega : n+1-c ≤ n-c')

theorem frozen_decr (hd : 2 ≤ d) (j : Fin d) (n c : ℕ) :
    blend d j.val (remainder d n c) 0 ≤ remainder d (n+1) c := by
  have hj : (j.val:ℝ) < d := by exact_mod_cast j.isLt
  have h0 := Nat.cast_nonneg (α := ℝ) j.val
  calc
    _ ≤ remainder d n c * rate d := by
      have hp : (0:ℝ) < d := by linarith
      rw [blend,add_zero,div_le_iff₀ (sub_pos.mpr hj),rate,← mul_div_assoc,div_mul_eq_mul_div,
        le_div_iff₀ hp]
      linarith only [mul_nonneg (rem_nonneg hd n c) h0]
    _ ≤ _ := by
      rw [remainder,← pow_succ]
      exact pow_le_pow_of_le_one (rate_bounds hd).1 (rate_bounds hd).2
        (by omega : n+1-c ≤ n-c+1)

theorem rate_pow (hd : 2 ≤ d) : rate d ^ d ≤ 1/2 := by
  have hh : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hu : 2 ≤ (1 + 1/(d:ℝ))^d := by
    have hz := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(d:ℝ) by
      linarith only [one_div_pos.mpr hp]) d
    rw [mul_one_div_cancel hp.ne'] at hz
    linarith
  have hs : rate d * (1 + 1/(d:ℝ)) ≤ 1 := by
    rw [rate]
    field_simp
    linarith
  have hv := pow_le_one₀ (mul_nonneg (rate_bounds hd).1 (by positivity)) hs (n := d)
  rw [mul_pow] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hu (pow_nonneg (rate_bounds hd).1 d)]

theorem rem_bound (hd : 2 ≤ d) {m k : ℕ} (hc : c ≤ m) :
    remainder d (m+d*k) c ≤ (1/2:ℝ)^k := by
  refine le_trans (pow_le_pow_of_le_one (rate_bounds hd).1 (rate_bounds hd).2
    (by omega : d*k ≤ m+d*k-c)) ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (rate_bounds hd).1 d) (rate_pow hd) k

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  {A : Finset E} {edge : E → V × V} {L : Layout E d} {a : Slot E}
  (h : L.Fits edge) (ha : a.1 ∉ A) (i j : Fin d)

def liveTake : Prop := ∃ b, L.scan a i j = some b ∧ b.1 ∈ A

open Classical in
def takeTail (n : ℕ) :=
  if liveTake (L := L) (A := A) (a := a) i j then
    remainder d n ((h.order a A ha).graph i (j.val+1)).card else 0

omit [Fintype V] in
theorem survival_step (hd : 2 ≤ d) (n : ℕ) :
    blend d j.val (remainder d n ((h.order a A ha).graph i (j.val+1)).card)
      (takeTail h ha i j n) ≤ remainder d (n+1) ((h.order a A ha).graph i j.val).card := by
  classical
  rw [takeTail]
  split
  next hs =>
    obtain ⟨b,hb,hm⟩ := hs
    rw [blend_self j.isLt]
    apply live_decr hd
    obtain ⟨hn,he⟩ := h.fresh_active ha hb hm
    rw [he,card_insert_of_notMem hn]
    exact Nat.lt_succ_self _
  next hs =>
    have he : (h.order a A ha).graph i j.val = (h.order a A ha).graph i (j.val+1) := by
      apply Order.graph_fixed
      cases hb : L.scan a i j with
      | none => exact h.omitted ha hb
      | some b => exact h.missing ha hb (fun hm => hs ⟨b,hb,hm⟩)
    rw [he]
    exact frozen_decr hd _ _ _

#print axioms survival_step
#print axioms rem_bound
end
end CriticalCounting.Threshold.Spin.Fast
