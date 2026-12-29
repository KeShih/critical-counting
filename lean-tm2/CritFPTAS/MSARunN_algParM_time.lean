import CritFPTAS.MSARunDefs
import CritFPTAS.MSAN_coreM_time
import CritFPTAS.KEnum2N_darts
import CritFPTAS.lopercN_sepQM_time_le

/-! RUN-M T2 bounds the charged run parameters of MSARunDefs.lean:123. -/

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost
open CritFPTAS.MSA.N

variable {d : ℕ}

private def parBound (B t : ℕ) (m : TimeM (ℚ × ℚ × ℚ × ℚ × ℚ × ℕ)) : Prop :=
  m.time ≤ B ^ t ∧
    sizeQ m.val.1 + sizeQ m.val.2.1 + sizeQ m.val.2.2.1 + sizeQ m.val.2.2.2.1 +
      sizeQ m.val.2.2.2.2.1 ≤ B ^ t

section Steps

variable {B t i j : ℕ} {f : ℚ → TimeM (ℚ × ℚ × ℚ × ℚ × ℚ × ℕ)}

-- Abstract each intermediate rational, keeping only its size for the rest of the run.
private theorem parStep {m : TimeM ℚ} (hB : 2 ≤ B) (ht : m.time ≤ B ^ i)
    (hs : sizeQ m.val ≤ B ^ j) (hi : i ≤ t)
    (hf : ∀ x, sizeQ x ≤ B ^ j → parBound B t (f x)) :
    parBound B (t + 1) (m >>= f) := by
  have hr := hf m.val hs
  exact ⟨cmt_pow_add hB (cmt_pow_mono hB ht hi) hr.1,
    cmt_pow_mono hB hr.2 (Nat.le_succ t)⟩

private theorem parCast {n : ℕ} (hB : 2 ≤ B) (hn : n + 1 ≤ B) (ht : 1 ≤ t)
    (hf : ∀ x, sizeQ x ≤ B ^ 1 → parBound B t (f x)) :
    parBound B (t + 1) (castQ n >>= f) := by
  have h : sizeQ (n : ℚ) ≤ B ^ 1 := (sizeQ_natCast_le n).trans (hn.trans (pow_one B).ge)
  exact parStep hB (by rw [sizeQ_natCast] at h; exact h) h ht hf

private theorem parOp {m : TimeM ℚ} {a b : ℚ} {s : ℕ} (hB : 2 ≤ B)
    (ha : sizeQ a ≤ B ^ i) (hb : sizeQ b ≤ B ^ j)
    (ht : m.time = (sizeQ a + sizeQ b + 1) ^ 2)
    (hs : sizeQ a ≤ B ^ max i j → sizeQ b ≤ B ^ max i j → sizeQ m.val ≤ B ^ s)
    (hi : 2 * max i j + 4 ≤ t) (hf : ∀ x, sizeQ x ≤ B ^ s → parBound B t (f x)) :
    parBound B (t + 1) (m >>= f) := by
  have hx := cmt_pow_mono hB ha (le_max_left i j)
  have hy := cmt_pow_mono hB hb (le_max_right i j)
  exact parStep hB (ht.le.trans (cmt_pow_op hB hx hy)) (hs hx hy) hi hf

private theorem parMin {a b : ℚ} (hB : 2 ≤ B) (ha : sizeQ a ≤ B ^ i)
    (hb : sizeQ b ≤ B ^ j) (hi : 2 * max i j + 4 ≤ t)
    (hf : ∀ x, sizeQ x ≤ B ^ max i j → parBound B t (f x)) :
    parBound B (t + 1) (LOPerc.minQM a b >>= f) := by
  refine parOp hB ha hb ?_ ?_ hi hf
  · unfold LOPerc.minQM
    by_cases h : a < b <;> simp [ltQ, h]
  · rw [LOPerc.minQM_val, LOPerc.minQ]
    exact fun hx hy => LOPerc.N.M2c1.sz_ite hx hy

private theorem parPow {a : ℚ} {n : ℕ} (hB : 2 ≤ B) (ha : sizeQ a ≤ B ^ i)
    (hn : n ≤ B) (hi : 1 ≤ i ∧ 2 * i + 9 ≤ t)
    (hf : ∀ x, sizeQ x ≤ B ^ (i + 1 + 2) → parBound B t (f x)) :
    parBound B (t + 1) (powQ a n >>= f) := by
  have hn' := hn.trans (pow_one B).ge
  refine parStep hB (cmt_powQ_time hB hi.1 ha hn') ?_ hi.2 hf
  rw [powQ_val]
  exact cmt_sizeQ_pow hB ha hn'

end Steps

set_option maxHeartbeats 1000000 in
private theorem parBound_run (c : AlgConsts) (n N X : ℕ)
    (hc : d + c.Kb + c.Cf + c.Cg + c.Kop + 8 ≤ X) (hn : n + N + 2 ≤ X) :
    parBound X 128 (algParM c d n (epsN N)) := by
  have hX : 2 ≤ X := by omega
  have hd : d ≤ X := by omega
  have hCg : c.Cg ≤ X := by omega
  have hlamSize : sizeQ (MSA.lamcQM d).val ≤ X ^ 10 := by
    rw [lamcQM_val]
    exact cmt_lamcQ_size hX hd
  have hε : sizeQ (epsN N) ≤ X ^ 1 := by
    rw [pow_one]
    exact (sizeQ_inv_le _).trans ((sizeQ_natCast_le N).trans (by omega))
  have lit (q : ℚ) (hq : sizeQ q ≤ 8) : sizeQ q ≤ X ^ 1 := by rw [pow_one]; omega
  have t1 := lit 1 (by decide)
  have t2 := lit 2 (by decide)
  unfold algParM
  -- The moment bound M.
  refine parCast hX (by clear * - hc; omega) (by decide) fun dq hdq => ?_
  refine parOp hX hdq t1 rfl (cmt_sizeQ_add hX) (by decide) fun d1 hd1 => ?_
  refine parCast hX (by clear * - hn; omega) (by decide) fun nq hnq => ?_
  refine parOp hX hnq t1 rfl (cmt_sizeQ_add hX) (by decide) fun n1 hn1 => ?_
  refine parStep hX (cmt_lamcQM_time hX hd) hlamSize (by decide) fun lam hlam => ?_
  refine parOp hX hdq t1 rfl (cmt_sizeQ_sub hX) (by decide) fun dm hdm => ?_
  refine parOp hX hdm hdq rfl (cmt_sizeQ_div hX) (by decide) fun qd hqd => ?_
  refine parOp hX t1 hqd rfl (cmt_sizeQ_div hX) (by decide) fun iqd hiqd => ?_
  refine parPow hX hiqd hd (by decide) fun pw hpw => ?_
  refine parCast hX (by clear * - hc; omega) (by decide) fun kb hkb => ?_
  refine parOp hX hlam hd1 rfl (cmt_sizeQ_mul hX) (by decide) fun a1 ha1 => ?_
  refine parOp hX ha1 hn1 rfl (cmt_sizeQ_mul hX) (by decide) fun a2 ha2 => ?_
  refine parOp hX hpw hd1 rfl (cmt_sizeQ_mul hX) (by decide) fun b1 hb1 => ?_
  refine parOp hX hb1 hkb rfl (cmt_sizeQ_mul hX) (by decide) fun b2 hb2 => ?_
  refine parOp hX hb2 hn1 rfl (cmt_sizeQ_mul hX) (by decide) fun b3 hb3 => ?_
  refine parOp hX ha2 hb3 rfl (cmt_sizeQ_mul hX) (by decide) fun M hM => ?_
  -- The tolerance, cutoff and radius parameter.
  refine parOp hX t2 hM rfl (cmt_sizeQ_mul hX) (by decide) fun m2 hm2 => ?_
  refine parOp hX hε hm2 rfl (cmt_sizeQ_div hX) (by decide) fun eta heta => ?_
  refine parPow hX heta hX (by decide) fun e2 he2 => ?_
  refine parOp hX he2 t2 rfl (cmt_sizeQ_div hX) (by decide) fun h2 hh2 => ?_
  refine parMin hX t1 hh2 (by decide) fun delta hdelta => ?_
  refine parCast hX (by clear * - hc; omega) (by decide) fun cf hcf => ?_
  refine parOp hX hcf hn1 rfl (cmt_sizeQ_mul hX) (by decide) fun x1 hx1 => ?_
  refine parOp hX hx1 t1 rfl (cmt_sizeQ_add hX) (by decide) fun x2 hx2 => ?_
  refine parOp hX t2 hx2 rfl (cmt_sizeQ_mul hX) (by decide) fun x3 hx3 => ?_
  refine parOp hX heta hx3 rfl (cmt_sizeQ_div hX) (by decide) fun x4 hx4 => ?_
  refine parOp hX t1 (lit 4 (by decide)) rfl (cmt_sizeQ_div hX) (by decide) fun q4 hq4 => ?_
  refine parMin hX hq4 hx4 (by decide) fun s hs => ?_
  -- The gauge radius R and operator bound B.
  refine parOp hX t2 hnq rfl (cmt_sizeQ_mul hX) (by decide) fun y1 hy1 => ?_
  refine parOp hX hy1 t2 rfl (cmt_sizeQ_add hX) (by decide) fun y2 hy2 => ?_
  refine parOp hX hy2 hs rfl (cmt_sizeQ_div hX) (by decide) fun y3 hy3 => ?_
  refine parPow hX hy3 hCg (by decide) fun R hR => ?_
  refine parCast hX (by clear * - hc; omega) (by decide) fun kop hkop => ?_
  refine parOp hX (lit 3 (by decide)) hn1 rfl (cmt_sizeQ_mul hX) (by decide) fun z1 hz1 => ?_
  refine parOp hX hz1 hR rfl (cmt_sizeQ_mul hX) (by decide) fun z2 hz2 => ?_
  refine parOp hX hz2 hkop rfl (cmt_sizeQ_mul hX) (by decide) fun B hB => ?_
  -- The step size and the two oracle tolerances.
  refine parPow hX hkop hX (by decide) fun k2 hk2 => ?_
  refine parOp hX (lit 8 (by decide)) hk2 rfl (cmt_sizeQ_mul hX) (by decide) fun w1 hw1 => ?_
  refine parPow hX hB hX (by decide) fun B2 hB2 => ?_
  refine parOp hX hw1 hB2 rfl (cmt_sizeQ_mul hX) (by decide) fun w2 hw2 => ?_
  refine parOp hX hdelta hw2 rfl (cmt_sizeQ_div hX) (by decide) fun γ hγ => ?_
  refine parOp hX hγ hdelta rfl (cmt_sizeQ_mul hX) (by decide) fun v1 hv1 => ?_
  refine parOp hX (lit 16 (by decide)) hB rfl (cmt_sizeQ_mul hX) (by decide) fun u1 hu1 => ?_
  refine parOp hX hu1 hkop rfl (cmt_sizeQ_mul hX) (by decide) fun u2 hu2 => ?_
  refine parOp hX hv1 hu2 rfl (cmt_sizeQ_div hX) (by decide) fun xi hxi => ?_
  refine parOp hX (lit 48 (by decide)) hR rfl (cmt_sizeQ_mul hX) (by decide) fun l1 hl1 => ?_
  refine parOp hX hl1 hn1 rfl (cmt_sizeQ_mul hX) (by decide) fun l2 hl2 => ?_
  refine parOp hX hdelta hl2 rfl (cmt_sizeQ_div hX) (by decide) fun ηL hηL => ?_
  refine parOp hX t2 hR rfl (cmt_sizeQ_mul hX) (by decide) fun c1 hc1 => ?_
  refine parOp hX hc1 hn1 rfl (cmt_sizeQ_mul hX) (by decide) fun c2 hc2 => ?_
  refine parOp hX hxi hc2 rfl (cmt_sizeQ_div hX) (by decide) fun ηC hηC => ?_
  -- The step count contributes time only.
  refine parOp hX (lit 8 (by decide)) hB2 rfl (cmt_sizeQ_mul hX) (by decide) fun s1 hs1 => ?_
  refine parOp hX (lit 5 (by decide)) hdelta rfl (cmt_sizeQ_mul hX) (by decide) fun s2 hs2 => ?_
  refine parOp hX hs1 hs2 rfl (cmt_sizeQ_div hX) (by decide) fun s3 hs3 => ?_
  refine parOp hX hs3 hγ rfl (cmt_sizeQ_div hX) (by decide) fun s4 hs4 => ?_
  constructor
  · change (sizeQ s4 + 1) ^ 2 + 0 ≤ _
    rw [Nat.add_zero]
    have hceil := cmt_pow_op hX hs4 (Nat.zero_le _)
    exact cmt_pow_mono hX hceil (by decide)
  · have up : ∀ {a i : ℕ}, a ≤ X ^ i → i ≤ 30 → a ≤ X ^ 30 := fun ha hi =>
      cmt_pow_mono hX ha hi
    exact cmt_pow_mono hX (cmt_pow_sum5 hX (up hs (by decide)) (up hR (by decide))
      (up hγ (by decide)) (up hηL (by decide)) (up hηC (by decide))) (by decide)

/-- RUN-M T2, MSARunNodes.lean:254. -/
theorem algParM_time_proof (c : AlgConsts) : ∃ C : ℕ, ∀ n N : ℕ, 1 ≤ N →
    (algParM c d n (epsN N)).time ≤ (n + N + 2) ^ C ∧
    sizeQ (algParM c d n (epsN N)).val.1 + sizeQ (algParM c d n (epsN N)).val.2.1 +
      sizeQ (algParM c d n (epsN N)).val.2.2.1 + sizeQ (algParM c d n (epsN N)).val.2.2.2.1 +
      sizeQ (algParM c d n (epsN N)).val.2.2.2.2.1 ≤ (n + N + 2) ^ C := by
  let D := d + c.Kb + c.Cf + c.Cg + c.Kop + 8
  refine ⟨D * 128, fun n N _ => ?_⟩
  have h : 2 ≤ n + N + 2 := by omega
  rw [pow_mul]
  exact parBound_run c n N _ (KEnum2.N.le_pow_self h D)
    (cmt_pow_self h (by unfold D; omega))

end CritFPTAS.MSARun
