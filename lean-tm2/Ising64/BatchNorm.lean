import Ising64.Batch

/-! Each merge incurs the error of one greedy compression times its
mass. Summing over a level costs one compression, including when some
batches are empty. -/
namespace CriticalCounting.Threshold.Spin.Fast
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table Mixture
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  (N : TurnNet V D ℚ) (μ : Finset V → ℝ) {G : Gram D} {M : ℕ} {m : Mix D}

def encode (m : Mix D) := scale μ (fun p : Finset V × D => mans N m p.1 p.2)

omit [Fintype D] [Fintype V] in
theorem encode_append (l r : Mix D) :
    encode N μ (l ++ r) = encode N μ l + encode N μ r := by
  unfold encode
  rw [← map_add]
  simp only [mans_append,Pi.add_apply]
  rfl

omit [Fintype D] [Fintype V] in
theorem encode_times (w : ℚ) (m : Mix D) :
    encode N μ (times w m) = (w:ℝ) • encode N μ m := by
  unfold encode times
  rw [← map_smul]
  simp only [mans_smul,Pi.smul_apply]
  rfl

omit [Fintype D] [Fintype V] in
theorem encode_zero (hm : Positive m) (hz : mass m = 0) : encode N μ m = 0 := by
  induction m with
  | nil => exact map_zero (scale (D := D) μ)
  | cons p m ih =>
    have ht : Positive m := fun q hq => hm q (List.mem_cons_of_mem _ hq)
    rw [mass_cons] at hz
    have hp := hm p List.mem_cons_self
    have h0 : p.1 = 0 := by linarith only [hp,hz,ht.mass_nonneg]
    have he : encode N μ (p :: m) = encode N μ m := by
      simp [encode,mans_cons,h0]
    exact he.trans (ih ht (by linarith only [hz,h0]))

theorem encode_sq (hμ : ∀ S, 0 ≤ μ S) (l r : Mix D) :
    ‖encode N μ l - encode N μ r‖^2 =
      ∑ S, μ S * ∑ i, (mans N l S i - mans N r S i)^2 := by
  rw [encode,encode,← map_sub,norm_scale_sq hμ]
  rfl

theorem encode_reduce (hμ : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) (hm : Positive m) :
    ‖encode N μ (reduce G M m) - encode N μ m‖ ≤
      (mass m:ℝ) * √(1 / (M:ℝ)) := by
  rw [reduce]
  split
  next hz => simp [encode_zero N μ hm hz,hz,show encode N μ [] = 0 from map_zero (scale (D := D) μ)]
  next hz =>
    have hp : (0:ℝ) < mass m := by exact_mod_cast lt_of_le_of_ne hm.mass_nonneg (Ne.symm hz)
    have ht := shrink_sq N hμ h1 hG hM (normalized_prob hm hz)
    rw [← encode_sq N μ hμ] at ht
    have he : encode N μ m = (mass m:ℝ) • encode N μ (normalize m) := by
      rw [normalize,encode_times,Rat.cast_inv,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
    rw [encode_times]
    conv_lhs => arg 1; rhs; rw [he]
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt ht)

theorem encode_batch (hμ : ∀ S, 0 ≤ μ S) (h1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) (hm : Positive m) (h : ℕ) :
    ‖encode N μ (batch G M h m) - encode N μ m‖ ≤
      (mass m:ℝ) * ((h:ℝ)+1) * √(1 / (M:ℝ)) := by
  induction h generalizing m with
  | zero => simpa only [batch,Nat.cast_zero,zero_add,mul_one] using encode_reduce N μ hμ h1 hG hM hm
  | succ h ih =>
    let k := m.length / 2
    let l := m.take k
    let r := m.drop k
    have hl : Positive l := hm.take k
    have hr : Positive r := hm.drop k
    have he : l ++ r = m := List.take_append_drop k m
    have hs : (mass l:ℝ) + mass r = mass m := by rw [← Rat.cast_add,← mass_append,he]
    let q := batch G M h l ++ batch G M h r
    have hq : Positive q := (batched G hM hl h).1.append (batched G hM hr h).1
    have hh : mass q = mass m := by
      unfold q
      rw [mass_append,(batched G hM hl h).2,(batched G hM hr h).2,
        ← mass_append,he]
    have ht := encode_reduce N μ hμ h1 hG hM hq
    rw [hh] at ht
    have hsum : ‖encode N μ q - encode N μ m‖ ≤
        (mass m:ℝ) * ((h:ℝ)+1) * √(1 / (M:ℝ)) := by
      have hd : encode N μ q - encode N μ m =
          (encode N μ (batch G M h l) - encode N μ l) +
          (encode N μ (batch G M h r) - encode N μ r) := by
        rw [show encode N μ m = encode N μ l + encode N μ r by rw [← encode_append,he]]
        unfold q
        rw [encode_append]
        abel
      rw [hd]
      refine (norm_add_le _ _).trans ((add_le_add (ih hl) (ih hr)).trans_eq ?_)
      rw [← add_mul,← add_mul,hs]
    rw [← sub_add_sub_cancel (encode N μ (batch G M (h+1) m)) (encode N μ q) (encode N μ m)]
    refine (norm_add_le _ _).trans ((add_le_add ht hsum).trans_eq ?_)
    push_cast
    ring

#print axioms encode_batch
end
end CriticalCounting.Threshold.Spin.Fast
