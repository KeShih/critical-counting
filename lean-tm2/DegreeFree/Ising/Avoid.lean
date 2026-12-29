import DegreeFree.Ising.Raw

/-!
Integer recurrence for a single avoidance query. A pass multiplies the
next count by d² and a take contributes one count per cyclic start.
Only the final sum is divided. The entries at each height are bounded
by the common denominator at that height.
-/

namespace CriticalCounting.Threshold.Spin
open Finset Slot

variable {E : Type} {d : ℕ}

def space (k : Key E d) := d - k.2.2.val

theorem space_pos (k : Key E d) : 0 < space k := Nat.sub_pos_of_lt k.2.2.isLt

theorem space_cast (k : Key E d) : (space k:ℝ) = (d:ℝ) - k.2.2.val :=
  Nat.cast_sub k.2.2.isLt.le

variable [NeZero d] [DecidableEq E]

def scaleAt (k : Key E d) (h : ℕ) := space k * (d^2)^h

def allowed (slot : Option (Slot E)) (H : Finset E) : Prop := Disjoint (freeze slot ∅) H

instance (slot : Option (Slot E)) (H : Finset E) : Decidable (allowed slot H) :=
  inferInstanceAs (Decidable (Disjoint (freeze slot ∅) H))

theorem freeze_ok (slot : Option (Slot E)) (S H : Finset E) :
    Disjoint (freeze slot S) H ↔ Disjoint S H ∧ allowed slot H := by
  cases slot with
  | none => simp [freeze,allowed]
  | some b => simp [freeze,allowed,disjoint_insert_left,and_comm]

abbrev Counts (E : Type) (d : ℕ) := Key E d → ℕ

namespace Layout
variable (L : Layout E d)

def liftCount (H : Finset E) (u : Counts E d) (k : Key E d) : ℕ :=
  if allowed (L.slot k) H then
    d^2 * forward 0 u k + (List.ofFn (L.restart u k)).sum
  else 0

def count (b : Key E d) (H : Finset E) : ℕ → Counts E d
  | 0 => fun k => if k = b then space k else 0
  | h+1 => L.liftCount H (count b H h)

def numerator (a : Slot E) (b : Key E d) (H : Finset E) (h : ℕ) :=
  (List.ofFn fun i => L.count b H h (start a i)).sum

def avoid (a : Slot E) (S : Finset E) (b : Key E d) (h : ℕ) (H : Finset E) : ℚ :=
  if Disjoint S H then (L.numerator a b H h:ℚ) / ((d^2)^(h+1) : ℕ) else 0

noncomputable section

def test (b : Key E d) (H : Finset E) : Value E d :=
  fun k T => if k = b ∧ Disjoint T H then 1 else 0

def Scaled (H : Finset E) (h : ℕ) (u : Counts E d) (v : Value E d) : Prop :=
  ∀ k S, (scaleAt k h:ℝ) * v k S = if Disjoint S H then (u k:ℝ) else 0

variable {H : Finset E} {h : ℕ} {u : Counts E d} {v : Value E d}

omit [NeZero d] in
theorem Scaled.forward_step (hv : Scaled H h u v) (k : Key E d) (T : Finset E) :
    ((d:ℝ)-k.2.2.val-1) * ((d:ℝ)^2)^h * forwardCost v k T =
      if Disjoint T H then ((forward 0 u k:ℕ):ℝ) else 0 := by
  unfold forwardCost forward
  split
  · rename_i h1
    have e := hv (k.1,k.2.1,⟨k.2.2.val+1,h1⟩) T
    simpa only [scaleAt,Nat.cast_mul,Nat.cast_pow,space_cast,Nat.cast_succ,← sub_sub] using e
  · simp

theorem Scaled.restart_step (hv : Scaled H h u v) (k : Key E d) (T : Finset E) :
    ((d:ℝ)^2)^h * (d:ℝ)^2 * L.restartCost v k T =
      if Disjoint T H then ((List.ofFn (L.restart u k)).sum:ℝ) else 0 := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  rw [restartCost,average,Fin.sum_ofFn,Nat.cast_sum]
  calc
    _ = ∑ i, ((d:ℝ)*((d:ℝ)^2)^h) * L.restart v k i T := by
      rw [← mul_sum]
      field_simp
    _ = _ := by
      have hx (i : Fin d) :
          ((d:ℝ)*((d:ℝ)^2)^h) * L.restart v k i T =
            if Disjoint T H then ((L.restart u k i:ℕ):ℝ) else 0 := by
        simpa [scaleAt,restart,start,space] using hv (start (L.nextArrival k) i) T
      simp only [hx]
      split <;> simp_all only [ite_true,ite_false,sum_const_zero]

theorem scaled_lift (hv : Scaled H h u v) : Scaled H (h+1) (L.liftCount H u) (L.shift v) := by
  intro k S
  let T := freeze (L.slot k) S
  have hk : 0 < (d:ℝ)-k.2.2.val := sub_pos.mpr (by exact_mod_cast k.2.2.isLt)
  rw [shift_apply,scaleAt,Nat.cast_mul,space_cast,Nat.cast_pow,Nat.cast_pow,pow_succ,blend]
  calc
    _ = (d:ℝ)^2 * (((d:ℝ)-k.2.2.val-1) * ((d:ℝ)^2)^h * forwardCost v k T) +
        ((d:ℝ)^2)^h * (d:ℝ)^2 * L.restartCost v k T := by
      unfold T
      field_simp
    _ = _ := by
      rw [hv.forward_step,hv.restart_step L]
      unfold T
      simp only [freeze_ok,liftCount]
      by_cases he : Disjoint S H <;> by_cases hc : allowed (L.slot k) H <;> simp [he,hc]

theorem count_correct (b : Key E d) (H : Finset E) (h : ℕ) :
    Scaled H h (L.count b H h) (L.walk h (test b H)) := by
  induction h with
  | zero =>
    intro k S
    change (scaleAt k 0:ℝ) * test b H k S = _
    by_cases he : k = b <;> by_cases hh : Disjoint S H <;> simp [scaleAt,test,count,he,hh]
  | succ h ih => exact L.scaled_lift ih

theorem count_le (b : Key E d) (H : Finset E) (h : ℕ) (k : Key E d) :
    L.count b H h k ≤ scaleAt k h := by
  have hx : test b H ≤ (fun _ _ => (1:ℝ)) := by
    intro l T
    unfold test
    split <;> simp
  have hc := L.walk_mono h hx k ∅
  rw [walk_const] at hc
  have he := L.count_correct b H h k ∅
  rw [ite_eq_left (by simp : Disjoint (∅ : Finset E) H)] at he
  have h' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (scaleAt k h))
  rw [he,mul_one] at h'
  exact_mod_cast h'

theorem numerator_le (a : Slot E) (b : Key E d) (H : Finset E) (h : ℕ) :
    L.numerator a b H h ≤ (d^2)^(h+1) := by
  rw [numerator,Fin.sum_ofFn]
  refine (sum_le_sum (s := univ) fun i _ => L.count_le b H h (start a i)).trans_eq ?_
  simp [scaleAt,start,space,pow_succ]
  ring

theorem avoid_expect (a : Slot E) (S : Finset E) (b : Key E d) (h : ℕ) (H : Finset E) :
    (L.avoid a S b h H : ℝ) = L.expect a S h (test b H) := by
  have hd : (0:ℝ) < d := by exact_mod_cast (NeZero.pos d)
  have he (i : Fin d) : (d:ℝ) * ((d:ℝ)^2)^h * L.walk h (test b H) (start a i) S =
      if Disjoint S H then (L.count b H h (start a i):ℝ) else 0 := by
    simpa [scaleAt,space,start] using L.count_correct b H h (start a i) S
  have he' := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [← mul_sum] at he'
  rw [avoid,expect_apply,average]
  by_cases hs : Disjoint S H
  · simp only [hs,ite_true] at he'
    rw [ite_eq_left hs,numerator,Fin.sum_ofFn]
    push_cast
    rw [← he',pow_succ _ h]
    field_simp
  · simp only [hs,ite_false,sum_const_zero] at he'
    have hz := (mul_eq_zero.mp he').resolve_left (by positivity)
    rw [ite_eq_right hs,hz,zero_div,Rat.cast_zero]

theorem avoid_sum [Fintype E] (a : Slot E) (S : Finset E) (b : Key E d) (h : ℕ) (H : Finset E) :
    (L.avoid a S b h H : ℝ) =
      ∑ T, if Disjoint T H then L.law a S h b T else 0 := by
  rw [avoid_expect,expand]
  simp [test,ite_and,mul_ite]

#print axioms count_le
#print axioms avoid_sum
end
end Layout
end CriticalCounting.Threshold.Spin
