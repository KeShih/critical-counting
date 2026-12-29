import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! Summation over the two arm lengths, their common prefix, and a
possible change of term. The column estimate is used only when the
arm at the fixed dart is the longer arm. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatrixPrice
open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {α : Type*} (D : Finset α) (β : ℝ)

def volume : ℝ := (1 - Real.exp (-β))⁻¹

theorem volume_pos (h : 0 < β) : 0 < volume β :=
  inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem sum_length (h : 0 < β) (n : α → ℕ) (f : α → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ j, ∑ z ∈ D.filter (fun z => n z = j), f z ≤
      K * Real.exp (-β * j)) :
    ∑ z ∈ D, f z ≤ K * volume β := by
  let m := D.sup n + 1
  have hm : ∀ z ∈ D, n z ∈ range m :=
    fun z hz => mem_range.mpr (Nat.lt_succ_of_le (le_sup hz))
  rw [← sum_fiberwise_of_maps_to (g := n) hm]
  refine (sum_le_sum fun j _ => hs j).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hq : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [mul_comm (-β), Real.exp_nat_mul]
  unfold volume
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hq), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)

def costIndex (l : Option (ℕ × Bool)) : ℕ := (l.map Prod.fst).getD 0

theorem sum_variant (h : 0 < β) (L : α → Option (ℕ × Bool)) (f : α → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ l, ∑ z ∈ D.filter (fun z => L z = l), f z ≤
      K * Real.exp (-β * costIndex l)) :
    ∑ z ∈ D, f z ≤ (3 * K) * volume β := by
  refine sum_length D β h (fun z => costIndex (L z)) f (mul_nonneg (by norm_num) hK) ?_
  intro j
  let B := D.filter fun z => costIndex (L z) = j
  let s (z : α) := (L z).map Prod.snd
  change ∑ z ∈ B, f z ≤ _
  rw [← sum_fiberwise_of_maps_to (s := B) (t := univ) (g := s)
    (fun _ _ => mem_univ _)]
  have hf (b : Option Bool) :
      (∑ z ∈ B.filter (fun z => s z = b), f z) ≤ K * Real.exp (-β * j) := by
    let l := b.map (fun t => (j,t))
    by_cases h0 : costIndex l = j
    · have he : B.filter (fun z => s z = b) = D.filter (fun z => L z = l) := by
        ext z
        simp only [B, s,mem_filter]
        cases b <;> cases hz : L z with
        | none => simp [l, costIndex] at h0 ⊢; try simp [h0]
        | some p =>
          rcases p with ⟨k,t⟩
          simp [l,costIndex,and_assoc]
      rw [he]
      exact (hs l).trans_eq (by rw [h0])
    · have he : B.filter (fun z => s z = b) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        intro z hz
        obtain ⟨hz,hb⟩ := mem_filter.mp hz
        have hj := (mem_filter.mp hz).2
        apply h0
        dsimp only [l]
        rw [← hb]
        unfold s
        cases hk : L z <;> simp [costIndex,hk] at hj ⊢
        exact hj
      rw [he,sum_empty]
      exact mul_nonneg hK (Real.exp_pos _).le
  refine (sum_le_sum (fun b _ => hf b)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_option, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

def layer (R T A : α → ℕ) (L : α → Option (ℕ × Bool)) (r t a : ℕ)
    (l : Option (ℕ × Bool)) :=
  D.filter fun z => R z = r ∧ T z = t ∧ A z = a ∧ L z = l

variable (R T A : α → ℕ) (L : α → Option (ℕ × Bool))

theorem sum_layers (h : 0 < β) (v : α → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ r t a l, ∑ z ∈ layer D R T A L r t a l, v z ≤
      K * Real.exp (-β * r) * Real.exp (-β * t) * Real.exp (-β * a) *
      Real.exp (-β * costIndex l)) :
    ∑ z ∈ D, v z ≤ K * (3 * volume β ^ 4) := by
  have hp := volume_pos β h
  let q := fun n : ℕ => Real.exp (-β * n)
  have hq (n) : 0 < q n := Real.exp_pos _
  refine le_trans (b := (3 * K * volume β ^ 3) * volume β) ?_ (le_of_eq (by ring))
  refine sum_length _ β h R v (by positivity) fun r => ?_
  refine le_trans (b := 3 * (K * q r) * volume β ^ 2 * volume β) ?_
    (le_of_eq (by dsimp [q]; ring))
  refine sum_length _ β h T v (by have := hq r; positivity) fun t => ?_
  refine le_trans (b := 3 * (K * q r * q t) * volume β * volume β) ?_
    (le_of_eq (by dsimp [q]; ring))
  refine sum_length _ β h A v (by have hr := hq r; have ht := hq t; positivity) fun a => ?_
  refine le_trans (b := 3 * (K * q r * q t * q a) * volume β) ?_
    (le_of_eq (by dsimp [q]; ring))
  have hpq := fun n => (hq n).le
  refine sum_variant _ β h L v
    (mul_nonneg (mul_nonneg (mul_nonneg hK (hpq r)) (hpq t)) (hpq a)) ?_
  intro l
  simpa only [layer,filter_filter,and_assoc,q] using hs r t a l

def tilt (β : ℝ) (r t : ℕ) := Real.exp (32 * β * ((r:ℝ) + t))

def balance (β : ℝ) (r t : ℕ) : ℝ :=
  if t ≤ r then tilt β r t else (tilt β r t)⁻¹

theorem tilt_le (β : ℝ) (r t : ℕ) :
    tilt β r t ≤ balance β r t + (balance β r t)⁻¹ := by
  have h : 0 < tilt β r t := Real.exp_pos _
  unfold balance
  split
  · exact le_add_of_nonneg_right (inv_nonneg.mpr h.le)
  · rw [inv_inv]; exact le_add_of_nonneg_left (inv_nonneg.mpr h.le)

/-- Change the weight by a factor depending only on the two lengths. -/
theorem tilt_sum (h : 0 < β) {σ : ℝ} (hσ : 0 < σ) (hβ : σ ≤ β) (v : α → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ z ∈ D, A z ≤ R z ∧ A z ≤ T z)
    (F P : ℕ → ℕ → ℝ)
    (hf : ∀ r t, 0 ≤ F r t)
    (hfp : ∀ r t, F r t * Real.exp (24 * β * ((r:ℝ)+t) - P r t)
      ≤ Real.exp (-2 * β * ((r:ℝ)+t)))
    (hs : ∀ r t a l, ∑ z ∈ layer D R T A L r t a l, v z ≤
      K * Real.exp (24 * β * ((r:ℝ)+t) - σ * costIndex l - P r t)) :
    ∑ z ∈ D, v z * F (R z) (T z) ≤ K * (3 * volume σ ^ 4) := by
  refine sum_layers D σ R T A L hσ _ hK ?_
  intro r t a l
  let S := layer D R T A L r t a l
  by_cases h0 : S.Nonempty
  · obtain ⟨z,hz⟩ := h0
    obtain ⟨hz,hr,ht,ht',_⟩ := mem_filter.mp hz
    have har : (a:ℝ) ≤ r := by
      rw [← ht', ← hr]
      exact_mod_cast (ha z hz).1
    have hrt := mul_le_mul_of_nonneg_left har h.le
    have htt := mul_nonneg h.le (Nat.cast_nonneg (α := ℝ) t)
    have he : (∑ z ∈ S, v z * F (R z) (T z)) = (∑ z ∈ S, v z) * F r t := by
      rw [sum_mul]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨_,hy1,hy2,_⟩ := mem_filter.mp hy
      rw [hy1,hy2]
    have ee : Real.exp (-2 * β * ((r:ℝ)+t)) ≤
        Real.exp (-σ * r) * Real.exp (-σ * t) * Real.exp (-σ * a) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hrt,htt,mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α:=ℝ) r),
        mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α:=ℝ) t),
        mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α:=ℝ) a)]
    change (∑ z ∈ S, v z * F (R z) (T z)) ≤ _
    rw [he]
    refine (mul_le_mul_of_nonneg_right (hs r t a l) (hf r t)).trans ?_
    have heq : Real.exp (24 * β * ((r:ℝ)+t) - σ * costIndex l - P r t) =
        Real.exp (24 * β * ((r:ℝ)+t) - P r t) * Real.exp (-σ * costIndex l) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hfp r t).trans ee) hK)
      (Real.exp_pos (-σ * costIndex l)).le
    linarith only [hu]
  · have he : layer D R T A L r t a l = ∅ := not_nonempty_iff_eq_empty.mp h0
    rw [he, sum_empty]
    positivity

theorem balance_nn (r t : ℕ) : 0 ≤ balance β r t := by
  unfold balance tilt
  split <;> positivity

variable (h : 0 < β) {σ : ℝ} (hσ : 0 < σ) (hβ : σ ≤ β) (v : α → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ z ∈ D, A z ≤ R z ∧ A z ≤ T z)
include h hK ha hσ hβ

theorem out_sum
    (hs : ∀ r t a l, ∑ z ∈ layer D R T A L r t a l, v z ≤
      K * Real.exp (24 * β * ((r:ℝ)+t) - σ * costIndex l - 128 * β * r)) :
    ∑ z ∈ D, v z * balance β (R z) (T z) ≤ K * (3 * volume σ ^ 4) := by
  refine tilt_sum D β R T A L h hσ hβ v hK ha (balance β) (fun r _ => 128 * β * r)
    (balance_nn β) ?_ hs
  intro r t
  have hr : 0 ≤ β * r := by positivity
  have ht : 0 ≤ β * t := by positivity
  dsimp only [balance,tilt]
  split
  · rename_i htr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hr, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htr) h.le]
  · rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hr,ht]

theorem in_sum
    (hs : ∀ r t a l, ∑ z ∈ layer D R T A L r t a l, v z ≤
      K * Real.exp (24 * β * ((r:ℝ)+t) - σ * costIndex l - 128 * β * t)) :
    ∑ z ∈ D, v z * (balance β (R z) (T z))⁻¹ ≤ K * (3 * volume σ ^ 4) := by
  refine tilt_sum D β R T A L h hσ hβ v hK ha (fun r t => (balance β r t)⁻¹)
    (fun _ t => 128 * β * t) (fun r t => inv_nonneg.mpr (balance_nn β r t)) ?_ hs
  intro r t
  have hr : 0 ≤ β * r := by positivity
  have ht : 0 ≤ β * t := by positivity
  dsimp only [balance,tilt]
  split
  · rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hr,ht]
  · rename_i htr
    rw [inv_inv, ← Real.exp_add, Real.exp_le_exp]
    have hrt : r ≤ t := le_of_lt (lt_of_not_ge htr)
    linarith only [ht, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrt) h.le]

theorem slot_sum
    (hs : ∀ r t a l, ∑ z ∈ layer D R T A L r t a l, v z ≤
      K * Real.exp (24 * β * ((r:ℝ)+t) - σ * costIndex l)) :
    ∑ z ∈ D, v z / tilt β (R z) (T z) ≤ K * (3 * volume σ ^ 4) := by
  simp_rw [div_eq_mul_inv]
  refine tilt_sum D β R T A L h hσ hβ v hK ha (fun r t => (tilt β r t)⁻¹)
    (fun _ _ => 0) (fun _ _ => inv_nonneg.mpr (Real.exp_pos _).le) ?_ ?_
  · intro r t
    dsimp only [tilt]
    rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
    linarith only [show 0 ≤ β * ((r:ℝ)+t) by positivity]
  · simpa only [sub_zero] using hs

end CritFPTAS.CA1V2J.P16.P16K3.MatrixPrice
end
