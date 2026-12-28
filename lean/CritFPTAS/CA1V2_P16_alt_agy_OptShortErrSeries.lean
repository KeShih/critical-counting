import CritFPTAS.CA1V2_P16_alt_agy_OptShortBijection
import CritFPTAS.CA1V2_P16_alt_agy_OptShortL1Series

/-!
# Error rows of a single short block

We sum all capped arms at an issuing vertex before summing the vertex
against the error marker. This uses the second moment of the shifted loop
test and keeps the full gap rate available for the numerical stop terms.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy
open scoped Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (x : Instc d) (w : Word d x.t)
variable {X : Type*}

def reaches (j : Fin x.t) (path : List x.V) : Prop :=
  path.length - 1 ∈ Icc 1 (Fintype.card x.V) ∧
  (j.castSucc, path) ∈ cappedArms x w (path.length - 1) ∧
  ∃ i < j.val, SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j.val i path

def armFactor (d r : ℕ) : ℝ :=
  ((d : ℝ)⁻¹) ^ r * Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (r : ℝ))

/-- The applying family can use any subset of the available arms, with
all terms on the same arm already summed. -/
theorem cap_sum (j : Fin x.t) (S : Finset X) (W : X → ℝ)
    (hw : ∀ y, 0 ≤ W y) (P : X → List x.V → Prop)
    (hc : ∀ y ∈ S, ∃ p, P y p ∧ reaches hd ε x w j p)
    {K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ p, ∀ U ⊆ S, (∀ y ∈ U, P y p) →
      (∑ y ∈ U, W y) ≤ K * armFactor d (p.length - 1)) :
    ∑ y ∈ S, W y ≤ K * shLoopVec hd ε x w j.val := by
  classical
  let A (r : ℕ) := (cappedArms x w r).filter (fun a => a.1.val = j.val)
  let H (p : List x.V) := (range j.val).filter fun k =>
    SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j.val k p
  let Q (r : ℕ) (y : X) : Prop := ∃ a ∈ A r, (H a.2).Nonempty ∧ P y a.2
  have hcov (y : X) (hy : y ∈ S) : ∃ r ∈ Icc 1 (Fintype.card x.V), Q r y := by
    obtain ⟨p, hy', hr, hcap, k, hk, hrel⟩ := hc y hy
    exact ⟨p.length - 1, hr, (j.castSucc,p),
      mem_filter.mpr ⟨hcap, rfl⟩, ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, hrel⟩⟩, hy'⟩
  refine (sum_le_sum_filter_of_exists S _ Q W hw hcov).trans ?_
  unfold shLoopVec
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  let V := S.filter (Q r)
  have hx : ∀ y ∈ V, ∃ a ∈ A r, (H a.2).Nonempty ∧ P y a.2 := fun y hy => (mem_filter.mp hy).2
  refine (sum_le_sum_filter_of_exists V (A r) (fun a y => (H a.2).Nonempty ∧ P y a.2)
    W hw hx).trans ?_
  unfold shLoopMass
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun a ha => ?_
  let U := V.filter fun y => (H a.2).Nonempty ∧ P y a.2
  have hsub : U ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
  have hl := ((SCLevels.mem_arms x.P.GS).mp
    ((mem_cappedArms_iff x w r a).mp (mem_filter.mp ha).1).2).2
  have hlen : a.2.length - 1 = r := by omega
  by_cases hu : U.Nonempty
  · obtain ⟨y, hy⟩ := hu
    have hh : (1 : ℝ) ≤ (H a.2).card := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (card_pos.mpr (mem_filter.mp hy).2.1).ne'
    refine (hp a.2 U hsub (fun z hz => (mem_filter.mp hz).2.2)).trans ?_
    rw [hlen]
    unfold armFactor
    exact (le_mul_of_one_le_right (by positivity) hh).trans_eq (by unfold H; ring)
  · rw [show _ = (0:ℝ) from sum_eq_zero (s := U) (f := W) (fun y hy => (hu ⟨y,hy⟩).elim)]
    exact mul_nonneg hK (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)))

theorem slot_sum (j : Fin x.t) (S : Finset X) (W : X → ℝ)
    (hw : ∀ y, 0 ≤ W y) (P : X → Fin d → Bool → List x.V → Prop)
    (hc : ∀ y ∈ S, ∃ s b p, P y s b p ∧ reaches hd ε x w j p)
    {K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ s b p, ∀ U ⊆ S, (∀ y ∈ U, P y s b p) →
      (∑ y ∈ U, W y) ≤ K * armFactor d (p.length - 1)) :
    ∑ y ∈ S, W y ≤ 2 * (d : ℝ) * K * shLoopVec hd ε x w j.val := by
  classical
  let Q := fun (sb : Fin d × Bool) y =>
    ∃ p, P y sb.1 sb.2 p ∧ reaches hd ε x w j p
  have hcov : ∀ y ∈ S, ∃ sb ∈ univ, Q sb y := by
    intro y hy
    obtain ⟨s,b,p,hp,hg⟩ := hc y hy
    exact ⟨(s,b), mem_univ _, p, hp, hg⟩
  refine (sum_le_sum_filter_of_exists S _ Q W hw hcov).trans ?_
  have heq : 2 * (d : ℝ) * K * shLoopVec hd ε x w j.val =
      ∑ _sb : Fin d × Bool, K * shLoopVec hd ε x w j.val := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  rw [heq]
  refine sum_le_sum fun sb _ => ?_
  exact cap_sum hd ε x w j _ W hw (fun y => P y sb.1 sb.2) (fun y hy => (mem_filter.mp hy).2)
    hK (fun p U hU ht => hp sb.1 sb.2 p U (hU.trans (filter_subset _ _)) ht)

/-- Keep one marker at each issuing vertex. The bound is the sum of
the two marker square masses and the square mass of the loop test. -/
theorem marker_loop (T : Fin x.t → ℝ) (B : Fin (x.t+1) → ℝ) :
    (∑ j : Fin x.t, (T j + B j.castSucc) * shLoopVec hd ε x w j.val) ≤
      (∑ j, T j ^ 2) + (∑ j, B j ^ 2) +
      (∑ j : Fin (x.t+1), shLoopVec hd ε x w j.val ^ 2) := by
  have hcast (F : Fin (x.t+1) → ℝ) :
      (∑ j : Fin x.t, F j.castSucc ^ 2) ≤ ∑ j, F j ^ 2 := by
    rw [Fin.sum_univ_castSucc (fun i => F i ^ 2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (hcast B))
    (hcast fun j => shLoopVec hd ε x w j.val))
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  dsimp only [Fin.val_castSucc]
  nlinarith only [sq_nonneg (T j - shLoopVec hd ε x w j.val),
    sq_nonneg (B j.castSucc - shLoopVec hd ε x w j.val), sq_nonneg (T j), sq_nonneg (B j.castSucc)]

def errSeries (d : ℕ) (C B L G : ℝ) :=
  2 * (d : ℝ) * C * (2 * B ^ 2) * (1 - L)⁻¹ * (1 - G)⁻¹ *
    (1 - Real.exp (-(cAlt d / 4)))⁻¹

theorem err_total (S : Finset X) (W : X → ℝ) (hw : ∀ y, 0 ≤ W y)
    (j₀ k₀ l₀ g₀ a₀ : X → ℕ)
    (hj : ∀ y ∈ S, j₀ y < x.t) (hk : ∀ y ∈ S, 2 ≤ k₀ y)
    (P : X → Fin d → Bool → List x.V → Prop)
    (hc : ∀ y ∈ S, ∀ j : Fin x.t, j₀ y = j.val →
      ∃ s b p, P y s b p ∧ reaches hd ε x w j p)
    (T : Fin x.t → ℝ) (hT : ∀ j, 0 ≤ T j)
    {C ρ B L G : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hb : ρ * B ≤ 1 / 2) (hl : L < 1) (hg : G < 1)
    (hslice : ∀ (j : Fin x.t) (k l g a : ℕ) (s : Fin d) (b : Bool) (p : List x.V),
      2 ≤ k → ∀ U ⊆ S, U.Nonempty →
      (∀ y ∈ U, j₀ y = j.val ∧ k₀ y = k ∧ l₀ y = l ∧ g₀ y = g ∧ a₀ y = a ∧ P y s b p) →
      (∑ y ∈ U, W y) ≤ C * (ρ * B)^k * L^l * G^g * T j *
        armFactor d (p.length - 1) * Real.exp (-(cAlt d / 4 * a))) :
    ∑ y ∈ S, W y ≤ errSeries d C B L G * ρ^2 *
      ∑ j : Fin x.t, T j * shLoopVec hd ε x w j.val := by
  classical
  let Kmax := S.sup k₀ + 1
  let Lmax := S.sup l₀ + 1
  let Gmax := S.sup g₀ + 1
  let Amax := S.sup a₀ + 1
  let F := fun (j : Fin x.t) (_ : ℕ) => T j * shLoopVec hd ε x w j.val
  let Z := ∑ j, F j 0
  have hZ : 0 ≤ Z := sum_nonneg fun j _ =>
    mul_nonneg (hT j) (shLoopVec_nonneg hd ε x w j.val)
  have hq : 0 < cAlt d / 4 := div_pos (cAlt_pos hd) (by norm_num)
  have hs := shFiveSeries Kmax Lmax Gmax Amax (2 * (d : ℝ) * C)
    (ρ * B) L G (cAlt d / 4) 1 Z F (by positivity) (mul_nonneg hρ hB) hL hG hZ
    (fun n => by rw [one_pow, one_mul])
    (sum_ge2_pow_le (mul_nonneg hρ hB) hb Kmax)
    (sum_geom_le_inv hL hl Lmax)
    (show ∑ n ∈ range Gmax, (G*1)^n ≤ (1-G)⁻¹ by
      rw [mul_one]; exact sum_geom_le_inv hG hg Gmax)
    (sum_geom_le_inv (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq)) Amax)
    zero_le_one
  have hf := sum_le_five_fiber_4a (n1 := x.t) S Kmax Lmax Gmax Amax j₀ k₀ l₀ g₀ a₀
    W hw hj (fun _ hy => Nat.lt_succ_of_le (Finset.le_sup (f := k₀) hy))
    (fun _ hy => Nat.lt_succ_of_le (Finset.le_sup (f := l₀) hy))
    (fun _ hy => Nat.lt_succ_of_le (Finset.le_sup (f := g₀) hy))
    (fun _ hy => Nat.lt_succ_of_le (Finset.le_sup (f := a₀) hy))
  refine (hf.trans (le_trans ?_ hs)).trans_eq ?_
  · refine sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ =>
      sum_le_sum fun g _ => sum_le_sum fun a _ => ?_
    let V := S.filter (fun y => j₀ y = j.val ∧ k₀ y = k ∧ l₀ y = l ∧ g₀ y = g ∧ a₀ y = a)
    have hV : V ⊆ S := filter_subset _ _
    by_cases hk' : 2 ≤ k
    · rw [if_pos hk']
      let D := C * (ρ * B)^k * L^l * G^g * T j * Real.exp (-(cAlt d / 4 * a))
      have hD : 0 ≤ D := by have := hT j; unfold D; positivity
      refine (slot_sum hd ε x w j V W hw P (fun y hy =>
        hc y (hV hy) j (mem_filter.mp hy).2.1) hD ?_).trans_eq ?_
      · intro s b p U hU hu
        by_cases hn : U.Nonempty
        · refine (hslice j k l g a s b p hk' U (hU.trans hV) hn ?_).trans_eq ?_
          · intro y hy
            obtain ⟨_,hj,hk,hl,hg,ha⟩ := mem_filter.mp (hU hy)
            exact ⟨hj,hk,hl,hg,ha,hu y hy⟩
          · unfold D
            ring
        · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
          unfold armFactor
          positivity
      · unfold D F
        ring
    · rw [if_neg hk']
      exact le_of_eq (sum_eq_zero fun y hy =>
        (hk' ((mem_filter.mp hy).2.2.1 ▸ hk y (mem_filter.mp hy).1)).elim)
  · unfold errSeries Z F
    ring

end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
