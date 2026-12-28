import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_P25_alt_agy_RowsBefore

/-!
# Pointwise size of the binary U4 link

We use the unshortened slot at the smallest stretch gap and empty
original spin. The redraw affects the threshold crossing, and is
kept separate. Whenever exactly one of the two U4 cutoffs has fired,
the link is the difference of consecutive root occupancies, up to sign.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P2cx.Binary
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj Probe2Layout
set_option maxHeartbeats 550000
set_option maxRecDepth 3000
set_option autoImplicit false

def root (j : ℕ) : ℝ := Bridge.val (PTree.full j : PTree 1) (fun _ => 0)

lemma root_mem (j : ℕ) : 0 ≤ root j ∧ root j ≤ 1 :=
  Bridge.val_mem (n := 1) (by decide) _ _ (fun _ => ⟨le_rfl, zero_le_one⟩)

lemma root_succ (j : ℕ) :
    root (j+1) = 4 * (1 - root j)^2 / (1 + 4 * (1 - root j)^2) := by
  unfold root
  rw [PTree.full, Bridge.val, SCAng.fwdV]
  norm_num [prod_const, lamc]

def err (j : ℕ) : ℝ := 1 - 2 * root j

lemma err_succ (j : ℕ) :
    err (j+1) = -err j * (2 + err j) / (1 + (1 + err j)^2) := by
  unfold err
  rw [root_succ]
  field_simp
  ring

/-- Multiplicative form of the one-step estimate at the neutral fixed point. -/
lemma step (j : ℕ) :
    |err j| ≤ (1 + |err j|) * |err (j+1)| ∧ err j * err (j+1) ≤ 0 := by
  have h : -1 ≤ err j := by
    unfold err
    linarith [(root_mem j).2]
  have hp : 0 ≤ 2 + err j := by linarith
  have hD : 0 < 1 + (1 + err j)^2 := by positivity
  rw [err_succ]
  constructor
  · rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hp, abs_of_pos hD,
      ← mul_div_assoc, le_div_iff₀ hD, mul_left_comm (1 + |err j|)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases le_total 0 (err j) with h₁ | h₁
    · rw [abs_of_nonneg h₁]
      nlinarith
    · rw [abs_of_nonpos h₁]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h₁ (show 0 ≤ 1 + err j by linarith)]
  · rw [← mul_div_assoc, ← mul_assoc, mul_neg, ← sq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hp) hD.le

lemma err_lower (j : ℕ) : 1 ≤ (j + 1 : ℝ) * |err j| := by
  induction j with
  | zero => norm_num [err, root, PTree.full, Bridge.val]
  | succ j ih =>
    have h₂ := mul_le_mul_of_nonneg_right
      (show 1 + |err j| ≤ ((j:ℝ) + 2) * |err j| by linarith) (abs_nonneg (err (j+1)))
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show 0 < |err j| by
      exact pos_of_mul_pos_right (zero_lt_one.trans_le ih) (by positivity))
    nlinarith only [(step j).1.trans h₂]

theorem change_lower (j : ℕ) : 1 ≤ (j + 1 : ℝ) * (2 * |root j - root (j+1)|) := by
  have he : |err j| ≤ |err j - err (j+1)| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    nlinarith [(step j).2, sq_nonneg (err (j+1))]
  rw [show err j - err (j+1) = -2 * (root j - root (j+1)) by unfold err; ring,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  exact (err_lower j).trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- The fixed positive z radius cannot bound these link coefficients. -/
theorem unbounded (τ : ℝ) (hτ : 0 < τ) (C : ℝ) (hC : 0 < C) (N : ℕ) :
    ∃ j ≥ N, C < Real.exp τ ^ (j+1) * |root j - root (j+1)| := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (Real.one_lt_exp_iff.mpr hτ)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (hlim.eventually (eventually_lt_nhds (show 0 < 1 / (2 * C) by positivity)))
  let j := max M N
  refine ⟨j, le_max_right _ _, ?_⟩
  have hu := hM (j+1) ((le_max_left _ _).trans (Nat.le_succ _))
  simp only [pow_one, Nat.cast_succ] at hu
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hu
  have hp : 0 < |root j - root (j+1)| := by
    by_contra! hn
    exact (show (0:ℝ) < 1 by norm_num).not_ge ((change_lower j).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) hn)))
  nlinarith only [mul_lt_mul_of_pos_right hu hp, mul_le_mul_of_nonneg_left (change_lower j) hC.le]

lemma full_of_mn {r : ℕ} {T : PTree 1} (h : r ≤ T.mn) :
    PTree.cap r T = PTree.full r := by
  induction r generalizing T with
  | zero => rw [PTree.cap_zero, PTree.full]
  | succ r ih =>
    cases T with
    | leaf => simp [PTree.mn] at h
    | node c =>
      rw [PTree.cap_node, PTree.full]
      congr 1
      funext i
      exact ih (by have := PTree.mn_node_le c i; omega)

section Slot
variable {m : ℕ} (Q : Quadrature 2 m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan (by decide : 2 ≤ 2) Q ε h)

lemma min_gap :
    la (L₀).block.Lblk (lamK (L₀).block.omegaK4 ((L₀).block.g + 1) (L₀).block.Bbuf) = 0 := by
  have hl : 8 ≤ (L₀).block.Lblk := le_max_left _ _
  have hω : 0 ≤ (L₀).block.omegaK4 :=
    (ConcreteCA1.L.omegaT_pos (by decide : 2 ≤ 2) (D0.early_pos _ h)).le
  have hg : ((L₀).block.g + 1) ≤ 4 * (L₀).block.Bbuf + 7 := by
    change max 6 (4 * (L₀).block.Bbuf + 5) + 1 ≤ _
    omega
  have hgr : ((((L₀).block.g + 1) : ℕ) : ℝ) ≤ 4 * (L₀).block.Bbuf + 7 := by exact_mod_cast hg
  have hlr : (8:ℝ) ≤ (L₀).block.Lblk := by exact_mod_cast hl
  unfold la lamK
  refine mul_eq_zero.mpr (Or.inr (Nat.floor_eq_zero.mpr ?_))
  rw [div_lt_one (by linarith : (0:ℝ) < (L₀).block.Lblk)]
  nlinarith only [hgr, hlr, mul_nonneg hω (Nat.cast_nonneg (α := ℝ) (((L₀).block.g + 1) : ℕ))]

lemma vacant_z4U (L b B : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin 2) (j : ℕ)
    (hA : la L (lamK ω g B) = 0) :
    SCShort.z4UOrig L b B ω g (PTree.full j : PTree 1) J (fun _ => false) false
      (fun _ => false) = (root j : ℂ) := by
  have hc : SC.Phi.K4.k4case2 L b B ω g (PTree.full j : PTree 1)
      J (fun _ => False) = .a := by
    exact Classical.byContradiction fun hn => SC.Phi.K4.k4case2_pos hn hA
  rw [SCShort.z4UOrig, k4U, hc, CompT11.promAt_false_t11]
  simp [yT, parS, sp, bv, tv, Bridge.occ, root]

end Slot
end CritFPTAS.CA1V2J.P16.P16K.P2cx.Binary
