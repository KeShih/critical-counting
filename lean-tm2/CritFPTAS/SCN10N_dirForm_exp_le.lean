import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `dirForm_exp_le`

Proves the frozen node `SCN10Nodes.dirForm_exp_le` (`proof/lineartrain.md` (165)).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Average

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma dirForm_exp_le_flipSet_invol (J : Finset V) (z : V) :
    flipSet (flipSet J z) z = J := by
  unfold flipSet
  by_cases hz : z ∈ J
  · rw [if_pos hz, if_neg (by simp), insert_erase hz]
  · rw [if_neg hz, if_pos (mem_insert_self z J), erase_insert hz]

private lemma dirForm_exp_le_pow_card {lam : ℝ} (hl : 0 < lam) (J : Finset V) (z : V) :
    lam ^ J.card ≤ max lam lam⁻¹ * lam ^ (flipSet J z).card := by
  unfold flipSet
  by_cases hz : z ∈ J
  · rw [if_pos hz]
    have hcard : (J.erase z).card + 1 = J.card := card_erase_add_one hz
    rw [← hcard, pow_succ']
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hl.le _)
  · rw [if_neg hz]
    have hcard : (insert z J).card = J.card + 1 := card_insert_of_notMem hz
    rw [hcard, pow_succ']
    calc lam ^ J.card
        = lam⁻¹ * (lam * lam ^ J.card) := by
          rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
      _ ≤ max lam lam⁻¹ * (lam * lam ^ J.card) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hl.le (pow_nonneg hl.le _))

private lemma dirForm_exp_le_exp_sub_sq {a b : ℝ} (hba : b ≤ a) :
    (Real.exp a - Real.exp b) ^ 2 ≤ (a - b) ^ 2 * Real.exp (2 * a) := by
  have h1 : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
    have hab : a + (b - a) = b := by ring
    rw [mul_sub, mul_one, ← Real.exp_add, hab]
  have h2 : 0 ≤ 1 - Real.exp (b - a) := by
    have : Real.exp (b - a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h3 : 1 - Real.exp (b - a) ≤ a - b := by
    have := Real.add_one_le_exp (b - a)
    linarith
  have hsq : (1 - Real.exp (b - a)) ^ 2 ≤ (a - b) ^ 2 := by nlinarith
  have hexp2 : Real.exp a ^ 2 = Real.exp (2 * a) := by
    rw [sq, ← Real.exp_add, ← two_mul]
  calc (Real.exp a - Real.exp b) ^ 2
      = (Real.exp a * (1 - Real.exp (b - a))) ^ 2 := by rw [h1]
    _ = (1 - Real.exp (b - a)) ^ 2 * Real.exp (2 * a) := by rw [mul_pow, hexp2]; ring
    _ ≤ (a - b) ^ 2 * Real.exp (2 * a) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

/-- `proof/lineartrain.md` (165): orient flips from larger to smaller exponential for `e^{sF/2}`. -/
theorem dirForm_exp_le_proof {lam : ℝ} (hl : 0 < lam) (S : Finset V) (F : Finset V → ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    dirForm G (fun _ => lam) S (fun J => Real.exp (s * F J / 2)) ≤
      (1 + max lam lam⁻¹) * (s ^ 2 / 4) *
        hcE G (fun _ => lam) S (fun J => Real.exp (s * F J) * gradPlus G S F J) := by
  let f : Finset V → ℝ := fun J => Real.exp (s * F J / 2)
  let g : Finset V → Finset V → ℝ := fun K L => Real.exp (s * F K) * (max (F K - F L) 0) ^ 2
  have hg_nonneg : ∀ K L, 0 ≤ g K L := fun K L => by positivity
  have hmax_nonneg : 0 ≤ max lam lam⁻¹ := le_trans hl.le (le_max_left _ _)
  have hpt : ∀ (J : Finset V) (z : V),
      lam ^ J.card * (f J - f (flipSet J z)) ^ 2 ≤
        (s ^ 2 / 4) * (lam ^ J.card * g J (flipSet J z) +
          max lam lam⁻¹ * (lam ^ (flipSet J z).card * g (flipSet J z) J)) := by
    intro J z
    set J' := flipSet J z
    rcases le_total (F J') (F J) with hle | hle
    · have hba : s * F J' / 2 ≤ s * F J / 2 := by nlinarith
      have hexp := dirForm_exp_le_exp_sub_sq hba
      have h2a : 2 * (s * F J / 2) = s * F J := by ring
      have hmax : max (F J - F J') 0 = F J - F J' := max_eq_left (sub_nonneg.mpr hle)
      have hterm : (f J - f J') ^ 2 ≤ (s ^ 2 / 4) * g J J' := by
        calc (f J - f J') ^ 2
            ≤ (s * F J / 2 - s * F J' / 2) ^ 2 * Real.exp (2 * (s * F J / 2)) := hexp
          _ = (s ^ 2 / 4) * (Real.exp (s * F J) * (F J - F J') ^ 2) := by rw [h2a]; ring
          _ = (s ^ 2 / 4) * g J J' := by simp only [g, hmax]
      have hmul : lam ^ J.card * (f J - f J') ^ 2 ≤
          (s ^ 2 / 4) * (lam ^ J.card * g J J') := by
        calc lam ^ J.card * (f J - f J') ^ 2
            ≤ lam ^ J.card * ((s ^ 2 / 4) * g J J') :=
              mul_le_mul_of_nonneg_left hterm (pow_nonneg hl.le _)
          _ = (s ^ 2 / 4) * (lam ^ J.card * g J J') := by ring
      have hextra : 0 ≤ (s ^ 2 / 4) * (max lam lam⁻¹ * (lam ^ J'.card * g J' J)) :=
        mul_nonneg (by positivity) (mul_nonneg hmax_nonneg (mul_nonneg (pow_nonneg hl.le _) (hg_nonneg _ _)))
      linarith
    · have hba : s * F J / 2 ≤ s * F J' / 2 := by nlinarith
      have hexp := dirForm_exp_le_exp_sub_sq hba
      have h2a : 2 * (s * F J' / 2) = s * F J' := by ring
      have hmax : max (F J' - F J) 0 = F J' - F J := max_eq_left (sub_nonneg.mpr hle)
      have hterm : (f J - f J') ^ 2 ≤ (s ^ 2 / 4) * g J' J := by
        calc (f J - f J') ^ 2
            = (f J' - f J) ^ 2 := by ring
          _ ≤ (s * F J' / 2 - s * F J / 2) ^ 2 * Real.exp (2 * (s * F J' / 2)) := hexp
          _ = (s ^ 2 / 4) * (Real.exp (s * F J') * (F J' - F J) ^ 2) := by rw [h2a]; ring
          _ = (s ^ 2 / 4) * g J' J := by simp only [g, hmax]
      have hwt : lam ^ J.card ≤ max lam lam⁻¹ * lam ^ J'.card :=
        dirForm_exp_le_pow_card hl J z
      have hmul : lam ^ J.card * (f J - f J') ^ 2 ≤
          (s ^ 2 / 4) * (max lam lam⁻¹ * (lam ^ J'.card * g J' J)) := by
        calc lam ^ J.card * (f J - f J') ^ 2
            ≤ lam ^ J.card * ((s ^ 2 / 4) * g J' J) :=
              mul_le_mul_of_nonneg_left hterm (pow_nonneg hl.le _)
          _ ≤ (max lam lam⁻¹ * lam ^ J'.card) * ((s ^ 2 / 4) * g J' J) :=
              mul_le_mul_of_nonneg_right hwt (mul_nonneg (by positivity) (hg_nonneg _ _))
          _ = (s ^ 2 / 4) * (max lam lam⁻¹ * (lam ^ J'.card * g J' J)) := by ring
      have hextra : 0 ≤ (s ^ 2 / 4) * (lam ^ J.card * g J J') :=
        mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hl.le _) (hg_nonneg _ _))
      linarith
  have hsite : ∀ z ∈ S,
      ∑ J ∈ indepSets G S, lam ^ J.card * flipSq G S f J z ≤
        (1 + max lam lam⁻¹) * (s ^ 2 / 4) *
          ∑ J ∈ indepSets G S, lam ^ J.card *
            (Real.exp (s * F J) *
              if flipSet J z ∈ indepSets G S then (max (F J - F (flipSet J z)) 0) ^ 2 else 0) := by
    intro z _
    let Iz := (indepSets G S).filter (fun J => flipSet J z ∈ indepSets G S)
    have hL :
        ∑ J ∈ indepSets G S, lam ^ J.card * flipSq G S f J z =
          ∑ J ∈ Iz, lam ^ J.card * (f J - f (flipSet J z)) ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun J _ => ?_
      unfold flipSq
      split_ifs <;> ring
    have hR :
        ∑ J ∈ indepSets G S, lam ^ J.card *
            (Real.exp (s * F J) *
              if flipSet J z ∈ indepSets G S then (max (F J - F (flipSet J z)) 0) ^ 2 else 0) =
          ∑ J ∈ Iz, lam ^ J.card * g J (flipSet J z) := by
      rw [sum_filter]
      refine sum_congr rfl fun J _ => ?_
      dsimp only [g]
      split_ifs <;> ring
    have hinv :
        ∑ J ∈ Iz, lam ^ (flipSet J z).card * g (flipSet J z) J =
          ∑ J ∈ Iz, lam ^ J.card * g J (flipSet J z) := by
      refine sum_bij (fun J _ => flipSet J z) ?_ ?_ ?_ ?_
      · intro J hJ
        simp only [Iz, mem_filter] at hJ ⊢
        exact ⟨hJ.2, by rw [dirForm_exp_le_flipSet_invol]; exact hJ.1⟩
      · intro J₁ _ J₂ _ h
        have := congrArg (fun K => flipSet K z) h
        simpa [dirForm_exp_le_flipSet_invol] using this
      · intro K hK
        refine ⟨flipSet K z, ?_, dirForm_exp_le_flipSet_invol K z⟩
        simp only [Iz, mem_filter] at hK ⊢
        exact ⟨hK.2, by rw [dirForm_exp_le_flipSet_invol]; exact hK.1⟩
      · intro J _
        rw [dirForm_exp_le_flipSet_invol]
    rw [hL, hR]
    calc ∑ J ∈ Iz, lam ^ J.card * (f J - f (flipSet J z)) ^ 2
        ≤ ∑ J ∈ Iz, (s ^ 2 / 4) * (lam ^ J.card * g J (flipSet J z) +
            max lam lam⁻¹ * (lam ^ (flipSet J z).card * g (flipSet J z) J)) :=
          sum_le_sum fun J _ => hpt J z
      _ = (s ^ 2 / 4) * ((∑ J ∈ Iz, lam ^ J.card * g J (flipSet J z)) +
            max lam lam⁻¹ * ∑ J ∈ Iz, lam ^ (flipSet J z).card * g (flipSet J z) J) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ = (s ^ 2 / 4) * ((∑ J ∈ Iz, lam ^ J.card * g J (flipSet J z)) +
            max lam lam⁻¹ * ∑ J ∈ Iz, lam ^ J.card * g J (flipSet J z)) := by
          rw [hinv]
      _ = (1 + max lam lam⁻¹) * (s ^ 2 / 4) * ∑ J ∈ Iz, lam ^ J.card * g J (flipSet J z) := by
          ring
  have hnum :
      ∑ J ∈ indepSets G S, (∏ _ ∈ J, lam) * dirTerm G S f J ≤
        (1 + max lam lam⁻¹) * (s ^ 2 / 4) *
          ∑ J ∈ indepSets G S, (∏ _ ∈ J, lam) * (Real.exp (s * F J) * gradPlus G S F J) := by
    have hLnum :
        ∑ J ∈ indepSets G S, (∏ _ ∈ J, lam) * dirTerm G S f J =
          ∑ z ∈ S, ∑ J ∈ indepSets G S, lam ^ J.card * flipSq G S f J z := by
      calc ∑ J ∈ indepSets G S, (∏ _ ∈ J, lam) * dirTerm G S f J
          = ∑ J ∈ indepSets G S, ∑ z ∈ S, lam ^ J.card * flipSq G S f J z := by
            refine sum_congr rfl fun J _ => ?_
            unfold dirTerm
            rw [prod_const, mul_sum]
        _ = ∑ z ∈ S, ∑ J ∈ indepSets G S, lam ^ J.card * flipSq G S f J z := sum_comm
    have hRnum :
        ∑ J ∈ indepSets G S, (∏ _ ∈ J, lam) * (Real.exp (s * F J) * gradPlus G S F J) =
          ∑ z ∈ S, ∑ J ∈ indepSets G S, lam ^ J.card *
            (Real.exp (s * F J) *
              if flipSet J z ∈ indepSets G S then (max (F J - F (flipSet J z)) 0) ^ 2 else 0) := by
      calc ∑ J ∈ indepSets G S, (∏ _ ∈ J, lam) * (Real.exp (s * F J) * gradPlus G S F J)
          = ∑ J ∈ indepSets G S, ∑ z ∈ S, lam ^ J.card *
              (Real.exp (s * F J) *
                if flipSet J z ∈ indepSets G S then (max (F J - F (flipSet J z)) 0) ^ 2 else 0) := by
            refine sum_congr rfl fun J _ => ?_
            unfold gradPlus
            rw [prod_const, mul_sum, mul_sum]
        _ = ∑ z ∈ S, ∑ J ∈ indepSets G S, lam ^ J.card *
              (Real.exp (s * F J) *
                if flipSet J z ∈ indepSets G S then (max (F J - F (flipSet J z)) 0) ^ 2 else 0) :=
            sum_comm
    rw [hLnum, hRnum, mul_sum]
    exact sum_le_sum hsite
  have hZ : 0 < Zw G (fun _ => lam) S := Zw_pos (fun _ => hl.le) S
  change hcE G (fun _ => lam) S (dirTerm G S f) ≤ _
  unfold hcE
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hnum hZ.le

end Average

end CritFPTAS.SCN10
