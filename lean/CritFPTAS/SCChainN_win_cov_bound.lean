import CritFPTAS.SCChainDefs

/-!
# SC-CHAIN node `win_cov_bound` (`proof/chain.md:75`), proved sorry-free

Window covariance error `|E[(1 - B_j)(1 - B_k)] - (1 - s^R)| ≤ |j - k| / (R + 1)`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

private lemma bernBitLaw_ind {N : ℕ} (s : ℝ) (S : Finset (Fin N)) :
    ∑ b : Fin N → Bool, bernBitLaw s b * (if ∀ q ∈ S, b q = true then (1 : ℝ) else 0) =
      s ^ S.card := by
  classical
  have hterm : ∀ b : Fin N → Bool,
      bernBitLaw s b * (if ∀ q ∈ S, b q = true then (1 : ℝ) else 0) =
        ∏ q : Fin N, (if b q then s else if q ∈ S then 0 else 1 - s) := by
    intro b
    unfold bernBitLaw
    by_cases hS : ∀ q ∈ S, b q = true
    · rw [if_pos hS, mul_one]
      refine prod_congr rfl fun q _ => ?_
      by_cases hbq : b q = true
      · simp [hbq]
      · have hqS : q ∉ S := fun h => hbq (hS q h)
        simp [hbq, hqS]
    · rw [if_neg hS, mul_zero]
      push Not at hS
      obtain ⟨q, hqS, hbq⟩ := hS
      have hbf : b q = false := by cases h : b q <;> simp_all
      symm
      exact prod_eq_zero (mem_univ q) (by simp [hbf, hqS])
  simp_rw [hterm]
  have hps : (∑ b : Fin N → Bool, ∏ q : Fin N, if b q then s else if q ∈ S then 0 else 1 - s) =
      ∏ q : Fin N, ∑ x : Bool, if x then s else if q ∈ S then 0 else 1 - s :=
    (Fintype.prod_sum (fun (q : Fin N) (x : Bool) =>
      if x then s else if q ∈ S then 0 else 1 - s)).symm
  rw [hps]
  have hfac : ∀ q : Fin N,
      (∑ x : Bool, if x then s else if q ∈ S then 0 else 1 - s) = if q ∈ S then s else 1 := by
    intro q
    rw [Fintype.sum_bool]
    simp only [if_true, if_false, Bool.false_eq_true]
    split_ifs <;> ring
  rw [prod_congr rfl fun q _ => hfac q]
  simp

private lemma winB_eq_ind {t R : ℕ} (b : Fin (t + R) → Bool) {j : ℕ} (hj : j < t) :
    winB R (boolSeq b) j =
      if ∀ q ∈ (range R).attach.image (fun p => (⟨j + p.1, by
        have := mem_range.1 p.2; omega⟩ : Fin (t + R))), b q = true then 1 else 0 := by
  classical
  unfold winB
  by_cases h : ∀ q : ℕ, (hq : q < R) → b ⟨j + q, by omega⟩ = true
  · have h1 : ∀ q ∈ (range R).attach.image (fun p => (⟨j + p.1, by
        have := mem_range.1 p.2; omega⟩ : Fin (t + R))), b q = true := by
      intro q hq
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := mem_image.1 hq
      exact h p (mem_range.1 hp)
    rw [if_pos h1]
    refine prod_eq_one fun q hq => ?_
    have hqR : q < R := mem_range.1 hq
    simp [boolSeq, show j + q < t + R by omega, h q hqR]
  · have h1 : ¬ ∀ q ∈ (range R).attach.image (fun p => (⟨j + p.1, by
        have := mem_range.1 p.2; omega⟩ : Fin (t + R))), b q = true := by
      intro hall
      apply h
      intro q hq
      exact hall ⟨j + q, by omega⟩ (mem_image.2 ⟨⟨q, mem_range.2 hq⟩, mem_attach _ _, rfl⟩)
    rw [if_neg h1]
    push Not at h
    obtain ⟨q, hqR, hbq⟩ := h
    have hbf : b ⟨j + q, by omega⟩ = false := by cases hx : b ⟨j + q, by omega⟩ <;> simp_all
    exact prod_eq_zero (mem_range.2 hqR) (by simp [boolSeq, show j + q < t + R by omega, hbf])

private lemma winSet_card {t R j : ℕ} (hj : j < t) :
    ((range R).attach.image (fun p => (⟨j + p.1, by
      have := mem_range.1 p.2; omega⟩ : Fin (t + R)))).card = R := by
  rw [card_image_of_injective]
  · simp
  · intro p₁ p₂ h
    have hval : j + p₁.1 = j + p₂.1 := congrArg Fin.val h
    exact Subtype.ext (by omega)

private lemma winSet_union_card_le {t R j k : ℕ} (hj : j < t) (hk : k < t) (hjk : j ≤ k) :
    let Sj := (range R).attach.image (fun p => (⟨j + p.1, by
      have := mem_range.1 p.2; omega⟩ : Fin (t + R)))
    let Sk := (range R).attach.image (fun p => (⟨k + p.1, by
      have := mem_range.1 p.2; omega⟩ : Fin (t + R)))
    (Sj ∪ Sk).card = R + min (k - j) R := by
  intro Sj Sk
  have hcard : (Sj ∪ Sk).card = Sj.card + (Sk \ Sj).card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
  rw [hcard, winSet_card hj]
  congr 1
  have hsdiff : Sk \ Sj = (Ico (R - min (k - j) R) R).attach.image
      (fun p => (⟨k + p.1, by have := (mem_Ico.1 p.2).2; omega⟩ : Fin (t + R))) := by
    ext x
    simp only [mem_sdiff, mem_image, mem_attach, true_and, Subtype.exists, mem_range, mem_Ico,
      Sj, Sk]
    constructor
    · rintro ⟨⟨q, hqR, rfl⟩, hnot⟩
      refine ⟨q, ⟨?_, hqR⟩, rfl⟩
      by_contra hlt
      push Not at hlt
      apply hnot
      refine ⟨k - j + q, ?_, ?_⟩
      · have : k - j < R := by omega
        omega
      · ext; dsimp; omega
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨⟨q, hq2, rfl⟩, ?_⟩
      rintro ⟨p, hpR, hpeq⟩
      have hval : j + p = k + q := congrArg Fin.val hpeq
      omega
  rw [hsdiff, card_image_of_injective]
  · rw [card_attach, Nat.card_Ico]; omega
  · intro p₁ p₂ h
    have hval : k + p₁.1 = k + p₂.1 := congrArg Fin.val h
    exact Subtype.ext (by omega)

private lemma one_sub_pow_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ r : ℕ, 1 - s ^ r ≤ (r : ℝ) * (1 - s)
  | 0 => by simp
  | r + 1 => by
    have ih := one_sub_pow_le hs0 hs1 r
    have hsr : s ^ r ≤ 1 := pow_le_one₀ hs0 hs1
    push_cast
    nlinarith [pow_succ s r]

private lemma mul_pow_one_sub_le (R : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((R : ℝ) + 1) * s ^ R * (1 - s) ≤ 1 := by
  have hbin : (1 : ℝ) = ∑ i ∈ range (R + 2), s ^ i * (1 - s) ^ (R + 1 - i) *
      ((R + 1).choose i : ℝ) := by
    have h := add_pow s (1 - s) (R + 1)
    rw [add_sub_cancel, one_pow] at h
    exact h
  have hle : s ^ R * (1 - s) ^ (R + 1 - R) * ((R + 1).choose R : ℝ) ≤
      ∑ i ∈ range (R + 2), s ^ i * (1 - s) ^ (R + 1 - i) * ((R + 1).choose i : ℝ) :=
    single_le_sum (f := fun i => s ^ i * (1 - s) ^ (R + 1 - i) * ((R + 1).choose i : ℝ))
      (fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hs0 _)
        (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _))
      (mem_range.2 (by omega : R < R + 2))
  rw [← hbin, show R + 1 - R = 1 by omega, pow_one, Nat.choose_succ_self_right] at hle
  push_cast at hle
  linarith

/-- Node 11 (`proof/chain.md:75`): window covariance error `|E[(1 - B_j)(1 - B_k)] - (1 - s^R)| ≤ |j - k| / (R + 1)`. -/
theorem win_cov_bound_proof : WinCovBoundStmt := by
  intro t R hR s hs0 hs1 j k hj hk
  set Sj := (range R).attach.image (fun p => (⟨j + p.1, by
    have := mem_range.1 p.2; omega⟩ : Fin (t + R)))
  set Sk := (range R).attach.image (fun p => (⟨k + p.1, by
    have := mem_range.1 p.2; omega⟩ : Fin (t + R)))
  have hexp : ∀ b : Fin (t + R) → Bool,
      winC R b j * winC R b k =
        1 - (if ∀ q ∈ Sj, b q = true then (1 : ℝ) else 0) -
          (if ∀ q ∈ Sk, b q = true then (1 : ℝ) else 0) +
          (if ∀ q ∈ Sj ∪ Sk, b q = true then (1 : ℝ) else 0) := by
    intro b
    unfold winC
    rw [winB_eq_ind b hj, winB_eq_ind b hk]
    by_cases h1 : ∀ q ∈ Sj, b q = true <;> by_cases h2 : ∀ q ∈ Sk, b q = true
    · have h12 : ∀ q ∈ Sj ∪ Sk, b q = true := fun q hq =>
        (mem_union.1 hq).elim (h1 q) (h2 q)
      rw [if_pos h1, if_pos h2, if_pos h12]; ring
    · have h12 : ¬ ∀ q ∈ Sj ∪ Sk, b q = true := fun h => h2 fun q hq => h q (mem_union_right _ hq)
      rw [if_pos h1, if_neg h2, if_neg h12]; ring
    · have h12 : ¬ ∀ q ∈ Sj ∪ Sk, b q = true := fun h => h1 fun q hq => h q (mem_union_left _ hq)
      rw [if_neg h1, if_pos h2, if_neg h12]; ring
    · have h12 : ¬ ∀ q ∈ Sj ∪ Sk, b q = true := fun h => h1 fun q hq => h q (mem_union_left _ hq)
      rw [if_neg h1, if_neg h2, if_neg h12]; ring
  have hsum : ∑ b : Fin (t + R) → Bool, bernBitLaw s b * (winC R b j * winC R b k) =
      1 - s ^ R - s ^ R + s ^ (Sj ∪ Sk).card := by
    simp_rw [hexp, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
    have h1 : ∑ b : Fin (t + R) → Bool, bernBitLaw s b = 1 := by
      simpa using bernBitLaw_ind s (∅ : Finset (Fin (t + R)))
    rw [h1, bernBitLaw_ind s Sj, bernBitLaw_ind s Sk, bernBitLaw_ind s (Sj ∪ Sk),
      winSet_card hj, winSet_card hk]
  have hunion : (Sj ∪ Sk).card = R + min (idxDist j k) R := by
    rcases le_total j k with hjk | hkj
    · have hd : idxDist j k = k - j := by unfold idxDist; omega
      rw [hd]
      exact winSet_union_card_le hj hk hjk
    · have hd : idxDist j k = j - k := by unfold idxDist; omega
      rw [hd, union_comm]
      exact winSet_union_card_le hk hj hkj
  rw [hsum, hunion, pow_add]
  have hdiff : 1 - s ^ R - s ^ R + s ^ R * s ^ min (idxDist j k) R - (1 - s ^ R) =
      -(s ^ R * (1 - s ^ min (idxDist j k) R)) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg hs0 _)
    (by linarith [pow_le_one₀ hs0 hs1 (n := min (idxDist j k) R)]))]
  have h1 := one_sub_pow_le hs0 hs1 (min (idxDist j k) R)
  have h2 := mul_pow_one_sub_le R hs0 hs1
  have hmin : ((min (idxDist j k) R : ℕ) : ℝ) ≤ (idxDist j k : ℝ) := by
    exact_mod_cast min_le_left (idxDist j k) R
  have hRpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hRpos]
  calc s ^ R * (1 - s ^ min (idxDist j k) R) * ((R : ℝ) + 1)
      ≤ s ^ R * ((min (idxDist j k) R : ℕ) * (1 - s)) * ((R : ℝ) + 1) := by
        gcongr
    _ = ((min (idxDist j k) R : ℕ) : ℝ) * (((R : ℝ) + 1) * s ^ R * (1 - s)) := by ring
    _ ≤ (idxDist j k : ℝ) * 1 := by
        refine mul_le_mul hmin h2 (mul_nonneg (mul_nonneg hRpos.le (pow_nonneg hs0 _))
          (by linarith)) (Nat.cast_nonneg _)
    _ = (idxDist j k : ℝ) := mul_one _

end N
end SCChain
end CritFPTAS
