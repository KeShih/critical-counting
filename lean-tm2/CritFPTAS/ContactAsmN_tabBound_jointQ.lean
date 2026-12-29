import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM node CA-TB `tabBound_jointQ` (proved, assuming CA-B1)

Frozen statement: `ContactAsmNodes.lean` (`P_tabBound_jointQ`, ContactAsmDefsNodes.lean). Copies
`I4.tabBound_joint` (IntegT4KDB.lean:229) with `ballReadQ` (ContactAsmDefs.lean:62) for the ball
read `PublicTable.ballRead`: the resource facts needed for the joint table bound
(`SuppCardLE 1`, `LawBitsLE 0`, `TupleLenLE ((d+2)^r)`) hold for `ballReadQ` exactly as for
`ballRead` (`PublicTableBall.lean:198,201,206,212`), with the tuple-length bound transferred via
CA-B1 (`ballL_sub`) and `DirectedProblem.gsBall_card_le` (PublicTableBall.lean:151) in place of
`Finset.length_toList` + `gsBall_card_le`. (A2) is not needed here (only `tabConst_jointQ`, CA-TC,
uses it), so this node does not touch `CBc`/`RowColBounded`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm.N

open CritFPTAS.I4 CritFPTAS.KEnum

variable {d : ℕ}

section BallQFacts

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The computable ball read has one trial (`ballReadQ.k = 1`, by `rfl` from the definition). -/
@[simp] theorem ballReadQ_k (P : DirectedProblem V d) (r : ℕ) : (ballReadQ P r).k = 1 := rfl

/-- The computable ball read has support size `1` (one point mass per departure, as for
`PublicTable.ballRead`, `PublicTableBall.lean:201`). -/
theorem ballReadQ_SuppCardLE (P : DirectedProblem V d) (r : ℕ) : (ballReadQ P r).SuppCardLE 1 := by
  intro i t p c ℓ
  simp [ballReadQ]

/-- The computable ball read has law entries `0` or `1` (`0` bits), as for `PublicTable.ballRead`
(`PublicTableBall.lean:206`). -/
theorem ballReadQ_LawBitsLE (P : DirectedProblem V d) (r : ℕ) : (ballReadQ P r).LawBitsLE 0 := by
  intro i t p c ℓ T
  simp only [ballReadQ]
  split_ifs <;> simp

/-- The ball list `ballL P r p c` lies in the ball `P.gsBall r c` (CA-B1) and has no duplicates
(`ballL_nodup`, ContactAsmDefsNodes.lean), so its length is the card of its `toFinset`, a subset
of `P.gsBall r c`; bound that by `(d+2)^r` with `gsBall_card_le`. -/
theorem ballL_length_le (hballL_sub : P_ballL_sub (d := d)) (P : DirectedProblem V d) (r : ℕ)
    (p : Option V) (c : V) : (ballL P r p c).length ≤ (d + 2) ^ r := by
  have hsub : (ballL P r p c).toFinset ⊆ P.gsBall r c := fun z hz =>
    hballL_sub P r p c z (List.mem_toFinset.1 hz)
  calc (ballL P r p c).length
      = (ballL P r p c).toFinset.card :=
        (List.toFinset_card_of_nodup (ballL_nodup P r p c)).symm
    _ ≤ (P.gsBall r c).card := Finset.card_le_card hsub
    _ ≤ (d + 2) ^ r := P.gsBall_card_le r c

/-- The computable ball read draws tuples of length at most `(d+2)^r` (CA-B1 transfers the bound
from the ball list to the actual drawn tuple, which is exactly `ballL P r p c`). -/
theorem ballReadQ_TupleLenLE (hballL_sub : P_ballL_sub (d := d)) (P : DirectedProblem V d)
    (r : ℕ) : (ballReadQ P r).TupleLenLE ((d + 2) ^ r) := by
  intro i t p c ℓ T hT
  simp only [ballReadQ, Finset.mem_singleton] at hT
  subst hT
  exact ballL_length_le hballL_sub P r p c

end BallQFacts

section TabB

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **CA-TB.** Assumes CA-B1 (`ballL_sub`) to transfer the tuple-length bound of the computable
ball read; the rest of the argument (same trial-count case split, `tabW_arith`, the `Ns^K' *
qEff^(...)` bound) is verbatim `I4.tabBound_joint` (IntegT4KDB.lean:229–325) with `ballReadQ` in
place of `PublicTable.ballRead` throughout. -/
theorem tabBound_jointQ (hballL_sub : P_ballL_sub (d := d)) : P_tabBound_jointQ (d := d) := by
  intro V _ _ P Rb v₀ ℓ₀ 𝔗U 𝔗K k₀ K Ns mm B hkU hkK hU hK s ℓs
  have hq1 : 1 ≤ qEff d := qEff_pos d
  have hQ1 : 1 ≤ qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ Rb) := Nat.one_le_pow _ _ hq1
  have hBT : B ≤ tabW d K Ns mm B := by unfold tabW; omega
  by_cases h0 : 𝔗U.k + 𝔗K.k = 0
  · refine ⟨𝔗U.k + (𝔗K.k + 1), 1, (d + 2) ^ Rb, B, ⟨le_refl _, ?_, ?_, ?_⟩, ?_⟩
    · have := PublicTable.SuppCardLE_append _ _ (SuppCardLE_of_k_zero (𝔗 := 𝔗U) (by omega) 1)
        (PublicTable.SuppCardLE_append _ _
          (substTab_SuppCardLE (SuppCardLE_of_k_zero (𝔗 := 𝔗K) (by omega) 1) s ℓs)
          (ballReadQ_SuppCardLE P Rb))
      simpa using this
    · have := PublicTable.TupleLenLE_append _ _
        (TupleLenLE_of_k_zero (𝔗 := 𝔗U) (by omega) ((d + 2) ^ Rb))
        (PublicTable.TupleLenLE_append _ _
          (substTab_TupleLenLE (TupleLenLE_of_k_zero (𝔗 := 𝔗K) (by omega) ((d + 2) ^ Rb)) s ℓs)
          (ballReadQ_TupleLenLE hballL_sub P Rb))
      refine fun i t p c ℓ T hT => (this i t p c ℓ T hT).trans ?_
      simp
    · have := PublicTable.LawBitsLE_append _ _ hU.2.2.2
        (PublicTable.LawBitsLE_append _ _ (substTab_LawBitsLE hK.2.2.2 s ℓs)
          (ballReadQ_LawBitsLE P Rb))
      simpa using this
    · refine tabW_arith hQ1 (by omega) ?_
      have hk : 𝔗U.k + (𝔗K.k + 1) = 1 := by omega
      show 1 ^ (𝔗U.k + (𝔗K.k + 1)) * qEff d ^ ((𝔗U.k + (𝔗K.k + 1)) * (d + 2) ^ Rb) + B ≤ _
      rw [hk, one_pow, one_mul, one_mul]
      have : qEff d ^ (d + 2) ^ Rb ≤ qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ Rb) :=
        Nat.pow_le_pow_right hq1 (Nat.le_mul_of_pos_left _ (by omega))
      omega
  · have hk1 : 1 ≤ 𝔗U.k + 𝔗K.k := by omega
    have hK1 : 1 ≤ K := by have := hU.1; have := hK.1; omega
    have hNs1 : 1 ≤ Ns := by
      rcases Nat.eq_zero_or_pos 𝔗U.k with hz | hz
      · exact one_le_of_SuppCardLE hK.2.1 (by omega) v₀ ℓ₀
      · exact one_le_of_SuppCardLE hU.2.1 hz v₀ ℓ₀
    refine ⟨𝔗U.k + (𝔗K.k + 1), Ns, max mm ((d + 2) ^ Rb), B, ⟨le_refl _, ?_, ?_, ?_⟩, ?_⟩
    · have := PublicTable.SuppCardLE_append _ _ hU.2.1
        (PublicTable.SuppCardLE_append _ _ (substTab_SuppCardLE hK.2.1 s ℓs)
          (ballReadQ_SuppCardLE P Rb))
      refine SuppCardLE_mono' this ?_
      omega
    · have := PublicTable.TupleLenLE_append _ _ hU.2.2.1
        (PublicTable.TupleLenLE_append _ _ (substTab_TupleLenLE hK.2.2.1 s ℓs)
          (ballReadQ_TupleLenLE hballL_sub P Rb))
      refine fun i t p c ℓ T hT => (this i t p c ℓ T hT).trans ?_
      omega
    · have := PublicTable.LawBitsLE_append _ _ hU.2.2.2
        (PublicTable.LawBitsLE_append _ _ (substTab_LawBitsLE hK.2.2.2 s ℓs)
          (ballReadQ_LawBitsLE P Rb))
      simpa using this
    · refine tabW_arith hQ1 (by omega) ?_
      have hK'le : 𝔗U.k + (𝔗K.k + 1) ≤ 2 * k₀ + 1 := by omega
      have hqpos : 0 < qEff d := by omega
      have hNsT : Ns ≤ tabW d K Ns mm B := by
        have h1 : Ns ≤ Ns ^ K := by
          calc Ns = Ns ^ 1 := (pow_one Ns).symm
            _ ≤ Ns ^ K := Nat.pow_le_pow_right hNs1 hK1
        have h2 : Ns ^ K ≤ Ns ^ K * qEff d ^ (K * mm) :=
          Nat.le_mul_of_pos_right _ (pow_pos hqpos _)
        unfold tabW; omega
      have hqT : qEff d ^ mm ≤ tabW d K Ns mm B := by
        have h1 : qEff d ^ mm ≤ qEff d ^ (K * mm) := Nat.pow_le_pow_right hq1 (by nlinarith)
        have h2 : qEff d ^ (K * mm) ≤ Ns ^ K * qEff d ^ (K * mm) :=
          Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
        unfold tabW; omega
      have hT1 : 1 ≤ tabW d K Ns mm B := le_trans hNs1 hNsT
      set T := tabW d K Ns mm B with hT
      set K' := 𝔗U.k + (𝔗K.k + 1) with hK'
      set Q₁ := qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ Rb) with hQ₁
      have e1 : Ns ^ K' ≤ T ^ (2 * k₀ + 1) :=
        (Nat.pow_le_pow_left hNsT K').trans (Nat.pow_le_pow_right hT1 hK'le)
      have e2 : qEff d ^ (K' * max mm ((d + 2) ^ Rb)) ≤ T ^ (2 * k₀ + 1) * Q₁ := by
        calc qEff d ^ (K' * max mm ((d + 2) ^ Rb))
            ≤ qEff d ^ (K' * mm + K' * (d + 2) ^ Rb) :=
              Nat.pow_le_pow_right hq1 (by
                have : max mm ((d + 2) ^ Rb) ≤ mm + (d + 2) ^ Rb := by omega
                nlinarith)
          _ = (qEff d ^ mm) ^ K' * qEff d ^ (K' * (d + 2) ^ Rb) := by
              rw [pow_add, ← pow_mul, mul_comm mm K']
          _ ≤ T ^ (2 * k₀ + 1) * Q₁ := Nat.mul_le_mul
              ((Nat.pow_le_pow_left hqT K').trans (Nat.pow_le_pow_right hT1 hK'le))
              (Nat.pow_le_pow_right hq1 (Nat.mul_le_mul_right _ hK'le))
      show Ns ^ K' * qEff d ^ (K' * max mm ((d + 2) ^ Rb)) + B ≤ T ^ (4 * k₀ + 2) * Q₁ + T + Q₁
      have e3 : Ns ^ K' * qEff d ^ (K' * max mm ((d + 2) ^ Rb)) ≤
          T ^ (2 * k₀ + 1) * (T ^ (2 * k₀ + 1) * Q₁) := Nat.mul_le_mul e1 e2
      have e4 : T ^ (2 * k₀ + 1) * (T ^ (2 * k₀ + 1) * Q₁) = T ^ (4 * k₀ + 2) * Q₁ := by ring
      omega

end TabB

end CritFPTAS.ContactAsm.N
