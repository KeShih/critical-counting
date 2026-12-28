import CritFPTAS.CITNM_citKsM_time_le

/-!
# `citKsM` time at the frozen CN-M2 scale (price linear in `ceK`)

The bound `H_ks` of `citNM_time_le_of_cuts_core` (`CITNMN_citNM_time_le.lean`): the key list of
one layer costs `(ceK + 1) · Y ^ C` with `Y = |V| + tabW + (N+1)^k + h + 2`, and has at most
`Y ^ C` keys. `CITNM_citKsM_time_le.lean:76` puts `ceK`, `mm`, `K` in the base, which the frozen
scale does not carry. Here `k ≤ (N+1)^k` and `mm ≤ tabW` come from nonempty supports
(`PublicTable.law_sum`) when `d ≥ 1`; for `d = 0` there are no letters, hence no keys.
Reused: `KEnum2.effKeysAtListM_time_le` (`KEnum2Final.lean:187`), `KEnum2.dartsQM_time_le`
(`KEnum2Final.lean:131`), `KEnum2.effKeysAtListM_val`, `KEnum.length_effKeysAtList_le`
(`klakitFinal.lean:363`), `KEnum.length_dartsQ_le`, `KEnum.length_lettersQ`, `dedupL_time_le`,
`dedupL_val`, `flatMapL_time`, `pow_mul_pow_le_tabW_succ` (`CITNM_citKsM_time_le.lean:57`).
Negative search (`grep` in `CritFPTAS`): no `citKsM` bound with `ceK` only as a factor.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.KEnum (SuppEnum length_effKeysAtList_le effKeysAtList)

/-- Stage split of `citKsM` (`CITNMDefs.lean:496`). -/
theorem citKsM_time_eq {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (n ceK : ℕ)
    (P : DirectedProblem V d) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (t : ℕ) :
    (citKsM n ceK P sE t).time = (KEnum2.effKeysAtListM P n sE t).time +
      (dedupL ceK (effKeysAtList P n sE t)).time := by
  simp only [citKsM, time_bind, KEnum2.effKeysAtListM_val]

/-- The dedup stage at price `ceK`, linear in `ceK`. -/
theorem dedup_lin {α : Type} [DecidableEq α] (ce : ℕ) (l : List α) {L : ℕ} (hl : l.length ≤ L) :
    (dedupL ce l).time ≤ (ce + 1) * (2 * (L + 1) ^ 2) := by
  refine (dedupL_time_le ce l).trans ?_
  have h1 : (l.length + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc (l.length + 1) ^ 2 * (ce + 2) ≤ (L + 1) ^ 2 * (2 * (ce + 1)) :=
        Nat.mul_le_mul h1 (by omega)
    _ = (ce + 1) * (2 * (L + 1) ^ 2) := by ring

/-- `d = 0`: no letters, so no keys; the cost is the dart enumeration only. -/
theorem citKsM_time_zero : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V 0) (ceK : ℕ) {𝔗 : PublicTable V 0} (sE : SuppEnum 𝔗) (t : ℕ),
    (citKsM (Fintype.card V) ceK P sE t).time ≤ (ceK + 1) * (Fintype.card V + 2) ^ C ∧
      (citKsM (Fintype.card V) ceK P sE t).val.length = 0 := by
  obtain ⟨C₀, hC₀⟩ := KEnum2.dartsQM_time_le 0
  refine ⟨2 * C₀ + 4, fun V _ _ P ceK 𝔗 sE t => ?_⟩
  have hnil : KEnum.lettersQ 0 = [] :=
    List.eq_nil_of_length_eq_zero (by rw [KEnum.length_lettersQ]; simp)
  have hlen : (effKeysAtList P (Fintype.card V) sE t).length = 0 := by
    have := length_effKeysAtList_le P (Fintype.card V) sE t 0 0
      (fun _ _ _ _ ℓ => ℓ.2.elim0) (fun _ _ _ _ ℓ => ℓ.2.elim0)
    simpa using this
  have hval : (citKsM (Fintype.card V) ceK P sE t).val.length = 0 := by
    simp only [citKsM, val_bind, KEnum2.effKeysAtListM_val, dedupL_val]
    exact List.eq_nil_of_length_eq_zero hlen ▸ rfl
  refine ⟨?_, hval⟩
  rw [citKsM_time_eq]
  have heq : (KEnum2.effKeysAtListM P (Fintype.card V) sE t).time =
      (KEnum2.dartsQM P (Fintype.card V)).time + (Nat.factorial 0 * (0 + 2) + 1) +
      (KEnum2.effKeysAtLM (KEnum.lettersQ 0) (KEnum.dartsQ P (Fintype.card V)) sE t).time := by
    simp only [KEnum2.effKeysAtListM, time_bind, KEnum2.dartsQM_val, KEnum.lettersQM_val,
      KEnum.lettersQM_time]
    omega
  have hK : (KEnum2.effKeysAtLM (KEnum.lettersQ 0) (KEnum.dartsQ P (Fintype.card V)) sE t).time
      = 2 * (KEnum.dartsQ P (Fintype.card V)).length + 1 := by
    rw [hnil]
    unfold KEnum2.effKeysAtLM
    simp only [flatMapL_time, List.map_nil, List.sum_nil, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    ring
  have hD := KEnum.length_dartsQ_le P (Fintype.card V)
  have hS : P.S.card ≤ Fintype.card V := Finset.card_le_univ _
  have hded := dedup_lin ceK (effKeysAtList P (Fintype.card V) sE t) (L := 0) (by omega)
  have hdq := hC₀ V P (Fintype.card V)
  rw [heq, hK]
  set Y := Fintype.card V + 2 with hY
  have hY2 : 2 ≤ Y := by omega
  set A := Y ^ (2 * C₀) with hA
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have e1 : (Fintype.card V + Fintype.card V + 2) ^ C₀ ≤ A := by
    rw [hA, pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have e2 : Y ^ (2 * C₀ + 4) = A * (Y * Y * Y * Y) := by rw [hA, pow_add]; ring
  set W := Y * Y * Y * Y with hWdef
  have q1 : 2 * Y ≤ Y * Y := Nat.mul_le_mul_right Y hY2
  have q2 : 2 * (Y * Y) ≤ Y * Y * Y := by
    have := Nat.mul_le_mul_left (Y * Y) hY2; omega
  have q3 : 2 * (Y * Y * Y) ≤ W := by
    have := Nat.mul_le_mul_left (Y * Y * Y) hY2; omega
  have e3 : 4 * Y + 7 ≤ W := by omega
  have g1 := Nat.mul_le_mul_left A e3
  have g2 : A * (4 * Y + 7) = A * (4 * Y) + 7 * A := by ring
  have g3 : 4 * Y ≤ A * (4 * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have e4 : A + (4 * Y + 6) ≤ A * W := by omega
  rw [e2]
  have f1 := Nat.mul_le_mul_left (ceK + 1) e4
  have f2 : (ceK + 1) * (A + (4 * Y + 6)) =
      (ceK + 1) * A + (ceK + 1) * (4 * Y + 4) + 2 * (ceK + 1) := by ring
  have f3 : A ≤ (ceK + 1) * A := Nat.le_mul_of_pos_left _ (by omega)
  have f4 : 4 * Y + 4 ≤ (ceK + 1) * (4 * Y + 4) := Nat.le_mul_of_pos_left _ (by omega)
  have f5 : (ceK + 1) * (2 * (0 + 1) ^ 2) = 2 * (ceK + 1) := by ring
  rw [Nat.factorial_zero] at *
  omega

/-- With a trial and `d ≥ 1`, every context has a nonempty support, so `1 ≤ N`, `1 ≤ Ns`. -/
theorem ctx_pos {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {N Ns : ℕ}
    (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hNs : 𝔗.SuppCardLE Ns) (hk : 1 ≤ 𝔗.k) :
    1 ≤ N ∧ 1 ≤ Ns := by
  set i0 : Fin 𝔗.k := ⟨0, hk⟩
  set ℓ0 : Letter d := (1, ⟨0, hd⟩)
  have hne : (𝔗.supp i0 0 none P.root ℓ0).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have := 𝔗.law_sum i0 0 none P.root ℓ0
    rw [hc, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨T, hT⟩ := hne
  have hL : T ∈ sE.L i0 0 none P.root ℓ0 := (sE.mem_iff _ _ _ _ _ T).2 hT
  have h1 := List.length_pos_of_mem hL
  have h2 := hN i0 0 none P.root ℓ0
  have h3 := hNs i0 0 none P.root ℓ0
  have h4 : 1 ≤ (𝔗.supp i0 0 none P.root ℓ0).card := Finset.card_pos.2 ⟨T, hT⟩
  omega

/-- `qEff d ≥ 2` for `d ≥ 1`. -/
theorem two_le_qEff {d : ℕ} (hd : 1 ≤ d) : 2 ≤ qEff d := by
  have : 0 < Fintype.card (Letter d) := Fintype.card_pos_iff.2 ⟨(1, ⟨0, hd⟩)⟩
  unfold qEff
  nlinarith

/-- `2 a² ≤ Y ^ (2 M + 1)` from `a ≤ Y ^ M`, `2 ≤ Y`. -/
theorem sq_pack {Y a M : ℕ} (hY : 2 ≤ Y) (ha : a ≤ Y ^ M) : 2 * a ^ 2 ≤ Y ^ (2 * M + 1) := by
  calc 2 * a ^ 2 ≤ Y * (Y ^ M) ^ 2 := Nat.mul_le_mul hY (Nat.pow_le_pow_left ha 2)
    _ = Y ^ (2 * M + 1) := by ring

/-- `a + b ≤ (c + 1) Y ^ (M + 1)` from `a ≤ Y ^ M`, `b ≤ (c + 1) Y ^ M`, `2 ≤ Y`. -/
theorem lin_pack {c Y M a b : ℕ} (hY : 2 ≤ Y) (ha : a ≤ Y ^ M) (hb : b ≤ (c + 1) * Y ^ M) :
    a + b ≤ (c + 1) * Y ^ (M + 1) := by
  have h1 : Y ^ M ≤ (c + 1) * Y ^ M := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (c + 1) * Y ^ M * 2 ≤ (c + 1) * Y ^ M * Y := Nat.mul_le_mul_left _ hY
  rw [pow_succ, ← mul_assoc]
  omega

/-- `d ≥ 1`: the key list at the frozen scale. -/
theorem citKsM_time_pos (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℕ, ∀ (ceK N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (h K Ns mm B : ℕ), (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
    ∀ t : Fin h,
      (citKsM (Fintype.card V) ceK P sE t.val).time ≤
        (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + 2) ^ C ∧
      (citKsM (Fintype.card V) ceK P sE t.val).val.length ≤
        (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + 2) ^ C := by
  obtain ⟨C₁, hC₁⟩ := KEnum2.effKeysAtListM_time_le d
  set Dc := d.factorial * d * (d + 2) with hDc
  refine ⟨5 * C₁ + 2 * Dc + 9 + 1, ?_⟩
  intro ceK N V _ _ P 𝔗 sE h K Ns mm B hN hT t
  obtain ⟨hkK, hNs, hmm, -⟩ := hT
  set Y := Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + 2 with hY
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  set m := if 𝔗.k = 0 then 0 else mm with hm_def
  have hmT : 𝔗.TupleLenLE m := by
    intro i t' p c ℓ T hT'
    by_cases hk0 : 𝔗.k = 0
    · exact (Fin.elim0 (hk0 ▸ i))
    · rw [hm_def, if_neg hk0]; exact hmm i t' p c ℓ T hT'
  -- `k ≤ (N+1)^k`, `m ≤ tabW`, `N^k q^{km} ≤ (N+1)^k (tabW+1)`
  have hq2 := two_le_qEff hd
  have hF : 𝔗.k ≤ (N + 1) ^ 𝔗.k ∧ m ≤ tabW d K Ns mm B ∧
      N ^ 𝔗.k * qEff d ^ (𝔗.k * m) ≤ (N + 1) ^ 𝔗.k * (tabW d K Ns mm B + 1) := by
    by_cases hk0 : 𝔗.k = 0
    · rw [hm_def, if_pos hk0, hk0]; simp
    · obtain ⟨hN1, hNs1⟩ := ctx_pos hd P sE hN hNs (by omega)
      rw [hm_def, if_neg hk0]
      have hK1 : 1 ≤ K := by omega
      have hqK : qEff d ^ (𝔗.k * mm) ≤ qEff d ^ (K * mm) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hkK)
      have hNsK : 1 ≤ Ns ^ K := Nat.one_le_pow _ _ hNs1
      have htab : qEff d ^ (K * mm) ≤ tabW d K Ns mm B := by
        unfold tabW
        have := Nat.mul_le_mul_right (qEff d ^ (K * mm)) hNsK
        omega
      refine ⟨?_, ?_, ?_⟩
      · exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
      · refine (Nat.lt_two_pow_self (n := mm)).le.trans ?_
        refine (Nat.pow_le_pow_left hq2 mm).trans ?_
        refine (Nat.pow_le_pow_right (by omega) ?_).trans htab
        exact Nat.le_mul_of_pos_left _ hK1
      · exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨hF1, hF2, hF3⟩ := hF
  -- stage 1
  have hX : Fintype.card V * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + Fintype.card V + t.val + m + 𝔗.k +
      Fintype.card V + 2 ≤ Y ^ 5 := by
    have a1 : Fintype.card V * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) ≤ Y * (Y * Y) := by
      rw [mul_assoc]
      refine Nat.mul_le_mul (by omega) (hF3.trans (Nat.mul_le_mul (by omega) (by omega)))
    have a2 : Y * (Y * Y) * 4 ≤ Y ^ 5 := by
      have : Y ^ 5 = Y * (Y * Y) * (Y * Y) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by nlinarith)
    have := t.isLt
    have hYYY : Y ≤ Y * (Y * Y) := Nat.le_mul_of_pos_right Y (by positivity)
    omega
  have hS1 : (KEnum2.effKeysAtListM P (Fintype.card V) sE t.val).time ≤ Y ^ (5 * C₁) := by
    refine (hC₁ V P (Fintype.card V) 𝔗 sE t.val N m (fun i p c ℓ => hN i t.val p c ℓ)
      (fun i p c ℓ T h' => hmT i t.val p c ℓ T h')).trans ?_
    exact (Nat.pow_le_pow_left hX C₁).trans_eq (pow_mul Y 5 C₁).symm
  -- stage 2
  have hlen0 := length_effKeysAtList_le P (Fintype.card V) sE t.val N m hN hmT
  have hScard : P.S.card ≤ Fintype.card V := Finset.card_le_univ _
  have hlen : (effKeysAtList P (Fintype.card V) sE t.val).length ≤ Dc * (Y * Y * Y) := by
    refine hlen0.trans ?_
    calc P.S.card * (d + 2) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m))
        ≤ Fintype.card V * (d + 2) * (d.factorial * d) *
            ((N + 1) ^ 𝔗.k * (tabW d K Ns mm B + 1)) := by gcongr
      _ = Dc * (Fintype.card V * ((N + 1) ^ 𝔗.k * (tabW d K Ns mm B + 1))) := by
          rw [hDc]; ring
      _ ≤ Dc * (Y * Y * Y) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [mul_assoc]
          exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have hDcY : Dc + 1 ≤ Y ^ (Dc + 1) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY2 _)
  have hL1 : Dc * (Y * Y * Y) + 1 ≤ Y ^ (Dc + 4) := by
    have e : Y ^ (Dc + 4) = Y ^ (Dc + 1) * (Y * Y * Y) := by rw [pow_add]; ring
    rw [e]
    have hY3 : 1 ≤ Y * Y * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
    have := Nat.mul_le_mul_right (Y * Y * Y) hDcY
    have e2 : (Dc + 1) * (Y * Y * Y) = Dc * (Y * Y * Y) + Y * Y * Y := by ring
    omega
  have hS2 := dedup_lin ceK _ hlen
  have hS2' : 2 * (Dc * (Y * Y * Y) + 1) ^ 2 ≤ Y ^ (5 * C₁ + 2 * Dc + 9) :=
    (sq_pack hY2 hL1).trans (Nat.pow_le_pow_right hY1 (by omega))
  have hM1 : Y ^ (5 * C₁) ≤ Y ^ (5 * C₁ + 2 * Dc + 9) := Nat.pow_le_pow_right hY1 (by omega)
  refine ⟨?_, ?_⟩
  · rw [citKsM_time_eq]
    exact lin_pack hY2 (hS1.trans hM1) (hS2.trans (Nat.mul_le_mul_left (ceK + 1) hS2'))
  · simp only [citKsM, val_bind, KEnum2.effKeysAtListM_val, dedupL_val]
    refine (List.dedup_sublist _).length_le.trans (hlen.trans ?_)
    refine (Nat.le_succ _).trans (hL1.trans (Nat.pow_le_pow_right hY1 (by omega)))

/-- **`H_ks`** of `citNM_time_le_of_cuts_core` (`CITNMN_citNM_time_le.lean`). -/
theorem citKsM_time_tab (d : ℕ) : ∃ C : ℕ, ∀ (ceK N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (h K Ns mm B : ℕ), (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
    ∀ t : Fin h,
      (citKsM (Fintype.card V) ceK P sE t.val).time ≤
        (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + 2) ^ C ∧
      (citKsM (Fintype.card V) ceK P sE t.val).val.length ≤
        (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + 2) ^ C := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨C, hC⟩ := citKsM_time_zero
    refine ⟨C, fun ceK N V _ _ P 𝔗 sE h K Ns mm B _ _ t => ?_⟩
    obtain ⟨h1, h2⟩ := hC V P ceK sE t.val
    refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)), by omega⟩
  · exact citKsM_time_pos d hd

end CritFPTAS.CITNM
