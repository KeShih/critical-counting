import CritFPTAS.IntegT4KD

/-!
# Satisfiability of `ContactIntSpecT`, KD part 4: bounds on the joint terms (round 2)

Design: `formalization/reports/I4-design.md` (§3 KD-6; R2).

* well-formedness (`kTerm_contr`): the scheduled known matrices are contractions (the local
  coefficients are normalized by `Kmax`), with bits `≤ size cp + SB + 3`;
* joint table constants (`tabConst_joint`): `(a, CJ + (CJ + e^{a(d+2)^{Rb}}(d+2)^{Rb}), 2k₀ + 1)`
  (majorants add, `A2_append`; the ball read, `ballRead_A2`; letter substitution keeps (A2));
* joint table bounds (`tabBound_joint`): with the **actual** trial counts, `tabW' ≤ (tabW + 2)^C`
  (when the given tables have no trial, only the ball read is counted);
* the mixtures `KMix`: admissible, length and size `≤ size x + 8`, gauge `≤ ρ + 1`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 256

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

variable {d : ℕ}

/-! ## Contractivity and bits of the scheduled matrices -/

section Contr

variable {V : Type} [DecidableEq V]

theorem isContrQ_smul {r : ℕ} {q : ℚ} (hq : |q| ≤ 1) {A : Matrix (Fin r) (Fin r) ℚ}
    (hA : IsContrQ A) : IsContrQ (q • A) := by
  intro y
  rw [ratOp_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, ← Rat.cast_abs]
  have hq' : ((|q| : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hq
  calc ((|q| : ℚ) : ℝ) * ‖ratOp A y‖ ≤ 1 * ‖y‖ :=
        mul_le_mul hq' (hA y) (norm_nonneg _) zero_le_one
    _ = ‖y‖ := one_mul _

theorem sizeQ_zero' : sizeQ 0 = 1 := by decide

theorem sizeQ_one' : sizeQ 1 = 2 := by decide

theorem sizeQ_mat_le (c : CPRepT V d) (κ : TKey V d) (i j : Fin c.r) :
    sizeQ (c.mat κ i j) ≤ c.size + 1 := by
  unfold CPRepT.mat
  cases he : List.find? (fun e => decide (e.key = κ)) c.ent with
  | some e =>
    dsimp only
    have hmem := List.mem_of_find?_eq_some he
    have h2 := c.entry_size_le_size hmem
    have h1 : sizeQ (e.A i j) ≤ e.size := by
      unfold CEntry.size
      have a1 : sizeQ (e.A i j) ≤ ∑ j', (sizeQ (e.A i j') + sizeQ (e.L i j')) :=
        (Nat.le_add_right _ _).trans (Finset.single_le_sum
          (f := fun j' => sizeQ (e.A i j') + sizeQ (e.L i j')) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j))
      have a2 : ∑ j', (sizeQ (e.A i j') + sizeQ (e.L i j')) ≤
          ∑ i', ∑ j', (sizeQ (e.A i' j') + sizeQ (e.L i' j')) :=
        Finset.single_le_sum (f := fun i' => ∑ j', (sizeQ (e.A i' j') + sizeQ (e.L i' j')))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    omega
  | none =>
    dsimp only
    rw [Matrix.zero_apply, sizeQ_zero']
    omega

theorem sizeQ_one_apply {r : ℕ} (i j : Fin r) :
    sizeQ ((1 : Matrix (Fin r) (Fin r) ℚ) i j) ≤ 2 := by
  rw [Matrix.one_apply]
  split_ifs
  · rw [sizeQ_one']
  · rw [sizeQ_zero']; omega

theorem sched_contr (P : DirectedProblem V d) (rt kK : ℕ) {c : CPRepT V d} (hc : c.Admissible)
    (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    {spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ} (hs : ∀ key ℓ, |spec key ℓ| ≤ 1)
    (j : ℕ) (p : Option V) (cur : V) (ℓ : Letter d) (rest : List (TrialReport V d)) :
    IsContrQ (sched P rt kK c s₀ ℓs useStep spec j p cur ℓ rest) := by
  unfold sched
  split_ifs
  · exact CPRepT.isContrQ_mat hc _
  · cases useStep
    · exact isContrQ_smul (hs _ _) isContrQ_one
    · exact isContrQ_smul (hs _ _) (CPRepT.isContrQ_mat hc _)
  · exact isContrQ_one

theorem sched_bits (P : DirectedProblem V d) (rt kK : ℕ) (c : CPRepT V d) (s₀ : ℕ)
    (ℓs : Letter d) (useStep : Bool) {spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ}
    {S : ℕ} (hs : ∀ key ℓ, sizeQ (spec key ℓ) ≤ S) (j : ℕ) (p : Option V) (cur : V)
    (ℓ : Letter d) (rest : List (TrialReport V d)) (i i' : Fin c.r) :
    sizeQ (sched P rt kK c s₀ ℓs useStep spec j p cur ℓ rest i i') ≤ c.size + S + 2 := by
  unfold sched
  split_ifs
  · have := sizeQ_mat_le c (j, p, cur, ℓ, rest.take kK) i i'; omega
  · rw [Matrix.smul_apply, smul_eq_mul]
    refine (sizeQ_mul_le _ _).trans ?_
    have h1 := hs (decKey P rt p cur ((rest.drop kK).headD [])) ℓ
    cases useStep
    · have := sizeQ_one_apply i i'
      simp only [cond_false]
      omega
    · have := sizeQ_mat_le c (j, p, cur, ℓs, rest.take kK) i i'
      simp only [cond_true]
      omega
  · have := sizeQ_one_apply i i'; omega

variable [Fintype V]

/-- **Well-formedness of a scheduled joint term.** -/
theorem kTerm_contr {rt : ℕ} (tab : LocalTable d rt) (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (t : ℕ) (𝔗K : PublicTable V d) (h : ℕ) {cp : CPRepT V d}
    (hc : cp.Admissible) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    {spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ} (hs : ∀ key ℓ, |spec key ℓ| ≤ 1)
    (hsb : ∀ key ℓ, sizeQ (spec key ℓ) ≤ SB tab + 1) (σ : ℚ) (hh1 : t ≤ h) (hh2 : h ≤ t + 1) :
    (kTerm tab P tabs t 𝔗K h cp s₀ ℓs useStep spec σ).Contr := by
  refine ⟨fun κ => ?_, fun κ i j => ?_, hc.1, hc.2.1, hh1, hh2⟩
  · exact sched_contr P rt _ hc s₀ ℓs useStep hs _ _ _ _ _
  · have := sched_bits P rt (substTab 𝔗K s₀ ℓs).k cp s₀ ℓs useStep hsb κ.1 κ.2.1 κ.2.2.1
      κ.2.2.2.1 (κ.2.2.2.2.drop (tabs t).k) i j
    show sizeQ (sched P rt (substTab 𝔗K s₀ ℓs).k cp s₀ ℓs useStep spec κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1
      (κ.2.2.2.2.drop (tabs t).k) i j) ≤ cp.size + SB tab + 3
    omega

end Contr

/-! ## Joint table constants -/

section TabC

variable {V : Type} [DecidableEq V]

theorem substTab_A2 {𝔗 : PublicTable V d} {a : ℝ} {J : V → V → ℝ} (h : 𝔗.A2 a J) (s : ℕ)
    (ℓs : Letter d) : (substTab 𝔗 s ℓs).A2 a J := fun t p u ℓ v => h t p u _ v

/-- The row/column bound of the ball-read majorant. -/
noncomputable def CBc (d : ℕ) (a : ℝ) (Rb : ℕ) : ℝ :=
  Real.exp (a * ((d + 2) ^ Rb : ℕ)) * ((d + 2) ^ Rb : ℕ)

theorem CBc_nonneg (d : ℕ) (a : ℝ) (Rb : ℕ) : 0 ≤ CBc d a Rb := by
  unfold CBc; positivity

variable [Fintype V]

/-- **The joint tables have fixed constants.** -/
theorem tabConst_joint (P : DirectedProblem V d) (Rb : ℕ) {a CJ : ℝ} {k₀ : ℕ} (ha : 0 < a)
    {𝔗U 𝔗K : PublicTable V d} (hU : TabConst a CJ k₀ 𝔗U) (hK : TabConst a CJ k₀ 𝔗K) (s : ℕ)
    (ℓs : Letter d) :
    TabConst a (CJ + (CJ + CBc d a Rb)) (k₀ + (k₀ + 1))
      (𝔗U.append ((substTab 𝔗K s ℓs).append (PublicTable.ballRead P Rb))) := by
  obtain ⟨hkU, J1, hJ1, hA1⟩ := hU
  obtain ⟨hkK, J2, hJ2, hA2⟩ := hK
  refine ⟨?_, _, RowColBounded_add hJ1 (RowColBounded_add hJ2
    (PublicTable.ballReadJ_rowColBounded P Rb a)), PublicTable.A2_append _ _ hA1
    (PublicTable.A2_append _ _ (substTab_A2 hA2 s ℓs) (PublicTable.ballRead_A2 P Rb ha.le))⟩
  show 𝔗U.k + (𝔗K.k + 1) ≤ k₀ + (k₀ + 1)
  omega

end TabC

/-! ## Joint table bounds -/

section TabB

variable {V : Type} [DecidableEq V]

theorem SuppCardLE_mono' {𝔗 : PublicTable V d} {N N' : ℕ} (h : 𝔗.SuppCardLE N) (hN : N ≤ N') :
    𝔗.SuppCardLE N' := fun i t p c ℓ => (h i t p c ℓ).trans hN

theorem SuppCardLE_of_k_zero {𝔗 : PublicTable V d} (h : 𝔗.k = 0) (N : ℕ) : 𝔗.SuppCardLE N :=
  fun i => absurd i.isLt (by omega)

theorem TupleLenLE_of_k_zero {𝔗 : PublicTable V d} (h : 𝔗.k = 0) (m : ℕ) : 𝔗.TupleLenLE m :=
  fun i => absurd i.isLt (by omega)

theorem substTab_SuppCardLE {𝔗 : PublicTable V d} {N : ℕ} (h : 𝔗.SuppCardLE N) (s : ℕ)
    (ℓs : Letter d) : (substTab 𝔗 s ℓs).SuppCardLE N := fun i t p c _ => h i t p c _

theorem substTab_TupleLenLE {𝔗 : PublicTable V d} {m : ℕ} (h : 𝔗.TupleLenLE m) (s : ℕ)
    (ℓs : Letter d) : (substTab 𝔗 s ℓs).TupleLenLE m := fun i t p c _ T hT => h i t p c _ T hT

theorem substTab_LawBitsLE {𝔗 : PublicTable V d} {B : ℕ} (h : 𝔗.LawBitsLE B) (s : ℕ)
    (ℓs : Letter d) : (substTab 𝔗 s ℓs).LawBitsLE B := fun i t p c _ T => h i t p c _ T

/-- A table with a trial and supports of at most `N` tuples has `N ≥ 1`. -/
theorem one_le_of_SuppCardLE {𝔗 : PublicTable V d} {N : ℕ} (h : 𝔗.SuppCardLE N) (hk : 1 ≤ 𝔗.k)
    (v : V) (ℓ : Letter d) : 1 ≤ N := by
  have hs := 𝔗.law_sum ⟨0, hk⟩ 0 none v ℓ
  have hne : (𝔗.supp ⟨0, hk⟩ 0 none v ℓ).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hs
    exact zero_ne_one hs
  exact (Finset.card_pos.2 hne).trans_le (h _ _ _ _ _)

theorem qEff_pos (d : ℕ) : 1 ≤ qEff d := by unfold qEff; omega

/-- The final arithmetic of the table bound. -/
theorem tabW_arith {T Q₁ e : ℕ} (hQ : 1 ≤ Q₁) (he : 1 ≤ e) {W : ℕ}
    (hW : W ≤ T ^ e * Q₁ + T + Q₁) : W ≤ (T + 2) ^ (e + 1 + Q₁) := by
  set X := T + 2 with hX
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hQX : Q₁ ≤ X ^ Q₁ :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX2 Q₁)
  have h1 : T ^ e * Q₁ ≤ X ^ (e + Q₁) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) hQX
  have h2 : T + Q₁ ≤ X ^ (e + Q₁) := by
    calc T + Q₁ ≤ X * Q₁ := by nlinarith
      _ ≤ X ^ 1 * X ^ Q₁ := by rw [pow_one]; exact Nat.mul_le_mul_left _ hQX
      _ = X ^ (1 + Q₁) := by rw [pow_add]
      _ ≤ X ^ (e + Q₁) := Nat.pow_le_pow_right hX1 (by omega)
  have := add_le_pow_succ hX2 h1 h2
  calc W ≤ T ^ e * Q₁ + (T + Q₁) := by omega
    _ ≤ X ^ (e + Q₁ + 1) := this
    _ = X ^ (e + 1 + Q₁) := by ring_nf

variable [Fintype V]

/-- **Joint table bounds, polynomial in the given ones** (actual trial counts; when the given
tables have no trial, only the ball read counts). -/
theorem tabBound_joint (P : DirectedProblem V d) (Rb : ℕ) (v₀ : V) (ℓ₀ : Letter d)
    {𝔗U 𝔗K : PublicTable V d} {k₀ K Ns mm B : ℕ} (hkU : 𝔗U.k ≤ k₀) (hkK : 𝔗K.k ≤ k₀)
    (hU : TabBound 𝔗U K Ns mm B) (hK : TabBound 𝔗K K Ns mm B) (s : ℕ) (ℓs : Letter d) :
    ∃ K' Ns' mm' B' : ℕ,
      TabBound (𝔗U.append ((substTab 𝔗K s ℓs).append (PublicTable.ballRead P Rb)))
        K' Ns' mm' B' ∧
      tabW d K' Ns' mm' B' ≤
        (tabW d K Ns mm B + 2) ^ ((4 * k₀ + 2) + 1 + qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ Rb)) := by
  have hq1 : 1 ≤ qEff d := qEff_pos d
  have hQ1 : 1 ≤ qEff d ^ ((2 * k₀ + 1) * (d + 2) ^ Rb) := Nat.one_le_pow _ _ hq1
  have hBT : B ≤ tabW d K Ns mm B := by unfold tabW; omega
  by_cases h0 : 𝔗U.k + 𝔗K.k = 0
  · refine ⟨𝔗U.k + (𝔗K.k + 1), 1, (d + 2) ^ Rb, B, ⟨le_refl _, ?_, ?_, ?_⟩, ?_⟩
    · have := PublicTable.SuppCardLE_append _ _ (SuppCardLE_of_k_zero (𝔗 := 𝔗U) (by omega) 1)
        (PublicTable.SuppCardLE_append _ _
          (substTab_SuppCardLE (SuppCardLE_of_k_zero (𝔗 := 𝔗K) (by omega) 1) s ℓs)
          (PublicTable.ballRead_SuppCardLE P Rb))
      simpa using this
    · have := PublicTable.TupleLenLE_append _ _
        (TupleLenLE_of_k_zero (𝔗 := 𝔗U) (by omega) ((d + 2) ^ Rb))
        (PublicTable.TupleLenLE_append _ _
          (substTab_TupleLenLE (TupleLenLE_of_k_zero (𝔗 := 𝔗K) (by omega) ((d + 2) ^ Rb)) s ℓs)
          (PublicTable.ballRead_TupleLenLE P Rb))
      refine fun i t p c ℓ T hT => (this i t p c ℓ T hT).trans ?_
      simp
    · have := PublicTable.LawBitsLE_append _ _ hU.2.2.2
        (PublicTable.LawBitsLE_append _ _ (substTab_LawBitsLE hK.2.2.2 s ℓs)
          (PublicTable.ballRead_LawBitsLE P Rb))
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
          (PublicTable.ballRead_SuppCardLE P Rb))
      refine SuppCardLE_mono' this ?_
      omega
    · have := PublicTable.TupleLenLE_append _ _ hU.2.2.1
        (PublicTable.TupleLenLE_append _ _ (substTab_TupleLenLE hK.2.2.1 s ℓs)
          (PublicTable.ballRead_TupleLenLE P Rb))
      refine fun i t p c ℓ T hT => (this i t p c ℓ T hT).trans ?_
      omega
    · have := PublicTable.LawBitsLE_append _ _ hU.2.2.2
        (PublicTable.LawBitsLE_append _ _ (substTab_LawBitsLE hK.2.2.2 s ℓs)
          (PublicTable.ballRead_LawBitsLE P Rb))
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

/-! ## The known mixtures -/

section KMixB

variable {V : Type} [DecidableEq V]

theorem size_single_rootRep : (MixRepT.single 1 (CPRepT.rootRep : CPRepT V d)).size = 8 := by
  have h1 : (CPRepT.rootRep : CPRepT V d).size = 5 := by
    show 1 + ([] : List (CEntry V d 1)).length + (([] : List (CEntry V d 1)).map CEntry.size).sum +
      ∑ _i : Fin 1, (sizeQ 1 + sizeQ 1) = 5
    simp [sizeQ_one']
  show 1 + ∑ _i : Fin 1, (sizeQ (1 : ℚ) + (CPRepT.rootRep : CPRepT V d).size) = 8
  rw [h1]
  simp [sizeQ_one']

theorem mix_size_le_LRep {Lv : ℕ} (y : LRep V d Lv) (s : Fin Lv) : (y s).size ≤ y.size :=
  Finset.single_le_sum (f := fun s => (y s).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

theorem KMix_cases {Lv : ℕ} (x : LPair V d Lv) (c : Bool) (s : ℕ) :
    KMix x c s = MixRepT.single 1 CPRepT.rootRep ∨
      (∃ h : s < Lv, KMix x c s = (if c then x.1 else x.2) ⟨s, h⟩) ∨
      KMix x c s = MixRepT.zero := by
  unfold KMix
  by_cases h1 : c = true ∧ s = 0
  · exact Or.inl (if_pos h1)
  · rw [if_neg h1]
    by_cases h2 : s < Lv
    · exact Or.inr (Or.inl ⟨h2, dif_pos h2⟩)
    · exact Or.inr (Or.inr (dif_neg h2))

theorem LPair_comp_size_le {Lv : ℕ} (x : LPair V d Lv) (c : Bool) (s : Fin Lv) :
    ((if c then x.1 else x.2) s).size ≤ x.1.size + x.2.size := by
  cases c
  · have := mix_size_le_LRep x.2 s; simp only [Bool.false_eq_true, if_false]; omega
  · have := mix_size_le_LRep x.1 s; simp only [if_true]; omega

theorem KMix_size_le {Lv : ℕ} (x : LPair V d Lv) (c : Bool) (s : ℕ) :
    (KMix x c s).size ≤ x.1.size + x.2.size + 8 := by
  rcases KMix_cases x c s with h | ⟨h2, h⟩ | h
  · rw [h, size_single_rootRep]; omega
  · rw [h]; have := LPair_comp_size_le x c ⟨s, h2⟩; omega
  · rw [h, MixRepT.size_zero]; omega

theorem KMix_len_le {Lv : ℕ} (x : LPair V d Lv) (c : Bool) (s : ℕ) :
    (KMix x c s).len ≤ x.1.size + x.2.size + 1 := by
  rcases KMix_cases x c s with h | ⟨h2, h⟩ | h
  · rw [h]; show 1 ≤ _; omega
  · rw [h]
    have := (MixRepT.len_le_size _).trans (LPair_comp_size_le x c ⟨s, h2⟩)
    omega
  · rw [h]; show 0 ≤ _; omega

theorem KMix_adm {Lv : ℕ} {x : LPair V d Lv} (h1 : x.1.Adm) (h2 : x.2.Adm) (c : Bool) (s : ℕ) :
    (KMix x c s).Admissible := by
  rcases KMix_cases x c s with h | ⟨hs, h⟩ | h
  · rw [h]; exact MixRepT.single_admissible 1 CPRepT.rootRep_admissible
  · rw [h]
    cases c
    · exact h2 ⟨s, hs⟩
    · exact h1 ⟨s, hs⟩
  · rw [h]; exact MixRepT.zero_admissible

theorem KMix_gauge_le {Lv : ℕ} {x : LPair V d Lv} {ρ : ℕ}
    (hg : ∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) (c : Bool) (s : ℕ) :
    (KMix x c s).gauge ≤ (ρ : ℚ) + 1 := by
  have hρ : (0 : ℚ) ≤ ρ := Nat.cast_nonneg ρ
  rcases KMix_cases x c s with h | ⟨hs, h⟩ | h
  · rw [h, MixRepT.gauge_single]; simp
  · rw [h]
    cases c
    · have := (hg ⟨s, hs⟩).2; simp only [Bool.false_eq_true, if_false]; linarith
    · have := (hg ⟨s, hs⟩).1; simp only [if_true]; linarith
  · rw [h, MixRepT.gauge_zero]; linarith

theorem comp_size_le_mix (m : MixRepT V d) (j : Fin m.len) : (m.comp j).size ≤ m.size :=
  (Nat.le_add_left _ _).trans (m.term_le_size j)

theorem sizeQ_coef_le_mix (m : MixRepT V d) (j : Fin m.len) : sizeQ (m.coef j) ≤ m.size :=
  m.sizeQ_coef_le_size j

end KMixB

end I4

end CritFPTAS
