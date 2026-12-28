import CritFPTAS.CITNM_cx_core

/-! CN-M2, the H_core input of CITNMN_citNM_time_le.lean:218–229.
All premises are those of the consumer. The callback and enumeration bounds and TabBound
come from the supplied table. The time of producing the cuts is the separate H_cw input. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Core cost at the actual cut list, width and key count (CITNMN_citNM_time_le.lean:218). -/
theorem H_core_proof : ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
      [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
      (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
      (K Ns mm B : ℕ), 0 < η → LawHonest 𝔗 lawM cL →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      ∀ t : Fin h, ∀ κ ∈ (citKsM (Fintype.card V) ceK P sE t.val).val,
        (coreM P lawM (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h
          (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val
          (widthOfM P (citCutsM P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h).val h).val t.val
          (citKsM (Fintype.card V) ceK P sE t.val).val.length κ).time ≤
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2)
            ^ C := by
  intro kθ kp
  obtain ⟨a, ha⟩ := par_bound kθ kp
  obtain ⟨e, he⟩ := core_at d kθ kp a
    (1 + 1 + 1 + 1 + Fintype.card (Letter d) + (1 + 1 + 1)) (1 + 1 + 1 + 1 + 1 + 1 + a)
  refine ⟨e, ?_⟩
  intro kc ceK cL N V _ _ P 𝔗 sE lawM h η K Ns mm B _ hL hN hT t κ hκ
  let S := Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2
  let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
  have hS : 2 ≤ S := by unfold S; omega
  have hsub : Fintype.card V + h + sizeQ η + ⌈η⁻¹⌉₊ + 2 ≤ S := by unfold S; omega
  have hv := base hS (show Fintype.card V ≤ S by omega)
  have hh := base hS (show h ≤ S by omega)
  have hw := base hS (show tabW d K Ns mm B ≤ S by unfold S; omega)
  have hq := ha kc (Fintype.card V) h η hS hsub
  have hx : Bd S (Xb (Fintype.card V) h η) 10 :=
    ⟨hS, (Xb_cap10 _ _ _).trans (Nat.pow_le_pow_left hsub 10)⟩
  rw [citKsM_val] at hκ
  have hk := key_bound P sE lawM hL hN hT hκ (by unfold S; omega : tabW d K Ns mm B ≤ S)
    (by unfold S; omega) (by unfold S; omega) hS
  have hcnt := ((((hv.plus 1).mul hv).mul (num hS (Fintype.card (Letter d)))).mul
    (hw.plus 1)).sub (CITN.N.citN_size_citKs_length_le P sE hT t.val)
  have hm : 1 ≤ q.Mc := Nat.le_add_left 1 _
  have hr := ((card_bound hv).mul hq.mc).sub (CITN.N.citN_size_width_le P q hm h)
  rw [citKsM_val, NV.widthOfM_val]
  exact (he P lawM kc h η κ hv hq hx hh (hh.sub t.isLt.le) hcnt hr hk).le

end CritFPTAS.CITNM.cx
