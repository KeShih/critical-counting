import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `nonvac_witness` (P16 rule 5). -/
theorem nonvac_witness_proof {d : ℕ} : NonVacStmt d := by
  intro Zfam hZ V _ _ m P t Qlen ht hQ
  obtain ⟨c, C, _, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
  let S : ReqSys d t m Qlen := {
    Ω := Unit
    μΦ := Measure.dirac ()
    Hd := Unit
    hLaw := fun _ => 1
    succ := fun _ _ _ _ j _ s => (j : ℕ) = 0 ∧ s = [(0 : Fin (d + 2))] }
  refine ⟨S, id, id, fun _ _ => 1, fun _ => {(0, 1)}, fun _ _ _ => ∅, ?_, ?_⟩
  · refine ⟨⟨fun _ => zero_le_one, by simp [S]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w ρ h j i s
      exact MeasurableSet.const _
    · intro w _ ρ η h q hq
      refine ⟨fun _ => (0, 1), fun y _ => ⟨Or.inl (mem_singleton_self _), by simpa using hq⟩, fun e => ?_⟩
      by_cases hq1 : q = 1
      · subst hq1
        let j0 : Fin t := ⟨0, ht⟩
        let q0 : Fin (Qlen + 1) := ⟨1, Nat.lt_succ_of_le hQ⟩
        let f0 : Fin q0 → Fin (d + 2) := fun _ => 0
        have hsub : S.succSet w ρ η h 1 ⊆
            (univ : Finset (Fin (4 + 4))).image (fun i => (j0, i, (⟨q0, f0⟩ : ReqLab Qlen d))) := by
          intro y hy
          rcases y with ⟨j, i, q', f⟩
          unfold ReqSys.succSet at hy
          simp only [mem_filter, mem_univ, true_and, S] at hy
          obtain ⟨hq', _, hj0, hf⟩ := hy
          obtain rfl : j = j0 := Fin.ext hj0
          obtain rfl : q' = q0 := Fin.ext hq'
          have hfeq : f = f0 := by
            funext k
            have hk : k = ⟨0, by simp [q0]⟩ := Fin.ext (by have := k.2; simp [q0] at this; omega)
            subst hk
            have h0 := congrArg (fun l => l[0]?) hf
            simpa [f0, q0] using h0
          subst hfeq
          exact mem_image_of_mem _ (mem_univ i)
        calc ((S.succSet w ρ η h 1).filter fun y => (0, 1) = e).card
            ≤ (S.succSet w ρ η h 1).card := card_filter_le _ _
          _ ≤ ((univ : Finset (Fin (4 + 4))).image _).card := card_le_card hsub
          _ ≤ (univ : Finset (Fin (4 + 4))).card := card_image_le
          _ = (1 + 1) ^ 0 * 8 ^ 1 := by simp
      · have hempty : S.succSet w ρ η h q = ∅ := by
          ext y
          unfold ReqSys.succSet
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, S]
          rintro ⟨hq', _, _, hf⟩
          have hlen := congrArg List.length hf
          simp only [List.length_ofFn, List.length_cons, List.length_nil, zero_add] at hlen
          omega
        simp [hempty]
    · intro w _ r
      have h1 : 1 ≤ Probe2A5.zWord P Zfam w := (hAt V P.GS (fun v => P.GS_degree_le v)).1 _
      have he : (1 : ℝ) ≤ Real.exp (1 * (r : ℝ)) := Real.one_le_exp (by positivity)
      have hc : (evCnt ({(0, 1)} : Finset (ℕ × ℕ)) r : ℝ) ≤ 1 := by
        exact_mod_cast (card_filter_le _ _).trans (by simp)
      nlinarith
    · intro w _ τ ν hν r
      have hkl : 0 ≤ SCProb.kl ν (fun _ => 1) :=
        SCProb.kl_nonneg_of_le ν (fun _ => 1) hν.1 (fun _ => zero_le_one) hν.2.2
          (by rw [hν.2.1]; simp)
      have hzw : 0 ≤ Probe2A5.zWord P Zfam w := Probe2A5.zWord_nonneg P hAt w
      have hbi : 0 ≤ Probe2A5.biasBare P w := Probe2A5.biasBare_nonneg P w
      have h0 : ∑ σ : Unit, ν σ * (evCnt (∅ : Finset (ℕ × ℕ)) r : ℝ) = 0 := by simp [evCnt]
      rw [h0]
      exact mul_nonneg (by positivity) (add_nonneg hkl (add_nonneg hzw hbi))
    · exact ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
    · intro g Bd _ _ _ hBd
      refine ⟨MeasureTheory.integrable_dirac (by simp), ?_⟩
      rw [MeasureTheory.integral_dirac]
      simpa using hBd ()
    · intro w r
      exact measurable_const
  · intro B hB w ρ η h
    let j0 : Fin t := ⟨0, ht⟩
    let i0 : Fin (4 + 4) := 0
    let q0 : Fin (Qlen + 1) := ⟨1, Nat.lt_succ_of_le hQ⟩
    let x0 : ReqLab Qlen d := ⟨q0, fun _ => 0⟩
    have hlist : List.ofFn x0.2 = [(0 : Fin (d + 2))] := by
      change List.ofFn (fun _ : Fin 1 => (0 : Fin (d + 2))) = [0]
      rw [List.ofFn_succ, List.ofFn_zero]
    have hpos : (0 : ℝ) < 1 / (B : ℝ) ^ (x0.1 : ℕ) := by positivity
    unfold ReqSys.reqCount
    refine lt_of_lt_of_le hpos ?_
    refine le_trans ?_ (single_le_sum
      (fun j _ => sum_nonneg fun i _ => sum_nonneg fun x _ => by positivity) (mem_univ j0))
    refine le_trans ?_ (single_le_sum
      (fun i _ => sum_nonneg fun x _ => by positivity) (mem_univ i0))
    refine single_le_sum (f := fun x : ReqLab Qlen d => 1 / (B : ℝ) ^ (x.1 : ℕ))
      (fun x _ => by positivity) ?_
    simp only [mem_filter, mem_univ, true_and, hlist, S]
    refine ⟨le_rfl, ?_, rfl, trivial⟩
    simp only [List.mem_singleton]
    intro hlast
    have hval := congrArg Fin.val hlast
    simp at hval

end CritFPTAS.RD14L.N
