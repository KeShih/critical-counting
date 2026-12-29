import CritFPTAS.CA1V2_P16K3_ETilt

/-! Keep the extra padding factor when summing over static and N16A rows. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.PredSq
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open altAgy altAgy.W2 altAgyR2
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

theorem tilted_slot (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hTube : D0.tube hd ε h * ETilt.base hd ε h ≤ 1 / 2)
    (j : Fin x.t) (s : Fin d) :
    let L₀ := plan hd Q ε h
    ∑ xI ∈ (emptyPredPlaced hd Q ε h p x w).filter
        (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s),
      Real.exp (2 * D0.small hd ε * (ETilt.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      ETilt.series hd ε h * n16ASumConst hd ε h * L₀.K.ρu *
        (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
          altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
  classical
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  have ht1 : 1 ≤ x.t := by omega
  set Sjs := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s)
  set R := D4.depth x w j.val s
  -- Every `xI ∈ Sjs` has terminal row term either `.static` or `.n16A r` (`r < R`)
  have hterm_mem : ∀ xI ∈ Sjs,
      xI.2.recd.base.rows.getLast?.map RowD.term = some .static ∨
      ∃ r < R, xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r) := by
    intro xI hxI
    obtain ⟨hmem, htm, hts⟩ := mem_filter.mp hxI
    obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
    obtain ⟨_, _, _, j0, front, q_back, _, _, _, _, _, _, _, htm0, _, _, _, hqb, hIeq⟩ :=
      optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec (isOptForePart_of_isPredPart hpred)
    have hj0 : j0 = j.val := htm0.symm.trans htm
    have hrows_list : xI.2.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hrows_list, List.getLast?_append_of_ne_nil _ (by simp)]
    simp only [List.getLast?_singleton, Option.map_some]
    rw [hj0, hts] at hqb
    rcases hqb with rfl | ⟨r, hr_lt, rfl⟩ | ⟨r, _, hqe⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr_lt, rfl⟩
    · exfalso
      have hqb_pred : isPredRow q_back := hpred.2 q_back (by
        rw [hIeq, emit_nil_recd, rows_project_eq']; simp)
      rw [hqe] at hqb_pred
      rcases hqb_pred.2.2 with ⟨_, h1 | ⟨_, h2⟩⟩ | ⟨h3, _⟩
      · cases h1
      · cases h2
      · cases h3
  have hsplit_S :
      ∑ xI ∈ Sjs, Real.exp (2 * D0.small hd ε * (ETilt.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      (∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some .static),
          Real.exp (2 * D0.small hd ε * (ETilt.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖) +
      ∑ r ∈ range R,
        ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
          Real.exp (2 * D0.small hd ε * (ETilt.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
    sum_le_filter_add_range_filter Sjs (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term)
      (some .static) R (fun r => some (.n16A r)) _ (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hterm_mem
  have hS_hyp (t_back : CTerm) :
      ∀ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some t_back),
        xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
        [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
        [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
        isOptForePart (plan hd Q ε h) p x xI.2 ∧
        xI.2.recd.base.tmark = j.val ∧
        xI.2.recd.base.tslot = s ∧
        xI.2.recd.base.rows.getLast?.map RowD.term = some t_back := by
    intro xI hxI
    obtain ⟨hxSjs, htb⟩ := mem_filter.mp hxI
    obtain ⟨hmem, htm, hts⟩ := mem_filter.mp hxSjs
    obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
    exact ⟨hidx, hsp, hdec, isOptForePart_of_isPredPart hpred, htm, hts, htb⟩
  obtain ⟨hstat_dir, hn16A_dir⟩ := foreTerm_dir_le hd Q ε h p x ht1 w hw η j s
  have hst_bd := ETilt.pad_slot_le hd Q ε h p x hr ht w η a hu hzv hTube j s .static
    _ (hS_hyp .static)
  dsimp only at hst_bd
  simp only [foreTermKappa, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hst_bd
  have hst_bd' :
      ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some .static),
        Real.exp (2 * D0.small hd ε * (ETilt.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      ETilt.series hd ε h * (plan hd Q ε h).K.ρu *
        (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
          Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) :=
    hst_bd.trans (mul_le_mul_of_nonneg_left hstat_dir
      (mul_nonneg (ETilt.series_nn hd ε h) (D0.tube_pos hd ε h).le))
  have hδW : 0 < (D0.stops hd ε h).δW := by
    change 0 < D0.levelRate hd / 16; linarith [D0.levelRate_pos hd]
  have hq_lt : Real.exp (-((D0.stops hd ε h).δW / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h16_each (r : ℕ) :
      ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
        Real.exp (2 * D0.small hd ε * (ETilt.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      ETilt.series hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) *
        (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r := by
    have hbd := ETilt.pad_slot_le hd Q ε h p x hr ht w η a hu hzv hTube j s (.n16A r)
      _ (hS_hyp (.n16A r))
    dsimp only at hbd
    have hmul := hbd.trans (mul_le_mul_of_nonneg_left (hn16A_dir r)
      (mul_nonneg (mul_nonneg (ETilt.series_nn hd ε h) (D0.tube_pos hd ε h).le)
        (Real.exp_pos _).le))
    refine hmul.trans ?_
    have hexp_le : Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
        Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) ≤
        Real.exp (D0.tube hd ε h) * (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have ht_le := tube_le_deltaW_half hd ε h
      simp only [foreTermKappa, Nat.cast_add, Nat.cast_one]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith only [mul_le_mul_of_nonneg_right ht_le hr0]
    have hnn := mul_nonneg (mul_nonneg (ETilt.series_nn hd ε h) (D0.tube_pos hd ε h).le)
      (altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j))
    calc ETilt.series hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
            (Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) * altNamed.Wone hd Q ε h p x w η (Fin.rev j))
        = (ETilt.series hd ε h * (plan hd Q ε h).K.ρu * altNamed.Wone hd Q ε h p x w η (Fin.rev j)) *
            (Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
              Real.exp (-((D0.stops hd ε h).δW * (r : ℝ)))) := by ring
      _ ≤ (ETilt.series hd ε h * (plan hd Q ε h).K.ρu * altNamed.Wone hd Q ε h p x w η (Fin.rev j)) *
            (Real.exp (D0.tube hd ε h) * (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r) :=
          mul_le_mul_of_nonneg_left hexp_le hnn
      _ = _ := by ring
  have h16_sum :
      ∑ r ∈ range R,
        ∑ xI ∈ Sjs.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
          Real.exp (2 * D0.small hd ε * (ETilt.pad hd ε xI.2.recd.base : ℝ)) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      ETilt.series hd ε h * (plan hd Q ε h).K.ρu *
        (Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) := by
    refine (sum_le_sum fun r _ => h16_each r).trans ?_
    rw [← Finset.mul_sum]
    have hgeo := geom_sum_le_inv (Real.exp_pos _).le hq_lt R
    have hnn : 0 ≤ ETilt.series hd ε h * (plan hd Q ε h).K.ρu * Real.exp (D0.tube hd ε h) *
        altNamed.Wone hd Q ε h p x w η (Fin.rev j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (ETilt.series_nn hd ε h) (D0.tube_pos hd ε h).le)
        (Real.exp_pos (D0.tube hd ε h)).le) (altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j))
    exact (mul_le_mul_of_nonneg_left hgeo hnn).trans (le_of_eq (by ring))
  refine hsplit_S.trans ((add_le_add hst_bd' h16_sum).trans ?_)
  have hW_nn := altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j)
  have hB_nn := altAgyR2.bStat_nonneg hd Q ε h p x w η (Fin.rev j)
  have hO_nn := mul_nonneg (ETilt.series_nn hd ε h) (D0.tube_pos hd ε h).le
  have hM1 : 1 + Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹ ≤
      n16ASumConst hd ε h := le_max_left _ _
  have hM2 : Real.sqrt (altAgyR2.statConst hd ε h) ≤ n16ASumConst hd ε h := le_max_right _ _
  calc ETilt.series hd ε h * (plan hd Q ε h).K.ρu *
          (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) +
        ETilt.series hd ε h * (plan hd Q ε h).K.ρu *
          (Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
          altNamed.Wone hd Q ε h p x w η (Fin.rev j)
      = ETilt.series hd ε h * (plan hd Q ε h).K.ρu *
          ((1 + Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
              altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by ring
    _ ≤ ETilt.series hd ε h * (plan hd Q ε h).K.ρu *
          (n16ASumConst hd ε h * altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            n16ASumConst hd ε h * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hO_nn
        · exact mul_le_mul_of_nonneg_right hM1 hW_nn
        · exact mul_le_mul_of_nonneg_right hM2 hB_nn
    _ = _ := by ring

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.PredSq
end
