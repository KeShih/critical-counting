import CritFPTAS.CA1V2_P7K_S6_L

/-!
# CA-1 v2, P7K, Step 6, piece 6e. Forecast and stop rows at `v = 1` (`Z4One`)

On the support of the sample law, the collapsed forecast and stop rows are the stopping-law
averages of the (K3)/(K4) values of their slot: `P7.lawProbe` unfolds to the sum over the
threshold masks of `D8.atDepth` at the deformation `(stopped B, 1)`, and agy `z4_eval_at_one`
(CA1V2_P7_alt_agy_Z4.lean:520) evaluates each term (`z4_row`). The stop masks satisfy
`StopRootsOK` (agy `stopRootsOK_stopped`, CA1V2_P7_alt_agy_Z4.lean:101).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Z4
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem stat_iff (η : Ω L p x) {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d}
    (hp : D6.physical x w i = some (j, s₀)) :
    (D6.actual x w L (D6.observed x L p η.1).status).stat i = true ↔
      D6.weight x w i (some (j, s₀)) = 1 := by
  simp [D6.actual, D6.represent, hp]

open Classical in
/-- **One row of 6e.** -/
theorem z4_row (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    (η : Ω L p x) (e : List (Part d x.t)) (a : P7.Entry d) :
    collapsedVal L p x w η e a = z4Val L p x w η e a := by
  unfold z4Val
  cases hi : D6.index x a.1 a.2 with
  | none => simp only [collapsedVal, hi]
  | some i =>
    dsimp only
    cases hp : D6.physical x w i with
    | none => rfl
    | some js =>
      obtain ⟨j, s₀⟩ := js
      dsimp only
      cases hr : D4.slotRoot x w j s₀ with
      | none => rfl
      | some u₀ =>
        dsimp only
        split
        · rename_i hC
          obtain ⟨hrec, hnb, hch, ⟨hσ, hσ', hstat, hred⟩, hadj, hpre, hpre_adj, hn⟩ := hC
          obtain ⟨s, hs, hps⟩ := hrec
          have hj : a.2.1.pos = j := by
            rw [hp] at hps
            exact (Prod.mk.inj (Option.some.inj hps)).1.symm
          unfold collapsedVal
          rw [hi]
          dsimp only
          rw [if_pos ⟨s, hs, hps⟩, if_neg hnb]
          congr 1
          unfold P7.lawProbe
          refine Finset.sum_congr rfl fun B _ => ?_
          congr 1
          set areq : D8.Request x := ⟨w, a.1, changeInc L p x w η i a.2, i⟩ with hareq
          have hstop : SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk
              (D8.T0D (D8.slot x w i (capAt L p x w η i))) (D8.stopped L x areq B) :=
            P7.altAgy.stopRootsOK_stopped L x areq B
          have hiff := stat_iff L p x w η hp
          by_cases hpos : D8.possible L x areq
          · rw [if_pos hpos]
            have he : ∀ sp (v : ℂ), (some (D8.stopped L x areq B, (1 : ℂ)) : D8.Deform d) =
                some (sp, v) → v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk
                  (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i (capAt L p x w η i))) sp := by
              intro sp v hsv
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsv)
              exact ⟨rfl, hstop⟩
            obtain ⟨h1, h2, -⟩ := P7.altAgy.z4_eval_at_one L p x hd hK hb w a.1 i hp hr hadj hpre
              hpre_adj hn η hσ hσ' hstat hred _ he
            rcases hch with hf | hst
            · rw [if_pos hf]
              refine (h1 _ hf (by rw [← hj])).trans ?_
              unfold foreF
              by_cases hw1 : D6.weight x w i (some (j, s₀)) = 1
              · rw [if_pos (hiff.mpr hw1), if_pos hw1]
              · rw [if_neg (fun h => hw1 (hiff.mp h)), if_neg hw1]
                rfl
            · rw [if_neg (by rw [hst]; decide)]
              refine (h2 _ hst).trans ?_
              unfold stopF
              by_cases hw1 : D6.weight x w i (some (j, s₀)) = 1
              · rw [if_pos (hiff.mpr hw1)]
                simp only [hw1, if_true]
              · rw [if_neg (fun h => hw1 (hiff.mp h))]
                simp only [hw1, if_false]
                rfl
          · rw [if_neg hpos]
            have he : ∀ sp (v : ℂ), (none : D8.Deform d) = some (sp, v) → v = 1 ∧
                SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk
                  (D8.T0D (D8.slot x w i (capAt L p x w η i))) sp := by
              intro sp v hsv
              cases hsv
            obtain ⟨h1, h2, -⟩ := P7.altAgy.z4_eval_at_one L p x hd hK hb w a.1 i hp hr hadj hpre
              hpre_adj hn η hσ hσ' hstat hred _ he
            rcases hch with hf | hst
            · rw [if_pos hf]
              refine (h1 _ hf (by rw [← hj])).trans ?_
              unfold foreF
              by_cases hw1 : D6.weight x w i (some (j, s₀)) = 1
              · rw [if_pos (hiff.mpr hw1), if_pos hw1]
              · rw [if_neg (fun h => hw1 (hiff.mp h)), if_neg hw1]
                rfl
            · rw [if_neg (by rw [hst]; decide)]
              refine (h2 _ hst).trans ?_
              unfold stopF
              by_cases hw1 : D6.weight x w i (some (j, s₀)) = 1
              · rw [if_pos (hiff.mpr hw1)]
                simp only [hw1, if_true]
              · rw [if_neg (fun h => hw1 (hiff.mp h))]
                simp only [hw1, if_false]
                rfl
        · rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- **Piece 6e.** -/
theorem z4One_proof : Z4One hd Q ε h p x := by
  intro _ w _ r _ bs _ e _ a _ η
  have hK := (P6.grid hd Q ε h p x).2.1
  have hb : 2 ≤ (L₀).block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  exact z4_row _ p x w hd hK hb η e a

end Z4

end CritFPTAS.CA1V2J.P7K.S6
end
