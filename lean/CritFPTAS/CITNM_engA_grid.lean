import CritFPTAS.CITNM_engCM_time

/-!
# Engine-A output grids for CN-M2

`engA_grid` exposes the grid invariant proved inside `EngA.N.engA_size_le` (`engaN_engA_size_le.lean:
170`), rather than only its resulting `sizeQ` bound.  This is the value-grid input needed by
`hc_herdM_time_le`.  Searches found no exported theorem with this conclusion.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.CG

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS CritFPTAS.EngA CritFPTAS.CITN CritFPTAS.CITNM

/-- Engine A's value is on `1 / (D*(L*M)^s*(D*D^s)*D)`. -/
theorem engA_grid {U X : Type} [DecidableEq U] [DecidableEq X] [Fintype U]
    (I : Inst U X) (start : List (Rec U X)) (D M : ℕ) (hv : I.Valid D start) :
    OnGrid (D * (I.L * M) ^ I.s * (D * D ^ I.s) * D) 1 (engA I M start) := by
  have hstart : ∀ c ∈ start, OnGrid D 1 c.m ∧ 0 ≤ c.m ∧ OnGrid D 1 c.w := fun c hc =>
    ⟨(hv.start_m c hc).1, (hv.start_m c hc).2, hv.start_w c hc⟩
  obtain ⟨g1, g2, g3⟩ :=
    N.engA_size_le_runFrom_inv @EngA.step_grid I D M hv.wt_grid I.s 0 D D start hstart hv.mass_le
  by_cases hz : (I.L * M) ^ I.s = 0
  · have hnil : runFrom I M 0 I.s start = [] := by
      rw [hz, mul_zero] at g3
      exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 g3)
    have e0 : engA I M start = 0 := by simp only [engA, hnil, List.map_nil, List.sum_nil]
    rw [e0]
    exact OnGrid.zero.mono zero_le_one
  · have hD : 0 < D := hv.D_pos
    have hLM : 0 < (I.L * M) ^ I.s := Nat.pos_of_ne_zero hz
    set G := D * (I.L * M) ^ I.s * (D * D ^ I.s) * D with hGdef
    have hG : 0 < G := by positivity
    have hterm : ∀ c ∈ runFrom I M 0 I.s start,
        OnGrid G 1 (c.m * c.w * I.fin c.u) ∧ |c.m * c.w * I.fin c.u| ≤ c.m := by
      intro c hc
      obtain ⟨hm, hm0, hw⟩ := g1 c hc
      have hf := hv.fin_grid c.u
      refine ⟨by simpa using (hm.mul hw).mul hf, ?_⟩
      have hw1 : |c.w| ≤ 1 := by obtain ⟨_, _, h⟩ := hw; exact_mod_cast h
      have hf1 : |I.fin c.u| ≤ 1 := by obtain ⟨_, _, h⟩ := hf; exact_mod_cast h
      rw [abs_mul, abs_mul, abs_of_nonneg hm0]
      exact (mul_le_of_le_one_right (mul_nonneg hm0 (abs_nonneg _)) hf1).trans
        (mul_le_of_le_one_right hm0 hw1)
    obtain ⟨⟨z, hzG⟩, hb⟩ := N.engA_size_le_sum_grid I.fin (runFrom I M 0 I.s start) hterm
    exact ⟨z, hzG, hb.trans (by exact_mod_cast g2)⟩

/-- The avoidance probability is on the letter grid. -/
theorem avoid_grid {U X : Type} [DecidableEq U] [DecidableEq X] [Fintype U]
    (I : Inst U X) (F : List X) (u : U) (r : ℕ) : OnGrid (I.L ^ r) 1 (avoid I F u r) := by
  obtain ⟨h1, h2, -⟩ := EngA.avoidRow_inv I F u r
  obtain ⟨z, hz, -⟩ := OnGrid.list_sum (D := I.L ^ r) (B := 1)
    (l := (avoidRow I F u r).map Prod.snd) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (h1 p hp).1)
  have h0 : 0 ≤ ((avoidRow I F u r).map Prod.snd).sum := List.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (h1 p hp).2
  refine ⟨z, hz, ?_⟩
  unfold avoid
  rw [abs_of_nonneg h0]
  exact_mod_cast h2

end CritFPTAS.CITNM.CG
