import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [STAT-AZUMA] `stat_azuma` (PROVED)

Proves `StatAzumaStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:259–260`, `proof/chain.md:66`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset AH SCProb

/-- Sub-Gaussian concentration for the stationary two-state chain (`proof/sparse.md:259–260`, `proof/chain.md:66`). -/
theorem stat_azuma_proof {d : ℕ} (hd : 2 ≤ d) (hKer : StatKerBridgeStmt d)
    (hDoob : StatCouplingDoobStmt d) (hYoung : YoungGeomSqStmt) : StatAzumaStmt d := by
  intro t h C hC0 hbd s
  let Cnat : ℕ → ℝ := fun k => if hk : k < t then C ⟨k, hk⟩ else 0
  have hCnat0 : ∀ k, 0 ≤ Cnat k := fun k => by
    dsimp only [Cnat]; split_ifs with hk
    · exact hC0 ⟨k, hk⟩
    · exact le_rfl
  have hbd' : ∀ (I : Fin t → Bool) (l : Fin t) (b : Bool), |h (Function.update I l b) - h I| ≤ Cnat l.1 :=
    fun I l b => by
      dsimp only [Cnat]; rw [dif_pos l.isLt]; exact hbd I l b
  let c : ℕ → ℝ := fun l => ∑ k ∈ range (t - l), (AH.pd d) ^ k * Cnat (l + k)
  have hinc : ∀ v : List Bool, v.length < t → ∀ a : Bool,
      |CriticalCounting.HardCore.Walk.Entropy.ex (statKer d) (t - (v.length + 1)) (v ++ [a])
          (fun l => h (SCProb.seqOfList false l)) -
        CriticalCounting.HardCore.Walk.Entropy.ex (statKer d) (t - v.length) v
          (fun l => h (SCProb.seqOfList false l))| ≤ c v.length :=
    fun v hv a => hDoob t h Cnat hCnat0 hbd' v hv a
  have haz := SCProb.azuma_doob hKer.1 (fun l => h (SCProb.seqOfList false l)) t c s hinc
  rw [hKer.2 t h] at haz
  have hL : CriticalCounting.HardCore.Walk.Entropy.ex (statKer d) t []
      (fun v => Real.exp (s * (h (SCProb.seqOfList false v) - statChainExp d t h))) =
      statChainExp d t (fun I => Real.exp (s * (h I - statChainExp d t h))) :=
    hKer.2 t (fun I => Real.exp (s * (h I - statChainExp d t h)))
  rw [hL] at haz
  refine haz.trans (Real.exp_le_exp.2 ?_)
  have hp0 : 0 ≤ AH.pd d := by unfold AH.pd; positivity
  have hp1 : AH.pd d < 1 := by
    unfold AH.pd
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_one (by linarith)]; linarith
  have hy := hYoung t (AH.pd d) Cnat hp0 hp1 hCnat0
  have h1p : 1 - AH.pd d = qd d := by linarith [AH.pd_add_qd (d := d) (by omega)]
  rw [h1p] at hy
  have hsum : ∑ l ∈ range t, Cnat l ^ 2 = ∑ l : Fin t, C l ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Cnat, l.isLt]
  rw [hsum] at hy
  have hsq : 0 ≤ s ^ 2 := sq_nonneg s
  nlinarith

end N
end SCSparseEmit
end CritFPTAS
