import CritFPTAS.SCB25KDefs
import CritFPTAS.SCB25KN_p4_clause4_of_copies

/-!
# SC-B25 K-layer node `p4_percopy` (`combination.md:94–103`)

Per-copy `(B30)` (frozen `target_b30`, as `B30Main`), PREDX on `DelOpt` (frozen `target_predX` (i), as
`PredXMain`) and the absorbed required weights give `P4Hyps` clause 4 through `p4_clause4_of_copies`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real
open CritFPTAS.SC.Phi

/-- Proof of node `p4_percopy` (`combination.md:94–103`). -/
theorem p4_percopy_proof {d m t : ℕ} (K : PhiConst2) (Gn : UnivGen d) (Pi : Finset ℕ)
    {g Ddeg : ℕ} {Cpi Cmk χ η α ξ ξL : ℝ} (hχ : 0 ≤ χ) (hη : 0 ≤ η)
    (hb30 : B30Main d g Ddeg Cpi Cmk χ η α ξ ξL) (hPX : PredXMain K Gn t Pi)
    (MD : DecModel d m t) (L : MD.Lst) {Sel : Type} [Fintype Sel] (Wsel : Sel → ℂ)
    (c : Sel → CopyB30 d) (linRe E : ℝ)
    (hcL : MD.cL L = ∑ s, Wsel s * (c s).M.Zopt α (c s).Del)
    (hc : ∀ s, (c s).Hyps g Ddeg Cpi Cmk η α ξ ξL E ∧ (c s).PredXLink K Gn t Pi ∧
      (c s).linSum.re ≤ linRe)
    (hw : 0 ≤ MD.wL L)
    (hXf : Real.sqrt (MD.wL L) * ∑ s, ‖Wsel s‖ *
        Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ)) ≤
      Xf MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L))
    (hXt : Real.sqrt (MD.wL L) * ∑ s, ‖Wsel s‖ *
        Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ)) ≤
      Xt MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L)) :
    MD.wL L * ‖MD.cL L‖ ^ 2 ≤ Real.exp (2 * linRe + 2 * χ * E) *
      Xf MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L) *
      Xt MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L) := by
  have hZ : ∀ s, ‖(c s).M.Zopt α (c s).Del‖ ≤ Real.exp (linRe + χ * E) *
      Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ)) := by
    intro s
    obtain ⟨hH, hX, hlin⟩ := hc s
    obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23⟩ := hH
    obtain ⟨hLoc, hOU, hOV, hinj, hdel, hsupp, hXo⟩ := hX
    have hDel : ∀ C ∈ (c s).Del, ((c s).M.sys.supp C ∩ (c s).X).Nonempty := by
      intro C hC
      obtain ⟨hmem, hinv⟩ := hdel C hC
      obtain ⟨i, hi⟩ := hPX (c s).filt (c s).ostar hLoc hOU hOV ((c s).itemOf C) hmem hinv
      rw [Finset.mem_inter] at hi
      obtain ⟨s1, hs1, he1⟩ := hsupp C i hi.1
      obtain ⟨s2, hs2, he2⟩ := hXo i hi.2
      have hs : s1 = s2 := hinj (he1.trans he2.symm)
      exact ⟨s1, Finset.mem_inter.2 ⟨hs1, hs ▸ hs2⟩⟩
    have hb := hb30 (c s).M (c s).X (c s).Del (c s).Iso (c s).flip (c s).linSum (c s).remCyc
      (c s).remTerm (c s).remLink (c s).cLink (c s).W E (c s).Z (c s).nReq (c s).enlSum
      h1 h2 h3 h4 hDel h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
    refine hb.trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  set Mext := Real.exp (linRe + χ * E) with hMdef
  set Sc := ∑ s, ‖Wsel s‖ * Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ)) with hSc
  have hcLn : ‖MD.cL L‖ ≤ Mext * Sc := by
    rw [hcL]
    calc ‖∑ s, Wsel s * (c s).M.Zopt α (c s).Del‖
        ≤ ∑ s, ‖Wsel s * (c s).M.Zopt α (c s).Del‖ := norm_sum_le _ _
      _ = ∑ s, ‖Wsel s‖ * ‖(c s).M.Zopt α (c s).Del‖ := by simp only [norm_mul]
      _ ≤ ∑ s, ‖Wsel s‖ * (Mext * Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ))) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hZ s) (norm_nonneg _)
      _ = Mext * Sc := by
          rw [hSc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  have hM0 : 0 ≤ Mext := (Real.exp_pos _).le
  have hsw : 0 ≤ Real.sqrt (MD.wL L) := Real.sqrt_nonneg _
  have hf : Real.sqrt (MD.wL L) * ‖MD.cL L‖ ≤
      Mext * Xf MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L) :=
    calc Real.sqrt (MD.wL L) * ‖MD.cL L‖ ≤ Real.sqrt (MD.wL L) * (Mext * Sc) :=
          mul_le_mul_of_nonneg_left hcLn hsw
      _ = Mext * (Real.sqrt (MD.wL L) * Sc) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXf hM0
  have ht : Real.sqrt (MD.wL L) * ‖MD.cL L‖ ≤
      Mext * Xt MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L) :=
    calc Real.sqrt (MD.wL L) * ‖MD.cL L‖ ≤ Real.sqrt (MD.wL L) * (Mext * Sc) :=
          mul_le_mul_of_nonneg_left hcLn hsw
      _ = Mext * (Real.sqrt (MD.wL L) * Sc) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXt hM0
  have hMsq : Mext ^ 2 ≤ Real.exp (2 * linRe + 2 * χ * E) := by
    rw [hMdef, sq, ← Real.exp_add]
    exact le_of_eq (by ring_nf)
  exact p4_clause4_of_copies_proof MD L hw hM0 hMsq hf ht

end CritFPTAS.SCB25
