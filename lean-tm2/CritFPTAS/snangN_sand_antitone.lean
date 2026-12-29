import CritFPTAS.SCAngSSM

/-!
# SC-ANG node `sand_antitone` (obligation `snang`)

Node proof of the frozen statement `CritFPTAS.SCAng.sand_antitone` (`SCAngNodes.lean` l. 176,
frozen v2, sha256 `dcc81a52…a1cfa1` of `SCAngNodes.lean`; design log `reports/SCANG-design.md`
§12.5, §13.3). `may_assume`: none; no hypotheses added.

Proof: the one-step nesting `sand_nested` (`SCAngSSM`, `I_{n+1} ⊆ I_n` for `n ≥ 1`) makes
`n ↦ sandI d n` antitone on `{n | 1 ≤ n}` by Mathlib's `antitoneOn_nat_Ici_of_succ_le`
(`Set ℝ` ordered by `⊆`); apply it at `h ≤ h'`.

Reuse: `CritFPTAS.SCAng.sand_nested`, `CritFPTAS.SCAng.sandI` (SCAngSSM),
`antitoneOn_nat_Ici_of_succ_le` (Mathlib `Order/Monotone/Basic`). Nothing new is defined.
-/

open CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **Antitone sandwich** (node `sand_antitone`). G6 check (Z5): "Also `f_y^0 ∈ I_{L+b} ⊂ I_b`."
WI §2: "the intervals are nested, `I_{h+1}⊂I_h`." For all `1 ≤ h ≤ h'`, `I_{h'} ⊆ I_h`. -/
theorem sand_antitone {d : ℕ} (hd : 2 ≤ d) {h h' : ℕ} (hh : 1 ≤ h) (hhh : h ≤ h') :
    sandI d h' ⊆ sandI d h :=
  antitoneOn_nat_Ici_of_succ_le (f := sandI d) (k := 1) (fun _ hn => sand_nested hd hn)
    hh (le_trans hh hhh) hhh

/-- The frozen statement of `sand_antitone`, verbatim, under the workflow name. -/
theorem sand_antitone_proof {d : ℕ} (hd : 2 ≤ d) {h h' : ℕ} (hh : 1 ≤ h) (hhh : h ≤ h') :
    sandI d h' ⊆ sandI d h :=
  sand_antitone hd hh hhh

end CritFPTAS.SCAng.N
