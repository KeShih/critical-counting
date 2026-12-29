import CritFPTAS.SCAngSSM

/-!
# SC-ANG node `critSSMGen_tc_full` (obligation `snang`, round 1)

Proof of the frozen statement `CritFPTAS.SCAng.critSSMGen_tc_full` (`SCAngNodes.lean:232`, frozen v2,
sha256 `dcc81a52…` of `SCAngNodes.lean`, design log `reports/SCANG-design.md` §12.5, §13.3) from the
frozen statement `critSSMGen_tc_cmp` (`SCAngNodes.lean:214`), taken as the explicit hypothesis
`H_critSSMGen_tc_cmp` (node-file convention of `reports/SCANG-design.md` §13.2;
`may_assume = [critSSMGen_tc_cmp]`).

Proof: the comparison tree of arms.md (A5) ("with the earlier obstructions replaced by the fixed
point") is built inside the proof. The evaluator `critSSMGen_tc_full_ev S y k γ` is `y_*` at every
node with a prefix in `S` (a stopped node), `y γ` at an unstopped node when `k = 0`, and the critical
angular recursion `F_{λ_c}` of the values `k - 1` levels below otherwise. The comparison tree is
`y' γ := ev S y (R - |γ|) γ`. It is a critical angle tree of depth `R` (`critSSMGen_tc_full_tree`):
on a stopped row every child is stopped (`List.IsPrefix.trans`, `List.prefix_append`) and
`y_* = F_{λ_c}(y_*, …, y_*)` (`amF_eq_angF`, `am_F_const`, as in `isAngTree_const`); on an unstopped
row the recursion holds by definition (`R - |γ| = (R - |γ ++ [i]|) + 1`); the depth-`R` values are
`y_* ∈ [0, A₀]` (`am_y0_nonneg`, `am_y0_le_A0`) or `y γ ∈ [0, A₀]` (hypothesis). At the unstopped
depth-`R` nodes `y' = y` by definition. The frozen `critSSMGen_tc_cmp` applied to `y`, `y'`, `S`
gives the conclusion with the same constant `C`. The edge case `[] ∈ S` needs no special treatment.

Reused (no new infrastructure): `CritFPTAS.SCAng.IsAngTree`, `CritFPTAS.SCAng.amF_eq_angF`
(`SCAngSSM`), `CritFPTAS.am_F_const`, `CritFPTAS.am_y0_nonneg`, `CritFPTAS.am_y0_le_A0`
(`AngularMax`), `CritFPTAS.lamc_pos`, `CriticalCounting.angF` (previous project),
`List.IsPrefix.trans`, `List.prefix_append` (core).

Remaining hypothesis: only `H_critSSMGen_tc_cmp`, which is verbatim the frozen statement
`critSSMGen_tc_cmp` (arms.md (A5), TC given the comparison tree), discharged at assembly
(`snangFinal`).
-/

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

open Classical in
/-- The evaluator of the comparison tree (helper of node `critSSMGen_tc_full`): `y_*` at nodes with a
prefix in `S`; otherwise `y γ` after `0` further levels, and the critical angular recursion of the
children evaluated with `k` further levels after `k + 1` levels. -/
private noncomputable def critSSMGen_tc_full_ev {d : ℕ} (S : Finset (List (Fin d)))
    (y : List (Fin d) → ℝ) : ℕ → List (Fin d) → ℝ
  | 0, γ => if ∃ σ ∈ S, σ <+: γ then am_y0 d else y γ
  | k + 1, γ => if ∃ σ ∈ S, σ <+: γ then am_y0 d else
      CriticalCounting.angF (lamc d) (fun i => critSSMGen_tc_full_ev S y k (γ ++ [i]))

private lemma critSSMGen_tc_full_ev_stop {d : ℕ} {S : Finset (List (Fin d))}
    {y : List (Fin d) → ℝ} {γ : List (Fin d)} (h : ∃ σ ∈ S, σ <+: γ) (k : ℕ) :
    critSSMGen_tc_full_ev S y k γ = am_y0 d := by
  cases k <;> rw [critSSMGen_tc_full_ev, if_pos h]

private lemma critSSMGen_tc_full_ev_zero {d : ℕ} {S : Finset (List (Fin d))}
    {y : List (Fin d) → ℝ} {γ : List (Fin d)} (h : ¬ ∃ σ ∈ S, σ <+: γ) :
    critSSMGen_tc_full_ev S y 0 γ = y γ := by
  rw [critSSMGen_tc_full_ev, if_neg h]

private lemma critSSMGen_tc_full_ev_succ {d : ℕ} {S : Finset (List (Fin d))}
    {y : List (Fin d) → ℝ} {γ : List (Fin d)} (h : ¬ ∃ σ ∈ S, σ <+: γ) (k : ℕ) :
    critSSMGen_tc_full_ev S y (k + 1) γ =
      CriticalCounting.angF (lamc d) (fun i => critSSMGen_tc_full_ev S y k (γ ++ [i])) := by
  rw [critSSMGen_tc_full_ev, if_neg h]

/-- The comparison tree `γ ↦ ev S y (R - |γ|) γ` is a critical angle tree of depth `R`. -/
private lemma critSSMGen_tc_full_tree {d : ℕ} (hd : 2 ≤ d) (R : ℕ) (y : List (Fin d) → ℝ)
    (S : Finset (List (Fin d)))
    (hleaf : ∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) :
    IsAngTree d R (fun _ => lamc d) (fun γ => critSSMGen_tc_full_ev S y (R - γ.length) γ) := by
  refine ⟨fun _ _ => (lamc_pos hd).le, fun _ _ => le_rfl, fun γ hγ => ?_, fun γ hγ => ?_,
    fun γ hγ => ?_⟩
  · -- the recursion: `R - |γ| = (R - |γ ++ [i]|) + 1`
    have hk : R - γ.length = (R - (γ.length + 1)) + 1 := by omega
    simp only [List.length_append, List.length_singleton]
    rw [hk]
    by_cases hs : ∃ σ ∈ S, σ <+: γ
    · -- stopped row: every child is stopped, and `y_* = F_{λ_c}(y_*, …, y_*)`
      have hch : ∀ i : Fin d,
          critSSMGen_tc_full_ev S y (R - (γ.length + 1)) (γ ++ [i]) = am_y0 d := fun i => by
        obtain ⟨σ, hσ, hp⟩ := hs
        exact critSSMGen_tc_full_ev_stop ⟨σ, hσ, hp.trans (List.prefix_append γ [i])⟩ _
      simp only [hch]
      rw [critSSMGen_tc_full_ev_stop hs, ← amF_eq_angF, am_F_const hd]
    · -- unstopped row: by definition
      rw [critSSMGen_tc_full_ev_succ hs]
  · -- leaves, lower end
    rw [hγ, Nat.sub_self]
    by_cases hs : ∃ σ ∈ S, σ <+: γ
    · rw [critSSMGen_tc_full_ev_stop hs]; exact am_y0_nonneg d
    · rw [critSSMGen_tc_full_ev_zero hs]
      exact (hleaf γ hγ fun σ hσ hp => hs ⟨σ, hσ, hp⟩).1
  · -- leaves, upper end
    rw [hγ, Nat.sub_self]
    by_cases hs : ∃ σ ∈ S, σ <+: γ
    · rw [critSSMGen_tc_full_ev_stop hs]; exact am_y0_le_A0 hd
    · rw [critSSMGen_tc_full_ev_zero hs]
      exact (hleaf γ hγ fun σ hσ hp => hs ⟨σ, hσ, hp⟩).2

/-- **TC, full form**, from `critSSMGen_tc_cmp` (SPINCORE M-3 "the tree comparison"). arms.md (A5):
"With the earlier obstructions replaced by the fixed point, the undetermined depth-`R` inputs change
the answer by at most `C/√R` by critical angular contraction. Restore the original obstruction inputs
up to depth `R`. … Hence the change is at most `C√Pr(obstruction by R)`." The conclusion is verbatim
the frozen statement `CritFPTAS.SCAng.critSSMGen_tc_full`; the hypothesis `H_critSSMGen_tc_cmp` is
verbatim the frozen statement `CritFPTAS.SCAng.critSSMGen_tc_cmp`. -/
theorem critSSMGen_tc_full_proof
    (H_critSSMGen_tc_cmp : ∀ {d : ℕ}, 2 ≤ d →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y y' : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
        PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
        IsAngTree d R (fun _ => lamc d) y' →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
        (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
        (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
          |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) +
            am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length))
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := by
  obtain ⟨C, hC, hcmp⟩ := H_critSSMGen_tc_cmp hd
  refine ⟨C, hC, fun R y S hS hSR hrec hleaf hSv => ?_⟩
  refine hcmp R y (fun γ => critSSMGen_tc_full_ev S y (R - γ.length) γ) S hS hSR
    (critSSMGen_tc_full_tree hd R y S hleaf) hrec (fun γ hγ hs => ?_) hSv
  show y γ = critSSMGen_tc_full_ev S y (R - γ.length) γ
  rw [hγ, Nat.sub_self, critSSMGen_tc_full_ev_zero fun ⟨σ, hσ, hp⟩ => hs σ hσ hp]

/-- The same theorem under the node-file name of `reports/SCANG-design.md` §13.2 (`N.<node>`), used
by the assembly `snangFinal` (§13.4). -/
theorem critSSMGen_tc_full
    (H_critSSMGen_tc_cmp : ∀ {d : ℕ}, 2 ≤ d →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y y' : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
        PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
        IsAngTree d R (fun _ => lamc d) y' →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
        (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
        (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
          |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) +
            am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length))
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) :=
  critSSMGen_tc_full_proof H_critSSMGen_tc_cmp hd

end CritFPTAS.SCAng.N
