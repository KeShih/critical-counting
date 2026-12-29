import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b23_switch_union_len` (`SCPlaceN_b23_switch_union_len`)

Proves `SCPlace.N.b23_switch_union_len` verbatim (`placement.md:67`, reusing root `Probe2Layout.la_spec`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset Real

private lemma card_routeE {n : ℕ} (z : SC.Proj.Pos n) : (SC.Proj.routeE z).card = z.length := by
  unfold SC.Proj.routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < z.length := Finset.mem_range.mp ha
  have hb' : b < z.length := Finset.mem_range.mp hb
  have hlen := congrArg List.length hab
  simp only [List.length_take, Nat.min_eq_left (by omega : a + 1 ≤ z.length),
    Nat.min_eq_left (by omega : b + 1 ≤ z.length)] at hlen
  omega

/-- Concrete `switchUnionLen` bounds: `m ≥ m₀` and `m ≥ (1 - ω) h - (4 Bbuf + 5 + L)` (`placement.md:67`). -/
theorem b23_switch_union_len_proof {n : ℕ} (L Bbuf h : ℕ) (hL : 1 ≤ L) (ω : ℝ) (hω0 : 0 ≤ ω)
    (hω1 : ω < 1) (J : ℕ → Fin (n + 1)) (Γ : List (SC.Proj.Pos n)) :
    SC.Proj.unionLen Γ ≤ SCShort.switchUnionLen L Bbuf ω h J Γ ∧
    (1 - ω) * (h : ℝ) - ((4 * Bbuf + 5 + L : ℕ) : ℝ) ≤
      (SCShort.switchUnionLen L Bbuf ω h J Γ : ℝ) := by
  set a := SCShort.switchRoute L Bbuf ω h J
  have h1 : SC.Proj.unionLen Γ ≤ SCShort.switchUnionLen L Bbuf ω h J Γ := by
    unfold SCShort.switchUnionLen SC.Proj.unionLen
    exact Finset.card_le_card Finset.subset_union_right
  have h2 : a.length ≤ SCShort.switchUnionLen L Bbuf ω h J Γ := by
    rw [← card_routeE a]
    unfold SCShort.switchUnionLen SC.Proj.unionLen
    exact Finset.card_le_card Finset.subset_union_left
  have halen : a.length = Probe2Layout.la L (Probe2Layout.lamK ω h Bbuf) := by
    simp [a, SCShort.switchRoute, SC.Proj.k4a, SC.Phi.K4.chainPath]
  refine ⟨h1, ?_⟩
  have h2R : (Probe2Layout.la L (Probe2Layout.lamK ω h Bbuf) : ℝ) ≤
      (SCShort.switchUnionLen L Bbuf ω h J Γ : ℝ) := by
    rw [← halen]; exact_mod_cast h2
  have hlb : (1 - ω) * (h : ℝ) - ((4 * Bbuf + 5 + L : ℕ) : ℝ) ≤
      (Probe2Layout.la L (Probe2Layout.lamK ω h Bbuf) : ℝ) := by
    by_cases hlam : 1 ≤ Probe2Layout.lamK ω h Bbuf
    · have hspec := (Probe2Layout.la_spec hL hlam).2
      unfold Probe2Layout.la
      unfold Probe2Layout.lamK at hspec ⊢
      push_cast at hspec ⊢
      linarith
    · push Not at hlam
      unfold Probe2Layout.lamK at hlam
      have hnn : (0 : ℝ) ≤ (Probe2Layout.la L (Probe2Layout.lamK ω h Bbuf) : ℝ) :=
        Nat.cast_nonneg _
      push_cast
      linarith
  exact hlb.trans h2R

end CritFPTAS.SCPlace.N
