import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12
import CritFPTAS.CA1V2_P12_alt_codex_Layer
import CritFPTAS.CA1V2_P12_alt_codex_Pay

/-!
# P12. Aggregate estimate for a normalized profile

The count of recipes retains one offset per degree beyond the first
degree of each word. At a fixed recipe the three slots determine the
decorated split. The replay estimate uses a stage for each unfinished
word and each join, saving the last stage on every preceding D word.
These three bounds are combined before summing the profile prices.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open AH ReadoutAsm CA2
set_option maxHeartbeats 1200000
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => Engine.model (kit Q L₀ p x)

theorem spinBound (hr : 1 ≤ p.R) : SpinBound p x hd Q ε h := by
  intro w η a k l G ht z hz b ha I n hc hf hp he hk
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨hm,hn,hs⟩ := replay_cap L₀ p x hd hr hg w η ha hc hf hp hk (by omega)
  rw [he] at hm hs
  refine le_trans ?_ (pay hd ε h Q hz hm)
  have hpos : 0 ≤ routeCount hd Q ε h k z := by
    unfold routeCount recipeBase gapPrice
    positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hs (norm_nonneg _) (by positivity))
    (by positivity)

/-- The aggregate bound includes every occurrence in the D9 fibre. -/
theorem profileBound (hr : 1 ≤ p.R) : P12.ProfileBound p x hd Q ε h :=
  profile_of_spin p x hd Q ε h hr (spinBound hd Q ε h p x hr)

/-- The selected R18 field for every admissible instance. -/
theorem out.r18_proof (hx : OK (L₀).K ε p x) :
    RD12L.R18Shape (M₀).base (L₀).K.Cε ε :=
  P12.r18_of_profiles p x hd Q ε h hx.1 (profileBound hd Q ε h p x hx.1)

alias r18_proof := out.r18_proof

end CritFPTAS.CA1V2J.P12.altCodex
end
