import CriticalCounting.Walks.Prop31.Lift.Lemma41
import CriticalCounting.Walks.Prop31.Lift.Crude
import CriticalCounting.Walks.Prop31.Lift.MaskTree
import CriticalCounting.Walks.Prop31.Transport.Hilb

/-!
# Walks Prop 3.1, lane L6: all of §6 (lift to difference coordinates; Lemma 4.1 from Prop 6.1)

Aggregator of the lane-L6 modules (blueprint B2 §§2, 3, 5), plus the bridge between the weighted
space `ℋ_s` used here and lane L4's weighted `ℓ²` model (`Transport.nsq`, `Transport.ip`), so that
§§7–9 can use Lemma 7.1 on `ℋ_s` without transport:

* `nrm2_eq_nsq`: `nrm2 ρ s u = Transport.nsq (wS ρ s) u` with `wS ρ s a = π(a) 1[|T(a)| ≤ s]`;
* `ip_eq_ip`: `ip ρ s w v = Transport.ip (wS ρ s) w v`.

Headline: `lemma41_of_prop61 : 2 ≤ d → Prop61 d → ∀ O open ⊇ [0,A₀]^d, Scale.I41 d O`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open Asg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- The weights of `ℋ_s` on all assignments: `π(a)` on `𝒜_s`, `0` outside. -/
def wS (ρ : ∀ j, Ω j → ℝ) (s : ℕ) : Asg Ω → ℝ := fun a => if sz a ≤ s then wt ρ a else 0

lemma nrm2_eq_nsq (ρ : ∀ j, Ω j → ℝ) (s : ℕ) (u : Asg Ω → ℂ) :
    nrm2 ρ s u = Transport.nsq (wS ρ s) u := by
  rw [nrm2, Transport.nsq, As, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  simp only [wS]; split_ifs <;> simp

lemma ip_eq_ip (ρ : ∀ j, Ω j → ℝ) (s : ℕ) (w v : Asg Ω → ℂ) :
    ip ρ s w v = Transport.ip (wS ρ s) w v := by
  rw [ip, Transport.ip, As, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  simp only [wS]; split_ifs <;> simp

end CriticalCounting.Walks.Prop31.Lift
