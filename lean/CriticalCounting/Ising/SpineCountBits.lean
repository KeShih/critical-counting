import CriticalCounting.Ising.SpineCount
import CriticalCounting.Ising.SpineOracleOutput
import CriticalCounting.Ising.SpineRunBits

/-!
# Storage of the actual rational counting result

Here all upper bounds are fixed by the input arrays, the degree and
the requested accuracy. The auxiliary layer certificates are not
inputs to the counting program. The zero-port branch returns one.

Integration notes (review 2026-12-13). Bounds the reduced denominator and numerator of `count`'s output only; intermediate values and time are not bounded.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-count-bits (sha256 fe61e2ac...); rechecked here.
-/

open Finset
namespace CriticalCounting.Ising.Spine.Plan.RunCost
open PortEvents.RationalPort.FiniteGraph Physical.Rational

def orderCap (Δ N : ℕ) {E : Type} [Fintype E] (q : E → ℚ) (η : ℚ) (k : ℕ) :=
  let d := tiltDen Δ
  let H := requested η
  Output.cap Δ N (countMain Δ k N d H) (capIndex k N d H) k q (1 / (d:ℚ))

noncomputable def orderLimit (Δ k : ℕ) :=
  Output.sizeLimit k (1 / (tiltDen Δ : ℚ))

variable {v b Δ : ℕ}
  (l r : Fin b → Fin v) (q : Fin b → ℚ) (pf ps : Fin b → Fin Δ)
  (hinj : Function.Injective ((graph l r q).endPort pf ps))
  (h3 : 3 ≤ Δ) (ε : ℚ) (hε : 0 < ε)

local notation "Port" => Fin v × Fin Δ
local notation "N" => Fintype.card (Fin v × Fin Δ)
local notation "Root" => graph l r q
local notation "ρ" => ratioQ Δ
local notation "K" => depth (Δ-1) N ε ρ
local notation "η₀" => localError K N ε ρ
local notation "dom" => enumeration v Δ

theorem actual_order (η : ℚ) (he : 0 < η) (U : Finset Port) (p : Port) (k : ℕ) :
    Price (component l r q pf ps hinj h3 η he U p (k+1))
      (orderCap Δ N q η k) (orderLimit Δ k) := by
  unfold component
  rw [Nat.add_sub_cancel]
  exact Output.oracle_cap Root pf ps U p (order v b Δ) (by omega) hinj q
    (layout v b Δ) dom (enumeration_full v Δ) (order_injective v b Δ) h3 k η he

theorem actual_price :
    Price (count l r q pf ps hinj h3 ε hε)
      ((∏ k ∈ range K, orderCap Δ N q η₀ k)^N)
      ((1 + ∑ k ∈ range K, orderLimit Δ k)^N) := by
  unfold count
  split
  next hn =>
    have he := localError_pos K hn hε (ratioQ_pos h3)
    have hl : List.length dom = N := by simp [enumeration,Fintype.card_prod]
    have h := run (a := orderCap Δ N q η₀) (b := orderLimit Δ) (component l r q pf ps hinj h3 η₀ he) K univ dom
      (enumeration_nd v Δ) (fun x _ => mem_univ x)
      (fun U p _ k _ => actual_order l r q pf ps hinj h3 η₀ he U p k)
    rw [hl] at h
    exact h
  next hn =>
    have hz : N = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz,pow_zero,pow_zero]
    exact one

theorem actual_fields :
    (count l r q pf ps hinj h3 ε hε).den ≤
        (∏ k ∈ range K, orderCap Δ N q η₀ k)^N ∧
    ((count l r q pf ps hinj h3 ε hε).num.natAbs : ℝ) ≤
        (1 + ∑ k ∈ range K, orderLimit Δ k)^N *
        (((∏ k ∈ range K, orderCap Δ N q η₀ k)^N : ℕ) : ℝ) :=
  fields (actual_price l r q pf ps hinj h3 ε hε)

end CriticalCounting.Ising.Spine.Plan.RunCost
