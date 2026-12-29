import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `pushforward_v7_bern`: pushforward of the i.i.d. `(V7)` law to `Bernoulli(s)` (`proof/pivots.md:78,88`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset

/-- Pushforward of the i.i.d. `(V7)` coupling law along `ξ ↦ b ∘ ξ` equals `bernProd s` (`proof/pivots.md:78,88`). -/
theorem pushforward_v7_bern_proof : PushforwardV7BernStmt := by
  intro M N wt b s _hwt0 hwt1 hwtb f
  have hwt_eq : ∀ x : Bool, ∑ j : Fin N, (if b j = x then wt j else 0) = if x then s else 1 - s := by
    intro x
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsplit : ∑ j : Fin N, wt j =
          (∑ j : Fin N, if b j then wt j else 0) + ∑ j : Fin N, if b j = false then wt j else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases b j <;> simp
      linarith
    · simpa using hwtb
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Fin M → Bool)))
    (g := fun (ξ : Fin M → Fin N) => fun q => b (ξ q)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hfib : ∑ ξ ∈ univ.filter (fun ξ : Fin M → Fin N => (fun q => b (ξ q)) = β),
        indepLaw (fun _ => wt) ξ * f (fun q => b (ξ q)) =
      (∑ ξ ∈ univ.filter (fun ξ : Fin M → Fin N => (fun q => b (ξ q)) = β),
        indepLaw (fun _ => wt) ξ) * f β := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [(Finset.mem_filter.1 hξ).2]
  rw [hfib]
  congr 1
  have hprod : ∑ ξ ∈ univ.filter (fun ξ : Fin M → Fin N => (fun q => b (ξ q)) = β),
        indepLaw (fun _ => wt) ξ =
      ∑ ξ : Fin M → Fin N, ∏ q : Fin M, (if b (ξ q) = β q then wt (ξ q) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : (fun q => b (ξ q)) = β
    · rw [if_pos h]
      unfold indepLaw
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [if_pos (congrFun h q)]
    · rw [if_neg h]
      have hex : ∃ q : Fin M, b (ξ q) ≠ β q := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨q₀, hq₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ q₀) (if_neg hq₀)).symm
  rw [hprod, ← Fintype.prod_sum (fun q j => if b j = β q then wt j else 0)]
  unfold bernProd
  exact Finset.prod_congr rfl fun q _ => hwt_eq (β q)

end N
end SCV6
end CritFPTAS
