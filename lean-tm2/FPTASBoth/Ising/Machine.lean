import FPTASBoth.Ising.Program
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer

/-! Transfer the computed Ising algorithm to finite-alphabet TM2. -/
open Turing Turing.MultiTapeTM
namespace FPTASBoth.Ising
variable {Δ : ℕ}

theorem fptas_of_rawInsert (hΔ : 3 ≤ Δ)
    (h : ComputableInPolyTime (rawInsert hΔ) (encQuery Δ) encRat) : FPTAS Δ := by
  refine ⟨algorithm Δ, (algorithm_poly hΔ h).exists_tm2ComputableInPolyTime, ?_⟩
  intro n G inst β m hd hb hm
  exact algorithm_correct G β m hΔ hd hb hm

theorem target_of_rawInsert
    (h : ∀ Δ : ℕ, ∀ hΔ : 3 ≤ Δ,
      ComputableInPolyTime (rawInsert hΔ) (encQuery Δ) encRat) : UltimateTarget :=
  fun Δ hΔ => fptas_of_rawInsert hΔ (h Δ hΔ)

theorem target_of_markedTable
    (h : ∀ Δ : ℕ, ∀ hΔ : 3 ≤ Δ,
      ComputableInPolyTime (markedTable hΔ) (encQuery Δ) encMarkedMix) : UltimateTarget :=
  target_of_rawInsert fun Δ hΔ => rawInsert_poly_of_markedTable hΔ (h Δ hΔ)

namespace DP

theorem target_of_row
    (h : ∀ Δ : ℕ, ∀ hΔ : 3 ≤ Δ,
      Realize encRowJob (rowInput hΔ) encMix (rowResult hΔ)) :
    UltimateTarget :=
  target_of_markedTable fun Δ hΔ => markedTable_of_row hΔ (h Δ hΔ)

theorem target_of_pair
    (h : ∀ Δ : ℕ, ∀ hΔ : 3 ≤ Δ,
      Realize encPair (pairInput hΔ) encMix (pairResult hΔ)) :
    UltimateTarget :=
  target_of_row fun Δ hΔ => row_of_pair hΔ (h Δ hΔ)

theorem target_of_iteration
    (h : ∀ Δ : ℕ, ∀ hΔ : 3 ≤ Δ,
      Realize encIterInput (iterInput hΔ) encMix (iterResult hΔ)) :
    UltimateTarget :=
  target_of_pair fun Δ hΔ => pair_of_iteration hΔ (h Δ hΔ)

end DP

theorem finite_machine (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ M : TM2ComputableInPolyTime encInput encRat (algorithm Δ),
      ∀ k, Finite (M.tm.Γ k) :=
  (program Δ hΔ).exists_tm2ComputableInPolyTime

theorem machine : UltimateTarget := by
  intro Δ hΔ
  refine ⟨algorithm Δ, finite_machine Δ hΔ, ?_⟩
  intro n G inst β m hd hb hm
  exact algorithm_correct G β m hΔ hd hb hm

#print axioms finite_machine
#print axioms machine
end FPTASBoth.Ising
