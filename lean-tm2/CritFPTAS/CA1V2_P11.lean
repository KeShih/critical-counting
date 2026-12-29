import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D9
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P10
import CritFPTAS.CA1V2_P20
import CritFPTAS.AHRDv2N_fold_hyps
import CritFPTAS.RD12LN_hom_sum

/-!
# CA-1 v2, P11. Auxiliary and implicit degrees

The fibre test in D9 fixes the original degree and pays for the whole
scheduled interval at each occurrence. P20 gives zero auxiliary degree
before the average over labels (CA1V2JA.lean:30–36,282–315).

The `out` interfaces retain P5's `h_paid` and `h_graded` for assembly.
P10 identifies the model pad with the clipped support of the schedule.
-/

namespace CritFPTAS.CA1V2J
open Finset AH AH.N ReadoutAsm CA2

set_option maxHeartbeats 900000
variable {d m : ℕ}

/-- The clipped pad injects into the integer interval of the schedule (readout.md:11). -/
private lemma pad_card_le {t H : ℕ} (a : SchedInterval t H) :
    (univ.filter fun i : Fin t => i.val ∈ a.times).card ≤ a.len := by
  calc
    _ ≤ a.times.card := card_le_card_of_injOn Fin.val
      (fun _ hi => (mem_filter.mp hi).2) Fin.val_injective.injOn
    _ = a.len := by simp [SchedInterval.times]

/-- Keep the cost bound alongside RD12's homogeneity result (readout.md:7,33). -/
private lemma sum_grades {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (δ : ι → ℕ × ℕ × ℕ) (z : ι → ℕ) (k len : ℕ)
    (hg : ∀ j ∈ s, (δ j).1 + (δ j).2.1 + (δ j).2.2 = k ∧ len ≤ z j) :
    ∀ μ ∈ (∑ j ∈ s, MvPolynomial.C (c j) * RD12L.d7Mono (δ j) (z j) 0 0).support,
      (uDeg μ = k ∧ μ 4 = 0 ∧ μ 5 = 0) ∧ len ≤ μ 3 := by
  intro μ hμ
  refine ⟨RD12L.N.hom_sum_proof s c δ z (fun _ => 0) (fun _ => 0) k
    (fun j hj => ⟨(hg j hj).1, rfl, rfl⟩) μ hμ, ?_⟩
  obtain ⟨j, hj, hterm⟩ := mem_biUnion.mp (MvPolynomial.support_sum hμ)
  have hm := AH.N2.fold_support_C_mul _ _ hterm
  rw [RD12L.N.d7Mono_eq] at hm
  obtain rfl := mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  simpa using (hg j hj).2

/-- Apply the bounds at list positions, retaining repeated histories
in the fibre (CA1V2_D9.lean:221–226). -/
private lemma coef_grades (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x) (n : Name L p x) :
    ∀ μ ∈ (coef Q L p x w ρ η n).support,
      (uDeg μ = (shape L p x n).1 ∧ μ 4 = 0 ∧ μ 5 = 0) ∧ (iv L p x n).len ≤ μ 3 := by
  have hg := D9.grades L p x n
  unfold coef
  generalize fiber L p x n = f at hg ⊢
  exact sum_grades (univ : Finset (Fin f.length))
    (fun j => D9.scalar Q L p x w η ρ n (f.get j))
    (fun j => (f.get j).intrinsic) (fun j => (f.get j).cost)
    (shape L p x n).1 (iv L p x n).len
    (fun j _ => ⟨(hg j).1, (hg j).2.1⟩)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => Engine.model (kit Q L₀ p x)

/-- The record is the unit or the label average. The terminal forecast
multiplies the implicit coefficient by a scalar (CA1V2JA.lean:47–73,282–286). -/
private lemma engine_grades {Q : Quadrature d m} {p : Par} {x : Instc d}
    (E : LocalKit Q p x) (Caux : ℕ) (h0 : E.E0) (hn : RD4L.FieldNames E.model)
    (hg : ∀ w ρ η n, ∀ μ ∈ (E.coef w ρ η n).support,
      (uDeg μ = (E.shape n).1 ∧ μ 4 = 0 ∧ μ 5 = 0) ∧ (E.iv n).len ≤ μ 3) :
    FieldAux E.model Caux ∧ RD12L.R18HomShape E.model.base := by
  refine ⟨?_, fun w ρ η n μ hμ => (hg w ρ η n μ hμ).1⟩
  intro w ρ η
  constructor
  · intro R μ hμ
    have hb : rd5i_E0 (book (avg p.B (E.delta w ρ η)) R) := by
      unfold book
      split
      · exact avg0 (h0 w ρ η)
      · exact rd5i_E0_one
    exact (hb μ hμ).le.trans (Nat.zero_le _)
  · intro n μ hμ
    change μ ∈ (E.weight w ρ η n).support at hμ
    unfold Engine.weight at hμ
    have hc := hg w ρ η n μ (AH.N2.fold_support_C_mul _ _ hμ)
    rw [((hn n).1 (E.iv n) rfl).1]
    exact ⟨hc.1.2.2, (pad_card_le (E.iv n)).trans hc.2⟩

private lemma model_grades (hx : OK (L₀).K ε p x) (hn : RD4L.FieldNames M₀) :
    FieldAux M₀ (L₀).K.Caux ∧ RD12L.R18HomShape (M₀).base := by
  exact engine_grades (kit Q L₀ p x) (L₀).K.Caux (degree_proof hd Q ε h p x hx) hn
    (coef_grades Q L₀ p x)

section
local notation "D₀" => make hd Q ε h p x

/-- The auxiliary field of the selected model (CA1V2JSelected.lean:157). -/
theorem out.aux_proof (hx : OK (L₀).K ε p x) (h_paid : Paid D₀) (h_graded : Graded D₀) :
    FieldAux M₀ (L₀).K.Caux := by
  exact (model_grades hd Q ε h p x hx (out.names_proof hd Q ε h p x hx h_paid h_graded)).1

/-- The homogeneity field of the selected model (CA1V2JSelected.lean:159). -/
theorem out.r18hom_proof (hx : OK (L₀).K ε p x) (h_paid : Paid D₀) (h_graded : Graded D₀) :
    RD12L.R18HomShape (M₀).base := by
  exact (model_grades hd Q ε h p x hx (out.names_proof hd Q ε h p x hx h_paid h_graded)).2

alias aux_proof := out.aux_proof
alias r18hom_proof := out.r18hom_proof

end
end CritFPTAS.CA1V2J
