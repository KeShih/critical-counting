import CritFPTAS.CA1V2_P16K3_ArrowProjectWire

/-! # Bounding one mode vector by its local slot prices

The time tilt occurs only at position zero. External coefficients can
vanish. They are multiplied into the measure before projection, and
factored out before applying the geometric estimate.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest P7K CritFPTAS.SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d k t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

def timeMarked (hd : 2 ≤ d) (ε η : ℝ) (b : CanonPart d t → ℝ)
    (i : Fin (k+1)) (u : CanonPart d t) :=
  (if i = 0 then Real.exp (η * (timeRadius hd ε u : ℝ)) else 1) * b u

theorem timeMarked_product (hd : 2 ≤ d) (ε η : ℝ) (b : CanonPart d t → ℝ)
    (u : Fin (k+1) → CanonPart d t) :
    ∏ i, timeMarked hd ε η b i (u i) =
      Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) * ∏ i, b (u i) := by
  unfold timeMarked
  rw [prod_mul_distrib]
  simp

theorem wire_profile_sq
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L p x I)
    (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (hπ : D.π = ArrowForest.step r)
    (piv : Λ → Fin x.t)
    (gap : Fin (k+1) → Λ → ℕ) (row : Fin (k+1) → Λ → D4.Inc d)
    (S : Fin x.t → Finset (Fin (k+1) → CanonPart d x.t))
    (hS : ∀ j, ∀ u ∈ S j, pivotAt j (u 0) ∧ Spine G k r u)
    (lab : (Fin (k+1) → CanonPart d x.t) → Fin (k+1) → Λ)
    (hlab : ∀ j, ∀ u ∈ S j, ∀ i, (node (u i)).1 = (piv (lab u i)).val ∧
      (u i).core.recd.base.Gst = gap i (lab u i) ∧
      ∀ q, Terminal (u i).core.recd q → S2w.unw q = row i (lab u i))
    (ε η : ℝ) (b : CanonPart d x.t → ℝ) (hb : ∀ u, 0 ≤ b u)
    (c : Fin (k+1) → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hA : ∀ j, ∀ ℓ ∈ (S j).image lab, ∀ i, ∀ q ∈ wireMenu L x w (piv (ℓ (D.π i))).val
      (firstPivot (piv (ℓ (D.π i))).val (gap (D.π i) (ℓ (D.π i))))
      (row (D.π i) (ℓ (D.π i))) (row i (ℓ i)),
      ∑ u ∈ (slot (S j) lab ℓ i).filter (fun u => Terminal u.core.recd q),
        timeMarked hd ε η b i u ≤ c i * D.μ i (ℓ i) * D.A i (ℓ i) (ℓ (D.π i)) / 2) :
    ∑ j, (∑ u ∈ S j, Real.exp (η * (timeRadius hd ε (u 0) : ℝ)) * ∏ i, b (u i))^2 ≤
      (∏ i, c i)^2 * ∑ j, (∑ z ∈ univ.filter (fun z => piv z = j),
        D.μ 0 z * (D.pin 0 z).massOn ℓ₀ univ)^2 := by
  let E := {D with μ := fun i y => c i * D.μ i y}
  have hE : E.Pos := ⟨fun i y => mul_nonneg (hc i) (hD.1 i y),hD.2⟩
  have he (ℓ : Fin (k+1) → Λ) : cost E ℓ = (∏ i, c i) * cost D ℓ := by
    unfold cost
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => mul_assoc _ _ _
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (sum_nonneg fun u _ => mul_nonneg (Real.exp_pos _).le
    (prod_nonneg fun _ _ => hb _)) ?_ _
  rw [← grouped_mass,mul_sum]
  simp_rw [← he]
  rw [grouped_mass E ℓ₀,← one_mul (∑ z ∈ univ.filter (fun z => piv z = j),
    E.μ 0 z * (E.pin 0 z).massOn ℓ₀ univ)]
  refine project_wire_pivot hd hr hg G hG E hE ℓ₀ r hπ piv j gap row
    (S j) (hS j) lab (hlab j) _ 1 (fun _ => timeMarked hd ε η b) zero_le_one ?_ ?_ (hA j)
  · intro _ _ i u _
    unfold timeMarked
    exact mul_nonneg (by split <;> positivity) (hb u)
  · intro u _
    rw [one_mul,timeMarked_product]

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
