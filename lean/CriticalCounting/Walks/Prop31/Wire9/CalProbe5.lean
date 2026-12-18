import CriticalCounting.Walks.Prop31.Wire9.CalProbe4

/-!
# Walks Prop 3.1, lane L17 (Wire9): the markers at the continuation nodes (B4.2.7 + B4.3.2)

Paper (§9.3): "On the diagonal event `Π = 1`, failure has combined mass at least `4λ_0` by
(eq:neutral). Probes reaching `v` at or before first failure cost at most `τ_0` per recursion by
the stopping rule. On either recursion the remaining first failures have mass at most a constant
times (eq:markers)."

Blueprint B4.2.7 (L11 `failure_ge_of_child_b`: `λ₀ = 1/(64 d b²)`, `R₀ ≥ 4 decayDen·b² + 1`),
B4.3.2 (`probe_fail`), L14 `markers_of_fail`.

## Main statement
**`hmark_cont`**: at every nonstopped node `y ≠ []` and every `ω` with `Π(ω) = 1`,
`1 ≤ c_M (M₀(y) + Σ_{z∈S_*} K(y_s,z) J_z(ω))` with `c_M = 2(d+1)/λ₀ = 128 d (d+1) b²`, given
`τ₀ ≤ λ₀/4`. This is the input `hmark` of `rb_tree` / `rb_ctx` / `hRB_of` (window `W = R₀ + 1`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Away CriticalCounting.Walks.Prop31.Predict

/-- `λ₀ = 1/(64 d b²)` (B4.2.7). -/
def lam0 (d : ℕ) (b : ℝ) : ℝ := 1 / (64 * d * b ^ 2)

/-- The marker constant `c_M = 2(d+1)/λ₀`. -/
def cM0 (d : ℕ) (b : ℝ) : ℝ := 2 * (d + 1) / lam0 d b

lemma lam0_pos {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) : 0 < lam0 d b := by
  unfold lam0; have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

lemma cM0_nonneg {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) : 0 ≤ cM0 d b := by
  unfold cM0; have := lam0_pos hd hb; positivity

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

lemma fail_nonneg (hd : 0 < d) (st : HState V d) (R : ℕ) : 0 ≤ fail P st R := by
  unfold fail; have := Hist.sum_mu_le_one P st hd R; linarith

lemma chRes_erase (W : Finset V) (β : Option (Dart V d)) (i : Fin d) (v : V) :
    chRes P (W.erase v) β i = (chRes P W β i).erase v := by
  ext z; simp only [chRes, mem_sdiff, mem_erase]; tauto

namespace Ctx'

variable (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ)

/-- **The markers at every nonstopped continuation node** (B4.2.7 + B4.3.2). -/
theorem hmark_cont (hd : 2 ≤ d) (hinj : PortInj P) (hτ1 : c0.τ₀ ≤ 1) (hst : c0.st.S ⊆ Sst)
    (hstG : P.Good c0.st) {u₀ : V} (hS0 : c0.st.S = Sst.erase u₀) (hu₀ : u₀ ∈ c0.D)
    {qj : V} (hq : P.nbr (σ j).1 (σ j).2 = some qj) (hqD : qj ∈ c0.D)
    (hp : p ∈ prefTree P c0.st) (ho : (ctxOf σ ρ c0 p j).oC P χ t)
    (hb : 0 < c0.b) (hR : 4 * AngularLoss.decayDen d * c0.b ^ 2 + 1 ≤ c0.R₀)
    (hτl : c0.τ₀ ≤ lam0 d c0.b / 4) :
    ∀ y, tstop P (ctxOf σ ρ c0 p j) χ t y = false → y ≠ [] →
      ∀ a, piN P (ctxOf σ ρ c0 p j) χ t (s := c0.s) y a = 1 →
        1 ≤ cM0 d c0.b * (M0c P Sst σ ρ c0 p j χ t c0.R₀ (c0.R₀ + 1) y + ∑ z ∈ Sst,
          kW P (ctxOf σ ρ c0 p j) χ t Sst c0.R₀ y z * maskS c0.Dw ∅ z c0.s a) := by
  classical
  intro y hns hy0 a hpi
  set c := ctxOf σ ρ c0 p j with hcdef
  set v := pEnd P c0.st p
  have hd0 : 0 < d := by omega
  obtain ⟨bt, hbt, hbR, hbv, hvR⟩ := nonstop_site P c χ t (wordOf y) y.length hτ1
    (not_cStop_of_tstop P c χ t hns le_rfl)
  have hbt' : tβ P c χ t y = some bt := hbt
  -- `Π = 1`
  unfold piN at hpi
  split_ifs at hpi with hcond
  swap; · exact absurd hpi zero_ne_one
  obtain ⟨hJ0, i, hi⟩ := hcond
  rw [hbt'] at hJ0
  have hU : bt.1 ∉ Asg.U c.Dw a.1 := by
    intro hU; simp [nJ, hU] at hJ0
  set W0 := tWf P c χ t y a.1
  have hbW0 : bt.1 ∈ W0 := by
    simp only [W0]; rw [tWf_eq]; exact mem_sdiff.2 ⟨hbR, hU⟩
  have hbW1 : bt.1 ∈ W0.erase v := mem_erase.2 ⟨hbv, hbW0⟩
  set Mk := M0c P Sst σ ρ c0 p j χ t c0.R₀ (c0.R₀ + 1) y + ∑ z ∈ Sst,
    kW P c χ t Sst c0.R₀ y z * maskS c0.Dw ∅ z c0.s a
  -- the two probe bounds
  have h0 := probe_fail P Sst σ ρ c0 p j χ t hd hinj hτ1 hst hstG hS0 hu₀ hq hqD hp ho c0.R₀ rfl y
    hns hy0 a hbt' W0 subset_rfl hbW0 (fun z hz => Or.inr hz)
  have h1 := probe_fail P Sst σ ρ c0 p j χ t hd hinj hτ1 hst hstG hS0 hu₀ hq hqD hp ho c0.R₀ rfl y
    hns hy0 a hbt' (W0.erase v) (erase_subset _ _) hbW1 (fun z hz => by
      by_cases hzv : z = v
      · exact Or.inl hzv
      · exact Or.inr fun h => hz (mem_erase.2 ⟨hzv, h⟩))
  -- the failure lower bound (B4.2.7)
  have hRreal : 4 * AngularLoss.decayDen d * c0.b ^ 2 + 1 ≤ (c0.R₀ : ℝ) := hR
  have hfar : ∃ κ : Bool, 1 / (2 * c0.b ^ 2) ≤ (PortNumbering.stAngle G (lamC d)
      (P.child ⟨if κ then W0.erase v else W0, bt.1, bt.2⟩ i) - yStar d) ^ 2 := by
    have e0 : PortNumbering.stAngle G (lamC d) (P.child ⟨W0, bt.1, bt.2⟩ i) =
        cY0 P c0.s (tWf P c χ t y) (tβ P c χ t y) i a := by
      rw [stAngle_child_res, hbt']; rfl
    have e1 : PortNumbering.stAngle G (lamC d) (P.child ⟨W0.erase v, bt.1, bt.2⟩ i) =
        cY1 P c0.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) i a := by
      rw [stAngle_child_res, hbt', chRes_erase]; rfl
    have hb2 : 0 < c0.b ^ 2 := by positivity
    by_contra hno
    push Not at hno
    have a0 := hno false
    have a1 := hno true
    simp only [Bool.false_eq_true, if_false, if_true] at a0 a1
    rw [e0] at a0; rw [e1] at a1
    have : 1 / c0.b ^ 2 = 1 / (2 * c0.b ^ 2) + 1 / (2 * c0.b ^ 2) := by field_simp; ring
    change 1 / c0.b ^ 2 < _ at hi
    linarith
  obtain ⟨κ, hκ⟩ := hfar
  have hlow := failure_ge_of_child_b P hd ⟨if κ then W0.erase v else W0, bt.1, bt.2⟩ i hb hRreal hκ
  rw [failureRate_eq P hd0] at hlow
  have hfail : 4 * lam0 d c0.b ≤ fail P ⟨W0, bt.1, bt.2⟩ c0.R₀ + fail P ⟨W0.erase v, bt.1, bt.2⟩ c0.R₀ := by
    have e4 : 4 * lam0 d c0.b = 1 / (16 * d * c0.b ^ 2) := by
      unfold lam0; have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have : c0.b ≠ 0 := hb.ne'
      field_simp; ring
    rw [e4]
    have f0 := fail_nonneg P hd0 ⟨W0, bt.1, bt.2⟩ c0.R₀
    have f1 := fail_nonneg P hd0 ⟨W0.erase v, bt.1, bt.2⟩ c0.R₀
    cases κ
    · simp only [Bool.false_eq_true, if_false] at hlow
      unfold fail; unfold fail at f0 f1; linarith
    · simp only [if_true] at hlow
      unfold fail; unfold fail at f0 f1; linarith
  exact markers_of_fail (lam0_pos hd hb) hfail hτl h0 h1

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
