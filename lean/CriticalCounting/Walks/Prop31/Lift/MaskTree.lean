import CriticalCounting.Walks.Prop31.Lift.Tree
import CriticalCounting.Walks.Prop31.Lift.Mask

/-!
# Walks Prop 3.1, lane L6: lifted masks summed over a prefix tree (blueprint B2 S6.8, second part)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 495):

> The squared perturbations summed over prefixes with weights `P(p)` cost at most `C α² b(s̄)`.

Blueprint B2 S6.8: `Σ_p P(p) ‖(J̃_{v_p} − J_{v_p}) u‖² ≤ 4 α² (G s̄)(x) ‖u‖²`, from (eq:J) and S6.9,
under `α √(s̄(z)) ≤ 1`; by R-B2 (S6.8 MINOR) the smallness and the coverage bound are only needed at
`z ∈ S_*` (the last vertex of a live prefix lies in the current vertex set).

## Main statement

`mask_prefix_sum`: for the concrete instance (`sysOf`), a directed start `st` at `x`, any prior `D`
and any `s̄ : V → ℝ≥0` dominating the coverage mass `Σ_j ℙ[z ∈ D_j]` with `α √(s̄(z)) ≤ 1` on `S_*`:
`Σ_{p ∈ Tree(st)} P(p) ‖(J̃^σ_{v_p} − J_{v_p}) u‖² ≤ 4 α² (Σ_z G(x,z) s̄(z)) ‖u‖²`, both signs.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.HardCore.Walk Asg

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The last vertex of a prefix (`st.x` on a dead prefix, never used). -/
def vEnd (st : HState V d) (p : Pref d) : V := ((P.runF st p.1 p.2).map HState.x).getD st.x

lemma vEnd_spec {st : HState V d} {p : Pref d} (hp : p ∈ prefTree P st) :
    (P.runF st p.1 p.2).map HState.x = some (vEnd P st p) ∧ vEnd P st p ∈ st.S ∨
      ¬ P.Good st := by
  by_cases hg : P.Good st
  · left
    simp only [prefTree, mem_sigma, mem_filter, mem_univ, true_and] at hp
    rcases h : P.runF st p.1 p.2 with _ | s'
    · rw [h] at hp; simp at hp
    · refine ⟨by simp [vEnd, h], ?_⟩
      have hgood := P.runF_good hg p.1 p.2 h
      have hsub : s'.S ⊆ st.S := by
        have hL := (runF_isSome_iff P st.S st.x st.inc p.2).1
          (show (P.runF ⟨st.S, st.x, st.inc⟩ p.1 p.2).isSome by
            show (P.runF st p.1 p.2).isSome; rw [h]; rfl)
        have hrun := runF_of_live P hL
        have h' : P.runF ⟨st.S, st.x, st.inc⟩ p.1 p.2 = some s' := h
        rw [hrun] at h'
        obtain ⟨β, -, hβ⟩ := Option.map_eq_some_iff.mp h'
        rw [← hβ]; exact sdiff_subset
      simp only [vEnd, h, Option.map_some, Option.getD_some]
      exact hsub hgood.1
  · exact Or.inr hg

/-- **(eq:J) summed over a prefix tree** (B2 S6.8 + S6.9). -/
theorem mask_prefix_sum (hinj : PortInj P) {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
    {σ : Fin m → Dart V d} {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}
    {st : HState V d} {u₀ : V} (hst : DirStart P Sst st u₀) {α : ℝ} (hα : 0 < α) (s : ℕ)
    (D : Finset V) (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) (sg : Sgn) (u : Asg (Supp ρ) → ℂ) :
    ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 *
        nrm2 (rhoS ρ) s (fun a => lift (rhoS ρ) α s sg
          (mask (sysOf P Sst ℓ σ q ρ).Dw D (vEnd P st p)) u a
          - mulF (mask (sysOf P Sst ℓ σ q ρ).Dw D (vEnd P st p)) u a)
      ≤ 4 * α ^ 2 * (∑ z, green (Geom.onSet G Sst) d st.x z * sbar z) * nrm2 (rhoS ρ) s u := by
  have hSsub : st.S ⊆ Sst := by rw [hst.2.2]; exact erase_subset u₀ Sst
  have hgood : P.Good st := hst.1
  have hu := nrm2_nonneg (rhoS_pos ρ) s u
  have he : (Real.exp 1 - 1) ^ 2 ≤ 4 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
    nlinarith
  -- termwise (eq:J)
  have hterm : ∀ p ∈ prefTree P st, Hist.mu P st p.1 p.2 *
      nrm2 (rhoS ρ) s (fun a => lift (rhoS ρ) α s sg
        (mask (sysOf P Sst ℓ σ q ρ).Dw D (vEnd P st p)) u a
        - mulF (mask (sysOf P Sst ℓ σ q ρ).Dw D (vEnd P st p)) u a)
      ≤ (4 * α ^ 2 * nrm2 (rhoS ρ) s u) * (Hist.mu P st p.1 p.2 * sbar (vEnd P st p)) := by
    intro p hp
    have hz : vEnd P st p ∈ Sst := by
      rcases vEnd_spec P hp with h | h
      · exact hSsub h.2
      · exact absurd hgood h
    have h := mask_perturb_lin (rhoS_pos ρ) hα s (sysOf P Sst ℓ σ q ρ).Dw D (vEnd P st p)
      (hcov _ hz) (hsmall _ hz) sg u
    have hmu := Hist.mu_nonneg P st p.1 p.2
    have h2 : ((Real.exp 1 - 1) * (α * √(sbar (vEnd P st p)))) ^ 2
        ≤ 4 * α ^ 2 * sbar (vEnd P st p) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hs0 _)]
      have := mul_nonneg (sq_nonneg α) (hs0 (vEnd P st p))
      nlinarith
    calc Hist.mu P st p.1 p.2 * nrm2 (rhoS ρ) s _
        ≤ Hist.mu P st p.1 p.2 * (((Real.exp 1 - 1) * (α * √(sbar (vEnd P st p)))) ^ 2 *
            nrm2 (rhoS ρ) s u) := mul_le_mul_of_nonneg_left h hmu
      _ ≤ Hist.mu P st p.1 p.2 * ((4 * α ^ 2 * sbar (vEnd P st p)) * nrm2 (rhoS ρ) s u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hu) hmu
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  suffices hsum : ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * sbar (vEnd P st p)
      ≤ ∑ z, green (Geom.onSet G Sst) d st.x z * sbar z by
    calc 4 * α ^ 2 * nrm2 (rhoS ρ) s u * ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 *
          sbar (vEnd P st p)
        ≤ 4 * α ^ 2 * nrm2 (rhoS ρ) s u * ∑ z, green (Geom.onSet G Sst) d st.x z * sbar z :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  -- regroup by the last vertex and use S6.9
  have hre : ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * sbar (vEnd P st p)
      = ∑ z, sbar z * ∑ p ∈ prefTree P st,
          (if (P.runF st p.1 p.2).map HState.x = some z then Hist.mu P st p.1 p.2 else 0) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hv : (P.runF st p.1 p.2).map HState.x = some (vEnd P st p) := by
      rcases vEnd_spec P hp with h | h
      · exact h.1
      · exact absurd hgood h
    rw [sum_eq_single (vEnd P st p)]
    · rw [if_pos hv]; ring
    · intro z _ hz; rw [if_neg (by rw [hv]; exact fun h => hz (Option.some_injective _ h).symm)]
      ring
    · intro h; exact absurd (mem_univ _) h
  rw [hre]
  refine sum_le_sum fun z _ => ?_
  rw [mul_comm (green _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (tree_count P hinj hst z) (hs0 z)

end CriticalCounting.Walks.Prop31.Lift
