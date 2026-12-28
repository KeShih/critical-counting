import CritFPTAS.SCCubeDefsDet

/-!
# sncube round-1 node RHO-MOMENT: proof (`rho_moment_node`)

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10 (node 6, `rho_moment`,
`SCCubeDet.lean:201`, no `may_assume`).  **Sorry-free.**  Imports only the sorry-free definitions
module `SCCubeDefsDet` (never the skeleton `SCCubeDet`).

Source (`proof/projection.md:145`): "Let `ρ_q` be independent complex variables with `Eρ_q = 1,
Eρ_q^j = 0` for all integers `j ≥ 2`"; (`projection.md:167`): "In the expectation one may multiply
every used output by its `ρ_q`, allowing diagonal terms to choose coordinates freely, since any
repetition has expectation zero."

Proof.  Independence of the phases (`rhoAvg_prod`, proved in `SCCubeDefsDet`) with
`h q z = z ^ m q` gives `E ∏_q ρ_q^{m_q} = ∏_q Σ_k p_k W_k^{m_q}`.  Each factor is a single-phase
moment of order `m_q ≤ Σ_q m_q ≤ N` (`Finset.single_le_sum`): it is `1` for `m_q = 0`
(`PhaseLaw.sum_one`), `1` for `m_q = 1` (`PhaseLaw.mean_one`) and `0` for `2 ≤ m_q ≤ N`
(`PhaseLaw.moments_zero`) — this is `N_rho_moment.moment_eq`.  The product is then `1` if every
`m_q ≤ 1` (`Finset.prod_eq_one`) and `0` otherwise (`Finset.prod_eq_zero`).

Declarations.
* `N_rho_moment.moment_eq` (helper): the single-phase moment `Σ_k p_k W_k^j` for `j ≤ N`.
* `rho_moment_node`: the template signature (`plan/SCCubeNodeTemplates.lean`), consumed by the
  assembly `sncubeFinal`.
* `rho_moment_proof`: the same statement under the name requested by the round-1 task; its type is
  verbatim the frozen `rho_moment` (`SCCubeDet.lean:201`).

No hypotheses beyond those of the frozen statement.
-/

namespace CritFPTAS.SCCube

open Finset MeasureTheory

section Det

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]

namespace N_rho_moment

/-- The single-phase moment of order `j ≤ N` under a `PhaseLaw`: `E W^j = 1` for `j ≤ 1` and
`E W^j = 0` for `2 ≤ j ≤ N`. -/
theorem moment_eq {K N : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (hlaw : PhaseLaw K N p W)
    (j : ℕ) (hj : j ≤ N) :
    ∑ k, (p k : ℂ) * W k ^ j = if j ≤ 1 then 1 else 0 := by
  rcases Nat.lt_or_ge j 2 with h | h
  · rw [if_pos (by omega)]
    interval_cases j
    · simp only [pow_zero, mul_one]
      rw [← Complex.ofReal_sum, hlaw.sum_one, Complex.ofReal_one]
    · simpa only [pow_one] using hlaw.mean_one
  · rw [if_neg (by omega)]
    exact hlaw.moments_zero j h hj

end N_rho_moment

/-- **Node RHO-MOMENT**, template form (`plan/SCCubeNodeTemplates.lean`): for a monomial of total
degree at most `N`, `E ∏_q ρ_q^{m_q}` is `1` if no coordinate repeats and `0` otherwise. -/
theorem rho_moment_node {K N : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (hlaw : PhaseLaw K N p W)
    (m : Q → ℕ) (hm : ∑ q, m q ≤ N) :
    rhoAvg p W (fun ρ => ∏ q, ρ q ^ m q) = if ∀ q, m q ≤ 1 then 1 else 0 := by
  have hle : ∀ q, m q ≤ N := fun q =>
    le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ q)) hm
  calc rhoAvg p W (fun ρ => ∏ q, ρ q ^ m q)
      = ∏ q, ∑ k, (p k : ℂ) * W k ^ m q := rhoAvg_prod p W (fun q z => z ^ m q)
    _ = ∏ q, (if m q ≤ 1 then (1 : ℂ) else 0) :=
        Finset.prod_congr rfl fun q _ => N_rho_moment.moment_eq p W hlaw (m q) (hle q)
    _ = if ∀ q, m q ≤ 1 then 1 else 0 := by
        split_ifs with h
        · exact Finset.prod_eq_one fun q _ => if_pos (h q)
        · obtain ⟨q, hq⟩ := not_forall.1 h
          exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

/-- **Node RHO-MOMENT** (`projection.md:145`: "Let `ρ_q` be independent complex variables with
`Eρ_q = 1, Eρ_q^j = 0` for all integers `j ≥ 2`"; `projection.md:167`: "In the expectation one may
multiply every used output by its `ρ_q`, allowing diagonal terms to choose coordinates freely, since
any repetition has expectation zero."): for a monomial of total degree at most `N`,
`E ∏_q ρ_q^{m_q}` is `1` if no coordinate repeats and `0` otherwise.  (Type verbatim the frozen
`rho_moment`, `SCCubeDet.lean:201`.) -/
theorem rho_moment_proof {K N : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (hlaw : PhaseLaw K N p W)
    (m : Q → ℕ) (hm : ∑ q, m q ≤ N) :
    rhoAvg p W (fun ρ => ∏ q, ρ q ^ m q) = if ∀ q, m q ≤ 1 then 1 else 0 :=
  rho_moment_node p W hlaw m hm

end Det

end CritFPTAS.SCCube
