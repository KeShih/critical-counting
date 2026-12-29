import CritFPTAS.SCClockAPI
import CritFPTAS.snclockFinal
import CritFPTAS.SCProbDV
import CritFPTAS.SCAngC5T
import CritFPTAS.SCGenAPI

/-!
# SCN10 (obligation `scn10`), part 1: definitions and statement shapes (sorry-free)

Front-loaded input **(N10)** of SC-LEVELS (`proof/levels.md` §4.1, lines 118–145; risk register
`reports/simplify/SC-RISK-REGISTER.md` row R-07; probe round 3, `PROBE3-SYNTHESIS.md` §3.2 rank 1):
"On any such graph `Ent_π f² ≤ C t^{-B} E_π Σ_{z: feasible} (f(σ) − f(σ^z))²` for constants `B, C`
depending only on `d`."  Design log: `formalization/reports/SCN10-design.md`.

This module contains only definitions (no `sorry`, no axioms) and elementary facts about them.

## Configurations and laws (reused from CLOCK-DISCRETE, `SCClockHC`)
A configuration of `G[T]` is an independent set `J ∈ indepSets G T` (`CritFPTAS.indepSets`); the
hard-core law at activities `b : V → ℝ` is `hcE G b T` (`CritFPTAS.SCClock.hcE`, weights
`∏_{v∈J} b v / Zw`), occupancies `hcOcc`, covariances `hcCov`.  Uniform activity `λ` is
`fun _ => λ`; the main-line `CritFPTAS.Z`/`CritFPTAS.lamc`/`CritFPTAS.delN` are used throughout.

## New objects
* `hcEnt G b T g = π(g log g) − π(g) log π(g)` — entropy (Lean's `log 0 = 0` makes `0 log 0 = 0`,
  which is the continuous extension: "with limits for possible zero densities").
* `flipSet J z` — the single flip `σ ↦ σ^z`; `flipSq G T f J z = (f J − f J^z)²` when the flip is
  feasible (`J^z ∈ indepSets G T`) and `0` otherwise; `dirTerm`, `dirForm = E_π Σ_z flipSq`.
* `availS G S A = S − N[A]` (the pinned graph left by announcements `A`), `annLaw G λ τ S A` (law
  of the announced set of rate-one clocks on occupied sites run for time `τ`, start hard-core at `λ`
  on `G[S]`: `(λ(1−e^{−τ}))^{|A|} Z(S−N[A], λe^{−τ})/Z(S,λ)`), `resEnt` (expected residual entropy).
* `tiltOcc`, `occGap` (`q_z`, `‖q − p‖²`), `linStat`, `tiltAct`, `hcVar` (the static duality step).
* `binEnt`, `hellG` (two-point entropy, squared root distance), `hEdge`, `wtRec` (low activity).
* Clock layer (`ClockData` of CLOCK-DISCRETE with `B = S`): `n10Clock`, `postEnt`, `entStep`,
  `stepVar`, `Phi`, `setInd`.
* Statement shapes (`Prop`s) used by nodes: `CovRowBound`, `OccGapBound`, `LowActBound`.
-/

noncomputable section

set_option linter.unusedSectionVars false

universe uV

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

/-! ## Two-point quantities (no graph) -/

/-- The entropy of the two values `a, b ≥ 0` under the Bernoulli law `(p, 1−p)`:
`p a log a + (1−p) b log b − m log m`, `m = p a + (1−p) b` (`levels.md:141`, "The entropy of the
two conditional second moments"). -/
def binEnt (p a b : ℝ) : ℝ :=
  p * (a * Real.log a) + (1 - p) * (b * Real.log b) -
    (p * a + (1 - p) * b) * Real.log (p * a + (1 - p) * b)

/-- The squared difference of square roots `(√a − √b)²` (`levels.md:141`, "the squared difference
of their square roots"). -/
def hellG (a b : ℝ) : ℝ := (Real.sqrt a - Real.sqrt b) ^ 2

/-- The constant `c₀ = (d+2)(1+u)^{d+2}` of the low-activity recursion. -/
def lowC0 (d : ℕ) (u : ℝ) : ℝ := ((d : ℝ) + 2) * (1 + u) ^ (d + 2)

/-- The constant `θ = (d+2) u (1+u)^{d+1}` of the low-activity recursion (cost of one disagreement). -/
def lowTheta (d : ℕ) (u : ℝ) : ℝ := ((d : ℝ) + 2) * u * (1 + u) ^ (d + 1)

/-- The explicit small activity `u₀ = 1/(4(d+2)²)` ("at sufficiently small fixed `u`"). -/
def lowU0 (d : ℕ) : ℝ := 1 / (4 * ((d : ℝ) + 2) ^ 2)

/-- The occupancy lower bound `c_T = λ_c e^{−T}/(1+λ_c)^{d+2}` ("by the uniform lower bound on
available occupancies", `levels.md:131`). -/
def occLowC (d : ℕ) (T₀ : ℝ) : ℝ := lamc d * Real.exp (-T₀) / (1 + lamc d) ^ (d + 2)

/-! ## Static objects on `G[T]` -/

section Static

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Entropy** `Ent_π g = π(g log g) − π(g) log π(g)` of `g` under the hard-core law on `G[T]` at
activities `b`. -/
def hcEnt (b : V → ℝ) (T : Finset V) (g : Finset V → ℝ) : ℝ :=
  hcE G b T (fun J => g J * Real.log (g J)) - hcE G b T g * Real.log (hcE G b T g)

/-- The single flip `σ^z`: remove `z` if occupied, add it otherwise. -/
def flipSet (J : Finset V) (z : V) : Finset V := if z ∈ J then J.erase z else insert z J

/-- `(f(σ) − f(σ^z))²` if the flip at `z` is feasible in `G[T]` (`σ^z` independent in `T`), else `0`. -/
def flipSq (T : Finset V) (f : Finset V → ℝ) (J : Finset V) (z : V) : ℝ :=
  if flipSet J z ∈ indepSets G T then (f J - f (flipSet J z)) ^ 2 else 0

/-- `Σ_{z: feasible} (f(σ) − f(σ^z))²` at the configuration `J` of `G[T]`. -/
def dirTerm (T : Finset V) (f : Finset V → ℝ) (J : Finset V) : ℝ := ∑ z ∈ T, flipSq G T f J z

/-- **Dirichlet form** `E_π Σ_{z: feasible} (f(σ) − f(σ^z))²` (the right side of (N10)). -/
def dirForm (b : V → ℝ) (T : Finset V) (f : Finset V → ℝ) : ℝ := hcE G b T (dirTerm G T f)

/-- One-sided gradient `Σ_{z: feasible} ((F(σ) − F(σ^z))_+)²` (the orientation "from larger to
smaller exponential", `lineartrain.md` (165)). -/
def gradPlus (T : Finset V) (F : Finset V → ℝ) (J : Finset V) : ℝ :=
  ∑ z ∈ T, if flipSet J z ∈ indepSets G T then (max (F J - F (flipSet J z)) 0) ^ 2 else 0

/-- `S − N[A]`: the available (pinned) vertex set after the announced sites `A` and their
neighbours are fixed (same set as `ClockData.avail`). -/
def availS (S A : Finset V) : Finset V := S.filter (fun u => u ∉ A ∧ ∀ v ∈ A, ¬ G.Adj v u)

/-- **Law of the announced set** at time `τ` for rate-one announcements of occupied sites, the
spins being hard-core on `G[S]` at uniform activity `λ`:
`P(A) = (λ(1−e^{−τ}))^{|A|} Z(S − N[A], λe^{−τ}) / Z(S, λ)` for independent `A ⊆ S`. -/
def annLaw (lam τ : ℝ) (S A : Finset V) : ℝ :=
  if A ∈ indepSets G S then
    (lam * (1 - Real.exp (-τ))) ^ A.card * Z G (lam * Real.exp (-τ)) (availS G S A) / Z G lam S
  else 0

/-- **Expected residual entropy at time `τ`**: `Σ_A P(A) Ent_{π_A}(g(A ∪ ·))`, where the residual law
`π_A` is hard-core on `S − N[A]` at activity `λe^{−τ}` ("the expected residual entropy at `T`",
`levels.md:133`). -/
def resEnt (lam τ : ℝ) (S : Finset V) (g : Finset V → ℝ) : ℝ :=
  ∑ A ∈ indepSets G S, annLaw G lam τ S A *
    hcEnt G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => g (A ∪ J))

/-- The tilted occupancy `q_z = π(g σ_z)/π(g)` (occupancy under the tilt `ν = gπ/π(g)`). -/
def tiltOcc (b : V → ℝ) (T : Finset V) (g : Finset V → ℝ) (z : V) : ℝ :=
  hcE G b T (fun J => g J * occ z J) / hcE G b T g

/-- `‖q − p‖² = Σ_{z∈T} (q_z − p_z)²` (`levels.md:133`). -/
def occGap (b : V → ℝ) (T : Finset V) (g : Finset V → ℝ) : ℝ :=
  ∑ z ∈ T, (tiltOcc G b T g z - hcOcc G b T z) ^ 2

/-- A linear statistic `⟨h, σ⟩ = Σ_{z∈J} h z`. -/
def linStat (h : V → ℝ) (J : Finset V) : ℝ := ∑ z ∈ J, h z

/-- The log-activity shift by `θ h`: activities `b_v e^{θ h_v}`. -/
def tiltAct (b h : V → ℝ) (θ : ℝ) : V → ℝ := fun v => b v * Real.exp (θ * h v)

/-- Variance under the hard-core law. -/
def hcVar (b : V → ℝ) (T : Finset V) (X : Finset V → ℝ) : ℝ :=
  hcE G b T (fun J => X J ^ 2) - hcE G b T X ^ 2

/-- The hard-core law as a function on all finsets (`0` off `indepSets G T`), for consumers that
work with sums over a `Fintype` (e.g. `SCProb.herbst`, `SCProb.dv_gibbs`). -/
def hcPr (b : V → ℝ) (T : Finset V) (J : Finset V) : ℝ :=
  if J ∈ indepSets G T then (∏ v ∈ J, b v) / Zw G b T else 0

/-- The two-point root distance of the conditional second moments at `x`: `σ_x = 1` (law
`x ∪ π_{T−N[x]}`) against `σ_x = 0` (law `π_{T−x}`), at uniform activity `u`. -/
def hEdge (u : ℝ) (T : Finset V) (x : V) (f : Finset V → ℝ) : ℝ :=
  hellG (hcE G (fun _ => u) (delN G T x) (fun J => f (insert x J) ^ 2))
    (hcE G (fun _ => u) (T.erase x) (fun J => f J ^ 2))

/-- Level masses of the ordered-deletion tree (`SCGen.opaths`) from `(T, x)`: the sum over ordered
paths of length `l` (to any endpoint) of the product of the occupancies along the path
(`levels.md:133`, "Sum over levels of the ordered deletion tree for the absolute row sums"). -/
def opMass (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V) (x : V) (l : ℕ) : ℝ :=
  ∑ y ∈ T, (((SCGen.opaths ord T x y).filter (fun Γ => Γ.length = l)).map
    (fun Γ => (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod)).sum

/-- Walk weights of the low-activity recursion: `wtRec L x z = c₀ Σ_{ℓ ≤ L} θ^ℓ #walks_ℓ(x → z)`,
defined by `wt₀ = c₀[x=z]`, `wt_{L+1}(x,z) = c₀[x=z] + θ Σ_{w ∼ x} wt_L(w,z)`. -/
def wtRec [Fintype V] (c₀ θ : ℝ) : ℕ → V → V → ℝ
  | 0, x, z => if x = z then c₀ else 0
  | L + 1, x, z => (if x = z then c₀ else 0) + θ * ∑ w ∈ univ.filter (G.Adj x), wtRec c₀ θ L w z

end Static

/-! ## The clock layer (CLOCK-DISCRETE with all sites observed) -/

section Clock

variable {V : Type*} [DecidableEq V]

/-- The discrete announcement experiment of (N10): all sites of `S` observed (`B = S`), uniform
initial activity `λ`, per-step announcement probability `ε`. -/
def n10Clock (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (lam ε : ℝ) : ClockData V :=
  { G := G, decAdj := inferInstance, S := S, B := S, a := fun _ => lam, ε := ε }

/-- Posterior entropy `Ent_{π_{A,k}} g`. -/
def postEnt (M : ClockData V) (A : Finset V) (k : ℕ) (g : Finset V → ℝ) : ℝ :=
  M.postE A k (fun I => g I * Real.log (g I)) - M.postE A k g * Real.log (M.postE A k g)

/-- Entropy of the next record: `Σ_N w_N m_N log m_N − m log m`, `m_N = E[g | next record N]`
("By the entropy chain rule for the next ring", `levels.md:131`). -/
def entStep (M : ClockData V) (A : Finset V) (k : ℕ) (g : Finset V → ℝ) : ℝ :=
  (∑ N ∈ M.B.powerset, M.transProb A k N *
      (M.postE (A ∪ N) (k + 1) g * Real.log (M.postE (A ∪ N) (k + 1) g))) -
    M.postE A k g * Real.log (M.postE A k g)

/-- Variance of the next conditional mean: `Σ_N w_N (m_N − m)²`. -/
def stepVar (M : ClockData V) (A : Finset V) (k : ℕ) (g : Finset V → ℝ) : ℝ :=
  ∑ N ∈ M.B.powerset, M.transProb A k N * (M.postE (A ∪ N) (k + 1) g - M.postE A k g) ^ 2

/-- Expected posterior entropy after `k` steps: `Φ_k = Σ_r P(r) Ent_{π_{A(r),k}} g`. -/
def Phi (M : ClockData V) (k : ℕ) (g : Finset V → ℝ) : ℝ :=
  ∑ r ∈ M.recs k, M.recordProb r * postEnt M (annSet r) k g

/-- The indicator `[N ⊆ I]`. -/
def setInd (N I : Finset V) : ℝ := if N ⊆ I then 1 else 0

end Clock

/-! ## Statement shapes used by the nodes (fixed `Prop` definitions; no content hidden: each is
the displayed inequality, quantified over every finite graph of maximum degree `≤ d+1`) -/

/-- **Covariance row sums** (`levels.md:133`): at activities `0 ≤ b_v ≤ λ_c e^{−s/2}` (log-activity
deficit at least `s/2`), `Σ_{y∈T} |Cov(σ_x, σ_y)| ≤ C (1 + 1/s)`. -/
def CovRowBound (d : ℕ) (C : ℝ) : Prop :=
  ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (s : ℝ), 0 < s → ∀ b : V → ℝ,
      (∀ v, 0 ≤ b v ∧ b v ≤ lamc d * Real.exp (-(s / 2))) → ∀ x ∈ T,
        ∑ y ∈ T, |hcCov G b T (occ x) (occ y)| ≤ C * (1 + 1 / s)

/-- **The duality step** (`levels.md:133`): at uniform activity `λ_c e^{−s}`, `0 < s ≤ T₀`,
`π(g) ‖q − p‖² ≤ (C/s) Ent_π g` for every `g ≥ 0`. -/
def OccGapBound (d : ℕ) (T₀ C : ℝ) : Prop :=
  ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (s : ℝ), 0 < s → s ≤ T₀ →
      ∀ g : Finset V → ℝ, (∀ J, 0 ≤ g J) →
        hcE G (fun _ => lamc d * Real.exp (-s)) T g *
            occGap G (fun _ => lamc d * Real.exp (-s)) T g ≤
          C / s * hcEnt G (fun _ => lamc d * Real.exp (-s)) T g

/-- **The constant-activity bound** at activity `u` with constant `C` (`levels.md:139–145`). -/
def LowActBound (d : ℕ) (u C : ℝ) : Prop :=
  ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (f : Finset V → ℝ),
      hcEnt G (fun _ => u) T (fun J => f J ^ 2) ≤ C * dirForm G (fun _ => u) T f

/-! ## Elementary facts (proved) -/

section Facts

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem hcE_mono {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {f f' : Finset V → ℝ}
    (h : ∀ J ∈ indepSets G T, f J ≤ f' J) : hcE G b T f ≤ hcE G b T f' := by
  unfold hcE
  refine div_le_div_of_nonneg_right (sum_le_sum fun J hJ => ?_) (Zw_pos hb T).le
  exact mul_le_mul_of_nonneg_left (h J hJ) (prod_nonneg fun v _ => hb v)

theorem hcE_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {f : Finset V → ℝ}
    (h : ∀ J ∈ indepSets G T, 0 ≤ f J) : 0 ≤ hcE G b T f := by
  have := hcE_mono (G := G) hb (f := fun _ => 0) (f' := f) h
  rwa [hcE_const hb] at this

theorem hcE_const_mul (b : V → ℝ) (T : Finset V) (c : ℝ) (f : Finset V → ℝ) :
    hcE G b T (fun J => c * f J) = c * hcE G b T f := by
  unfold hcE
  rw [mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun J _ => by ring

theorem flipSq_nonneg (T : Finset V) (f : Finset V → ℝ) (J : Finset V) (z : V) :
    0 ≤ flipSq G T f J z := by
  unfold flipSq; split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem dirTerm_nonneg (T : Finset V) (f : Finset V → ℝ) (J : Finset V) :
    0 ≤ dirTerm G T f J := sum_nonneg fun z _ => flipSq_nonneg T f J z

theorem dirForm_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (f : Finset V → ℝ) :
    0 ≤ dirForm G b T f := hcE_nonneg hb fun J _ => dirTerm_nonneg T f J

theorem gradPlus_nonneg (T : Finset V) (F : Finset V → ℝ) (J : Finset V) :
    0 ≤ gradPlus G T F J := by
  unfold gradPlus
  refine sum_nonneg fun z _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem annLaw_nonneg {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) (S A : Finset V) :
    0 ≤ annLaw G lam τ S A := by
  unfold annLaw
  split_ifs
  · have h1 : 0 ≤ 1 - Real.exp (-τ) := by
      have : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have h2 : 0 ≤ lam * Real.exp (-τ) := mul_nonneg hl (Real.exp_pos _).le
    exact div_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hl h1) _) (Z_pos h2 _).le)
      (Z_pos hl _).le
  · exact le_rfl

theorem wtRec_nonneg [Fintype V] {c₀ θ : ℝ} (hc : 0 ≤ c₀) (hθ : 0 ≤ θ) :
    ∀ (L : ℕ) (x z : V), 0 ≤ wtRec G c₀ θ L x z
  | 0, x, z => by unfold wtRec; split_ifs <;> linarith
  | L + 1, x, z => by
    unfold wtRec
    have h1 : 0 ≤ (if x = z then c₀ else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ ∑ w ∈ univ.filter (G.Adj x), wtRec G c₀ θ L w z :=
      sum_nonneg fun w _ => wtRec_nonneg hc hθ L w z
    exact add_nonneg h1 (mul_nonneg hθ h2)

/-- Bridge for `Fintype`-sum consumers: `hcE` is the sum against `hcPr` over all finsets. -/
theorem hcE_eq_sum_hcPr [Fintype V] (b : V → ℝ) (T : Finset V) (f : Finset V → ℝ) :
    hcE G b T f = ∑ J : Finset V, hcPr G b T J * f J := by
  unfold hcE hcPr
  rw [sum_div]
  have : ∑ J : Finset V, (if J ∈ indepSets G T then (∏ v ∈ J, b v) / Zw G b T else 0) * f J =
      ∑ J ∈ (univ : Finset (Finset V)).filter (fun J => J ∈ indepSets G T),
        (∏ v ∈ J, b v) / Zw G b T * f J := by
    rw [sum_filter]
    refine sum_congr rfl fun J _ => ?_
    split_ifs <;> simp
  rw [this, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun J _ => ?_
  ring

theorem hcPr_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T J : Finset V) : 0 ≤ hcPr G b T J := by
  unfold hcPr; split_ifs
  · exact div_nonneg (prod_nonneg fun v _ => hb v) (Zw_pos hb T).le
  · exact le_rfl

theorem sum_hcPr [Fintype V] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) :
    ∑ J : Finset V, hcPr G b T J = 1 := by
  have h := hcE_eq_sum_hcPr (G := G) b T (fun _ => 1)
  rw [hcE_const hb] at h
  simpa using h.symm

end Facts

end CritFPTAS.SCN10
