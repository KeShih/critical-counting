import CritFPTAS.Probe2A5Core
import CritFPTAS.AHRDModel
import CritFPTAS.SCTransportDefs
import CritFPTAS.sngreenFinal

/-!
# Probe 2, track A5: (B26) and the repaired RD13 shape in the M2 vocabulary

Probe file, **outside the root**.  Report: `formalization/reports/simplify/probe2/A5-lean.md`.
It instantiates the abstract core `Probe2A5Core` on the M2 bare law `AH.bareE` (bare-simple words,
original mass `(d!d)^{-t}`, the bare rounded mask `AH.maskBare`, priorities averaged by `postW`).

## Contents (all sorry-free)

* `biasBare P w = Σ_k vertexCost P (pivAt P w k)` — `𝒴` of the bare word (the unrounded summand of
  `maskBare`); `biasBare_le_of_maskBare`: **on the mask `𝒴 ≤ T`** (`pivots.md:106`) — proved, not
  assumed.
* `Q1Word` — (Q1) at the word level (`transport.md:3`, for the bare walk of `P`);
  `IsPathCostAt` — the body of the root's `SCTransport.IsPathCost` at fixed constants
  (`isPathCost_iff_at`); `q1Word_of_isPathCostAt` — **(Q1) for words from the root's formal (Q1)**,
  via `SCGreen.bare_path_mass`, with the factor `2 ≥ (d+1)/d`; `card V ≤ n` is needed (see the
  report: M2's `ReadoutHyp` only gives `|S| ≤ n`).
* `adm_bare` — the master deduction on `bareE`; `b26_bare` — **(B26) for `ℰ_U` at `c*`**;
  `b26_bare_M2` — the same in the M2 constant shape `K(2n+2)^K e^{KT}`, all `T`.
* `N17R3`, `R19Dom`, `R19Rep` — the **repaired hypothesis shapes** (derivations A R-L1/R3, B R3/R4):
  (N17) for every `b₀`, every bare-simple word and every status datum `τ`, `σ ∼ μ` integrated
  inside; the pathwise (R19) domination (`readout.md:48–50`); RD13's (R19) with `η = (σ, τ)`-dependent
  envelopes, per status datum.  `r19rep_of_n17` — **RD13 from (N17)-R3 + domination + (Q1)**, with
  explicit `c19 b₀ = admRate (c17 (b₀/2)) (C17 (b₀/2)) (Aro b₀) (Bro b₀) c_Q` and `C19 = b26K`.
  `r19rep_of_frozen` — the frozen η-free `r19` implies `R19Rep` (the repair only weakens the
  hypothesis).  `bslSum`, `B26Rep`, `b26rep_of_n17` — the same for RD13's second field (`b26`,
  `Σ_j R⁰_j`).
* `jointLaw μ ν` — the law of `η = (σ, τ)` with `σ ∼ μ` independent of `τ ∼ ν` (R4);
  `integral_jointLaw_le`; `r19rep_integrated` — **the `∫ η … ∂μΦ` form of R-L1 step 2**;
  `integrable_jointLaw`, `R19RepInt`, `r19repInt_of_rep` — the full M2 shape `Integrable ∧ ∫ ≤`
  (as `RDHyps.r10`), given measurability of the envelopes in `η`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.Probe2A5

open Finset Real MeasureTheory
open CritFPTAS.AH (bareE maskBare vertexCost vertexCost_nonneg pivAt postW postW_sum postW_nonneg
  Quadrature)
open CritFPTAS.SCGreen (barePath bare_path_mass)
open CritFPTAS.SCTransport (PathFam IsPathCost)
open CritFPTAS.Walks (vertE dartE liveSet liveWt)

section Bare

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

/-! ### The mask and `𝒴` on bare words -/

/-- `𝒴` of a bare word (`static.md:7`): the sum of the vertex costs `Σ_{x ∈ N[v]} y(x)²` over the
departed pivots of the bare path, i.e. the unrounded summand of `maskBare` (`pivots.md:106`). -/
def biasBare (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : ℝ :=
  ∑ k : Fin t, vertexCost P (pivAt P w k)

theorem biasBare_nonneg (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : 0 ≤ biasBare P w :=
  sum_nonneg fun _ _ => vertexCost_nonneg P _

theorem maskBare_mem (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) :
    maskBare P n T w = 0 ∨ maskBare P n T w = 1 := by
  unfold maskBare; split_ifs <;> simp

theorem maskBare_nonneg (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) :
    0 ≤ maskBare P n T w := by
  rcases maskBare_mem P n T w with h | h <;> simp [h]

theorem maskBare_le_one (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) :
    maskBare P n T w ≤ 1 := by
  rcases maskBare_mem P n T w with h | h <;> simp [h]

/-- **On the mask, `𝒴 ≤ T`** (`pivots.md:106`: the per-pivot sums are rounded **up**). -/
theorem biasBare_le_of_maskBare (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ}
    (w : Word d t) (h : maskBare P n T w ≠ 0) : biasBare P w ≤ T := by
  unfold maskBare at h
  split_ifs at h with hc
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc biasBare P w
        = ∑ k : Fin t, ((n : ℝ) + 1) * vertexCost P (pivAt P w k) / ((n : ℝ) + 1) := by
          unfold biasBare; exact sum_congr rfl fun k _ => by field_simp
      _ ≤ ∑ k : Fin t, (⌈((n : ℝ) + 1) * vertexCost P (pivAt P w k)⌉₊ : ℝ) / ((n : ℝ) + 1) :=
          sum_le_sum fun k _ => div_le_div_of_nonneg_right (Nat.le_ceil _) hn.le
      _ = (((∑ k : Fin t, ⌈((n : ℝ) + 1) * vertexCost P (pivAt P w k)⌉₊ : ℕ) : ℝ)) /
            ((n : ℝ) + 1) := by rw [Nat.cast_sum, sum_div]
      _ ≤ T := hc
  · exact absurd rfl h

/-- For `T < 0` the bare mask vanishes (the rounded sum is nonnegative). -/
theorem maskBare_eq_zero_of_neg (P : DirectedProblem V d) (n : ℕ) {T : ℝ} (hT : T < 0) {t : ℕ}
    (w : Word d t) : maskBare P n T w = 0 := by
  rcases maskBare_mem P n T w with h | h
  · exact h
  · have := biasBare_le_of_maskBare P n T w (by rw [h]; norm_num)
    linarith [biasBare_nonneg P w]

/-! ### `bareE` of priority-free functionals -/

theorem mass_nonneg (d t : ℕ) : 0 ≤ mass d t := by unfold mass; positivity

/-- `bareE` of a functional that does not read the priorities is the plain masked word sum. -/
theorem bareE_free (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ)
    (t : ℕ) (f : Word d t → ℝ) :
    bareE P Qd n T t (fun w _ => f w) =
      ∑ w : Word d t, (if (P.bareRun w).isSome then mass d t else 0) * maskBare P n T w * f w := by
  unfold bareE
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_mul, postW_sum Qd hd w, one_mul]
  split_ifs <;> ring

theorem bareE_nonneg (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (F : Word d t → (Fin t → Fin m) → ℝ) (hF : ∀ w ρ, 0 ≤ F w ρ) : 0 ≤ bareE P Qd n T t F := by
  unfold bareE
  refine sum_nonneg fun w _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (mass_nonneg d t) (maskBare_nonneg P n T w))
      (sum_nonneg fun ρ _ => mul_nonneg (postW_nonneg Qd w ρ) (hF w ρ))
  · exact le_rfl

theorem bareE_eq_zero_of_neg (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) {T : ℝ}
    (hT : T < 0) (t : ℕ) (F : Word d t → (Fin t → Fin m) → ℝ) : bareE P Qd n T t F = 0 := by
  unfold bareE
  refine sum_eq_zero fun w _ => ?_
  rw [maskBare_eq_zero_of_neg P n hT w]
  split_ifs <;> simp

/-- Linearity of `bareE` in a finite mixture. -/
theorem sum_mul_bareE {Sp : Type*} [Fintype Sp] (P : DirectedProblem V d) (Qd : Quadrature d m)
    (n : ℕ) (T : ℝ) (t : ℕ) (μ : Sp → ℝ) (F : Sp → Word d t → (Fin t → Fin m) → ℝ) :
    ∑ σ, μ σ * bareE P Qd n T t (F σ) =
      bareE P Qd n T t (fun w ρ => ∑ σ, μ σ * F σ w ρ) := by
  unfold bareE
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs
  · simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun ρ _ => sum_congr rfl fun σ _ => by ring
  · simp

/-! ### (Q1) on words -/

/-- **(Q1) at the word level** (`transport.md:3`, "A path cost `Z(P) ≥ 1` has
`E_bare[1_live exp(cZ(P))] ≤ (2n+2)^C`", for the bare walk of `P`, original masses). -/
def Q1Word (P : DirectedProblem V d) (t : ℕ) (Zw : Word d t → ℝ) (cQ NQ : ℝ) : Prop :=
  ∑ w : Word d t, (if (P.bareRun w).isSome then mass d t * Real.exp (cQ * Zw w) else 0) ≤ NQ

/-- The body of the root's (Q1) `SCTransport.IsPathCost` at **fixed** constants `(c, C)`. -/
def IsPathCostAt (d : ℕ) (Z : PathFam) (c : ℝ) (C : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) →
      (∀ P : List V, 1 ≤ Z V G P) ∧
      (∀ (a : V) (t : ℕ), vertE G d a t (fun l => Real.exp (c * Z V G l.reverse)) ≤
        (2 * (Fintype.card V : ℝ) + 2) ^ C) ∧
      (∀ x p : V, G.Adj x p → ∀ t : ℕ,
        dartE G d x p t (fun l => Real.exp (c * Z V G l.reverse)) ≤
          (2 * (Fintype.card V : ℝ) + 2) ^ C)

theorem isPathCost_iff_at (Z : PathFam) :
    IsPathCost d Z ↔ ∃ (c : ℝ) (C : ℕ), 0 < c ∧ IsPathCostAt d Z c C := Iff.rfl

/-- The word cost of a path family: `Z` of the (chronological) bare path in `G[S]`. -/
def zWord (P : DirectedProblem V d) (Z : PathFam) {t : ℕ} (w : Word d t) : ℝ :=
  Z V P.GS (barePath P w).reverse

theorem pow_inv_le_two_liveWt (hd : 2 ≤ d) {t : ℕ} (l : List V) (hl : l.length = t + 1) :
    ((d : ℝ)⁻¹) ^ t ≤ 2 * liveWt d l := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  unfold liveWt
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; rw [if_pos (by omega)]; norm_num
  · rw [if_neg (by omega), hl, show t + 1 - 2 = t - 1 by omega]
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [show k + 1 - 1 = k by omega, pow_succ]
    have hk : 0 ≤ ((d : ℝ)⁻¹) ^ k := by positivity
    have h2 : (d : ℝ)⁻¹ ≤ 2 * ((d : ℝ) + 1)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hd0]
      field_simp
      linarith
    nlinarith

/-- **(Q1) for the bare words from the root's formal (Q1).**  By `SCGreen.bare_path_mass` the word
law of the bare walk pushes forward to the live lists of `G[S]` from the root with weight `d^{-t}`,
at most `2 · liveWt`; the root's `IsPathCost` (vertex start, `G[S]` has degree `≤ d+1`) bounds that
sum.  The bound is in `card V`. -/
theorem q1Word_of_isPathCostAt (hd : 2 ≤ d) (P : DirectedProblem V d) (t : ℕ) {Z : PathFam}
    {c : ℝ} {C : ℕ} (hZ : IsPathCostAt d Z c C) :
    Q1Word P t (zWord P Z) c (2 * (2 * (Fintype.card V : ℝ) + 2) ^ C) := by
  have hv := (hZ V P.GS (fun v => P.GS_degree_le v)).2.1 P.root t
  unfold Q1Word zWord
  have e := bare_path_mass P hd (fun l => Real.exp (c * Z V P.GS l.reverse)) t
  have e' : ∑ w : Word d t, (if (P.bareRun w).isSome then
      mass d t * Real.exp (c * Z V P.GS (barePath P w).reverse) else 0) =
      ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 1),
        ((d : ℝ)⁻¹) ^ t * Real.exp (c * Z V P.GS l.reverse) := e
  rw [e']
  calc ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 1),
        ((d : ℝ)⁻¹) ^ t * Real.exp (c * Z V P.GS l.reverse)
      ≤ ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 1),
          2 * (liveWt d l * Real.exp (c * Z V P.GS l.reverse)) := by
        refine sum_le_sum fun l hl => ?_
        have hlen := (mem_filter.1 hl).2
        have := pow_inv_le_two_liveWt hd l hlen
        have hE := (Real.exp_pos (c * Z V P.GS l.reverse)).le
        nlinarith
    _ = 2 * vertE P.GS d P.root t (fun l => Real.exp (c * Z V P.GS l.reverse)) := by
        rw [vertE, mul_sum]
    _ ≤ 2 * (2 * (Fintype.card V : ℝ) + 2) ^ C := by linarith

theorem q1Word_mono {P : DirectedProblem V d} {t : ℕ} {Zw : Word d t → ℝ} {cQ N N' : ℝ}
    (h : Q1Word P t Zw cQ N) (hN : N ≤ N') : Q1Word P t Zw cQ N' := h.trans hN

/-- (Q1) for words with `card V ≤ n`: `2 (2n+2)^C`. -/
theorem q1Word_of_isPathCostAt_le (hd : 2 ≤ d) (P : DirectedProblem V d) (t : ℕ) {Z : PathFam}
    {c : ℝ} {C : ℕ} (hZ : IsPathCostAt d Z c C) {n : ℕ} (hn : Fintype.card V ≤ n) :
    Q1Word P t (zWord P Z) c (2 * (2 * (n : ℝ) + 2) ^ C) := by
  refine q1Word_mono (q1Word_of_isPathCostAt hd P t hZ) ?_
  have : (2 * (Fintype.card V : ℝ) + 2) ≤ 2 * (n : ℝ) + 2 := by
    have : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h0 : 0 ≤ 2 * (Fintype.card V : ℝ) + 2 := by positivity
  nlinarith [pow_le_pow_left₀ h0 this C]

theorem zWord_nonneg (P : DirectedProblem V d) {Z : PathFam} {c : ℝ} {C : ℕ}
    (hZ : IsPathCostAt d Z c C) {t : ℕ} (w : Word d t) : 0 ≤ zWord P Z w :=
  le_trans zero_le_one ((hZ V P.GS (fun v => P.GS_degree_le v)).1 _)

/-! ### (B26) on the bare law -/

/-- **The master deduction on `bareE`** (`adm_of_cond` with the bare word law, the bare mask and
`𝒴 = biasBare`).  Hypotheses: the conditional moment of `F` at every bare-simple word (R3; `σ ∼ μ`
independent of the path, R4), the pathwise domination `X ≤ A F + B Z`, and (Q1) for words. -/
theorem adm_bare (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ)
    (t : ℕ) {Sp : Type*} [Fintype Sp] (μ : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ ≤ 1)
    (Zw : Word d t → ℝ) (hZw : ∀ w, 0 ≤ Zw w) (F X : Word d t → Sp → ℝ)
    {c₁ C₁ A B cQ NQ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hA : 0 < A) (hB : 0 ≤ B) (hcQ : 0 < cQ)
    (hcond : ∀ w : Word d t, (P.bareRun w).isSome →
      ∑ σ, μ σ * Real.exp (c₁ * F w σ) ≤ Real.exp (C₁ * (Zw w + biasBare P w)))
    (hdom : ∀ w : Word d t, (P.bareRun w).isSome → ∀ σ, X w σ ≤ A * F w σ + B * Zw w)
    (hQ1 : Q1Word P t Zw cQ NQ) :
    bareE P Qd n T t (fun w _ => ∑ σ, μ σ * Real.exp (admRate c₁ C₁ A B cQ * X w σ)) ≤
      NQ * Real.exp (cQ * T) := by
  rw [bareE_free hd]
  have hsome : ∀ w : Word d t, (if (P.bareRun w).isSome then mass d t else 0) ≠ 0 →
      (P.bareRun w).isSome := by
    intro w hw; by_contra h; exact hw (by simp [h])
  refine adm_of_cond (Ω := Word d t) (fun w => if (P.bareRun w).isSome then mass d t else 0)
    (fun w => maskBare P n T w) Zw (biasBare P) (fun _ => μ) F X hc₁ hC₁ hA hB hcQ
    (fun w => by split_ifs <;> simp [mass_nonneg]) (maskBare_nonneg P n T) (maskBare_le_one P n T)
    hZw (biasBare_nonneg P) (fun _ => hμ) (fun _ => hμ1)
    (fun w _ hm => biasBare_le_of_maskBare P n T w hm)
    (fun w hw => hcond w (hsome w hw)) (fun w hw => hdom w (hsome w hw)) ?_
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_)) hQ1
  split_ifs <;> simp

/-- **(B26) for `ℰ_U` on the bare law** at `c* = c_U · min(1, c_Q/C_U)`, uniformly in the status
datum `τ` (the constants come before `τ`).  Hypotheses: (U7) in the R3 form at every bare-simple
word and every `τ` (`stops.md:93`; `levels.md:3`, `stops.md:3`), (Q1) for words. -/
theorem b26_bare (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ)
    (t : ℕ) {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ) (hμ : ∀ τ σ, 0 ≤ μ τ σ)
    (hμ1 : ∀ τ, ∑ σ, μ τ σ ≤ 1) (Zw : Word d t → ℝ) (hZw : ∀ w, 0 ≤ Zw w)
    (ℰ : Word d t → Sp → St → ℝ)
    {cU CU cQ NQ : ℝ} (hcU : 0 < cU) (hCU : 0 < CU) (hcQ : 0 < cQ)
    (hU7 : ∀ w : Word d t, (P.bareRun w).isSome → ∀ τ : St,
      ∑ σ, μ τ σ * Real.exp (cU * ℰ w σ τ) ≤ Real.exp (CU * (Zw w + biasBare P w)))
    (hQ1 : Q1Word P t Zw cQ NQ) (τ : St) :
    bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (cstar cU CU cQ * ℰ w σ τ)) ≤
      NQ * Real.exp (cQ * T) := by
  rw [← admRate_one_zero hcU hCU]
  exact adm_bare hd P Qd n T t (μ τ) (hμ τ) (hμ1 τ) Zw hZw (fun w σ => ℰ w σ τ) (fun w σ => ℰ w σ τ)
    hcU hCU.le one_pos le_rfl hcQ (fun w hw => hU7 w hw τ) (fun w _ σ => by simp) hQ1

/-- The M2 constant of the (B26)-type bounds: `max(K_Q, C_Q, c_Q)`. -/
def b26K (KQ : ℝ) (CQ : ℕ) (cQ : ℝ) : ℝ := max (max KQ CQ) cQ

/-- `K_Q (2n+2)^{C_Q} e^{c_Q T} ≤ K (2n+2)^K e^{KT}` for `T ≥ 0`, `K = b26K`. -/
theorem shape_le {KQ cQ T : ℝ} {CQ n : ℕ} (hKQ : 0 ≤ KQ) (hT : 0 ≤ T) :
    KQ * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T) ≤
      b26K KQ CQ cQ * (2 * (n : ℝ) + 2) ^ b26K KQ CQ cQ * Real.exp (b26K KQ CQ cQ * T) := by
  set K := b26K KQ CQ cQ
  have h1 : KQ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (CQ : ℝ) ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : cQ ≤ K := le_max_right _ _
  have hb : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hp : (2 * (n : ℝ) + 2) ^ CQ ≤ (2 * (n : ℝ) + 2) ^ K := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hb h2
  have he : Real.exp (cQ * T) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h3 hT)
  have hp0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CQ := by positivity
  have hK0 : 0 ≤ K := le_trans hKQ h1
  calc KQ * (2 * (n : ℝ) + 2) ^ CQ * Real.exp (cQ * T)
      ≤ K * (2 * (n : ℝ) + 2) ^ K * Real.exp (K * T) := by
        refine mul_le_mul (mul_le_mul h1 hp hp0 hK0) he (Real.exp_pos _).le
          (mul_nonneg hK0 (by positivity))
    _ = _ := rfl

/-- **(B26) on the bare law in the M2 constant shape** `K(2n+2)^K e^{KT}` (as `RDHyps.b26`), for
every real `T` (for `T < 0` the bare mask vanishes). -/
theorem b26_bare_M2 (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ)
    (t : ℕ) {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ) (hμ : ∀ τ σ, 0 ≤ μ τ σ)
    (hμ1 : ∀ τ, ∑ σ, μ τ σ ≤ 1) (Zw : Word d t → ℝ) (hZw : ∀ w, 0 ≤ Zw w)
    (ℰ : Word d t → Sp → St → ℝ)
    {cU CU cQ KQ : ℝ} {CQ : ℕ} (hcU : 0 < cU) (hCU : 0 < CU) (hcQ : 0 < cQ) (hKQ : 0 ≤ KQ)
    (hU7 : ∀ w : Word d t, (P.bareRun w).isSome → ∀ τ : St,
      ∑ σ, μ τ σ * Real.exp (cU * ℰ w σ τ) ≤ Real.exp (CU * (Zw w + biasBare P w)))
    (hQ1 : Q1Word P t Zw cQ (KQ * (2 * (n : ℝ) + 2) ^ CQ)) (τ : St) :
    bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (cstar cU CU cQ * ℰ w σ τ)) ≤
      b26K KQ CQ cQ * (2 * (n : ℝ) + 2) ^ b26K KQ CQ cQ * Real.exp (b26K KQ CQ cQ * T) := by
  have hK0 : 0 ≤ b26K KQ CQ cQ := le_trans hcQ.le (le_max_right _ _)
  have hR0 : 0 ≤ b26K KQ CQ cQ * (2 * (n : ℝ) + 2) ^ b26K KQ CQ cQ *
      Real.exp (b26K KQ CQ cQ * T) := by positivity
  rcases lt_or_ge T 0 with hT | hT
  · rw [bareE_eq_zero_of_neg P Qd n hT]; exact hR0
  · exact (b26_bare hd P Qd n T t μ hμ hμ1 Zw hZw ℰ hcU hCU hcQ hU7 hQ1 τ).trans
      (shape_le hKQ hT)

/-! ### The repaired RD13 shapes -/

/-- **(N17) in the repaired form R3** (derivation A R3, B R3; `levels.md:249–251`, `:3`, `:156`):
for every `b₀ > 0` (U-12), at every bare-simple word and every status datum `τ`, with the spin sample
`σ ∼ μ` integrated **inside** the moment; the constants `c17 b₀`, `C17 b₀` are fixed before the
instance and before `τ`.  `F b₀ w σ τ` is the (N17) score at span exponent `b₀`
(`Σ_i e^{-b₀ m_i}[B_i² + J_i² + Σ_r e^{κ'r}(|A_i(r)|² + |E_i(r)|)]`, abstract here). -/
def N17R3 (P : DirectedProblem V d) (t : ℕ) {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ)
    (Zw : Word d t → ℝ) (F : ℝ → Word d t → Sp → St → ℝ) (c17 C17 : ℝ → ℝ) : Prop :=
  ∀ b₀, 0 < b₀ → ∀ w : Word d t, (P.bareRun w).isSome → ∀ τ : St,
    ∑ σ, μ τ σ * Real.exp (c17 b₀ * F b₀ w σ τ) ≤ Real.exp (C17 b₀ * (Zw w + biasBare P w))

/-- The (R19) window sum `Σ_{s,m} e^{-b₀ m} W_{s,m}²` (index ranges as in `RDHyps.r19`). -/
def winSum (t : ℕ) (b₀ : ℝ) (W : ℕ → ℕ → ℝ) : ℝ :=
  ∑ s' ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) * W s' m' ^ 2

/-- **The pathwise (R19) domination** (`readout.md:48–50`: "apply (N17) with a smaller span
exponent. A subinterval of length `h` belongs to at most `m` intervals of length `m`, and
`Σ_{m≥h} m e^{-b₀m} ≤ C e^{-b₀h/2}`"; with (N16) for `W² ≤ C·(B² + J² + …)`): at every bare-simple
word, every spin sample and every status datum, the window sum at `b₀` is at most
`Aro b₀ · (N17 score at b₀/2) + Bro b₀ · Z`. -/
def R19Dom (P : DirectedProblem V d) (t : ℕ) {Sp St : Type*} (Zw : Word d t → ℝ)
    (F : ℝ → Word d t → Sp → St → ℝ) (Wenv : Word d t → Sp → St → ℕ → ℕ → ℝ)
    (Aro Bro : ℝ → ℝ) : Prop :=
  ∀ b₀, 0 < b₀ → ∀ w : Word d t, (P.bareRun w).isSome → ∀ (σ : Sp) (τ : St),
    winSum t b₀ (Wenv w σ τ) ≤ Aro b₀ * F (b₀ / 2) w σ τ + Bro b₀ * Zw w

/-- **RD13 = (R19), repaired shape** (derivation A R-L1, B R4): the forecast envelopes depend on
`η = (σ, τ)`; the bound holds for every `b₀ > 0` and every status datum `τ`, with `σ ∼ μ` integrated
inside; `c19 b₀`, `C19 b₀` are fixed before the instance (cf. the frozen `RDHyps.r19`,
`AHRDModel.lean:628–631`, whose `Wenv` reads the bare word only). -/
def R19Rep (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ) (Wenv : Word d t → Sp → St → ℕ → ℕ → ℝ)
    (c19 C19 : ℝ → ℝ) : Prop :=
  ∀ b₀, 0 < b₀ → ∀ τ : St,
    bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (c19 b₀ * winSum t b₀ (Wenv w σ τ))) ≤
      C19 b₀ * (2 * (n : ℝ) + 2) ^ C19 b₀ * Real.exp (C19 b₀ * T)

/-- The explicit (R19) rate: `admRate (c17 (b₀/2)) (C17 (b₀/2)) (Aro b₀) (Bro b₀) c_Q`. -/
def c19Of (c17 C17 Aro Bro : ℝ → ℝ) (cQ b₀ : ℝ) : ℝ :=
  admRate (c17 (b₀ / 2)) (C17 (b₀ / 2)) (Aro b₀) (Bro b₀) cQ

/-- **RD13 from (N17)** (`readout.md:48`, "(R19) … Indeed apply (N17) with a smaller span exponent";
derivations A §8.4 route D, B §10 route 2).  Inputs, each one named step: (N17) in the R3 form at
`b₀/2`; the pathwise domination; (Q1) for words (`transport.md:3`).  Output: `R19Rep` with
`c19 = c19Of …` and the constant `C19 = b26K K_Q C_Q c_Q`, independent of `b₀`, `τ` and the
instance. -/
theorem r19rep_of_n17 (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ)
    (T : ℝ) (t : ℕ) {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ) (hμ : ∀ τ σ, 0 ≤ μ τ σ)
    (hμ1 : ∀ τ, ∑ σ, μ τ σ ≤ 1) (Zw : Word d t → ℝ) (hZw : ∀ w, 0 ≤ Zw w)
    (F : ℝ → Word d t → Sp → St → ℝ) (Wenv : Word d t → Sp → St → ℕ → ℕ → ℝ)
    (c17 C17 Aro Bro : ℝ → ℝ) {cQ KQ : ℝ} {CQ : ℕ} (hcQ : 0 < cQ) (hKQ : 0 ≤ KQ)
    (hc17 : ∀ b₀, 0 < b₀ → 0 < c17 b₀) (hC17 : ∀ b₀, 0 < b₀ → 0 ≤ C17 b₀)
    (hAro : ∀ b₀, 0 < b₀ → 0 < Aro b₀) (hBro : ∀ b₀, 0 < b₀ → 0 ≤ Bro b₀)
    (hN17 : N17R3 P t μ Zw F c17 C17) (hdom : R19Dom P t Zw F Wenv Aro Bro)
    (hQ1 : Q1Word P t Zw cQ (KQ * (2 * (n : ℝ) + 2) ^ CQ)) :
    R19Rep P Qd n T t μ Wenv (c19Of c17 C17 Aro Bro cQ) (fun _ => b26K KQ CQ cQ) := by
  intro b₀ hb₀ τ
  have hb2 : 0 < b₀ / 2 := by positivity
  have hK0 : 0 ≤ b26K KQ CQ cQ := le_trans hcQ.le (le_max_right _ _)
  have hR0 : 0 ≤ b26K KQ CQ cQ * (2 * (n : ℝ) + 2) ^ b26K KQ CQ cQ *
      Real.exp (b26K KQ CQ cQ * T) := by positivity
  rcases lt_or_ge T 0 with hT | hT
  · rw [bareE_eq_zero_of_neg P Qd n hT]; exact hR0
  · refine le_trans ?_ (shape_le hKQ hT)
    exact adm_bare hd P Qd n T t (μ τ) (hμ τ) (hμ1 τ) Zw hZw (fun w σ => F (b₀ / 2) w σ τ)
      (fun w σ => winSum t b₀ (Wenv w σ τ)) (hc17 _ hb2) (hC17 _ hb2) (hAro b₀ hb₀)
      (hBro b₀ hb₀) hcQ (fun w hw => hN17 (b₀ / 2) hb2 w hw τ)
      (fun w hw σ => hdom b₀ hb₀ w hw σ τ) hQ1

theorem c19Of_pos {c17 C17 Aro Bro : ℝ → ℝ} {cQ b₀ : ℝ} (hcQ : 0 < cQ) (hb₀ : 0 < b₀)
    (hc17 : ∀ b₀, 0 < b₀ → 0 < c17 b₀) (hC17 : ∀ b₀, 0 < b₀ → 0 < C17 b₀)
    (hAro : ∀ b₀, 0 < b₀ → 0 < Aro b₀) (hBro : ∀ b₀, 0 < b₀ → 0 ≤ Bro b₀) :
    0 < c19Of c17 C17 Aro Bro cQ b₀ := by
  have hb2 : 0 < b₀ / 2 := by positivity
  exact admRate_pos (hc17 _ hb2) (hC17 _ hb2).le (hAro b₀ hb₀) (hBro b₀ hb₀) hcQ
    (Or.inl (hC17 _ hb2))

/-- **The frozen η-free `r19` implies `R19Rep`** (with `Wenv` not reading `(σ, τ)` and `Σμ = 1`):
the repaired shape is never stronger than the frozen field. -/
theorem r19rep_of_frozen (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ) (hμ1 : ∀ τ, ∑ σ, μ τ σ = 1)
    (W0 : Word d t → ℕ → ℕ → ℝ) (c19 C19 : ℝ → ℝ)
    (hfrozen : ∀ b₀, 0 < b₀ → bareE P Qd n T t (fun w _ => Real.exp (c19 b₀ * winSum t b₀ (W0 w))) ≤
      C19 b₀ * (2 * (n : ℝ) + 2) ^ C19 b₀ * Real.exp (C19 b₀ * T)) :
    R19Rep P Qd n T t μ (fun w _ _ => W0 w) c19 C19 := by
  intro b₀ hb₀ τ
  have e : (fun (w : Word d t) (_ : Fin t → Fin m) =>
      ∑ σ, μ τ σ * Real.exp (c19 b₀ * winSum t b₀ (W0 w))) =
      fun w _ => Real.exp (c19 b₀ * winSum t b₀ (W0 w)) := by
    funext w ρ; rw [← sum_mul, hμ1 τ, one_mul]
  simp only [e]
  exact hfrozen b₀ hb₀

/-- The (B26) slot-value sum `Σ_j R⁰_j = Σ_j Σ_x |B_{jx}|²` (`readout.md:72`; index range as in
`RDHyps.b26`). -/
def bslSum (t : ℕ) (Bs : ℕ → Fin d → ℂ) : ℝ := ∑ j ∈ range (t + 1), ∑ x : Fin d, ‖Bs j x‖ ^ 2

/-- **RD13's second field (`b26` for `Σ_j R⁰_j`), repaired shape**: slot values depending on
`η = (σ, τ)`, per status datum, `σ ∼ μ` inside. -/
def B26Rep (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ) (Bsl : Word d t → Sp → St → ℕ → Fin d → ℂ)
    (c26 C26 : ℝ) : Prop :=
  ∀ τ : St, bareE P Qd n T t (fun w _ => ∑ σ, μ τ σ * Real.exp (c26 * bslSum t (Bsl w σ τ))) ≤
    C26 * (2 * (n : ℝ) + 2) ^ C26 * Real.exp (C26 * T)

/-- **`Σ_j R⁰_j` from (N17)** (`readout.md:72`, "`Σ_j R_j⁰` satisfies (B26) by (N17) and the static
price of dummies and empty cuts"): (N17)-R3 at one span exponent `b₁`, the pathwise domination
`Σ_j R⁰_j ≤ A·(N17 score at b₁) + B·Z` (the dummies and empty cuts in `B·Z`), and (Q1). -/
theorem b26rep_of_n17 (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ)
    (T : ℝ) (t : ℕ) {Sp St : Type*} [Fintype Sp] (μ : St → Sp → ℝ) (hμ : ∀ τ σ, 0 ≤ μ τ σ)
    (hμ1 : ∀ τ, ∑ σ, μ τ σ ≤ 1) (Zw : Word d t → ℝ) (hZw : ∀ w, 0 ≤ Zw w)
    (F : ℝ → Word d t → Sp → St → ℝ) (Bsl : Word d t → Sp → St → ℕ → Fin d → ℂ)
    (c17 C17 : ℝ → ℝ) {b₁ A B cQ KQ : ℝ} {CQ : ℕ} (hb₁ : 0 < b₁) (hcQ : 0 < cQ) (hKQ : 0 ≤ KQ)
    (hc17 : 0 < c17 b₁) (hC17 : 0 ≤ C17 b₁) (hA : 0 < A) (hB : 0 ≤ B)
    (hN17 : N17R3 P t μ Zw F c17 C17)
    (hdom : ∀ w : Word d t, (P.bareRun w).isSome → ∀ (σ : Sp) (τ : St),
      bslSum t (Bsl w σ τ) ≤ A * F b₁ w σ τ + B * Zw w)
    (hQ1 : Q1Word P t Zw cQ (KQ * (2 * (n : ℝ) + 2) ^ CQ)) :
    B26Rep P Qd n T t μ Bsl (admRate (c17 b₁) (C17 b₁) A B cQ) (b26K KQ CQ cQ) := by
  intro τ
  have hK0 : 0 ≤ b26K KQ CQ cQ := le_trans hcQ.le (le_max_right _ _)
  have hR0 : 0 ≤ b26K KQ CQ cQ * (2 * (n : ℝ) + 2) ^ b26K KQ CQ cQ *
      Real.exp (b26K KQ CQ cQ * T) := by positivity
  rcases lt_or_ge T 0 with hT | hT
  · rw [bareE_eq_zero_of_neg P Qd n hT]; exact hR0
  · refine le_trans ?_ (shape_le hKQ hT)
    exact adm_bare hd P Qd n T t (μ τ) (hμ τ) (hμ1 τ) Zw hZw (fun w σ => F b₁ w σ τ)
      (fun w σ => bslSum t (Bsl w σ τ)) hc17 hC17 hA hB hcQ (fun w hw => hN17 b₁ hb₁ w hw τ)
      (fun w hw σ => hdom w hw σ τ) hQ1

end Bare

/-! ### The joint law of `η = (σ, τ)` (R4) and the integrated form of R-L1 -/

section Joint

variable {Sp St : Type*} [Fintype Sp] [MeasurableSpace Sp] [MeasurableSpace St]

/-- The law of `η = (σ, τ)` with `σ ∼ μ` independent of `τ ∼ ν` (R4: "σ ∼ μ independently of
`(P, τ)`", W-L §4.2, `projection.md:104, 175`). -/
def jointLaw (μ : Sp → ℝ) (ν : Measure St) : Measure (Sp × St) :=
  ∑ σ, ENNReal.ofReal (μ σ) • ν.map (fun τ => (σ, τ))

theorem jointLaw_isProb (μ : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) (ν : Measure St)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (jointLaw μ ν) := by
  constructor
  rw [jointLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  have : ∀ σ : Sp, (ν.map (fun τ => (σ, τ))) Set.univ = 1 := fun σ => by
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp only [this, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => hμ σ), hμ1, ENNReal.ofReal_one]

/-- **Integration against the joint law.** If `Σ_σ μ σ G(σ, τ) ≤ B` for **every** status datum `τ`
and `B ≥ 0`, then `∫ G ∂(jointLaw μ ν) ≤ B` (no integrability hypothesis: if `G` is not integrable the
Bochner integral is `0`). -/
theorem integral_jointLaw_le (μ : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (ν : Measure St)
    [IsProbabilityMeasure ν] (G : Sp × St → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ τ, ∑ σ, μ σ * G (σ, τ) ≤ B) : ∫ η, G η ∂(jointLaw μ ν) ≤ B := by
  by_cases hint : Integrable G (jointLaw μ ν)
  · have hint' : ∀ σ ∈ (univ : Finset Sp),
        Integrable G (ENNReal.ofReal (μ σ) • ν.map (fun τ => (σ, τ))) :=
      integrable_finsetSum_measure.1 hint
    -- each component
    have hcomp : ∀ σ, Integrable (fun τ => μ σ * G (σ, τ)) ν ∧
        (ENNReal.ofReal (μ σ)).toReal • ∫ η, G η ∂(ν.map (fun τ => (σ, τ))) =
          ∫ τ, μ σ * G (σ, τ) ∂ν := by
      intro σ
      rcases (hμ σ).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hc0 : ENNReal.ofReal (μ σ) ≠ 0 := by simpa using hpos
        have hi : Integrable G (ν.map (fun τ => (σ, τ))) :=
          (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).1 (hint' σ (mem_univ σ))
        have hm : AEMeasurable (fun τ : St => (σ, τ)) ν := measurable_prodMk_left.aemeasurable
        have hi' : Integrable (fun τ => G (σ, τ)) ν :=
          (integrable_map_measure hi.aestronglyMeasurable hm).1 hi
        refine ⟨hi'.const_mul (μ σ), ?_⟩
        rw [integral_map hm hi.aestronglyMeasurable, ENNReal.toReal_ofReal (hμ σ), smul_eq_mul,
          integral_const_mul]
    rw [jointLaw, integral_finsetSum_measure hint']
    simp_rw [integral_smul_measure]
    rw [sum_congr rfl fun σ _ => (hcomp σ).2,
      ← integral_finsetSum _ fun σ _ => (hcomp σ).1]
    calc ∫ τ, ∑ σ, μ σ * G (σ, τ) ∂ν ≤ ∫ _τ, B ∂ν :=
          integral_mono (integrable_finsetSum _ fun σ _ => (hcomp σ).1) (integrable_const B) h
      _ = B := by simp
  · rw [integral_undef hint]; exact hB

/-- **R-L1 step 2, the integrated form of RD13**: with `ΦHid = Sp × St` and `μΦ = jointLaw μ ν`
(R4), `R19Rep` gives `∫ η, bareE(exp(c19 b₀ Σ e^{-b₀m} Wenv(w, η)²)) ∂μΦ ≤ C19(2n+2)^{C19}e^{C19 T}`,
the shape of the root's integrated `RDHyps.r10` and of `d6phiDefs.CertCount`. -/
theorem r19rep_integrated {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (μ : Sp → ℝ)
    (hμ : ∀ σ, 0 ≤ μ σ) (Wenv : Word d t → Sp → St → ℕ → ℕ → ℝ) (c19 C19 : ℝ → ℝ)
    (hC19 : ∀ b₀, 0 < b₀ → 0 ≤ C19 b₀) (hR : R19Rep P Qd n T t (fun _ => μ) Wenv c19 C19)
    (ν : Measure St) [IsProbabilityMeasure ν] (b₀ : ℝ) (hb₀ : 0 < b₀) :
    ∫ η, bareE P Qd n T t (fun w _ => Real.exp (c19 b₀ * winSum t b₀ (Wenv w η.1 η.2)))
      ∂(jointLaw μ ν) ≤ C19 b₀ * (2 * (n : ℝ) + 2) ^ C19 b₀ * Real.exp (C19 b₀ * T) := by
  have hC := hC19 b₀ hb₀
  refine integral_jointLaw_le μ hμ ν _ (by positivity) fun τ => ?_
  rw [sum_mul_bareE]
  exact hR b₀ hb₀ τ

/-- **Integrability against the joint law.** If every slice `τ ↦ G(σ, τ)` is integrable-bounded by
the pointwise mixture bound (`G ≥ 0`, `Σ_σ μ σ G(σ, τ) ≤ B`) and `G` is measurable, then `G` is
integrable for `jointLaw μ ν`. -/
theorem integrable_jointLaw (μ : Sp → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (ν : Measure St)
    [IsProbabilityMeasure ν] (G : Sp × St → ℝ) (hGm : Measurable G) (hG : ∀ η, 0 ≤ G η) {B : ℝ}
    (h : ∀ τ, ∑ σ, μ σ * G (σ, τ) ≤ B) : Integrable G (jointLaw μ ν) := by
  rw [jointLaw]
  refine integrable_finsetSum_measure.2 fun σ _ => ?_
  rcases (hμ σ).eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, zero_smul]; exact integrable_zero_measure
  · have hc0 : ENNReal.ofReal (μ σ) ≠ 0 := by simpa using hpos
    refine (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).2 ?_
    have hm : AEMeasurable (fun τ : St => (σ, τ)) ν := measurable_prodMk_left.aemeasurable
    refine (integrable_map_measure hGm.aestronglyMeasurable hm).2 ?_
    refine Integrable.mono' (integrable_const (B / μ σ))
      (hGm.comp measurable_prodMk_left).aestronglyMeasurable (Filter.Eventually.of_forall
        fun τ => ?_)
    simp only [Function.comp, Real.norm_eq_abs, abs_of_nonneg (hG _)]
    rw [le_div_iff₀ hpos, mul_comm]
    exact le_trans (single_le_sum (f := fun σ' => μ σ' * G (σ', τ))
      (fun σ' _ => mul_nonneg (hμ σ') (hG _)) (mem_univ σ)) (h τ)

/-- **RD13, repaired, in the M2 integrated shape** (`Integrable ∧ ∫ ≤`, as `RDHyps.r10` and B's R4):
`ΦHid = Sp × St`, `μΦ = jointLaw μ ν`. -/
def R19RepInt {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
    (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (μ : Sp → ℝ) (ν : Measure St)
    (Wenv : Word d t → Sp → St → ℕ → ℕ → ℝ) (c19 C19 : ℝ → ℝ) : Prop :=
  ∀ b₀, 0 < b₀ →
    Integrable (fun η : Sp × St => bareE P Qd n T t
      (fun w _ => Real.exp (c19 b₀ * winSum t b₀ (Wenv w η.1 η.2)))) (jointLaw μ ν) ∧
    ∫ η, bareE P Qd n T t (fun w _ => Real.exp (c19 b₀ * winSum t b₀ (Wenv w η.1 η.2)))
      ∂(jointLaw μ ν) ≤ C19 b₀ * (2 * (n : ℝ) + 2) ^ C19 b₀ * Real.exp (C19 b₀ * T)

/-- `R19Rep` (pointwise in the status datum) plus measurability of the envelopes in `η` gives the
integrated M2 shape `R19RepInt`. -/
theorem r19repInt_of_rep {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) (μ : Sp → ℝ)
    (hμ : ∀ σ, 0 ≤ μ σ) (Wenv : Word d t → Sp → St → ℕ → ℕ → ℝ) (c19 C19 : ℝ → ℝ)
    (hC19 : ∀ b₀, 0 < b₀ → 0 ≤ C19 b₀) (hR : R19Rep P Qd n T t (fun _ => μ) Wenv c19 C19)
    (hmeas : ∀ w s' m', Measurable (fun η : Sp × St => Wenv w η.1 η.2 s' m'))
    (ν : Measure St) [IsProbabilityMeasure ν] : R19RepInt P Qd n T t μ ν Wenv c19 C19 := by
  intro b₀ hb₀
  refine ⟨?_, r19rep_integrated P Qd n T t μ hμ Wenv c19 C19 hC19 hR ν b₀ hb₀⟩
  have hGm : Measurable (fun η : Sp × St => bareE P Qd n T t
      (fun w _ => Real.exp (c19 b₀ * winSum t b₀ (Wenv w η.1 η.2)))) := by
    unfold bareE winSum
    refine Finset.measurable_sum _ fun w _ => ?_
    split_ifs
    · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
      refine Measurable.exp (measurable_const.mul ?_)
      refine Finset.measurable_sum (f := fun (s' : ℕ) (η : Sp × St) =>
        ∑ m' ∈ Icc 1 (t+1), Real.exp (-(b₀ * m')) * Wenv w η.1 η.2 s' m' ^ 2)
        (range (t+1)) fun s' _ => ?_
      refine Finset.measurable_sum (f := fun (m' : ℕ) (η : Sp × St) =>
        Real.exp (-(b₀ * m')) * Wenv w η.1 η.2 s' m' ^ 2)
        (Icc 1 (t+1)) fun m' _ => ?_
      exact measurable_const.mul ((hmeas w s' m').pow_const 2)
    · exact measurable_const
  refine integrable_jointLaw μ hμ ν _ hGm (fun η => bareE_nonneg P Qd n T t _
    fun w ρ => (Real.exp_pos _).le) (B := C19 b₀ * (2 * (n : ℝ) + 2) ^ C19 b₀ *
      Real.exp (C19 b₀ * T)) fun τ => ?_
  rw [sum_mul_bareE]
  exact hR b₀ hb₀ τ

end Joint

end CritFPTAS.Probe2A5
