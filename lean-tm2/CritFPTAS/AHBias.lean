import CritFPTAS.AHGibbs
import CritFPTAS.AHMask

/-!
# APPROXHYP M1, node D5 (BIAS): the occupancy biases, `𝒴` and the concrete mask `M_T`

Design: `formalization/reports/APPROXHYP-design.md` §2.5 D5, §2.6 V-ASM (mask step), §5 item 2.
Log: §6.7.

Sources (verbatim):

* `proof/static.md:5–8`: "`p=1/d, q=1−p, p₀=1/(d+1)`, `y(v)=E_Gσ_v−p₀`, `Y₀=Σ_{i=1}^t y(v_i)²`,
  `𝒴=Σ_{i=1}^t Σ_{v∈N[v_i]} y(v)²`. The departed pivots are `v_1,…,v_t`."
* `proof/pivots.md:106`: "At each pivot round up `Σ_{x∈N[v_i]}(E_Gσ_x−p₀)²` to a multiple of
  `1/(n+1)`, and put `M_T` equal to the indicator that the rounded sum along the path is at most
  `T=C L_s`."
* `proof/pivots.md:115`: "The rounding error is less than one. Thus by (V9) the mask discards at
  most `s/4` in norm."
* `proof/pivots.md:28–32`: "With `c_*=(1−d^{−2})^{−1}` … Their multiplier is
  `(1−p₀)^{−1}q^{1−t}=q^{−t}/c_*`".
* `proof/algorithm.md:7` ("A directed problem consists of an induced graph `G` on at most `n`
  vertices"): the original graph is `G[S]` (`P.GS`), with hard-core measure `μ_{G[S],λ_c}`
  (`AHGibbs.hardcoreProb P.G (lamc d) P.S`), so `N[v]` is the closed neighbourhood in `P.GS`.

## Definitions (sorry-free)

* `pd d = 1/d` (`p`), `p0 d = 1/(d+1)` (`p₀`), `cstar d = (1 − d⁻²)⁻¹` (`c_*`); `q` is the existing
  `qd d = (d−1)/d`.
* `gibbsMarg P v = E_{G[S]} σ_v`, `biasAt P v = y(v)`,
  `vertexCost P v = Σ_{x ∈ N_{G[S]}[v]} y(x)²`.
* `biasCharge P = 𝒴`: `Σ` of `vertexCost` over the departed pivots (the current vertices of the live
  prefixes, `cumSum P.liveP`).
* `maskV P n T = M_T`: the instance of `AHMask.maskT` (node T5, proved) at the concrete vertex cost.

## Main statements (frozen)

* `cstar_mul_eq` — `c_* (1−p₀)⁻¹ q = 1`, the scalar of (V3).
* `biasCharge_le_maskSum`, `maskSum_le_biasCharge` — the rounding: `𝒴 ≤ rounded ≤ 𝒴 + t/(n+1)`.
* `mask_loss` — V-ASM step 1 (V4 F2 item 1): from the (V9) sum at one level, the mask discards at
  most `e^{c(1−T)}` times that sum, in squared live norm.
-/

namespace CritFPTAS.AH

open Finset

/-- `p = 1/d` (`static.md:5`). -/
noncomputable def pd (d : ℕ) : ℝ := 1 / (d : ℝ)

/-- `p₀ = 1/(d+1)` (`static.md:5`). -/
noncomputable def p0 (d : ℕ) : ℝ := 1 / ((d : ℝ) + 1)

/-- `c_* = (1 − d⁻²)⁻¹` (`pivots.md:28`). -/
noncomputable def cstar (d : ℕ) : ℝ := (1 - ((d : ℝ) ^ 2)⁻¹)⁻¹

theorem pd_add_qd {d : ℕ} (hd : 1 ≤ d) : pd d + qd d = 1 := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  unfold pd qd
  field_simp
  ring

theorem p0_lt_one {d : ℕ} (hd : 1 ≤ d) : p0 d < 1 := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold p0
  rw [div_lt_one (by linarith)]
  linarith

theorem p0_pos (d : ℕ) : 0 < p0 d := by unfold p0; positivity

/-- **The scalar of (V3)** (`pivots.md:32`): `c_* (1−p₀)⁻¹ q = 1`, i.e.
`(1−p₀)^{−1} q^{1−t} = q^{−t}/c_*`. -/
theorem cstar_mul_eq {d : ℕ} (hd : 2 ≤ d) : cstar d * (1 - p0 d)⁻¹ * qd d = 1 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) ≠ 0 := by linarith
  have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  have e1 : (1 - ((d : ℝ) ^ 2)⁻¹) = ((d : ℝ) - 1) * ((d : ℝ) + 1) / (d : ℝ) ^ 2 := by
    field_simp; ring
  have e2 : (1 - 1 / ((d : ℝ) + 1)) = (d : ℝ) / ((d : ℝ) + 1) := by field_simp; ring
  unfold cstar p0 qd
  rw [e1, e2]
  field_simp

section Bias

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `E_G σ_v` (`static.md:6`): the hard-core occupation probability of `v` in the original graph
`G[S]` at `λ_c`. -/
noncomputable def gibbsMarg (v : V) : ℝ :=
  hardcoreProb P.G (lamc d) P.S (fun I => v ∈ I)

/-- `y(v) = E_G σ_v − p₀` (`static.md:6`). -/
noncomputable def biasAt (v : V) : ℝ := gibbsMarg P v - p0 d

/-- The **vertex cost** `Σ_{x ∈ N[v]} y(x)²` (`pivots.md:106`, `static.md:7`), `N[v]` the closed
neighbourhood in the original graph `G[S]`. -/
noncomputable def vertexCost (v : V) : ℝ :=
  ∑ x ∈ insert v (P.GS.neighborFinset v), biasAt P x ^ 2

/-- **`𝒴`** (`static.md:7`): the sum of the vertex costs over the departed pivots `v_1, …, v_t`,
i.e. over the current vertices of the live prefixes of lengths `0, …, t−1`. -/
noncomputable def biasCharge : Fn d :=
  cumSum P.liveP (fun _ w => match P.run w with
    | some st => vertexCost P st.cur
    | none => 0)

/-- **The rounded mask `M_T`** (`pivots.md:106`): node T5's `maskT` at the concrete vertex cost. -/
noncomputable def maskV (n : ℕ) (T : ℝ) : Fn d := maskT P (vertexCost P) n T

theorem vertexCost_nonneg (v : V) : 0 ≤ vertexCost P v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem maskV_mem (n : ℕ) (T : ℝ) (t : ℕ) (w : Word d t) :
    maskV P n T t w = 0 ∨ maskV P n T t w = 1 := by
  unfold maskV maskT
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

open Classical in
/-- **Rounding, lower side** (`pivots.md:106`): `𝒴 ≤ rounded sum`, i.e.
`biasCharge ≤ maskSum/(n+1)`. -/
theorem biasCharge_le_maskSum (n : ℕ) : ∀ (t : ℕ) (w : Word d t),
    biasCharge P t w ≤ (maskSum P (vertexCost P) n t w : ℝ) / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro t
  induction t with
  | zero => intro w; simp [biasCharge, cumSum, maskSum, DirectedProblem.liveSumN]
  | succ t ih =>
    intro w
    have e1 : biasCharge P (t + 1) w = biasCharge P t (Fin.tail w) +
        (if P.liveP t (Fin.tail w) then (match P.run (Fin.tail w) with
          | some st => vertexCost P st.cur
          | none => 0) else 0) := rfl
    have e2 : maskSum P (vertexCost P) n (t + 1) w = maskSum P (vertexCost P) n t (Fin.tail w) +
        (if (P.run (Fin.tail w)).isSome then maskInc P (vertexCost P) n t (Fin.tail w) (w 0)
          else 0) := rfl
    rw [e1, e2, Nat.cast_add, add_div]
    refine add_le_add (ih _) ?_
    rcases hst : P.run (Fin.tail w) with _ | st
    · simp [DirectedProblem.liveP, DirectedProblem.live, hst]
    · have hl : P.liveP t (Fin.tail w) := by simp [DirectedProblem.liveP, DirectedProblem.live, hst]
      rw [if_pos hl]
      simp only [hst, Option.isSome_some, if_true, maskInc]
      rw [le_div_iff₀ hn, mul_comm]
      exact Nat.le_ceil _

open Classical in
/-- **Rounding, upper side** (`pivots.md:115`, "The rounding error is less than one"): on every
history of length `t`, `rounded sum ≤ 𝒴 + t/(n+1)`. -/
theorem maskSum_le_biasCharge (n : ℕ) : ∀ (t : ℕ) (w : Word d t),
    (maskSum P (vertexCost P) n t w : ℝ) / ((n : ℝ) + 1) ≤
      biasCharge P t w + (t : ℝ) / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro t
  induction t with
  | zero => intro w; simp [biasCharge, cumSum, maskSum, DirectedProblem.liveSumN]
  | succ t ih =>
    intro w
    have e1 : biasCharge P (t + 1) w = biasCharge P t (Fin.tail w) +
        (if P.liveP t (Fin.tail w) then (match P.run (Fin.tail w) with
          | some st => vertexCost P st.cur
          | none => 0) else 0) := rfl
    have e2 : maskSum P (vertexCost P) n (t + 1) w = maskSum P (vertexCost P) n t (Fin.tail w) +
        (if (P.run (Fin.tail w)).isSome then maskInc P (vertexCost P) n t (Fin.tail w) (w 0)
          else 0) := rfl
    have key : ((if (P.run (Fin.tail w)).isSome then maskInc P (vertexCost P) n t (Fin.tail w) (w 0)
          else 0 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤
        (if P.liveP t (Fin.tail w) then (match P.run (Fin.tail w) with
          | some st => vertexCost P st.cur
          | none => 0) else 0) + 1 / ((n : ℝ) + 1) := by
      rcases hst : P.run (Fin.tail w) with _ | st
      · simp [DirectedProblem.liveP, DirectedProblem.live, hst]
        positivity
      · have hl : P.liveP t (Fin.tail w) := by
          simp [DirectedProblem.liveP, DirectedProblem.live, hst]
        rw [if_pos hl]
        simp only [hst, Option.isSome_some, if_true, maskInc]
        have hc := Nat.ceil_lt_add_one (mul_nonneg hn.le (vertexCost_nonneg P st.cur))
        have e3 : (vertexCost P st.cur + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
            ((n : ℝ) + 1) * vertexCost P st.cur + 1 := by
          field_simp
        rw [div_le_iff₀ hn, e3]
        exact hc.le
    rw [e1, e2, Nat.cast_add, add_div, Nat.cast_succ, add_div]
    have := ih (Fin.tail w)
    linarith

open Classical in
/-- **V-ASM step 1, the mask** (`pivots.md:115`; V4 F2 item 1): if at the level `t` the (V9) sum
`Σ_{w live} (d!d)^{-t} (UA)² e^{c𝒴}` is at most `C`, then
`‖(1 − M_T) UA‖²_{L²(μ_t)} ≤ e^{c(1−T)} C`.  (On a live history `t < n + 1`, so a rejected path has
`𝒴 > T − 1`.)  Here `b` is any step factor (the damping `U`). -/
theorem mask_loss (hd : 2 ≤ d) (b : Factor d) {n t : ℕ} (hn : P.S.card ≤ n) {c C T : ℝ}
    (hc : 0 < c)
    (h9 : ∑ w : Word d t, (if P.live w then mass d t * ((P.toTree hd).exactA b t w) ^ 2 *
        Real.exp (c * biasCharge P t w) else 0) ≤ C) :
    (P.toTree hd).levelNormSq
        (fun tt w => (1 - maskV P n T tt w) * (P.toTree hd).exactA b tt w) t ≤
      Real.exp (c * (1 - T)) * C := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hE : 0 ≤ Real.exp (c * (1 - T)) := (Real.exp_pos _).le
  calc (P.toTree hd).levelNormSq
        (fun tt w => (1 - maskV P n T tt w) * (P.toTree hd).exactA b tt w) t
      ≤ ∑ w : Word d t, Real.exp (c * (1 - T)) * (if P.live w then mass d t *
          ((P.toTree hd).exactA b t w) ^ 2 * Real.exp (c * biasCharge P t w) else 0) := by
        unfold DeletionTree.levelNormSq
        refine Finset.sum_le_sum fun w _ => ?_
        have hlive : (P.toTree hd).live w ↔ P.live w := Iff.rfl
        by_cases hl : P.live w
        · rw [if_pos (hlive.2 hl), if_pos hl]
          dsimp only
          have hm : 0 ≤ mass d t := by unfold mass; positivity
          rcases maskV_mem P n T t w with h0 | h1
          · rw [h0, sub_zero, one_mul]
            -- a rejected live path has `𝒴 > T − 1`
            have hrej : ¬ ((maskSum P (vertexCost P) n t w : ℝ) / ((n : ℝ) + 1) ≤ T) := by
              intro hle
              have : maskV P n T t w = 1 := by
                unfold maskV maskT; rw [if_pos hle]
              rw [h0] at this; exact zero_ne_one this
            have hup := maskSum_le_biasCharge P n t w
            obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
            have I := P.run_inv w st hst
            have hRpos : 1 ≤ st.R.card := Finset.card_pos.2 ⟨_, I.cur_mem⟩
            have htn : (t : ℝ) < (n : ℝ) + 1 := by
              have : t < n + 1 := by have := I.card; omega
              exact_mod_cast this
            have htn' : (t : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hn1).2 htn
            have hY : T - 1 < biasCharge P t w := by rw [not_le] at hrej; linarith
            have hexp : 1 ≤ Real.exp (c * (1 - T)) * Real.exp (c * biasCharge P t w) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
            calc mass d t * (P.toTree hd).exactA b t w ^ 2
                = mass d t * (P.toTree hd).exactA b t w ^ 2 * 1 := by ring
              _ ≤ mass d t * (P.toTree hd).exactA b t w ^ 2 *
                  (Real.exp (c * (1 - T)) * Real.exp (c * biasCharge P t w)) :=
                  mul_le_mul_of_nonneg_left hexp (mul_nonneg hm (sq_nonneg _))
              _ = _ := by ring
          · rw [h1, sub_self, zero_mul]
            have : (0 : ℝ) ^ 2 = 0 := by norm_num
            rw [this, mul_zero]
            exact mul_nonneg hE (mul_nonneg (mul_nonneg hm (sq_nonneg _)) (Real.exp_pos _).le)
        · rw [if_neg (fun h => hl (hlive.1 h)), if_neg hl, mul_zero]
    _ = Real.exp (c * (1 - T)) * ∑ w : Word d t, (if P.live w then mass d t *
          ((P.toTree hd).exactA b t w) ^ 2 * Real.exp (c * biasCharge P t w) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (c * (1 - T)) * C := mul_le_mul_of_nonneg_left h9 hE

end Bias

end CritFPTAS.AH
