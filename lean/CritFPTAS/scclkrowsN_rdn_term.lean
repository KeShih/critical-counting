import CritFPTAS.SCClkRowsRd
import CritFPTAS.WalksPaths
import CritFPTAS.WalksModel
import CritFPTAS.WalksPairs
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# scclkrows plan-v2 sub-node `rdn_term` ([REST-TERM]): the rest bound for the terminal term

Round-2 prover, 2026-12-23. **Proved, sorry-free**, axioms `[propext, Classical.choice, Quot.sound]`.
Frozen statement: `SCClkRowsRdNodes.lean:59` (`N.rdn_term`, sha256 `9ced1a9c…`), propositions
`RdTermNode`/`RdTermStmt` of `SCClkRowsRd.lean` (sha256 `6f864e4a…`, §N). Signature copied verbatim
from `frozen/scclkrows/plan2/PlanSigs2.lean:43` (node-file convention, report §11.2, §14.4):
`NP.rdn_term`, and `NP.rdn_term_proof` (the same theorem under the prover-task name). Of the eight
`may_assume` hypotheses the proof uses `H_intW_sq_le`, `H_dyadic_cs`, `H_rdn_chain`
(`NP.rdn_term_main (hd) (H_intW_sq_le) (H_dyadic_cs) (H_rdn_chain) : RdTermNode d`).
Design report: `formalization/reports/SCCLKROWS-design.md`, entry "Prover result: `rdn_term`".

Source (clocks.md §5): "For the rest expand both prefix series. Write `k, L` for the total number and
total length of their pieces … In the terminal term the sole `Y_δ` supplies one main piece and the
other is trivial. Group terms by the least dyadic `r ≥ max(1+k+L, b)`. For `x ≠ v` the positive bound
`D_r(v,x)` for that group satisfies (C15) … The terminal time gives exponential decay … By
Cauchy–Schwarz on the dyadic sum, the total squared norm of the remaining entries of row `v` on a
target set `U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`".

## Proof (all on the concrete objects of `SCClkRowsRd`)

* **(C10) with activity factors** (§T5–§T6): `|A_r(y,z)| ≤ dK a_z Σ_{l≤cutL} IW_l(y,z)` for `y ≠ z`
  (`rdn_term_A_le_act`, the proof of `rd_A_le` without `a_z ≤ λ`), `|A_r(y,y)| ≤ C_A`; at the terminal
  time `|Y(w,w')| ≤ d Σ_m IW^δ_m(w,w')` for `w ≠ w'` (`rdn_term_Y_off`: posterior = hard-core covariance on
  the available set, `SCGen.op_cov`, `|opathW| = d·intW·p_last`) and `|Y(w,w)| a_w ≤ [w available]`
  (`rdn_term_Y_diag`).
* **Activity extraction** (§T7, `rdn_term_extract`): `|B_r| ≤ β^{|r|} B̃_r` and, off the diagonal,
  `|B_r(u,w)| ≤ β^{|r|} a_w B̃_r(u,w)` with `B̃_r = ∏_i (1 + Σ_{q∈slot_i} ω IW_q)` (`rdn_term_Bt`), so the
  diagonal `a_w^{-1}` of `Y_δ` is cancelled by the prefix entering `w` (clocks.md (C10)). Per record
  (§T9, `rdn_term_term_rec`): `|(B Y_δ Bᵀ)(v,x)| ≤ β^{2(j+1)} d Σ_{m ≤ |V|} (B̃ IW^δ_m B̃ᵀ)(v,x)`.
* **Expansion into terms** (§T2, §T10–§T11): `∏(1 + Σ ω IW) = Σ_chains ω^{|c|} K_c` (`rdn_term_Chs_mat`);
  a term is `(m, c₁, c₂)` with matched entry `E = Σ_z K_{c₁++[(κ_δ,m)]}(v,z) K_{c₂}(x,z)` (`rdn_term_E`),
  scale `max(1 + Σ(l+1), m)` (`rdn_term_Scale`), dyadic group `⌈log₂ scale⌉` (`rdn_term_Grp`).
* **(C15), first bound** (§T13 `rdn_term_grp_bound1`, §T14 `rdn_term_momJ_le`): `scale ≤ ∏(l+2)·(m+1)`
  (multiplicative), so the group-`g` part is at most `2^J 2^{-gJ}` times the `J`-th moment
  `Σ_m d(m+1)^J (B̃_J IW^δ_m B̃_Jᵀ)(v,x) ≤ d‖B̃_J‖²‖IW^δ_m‖…`; `‖B̃_J‖ ≤ exp(C ∫u^{-α(J+1)})`
  ((C16), `rdn_term_c16` via `SCClock.riemann_rpow`), `‖IW^δ_m‖ ≤ C e^{-cδm/2}` (`intW_sq_le` at `τ = δ`,
  column sums `Σ_x G_l(x,z) ≤ 2`).
* **(C15), second bound** (`rdn_term_grp_bound2`): weighted Hölder over the group
  (`Real.inner_le_weight_mul_Lp_of_nonneg`), `rdn_chain` per term, total length `≤ 2·2^g ≤ 10·2^g`,
  the chain masses `Σ_c ∏ ωC₀(l+1)²` bounded by (C16); over records Jensen
  (`Real.rpow_arith_mean_le_arith_mean_rpow`); `D₀ = 4`.
* **Close** (§T15 `rdn_term_inst`, §T16): `dyadic_cs` with `J = ⌈14/(2−p')⌉+2` (`J(2−p') > 14 = D₀+10`),
  `α₀ = 1/(2(J+2))`, `δ₀ = 1`; the groups beyond `|V|` by `G_{≤10·2^k} = G` (`rdn_term_tail`); `G[T] ≤ H`
  (`rdn_term_restr_le_exH`, `SCGreen.greenLe_mono_graph`). `C_n = 0`, `j₀ = 0` (the bound holds on every grid).

AI work, Lean-checked in a private farm; not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph
open scoped Matrix

/-! ## §T1. `ℓ²` operator bounds for square matrices (elementary kit) -/

section opn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `‖X‖_{2→2} ≤ K`, in squared form. -/
def rdn_term_Op (X : Matrix V V ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ f : V → ℝ, ∑ x, (∑ y, X x y * f y) ^ 2 ≤ K ^ 2 * ∑ y, f y ^ 2

theorem rdn_term_sq_add_le {ι : Type*} (s : Finset ι) (u w : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hu : ∑ i ∈ s, u i ^ 2 ≤ a ^ 2) (hw : ∑ i ∈ s, w i ^ 2 ≤ b ^ 2) :
    ∑ i ∈ s, (u i + w i) ^ 2 ≤ (a + b) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u w
  have h1 : (∑ i ∈ s, u i * w i) ^ 2 ≤ (a * b) ^ 2 := by
    calc _ ≤ (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, w i ^ 2 := hcs
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hu hw (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
      _ = (a * b) ^ 2 := by ring
  have h2 : ∑ i ∈ s, u i * w i ≤ a * b :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq h1 (mul_nonneg ha hb))
  have e : ∑ i ∈ s, (u i + w i) ^ 2 =
      ∑ i ∈ s, u i ^ 2 + 2 * ∑ i ∈ s, u i * w i + ∑ i ∈ s, w i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith

theorem rdn_term_Op_mono {X : Matrix V V ℝ} {a a' : ℝ} (h : rdn_term_Op X a) (ha : a ≤ a') : rdn_term_Op X a' := by
  refine ⟨h.1.trans ha, fun f => (h.2 f).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 ha 2) (sum_nonneg fun y _ => sq_nonneg _)

theorem rdn_term_Op_zero : rdn_term_Op (0 : Matrix V V ℝ) 0 := by
  refine ⟨le_rfl, fun f => ?_⟩
  simp

theorem rdn_term_Op_one : rdn_term_Op (1 : Matrix V V ℝ) 1 := by
  refine ⟨zero_le_one, fun f => ?_⟩
  simp [Matrix.one_apply]

theorem rdn_term_Op_add {X Y : Matrix V V ℝ} {a b : ℝ} (hX : rdn_term_Op X a) (hY : rdn_term_Op Y b) :
    rdn_term_Op (X + Y) (a + b) := by
  refine ⟨add_nonneg hX.1 hY.1, fun f => ?_⟩
  set n := Real.sqrt (∑ y, f y ^ 2)
  have hn : n ^ 2 = ∑ y, f y ^ 2 := Real.sq_sqrt (sum_nonneg fun y _ => sq_nonneg _)
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have e : ∀ x, ∑ y, (X + Y) x y * f y = ∑ y, X x y * f y + ∑ y, Y x y * f y := by
    intro x; rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by rw [Matrix.add_apply]; ring
  simp_rw [e]
  have h := rdn_term_sq_add_le univ (fun x => ∑ y, X x y * f y) (fun x => ∑ y, Y x y * f y)
    (mul_nonneg hX.1 hn0) (mul_nonneg hY.1 hn0) (by rw [mul_pow, hn]; exact hX.2 f)
    (by rw [mul_pow, hn]; exact hY.2 f)
  calc _ ≤ (a * n + b * n) ^ 2 := h
    _ = (a + b) ^ 2 * n ^ 2 := by ring
    _ = _ := by rw [hn]

theorem rdn_term_Op_smul {X : Matrix V V ℝ} {a c : ℝ} (hX : rdn_term_Op X a) (hc : 0 ≤ c) :
    rdn_term_Op (c • X) (c * a) := by
  refine ⟨mul_nonneg hc hX.1, fun f => ?_⟩
  have e : ∀ x, ∑ y, (c • X) x y * f y = c * ∑ y, X x y * f y := by
    intro x; rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [e, mul_pow]
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX.2 f) (sq_nonneg c)

theorem rdn_term_Op_mul {X Y : Matrix V V ℝ} {a b : ℝ} (hX : rdn_term_Op X a) (hY : rdn_term_Op Y b) :
    rdn_term_Op (X * Y) (a * b) := by
  refine ⟨mul_nonneg hX.1 hY.1, fun f => ?_⟩
  set g : V → ℝ := fun z => ∑ y, Y z y * f y
  have e : ∀ x, ∑ y, (X * Y) x y * f y = ∑ z, X x z * g z := by
    intro x
    simp only [Matrix.mul_apply, g, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
  simp_rw [e]
  calc _ ≤ a ^ 2 * ∑ z, g z ^ 2 := hX.2 g
    _ ≤ a ^ 2 * (b ^ 2 * ∑ y, f y ^ 2) := mul_le_mul_of_nonneg_left (hY.2 f) (sq_nonneg a)
    _ = (a * b) ^ 2 * ∑ y, f y ^ 2 := by ring

theorem rdn_term_Op_list_sum {ι : Type*} (F : ι → Matrix V V ℝ) (k : ι → ℝ) :
    ∀ L : List ι, (∀ i ∈ L, rdn_term_Op (F i) (k i)) → rdn_term_Op (L.map F).sum (L.map k).sum
  | [], _ => by simpa using (rdn_term_Op_zero : rdn_term_Op (0 : Matrix V V ℝ) 0)
  | i :: L, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact rdn_term_Op_add (h i List.mem_cons_self)
      (rdn_term_Op_list_sum F k L fun i' hi' => h i' (List.mem_cons_of_mem i hi'))

theorem rdn_term_Op_list_prod {ι : Type*} (F : ι → Matrix V V ℝ) (k : ι → ℝ) :
    ∀ L : List ι, (∀ i ∈ L, rdn_term_Op (F i) (k i)) → rdn_term_Op (L.map F).prod (L.map k).prod
  | [], _ => by simpa using (rdn_term_Op_one : rdn_term_Op (1 : Matrix V V ℝ) 1)
  | i :: L, h => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact rdn_term_Op_mul (h i List.mem_cons_self)
      (rdn_term_Op_list_prod F k L fun i' hi' => h i' (List.mem_cons_of_mem i hi'))

/-- Duality: `‖Xᵀ‖ ≤ ‖X‖`. -/
theorem rdn_term_Op_transpose {X : Matrix V V ℝ} {a : ℝ} (hX : rdn_term_Op X a) : rdn_term_Op Xᵀ a := by
  refine ⟨hX.1, fun g => ?_⟩
  set h : V → ℝ := fun y => ∑ x, Xᵀ y x * g x
  set S := ∑ y, h y ^ 2
  set Ng := ∑ x, g x ^ 2
  have hS0 : 0 ≤ S := sum_nonneg fun y _ => sq_nonneg _
  have hNg : 0 ≤ Ng := sum_nonneg fun y _ => sq_nonneg _
  have e1 : ∀ y, h y = ∑ x, X x y * g x := fun y => by simp [h, Matrix.transpose_apply]
  have e : S = ∑ x, g x * ∑ y, X x y * h y := by
    calc S = ∑ y, h y * h y := by simp only [S, sq]
      _ = ∑ y, h y * ∑ x, X x y * g x := sum_congr rfl fun y _ => by rw [← e1 y]
      _ = ∑ y, ∑ x, g x * (X x y * h y) := sum_congr rfl fun y _ => by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = ∑ x, ∑ y, g x * (X x y * h y) := sum_comm
      _ = _ := sum_congr rfl fun x _ => by rw [mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ g (fun x => ∑ y, X x y * h y)
  rw [← e] at hcs
  have hb := hX.2 h
  have h2 : S ^ 2 ≤ Ng * (a ^ 2 * S) := hcs.trans (mul_le_mul_of_nonneg_left hb hNg)
  change S ≤ a ^ 2 * Ng
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (sq_nonneg a) hNg
  · have : S * S ≤ (a ^ 2 * Ng) * S := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-- The entry of `X Y Zᵀ` is bounded by the product of the operator bounds. -/
theorem rdn_term_bil_le {X Y Z : Matrix V V ℝ} {a b c : ℝ} (hX : rdn_term_Op X a) (hY : rdn_term_Op Y b)
    (hZ : rdn_term_Op Zᵀ c) (v x : V) : |(X * Y * Zᵀ) v x| ≤ a * b * c := by
  have hXY := rdn_term_Op_mul hX hY
  set h : V → ℝ := fun y => Z x y
  have hh : ∑ y, h y ^ 2 ≤ c ^ 2 := by
    have := hZ.2 (fun u => if u = x then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    simpa [h, Matrix.transpose_apply, Finset.sum_ite_eq'] using this
  have e : (X * Y * Zᵀ) v x = ∑ y, (X * Y) v y * h y := by
    rw [Matrix.mul_apply]; rfl
  have h1 : (∑ y, (X * Y) v y * h y) ^ 2 ≤ (a * b) ^ 2 * ∑ y, h y ^ 2 :=
    (single_le_sum (f := fun v' => (∑ y, (X * Y) v' y * h y) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ v)).trans (hXY.2 h)
  have h2 : ((X * Y * Zᵀ) v x) ^ 2 ≤ (a * b * c) ^ 2 := by
    rw [e]
    calc _ ≤ (a * b) ^ 2 * ∑ y, h y ^ 2 := h1
      _ ≤ (a * b) ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = (a * b * c) ^ 2 := by ring
  exact abs_le_of_sq_le_sq h2 (mul_nonneg (mul_nonneg hX.1 hY.1) hZ.1)

end opn

/-! ## §T2. Expansion of ordered products into chains -/

section chs

/-- All choices of at most one item from each slot, in slot order. -/
def rdn_term_Chs {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | Q :: Qs => rdn_term_Chs Qs ++ Q.flatMap (fun q => (rdn_term_Chs Qs).map (fun c => q :: c))

theorem rdn_term_sum_flatMap_cons {α β : Type*} [AddCommMonoid β] (F : List α → β) (L : List (List α)) :
    ∀ Q : List α, ((Q.flatMap (fun q => L.map (fun c => q :: c))).map F).sum =
      (Q.map (fun q => (L.map (fun c => F (q :: c))).sum)).sum
  | [] => by simp
  | q :: Q => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, rdn_term_sum_flatMap_cons F L Q,
      List.map_cons, List.sum_cons, List.map_map]
    rfl

theorem rdn_term_Chs_mem {α : Type*} : ∀ (Qs : List (List α)) (c : List α), c ∈ rdn_term_Chs Qs →
    ∀ q ∈ c, ∃ Q ∈ Qs, q ∈ Q
  | [], c, hc, q, hq => by simp [rdn_term_Chs] at hc; subst hc; simp at hq
  | Q :: Qs, c, hc, q, hq => by
    rw [rdn_term_Chs, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨Q', hQ', hq'⟩ := rdn_term_Chs_mem Qs c hc q hq
      exact ⟨Q', List.mem_cons_of_mem _ hQ', hq'⟩
    · rw [List.mem_flatMap] at hc
      obtain ⟨q0, hq0, hc⟩ := hc
      rw [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨Q, List.mem_cons_self, hq0⟩
      · obtain ⟨Q', hQ', hq'⟩ := rdn_term_Chs_mem Qs c' hc' q hq
        exact ⟨Q', List.mem_cons_of_mem _ hQ', hq'⟩

/-- Scalar expansion: `∏_i (1 + Σ_{q∈Q_i} ω q) = Σ_c ∏_{q∈c} ω q`. -/
theorem rdn_term_Chs_scal {α : Type*} (ω : α → ℝ) : ∀ Qs : List (List α),
    (Qs.map (fun Q => 1 + (Q.map ω).sum)).prod = ((rdn_term_Chs Qs).map (fun c => (c.map ω).prod)).sum
  | [] => by simp [rdn_term_Chs]
  | Q :: Qs => by
    rw [List.map_cons, List.prod_cons, rdn_term_Chs_scal ω Qs, rdn_term_Chs, List.map_append, List.sum_append,
      add_mul, one_mul, rdn_term_sum_flatMap_cons]
    congr 1
    rw [← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [← List.sum_map_mul_left]
    rfl

/-- Matrix expansion: `∏_i (1 + Σ_{q∈Q_i} ω q • K q) = Σ_c (∏_{q∈c} ω q) • ∏_{q∈c} K q`. -/
theorem rdn_term_Chs_mat {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} (ω : α → ℝ)
    (K : α → Matrix V V ℝ) : ∀ Qs : List (List α),
    (Qs.map (fun Q => (1 : Matrix V V ℝ) + (Q.map (fun q => ω q • K q)).sum)).prod =
      ((rdn_term_Chs Qs).map (fun c => (c.map ω).prod • (c.map K).prod)).sum
  | [] => by simp [rdn_term_Chs]
  | Q :: Qs => by
    rw [List.map_cons, List.prod_cons, rdn_term_Chs_mat ω K Qs, rdn_term_Chs, List.map_append,
      List.sum_append, add_mul, one_mul, rdn_term_sum_flatMap_cons]
    congr 1
    rw [← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, smul_mul_smul_comm]

end chs

/-! ## §T3. Scalar estimates: the integrable prefix series (clocks.md (C16)) and moments -/

section scal

theorem rdn_term_list_range_prod (f : ℕ → ℝ) : ∀ n : ℕ,
    ((List.range n).map f).prod = ∏ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, rdn_term_list_range_prod f n,
      prod_range_succ]
    simp

theorem rdn_term_list_range_sum (f : ℕ → ℝ) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, rdn_term_list_range_sum f n,
      sum_range_succ]
    simp

theorem rdn_term_prod_one_add_le_exp (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, (1 + x i) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  refine prod_le_prod (fun i hi => by linarith [hx i hi]) (fun i _ => ?_)
  have := Real.add_one_le_exp (x i)
  linarith

/-- The polynomial weight of one step: `Σ_{l ≤ N} (l+2)^D ≤ (N+2)^{D+1}`. -/
theorem rdn_term_sum_pow_le (D N : ℕ) :
    ∑ l ∈ range (N + 1), ((l : ℝ) + 2) ^ D ≤ ((N : ℝ) + 2) ^ (D + 1) := by
  have h1 : ∀ l ∈ range (N + 1), ((l : ℝ) + 2) ^ D ≤ ((N : ℝ) + 2) ^ D := by
    intro l hl
    have : (l : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hl)
    exact pow_le_pow_left₀ (by positivity) (by linarith) D
  calc ∑ l ∈ range (N + 1), ((l : ℝ) + 2) ^ D ≤ ∑ l ∈ range (N + 1), ((N : ℝ) + 2) ^ D :=
        sum_le_sum h1
    _ = ((N : ℝ) + 1) * ((N : ℝ) + 2) ^ D := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ D :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ((N : ℝ) + 2) ^ (D + 1) := by ring

/-- **(C16), discrete**: `Σ_{i≤j} ε_{j+1} K Σ_{l ≤ cutL_i} (l+2)^D ≤ 2·3^{D+1} K` when
`α(D+1) ≤ 1/2` (`SCClock.riemann_rpow`). -/
theorem rdn_term_c16 {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (D : ℕ)
    (hαD : α * ((D : ℝ) + 1) ≤ 1 / 2) {K : ℝ} (hK : 0 ≤ K) (j : ℕ) :
    ∑ i ∈ range (j + 1), epsJ δ (j + 1) *
        (K * ∑ l ∈ range (cutL α δ (j + 1) i + 1), ((l : ℝ) + 2) ^ D) ≤
      K * 3 ^ (D + 1) * 2 := by
  set h : ℝ := δ / ((j : ℝ) + 1) with hh
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hh0 : 0 < h := by positivity
  have hε := (rd_eps_facts hδ0.le j).2.2.1
  have hε0 := (rd_eps_facts hδ0.le j).2.1
  set β : ℝ := α * ((D : ℝ) + 1) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by linarith
  have key : ∀ i ∈ range (j + 1), epsJ δ (j + 1) *
      (K * ∑ l ∈ range (cutL α δ (j + 1) i + 1), ((l : ℝ) + 2) ^ D) ≤
      K * 3 ^ (D + 1) * (h * (((i : ℝ) + 1) * h) ^ (-β)) := by
    intro i hi
    have hij : i < j + 1 := mem_range.mp hi
    set u : ℝ := ((i : ℝ) + 1) * h with hu
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 := by
      rw [hu, hh]
      have : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by
        have : (i : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hij
        linarith
      calc ((i : ℝ) + 1) * (δ / ((j : ℝ) + 1)) ≤ ((j : ℝ) + 1) * (δ / ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = δ := by field_simp
        _ ≤ 1 := hδ1
    have hcut : cutL α δ (j + 1) i = ⌊u ^ (-α)⌋₊ := by
      unfold cutL
      congr 2
      rw [hu, hh]; push_cast; ring
    set y : ℝ := u ^ (-α) with hy
    have hy1 : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by linarith)
    set N := cutL α δ (j + 1) i
    have hN : (N : ℝ) ≤ y := by rw [hcut]; exact Nat.floor_le (by linarith)
    have hS := rdn_term_sum_pow_le D N
    have hN2 : (N : ℝ) + 2 ≤ 3 * y := by linarith
    have hpow : ((N : ℝ) + 2) ^ (D + 1) ≤ 3 ^ (D + 1) * u ^ (-β) := by
      calc ((N : ℝ) + 2) ^ (D + 1) ≤ (3 * y) ^ (D + 1) := pow_le_pow_left₀ (by positivity) hN2 _
        _ = 3 ^ (D + 1) * y ^ (D + 1) := by ring
        _ = 3 ^ (D + 1) * u ^ (-β) := by
            congr 1
            rw [hy, hβ, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
            congr 1; push_cast; ring
    have hS0 : 0 ≤ ∑ l ∈ range (N + 1), ((l : ℝ) + 2) ^ D := sum_nonneg fun l _ => by positivity
    calc epsJ δ (j + 1) * (K * ∑ l ∈ range (N + 1), ((l : ℝ) + 2) ^ D)
        ≤ h * (K * (3 ^ (D + 1) * u ^ (-β))) := by
          apply mul_le_mul hε _ (by positivity) hh0.le
          exact mul_le_mul_of_nonneg_left (hS.trans hpow) hK
      _ = K * 3 ^ (D + 1) * (h * u ^ (-β)) := by ring
  have hR := SCClock.riemann_rpow hβ0 hβ1 hh0 (j + 1)
  have hjh : ((j + 1 : ℕ) : ℝ) * h = δ := by rw [hh]; push_cast; field_simp
  rw [hjh] at hR
  have hδβ : δ ^ (1 - β) ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by linarith)
  have hR2 : ∑ k ∈ range (j + 1), h * (((k : ℝ) + 1) * h) ^ (-β) ≤ 2 := by
    refine hR.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc _ ≤ ∑ i ∈ range (j + 1), K * 3 ^ (D + 1) * (h * (((i : ℝ) + 1) * h) ^ (-β)) :=
        sum_le_sum key
    _ = K * 3 ^ (D + 1) * ∑ i ∈ range (j + 1), h * (((i : ℝ) + 1) * h) ^ (-β) := by
        rw [mul_sum]
    _ ≤ K * 3 ^ (D + 1) * 2 := mul_le_mul_of_nonneg_left hR2 (by positivity)

/-- Polynomial moments of an exponentially decaying sequence are bounded. -/
theorem rdn_term_poly_exp_sum {a : ℝ} (ha : 0 < a) (J : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, ∑ m ∈ range M, ((m : ℝ) + 1) ^ J * Real.exp (-(a * m)) ≤ K := by
  set r : ℝ := Real.exp (-(a / 2)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  set c0 : ℝ := (J.factorial : ℝ) * (2 / a) ^ J * Real.exp (a / 2) with hc0
  have hc00 : 0 ≤ c0 := by positivity
  refine ⟨c0 / (1 - r), div_nonneg hc00 (by linarith), fun M => ?_⟩
  have hterm : ∀ m : ℕ, ((m : ℝ) + 1) ^ J * Real.exp (-(a * m)) ≤ c0 * r ^ m := by
    intro m
    set x : ℝ := a * ((m : ℝ) + 1) / 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have h1 := Real.pow_div_factorial_le_exp x hx0 J
    have hf : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
    rw [div_le_iff₀ hf] at h1
    have h2 : ((m : ℝ) + 1) ^ J = (2 / a) ^ J * x ^ J := by
      rw [hx, ← mul_pow]; congr 1; field_simp
    have h3 : r ^ m = Real.exp (-(a / 2) * m) := by
      rw [hr, ← Real.exp_nat_mul]; ring_nf
    rw [h2, h3]
    have e1 : Real.exp x * Real.exp (-(a * m)) = Real.exp (a / 2) * Real.exp (-(a / 2) * m) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hx]; ring
    calc (2 / a) ^ J * x ^ J * Real.exp (-(a * m))
        ≤ (2 / a) ^ J * (Real.exp x * (J.factorial : ℝ)) * Real.exp (-(a * m)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (J.factorial : ℝ) * (2 / a) ^ J * (Real.exp x * Real.exp (-(a * m))) := by ring
      _ = c0 * Real.exp (-(a / 2) * m) := by rw [e1, hc0]; ring
  have hgeom : ∑ m ∈ range M, r ^ m ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne M]
    have e : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
      rw [← neg_sub, ← neg_sub 1 r, neg_div_neg_eq]
    rw [e]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have := pow_nonneg hr0.le M
    linarith
  calc _ ≤ ∑ m ∈ range M, c0 * r ^ m := sum_le_sum fun m _ => hterm m
    _ = c0 * ∑ m ∈ range M, r ^ m := by rw [mul_sum]
    _ ≤ c0 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hc00
    _ = c0 / (1 - r) := by ring

end scal

/-! ## §T4. Column sums of `G_l` and the operator bound of a fixed-length interior row -/

section iwop

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma rdn_term_greenLen_nonneg (l : ℕ) (x y : V) : 0 ≤ Walks.greenLen G d l x y :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

/-- (copy of `NP.c6_greenLen_symm`, `scclkrowsN_c6.lean`) -/
lemma rdn_term_greenLen_symm (l : ℕ) (x y : V) :
    Walks.greenLen G d l x y = Walks.greenLen G d l y x := by
  unfold Walks.greenLen
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv
    ⟨SimpleGraph.Path.reverse, SimpleGraph.Path.reverse, fun p => by ext1; simp,
      fun p => by ext1; simp⟩ _ _ ?_
  intro p
  simp [SimpleGraph.Path.reverse]

/-- (copy of `NP.c6_greenLen_le_Ssurv`, `scclkrowsN_c6.lean`) -/
lemma rdn_term_greenLen_le_Ssurv (hd : 1 ≤ d) (j : ℕ) (x y : V) :
    Walks.greenLen G d j y x ≤ ((d : ℝ) + 1) / d * Walks.Ssurv G d j x y := by
  have hpath := Walks.sum_path_eq_sum_live G
    (fun n => if n = j then ((d : ℝ)⁻¹) ^ n else 0) y x
  have hL : Walks.greenLen G d j y x =
      ∑ p : G.Path y x, (if p.1.length = j then ((d : ℝ)⁻¹) ^ p.1.length else 0) := by
    unfold Walks.greenLen; rw [Finset.sum_filter]
  rw [hL, hpath]
  unfold Walks.Ssurv
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlive := (Walks.mem_liveSet G).1 hl
  have hne : l ≠ [] := by
    rintro rfl
    simp [Walks.IsLive] at hlive
  have hpos : 1 ≤ l.length := List.length_pos_iff.2 hne
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hh : l.head? = some y
  · by_cases hj : l.length = j + 1
    · have hlj : l.length - 1 = j := by omega
      rw [if_pos hh, if_pos hlj, if_pos ⟨hj, hh⟩, hlj]
      unfold Walks.liveWt
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [if_pos (by omega), pow_zero, mul_one, le_div_iff₀ hdpos, one_mul]
        linarith
      · rw [if_neg (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have hk : l.length - 2 = k := by omega
        rw [hk]
        refine le_of_eq ?_
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
        rw [pow_succ]
        field_simp
    · have hlj : ¬ l.length - 1 = j := by omega
      rw [if_pos hh, if_neg hlj, if_neg (fun h => hj h.1), mul_zero]
  · rw [if_neg hh, if_neg (fun h => hh h.2), mul_zero]

/-- (copy of `NP.c6_rowsum_greenLen`) `Σ_y G_l(x,y) ≤ 2`. -/
lemma rdn_term_rowsum_greenLen (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (x : V) :
    ∑ y, Walks.greenLen G d l x y ≤ 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ y, Walks.greenLen G d l x y ≤ ((d : ℝ) + 1) / d * ∑ y, Walks.Ssurv G d l x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [rdn_term_greenLen_symm]
    exact rdn_term_greenLen_le_Ssurv G d hd l x y
  rw [Walks.sum_Ssurv] at h1
  have h2 := Walks.survLen_le_one (G := G) (d := d) hd hdeg x (l + 1)
  have h3 : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ hdpos]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h4 : 0 ≤ ((d : ℝ) + 1) / d := by positivity
  calc _ ≤ ((d : ℝ) + 1) / d * Walks.survLen G d x (l + 1) := h1
    _ ≤ ((d : ℝ) + 1) / d * 1 := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ 2 := by linarith

lemma rdn_term_colsum_greenLen (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (z : V) :
    ∑ x, Walks.greenLen G d l x z ≤ 2 := by
  simp_rw [rdn_term_greenLen_symm G d l _ z]
  exact rdn_term_rowsum_greenLen G d hd hdeg l z

/-- **Operator bound of a restricted fixed-length interior row** from `intW_sq_le` (clocks.md §4
"For each fixed length the rows with weights `W` have the squared action bound … with the additional
decay `C e^{-ctm}`"), using column sums `Σ_x G_l(x,z) ≤ 2`. -/
theorem rdn_term_iw_op (hd : 1 ≤ d) {cI CI : ℝ} (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (κ : DescCfg V) (hκb : ∀ v, 0 ≤ κ.b v ∧ κ.b v ≤ lamc d)
    (hκτ : 0 ≤ κ.τ) (hκo : SCGen.IsSlotOrder G κ.ord) (l : ℕ) :
    rdn_term_Op (rdIntRowT G d κ l) (Real.sqrt (2 * CI * Real.exp (-(cI * min κ.τ 1 * l)))) := by
  set e := CI * Real.exp (-(cI * min κ.τ 1 * l)) with he
  have he0 : 0 ≤ e := mul_nonneg hCI (Real.exp_pos _).le
  refine ⟨Real.sqrt_nonneg _, fun f => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  have hrow : ∀ x, (∑ y, rdIntRowT G d κ l x y * f y) ^ 2 ≤
      e * ∑ z, Walks.greenLen G d l x z * f z ^ 2 := by
    intro x
    by_cases hx : x ∈ κ.T
    · simp only [rdIntRowT, if_pos hx]
      exact hI κ x ⟨hx, hκb, hκτ, hκo⟩ l f
    · simp only [rdIntRowT, if_neg hx, zero_mul, sum_const_zero]
      rw [sq, zero_mul]
      exact mul_nonneg he0 (sum_nonneg fun z _ =>
        mul_nonneg (rdn_term_greenLen_nonneg G d l x z) (sq_nonneg _))
  calc ∑ x, (∑ y, rdIntRowT G d κ l x y * f y) ^ 2
      ≤ ∑ x, e * ∑ z, Walks.greenLen G d l x z * f z ^ 2 := sum_le_sum fun x _ => hrow x
    _ = e * ∑ z, (∑ x, Walks.greenLen G d l x z) * f z ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun z _ => by rw [sum_mul]
    _ ≤ e * ∑ z, 2 * f z ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ he0
        exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
          (rdn_term_colsum_greenLen G d hd hdeg l z) (sq_nonneg _)
    _ = 2 * CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ y, f y ^ 2 := by
        rw [← mul_sum, he]; ring

end iwop

/-! ## §T5. (C10) with the activity factor kept: `A`, and `Y` at the terminal time -/

section c10act

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- The (C10) constant for `A` with the factor `a_z` kept: `d K`, `K = (1+λ)^{d+1} + λ`,
`λ = max 1 λ_c`. -/
def rdn_term_CA (d : ℕ) : ℝ :=
  (d : ℝ) * ((1 + max 1 (lamc d)) ^ (d + 1) + max 1 (lamc d))

theorem rdn_term_CA_nonneg (d : ℕ) : 0 ≤ rdn_term_CA d := by
  unfold rdn_term_CA
  have : (0 : ℝ) ≤ max 1 (lamc d) := le_trans zero_le_one (le_max_left _ _)
  positivity

/-- **(C10) for `A` off the diagonal, keeping `a_z`** (clocks.md (C10): "`A_t`: `a_z W`"; the proof of
`rd_A_le` without the last step `a_z ≤ λ`): for `x ≠ z`,
`|A_r(x,z)| ≤ d K a_z Σ_{Γ : x → z, |Γ| ≤ cutL} intW(Γ)`. -/
theorem rdn_term_A_le_act {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) (α : ℝ) (j : ℕ) (r : List (Finset V)) {x z : V}
    (hxz : x ≠ z) :
    |rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) ord α δ j) r x z| ≤
      rdn_term_CA d * (rdM G T b δ j).a z *
        (((SCGen.opaths ord ((rdM G T b δ j).avail (SCClock.annSet r)) x z).filter
          (fun Γ => Γ.length ≤ cutL α δ (j + 1) r.length)).map
            (intW G d (bDisc b (SCClock.gridT (rdM G T b δ j).ε r.length)))).sum := by
  set M := rdM G T b δ j with hMdef
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  set A := SCClock.annSet r
  set k := r.length
  set S := M.avail A
  set c := M.actK k
  have hc0 : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  set lam : ℝ := max 1 (lamc d)
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hcl : ∀ v, c v ≤ lam := by
    intro v
    have h1ε : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
    have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
    have ha : M.a v ≤ lam := rd_amax (fun w => (hb w).2) v
    change M.actK k v ≤ lam
    unfold SCClock.ClockData.actK
    split_ifs
    · calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (hM.a_nonneg v)
        _ ≤ lam := by rw [mul_one]; exact ha
    · exact ha
  set Kv : ℝ := (1 + lam) ^ (d + 1) + lam
  have hKv : 0 < Kv := by positivity
  set L := (SCGen.opaths ord S x z).filter (fun Γ => Γ.length ≤ cutL α δ (j + 1) k)
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  have haz0 : 0 ≤ M.a z := hM.a_nonneg z
  have hRHS : 0 ≤ rdn_term_CA d * M.a z * (L.map W).sum := mul_nonneg
    (mul_nonneg (rdn_term_CA_nonneg d) haz0)
    (List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact rd_intW_nonneg d hbd Γ)
  unfold rdAf rdD
  rw [Matrix.mul_diagonal]
  unfold rdRs
  by_cases hcnd : k < j + 1 ∧ x ∈ S ∧ z ∈ M.B
  · rw [if_pos hcnd, if_pos hcnd.2.2]
    set p := M.postMean A k z
    have hp0 : 0 ≤ p := (row_disc_postMean_mem hM A k z).1
    have hprops : ∀ Γ ∈ L, (∀ q ∈ Γ, q.1 ⊆ S ∧ q.2 ∈ q.1) ∧ (Γ = [] → x = z) ∧
        (∀ h : Γ ≠ [], (Γ.getLast h).2 = z) := fun Γ hΓ =>
      rd_path_props G hord z _ S x Γ (List.mem_of_mem_filter hΓ)
    by_cases hzS : z ∈ S
    · rcases rd_postMean_avail hM A k hzS with hpz | hpz
      · rw [show p = 0 from hpz]; simp [hRHS]
      · by_cases hpp : p = 0
        · rw [hpp]; simp [hRHS]
        have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpp)
        have hpocc : p = SCGen.occf G c S z := hpz
        have hplow : c z / Kv ≤ p := by
          rw [hpocc, SCGen.occf_eq_hcOcc]; exact rd_occ_lower G hdeg hc0 hcl hzS
        have hczp : c z ≤ Kv * p := by rw [div_le_iff₀ hKv] at hplow; linarith
        have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
        have hax0 : 0 ≤ M.a x := hM.a_nonneg x
        have hcxa : c x ≤ M.a x := by
          have h1ε : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
          have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
          change M.actK k x ≤ M.a x
          unfold SCClock.ClockData.actK
          split_ifs
          · calc M.a x * (1 - M.ε) ^ k ≤ M.a x * 1 := mul_le_mul_of_nonneg_left hpow hax0
              _ = M.a x := mul_one _
          · exact le_rfl
        have hocx := rd_occf_mem G hc0 S x
        have hvarf : |SCGen.varf G c S x| ≤ M.a x := by
          unfold SCGen.varf
          rw [abs_of_nonneg (mul_nonneg hocx.1 (by linarith [hocx.2]))]
          calc SCGen.occf G c S x * (1 - SCGen.occf G c S x) ≤ SCGen.occf G c S x * 1 :=
                mul_le_mul_of_nonneg_left (by linarith [hocx.1]) hocx.1
            _ ≤ c x := by rw [mul_one]; exact rd_occf_le_act G hc0 S x
            _ ≤ M.a x := hcxa
        set κ0 := SCGen.varf G c S x * M.a z / (M.a x * p)
        have hE : SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum / (M.a x * Real.sqrt p) *
            (M.a z / Real.sqrt p) = (L.map (fun Γ => SCGen.opathW G c Γ * κ0)).sum := by
          rw [← rd_list_sum_map_mul_right, div_mul_div_comm, mul_assoc (M.a x), hsq]
          simp only [κ0]; ring
        have hcW : ∀ Γ ∈ L, intW G d c Γ = W Γ := by
          intro Γ hΓ
          refine rd_intW_congr G (S := S) (fun v hv => ?_) Γ (fun q hq => ((hprops Γ hΓ).1 q hq).1)
          have hvT : v ∈ T := (SCClock.ClockData.mem_avail.mp hv).1
          exact rd_actK_eq hδ j k hvT
        have hterm : ∀ Γ ∈ L, |SCGen.opathW G c Γ * κ0| ≤ rdn_term_CA d * M.a z * W Γ := by
          intro Γ hΓ
          have hW0 : 0 ≤ W Γ := rd_intW_nonneg d hbd Γ
          rcases hax0.eq_or_lt with hx0 | haxp
          · have : κ0 = 0 := by simp only [κ0, ← hx0, zero_mul, div_zero]
            rw [this, mul_zero, abs_zero]
            exact mul_nonneg (mul_nonneg (rdn_term_CA_nonneg d) haz0) hW0
          have hκ : |κ0| ≤ M.a z / p := by
            simp only [κ0]
            rw [abs_div, abs_mul, abs_of_nonneg haz0, abs_of_pos (mul_pos haxp hpos),
              div_le_div_iff₀ (mul_pos haxp hpos) hpos]
            have := mul_le_mul_of_nonneg_right hvarf haz0
            nlinarith
          obtain ⟨h1, h2, h3⟩ := hprops Γ hΓ
          have hΓ0 : Γ ≠ [] := fun h => hxz (h2 h)
          have heq := rd_abs_opathW_eq G hd hc0 Γ hΓ0
          have hlast : (Γ.getLast hΓ0).2 = z := h3 hΓ0
          have hocl : SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 ≤ c z := by
            rw [hlast]; exact rd_occf_le_act G hc0 _ z
          rw [abs_mul, heq, hcW Γ hΓ]
          have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          have hA1 : (d : ℝ) * W Γ * SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 ≤
              (d : ℝ) * W Γ * (Kv * p) :=
            mul_le_mul_of_nonneg_left (hocl.trans hczp) (mul_nonneg hdR hW0)
          calc (d : ℝ) * W Γ * SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 * |κ0|
              ≤ (d : ℝ) * W Γ * (Kv * p) * (M.a z / p) :=
                mul_le_mul hA1 hκ (abs_nonneg _) (by positivity)
            _ = (d : ℝ) * W Γ * Kv * M.a z := by field_simp
            _ = rdn_term_CA d * M.a z * W Γ := by simp only [rdn_term_CA, lam, Kv]; ring
        calc _ = |(L.map (fun Γ => SCGen.opathW G c Γ * κ0)).sum| := by rw [← hE]; rfl
          _ ≤ (L.map (fun Γ => rdn_term_CA d * M.a z * W Γ)).sum := rd_list_abs_sum_le_sum _ _ L hterm
          _ = rdn_term_CA d * M.a z * (L.map W).sum := by rw [← rd_list_sum_map_mul_left]
    · have hL : L = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun Γ hΓ => ?_
        obtain ⟨h1, h2, h3⟩ := hprops Γ hΓ
        by_cases hΓ0 : Γ = []
        · exact hzS (h2 hΓ0 ▸ hcnd.2.1)
        · exact hzS ((h1 _ (List.getLast_mem hΓ0)).1 (h3 hΓ0 ▸ (h1 _ (List.getLast_mem hΓ0)).2))
      have : (L.map (SCGen.opathW G c)).sum = 0 := by rw [hL]; rfl
      change |SCGen.varf G c S x * (L.map (SCGen.opathW G c)).sum /
        (M.a x * Real.sqrt p) * (M.a z / Real.sqrt p)| ≤ _
      rw [this]; simp [hRHS]
  · rw [if_neg hcnd]; simp [hRHS]

/-- Descent paths from a vertex to itself: only the empty path. -/
theorem rdn_term_opaths_self (ord : Finset V → V → List V) (S : Finset V) (y : V) :
    SCGen.opaths ord S y y = [[]] := by
  unfold SCGen.opaths
  simp [SCGen.opathsN]

/-- **(C10) for `A` on the diagonal**: `|A_r(y,y)| ≤ C_A` (`rd_A_le` with the only path `[]`). -/
theorem rdn_term_A_diag_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (y : V) :
    |rdAf (rdM G T b δ j) (rdRs (rdM G T b δ j) (rdOrd G) α δ j) r y y| ≤ rdCA d := by
  have h := rd_A_le (T := T) hd hdeg hb hδ (rdOrd_isSlotOrder G) α j r y y
  rw [rdn_term_opaths_self] at h
  have e : (([[]] : List (List (Finset V × V))).filter
      (fun Γ => Γ.length ≤ cutL α δ (j + 1) r.length)) = [[]] := by simp
  rw [e] at h
  simpa [intW] using h

end c10act

/-! ## §T6. The terminal `Y` (clocks.md (C10), column `Y_t`: `W` for `m > 0`, `a_z^{-1}` for `m = 0`) -/

section ybound

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

/-- The posterior covariance at unannounced sites is the hard-core covariance on the available set. -/
theorem rdn_term_postCov_eq {M : SCClock.ClockData V} (hM : M.Valid) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) {w w' : V} (hw : w ∉ A) (hw' : w' ∉ A) :
    M.postCov A k w w' = SCGen.covf M.G (M.actK k) (M.avail A) w w' := by
  rw [SCGen.covf_eq_hcCov]
  unfold SCClock.ClockData.postCov SCClock.ClockData.postMean SCClock.hcCov
  rw [SCClock.ClockData.postE_eq_hcE hM hA k, SCClock.ClockData.postE_eq_hcE hM hA k,
    SCClock.ClockData.postE_eq_hcE hM hA k]
  simp only [SCClock.occ, mem_union, hw, hw', false_or]
  rfl

theorem rdn_term_covf_notMem {c : V → ℝ} {S : Finset V} {w : V} (hw : w ∉ S) (w' : V) :
    SCGen.covf G c S w w' = 0 := by
  unfold SCGen.covf
  rw [SCGen.occf_of_notMem c hw, zero_mul, sub_zero]
  unfold SCGen.occ2f
  have : (indepSets G S).filter (fun J => w ∈ J ∧ w' ∈ J) = ∅ := by
    ext J
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro hJ hwJ
    exact absurd ((SCClock.mem_indepSets.mp hJ).1 hwJ) hw
  rw [this, sum_empty, zero_div]

theorem rdn_term_covf_self (c : V → ℝ) (S : Finset V) (w : V) :
    SCGen.covf G c S w w = SCGen.varf G c S w := by
  unfold SCGen.covf SCGen.varf SCGen.occ2f SCGen.occf
  simp only [and_self]
  ring

theorem rdn_term_rdA_pos (hbT : ∀ x ∈ T, 0 < b x) (v : V) : 0 < rdA T b v := by
  unfold rdA; split_ifs with h
  · exact hbT v h
  · norm_num

theorem rdn_term_actK_le_a {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (j k : ℕ) (v : V) :
    (rdM G T b δ j).actK k v ≤ (rdM G T b δ j).a v := by
  have hM := rdM_valid (G := G) (T := T) (fun w => (hb w).1) hδ j
  have h1ε : 0 ≤ 1 - (rdM G T b δ j).ε := by linarith [hM.eps_le_one]
  have hpow : (1 - (rdM G T b δ j).ε) ^ k ≤ 1 := pow_le_one₀ h1ε (by linarith [hM.eps_nonneg])
  unfold SCClock.ClockData.actK
  split_ifs
  · calc (rdM G T b δ j).a v * (1 - (rdM G T b δ j).ε) ^ k ≤ (rdM G T b δ j).a v * 1 :=
          mul_le_mul_of_nonneg_left hpow (hM.a_nonneg v)
      _ = _ := mul_one _
  · exact le_rfl

/-- **The diagonal of `Y`**: `|Y(w,w)| a_w ≤ [w available]` (`Y(w,w) = V(p_w)/a_w²`, `V(p) ≤ p ≤ a`). -/
theorem rdn_term_Y_diag {d : ℕ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x)
    (hδ : 0 ≤ δ) (j : ℕ) {A : Finset V}
    (hA : A ∈ indepSets (rdM G T b δ j).G (rdM G T b δ j).S) (k : ℕ) (w : V) :
    |SCClock.C9.Ymat (rdM G T b δ j) A k w w| * rdA T b w ≤
      if w ∈ (rdM G T b δ j).avail A then 1 else 0 := by
  set M := rdM G T b δ j
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  have haw : 0 < rdA T b w := rdn_term_rdA_pos hbT w
  have hRHS : (0 : ℝ) ≤ if w ∈ M.avail A then 1 else 0 := by split_ifs <;> norm_num
  have hY : SCClock.C9.Ymat M A k w w = M.postCov A k w w / (rdA T b w * rdA T b w) := rfl
  by_cases hwA : w ∈ A
  · rw [hY, SCClock.ClockData.postCov_of_mem hM hA k hwA w]; simpa using hRHS
  rw [hY, rdn_term_postCov_eq hM hA k hwA hwA, rdn_term_covf_self]
  set S := M.avail A
  set c := M.actK k
  have hc0 : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  by_cases hwS : w ∈ S
  · rw [if_pos hwS]
    have hocx := rd_occf_mem M.G hc0 S w
    have hvarf : |SCGen.varf M.G c S w| ≤ rdA T b w := by
      unfold SCGen.varf
      rw [abs_of_nonneg (mul_nonneg hocx.1 (by linarith [hocx.2]))]
      calc SCGen.occf M.G c S w * (1 - SCGen.occf M.G c S w) ≤ SCGen.occf M.G c S w * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [hocx.1]) hocx.1
        _ ≤ c w := by rw [mul_one]; exact rd_occf_le_act M.G hc0 S w
        _ ≤ rdA T b w := rdn_term_actK_le_a hb hδ j k w
    rw [abs_div, abs_of_pos (mul_pos haw haw), div_mul_eq_mul_div, div_le_one (mul_pos haw haw)]
    exact mul_le_mul_of_nonneg_right hvarf haw.le
  · rw [if_neg hwS]
    have h0 : SCGen.varf M.G c S w = 0 := by
      unfold SCGen.varf; rw [SCGen.occf_of_notMem c hwS, zero_mul]
    rw [h0]; simp

/-- **The off-diagonal of `Y`** (clocks.md (C10): "`Y_t`: `W`"): for `w ≠ w'`,
`|Y(w,w')| ≤ d Σ_m IW_m(w,w')` with the restricted interior rows of the posterior configuration. -/
theorem rdn_term_Y_off {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ) (j : ℕ)
    {A : Finset V} (hA : A ∈ indepSets (rdM G T b δ j).G (rdM G T b δ j).S) (k : ℕ) {w w' : V}
    (hww : w ≠ w') :
    |SCClock.C9.Ymat (rdM G T b δ j) A k w w'| ≤
      (d : ℝ) * ∑ m ∈ range (Fintype.card V + 1),
        rdIntRowT G d ⟨(rdM G T b δ j).avail A, b, SCClock.gridT (rdM G T b δ j).ε k, rdOrd G⟩
          m w w' := by
  set M := rdM G T b δ j
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  set κ : DescCfg V := ⟨M.avail A, b, SCClock.gridT M.ε k, rdOrd G⟩ with hκ
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hRHS : 0 ≤ (d : ℝ) * ∑ m ∈ range (Fintype.card V + 1), rdIntRowT G d κ m w w' := by
    refine mul_nonneg (Nat.cast_nonneg d) (sum_nonneg fun m _ => ?_)
    unfold rdIntRowT; split_ifs
    · exact rd_intRow_nonneg (fun v => (hb v).1) κ rfl w m w'
    · exact le_rfl
  have haw : 0 < rdA T b w := rdn_term_rdA_pos hbT w
  have haw' : 0 < rdA T b w' := rdn_term_rdA_pos hbT w'
  have hY : SCClock.C9.Ymat M A k w w' = M.postCov A k w w' / (rdA T b w * rdA T b w') := rfl
  by_cases hwA : w ∈ A
  · rw [hY, SCClock.C9.postCov_symm, SCClock.ClockData.postCov_of_mem hM hA k hwA w']
    simpa using hRHS
  by_cases hwA' : w' ∈ A
  · rw [hY, SCClock.ClockData.postCov_of_mem hM hA k hwA' w]
    simpa using hRHS
  rw [hY, rdn_term_postCov_eq hM hA k hwA hwA']
  set S := M.avail A
  set c := M.actK k
  have hc0 : ∀ v, 0 ≤ c v := SCClock.ClockData.actK_nonneg hM k
  by_cases hwS : w ∉ S
  · rw [rdn_term_covf_notMem hwS]; simpa using hRHS
  rw [not_not] at hwS
  have hord := rdOrd_isSlotOrder G
  have hZ : ∀ R ⊆ S, SCGen.Zf G c R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hc0 R)).ne'
  have hcov := SCGen.op_cov (G := G) c hord hwS w' hZ
  change |SCGen.covf G c S w w' / (rdA T b w * rdA T b w')| ≤ _
  rw [hcov]
  set L := SCGen.opaths (rdOrd G) S w w'
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hprops : ∀ Γ ∈ L, (∀ q ∈ Γ, q.1 ⊆ S ∧ q.2 ∈ q.1) ∧ (Γ = [] → w = w') ∧
      (∀ h : Γ ≠ [], (Γ.getLast h).2 = w') := fun Γ hΓ =>
    rd_path_props G hord w' _ S w Γ hΓ
  have hcW : ∀ Γ ∈ L, intW G d c Γ = W Γ := by
    intro Γ hΓ
    refine rd_intW_congr G (S := S) (fun v hv => ?_) Γ (fun q hq => ((hprops Γ hΓ).1 q hq).1)
    have hvT : v ∈ T := (SCClock.ClockData.mem_avail.mp hv).1
    exact rd_actK_eq hδ j k hvT
  have hpath : ∀ Γ ∈ L, |SCGen.opathW G c Γ| ≤ (d : ℝ) * W Γ * rdA T b w' := by
    intro Γ hΓ
    obtain ⟨-, h2, h3⟩ := hprops Γ hΓ
    have hΓ0 : Γ ≠ [] := fun h => hww (h2 h)
    rw [rd_abs_opathW_eq G hd hc0 Γ hΓ0, hcW Γ hΓ]
    have hocl : SCGen.occf G c (Γ.getLast hΓ0).1 (Γ.getLast hΓ0).2 ≤ rdA T b w' := by
      rw [h3 hΓ0]
      exact (rd_occf_le_act G hc0 _ w').trans (rdn_term_actK_le_a hb hδ j k w')
    exact mul_le_mul_of_nonneg_left hocl
      (mul_nonneg (Nat.cast_nonneg d) (rd_intW_nonneg d hbd Γ))
  have hocx := rd_occf_mem G hc0 S w
  have hvarf : |SCGen.varf G c S w| ≤ rdA T b w := by
    unfold SCGen.varf
    rw [abs_of_nonneg (mul_nonneg hocx.1 (by linarith [hocx.2]))]
    calc SCGen.occf G c S w * (1 - SCGen.occf G c S w) ≤ SCGen.occf G c S w * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hocx.1]) hocx.1
      _ ≤ c w := by rw [mul_one]; exact rd_occf_le_act G hc0 S w
      _ ≤ rdA T b w := rdn_term_actK_le_a hb hδ j k w
  have hsum : |(L.map (SCGen.opathW G c)).sum| ≤ (L.map (fun Γ => (d : ℝ) * W Γ * rdA T b w')).sum :=
    rd_list_abs_sum_le_sum _ _ L hpath
  have hsum' : (L.map (fun Γ => (d : ℝ) * W Γ * rdA T b w')).sum =
      (d : ℝ) * rdA T b w' * (L.map W).sum := by
    rw [rd_list_sum_map_mul_left]
    congr 1; exact List.map_congr_left (fun Γ _ => by ring)
  have hLW : (L.map W).sum = ∑ m ∈ range (Fintype.card V + 1), rdIntRowT G d κ m w w' := by
    have hfil : L.filter (fun Γ => Γ.length ≤ Fintype.card V) = L := by
      refine List.filter_eq_self.mpr fun Γ hΓ => ?_
      have h1 := rd_opathsN_len (rdOrd G) w' (S.card + 1) S w Γ hΓ
      have h2 : S.card ≤ Fintype.card V := card_le_univ S
      simp only [decide_eq_true_eq]; omega
    rw [← hfil, rd_sum_filter_le_len]
    refine sum_congr rfl fun m _ => ?_
    simp only [rdIntRowT, hκ, if_pos hwS]
    rfl
  have hden : 0 < rdA T b w * rdA T b w' := mul_pos haw haw'
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul, ← hLW]
  calc |SCGen.varf G c S w| * |(L.map (SCGen.opathW G c)).sum|
      ≤ rdA T b w * ((d : ℝ) * rdA T b w' * (L.map W).sum) :=
        mul_le_mul hvarf (hsum.trans (le_of_eq hsum')) (abs_nonneg _) haw.le
    _ = (d : ℝ) * (L.map W).sum * (rdA T b w * rdA T b w') := by ring

end ybound

/-! ## §T7. The prefix product `B_r`: entrywise majorant with the activity factor extracted -/

section extract

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rdn_term_list_sum_apply {ι : Type*} (F : ι → Matrix V V ℝ) (y z : V) :
    ∀ L : List ι, (L.map F).sum y z = (L.map (fun i => F i y z)).sum
  | [] => by simp
  | i :: L => by
    rw [List.map_cons, List.sum_cons, Matrix.add_apply, rdn_term_list_sum_apply F y z L, List.map_cons,
      List.sum_cons]

/-- **Activity extraction** (clocks.md (C10): "any negative power … is canceled … by the last positive
prefix piece entering that endpoint"): if the factors have diagonal `≤ β` and off-diagonal entries
`≤ β a_z X(y,z)`, then the ordered product is dominated by `β^n ∏(1 + λX)`, and off the diagonal by
`β^n a_w ∏(1 + λX)`. -/
theorem rdn_term_extract {ι : Type*} (Mf X : ι → Matrix V V ℝ) (a : V → ℝ) {β lam : ℝ} (hβ : 0 ≤ β)
    (hlam : 1 ≤ lam) (ha0 : ∀ v, 0 ≤ a v) (hal : ∀ v, a v ≤ lam) :
    ∀ L : List ι, (∀ i ∈ L, ∀ y z, 0 ≤ X i y z) → (∀ i ∈ L, ∀ y, |Mf i y y| ≤ β) →
      (∀ i ∈ L, ∀ y z, y ≠ z → |Mf i y z| ≤ β * a z * X i y z) →
      ∀ u w, 0 ≤ (L.map (fun i => 1 + lam • X i)).prod u w ∧
        |(L.map Mf).prod u w| ≤ β ^ L.length * (L.map (fun i => 1 + lam • X i)).prod u w ∧
        (u ≠ w → |(L.map Mf).prod u w| ≤
          β ^ L.length * a w * (L.map (fun i => 1 + lam • X i)).prod u w)
  | [], _, _, _, u, w => by
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul, Matrix.one_apply]
    by_cases h : u = w
    · subst h; simp
    · simp [h]
  | i :: L, hX, hd, ho, u, w => by
    have ih := rdn_term_extract Mf X a hβ hlam ha0 hal L
      (fun i' hi' => hX i' (List.mem_cons_of_mem i hi'))
      (fun i' hi' => hd i' (List.mem_cons_of_mem i hi'))
      (fun i' hi' => ho i' (List.mem_cons_of_mem i hi'))
    have hXi := hX i List.mem_cons_self
    have hdi := hd i List.mem_cons_self
    have hoi := ho i List.mem_cons_self
    set P' := (L.map Mf).prod
    set Q' := (L.map (fun i => 1 + lam • X i)).prod
    set n := L.length
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hQ : ((1 + lam • X i) * Q') u w = Q' u w + lam * ∑ y, X i u y * Q' y w := by
      rw [Matrix.add_mul, one_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply]
    have hP : (Mf i * P') u w = Mf i u u * P' u w + ∑ y ∈ univ.erase u, Mf i u y * P' y w := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (mem_univ u)]
    have hQ0 : ∀ y w, 0 ≤ Q' y w := fun y w => (ih y w).1
    have hsum0 : ∀ w, 0 ≤ ∑ y, X i u y * Q' y w := fun w =>
      sum_nonneg fun y _ => mul_nonneg (hXi u y) (hQ0 y w)
    have hβn : 0 ≤ β ^ n := pow_nonneg hβ n
    have hlam0 : 0 ≤ lam := by linarith
    have hoff' : ∀ y, u ≠ y → |Mf i u y| ≤ β * lam * X i u y := fun y hyu =>
      (hoi u y hyu).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hal y) hβ) (hXi u y))
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ]; exact add_nonneg (hQ0 u w) (mul_nonneg hlam0 (hsum0 w))
    · rw [hP, hQ]
      have h1 : |Mf i u u * P' u w| ≤ β * (β ^ n * Q' u w) := by
        rw [abs_mul]; exact mul_le_mul (hdi u) (ih u w).2.1 (abs_nonneg _) hβ
      have h2 : |∑ y ∈ univ.erase u, Mf i u y * P' y w| ≤
          ∑ y, β * lam * X i u y * (β ^ n * Q' y w) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum fun y hy => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (erase_subset u univ) fun y _ _ => ?_)
        · have hyu : u ≠ y := fun h => (mem_erase.mp hy).1 h.symm
          rw [abs_mul]
          exact mul_le_mul (hoff' y hyu) (ih y w).2.1 (abs_nonneg _)
            (mul_nonneg (mul_nonneg hβ hlam0) (hXi u y))
        · exact mul_nonneg (mul_nonneg (mul_nonneg hβ hlam0) (hXi u y)) (mul_nonneg hβn (hQ0 y w))
      have e : ∑ y, β * lam * X i u y * (β ^ n * Q' y w) =
          β ^ (n + 1) * lam * ∑ y, X i u y * Q' y w := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      calc |Mf i u u * P' u w + ∑ y ∈ univ.erase u, Mf i u y * P' y w|
          ≤ |Mf i u u * P' u w| + |∑ y ∈ univ.erase u, Mf i u y * P' y w| := abs_add_le _ _
        _ ≤ β * (β ^ n * Q' u w) + ∑ y, β * lam * X i u y * (β ^ n * Q' y w) := add_le_add h1 h2
        _ = β ^ (n + 1) * (Q' u w + lam * ∑ y, X i u y * Q' y w) := by rw [e]; ring
    · intro huw
      rw [hP, hQ]
      have h1 : |Mf i u u * P' u w| ≤ β * (β ^ n * a w * Q' u w) := by
        rw [abs_mul]; exact mul_le_mul (hdi u) ((ih u w).2.2 huw) (abs_nonneg _) hβ
      have h2 : |∑ y ∈ univ.erase u, Mf i u y * P' y w| ≤
          ∑ y, β * lam * X i u y * (β ^ n * a w * Q' y w) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum fun y hy => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (erase_subset u univ) fun y _ _ => ?_)
        · have hyu : u ≠ y := fun h => (mem_erase.mp hy).1 h.symm
          rw [abs_mul]
          by_cases hyw : y = w
          · subst hyw
            have key : 0 ≤ β * a y * X i u y * (β ^ n * Q' y y) :=
              mul_nonneg (mul_nonneg (mul_nonneg hβ (ha0 y)) (hXi u y)) (mul_nonneg hβn (hQ0 y y))
            calc |Mf i u y| * |P' y y| ≤ (β * a y * X i u y) * (β ^ n * Q' y y) :=
                  mul_le_mul (hoi u y hyu) (ih y y).2.1 (abs_nonneg _)
                    (mul_nonneg (mul_nonneg hβ (ha0 y)) (hXi u y))
              _ ≤ lam * ((β * a y * X i u y) * (β ^ n * Q' y y)) := le_mul_of_one_le_left key hlam
              _ = β * lam * X i u y * (β ^ n * a y * Q' y y) := by ring
          · exact mul_le_mul (hoff' y hyu) ((ih y w).2.2 hyw) (abs_nonneg _)
              (mul_nonneg (mul_nonneg hβ hlam0) (hXi u y))
        · exact mul_nonneg (mul_nonneg (mul_nonneg hβ hlam0) (hXi u y))
            (mul_nonneg (mul_nonneg hβn (ha0 w)) (hQ0 y w))
      have e : ∑ y, β * lam * X i u y * (β ^ n * a w * Q' y w) =
          β ^ (n + 1) * a w * lam * ∑ y, X i u y * Q' y w := by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      calc |Mf i u u * P' u w + ∑ y ∈ univ.erase u, Mf i u y * P' y w|
          ≤ |Mf i u u * P' u w| + |∑ y ∈ univ.erase u, Mf i u y * P' y w| := abs_add_le _ _
        _ ≤ β * (β ^ n * a w * Q' u w) + ∑ y, β * lam * X i u y * (β ^ n * a w * Q' y w) :=
            add_le_add h1 h2
        _ = β ^ (n + 1) * a w * (Q' u w + lam * ∑ y, X i u y * Q' y w) := by rw [e]; ring

end extract

/-! ## §T8. The record-level majorant `B̃_r` as a product over steps of slot sums -/

section slots

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d j : ℕ)

/-- The pieces offered by the step with prefix `ρ`: lengths `0 … cutL` of the prefix configuration. -/
def rdn_term_Slot (ρ : List (Finset V)) : List (DescCfg V × ℕ) :=
  (List.range (cutL α δ (j + 1) ρ.length + 1)).map (fun l => (rdKappa G T b δ j (rdOrd G) ρ, l))

/-- The slots of a record, oldest step first (the order of `rdB_eq_prod`). -/
def rdn_term_Slots (r : List (Finset V)) : List (List (DescCfg V × ℕ)) :=
  (List.range r.length).map (fun i => rdn_term_Slot G T b α δ j (r.drop (r.length - i)))

/-- **The majorant `B̃_r`** with piece weights `ω`: `∏_i (1 + Σ_{q ∈ slot_i} ω q · IW_q)`. -/
def rdn_term_Bt (ω : DescCfg V × ℕ → ℝ) (r : List (Finset V)) : Matrix V V ℝ :=
  ((rdn_term_Slots G T b α δ j r).map
    (fun Q => (1 : Matrix V V ℝ) + (Q.map (fun q => ω q • rdIntRowT G d q.1 q.2)).sum)).prod

theorem rdn_term_Bt_eq_chs (ω : DescCfg V × ℕ → ℝ) (r : List (Finset V)) :
    rdn_term_Bt G T b α δ d j ω r =
      ((rdn_term_Chs (rdn_term_Slots G T b α δ j r)).map (fun c => (c.map ω).prod • rdChainK G d c)).sum :=
  rdn_term_Chs_mat ω (fun q => rdIntRowT G d q.1 q.2) _

variable {G T b α δ d j}

theorem rdn_term_slot_mem {ρ : List (Finset V)} {q : DescCfg V × ℕ} (hq : q ∈ rdn_term_Slot G T b α δ j ρ) :
    q.1 = rdKappa G T b δ j (rdOrd G) ρ ∧ q.2 ≤ cutL α δ (j + 1) ρ.length := by
  unfold rdn_term_Slot at hq
  rw [List.mem_map] at hq
  obtain ⟨l, hl, rfl⟩ := hq
  exact ⟨rfl, Nat.lt_succ_iff.mp (List.mem_range.mp hl)⟩

theorem rdn_term_slots_mem {r : List (Finset V)} {Q : List (DescCfg V × ℕ)}
    (hQ : Q ∈ rdn_term_Slots G T b α δ j r) : ∃ ρ : List (Finset V), Q = rdn_term_Slot G T b α δ j ρ := by
  unfold rdn_term_Slots at hQ
  rw [List.mem_map] at hQ
  obtain ⟨i, -, rfl⟩ := hQ
  exact ⟨_, rfl⟩

/-- Every piece of a chain of a record is the configuration of a prefix of the record. -/
theorem rdn_term_piece_of_chs {r : List (Finset V)} {c : List (DescCfg V × ℕ)}
    (hc : c ∈ rdn_term_Chs (rdn_term_Slots G T b α δ j r)) {q : DescCfg V × ℕ} (hq : q ∈ c) :
    ∃ ρ : List (Finset V), q.1 = rdKappa G T b δ j (rdOrd G) ρ := by
  obtain ⟨Q, hQ, hqQ⟩ := rdn_term_Chs_mem _ c hc q hq
  obtain ⟨ρ, rfl⟩ := rdn_term_slots_mem hQ
  exact ⟨ρ, (rdn_term_slot_mem hqQ).1⟩

theorem rdn_term_slotX_apply (c : ℝ) (ρ : List (Finset V)) (y z : V) :
    ((rdn_term_Slot G T b α δ j ρ).map (fun q => c • rdIntRowT G d q.1 q.2)).sum y z =
      c * ∑ l ∈ range (cutL α δ (j + 1) ρ.length + 1),
        rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l y z := by
  rw [rdn_term_list_sum_apply, rdn_term_Slot, List.map_map]
  have e : ((fun q : DescCfg V × ℕ => (c • rdIntRowT G d q.1 q.2) y z) ∘
      fun l => (rdKappa G T b δ j (rdOrd G) ρ, l)) =
      fun l => c * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l y z := by
    funext l; simp [Matrix.smul_apply]
  rw [e, rdn_term_list_range_sum, mul_sum]

theorem rdn_term_iw_nonneg (hb : ∀ v, 0 ≤ b v) (ρ : List (Finset V)) (l : ℕ) (y z : V) :
    0 ≤ rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l y z := by
  unfold rdIntRowT; split_ifs
  · exact rd_intRow_nonneg hb _ rfl y l z
  · exact le_rfl

/-- **The majorant of `B_r`** (clocks.md (C12) "`B̃_t` … with the entries in (C10) replaced by the
above positive path sums and a fixed sufficiently large factor per piece"): with
`β = 1 + ε C_A`, `ω = λ ε C'_A`, `|B_r(u,w)| ≤ β^{|r|} B̃_r(u,w)` and, for `u ≠ w`,
`|B_r(u,w)| ≤ β^{|r|} a_w B̃_r(u,w)`. -/
theorem rdn_term_B_major (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (r : List (Finset V)) (u w : V) :
    0 ≤ rdn_term_Bt G T b α δ d j (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) r u w ∧
    |rdBm G T b α δ j r u w| ≤ (1 + epsJ δ (j + 1) * rdCA d) ^ r.length *
      rdn_term_Bt G T b α δ d j (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) r u w ∧
    (u ≠ w → |rdBm G T b α δ j r u w| ≤ (1 + epsJ δ (j + 1) * rdCA d) ^ r.length * rdA T b w *
      rdn_term_Bt G T b α δ d j (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) r u w) := by
  set M := rdM G T b δ j
  set ε := epsJ δ (j + 1)
  have hε0 : 0 ≤ ε := (rd_eps_facts hδ j).2.1
  set lam := max 1 (lamc d)
  set Af := rdAf M (rdRs M (rdOrd G) α δ j)
  set Mf : ℕ → Matrix V V ℝ := fun i => 1 + M.ε • Af (r.drop (r.length - i))
  set X : ℕ → Matrix V V ℝ := fun i =>
    ((rdn_term_Slot G T b α δ j (r.drop (r.length - i))).map
      (fun q => (ε * rdn_term_CA d) • rdIntRowT G d q.1 q.2)).sum
  have hβ1 : 1 ≤ 1 + ε * rdCA d := by
    have := one_le_rdCA d; nlinarith
  have hprod : rdBm G T b α δ j r = ((List.range r.length).map Mf).prod := rdB_eq_prod M Af r
  have hQ : ((List.range r.length).map (fun i => 1 + lam • X i)).prod =
      rdn_term_Bt G T b α δ d j (fun _ => lam * (ε * rdn_term_CA d)) r := by
    unfold rdn_term_Bt rdn_term_Slots
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, X]
    congr 1
    rw [List.smul_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp, smul_smul]
  have hX0 : ∀ i ∈ List.range r.length, ∀ y z, 0 ≤ X i y z := by
    intro i _ y z
    simp only [X]
    rw [rdn_term_slotX_apply]
    exact mul_nonneg (mul_nonneg hε0 (rdn_term_CA_nonneg d))
      (sum_nonneg fun l _ => rdn_term_iw_nonneg (fun v => (hb v).1) _ l y z)
  have hdiag : ∀ i ∈ List.range r.length, ∀ y, |Mf i y y| ≤ 1 + ε * rdCA d := by
    intro i _ y
    simp only [Mf, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [show M.ε = ε from rfl]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hε0]
    have := rdn_term_A_diag_le (T := T) hd hdeg hb hδ α j (r.drop (r.length - i)) y
    have h2 : ε * |Af (r.drop (r.length - i)) y y| ≤ ε * rdCA d := mul_le_mul_of_nonneg_left this hε0
    linarith
  have hoff : ∀ i ∈ List.range r.length, ∀ y z, y ≠ z →
      |Mf i y z| ≤ (1 + ε * rdCA d) * rdA T b z * X i y z := by
    intro i _ y z hyz
    set ρ := r.drop (r.length - i)
    simp only [Mf, Matrix.add_apply, Matrix.one_apply_ne hyz, Matrix.smul_apply, smul_eq_mul,
      zero_add]
    rw [show M.ε = ε from rfl, abs_mul, abs_of_nonneg hε0]
    have hX : X i y z = ε * rdn_term_CA d * ∑ l ∈ range (cutL α δ (j + 1) ρ.length + 1),
        rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l y z := by
      simp only [X]; rw [rdn_term_slotX_apply]
    have hX0' : 0 ≤ ∑ l ∈ range (cutL α δ (j + 1) ρ.length + 1),
        rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l y z :=
      sum_nonneg fun l _ => rdn_term_iw_nonneg (fun v => (hb v).1) _ l y z
    have haz : 0 ≤ rdA T b z := (rdM_valid (G := G) (T := T) (fun v => (hb v).1) hδ j).a_nonneg z
    have hA : |Af ρ y z| ≤ rdn_term_CA d * rdA T b z * ∑ l ∈ range (cutL α δ (j + 1) ρ.length + 1),
        rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l y z := by
      by_cases hy : y ∈ M.avail (SCClock.annSet ρ)
      · have h := rdn_term_A_le_act (T := T) hd hdeg hb hδ (rdOrd_isSlotOrder G) α j ρ hyz
        refine h.trans (le_of_eq ?_)
        congr 1
        rw [rd_sum_filter_le_len]
        refine sum_congr rfl fun l _ => ?_
        unfold rdIntRowT
        rw [if_pos (show y ∈ (rdKappa G T b δ j (rdOrd G) ρ).T from hy)]
        rfl
      · have h0 : Af ρ y z = 0 := by
          simp only [Af, rdAf, Matrix.mul_apply]
          refine sum_eq_zero fun u _ => ?_
          unfold rdRs; rw [if_neg (fun h => hy h.2.1)]; simp
        rw [h0, abs_zero]
        exact mul_nonneg (mul_nonneg (rdn_term_CA_nonneg d) haz) hX0'
    rw [hX]
    calc ε * |Af ρ y z| ≤ ε * (rdn_term_CA d * rdA T b z * ∑ l ∈ range (cutL α δ (j + 1) ρ.length + 1),
          rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l y z) := mul_le_mul_of_nonneg_left hA hε0
      _ = 1 * rdA T b z * (ε * rdn_term_CA d * ∑ l ∈ range (cutL α δ (j + 1) ρ.length + 1),
          rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l y z) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hε0 (rdn_term_CA_nonneg d)) hX0')
          exact mul_le_mul_of_nonneg_right hβ1 haz
  have hlam1 : (1 : ℝ) ≤ lam := le_max_left _ _
  have ha0 : ∀ v, 0 ≤ rdA T b v := (rdM_valid (G := G) (T := T) (fun v => (hb v).1) hδ j).a_nonneg
  have hal : ∀ v, rdA T b v ≤ lam := fun v => rd_amax (fun w => (hb w).2) v
  have hex := rdn_term_extract Mf X (rdA T b) (by linarith) hlam1 ha0 hal (List.range r.length)
    hX0 hdiag hoff u w
  rw [hQ, List.length_range, ← hprod] at hex
  exact hex

end slots

/-! ## §T9. The terminal term of one record (clocks.md §5 "In the terminal term there is only one
`Y_δ`, so the same rule applies") -/

section termrec

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

theorem rdn_term_mul3_apply (X Y Z : Matrix V V ℝ) (v x : V) :
    (X * Y * Zᵀ) v x = ∑ w, ∑ w', X v w * Y w w' * Z x w' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  rw [sum_comm]

theorem rdn_term_iw_zero_self (κ : DescCfg V) (w : V) :
    rdIntRowT G d κ 0 w w = if w ∈ κ.T then 1 else 0 := by
  unfold rdIntRowT intRow
  split_ifs
  · rw [rdn_term_opaths_self]; simp [intW]
  · rfl

/-- **The terminal term of one record**: for `v ≠ x` and a record of positive probability,
`|(B Y_δ Bᵀ)(v,x)| ≤ β^{2(j+1)} d Σ_{m ≤ |V|} (B̃ IW_m^δ B̃ᵀ)(v,x)`; the diagonal of `Y_δ`
(`∼ a_w^{-1}`) is cancelled by the factor `a_w` of the prefix entering `w` (`rdn_term_B_major`). -/
theorem rdn_term_term_rec (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hδ : 0 ≤ δ)
    (rec : List (Finset V)) (hlen : rec.length = j + 1)
    (hP : (rdM G T b δ j).recordProb rec ≠ 0) {v x : V} (hvx : v ≠ x) :
    |(rdBm G T b α δ j rec * SCClock.C9.Ymat (rdM G T b δ j) (SCClock.annSet rec) (j + 1) *
        (rdBm G T b α δ j rec)ᵀ) v x| ≤
      (1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) * d *
        ∑ m ∈ range (Fintype.card V + 1),
          (rdn_term_Bt G T b α δ d j (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) rec *
            rdIntRowT G d (rdKappa G T b δ j (rdOrd G) rec) m *
            (rdn_term_Bt G T b α δ d j (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) rec)ᵀ)
            v x := by
  set M := rdM G T b δ j
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ j
  have hA := (SCClock.ClockData.annSet_valid hM hP).1
  set B := rdBm G T b α δ j rec
  set Y := SCClock.C9.Ymat M (SCClock.annSet rec) (j + 1)
  set Bt := rdn_term_Bt G T b α δ d j (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)) rec
  set κ := rdKappa G T b δ j (rdOrd G) rec
  set IW : ℕ → Matrix V V ℝ := fun m => rdIntRowT G d κ m
  set β := 1 + epsJ δ (j + 1) * rdCA d
  have hβ0 : 0 ≤ β := by
    have := (rd_eps_facts hδ j).2.1; have := one_le_rdCA d; positivity
  have hκ : κ = ⟨M.avail (SCClock.annSet rec), b, SCClock.gridT M.ε (j + 1), rdOrd G⟩ := by
    simp only [κ, rdKappa, hlen]; rfl
  have hmaj := rdn_term_B_major (T := T) (α := α) (j := j) hd hdeg hb hδ rec
  rw [hlen] at hmaj
  have hBt0 : ∀ u w, 0 ≤ Bt u w := fun u w => (hmaj u w).1
  have hIW0 : ∀ m u w, 0 ≤ IW m u w := fun m u w => rdn_term_iw_nonneg (fun v => (hb v).1) rec m u w
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβn : 0 ≤ β ^ (j + 1) := pow_nonneg hβ0 _
  set σ : V → V → ℝ := fun w w' => ∑ m ∈ range (Fintype.card V + 1), IW m w w'
  have hσ0 : ∀ w w', 0 ≤ σ w w' := fun w w' => sum_nonneg fun m _ => hIW0 m w w'
  have key : ∀ w w', |B v w| * |Y w w'| * |B x w'| ≤
      β ^ (2 * (j + 1)) * d * (Bt v w * σ w w' * Bt x w') := by
    intro w w'
    have e2 : β ^ (2 * (j + 1)) = β ^ (j + 1) * β ^ (j + 1) := by rw [two_mul, pow_add]
    by_cases hww : w = w'
    · subst hww
      have hdiag := rdn_term_Y_diag (G := G) hb hbT hδ j hA (j + 1) w
      have hIW0w : IW 0 w w = if w ∈ M.avail (SCClock.annSet rec) then 1 else 0 := by
        simp only [IW]; rw [rdn_term_iw_zero_self, hκ]
      have hσw : (if w ∈ M.avail (SCClock.annSet rec) then (1 : ℝ) else 0) ≤ σ w w := by
        rw [← hIW0w]
        exact single_le_sum (f := fun m => IW m w w) (fun m _ => hIW0 m w w)
          (mem_range.mpr (Nat.succ_pos _))
      have hYa : |Y w w| * rdA T b w ≤ σ w w := hdiag.trans hσw
      have hcore : |B v w| * |Y w w| * |B x w| ≤ β ^ (2 * (j + 1)) * (Bt v w * σ w w * Bt x w) := by
        by_cases hwx : w = x
        · subst hwx
          have h1 := (hmaj v w).2.2 hvx
          have h2 := (hmaj w w).2.1
          calc |B v w| * |Y w w| * |B w w|
              ≤ (β ^ (j + 1) * rdA T b w * Bt v w) * |Y w w| * (β ^ (j + 1) * Bt w w) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2 (abs_nonneg _) ?_
                exact mul_nonneg (mul_nonneg (mul_nonneg hβn
                  (rdn_term_rdA_pos hbT w).le) (hBt0 v w)) (abs_nonneg _)
            _ = β ^ (2 * (j + 1)) * (Bt v w * (|Y w w| * rdA T b w) * Bt w w) := by rw [e2]; ring
            _ ≤ β ^ (2 * (j + 1)) * (Bt v w * σ w w * Bt w w) := by
                apply mul_le_mul_of_nonneg_left _ (pow_nonneg hβ0 _)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYa (hBt0 v w))
                  (hBt0 w w)
        · have h1 := (hmaj v w).2.1
          have h2 := (hmaj x w).2.2 (Ne.symm hwx)
          calc |B v w| * |Y w w| * |B x w|
              ≤ (β ^ (j + 1) * Bt v w) * |Y w w| * (β ^ (j + 1) * rdA T b w * Bt x w) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2 (abs_nonneg _) ?_
                exact mul_nonneg (mul_nonneg hβn (hBt0 v w)) (abs_nonneg _)
            _ = β ^ (2 * (j + 1)) * (Bt v w * (|Y w w| * rdA T b w) * Bt x w) := by rw [e2]; ring
            _ ≤ β ^ (2 * (j + 1)) * (Bt v w * σ w w * Bt x w) := by
                apply mul_le_mul_of_nonneg_left _ (pow_nonneg hβ0 _)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYa (hBt0 v w))
                  (hBt0 x w)
      refine hcore.trans ?_
      have h0 : 0 ≤ Bt v w * σ w w * Bt x w :=
        mul_nonneg (mul_nonneg (hBt0 v w) (hσ0 w w)) (hBt0 x w)
      have h00 : 0 ≤ β ^ (2 * (j + 1)) := pow_nonneg hβ0 _
      calc β ^ (2 * (j + 1)) * (Bt v w * σ w w * Bt x w)
          = 1 * (β ^ (2 * (j + 1)) * (Bt v w * σ w w * Bt x w)) := by ring
        _ ≤ (d : ℝ) * (β ^ (2 * (j + 1)) * (Bt v w * σ w w * Bt x w)) :=
            mul_le_mul_of_nonneg_right hdR (mul_nonneg h00 h0)
        _ = _ := by ring
    · have hoff := rdn_term_Y_off (G := G) hd hdeg hb hbT hδ j hA (j + 1) hww
      have hYo : |Y w w'| ≤ (d : ℝ) * σ w w' := by
        refine hoff.trans (le_of_eq ?_)
        simp only [σ, IW, hκ]
        rfl
      have h1 := (hmaj v w).2.1
      have h2 := (hmaj x w').2.1
      calc |B v w| * |Y w w'| * |B x w'|
          ≤ (β ^ (j + 1) * Bt v w) * ((d : ℝ) * σ w w') * (β ^ (j + 1) * Bt x w') := by
            refine mul_le_mul (mul_le_mul h1 hYo (abs_nonneg _) (mul_nonneg hβn (hBt0 v w))) h2
              (abs_nonneg _) ?_
            exact mul_nonneg (mul_nonneg hβn (hBt0 v w)) (mul_nonneg (by linarith) (hσ0 w w'))
        _ = β ^ (2 * (j + 1)) * d * (Bt v w * σ w w' * Bt x w') := by rw [e2]; ring
  rw [rdn_term_mul3_apply]
  have hR : ∑ m ∈ range (Fintype.card V + 1), (Bt * IW m * Btᵀ) v x =
      ∑ w, ∑ w', Bt v w * σ w w' * Bt x w' := by
    simp_rw [rdn_term_mul3_apply, σ, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
  change _ ≤ β ^ (2 * (j + 1)) * d * ∑ m ∈ range (Fintype.card V + 1), (Bt * IW m * Btᵀ) v x
  rw [hR, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w' _ => ?_)
  rw [abs_mul, abs_mul]
  exact key w w'

end termrec

/-! ## §T10. List bookkeeping: flat term lists, filters, groups, weighted Hölder -/

section lists

theorem rdn_term_sum_flatMap {α β : Type*} (L : List α) (f : α → List β) (F : β → ℝ) :
    ((L.flatMap f).map F).sum = (L.map (fun a => ((f a).map F).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp

theorem rdn_term_filter_sum_le_map {ι : Type*} (L : List ι) (P : ι → Bool) (f g : ι → ℝ)
    (h : ∀ t ∈ L, P t = true → f t ≤ g t) (hg : ∀ t ∈ L, 0 ≤ g t) :
    ((L.filter P).map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun t ht hP => h t (List.mem_cons_of_mem a ht) hP)
      (fun t ht => hg t (List.mem_cons_of_mem a ht))
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with hPa
    · rw [List.map_cons, List.sum_cons]
      exact add_le_add (h a List.mem_cons_self hPa) ih'
    · have := hg a List.mem_cons_self
      linarith

theorem rdn_term_sum_groups {ι : Type*} (L : List ι) (grp : ι → ℕ) (f : ι → ℝ) (n : ℕ)
    (hn : ∀ t ∈ L, grp t < n) :
    (L.map f).sum = ∑ g ∈ range n, ((L.filter (fun t => grp t = g)).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun t ht => hn t (List.mem_cons_of_mem a ht))]
    have e : ∀ g, ((List.filter (fun t => decide (grp t = g)) (a :: L)).map f).sum =
        (if grp a = g then f a else 0) + ((L.filter (fun t => decide (grp t = g))).map f).sum := by
      intro g
      rw [List.filter_cons]
      by_cases h : grp a = g <;> simp [h]
    simp_rw [e]
    rw [sum_add_distrib, Finset.sum_ite_eq, if_pos (mem_range.mpr (hn a List.mem_cons_self))]

/-- **Weighted Hölder on a list**: `(Σ μE)^p ≤ (Σ μ)^{p-1} Σ μE^p`. -/
theorem rdn_term_list_jensen {ι : Type*} (L : List ι) (μ E : ι → ℝ) (hμ : ∀ t ∈ L, 0 ≤ μ t)
    (hE : ∀ t ∈ L, 0 ≤ E t) {p : ℝ} (hp : 1 ≤ p) :
    ((L.map (fun t => μ t * E t)).sum) ^ p ≤
      ((L.map μ).sum) ^ (p - 1) * (L.map (fun t => μ t * E t ^ p)).sum := by
  have hp0 : 0 < p := by linarith
  set w : Fin L.length → ℝ := fun i => μ L[i.1]
  set f : Fin L.length → ℝ := fun i => E L[i.1]
  have hw : ∀ i, 0 ≤ w i := fun i => hμ _ (List.getElem_mem _)
  have hf : ∀ i, 0 ≤ f i := fun i => hE _ (List.getElem_mem _)
  have h1 : (L.map (fun t => μ t * E t)).sum = ∑ i, w i * f i :=
    (Fin.sum_univ_fun_getElem L (fun t => μ t * E t)).symm
  have h2 : (L.map μ).sum = ∑ i, w i := (Fin.sum_univ_fun_getElem L μ).symm
  have h3 : (L.map (fun t => μ t * E t ^ p)).sum = ∑ i, w i * f i ^ p :=
    (Fin.sum_univ_fun_getElem L (fun t => μ t * E t ^ p)).symm
  rw [h1, h2, h3]
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg univ hp w f hw hf
  have hS0 : 0 ≤ ∑ i, w i * f i := sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)
  have hW0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hP0 : 0 ≤ ∑ i, w i * f i ^ p :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _)
  calc (∑ i, w i * f i) ^ p
      ≤ ((∑ i, w i) ^ (1 - p⁻¹) * (∑ i, w i * f i ^ p) ^ p⁻¹) ^ p :=
        Real.rpow_le_rpow hS0 hH hp0.le
    _ = ((∑ i, w i) ^ (1 - p⁻¹)) ^ p * ((∑ i, w i * f i ^ p) ^ p⁻¹) ^ p :=
        Real.mul_rpow (Real.rpow_nonneg hW0 _) (Real.rpow_nonneg hP0 _)
    _ = (∑ i, w i) ^ (p - 1) * ∑ i, w i * f i ^ p := by
        rw [← Real.rpow_mul hW0, Real.rpow_inv_rpow hP0 hp0.ne']
        congr 2
        field_simp

end lists

/-! ## §T11. Chains, terms and scales of one record -/

section terms

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The flat list of terms `(m, c₁, c₂)` of the expansion of `Σ_m (B̃ IW_m B̃ᵀ)(v,x)`: a terminal main
length `m` and the two prefix chains. -/
def rdn_term_Terms (Qs : List (List (DescCfg V × ℕ))) (M : ℕ) :
    List (ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) :=
  (List.range M).flatMap (fun m =>
    (rdn_term_Chs Qs).flatMap (fun c₁ => (rdn_term_Chs Qs).map (fun c₂ => (m, c₁, c₂))))

/-- The matched entry of a term: `Σ_z K_{c₁ ++ [(κ_δ, m)]}(v,z) K_{c₂}(x,z)`. -/
def rdn_term_E (κδ : DescCfg V) (v x : V) (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) : ℝ :=
  ∑ z, rdChainK G d (t.2.1 ++ [(κδ, t.1)]) v z * rdChainK G d t.2.2 x z

/-- The numerical scale of a term (clocks.md §5 "Group terms by the least dyadic
`r ≥ max(1+k+L, b)`"): `max(1 + Σ_{pieces}(l+1), m)`. -/
def rdn_term_Scale (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) : ℕ :=
  max (1 + ((t.2.1 ++ t.2.2).map (fun q => q.2 + 1)).sum) t.1

/-- The dyadic group: the least `g` with `scale ≤ 2^g`. -/
def rdn_term_Grp (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) : ℕ := Nat.clog 2 (rdn_term_Scale t)

theorem rdn_term_terms_sum (Qs : List (List (DescCfg V × ℕ))) (M : ℕ)
    (F : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ) → ℝ) :
    ((rdn_term_Terms Qs M).map F).sum = ∑ m ∈ range M,
      ((rdn_term_Chs Qs).map (fun c₁ => ((rdn_term_Chs Qs).map (fun c₂ => F (m, c₁, c₂))).sum)).sum := by
  unfold rdn_term_Terms
  rw [rdn_term_sum_flatMap, rdn_term_list_range_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [rdn_term_sum_flatMap]
  congr 1
  refine List.map_congr_left fun c₁ _ => ?_
  rw [List.map_map]
  rfl

theorem rdn_term_mul_tlist_apply {ι : Type*} (Z : Matrix V V ℝ) (b : ι → ℝ) (K : ι → Matrix V V ℝ)
    (v x : V) : ∀ L : List ι, (Z * ((L.map (fun c => b c • K c)).sum)ᵀ) v x =
      (L.map (fun c => b c * (Z * (K c)ᵀ) v x)).sum
  | [] => by simp
  | c :: L => by
    rw [List.map_cons, List.sum_cons, Matrix.transpose_add, Matrix.mul_add, Matrix.add_apply,
      rdn_term_mul_tlist_apply Z b K v x L, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul, List.map_cons, List.sum_cons]

theorem rdn_term_bil_expand {ι : Type*} (a b : ι → ℝ) (K : ι → Matrix V V ℝ) (Y : Matrix V V ℝ)
    (v x : V) (L₂ : List ι) : ∀ L₁ : List ι,
    ((L₁.map (fun c => a c • K c)).sum * Y * ((L₂.map (fun c => b c • K c)).sum)ᵀ) v x =
      (L₁.map (fun c₁ => (L₂.map (fun c₂ => a c₁ * b c₂ * (K c₁ * Y * (K c₂)ᵀ) v x)).sum)).sum
  | [] => by simp
  | c :: L => by
    rw [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.add_mul, Matrix.add_apply,
      rdn_term_bil_expand a b K Y v x L₂ L, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, rdn_term_mul_tlist_apply, List.map_cons, List.sum_cons]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun c₂ _ => by ring

theorem rdn_term_chainK_append (c : List (DescCfg V × ℕ)) (q : DescCfg V × ℕ) :
    rdChainK G d (c ++ [q]) = rdChainK G d c * rdIntRowT G d q.1 q.2 := by
  unfold rdChainK
  rw [List.map_append, List.prod_append]
  simp

theorem rdn_term_E_eq (κδ : DescCfg V) (v x : V) (m : ℕ) (c₁ c₂ : List (DescCfg V × ℕ)) :
    (rdChainK G d c₁ * rdIntRowT G d κδ m * (rdChainK G d c₂)ᵀ) v x =
      rdn_term_E G d κδ v x (m, c₁, c₂) := by
  unfold rdn_term_E
  rw [rdn_term_chainK_append, Matrix.mul_apply]
  rfl

/-- **Expansion of the terminal sum into terms** (clocks.md §5 "For the rest expand both prefix
series"): for piece weights `ω` and main-length weights `wm`,
`Σ_m wm(m) (B̃_ω IW_m B̃_ωᵀ)(v,x) = Σ_{(m,c₁,c₂)} wm(m) ω(c₁) ω(c₂) E(m,c₁,c₂)`. -/
theorem rdn_term_Phi_eq (Qs : List (List (DescCfg V × ℕ))) (κδ : DescCfg V) (M : ℕ)
    (ω : DescCfg V × ℕ → ℝ) (wm : ℕ → ℝ) (v x : V) :
    ∑ m ∈ range M, wm m *
      ((Qs.map (fun Q => (1 : Matrix V V ℝ) + (Q.map (fun q => ω q • rdIntRowT G d q.1 q.2)).sum)).prod *
        rdIntRowT G d κδ m *
        ((Qs.map (fun Q => (1 : Matrix V V ℝ) +
          (Q.map (fun q => ω q • rdIntRowT G d q.1 q.2)).sum)).prod)ᵀ) v x =
      ((rdn_term_Terms Qs M).map (fun t => wm t.1 * (t.2.1.map ω).prod * (t.2.2.map ω).prod *
        rdn_term_E G d κδ v x t)).sum := by
  rw [rdn_term_terms_sum, rdn_term_Chs_mat ω (fun q => rdIntRowT G d q.1 q.2) Qs]
  refine sum_congr rfl fun m _ => ?_
  rw [rdn_term_bil_expand, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun c₁ _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun c₂ _ => ?_
  have := rdn_term_E_eq G d κδ v x m c₁ c₂
  unfold rdChainK at this
  rw [this]
  ring

theorem rdn_term_chainK_nonneg : ∀ (L : List (DescCfg V × ℕ)),
    (∀ q ∈ L, ∀ v, 0 ≤ q.1.b v) → ∀ y z, 0 ≤ rdChainK G d L y z
  | [], _, y, z => by
    unfold rdChainK; simp only [List.map_nil, List.prod_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | q :: L, h, y, z => by
    unfold rdChainK
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine sum_nonneg fun u _ => mul_nonneg ?_ ?_
    · unfold rdIntRowT; split_ifs
      · exact rd_intRow_nonneg (h q List.mem_cons_self) q.1 rfl y q.2 u
      · exact le_rfl
    · exact rdn_term_chainK_nonneg L (fun q' hq' => h q' (List.mem_cons_of_mem q hq')) u z

theorem rdn_term_E_nonneg (κδ : DescCfg V) (hκ : ∀ v, 0 ≤ κδ.b v) (v x : V)
    (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ))
    (h1 : ∀ q ∈ t.2.1, ∀ v, 0 ≤ q.1.b v) (h2 : ∀ q ∈ t.2.2, ∀ v, 0 ≤ q.1.b v) :
    0 ≤ rdn_term_E G d κδ v x t := by
  unfold rdn_term_E
  refine sum_nonneg fun z _ => mul_nonneg ?_ (rdn_term_chainK_nonneg G d _ h2 x z)
  refine rdn_term_chainK_nonneg G d _ (fun q hq => ?_) v z
  rcases List.mem_append.mp hq with hq | hq
  · exact h1 q hq
  · rw [List.mem_singleton] at hq; subst hq; exact hκ

theorem rdn_term_mem_terms {Qs : List (List (DescCfg V × ℕ))} {M : ℕ}
    {t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)} (ht : t ∈ rdn_term_Terms Qs M) :
    t.1 < M ∧ t.2.1 ∈ rdn_term_Chs Qs ∧ t.2.2 ∈ rdn_term_Chs Qs := by
  unfold rdn_term_Terms at ht
  rw [List.mem_flatMap] at ht
  obtain ⟨m, hm, ht⟩ := ht
  rw [List.mem_flatMap] at ht
  obtain ⟨c₁, hc₁, ht⟩ := ht
  rw [List.mem_map] at ht
  obtain ⟨c₂, hc₂, rfl⟩ := ht
  exact ⟨List.mem_range.mp hm, hc₁, hc₂⟩

/-! ### Scales -/

theorem rdn_term_one_add_sum_le_prod : ∀ (L : List (DescCfg V × ℕ)),
    1 + (L.map (fun q => q.2 + 1)).sum ≤ (L.map (fun q => q.2 + 2)).prod
  | [] => by simp
  | q :: L => by
    have ih := rdn_term_one_add_sum_le_prod L
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
    set S := (L.map (fun q => q.2 + 1)).sum
    set P := (L.map (fun q => q.2 + 2)).prod
    have h1 : (q.2 + 2) * (1 + S) = q.2 + 2 + S + (q.2 + 1) * S := by ring
    have h2 : (q.2 + 2) * (1 + S) ≤ (q.2 + 2) * P := Nat.mul_le_mul_left _ ih
    omega

theorem rdn_term_scale_pos (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) :
    1 ≤ rdn_term_Scale t := le_trans (Nat.le_add_right 1 _) (le_max_left _ _)

theorem rdn_term_scale_le_pow (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) :
    rdn_term_Scale t ≤ 2 ^ rdn_term_Grp t := Nat.le_pow_clog (by norm_num) _

theorem rdn_term_pow_grp_le (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) :
    2 ^ rdn_term_Grp t ≤ 2 * rdn_term_Scale t := by
  unfold rdn_term_Grp
  have h1 := rdn_term_scale_pos t
  rcases Nat.lt_or_ge 1 (rdn_term_Scale t) with h | h
  · have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hg : 0 < Nat.clog 2 (rdn_term_Scale t) := Nat.clog_pos (by norm_num) h
    have e : 2 ^ Nat.clog 2 (rdn_term_Scale t) = 2 * 2 ^ (Nat.clog 2 (rdn_term_Scale t)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hg).symm
    rw [e]; omega
  · have : rdn_term_Scale t = 1 := by omega
    rw [this]; simp

/-- Moments: `scale ≤ ∏_{pieces}(l+2) · (m+1)` (clocks.md §5 "using `1+L ≤ ∏(1+l_j)`"). -/
theorem rdn_term_scale_le_prod (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) :
    rdn_term_Scale t ≤ ((t.2.1 ++ t.2.2).map (fun q => q.2 + 2)).prod * (t.1 + 1) := by
  have h := rdn_term_one_add_sum_le_prod (t.2.1 ++ t.2.2)
  unfold rdn_term_Scale
  have hP : 1 ≤ ((t.2.1 ++ t.2.2).map (fun q => q.2 + 2)).prod := by
    have : 1 ≤ 1 + ((t.2.1 ++ t.2.2).map (fun q => q.2 + 1)).sum := Nat.le_add_right 1 _
    omega
  refine max_le ?_ ?_
  · calc _ ≤ ((t.2.1 ++ t.2.2).map (fun q => q.2 + 2)).prod := h
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · calc t.1 ≤ 1 * (t.1 + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hP

/-- In group `g`: the main length and the total length are at most `2^g`. -/
theorem rdn_term_grp_lengths (t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) :
    t.1 ≤ 2 ^ rdn_term_Grp t ∧ ((t.2.1 ++ t.2.2).map Prod.snd).sum ≤ 2 ^ rdn_term_Grp t := by
  have h := rdn_term_scale_le_pow t
  have h1 : t.1 ≤ rdn_term_Scale t := le_max_right _ _
  have h2 : ((t.2.1 ++ t.2.2).map Prod.snd).sum ≤ rdn_term_Scale t := by
    have : ∀ L : List (DescCfg V × ℕ), (L.map Prod.snd).sum ≤ (L.map (fun q => q.2 + 1)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons q L ih => simp only [List.map_cons, List.sum_cons]; omega
    have h3 := this (t.2.1 ++ t.2.2)
    unfold rdn_term_Scale
    omega
  exact ⟨h1.trans h, h2.trans h⟩

end terms

/-! ## §T12. Per-record bounds: products over the slots, operator bounds of `B̃` -/

section recb

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

theorem rdn_term_kappa_ok (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (ρ : List (Finset V)) :
    (rdKappa G T b δ j (rdOrd G) ρ).T ⊆ T ∧ (rdKappa G T b δ j (rdOrd G) ρ).b = b ∧
      0 ≤ (rdKappa G T b δ j (rdOrd G) ρ).τ ∧
      SCGen.IsSlotOrder G (rdKappa G T b δ j (rdOrd G) ρ).ord :=
  ⟨fun _ hy => (SCClock.ClockData.mem_avail.mp hy).1, rfl, rd_gridT_nonneg hδ j _,
    rdOrd_isSlotOrder G⟩

theorem rdn_term_pieceOK (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (ρ : List (Finset V)) (l : ℕ) :
    RdPieceOK G d T (rdKappa G T b δ j (rdOrd G) ρ, l) := by
  obtain ⟨h1, h2, h3, h4⟩ := rdn_term_kappa_ok (G := G) (T := T) (j := j) hb hδ ρ
  exact ⟨h1, fun v => h2 ▸ hb v, h3, h4⟩

theorem rdn_term_slot_sum (c : ℝ) (φ : ℕ → ℝ) (ρ : List (Finset V)) :
    ((rdn_term_Slot G T b α δ j ρ).map (fun q => c * φ q.2)).sum =
      c * ∑ l ∈ range (cutL α δ (j + 1) ρ.length + 1), φ l := by
  unfold rdn_term_Slot
  rw [List.map_map, mul_sum]
  exact rdn_term_list_range_sum (fun l => c * φ l) _

theorem rdn_term_drop_length (r : List (Finset V)) {i : ℕ} (hi : i < r.length) :
    (r.drop (r.length - i)).length = i := by
  rw [List.length_drop]; omega

/-- The product over the slots of a record of length `j+1` is at most `exp` of the time sum. -/
theorem rdn_term_slots_prod_le (c : ℝ) (φ : ℕ → ℝ) (hc : 0 ≤ c) (hφ : ∀ l, 0 ≤ φ l)
    (r : List (Finset V)) (hlen : r.length = j + 1) :
    ((rdn_term_Slots G T b α δ j r).map (fun Q => 1 + (Q.map (fun q => c * φ q.2)).sum)).prod ≤
      Real.exp (∑ i ∈ range (j + 1), c * ∑ l ∈ range (cutL α δ (j + 1) i + 1), φ l) := by
  unfold rdn_term_Slots
  rw [List.map_map, hlen, rdn_term_list_range_prod]
  have e : ∀ i ∈ range (j + 1), ((fun Q => 1 + (Q.map (fun q => c * φ q.2)).sum) ∘
      (fun i => rdn_term_Slot G T b α δ j (r.drop (j + 1 - i)))) i =
      1 + c * ∑ l ∈ range (cutL α δ (j + 1) i + 1), φ l := by
    intro i hi
    simp only [Function.comp]
    rw [rdn_term_slot_sum]
    have : (r.drop (j + 1 - i)).length = i := by
      rw [← hlen]; exact rdn_term_drop_length r (by rw [hlen]; exact mem_range.mp hi)
    rw [this]
  rw [prod_congr rfl e]
  exact rdn_term_prod_one_add_le_exp _ _ fun i _ =>
    mul_nonneg hc (sum_nonneg fun l _ => hφ l)

/-- **Operator bound of `B̃`** (clocks.md (C12) "`‖B̃_t‖_{2→2} … ≤ C`. The first statement follows by
exponentiating the integrable bound"): `‖B̃_ω‖ ≤ ∏_i (1 + Σ_{q ∈ slot_i} ω(q) K_I)`. -/
theorem rdn_term_Bt_op (ω : DescCfg V × ℕ → ℝ) (hω : ∀ q, 0 ≤ ω q) {KI : ℝ}
    (hKI : ∀ (ρ : List (Finset V)) (l : ℕ), rdn_term_Op (rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l) KI)
    (r : List (Finset V)) :
    rdn_term_Op (rdn_term_Bt G T b α δ d j ω r)
      (((rdn_term_Slots G T b α δ j r).map (fun Q => 1 + (Q.map (fun q => ω q * KI)).sum)).prod) := by
  unfold rdn_term_Bt
  refine rdn_term_Op_list_prod _ _ _ fun Q hQ => ?_
  obtain ⟨ρ, rfl⟩ := rdn_term_slots_mem hQ
  refine rdn_term_Op_add rdn_term_Op_one (rdn_term_Op_list_sum _ _ _ fun q hq => ?_)
  have hq1 := (rdn_term_slot_mem hq).1
  have h := hKI ρ q.2
  rw [← hq1] at h
  exact rdn_term_Op_smul h (hω q)

end recb

/-! ## §T13. The two bounds (C15) per record -/

section c15rec

theorem rdn_term_prod_map_const {α : Type*} (k : ℝ) : ∀ c : List α, (c.map (fun _ => k)).prod = k ^ c.length
  | [] => by simp
  | a :: c => by rw [List.map_cons, List.prod_cons, rdn_term_prod_map_const k c, List.length_cons, pow_succ']

theorem rdn_term_prod_map_pow {α : Type*} (f : α → ℝ) (J : ℕ) :
    ∀ c : List α, (c.map (fun q => f q ^ J)).prod = (c.map f).prod ^ J
  | [] => by simp
  | a :: c => by rw [List.map_cons, List.prod_cons, rdn_term_prod_map_pow f J c, List.map_cons,
      List.prod_cons, mul_pow]

theorem rdn_term_prod_nonneg {α : Type*} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (c : List α) :
    0 ≤ (c.map f).prod :=
  List.prod_nonneg fun y hy => by
    rw [List.mem_map] at hy; obtain ⟨a, -, rfl⟩ := hy; exact hf a

theorem rdn_term_double_sum {ι : Type*} (L : List ι) (a : ι → ℝ) (k : ℝ) :
    (L.map (fun c₁ => (L.map (fun c₂ => k * a c₁ * a c₂)).sum)).sum = k * (L.map a).sum ^ 2 := by
  have e : ∀ c₁, (L.map (fun c₂ => k * a c₁ * a c₂)).sum = k * a c₁ * (L.map a).sum := fun c₁ =>
    List.sum_map_mul_left L a (k * a c₁)
  simp_rw [e]
  rw [List.sum_map_mul_right L (fun c₁ => k * a c₁) ((L.map a).sum), List.sum_map_mul_left L a k, sq]
  ring

theorem rdn_term_sum_range_ite_le (M N : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ m ∈ range M, (if m ≤ N then f m else 0) ≤ ∑ m ∈ range (N + 1), f m := by
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ => hf m)
  rw [mem_filter] at hm
  exact mem_range.mpr (Nat.lt_succ_of_le hm.2)

theorem rdn_term_cast_prod {V : Type*} : ∀ c : List (DescCfg V × ℕ),
    (((c.map (fun q => q.2 + 2)).prod : ℕ) : ℝ) = (c.map (fun q => (q.2 : ℝ) + 2)).prod
  | [] => by simp
  | q :: c => by
    rw [List.map_cons, List.prod_cons, Nat.cast_mul, rdn_term_cast_prod c, List.map_cons, List.prod_cons]
    push_cast; ring

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

theorem rdn_term_Phi_eq_Bt (ω : DescCfg V × ℕ → ℝ) (wm : ℕ → ℝ) (r : List (Finset V)) (v x : V) :
    ∑ m ∈ range (Fintype.card V + 1), wm m *
      (rdn_term_Bt G T b α δ d j ω r * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m *
        (rdn_term_Bt G T b α δ d j ω r)ᵀ) v x =
      ((rdn_term_Terms (rdn_term_Slots G T b α δ j r) (Fintype.card V + 1)).map (fun t => wm t.1 *
        (t.2.1.map ω).prod * (t.2.2.map ω).prod *
          rdn_term_E G d (rdKappa G T b δ j (rdOrd G) r) v x t)).sum :=
  rdn_term_Phi_eq G d _ _ _ ω wm v x

theorem rdn_term_terms_pieces (hb : ∀ v, 0 ≤ b v) {r : List (Finset V)}
    {t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)}
    (ht : t ∈ rdn_term_Terms (rdn_term_Slots G T b α δ j r) (Fintype.card V + 1)) :
    (∀ q ∈ t.2.1, ∃ ρ : List (Finset V), q.1 = rdKappa G T b δ j (rdOrd G) ρ) ∧
      (∀ q ∈ t.2.2, ∃ ρ : List (Finset V), q.1 = rdKappa G T b δ j (rdOrd G) ρ) := by
  obtain ⟨-, h1, h2⟩ := rdn_term_mem_terms ht
  exact ⟨fun q hq => rdn_term_piece_of_chs h1 hq, fun q hq => rdn_term_piece_of_chs h2 hq⟩

theorem rdn_term_terms_E_nonneg (hb : ∀ v, 0 ≤ b v) {r : List (Finset V)} (v x : V)
    {t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)}
    (ht : t ∈ rdn_term_Terms (rdn_term_Slots G T b α δ j r) (Fintype.card V + 1)) :
    0 ≤ rdn_term_E G d (rdKappa G T b δ j (rdOrd G) r) v x t := by
  obtain ⟨h1, h2⟩ := rdn_term_terms_pieces hb ht
  refine rdn_term_E_nonneg G d _ hb v x t (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨ρ, hρ⟩ := h1 q hq; rw [hρ]; exact hb
  · obtain ⟨ρ, hρ⟩ := h2 q hq; rw [hρ]; exact hb

/-- **(C15), first bound, per record** (clocks.md §5 "take `J+5` extra moments of `1+k+L` in (C16),
using `1+L ≤ ∏(1+l_j)` … The terminal time gives exponential decay"): the group-`g` part is at most
`2^J 2^{-gJ}` times the `J`-th moment `Σ_m d(m+1)^J (B̃_J IW_m B̃_Jᵀ)(v,x)`. -/
theorem rdn_term_grp_bound1 (hb : ∀ v, 0 ≤ b v) (J : ℕ) {ω : ℝ} (hω : 0 ≤ ω) (r : List (Finset V))
    (v x : V) (g : ℕ) :
    (((rdn_term_Terms (rdn_term_Slots G T b α δ j r) (Fintype.card V + 1)).filter (fun t => rdn_term_Grp t = g)).map
      (fun t => (d : ℝ) * (t.2.1.map (fun _ => ω)).prod * (t.2.2.map (fun _ => ω)).prod *
        rdn_term_E G d (rdKappa G T b δ j (rdOrd G) r) v x t)).sum ≤
      2 ^ J * (((2 : ℝ) ^ g) ^ J)⁻¹ * ∑ m ∈ range (Fintype.card V + 1),
        ((d : ℝ) * ((m : ℝ) + 1) ^ J) *
          (rdn_term_Bt G T b α δ d j (fun q => ω * ((q.2 : ℝ) + 2) ^ J) r *
            rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m *
            (rdn_term_Bt G T b α δ d j (fun q => ω * ((q.2 : ℝ) + 2) ^ J) r)ᵀ) v x := by
  rw [rdn_term_Phi_eq_Bt, ← List.sum_map_mul_left]
  set κδ := rdKappa G T b δ j (rdOrd G) r
  have hg0 : (0 : ℝ) < ((2 : ℝ) ^ g) ^ J := by positivity
  apply rdn_term_filter_sum_le_map
  · intro t ht hgrp
    rw [decide_eq_true_eq] at hgrp
    have hE := rdn_term_terms_E_nonneg (d := d) hb v x ht
    set c₁ := t.2.1
    set c₂ := t.2.2
    set m := t.1
    set a₁ := (c₁.map (fun _ => ω)).prod
    set a₂ := (c₂.map (fun _ => ω)).prod
    set P₁ := (c₁.map (fun q => (q.2 : ℝ) + 2)).prod
    set P₂ := (c₂.map (fun q => (q.2 : ℝ) + 2)).prod
    have ha₁ : 0 ≤ a₁ := rdn_term_prod_nonneg _ (fun _ => hω) c₁
    have ha₂ : 0 ≤ a₂ := rdn_term_prod_nonneg _ (fun _ => hω) c₂
    have hP₁ : 0 ≤ P₁ := rdn_term_prod_nonneg _ (fun q => by positivity) c₁
    have hP₂ : 0 ≤ P₂ := rdn_term_prod_nonneg _ (fun q => by positivity) c₂
    have hJ1 : (c₁.map (fun q => ω * ((q.2 : ℝ) + 2) ^ J)).prod = a₁ * P₁ ^ J := by
      rw [List.prod_map_mul, rdn_term_prod_map_pow]
    have hJ2 : (c₂.map (fun q => ω * ((q.2 : ℝ) + 2) ^ J)).prod = a₂ * P₂ ^ J := by
      rw [List.prod_map_mul, rdn_term_prod_map_pow]
    -- the scale inequality `2^g ≤ 2 (m+1) P₁ P₂`
    have hsc : (2 : ℝ) ^ g ≤ 2 * (((m : ℝ) + 1) * P₁ * P₂) := by
      have h1 := rdn_term_pow_grp_le t
      have h2 := rdn_term_scale_le_prod t
      rw [hgrp] at h1
      have h3 : 2 ^ g ≤ 2 * (((c₁.map (fun q => q.2 + 2)).prod *
          (c₂.map (fun q => q.2 + 2)).prod) * (m + 1)) := by
        have := h1.trans (Nat.mul_le_mul_left 2 h2)
        rw [List.map_append, List.prod_append] at this
        exact this
      have h4 : (2 : ℝ) ^ g ≤ 2 * (((((c₁.map (fun q => q.2 + 2)).prod : ℕ) : ℝ) *
          (((c₂.map (fun q => q.2 + 2)).prod : ℕ) : ℝ)) * ((m : ℝ) + 1)) := by
        exact_mod_cast h3
      rw [rdn_term_cast_prod, rdn_term_cast_prod] at h4
      calc (2 : ℝ) ^ g ≤ 2 * (P₁ * P₂ * ((m : ℝ) + 1)) := h4
        _ = 2 * (((m : ℝ) + 1) * P₁ * P₂) := by ring
    have hpow : ((2 : ℝ) ^ g) ^ J ≤ 2 ^ J * (((m : ℝ) + 1) ^ J * P₁ ^ J * P₂ ^ J) := by
      calc ((2 : ℝ) ^ g) ^ J ≤ (2 * (((m : ℝ) + 1) * P₁ * P₂)) ^ J :=
            pow_le_pow_left₀ (by positivity) hsc J
        _ = 2 ^ J * (((m : ℝ) + 1) ^ J * P₁ ^ J * P₂ ^ J) := by
            rw [mul_pow, mul_pow, mul_pow]
    have hone : 1 ≤ 2 ^ J * (((2 : ℝ) ^ g) ^ J)⁻¹ * (((m : ℝ) + 1) ^ J * P₁ ^ J * P₂ ^ J) := by
      rw [mul_comm (2 ^ J : ℝ), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hg0, one_mul]
      exact hpow
    have hf0 : 0 ≤ (d : ℝ) * a₁ * a₂ * rdn_term_E G d κδ v x t :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) ha₁) ha₂) hE
    rw [hJ1, hJ2]
    calc (d : ℝ) * a₁ * a₂ * rdn_term_E G d κδ v x t
        ≤ ((d : ℝ) * a₁ * a₂ * rdn_term_E G d κδ v x t) *
          (2 ^ J * (((2 : ℝ) ^ g) ^ J)⁻¹ * (((m : ℝ) + 1) ^ J * P₁ ^ J * P₂ ^ J)) :=
          le_mul_of_one_le_right hf0 hone
      _ = 2 ^ J * (((2 : ℝ) ^ g) ^ J)⁻¹ * ((d : ℝ) * ((m : ℝ) + 1) ^ J * (a₁ * P₁ ^ J) *
          (a₂ * P₂ ^ J) * rdn_term_E G d κδ v x t) := by ring
  · intro t ht
    have hE := rdn_term_terms_E_nonneg (d := d) hb v x ht
    refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) ?_) hE)
    · exact rdn_term_prod_nonneg _ (fun q => by positivity) _
    · exact rdn_term_prod_nonneg _ (fun q => by positivity) _

/-- **(C15), second bound, per record** (clocks.md §5: "The nominal mass of the matched paths is at
most `C^{k+2}(1+r)²∏(1+l_j) G^H_{≤10r}(v,x)` … Use Hölder with `p_*, p'` and sum the two main lengths
at cost `O((1+r)²)`"): weighted Hölder over the group, `rdn_chain` per term. -/
theorem rdn_term_grp_bound2 (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) {p C₀ : ℝ} (hp1 : 1 < p)
    (hC₀ : 0 ≤ C₀)
    (hch : ∀ (L₁ L₂ : List (DescCfg V × ℕ)), (∀ q ∈ L₁ ++ L₂, RdPieceOK G d T q) → ∀ v x : V,
      (∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z) ^ p ≤
        C₀ ^ ((L₁ ++ L₂).length + 1) * ((L₁ ++ L₂).map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          SCGreen.greenLe (restr G T) d ((L₁ ++ L₂).map Prod.snd).sum v x)
    {ω : ℝ} (hω : 0 ≤ ω) (r : List (Finset V)) (v x : V) (g : ℕ) :
    ((((rdn_term_Terms (rdn_term_Slots G T b α δ j r) (Fintype.card V + 1)).filter (fun t => rdn_term_Grp t = g)).map
      (fun t => (d : ℝ) * (t.2.1.map (fun _ => ω)).prod * (t.2.2.map (fun _ => ω)).prod *
        rdn_term_E G d (rdKappa G T b δ j (rdOrd G) r) v x t)).sum) ^ p ≤
      (((2 : ℝ) ^ g + 1) * ((d : ℝ) *
        ((rdn_term_Chs (rdn_term_Slots G T b α δ j r)).map (fun c => (c.map (fun _ => ω)).prod)).sum ^ 2)) ^
          (p - 1) *
      (((2 : ℝ) ^ g + 1) ^ 3 * ((d : ℝ) * C₀ ^ 2 *
        ((rdn_term_Chs (rdn_term_Slots G T b α δ j r)).map
          (fun c => (c.map (fun q => ω * C₀ * ((q.2 : ℝ) + 1) ^ 2)).prod)).sum ^ 2) *
        SCGreen.greenLe (restr G T) d (10 * 2 ^ g) v x) := by
  set Qs := rdn_term_Slots G T b α δ j r
  set κδ := rdKappa G T b δ j (rdOrd G) r
  set L := rdn_term_Terms Qs (Fintype.card V + 1)
  set F := L.filter (fun t => rdn_term_Grp t = g)
  set μ : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ) → ℝ := fun t =>
    (d : ℝ) * (t.2.1.map (fun _ => ω)).prod * (t.2.2.map (fun _ => ω)).prod
  set E := rdn_term_E G d κδ v x
  set fq : DescCfg V × ℕ → ℝ := fun q => ((q.2 : ℝ) + 1) ^ 2
  set a₂ : List (DescCfg V × ℕ) → ℝ := fun c => (c.map (fun q => ω * C₀ * fq q)).prod
  set A₁ := ((rdn_term_Chs Qs).map (fun c => (c.map (fun _ => ω)).prod)).sum
  set A₂ := ((rdn_term_Chs Qs).map a₂).sum
  set Gg := SCGreen.greenLe (restr G T) d (10 * 2 ^ g) v x
  have hGg : 0 ≤ Gg := SCGreen.greenLe_nonneg _ _ _ _ _
  have hμ0 : ∀ t, 0 ≤ μ t := fun t => mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
    (rdn_term_prod_nonneg _ (fun _ => hω) _)) (rdn_term_prod_nonneg _ (fun _ => hω) _)
  have ha₂0 : ∀ c, 0 ≤ a₂ c := fun c => rdn_term_prod_nonneg _ (fun q => by positivity) c
  have hFL : ∀ t ∈ F, t ∈ L ∧ rdn_term_Grp t = g := fun t ht => by
    simpa only [F, List.mem_filter, decide_eq_true_eq] using ht
  have hE0 : ∀ t ∈ F, 0 ≤ E t := fun t ht =>
    rdn_term_terms_E_nonneg (fun v => (hb v).1) v x (hFL t ht).1
  have hjen := rdn_term_list_jensen F μ E (fun t _ => hμ0 t) hE0 hp1.le
  have hNcast : (((2 ^ g : ℕ) : ℝ)) = (2 : ℝ) ^ g := by push_cast; ring
  -- the total weight of the group
  have hW : (F.map μ).sum ≤ ((2 : ℝ) ^ g + 1) * ((d : ℝ) * A₁ ^ 2) := by
    refine (rdn_term_filter_sum_le_map L _ μ (fun t => if t.1 ≤ 2 ^ g then μ t else 0) ?_ ?_).trans ?_
    · intro t ht hgrp
      rw [decide_eq_true_eq] at hgrp
      have hm := (rdn_term_grp_lengths t).1
      rw [hgrp] at hm
      rw [if_pos hm]
    · intro t _; split_ifs
      · exact hμ0 t
      · exact le_rfl
    · rw [rdn_term_terms_sum]
      have e : ∀ m, ((rdn_term_Chs Qs).map (fun c₁ => ((rdn_term_Chs Qs).map (fun c₂ =>
          (fun t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ) =>
            if t.1 ≤ 2 ^ g then μ t else 0) (m, c₁, c₂))).sum)).sum =
          if m ≤ 2 ^ g then (d : ℝ) * A₁ ^ 2 else 0 := by
        intro m
        by_cases hm : m ≤ 2 ^ g
        · simp only [if_pos hm, μ]; exact rdn_term_double_sum _ _ _
        · simp [if_neg hm]
      rw [sum_congr rfl fun m _ => e m]
      refine (rdn_term_sum_range_ite_le _ _ (fun _ => (d : ℝ) * A₁ ^ 2) (fun _ => by positivity)).trans
        (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast; ring
  -- the `p`-th powers of the group
  have hP : (F.map (fun t => μ t * E t ^ p)).sum ≤
      ((2 : ℝ) ^ g + 1) ^ 3 * ((d : ℝ) * C₀ ^ 2 * A₂ ^ 2) * Gg := by
    refine (rdn_term_filter_sum_le_map L _ _ (fun t => if t.1 ≤ 2 ^ g then
        ((d : ℝ) * C₀ ^ 2 * ((t.1 : ℝ) + 1) ^ 2 * Gg) * a₂ t.2.1 * a₂ t.2.2 else 0) ?_ ?_).trans ?_
    · intro t ht hgrp
      rw [decide_eq_true_eq] at hgrp
      obtain ⟨hm, hLs⟩ := rdn_term_grp_lengths t
      rw [hgrp] at hm hLs
      rw [if_pos hm]
      obtain ⟨h1, h2⟩ := rdn_term_terms_pieces (fun v => (hb v).1) ht
      have hok : ∀ q ∈ (t.2.1 ++ [(κδ, t.1)]) ++ t.2.2, RdPieceOK G d T q := by
        intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | rfl) | hq
        · obtain ⟨ρ, hρ⟩ := h1 q hq
          have h := rdn_term_pieceOK (G := G) (T := T) (j := j) hb hδ ρ q.2
          rw [← hρ] at h; exact h
        · exact rdn_term_pieceOK hb hδ r t.1
        · obtain ⟨ρ, hρ⟩ := h2 q hq
          have h := rdn_term_pieceOK (G := G) (T := T) (j := j) hb hδ ρ q.2
          rw [← hρ] at h; exact h
      have hc := hch (t.2.1 ++ [(κδ, t.1)]) t.2.2 hok v x
      have hLs' : (((t.2.1 ++ [(κδ, t.1)]) ++ t.2.2).map Prod.snd).sum ≤ 10 * 2 ^ g := by
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil] at hLs ⊢
        omega
      have hG := SCGreen.greenLe_mono (restr G T) d hLs' v x
      set m := t.1
      set c₁ := t.2.1
      set c₂ := t.2.2
      have hlen : ((c₁ ++ [(κδ, m)]) ++ c₂).length + 1 = c₁.length + c₂.length + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hprod : (((c₁ ++ [(κδ, m)]) ++ c₂).map fq).prod =
          (c₁.map fq).prod * ((m : ℝ) + 1) ^ 2 * (c₂.map fq).prod := by
        simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, fq]
        ring
      have ha₂ : ∀ c : List (DescCfg V × ℕ), a₂ c = ω ^ c.length * C₀ ^ c.length * (c.map fq).prod := by
        intro c
        simp only [a₂]
        rw [List.prod_map_mul, rdn_term_prod_map_const, mul_pow]
      have hpf0 : 0 ≤ (((c₁ ++ [(κδ, m)]) ++ c₂).map fq).prod :=
        rdn_term_prod_nonneg _ (fun q => by positivity) _
      have hC0p : 0 ≤ C₀ ^ (((c₁ ++ [(κδ, m)]) ++ c₂).length + 1) := pow_nonneg hC₀ _
      calc μ t * E t ^ p
          ≤ μ t * (C₀ ^ (((c₁ ++ [(κδ, m)]) ++ c₂).length + 1) *
              (((c₁ ++ [(κδ, m)]) ++ c₂).map fq).prod * Gg) := by
            refine mul_le_mul_of_nonneg_left (hc.trans ?_) (hμ0 t)
            exact mul_le_mul_of_nonneg_left hG (mul_nonneg hC0p hpf0)
        _ = (d : ℝ) * C₀ ^ 2 * ((m : ℝ) + 1) ^ 2 * Gg * a₂ c₁ * a₂ c₂ := by
            rw [hlen, hprod, ha₂, ha₂]
            simp only [μ, rdn_term_prod_map_const]
            rw [pow_add, pow_add]
            ring
    · intro t _
      split_ifs
      · exact mul_nonneg (mul_nonneg (by positivity) (ha₂0 _)) (ha₂0 _)
      · exact le_rfl
    · rw [rdn_term_terms_sum]
      have e : ∀ m, ((rdn_term_Chs Qs).map (fun c₁ => ((rdn_term_Chs Qs).map (fun c₂ =>
          (fun t : ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ) => if t.1 ≤ 2 ^ g then
            ((d : ℝ) * C₀ ^ 2 * ((t.1 : ℝ) + 1) ^ 2 * Gg) * a₂ t.2.1 * a₂ t.2.2 else 0)
            (m, c₁, c₂))).sum)).sum =
          if m ≤ 2 ^ g then ((d : ℝ) * C₀ ^ 2 * ((m : ℝ) + 1) ^ 2 * Gg) * A₂ ^ 2 else 0 := by
        intro m
        by_cases hm : m ≤ 2 ^ g
        · simp only [if_pos hm]; exact rdn_term_double_sum _ _ _
        · simp [if_neg hm]
      rw [sum_congr rfl fun m _ => e m]
      refine (rdn_term_sum_range_ite_le _ _ _ (fun m => by positivity)).trans ?_
      have hb' : ∀ m ∈ range (2 ^ g + 1),
          (d : ℝ) * C₀ ^ 2 * ((m : ℝ) + 1) ^ 2 * Gg * A₂ ^ 2 ≤
            (d : ℝ) * C₀ ^ 2 * ((2 : ℝ) ^ g + 1) ^ 2 * Gg * A₂ ^ 2 := by
        intro m hm
        have hm' : (m : ℝ) ≤ (2 : ℝ) ^ g := by
          rw [← hNcast]; exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hm)
        have : ((m : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ g + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h0 : 0 ≤ (d : ℝ) * C₀ ^ 2 := by positivity
        have h1 : 0 ≤ Gg * A₂ ^ 2 := mul_nonneg hGg (sq_nonneg _)
        calc (d : ℝ) * C₀ ^ 2 * ((m : ℝ) + 1) ^ 2 * Gg * A₂ ^ 2
            = ((d : ℝ) * C₀ ^ 2) * ((m : ℝ) + 1) ^ 2 * (Gg * A₂ ^ 2) := by ring
          _ ≤ ((d : ℝ) * C₀ ^ 2) * ((2 : ℝ) ^ g + 1) ^ 2 * (Gg * A₂ ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) h1
          _ = _ := by ring
      refine (sum_le_sum hb').trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast; ring
  have hW0 : 0 ≤ (F.map μ).sum := List.sum_nonneg fun y hy => by
    rw [List.mem_map] at hy; obtain ⟨t, -, rfl⟩ := hy; exact hμ0 t
  have hP0 : 0 ≤ (F.map (fun t => μ t * E t ^ p)).sum := List.sum_nonneg fun y hy => by
    rw [List.mem_map] at hy; obtain ⟨t, ht, rfl⟩ := hy
    exact mul_nonneg (hμ0 t) (Real.rpow_nonneg (hE0 t ht) _)
  calc ((F.map (fun t => μ t * E t)).sum) ^ p
      ≤ (F.map μ).sum ^ (p - 1) * (F.map (fun t => μ t * E t ^ p)).sum := hjen
    _ ≤ (((2 : ℝ) ^ g + 1) * ((d : ℝ) * A₁ ^ 2)) ^ (p - 1) *
        (((2 : ℝ) ^ g + 1) ^ 3 * ((d : ℝ) * C₀ ^ 2 * A₂ ^ 2) * Gg) :=
      mul_le_mul (Real.rpow_le_rpow hW0 hW (by linarith)) hP hP0
        (Real.rpow_nonneg (by positivity) _)

end c15rec

/-! ## §T14. Uniform constants: (C16) for the slot products, the moment sum, `β^{2(j+1)}` -/

section unif

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

theorem rdn_term_beta_le (hδ : 0 ≤ δ) (j : ℕ) :
    (1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) ≤ Real.exp (2 * δ * rdCA d) := by
  have hε0 := (rd_eps_facts hδ j).2.1
  have hε := (rd_eps_facts hδ j).2.2.1
  have hCA := one_le_rdCA d
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1 : 1 + epsJ δ (j + 1) * rdCA d ≤ Real.exp (epsJ δ (j + 1) * rdCA d) := by
    have := Real.add_one_le_exp (epsJ δ (j + 1) * rdCA d); linarith
  calc (1 + epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1))
      ≤ Real.exp (epsJ δ (j + 1) * rdCA d) ^ (2 * (j + 1)) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp (((2 * (j + 1) : ℕ) : ℝ) * (epsJ δ (j + 1) * rdCA d)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (2 * δ * rdCA d) := by
        apply Real.exp_le_exp.mpr
        have h2 : ((j : ℝ) + 1) * epsJ δ (j + 1) ≤ δ := by
          calc ((j : ℝ) + 1) * epsJ δ (j + 1) ≤ ((j : ℝ) + 1) * (δ / ((j : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hε hj.le
            _ = δ := by field_simp
        push_cast
        nlinarith [one_le_rdCA d]

/-- **(C16) for a record**: the slot product with piece weight `ω = λ ε C'_A` and a polynomial
length weight `φ(l) ≤ K'(l+2)^D` is at most `exp(λ C'_A K' 3^{D+1}·2)` when `α(D+1) ≤ 1/2`. -/
theorem rdn_term_slots_exp_le (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r : List (Finset V))
    (hlen : r.length = j + 1) (φ : ℕ → ℝ) {K' : ℝ} (D : ℕ) (hK' : 0 ≤ K')
    (hφ : ∀ l, 0 ≤ φ l ∧ φ l ≤ K' * ((l : ℝ) + 2) ^ D) (hαD : α * ((D : ℝ) + 1) ≤ 1 / 2) :
    ((rdn_term_Slots G T b α δ j r).map (fun Q => 1 + (Q.map (fun q =>
        max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d) * φ q.2)).sum)).prod ≤
      Real.exp (max 1 (lamc d) * rdn_term_CA d * K' * 3 ^ (D + 1) * 2) := by
  set lam := max 1 (lamc d)
  have hlam : 0 ≤ lam := le_trans zero_le_one (le_max_left _ _)
  have hε0 := (rd_eps_facts hδ0.le j).2.1
  have hω0 : 0 ≤ lam * (epsJ δ (j + 1) * rdn_term_CA d) :=
    mul_nonneg hlam (mul_nonneg hε0 (rdn_term_CA_nonneg d))
  refine (rdn_term_slots_prod_le _ φ hω0 (fun l => (hφ l).1) r hlen).trans (Real.exp_le_exp.mpr ?_)
  have hKK : 0 ≤ lam * rdn_term_CA d * K' := mul_nonneg (mul_nonneg hlam (rdn_term_CA_nonneg d)) hK'
  have h16 := rdn_term_c16 hα hδ0 hδ1 D hαD hKK j
  refine le_trans (sum_le_sum fun i _ => ?_) h16
  have hs : ∑ l ∈ range (cutL α δ (j + 1) i + 1), φ l ≤
      K' * ∑ l ∈ range (cutL α δ (j + 1) i + 1), ((l : ℝ) + 2) ^ D := by
    rw [mul_sum]; exact sum_le_sum fun l _ => (hφ l).2
  calc lam * (epsJ δ (j + 1) * rdn_term_CA d) * ∑ l ∈ range (cutL α δ (j + 1) i + 1), φ l
      ≤ lam * (epsJ δ (j + 1) * rdn_term_CA d) *
          (K' * ∑ l ∈ range (cutL α δ (j + 1) i + 1), ((l : ℝ) + 2) ^ D) :=
        mul_le_mul_of_nonneg_left hs hω0
    _ = epsJ δ (j + 1) * (lam * rdn_term_CA d * K' *
          ∑ l ∈ range (cutL α δ (j + 1) i + 1), ((l : ℝ) + 2) ^ D) := by ring

/-- The chain mass `Σ_c ω^{|c|}` of a record. -/
theorem rdn_term_A1_le (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r : List (Finset V))
    (hlen : r.length = j + 1) (hαD : α * ((0 : ℕ) + 1 : ℝ) ≤ 1 / 2) :
    ((rdn_term_Chs (rdn_term_Slots G T b α δ j r)).map (fun c =>
        (c.map (fun _ => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d))).prod)).sum ≤
      Real.exp (max 1 (lamc d) * rdn_term_CA d * 1 * 3 ^ (0 + 1) * 2) := by
  rw [← rdn_term_Chs_scal]
  have h := rdn_term_slots_exp_le (G := G) (T := T) (b := b) (d := d) hα hδ0 hδ1 r hlen
    (fun _ => 1) 0 zero_le_one (fun l => ⟨zero_le_one, by simp⟩) hαD
  simpa only [mul_one] using h

/-- The weighted chain mass `Σ_c ∏ (ω C₀ (l+1)²)` of a record. -/
theorem rdn_term_A2_le (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r : List (Finset V))
    (hlen : r.length = j + 1) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hαD : α * ((2 : ℕ) + 1 : ℝ) ≤ 1 / 2) :
    ((rdn_term_Chs (rdn_term_Slots G T b α δ j r)).map (fun c =>
        (c.map (fun q => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d) * C₀ *
          ((q.2 : ℝ) + 1) ^ 2)).prod)).sum ≤
      Real.exp (max 1 (lamc d) * rdn_term_CA d * C₀ * 3 ^ (2 + 1) * 2) := by
  rw [← rdn_term_Chs_scal]
  have h := rdn_term_slots_exp_le (G := G) (T := T) (b := b) (d := d) hα hδ0 hδ1 r hlen
    (fun l => C₀ * ((l : ℝ) + 1) ^ 2) 2 hC₀ (fun l => ⟨by positivity,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hC₀⟩) hαD
  simpa only [mul_assoc] using h

/-- **The `J`-th moment of the terminal sum is bounded** (operator bounds of `B̃_J` from (C16), decay
`e^{-cδm}` of the terminal main piece from `intW_sq_le` at `τ = δ`). -/
theorem rdn_term_momJ_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (J : ℕ) (hαJ : α * ((J : ℝ) + 1) ≤ 1 / 2) {Kp : ℝ}
    (hKp : ∀ M : ℕ, ∑ m ∈ range M, ((m : ℝ) + 1) ^ J * Real.exp (-(cI * δ / 2 * m)) ≤ Kp)
    (r : List (Finset V)) (hlen : r.length = j + 1) (v x : V) :
    ∑ m ∈ range (Fintype.card V + 1), ((d : ℝ) * ((m : ℝ) + 1) ^ J) *
        (rdn_term_Bt G T b α δ d j (fun q => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d) *
            ((q.2 : ℝ) + 2) ^ J) r *
          rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m *
          (rdn_term_Bt G T b α δ d j (fun q => max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d) *
            ((q.2 : ℝ) + 2) ^ J) r)ᵀ) v x ≤
      (d : ℝ) * Real.exp (max 1 (lamc d) * rdn_term_CA d * Real.sqrt (2 * CI) * 3 ^ (J + 1) * 2) ^ 2 *
        Real.sqrt (2 * CI) * Kp := by
  set ω := max 1 (lamc d) * (epsJ δ (j + 1) * rdn_term_CA d)
  set KI := Real.sqrt (2 * CI)
  have hKI0 : 0 ≤ KI := Real.sqrt_nonneg _
  have hε0 := (rd_eps_facts hδ0.le j).2.1
  have hω0 : 0 ≤ ω := mul_nonneg (le_trans zero_le_one (le_max_left _ _))
    (mul_nonneg hε0 (rdn_term_CA_nonneg d))
  set KJ := Real.exp (max 1 (lamc d) * rdn_term_CA d * KI * 3 ^ (J + 1) * 2)
  set Bt := rdn_term_Bt G T b α δ d j (fun q => ω * ((q.2 : ℝ) + 2) ^ J) r
  -- operator bounds of the interior rows
  have hIWop : ∀ (κ : DescCfg V), (∀ v, 0 ≤ κ.b v ∧ κ.b v ≤ lamc d) → 0 ≤ κ.τ →
      SCGen.IsSlotOrder G κ.ord → ∀ l : ℕ,
      rdn_term_Op (rdIntRowT G d κ l) (KI * Real.exp (-(cI * min κ.τ 1 * l) / 2)) := by
    intro κ hκb hκτ hκo l
    have h := rdn_term_iw_op G d hd hCI hI hdeg κ hκb hκτ hκo l
    rwa [Real.sqrt_mul (by linarith), rd_sqrt_exp] at h
  have hKI : ∀ (ρ : List (Finset V)) (l : ℕ),
      rdn_term_Op (rdIntRowT G d (rdKappa G T b δ j (rdOrd G) ρ) l) KI := by
    intro ρ l
    obtain ⟨-, h2, h3, h4⟩ := rdn_term_kappa_ok (G := G) (T := T) (j := j) hb hδ0.le ρ
    refine rdn_term_Op_mono (hIWop _ (fun v => h2 ▸ hb v) h3 h4 l) ?_
    have : Real.exp (-(cI * min (rdKappa G T b δ j (rdOrd G) ρ).τ 1 * l) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ min (rdKappa G T b δ j (rdOrd G) ρ).τ 1 := le_min h3 zero_le_one
      have : 0 ≤ cI * min (rdKappa G T b δ j (rdOrd G) ρ).τ 1 * l := by positivity
      linarith
    calc KI * Real.exp (-(cI * min (rdKappa G T b δ j (rdOrd G) ρ).τ 1 * l) / 2) ≤ KI * 1 :=
          mul_le_mul_of_nonneg_left this hKI0
      _ = KI := mul_one _
  -- operator bound of `B̃_J`
  have hBt : rdn_term_Op Bt KJ := by
    have h := rdn_term_Bt_op (α := α) (fun q => ω * ((q.2 : ℝ) + 2) ^ J)
      (fun q => mul_nonneg hω0 (by positivity)) hKI r
    refine rdn_term_Op_mono h ?_
    have e : (fun q : DescCfg V × ℕ => ω * ((q.2 : ℝ) + 2) ^ J * KI) =
        (fun q => ω * ((fun l : ℕ => ((l : ℝ) + 2) ^ J * KI) q.2)) := by
      funext q; ring
    rw [e]
    exact rdn_term_slots_exp_le hα hδ0 hδ1 r hlen (fun l : ℕ => ((l : ℝ) + 2) ^ J * KI) (K' := KI) J
      hKI0 (fun l => ⟨by positivity, le_of_eq (by ring)⟩) hαJ
  have hBtT := rdn_term_Op_transpose hBt
  have hKJ0 : 0 ≤ KJ := (Real.exp_pos _).le
  -- the terminal piece: `τ = δ`
  have hτ : (rdKappa G T b δ j (rdOrd G) r).τ = δ := by
    unfold rdKappa
    simp only [hlen]
    exact (rd_eps_facts hδ0.le j).1
  have hmin : min (rdKappa G T b δ j (rdOrd G) r).τ 1 = δ := by rw [hτ]; exact min_eq_left hδ1
  have hterm : ∀ m ∈ range (Fintype.card V + 1), ((d : ℝ) * ((m : ℝ) + 1) ^ J) *
      (Bt * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m * Btᵀ) v x ≤
      ((d : ℝ) * KJ ^ 2 * KI) * (((m : ℝ) + 1) ^ J * Real.exp (-(cI * δ / 2 * m))) := by
    intro m _
    obtain ⟨-, h2, h3, h4⟩ := rdn_term_kappa_ok (G := G) (T := T) (j := j) hb hδ0.le r
    have hY := hIWop _ (fun v => h2 ▸ hb v) h3 h4 m
    rw [hmin] at hY
    have hbil := rdn_term_bil_le hBt hY hBtT v x
    have hdm : 0 ≤ (d : ℝ) * ((m : ℝ) + 1) ^ J := by positivity
    have e : Real.exp (-(cI * δ * m) / 2) = Real.exp (-(cI * δ / 2 * m)) := by
      congr 1; ring
    rw [e] at hbil
    calc ((d : ℝ) * ((m : ℝ) + 1) ^ J) *
          (Bt * rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m * Btᵀ) v x
        ≤ ((d : ℝ) * ((m : ℝ) + 1) ^ J) * (KJ * (KI * Real.exp (-(cI * δ / 2 * m))) * KJ) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbil) hdm
      _ = ((d : ℝ) * KJ ^ 2 * KI) * (((m : ℝ) + 1) ^ J * Real.exp (-(cI * δ / 2 * m))) := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hKp _) (by positivity)

end unif

/-! ## §T15. Assembly at one instance: the dyadic Cauchy–Schwarz and the tail -/

section inst

theorem rdn_term_tail (n K : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hc : ∀ k, K ≤ k → f k = f K) :
    ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * f k ≤
      2 * ∑ k ∈ range (K + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 * f k := by
  have e : ∀ k : ℕ, (((2 : ℝ) ^ k)⁻¹) ^ 8 = ((1 : ℝ) / 256) ^ k := fun k => by
    rw [← inv_pow, ← pow_mul, mul_comm, pow_mul, one_div]; norm_num
  have hS0 : 0 ≤ ∑ k ∈ range (K + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 * f k :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (hf k)
  by_cases hn : n ≤ K + 1
  · calc _ ≤ ∑ k ∈ range (K + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 * f k :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn)
            (fun k _ _ => mul_nonneg (by positivity) (hf k))
      _ ≤ _ := by linarith
  · rw [not_le] at hn
    rw [← Finset.sum_range_add_sum_Ico _ hn.le]
    have hlast : (((2 : ℝ) ^ K)⁻¹) ^ 8 * f K ≤ ∑ k ∈ range (K + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 * f k :=
      single_le_sum (f := fun k => (((2 : ℝ) ^ k)⁻¹) ^ 8 * f k)
        (fun k _ => mul_nonneg (by positivity) (hf k)) (mem_range.mpr (Nat.lt_succ_self K))
    have htail : ∑ k ∈ Ico (K + 1) n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * f k ≤
        (((2 : ℝ) ^ K)⁻¹) ^ 8 * f K := by
      have h1 : ∑ k ∈ Ico (K + 1) n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * f k =
          f K * ∑ k ∈ Ico (K + 1) n, ((1 : ℝ) / 256) ^ k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [hc k (by have := (mem_Ico.mp hk).1; omega), e]; ring
      have h2 := geom_sum_Ico_le_of_lt_one (x := (1 : ℝ) / 256) (m := K + 1) (n := n)
        (by norm_num) (by norm_num)
      have h3 : ((1 : ℝ) / 256) ^ (K + 1) / (1 - 1 / 256) ≤ ((1 : ℝ) / 256) ^ K := by
        rw [pow_succ, div_le_iff₀ (by norm_num)]
        have : (0 : ℝ) ≤ ((1 : ℝ) / 256) ^ K := by positivity
        nlinarith
      rw [h1, e]
      calc f K * ∑ k ∈ Ico (K + 1) n, ((1 : ℝ) / 256) ^ k ≤ f K * ((1 : ℝ) / 256) ^ K :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (hf K)
        _ = ((1 : ℝ) / 256) ^ K * f K := by ring
    linarith

theorem rdn_term_rpow_le_one_add {z e : ℝ} (hz : 0 ≤ z) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    z ^ e ≤ 1 + z := by
  by_cases h : z ≤ 1
  · have := Real.rpow_le_one hz h he0; linarith
  · rw [not_le] at h
    have := Real.rpow_le_rpow_of_exponent_le h.le he1
    rw [Real.rpow_one] at this; linarith

theorem rdn_term_simplify {y X Z p : ℝ} (hy : 1 ≤ y) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hp1 : 1 < p)
    (hp2 : p < 2) :
    ((y + 1) * X) ^ (p - 1) * ((y + 1) ^ 3 * Z) ≤ 16 * (1 + X) * Z * y ^ 4 := by
  have h1 : ((y + 1) * X) ^ (p - 1) ≤ 2 * y * (1 + X) := by
    refine (rdn_term_rpow_le_one_add (by positivity) (by linarith) (by linarith)).trans ?_
    nlinarith
  have h2 : (y + 1) ^ 3 ≤ 8 * y ^ 3 := by
    have : y + 1 ≤ 2 * y := by linarith
    calc (y + 1) ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
      _ = 8 * y ^ 3 := by ring
  calc ((y + 1) * X) ^ (p - 1) * ((y + 1) ^ 3 * Z) ≤ (2 * y * (1 + X)) * (8 * y ^ 3 * Z) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hZ) (by positivity) (by positivity)
    _ = 16 * (1 + X) * Z * y ^ 4 := by ring

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d : ℕ}

/-- **The rest bound for the terminal term at one instance and one grid** (clocks.md §5, last two
paragraphs, for the terminal term): `rdTerm(v,x)² ≤ 2C' Σ_{k≤|V|} 2^{-8k} G^{G[T]}_{≤10·2^k}(v,x)`,
from the decomposition into dyadic groups, the two (C15) bounds per group and `dyadic_cs`. -/
theorem rdn_term_inst (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x) (hα : 0 < α) (J : ℕ)
    (hαJ : α * ((J : ℝ) + 1) ≤ 1 / 2) (hJ2 : 2 ≤ J) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {p C₀ : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hC₀ : 0 ≤ C₀)
    (hch : ∀ (L₁ L₂ : List (DescCfg V × ℕ)), (∀ q ∈ L₁ ++ L₂, RdPieceOK G d T q) → ∀ v x : V,
      (∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z) ^ p ≤
        C₀ ^ ((L₁ ++ L₂).length + 1) * ((L₁ ++ L₂).map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          SCGreen.greenLe (restr G T) d ((L₁ ++ L₂).map Prod.snd).sum v x)
    {Kp : ℝ} (hKp : ∀ M : ℕ, ∑ m ∈ range M, ((m : ℝ) + 1) ^ J * Real.exp (-(cI * δ / 2 * m)) ≤ Kp)
    {C1 C' : ℝ}
    (hCa : Real.exp (2 * δ * rdCA d) * 2 ^ J * ((d : ℝ) *
      Real.exp (max 1 (lamc d) * rdn_term_CA d * Real.sqrt (2 * CI) * 3 ^ (J + 1) * 2) ^ 2 *
        Real.sqrt (2 * CI) * Kp) ≤ C1)
    (hCb : Real.exp (2 * δ * rdCA d) ^ p * (16 * (1 + (d : ℝ) *
      Real.exp (max 1 (lamc d) * rdn_term_CA d * 1 * 3 ^ (0 + 1) * 2) ^ 2) *
        ((d : ℝ) * C₀ ^ 2 * Real.exp (max 1 (lamc d) * rdn_term_CA d * C₀ * 3 ^ (2 + 1) * 2) ^ 2)) ≤ C1)
    (hC' : 0 ≤ C')
    (hdy : ∀ (n : ℕ) (D g : ℕ → ℝ), (∀ k, 0 ≤ D k) → (∀ k, 0 ≤ g k) →
      (∀ k, D k ≤ C1 * ((2 : ℝ) ^ k) ^ (-(J : ℝ))) → (∀ k, D k ^ p ≤ C1 * ((2 : ℝ) ^ k) ^ (4 : ℝ) * g k) →
        (∑ k ∈ range n, D k) ^ 2 ≤ C' * ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * g k)
    (j : ℕ) {v x : V} (hxv : x ≠ v) :
    rdTerm G T b α δ j v x ^ 2 ≤ C' * (2 * ∑ k ∈ range (Fintype.card V + 1),
      (((2 : ℝ) ^ k)⁻¹) ^ 8 * SCGreen.greenLe (restr G T) d (10 * 2 ^ k) v x) := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  set M := rdM G T b δ j
  have hM : M.Valid := rdM_valid (fun v => (hb v).1) hδ0.le j
  set ε := epsJ δ (j + 1)
  have hε0 : 0 ≤ ε := (rd_eps_facts hδ0.le j).2.1
  set lam := max 1 (lamc d)
  set ω := lam * (ε * rdn_term_CA d)
  have hω0 : 0 ≤ ω := mul_nonneg (le_trans zero_le_one (le_max_left _ _))
    (mul_nonneg hε0 (rdn_term_CA_nonneg d))
  set β2 := (1 + ε * rdCA d) ^ (2 * (j + 1))
  have hβ20 : 0 ≤ β2 := pow_nonneg (by have := one_le_rdCA d; positivity) _
  set Eb := Real.exp (2 * δ * rdCA d)
  have hβ2 : β2 ≤ Eb := rdn_term_beta_le hδ0.le j
  set R := M.recs (j + 1)
  set Tm : List (Finset V) → List (ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ)) := fun r =>
    rdn_term_Terms (rdn_term_Slots G T b α δ j r) (Fintype.card V + 1)
  set Fn : List (Finset V) → ℕ × List (DescCfg V × ℕ) × List (DescCfg V × ℕ) → ℝ := fun r t =>
    (d : ℝ) * (t.2.1.map (fun _ => ω)).prod * (t.2.2.map (fun _ => ω)).prod *
      rdn_term_E G d (rdKappa G T b δ j (rdOrd G) r) v x t
  set Dr : List (Finset V) → ℕ → ℝ := fun r g =>
    (((Tm r).filter (fun t => rdn_term_Grp t = g)).map (Fn r)).sum
  set N := 1 + ∑ r ∈ R, ((Tm r).map rdn_term_Grp).sum
  set Dg : ℕ → ℝ := fun g => β2 * ∑ r ∈ R, M.recordProb r * Dr r g
  set Gk : ℕ → ℝ := fun k => SCGreen.greenLe (restr G T) d (10 * 2 ^ k) v x
  have hP0 : ∀ r, 0 ≤ M.recordProb r := fun r => SCClock.ClockData.recordProb_nonneg hM r
  have hP1 : ∑ r ∈ R, M.recordProb r = 1 := SCClock.ClockData.sum_recordProb hM (j + 1)
  have hlenR : ∀ r ∈ R, r.length = j + 1 := fun r hr => SCClock.ClockData.length_of_mem_recs hr
  have hFn0 : ∀ r, ∀ t ∈ Tm r, 0 ≤ Fn r t := by
    intro r t ht
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
      (rdn_term_prod_nonneg _ (fun _ => hω0) _)) (rdn_term_prod_nonneg _ (fun _ => hω0) _))
      (rdn_term_terms_E_nonneg (fun v => (hb v).1) v x ht)
  have hDr0 : ∀ r g, 0 ≤ Dr r g := fun r g => List.sum_nonneg fun y hy => by
    rw [List.mem_map] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact hFn0 r t (List.mem_of_mem_filter ht)
  have hDg0 : ∀ g, 0 ≤ Dg g := fun g =>
    mul_nonneg hβ20 (sum_nonneg fun r _ => mul_nonneg (hP0 r) (hDr0 r g))
  -- Step 1: `|rdTerm(v,x)| ≤ Σ_{g<N} D_g`
  have hgrpN : ∀ r ∈ R, ∀ t ∈ Tm r, rdn_term_Grp t < N := by
    intro r hr t ht
    have h1 : rdn_term_Grp t ≤ ((Tm r).map rdn_term_Grp).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have h2 : ((Tm r).map rdn_term_Grp).sum ≤ ∑ r ∈ R, ((Tm r).map rdn_term_Grp).sum :=
      single_le_sum (f := fun r => ((Tm r).map rdn_term_Grp).sum) (fun _ _ => Nat.zero_le _) hr
    omega
  have hstep1 : |rdTerm G T b α δ j v x| ≤ ∑ g ∈ range N, Dg g := by
    have hrec : ∀ r ∈ R, M.recordProb r *
        |(rdBm G T b α δ j r * SCClock.C9.Ymat M (SCClock.annSet r) (j + 1) *
          (rdBm G T b α δ j r)ᵀ) v x| ≤ M.recordProb r * (β2 * ((Tm r).map (Fn r)).sum) := by
      intro r hr
      by_cases hPr : M.recordProb r = 0
      · rw [hPr, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hP0 r)
      have h := rdn_term_term_rec (α := α) hd0 hdeg hb hbT hδ0.le r (hlenR r hr) hPr (Ne.symm hxv)
      refine h.trans (le_of_eq ?_)
      have hPhi := rdn_term_Phi_eq_Bt (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
        (fun _ => ω) (fun _ => (d : ℝ)) r v x
      beta_reduce at hPhi
      rw [mul_assoc, mul_sum]
      congr 1
    have hsplit : ∀ r ∈ R, ((Tm r).map (Fn r)).sum = ∑ g ∈ range N, Dr r g := fun r hr =>
      rdn_term_sum_groups (Tm r) rdn_term_Grp (Fn r) N (hgrpN r hr)
    calc |rdTerm G T b α δ j v x|
        = |∑ r ∈ R, M.recordProb r * (rdBm G T b α δ j r * SCClock.C9.Ymat M (SCClock.annSet r)
            (j + 1) * (rdBm G T b α δ j r)ᵀ) v x| := rfl
      _ ≤ ∑ r ∈ R, M.recordProb r * |(rdBm G T b α δ j r * SCClock.C9.Ymat M (SCClock.annSet r)
            (j + 1) * (rdBm G T b α δ j r)ᵀ) v x| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine sum_congr rfl fun r _ => ?_
          rw [abs_mul, abs_of_nonneg (hP0 r)]
      _ ≤ ∑ r ∈ R, M.recordProb r * (β2 * ((Tm r).map (Fn r)).sum) := sum_le_sum hrec
      _ = ∑ r ∈ R, M.recordProb r * (β2 * ∑ g ∈ range N, Dr r g) :=
          sum_congr rfl fun r hr => by rw [hsplit r hr]
      _ = ∑ g ∈ range N, Dg g := by
          simp only [Dg, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun g _ => sum_congr rfl fun r _ => by ring
  -- Step 2a: the first (C15) bound
  set KI := Real.sqrt (2 * CI)
  set KJ := Real.exp (max 1 (lamc d) * rdn_term_CA d * KI * 3 ^ (J + 1) * 2)
  set K1 := Real.exp (max 1 (lamc d) * rdn_term_CA d * 1 * 3 ^ (0 + 1) * 2)
  set K2 := Real.exp (max 1 (lamc d) * rdn_term_CA d * C₀ * 3 ^ (2 + 1) * 2)
  have hKp0 : 0 ≤ Kp := le_trans (by simp) (hKp 0)
  have hbound1 : ∀ g, Dg g ≤ C1 * ((2 : ℝ) ^ g) ^ (-(J : ℝ)) := by
    intro g
    set X := 2 ^ J * (((2 : ℝ) ^ g) ^ J)⁻¹ * ((d : ℝ) * KJ ^ 2 * KI * Kp)
    have hX : ∀ r ∈ R, Dr r g ≤ X := by
      intro r hr
      have h1 := rdn_term_grp_bound1 (G := G) (T := T) (α := α) (δ := δ) (d := d) (j := j)
        (fun v => (hb v).1) J hω0 r v x g
      have h2 := rdn_term_momJ_le (G := G) (T := T) (α := α) (d := d) (j := j) hd1 hdeg hb hα hδ0 hδ1
        hcI hCI hI J hαJ hKp r (hlenR r hr) v x
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsum : ∑ r ∈ R, M.recordProb r * Dr r g ≤ X := by
      calc ∑ r ∈ R, M.recordProb r * Dr r g ≤ ∑ r ∈ R, M.recordProb r * X :=
            sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hX r hr) (hP0 r)
        _ = X := by rw [← sum_mul, hP1, one_mul]
    have hX0 : 0 ≤ X := by positivity
    have hrpow : ((2 : ℝ) ^ g) ^ (-(J : ℝ)) = (((2 : ℝ) ^ g) ^ J)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hrpow]
    calc Dg g = β2 * ∑ r ∈ R, M.recordProb r * Dr r g := rfl
      _ ≤ Eb * X := mul_le_mul hβ2 hsum (sum_nonneg fun r _ => mul_nonneg (hP0 r) (hDr0 r g))
          (Real.exp_pos _).le
      _ = (Eb * 2 ^ J * ((d : ℝ) * KJ ^ 2 * KI * Kp)) * (((2 : ℝ) ^ g) ^ J)⁻¹ := by ring
      _ ≤ C1 * (((2 : ℝ) ^ g) ^ J)⁻¹ := mul_le_mul_of_nonneg_right hCa (by positivity)
  -- Step 2b: the second (C15) bound
  have hbound2 : ∀ g, Dg g ^ p ≤ C1 * ((2 : ℝ) ^ g) ^ (4 : ℝ) * Gk g := by
    intro g
    have hGk : 0 ≤ Gk g := SCGreen.greenLe_nonneg _ _ _ _ _
    set y : ℝ := (2 : ℝ) ^ g
    have hy : 1 ≤ y := one_le_pow₀ (by norm_num)
    set Y := 16 * (1 + (d : ℝ) * K1 ^ 2) * ((d : ℝ) * C₀ ^ 2 * K2 ^ 2) * y ^ 4 * Gk g
    have hY : ∀ r ∈ R, Dr r g ^ p ≤ Y := by
      intro r hr
      have h1 := rdn_term_grp_bound2 (G := G) (T := T) (α := α) (d := d) (j := j) hb hδ0.le hp1 hC₀
        hch hω0 r v x g
      have hA1 := rdn_term_A1_le (G := G) (T := T) (b := b) (d := d) hα hδ0 hδ1 r (hlenR r hr)
        (by have : (0 : ℝ) ≤ J := Nat.cast_nonneg J; push_cast; nlinarith)
      have hA2 := rdn_term_A2_le (G := G) (T := T) (b := b) (d := d) hα hδ0 hδ1 r (hlenR r hr) hC₀
        (by have : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
            push_cast; nlinarith)
      set A₁ := ((rdn_term_Chs (rdn_term_Slots G T b α δ j r)).map (fun c => (c.map (fun _ => ω)).prod)).sum
      set A₂ := ((rdn_term_Chs (rdn_term_Slots G T b α δ j r)).map
          (fun c => (c.map (fun q => ω * C₀ * ((q.2 : ℝ) + 1) ^ 2)).prod)).sum
      have hA10 : 0 ≤ A₁ := List.sum_nonneg fun z hz => by
        rw [List.mem_map] at hz; obtain ⟨c, -, rfl⟩ := hz
        exact rdn_term_prod_nonneg _ (fun _ => hω0) c
      have hA20 : 0 ≤ A₂ := List.sum_nonneg fun z hz => by
        rw [List.mem_map] at hz; obtain ⟨c, -, rfl⟩ := hz
        exact rdn_term_prod_nonneg _ (fun q => by positivity) c
      refine h1.trans ?_
      have hm1 : ((y + 1) * ((d : ℝ) * A₁ ^ 2)) ^ (p - 1) ≤ ((y + 1) * ((d : ℝ) * K1 ^ 2)) ^ (p - 1) := by
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA10 hA1 2) (Nat.cast_nonneg d)
      have hm2 : (y + 1) ^ 3 * ((d : ℝ) * C₀ ^ 2 * A₂ ^ 2) * Gk g ≤
          (y + 1) ^ 3 * ((d : ℝ) * C₀ ^ 2 * K2 ^ 2) * Gk g := by
        apply mul_le_mul_of_nonneg_right _ hGk
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA20 hA2 2) (by positivity)
      calc ((y + 1) * ((d : ℝ) * A₁ ^ 2)) ^ (p - 1) * ((y + 1) ^ 3 * ((d : ℝ) * C₀ ^ 2 * A₂ ^ 2) * Gk g)
          ≤ ((y + 1) * ((d : ℝ) * K1 ^ 2)) ^ (p - 1) *
              ((y + 1) ^ 3 * ((d : ℝ) * C₀ ^ 2 * K2 ^ 2) * Gk g) :=
            mul_le_mul hm1 hm2 (by positivity) (Real.rpow_nonneg (by positivity) _)
        _ = ((y + 1) * ((d : ℝ) * K1 ^ 2)) ^ (p - 1) *
              ((y + 1) ^ 3 * ((d : ℝ) * C₀ ^ 2 * K2 ^ 2 * Gk g)) := by ring
        _ ≤ 16 * (1 + (d : ℝ) * K1 ^ 2) * ((d : ℝ) * C₀ ^ 2 * K2 ^ 2 * Gk g) * y ^ 4 :=
            rdn_term_simplify hy (by positivity) (by positivity) hp1 hp2
        _ = Y := by ring
    have hJen : (∑ r ∈ R, M.recordProb r * Dr r g) ^ p ≤ ∑ r ∈ R, M.recordProb r * Dr r g ^ p :=
      Real.rpow_arith_mean_le_arith_mean_rpow R _ _ (fun r _ => hP0 r) hP1
        (fun r _ => hDr0 r g) hp1.le
    have hS : ∑ r ∈ R, M.recordProb r * Dr r g ^ p ≤ Y := by
      calc ∑ r ∈ R, M.recordProb r * Dr r g ^ p ≤ ∑ r ∈ R, M.recordProb r * Y :=
            sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hY r hr) (hP0 r)
        _ = Y := by rw [← sum_mul, hP1, one_mul]
    have hS0 : 0 ≤ ∑ r ∈ R, M.recordProb r * Dr r g :=
      sum_nonneg fun r _ => mul_nonneg (hP0 r) (hDr0 r g)
    have hy4 : y ^ (4 : ℝ) = y ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hy4]
    calc Dg g ^ p = β2 ^ p * (∑ r ∈ R, M.recordProb r * Dr r g) ^ p := Real.mul_rpow hβ20 hS0
      _ ≤ Eb ^ p * Y := mul_le_mul (Real.rpow_le_rpow hβ20 hβ2 (by linarith)) (hJen.trans hS)
          (Real.rpow_nonneg hS0 _) (Real.rpow_nonneg (Real.exp_pos _).le _)
      _ = (Eb ^ p * (16 * (1 + (d : ℝ) * K1 ^ 2) * ((d : ℝ) * C₀ ^ 2 * K2 ^ 2))) * y ^ 4 * Gk g := by
          ring
      _ ≤ C1 * y ^ 4 * Gk g := by
          apply mul_le_mul_of_nonneg_right _ hGk
          exact mul_le_mul_of_nonneg_right hCb (by positivity)
  -- Step 3: dyadic Cauchy–Schwarz and the tail
  have hdcs := hdy N Dg Gk hDg0 (fun k => SCGreen.greenLe_nonneg _ _ _ _ _) hbound1 hbound2
  have hsq : rdTerm G T b α δ j v x ^ 2 ≤ (∑ g ∈ range N, Dg g) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hstep1 2
  have htail := rdn_term_tail N (Fintype.card V) Gk (fun k => SCGreen.greenLe_nonneg _ _ _ _ _)
    (fun k hk => by
      simp only [Gk]
      have h1 : Fintype.card V ≤ 10 * 2 ^ k := by
        have := Nat.lt_two_pow_self (n := k); omega
      have h2 : Fintype.card V ≤ 10 * 2 ^ Fintype.card V := by
        have := Nat.lt_two_pow_self (n := Fintype.card V); omega
      rw [SCGreen.greenLe_of_card_le _ _ h1, SCGreen.greenLe_of_card_le _ _ h2])
  calc rdTerm G T b α δ j v x ^ 2 ≤ (∑ g ∈ range N, Dg g) ^ 2 := hsq
    _ ≤ C' * ∑ k ∈ range N, (((2 : ℝ) ^ k)⁻¹) ^ 8 * Gk k := hdcs
    _ ≤ C' * (2 * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 * Gk k) :=
        mul_le_mul_of_nonneg_left htail hC'

end inst

/-! ## §T16. The node `rdn_term` -/

/-- `G[T] ≤ H` for a model set `T ⊆ V(H)`. -/
theorem rdn_term_restr_le_exH {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (l : List V) {T : Finset V} (hT : T ⊆ extV P l) : restr P.GS T ≤ SCForest.exH P l := by
  intro a c h
  obtain ⟨hadj, haT, hcT⟩ := h
  have ha := hT haT
  have hc := hT hcT
  unfold extV at ha hc
  rw [mem_sdiff] at ha hc
  exact ⟨hadj, ha.2, hc.2⟩

/-- **[REST-TERM]** (clocks.md §5: "In the terminal term the sole `Y_δ` supplies one main piece and
the other is trivial. Group terms by the least dyadic `r ≥ max(1+k+L, b)`. For `x ≠ v` the positive
bound `D_r(v,x)` for that group satisfies (C15) … The terminal time gives exponential decay … By
Cauchy–Schwarz on the dyadic sum, the total squared norm of the remaining entries of row `v` on a
target set `U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"), from the three
inputs it needs: `intW_sq_le`, `dyadic_cs`, `rdn_chain`. Constants: `J = ⌈14/(2−p')⌉ + 2`,
`α₀ = 1/(2(J+2))`, `δ₀ = 1`, `C = 2C'` with `C'` of `dyadic_cs` at `(J, D₀ = 4, p', C₁)`;
`C_n = 0`, `j₀ = 0`. -/
theorem rdn_term_main {d : ℕ} (hd : 2 ≤ d) (H_intW_sq_le : IntWSqStmt d)
    (H_dyadic_cs : DyadicCSStmt) (H_rdn_chain : RdChainStmt d) : RdTermNode d := by
  obtain ⟨cI, CI, hcI, hCI, hI⟩ := H_intW_sq_le
  obtain ⟨p, C₀, hp1, hp2, hC₀, hch⟩ := H_rdn_chain
  set J : ℕ := ⌈(14 : ℝ) / (2 - p)⌉₊ + 2 with hJdef
  have hJ2 : 2 ≤ J := by omega
  have h2p : 0 < 2 - p := by linarith
  have hJ : (4 : ℝ) + 10 < (J : ℝ) * (2 - p) := by
    have h1 : (14 : ℝ) / (2 - p) ≤ ⌈(14 : ℝ) / (2 - p)⌉₊ := Nat.le_ceil _
    have h2 : (J : ℝ) = (⌈(14 : ℝ) / (2 - p)⌉₊ : ℝ) + 2 := by rw [hJdef]; push_cast; ring
    rw [div_le_iff₀ h2p] at h1
    rw [h2]
    nlinarith
  refine ⟨1 / (2 * ((J : ℝ) + 2)), by positivity, fun α hα0 hα1 => ?_⟩
  have hαJ : α * ((J : ℝ) + 1) ≤ 1 / 2 := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    calc α * ((J : ℝ) + 1) ≤ 1 / (2 * ((J : ℝ) + 2)) * ((J : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hα1 (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  refine ⟨1, one_pos, le_rfl, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨Kp, hKp0, hKp⟩ := rdn_term_poly_exp_sum (a := cI * δ / 2) (by positivity) J
  set Eb := Real.exp (2 * δ * rdCA d)
  set KI := Real.sqrt (2 * CI)
  set KJ := Real.exp (max 1 (lamc d) * rdn_term_CA d * KI * 3 ^ (J + 1) * 2)
  set K1 := Real.exp (max 1 (lamc d) * rdn_term_CA d * 1 * 3 ^ (0 + 1) * 2)
  set K2 := Real.exp (max 1 (lamc d) * rdn_term_CA d * C₀ * 3 ^ (2 + 1) * 2)
  set Ca := Eb * 2 ^ J * ((d : ℝ) * KJ ^ 2 * KI * Kp)
  set Cb := Eb ^ p * (16 * (1 + (d : ℝ) * K1 ^ 2) * ((d : ℝ) * C₀ ^ 2 * K2 ^ 2))
  set C1 := max Ca Cb
  have hCa0 : 0 ≤ Ca := by positivity
  have hC1 : 0 ≤ C1 := le_trans hCa0 (le_max_left _ _)
  obtain ⟨C', hC', hdy⟩ := H_dyadic_cs (J := (J : ℝ)) (D₀ := 4) (p := p) (C := C1)
    (by linarith) hp2 hJ hC1
  refine ⟨2 * C', by positivity, ?_⟩
  intro V _ _ P t u hu T b hT hbT v hv hvT U hU
  refine ⟨0, 0, fun j _ => ?_⟩
  have hdeg : ∀ w, P.GS.degree w ≤ d + 1 := fun w => P.GS_degree_le w
  have hb := hT.2
  have hle := rdn_term_restr_le_exH P (SCGreen.barePath P u) hT.1
  have hx : ∀ x ∈ U, rdTerm P.GS T b α δ j v x ^ 2 ≤
      2 * C' * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
        SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x := by
    intro x hxU
    have hxv : x ≠ v := (mem_erase.mp (hU hxU)).1
    have h := rdn_term_inst (G := P.GS) (T := T) (b := b) (α := α) (δ := δ) hd hdeg hb hbT hα0 J hαJ
      hJ2 hδ0 hδ1 hcI hCI (hI V P.GS hdeg) hp1 hp2 hC₀ (hch V P.GS hdeg T) hKp
      (le_max_left Ca Cb) (le_max_right Ca Cb) hC' hdy j hxv
    refine h.trans ?_
    rw [← mul_assoc, mul_comm C' 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact SCGreen.greenLe_mono_graph hle _ v x
  calc ∑ x ∈ U, rdTerm P.GS T b α δ j v x ^ 2
      ≤ ∑ x ∈ U, 2 * C' * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x :=
        sum_le_sum hx
    _ = 2 * C' * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ = _ := by rw [zero_div, add_zero]

/-- **Node `rdn_term`**, with the prover signature of `PlanSigs2.lean` (verbatim); the proof uses
only `H_intW_sq_le`, `H_dyadic_cs`, `H_rdn_chain` (`rdn_term_main`). -/
theorem rdn_term {d : ℕ} (hd : 2 ≤ d)
    (H_covpoint : CovPointStmt d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_firstHolder : FirstHolderStmt d)
    (H_dyadic_cs : DyadicCSStmt)
    (H_rdn_intwpow : RdIntWPowStmt d)
    (H_rdn_chain : RdChainStmt d) : RdTermNode d :=
  rdn_term_main hd H_intW_sq_le H_dyadic_cs H_rdn_chain

/-- The same theorem under the name requested by the prover task. -/
theorem rdn_term_proof {d : ℕ} (hd : 2 ≤ d)
    (H_covpoint : CovPointStmt d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_firstHolder : FirstHolderStmt d)
    (H_dyadic_cs : DyadicCSStmt)
    (H_rdn_intwpow : RdIntWPowStmt d)
    (H_rdn_chain : RdChainStmt d) : RdTermNode d :=
  rdn_term hd H_covpoint H_mrow_sq_le H_mrow_allLen H_intW_sq_le H_firstHolder H_dyadic_cs
    H_rdn_intwpow H_rdn_chain

end NP
end SCClkRows
end CritFPTAS
