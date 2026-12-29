import CritFPTAS.SCTransportBasic
import CritFPTAS.SCTransportStmts

/-!
# SC-TRANSPORT-A node [WK1] `wk_step1`: proof

The statement of `wk_step1_proof` is verbatim the frozen node `SCTransport.wk_step1`
(`SCTransportNodes.lean:285`, file sha256 `bc8fbc2d…`); `wk_step1_stmt` is the same result as the
Prop form `WK1Stmt d` of `SCTransportStmts`. `may_assume` is empty: the proof uses only the proved
[RES] (`resolv_basic_proof`, `holdP0_nonneg`, `holdP0_rowsum` of `SCTransportN_res`) and the
proved export `resolv_mulVec_mono` (`SCTransportBasic`).

Source (`reports/WK-theta.md` §3.1, Step 1, "(42)"): "Put `D_s = {v ∈ A : P_v(N_A ≥ m) > 1/2}`.
Fix any start. At the `(km+1)`-st visit to `A∖D_s` the walk is at some `u ∉ D_s`, and
`P_u(N_A ≥ m) ≤ 1/2`. The strong Markov property gives
`P(N_{A∖D_s} ≥ (k+1)m+1) ≤ ½ P(N_{A∖D_s} ≥ km+1)`. Hence `E N_{A∖D_s} ≤ 2m` and
`R_s 1_{A∖D_s} ≤ 2m` everywhere. With `K = 4m`: every `v ∈ H_s∖D_s` has `R_s 1_{D_s}(v) > 2m`.
Summing over `v` and using the symmetry of `R_s`, `2m|H_s∖D_s| < Σ_{w∈D_s} R_s 1_{H_s∖D_s}(w) ≤
2m|D_s|`. Hence `|H_s| ≤ 2|D_s|`."

## Proof (no path sums are needed)

Write `z = (1+s)⁻¹` and `f^S_j = killTail G d s S j` (`= P(N_S ≥ j)` for the killed walk).
1. *Killed recursions* (from the defining recursion of `mthVisit`, by splitting off `t = 0`):
   `f^S_0 = 0`; off `S`, `f^S_j = z P₀ f^S_j`; on `S`, `f^S_1 = 1` and `f^S_{j+2} = z P₀ f^S_{j+1}`.
2. *Maximum principle* (`wk1_maxPr`): if `φ ≤ z P₀ φ` off `S` and `φ ≤ 0` on `S`, then `φ ≤ 0`.
3. From 1–2: `f ≤ 1`; `f^S_{j+2} ≤ f^S_{j+1}` (monotone in `m`); `B ⊆ A ⇒ f^B_j ≤ f^A_j`
   (monotone in `S`); and the **renewal inequality** in generating-function form: if
   `f^S_{k+1} ≤ c` on `S`, then `f^S_{i+1+k} ≤ c f^S_{i+1}` everywhere (this replaces the strong
   Markov property: `f^S_{i+1+k} − c f^S_{i+1}` is `z P₀`-harmonic off `S` and `≤ 0` on `S` by
   induction on `i`).
4. With `B = A∖D`, `k = m`, `c = 1/2`: `Σ_{j<M} f^B_j ≤ 2m` for every `M`; so `F = Σ_j f^B_j` is
   summable, `F = 1_B + z P₀ F`, i.e. `((1+s)I − P₀)F = (1+s)1_B`, whence
   `(1+s) R_s 1_B = F ≤ 2m` and `R_s 1_B ≤ 2m`.
5. The counting step with the symmetry of `R_s`, exactly as in the source.

All of this is AI work; nothing here is human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

section WK1

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-! ### Elementary facts -/

lemma wk1_z_nonneg {s : ℝ} (hs : 0 < s) : (0 : ℝ) ≤ (1 + s)⁻¹ := inv_nonneg.2 (by linarith)

lemma wk1_z_lt_one {s : ℝ} (hs : 0 < s) : (1 + s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)

lemma wk1_sum_P_le (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) {f : V → ℝ} {c : ℝ}
    (hf : ∀ y, f y ≤ c) : ∑ y, SCGen.holdP0 G d x y * f y ≤ c := by
  calc ∑ y, SCGen.holdP0 G d x y * f y ≤ ∑ y, SCGen.holdP0 G d x y * c :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (holdP0_nonneg G hdeg x y)
    _ = c := by rw [← Finset.sum_mul, holdP0_rowsum G x, one_mul]

lemma wk1_sum_P_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) {f : V → ℝ}
    (hf : ∀ y, 0 ≤ f y) : 0 ≤ ∑ y, SCGen.holdP0 G d x y * f y :=
  Finset.sum_nonneg fun y _ => mul_nonneg (holdP0_nonneg G hdeg x y) (hf y)

lemma wk1_sum_P_sub (x : V) (f g : V → ℝ) (c : ℝ) :
    ∑ y, SCGen.holdP0 G d x y * (f y - c * g y) =
      ∑ y, SCGen.holdP0 G d x y * f y - c * ∑ y, SCGen.holdP0 G d x y * g y := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma wk1_sum_P_subc (x : V) (f : V → ℝ) (c : ℝ) :
    ∑ y, SCGen.holdP0 G d x y * (f y - c) = ∑ y, SCGen.holdP0 G d x y * f y - c := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, holdP0_rowsum G x, one_mul]

lemma wk1_step_nonpos (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (x : V)
    (f g : V → ℝ) (c : ℝ) (h : ∀ y, f y ≤ c * g y) :
    (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d x y * (f y - c * g y) ≤ 0 := by
  have h1 : ∑ y, SCGen.holdP0 G d x y * (f y - c * g y) ≤ 0 :=
    Finset.sum_nonpos fun y _ =>
      mul_nonpos_of_nonneg_of_nonpos (holdP0_nonneg G hdeg x y) (by linarith [h y])
  exact mul_nonpos_of_nonneg_of_nonpos (wk1_z_nonneg hs) h1

/-- `(M *ᵥ 1_Y)(v) = Σ_{w ∈ Y} M(v,w)`. -/
lemma wk1_mulVec_ind (M : Matrix V V ℝ) (Y : Finset V) (v : V) :
    (M *ᵥ ind Y) v = ∑ w ∈ Y, M v w := by
  simp only [Matrix.mulVec, dotProduct, ind, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-! ### The visit probabilities `mthVisit` -/

lemma wk1_mv_zero (S : Finset V) (m : ℕ) (v : V) :
    mthVisit G d S m 0 v = if v ∈ S ∧ m = 1 then 1 else 0 := rfl

lemma wk1_mv_succ (S : Finset V) (m t : ℕ) (v : V) :
    mthVisit G d S m (t + 1) v =
      if v ∈ S then (if 2 ≤ m then ∑ y, SCGen.holdP0 G d v y * mthVisit G d S (m - 1) t y else 0)
      else ∑ y, SCGen.holdP0 G d v y * mthVisit G d S m t y := rfl

lemma wk1_mthVisit_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) (t : ℕ) :
    ∀ (m : ℕ) (v : V), 0 ≤ mthVisit G d S m t v := by
  induction t with
  | zero => intro m v; rw [wk1_mv_zero]; split_ifs <;> norm_num
  | succ t ih =>
    intro m v
    rw [wk1_mv_succ]
    split_ifs
    · exact wk1_sum_P_nonneg G hdeg v (ih _)
    · exact le_rfl
    · exact wk1_sum_P_nonneg G hdeg v (ih _)

lemma wk1_mthVisit_le_one (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) (t : ℕ) :
    ∀ (m : ℕ) (v : V), mthVisit G d S m t v ≤ 1 := by
  induction t with
  | zero => intro m v; rw [wk1_mv_zero]; split_ifs <;> norm_num
  | succ t ih =>
    intro m v
    rw [wk1_mv_succ]
    split_ifs
    · exact wk1_sum_P_le G hdeg v (ih _)
    · norm_num
    · exact wk1_sum_P_le G hdeg v (ih _)

lemma wk1_mthVisit_zero (S : Finset V) (t : ℕ) : ∀ v, mthVisit G d S 0 t v = 0 := by
  induction t with
  | zero => intro v; rw [wk1_mv_zero, if_neg (show ¬ (v ∈ S ∧ (0 : ℕ) = 1) from fun h => by
      have := h.2; omega)]
  | succ t ih =>
    intro v
    rw [wk1_mv_succ]
    split_ifs with h1 h2
    · exact absurd h2 (by norm_num)
    · rfl
    · simp [ih]

lemma wk1_summable (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (m : ℕ) (v : V) : Summable (fun t : ℕ => ((1 + s)⁻¹) ^ t * mthVisit G d S m t v) := by
  have hz0 := wk1_z_nonneg hs
  exact Summable.of_nonneg_of_le
    (fun t => mul_nonneg (pow_nonneg hz0 t) (wk1_mthVisit_nonneg G hdeg S t m v))
    (fun t => mul_le_of_le_one_right (pow_nonneg hz0 t) (wk1_mthVisit_le_one G hdeg S t m v))
    (summable_geometric_of_lt_one hz0 (wk1_z_lt_one hs))

/-! ### The killed recursions -/

lemma wk1_killTail_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s)
    (S : Finset V) (m : ℕ) (v : V) : 0 ≤ killTail G d s S m v :=
  tsum_nonneg fun t =>
    mul_nonneg (pow_nonneg (wk1_z_nonneg hs) t) (wk1_mthVisit_nonneg G hdeg S t m v)

lemma wk1_killTail_zero (s : ℝ) (S : Finset V) (v : V) : killTail G d s S 0 v = 0 := by
  unfold killTail
  simp only [wk1_mthVisit_zero, mul_zero, tsum_zero]

lemma wk1_tsum_shift {s : ℝ} (x : V) (g : ℕ → V → ℝ)
    (hg : ∀ y, Summable (fun t => ((1 + s)⁻¹) ^ t * g t y)) :
    ∑' t : ℕ, ((1 + s)⁻¹) ^ (t + 1) * ∑ y, SCGen.holdP0 G d x y * g t y =
      (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d x y * ∑' t : ℕ, ((1 + s)⁻¹) ^ t * g t y := by
  have e : ∀ t : ℕ, ((1 + s)⁻¹) ^ (t + 1) * ∑ y, SCGen.holdP0 G d x y * g t y =
      ∑ y, ((1 + s)⁻¹ * SCGen.holdP0 G d x y) * (((1 + s)⁻¹) ^ t * g t y) := by
    intro t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [tsum_congr e,
    Summable.tsum_finsetSum (fun y _ => (hg y).mul_left ((1 + s)⁻¹ * SCGen.holdP0 G d x y)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [tsum_mul_left]; ring

lemma wk1_killTail_eq (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (m : ℕ) (v : V) (c : ℝ) (g : ℕ → V → ℝ) (h0 : mthVisit G d S m 0 v = c)
    (h1 : ∀ t, mthVisit G d S m (t + 1) v = ∑ y, SCGen.holdP0 G d v y * g t y)
    (hg : ∀ y, Summable (fun t => ((1 + s)⁻¹) ^ t * g t y)) :
    killTail G d s S m v =
      c + (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d v y * ∑' t : ℕ, ((1 + s)⁻¹) ^ t * g t y := by
  unfold killTail
  rw [(wk1_summable G hdeg hs S m v).tsum_eq_zero_add]
  simp only [pow_zero, one_mul]
  rw [h0, ← wk1_tsum_shift G v g hg]
  congr 1
  exact tsum_congr fun t => by rw [h1 t]

/-- Off `S`: `f^S_j = z P₀ f^S_j`. -/
lemma wk1_kill_off (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (m : ℕ) {v : V} (hv : v ∉ S) :
    killTail G d s S m v = (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d v y * killTail G d s S m y := by
  rw [wk1_killTail_eq G hdeg hs S m v 0 (fun t y => mthVisit G d S m t y) ?_ ?_ ?_, zero_add]
  · rfl
  · rw [wk1_mv_zero, if_neg (show ¬ (v ∈ S ∧ m = 1) from fun h => hv h.1)]
  · intro t; rw [wk1_mv_succ, if_neg hv]
  · exact fun y => wk1_summable G hdeg hs S m y

/-- On `S`: `f^S_1 = 1`. -/
lemma wk1_kill_one (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    {v : V} (hv : v ∈ S) : killTail G d s S 1 v = 1 := by
  rw [wk1_killTail_eq G hdeg hs S 1 v 1 (fun _ _ => 0) ?_ ?_ ?_]
  · simp
  · rw [wk1_mv_zero, if_pos (show v ∈ S ∧ (1 : ℕ) = 1 from ⟨hv, rfl⟩)]
  · intro t
    rw [wk1_mv_succ, if_pos hv, if_neg (show ¬ (2 ≤ 1) by norm_num)]
    simp
  · intro y; simp

/-- On `S`: `f^S_{j+2} = z P₀ f^S_{j+1}`. -/
lemma wk1_kill_succ_succ (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (j : ℕ) {v : V} (hv : v ∈ S) :
    killTail G d s S (j + 1 + 1) v =
      (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d v y * killTail G d s S (j + 1) y := by
  rw [wk1_killTail_eq G hdeg hs S (j + 1 + 1) v 0 (fun t y => mthVisit G d S (j + 1) t y)
    ?_ ?_ ?_, zero_add]
  · rfl
  · rw [wk1_mv_zero, if_neg (show ¬ (v ∈ S ∧ j + 1 + 1 = 1) from fun h => by
      have := h.2; omega)]
  · intro t
    rw [wk1_mv_succ, if_pos hv, if_pos (show 2 ≤ j + 1 + 1 by omega),
      show j + 1 + 1 - 1 = j + 1 by omega]
  · exact fun y => wk1_summable G hdeg hs S (j + 1) y

/-- Off `S`, `f^S_j − c f^S_{j'}` is `z P₀`-harmonic. -/
lemma wk1_off_comb (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (j j' : ℕ) (c : ℝ) {x : V} (hx : x ∉ S) :
    killTail G d s S j x - c * killTail G d s S j' x =
      (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d x y *
        (killTail G d s S j y - c * killTail G d s S j' y) := by
  rw [wk1_sum_P_sub G x, wk1_kill_off G hdeg hs S j hx, wk1_kill_off G hdeg hs S j' hx]
  ring

/-- On `S ∩ S'`: `f^S_{j+2} − c f^{S'}_{j'+2} = z P₀ (f^S_{j+1} − c f^{S'}_{j'+1})`. -/
lemma wk1_on_comb (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S S' : Finset V)
    (j j' : ℕ) (c : ℝ) {x : V} (hx : x ∈ S) (hx' : x ∈ S') :
    killTail G d s S (j + 1 + 1) x - c * killTail G d s S' (j' + 1 + 1) x =
      (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d x y *
        (killTail G d s S (j + 1) y - c * killTail G d s S' (j' + 1) y) := by
  rw [wk1_sum_P_sub G x, wk1_kill_succ_succ G hdeg hs S j hx,
    wk1_kill_succ_succ G hdeg hs S' j' hx']
  ring

/-! ### The maximum principle for the killed walk -/

/-- If `φ ≤ z P₀ φ` off `S` (`0 ≤ z < 1`) and `φ ≤ 0` on `S`, then `φ ≤ 0`. -/
lemma wk1_maxPr (hdeg : ∀ v, G.degree v ≤ d + 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (S : Finset V) (φ : V → ℝ)
    (hoff : ∀ x, x ∉ S → φ x ≤ z * ∑ y, SCGen.holdP0 G d x y * φ y)
    (hon : ∀ x ∈ S, φ x ≤ 0) (x : V) : φ x ≤ 0 := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image univ φ ⟨x, mem_univ x⟩
  refine (hx0 x (mem_univ x)).trans ?_
  by_cases hxS : x0 ∈ S
  · exact hon x0 hxS
  · by_contra hpos
    push Not at hpos
    have h2 : ∑ y, SCGen.holdP0 G d x0 y * φ y ≤ φ x0 :=
      wk1_sum_P_le G hdeg x0 (fun y => hx0 y (mem_univ y))
    have h3 := mul_le_mul_of_nonneg_left h2 hz0
    have h1 := hoff x0 hxS
    nlinarith [mul_pos (sub_pos.2 hz1) hpos]

/-- The comparison form: `f − c g` subharmonic off `S`, nonpositive on `S` ⇒ `f ≤ c g`. -/
lemma wk1_cmp (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (f g : V → ℝ) (c : ℝ)
    (hoff : ∀ x, x ∉ S → f x - c * g x ≤
      (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d x y * (f y - c * g y))
    (hon : ∀ x ∈ S, f x - c * g x ≤ 0) (x : V) : f x ≤ c * g x := by
  have h : f x - c * g x ≤ 0 :=
    wk1_maxPr G hdeg (wk1_z_nonneg hs) (wk1_z_lt_one hs) S (fun x => f x - c * g x) hoff hon x
  linarith

/-! ### Consequences: bounds, monotonicity, renewal -/

lemma wk1_kill_le_one (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (j : ℕ) : ∀ x, killTail G d s S j x ≤ 1 := by
  have hz0 := wk1_z_nonneg hs
  have hz1 := wk1_z_lt_one hs
  induction j with
  | zero => intro x; rw [wk1_killTail_zero]; norm_num
  | succ k ih =>
    have hoff : ∀ x, x ∉ S → killTail G d s S (k + 1) x - 1 ≤
        (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d x y * (killTail G d s S (k + 1) y - 1) := by
      intro x hx
      rw [wk1_sum_P_subc G x, wk1_kill_off G hdeg hs S (k + 1) hx]
      nlinarith
    have hon : ∀ x ∈ S, killTail G d s S (k + 1) x - 1 ≤ 0 := by
      intro x hx
      rcases k with _ | k
      · rw [zero_add, wk1_kill_one G hdeg hs S hx]; norm_num
      · rw [wk1_kill_succ_succ G hdeg hs S k hx]
        have h1 := wk1_sum_P_le G hdeg x ih
        have h2 := mul_le_mul_of_nonneg_left h1 hz0
        linarith
    intro x
    have h : killTail G d s S (k + 1) x - 1 ≤ 0 :=
      wk1_maxPr G hdeg hz0 hz1 S (fun x => killTail G d s S (k + 1) x - 1) hoff hon x
    linarith

/-- Monotone in `m`: `f^S_{k+2} ≤ f^S_{k+1}`. -/
lemma wk1_kill_antitone (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (k : ℕ) : ∀ x, killTail G d s S (k + 1 + 1) x ≤ killTail G d s S (k + 1) x := by
  have hz0 := wk1_z_nonneg hs
  induction k with
  | zero =>
    have hon : ∀ x ∈ S,
        killTail G d s S (0 + 1 + 1) x - 1 * killTail G d s S (0 + 1) x ≤ 0 := by
      intro x hx
      rw [wk1_kill_succ_succ G hdeg hs S 0 hx, zero_add, wk1_kill_one G hdeg hs S hx]
      have h1 := wk1_sum_P_le G hdeg x (fun y => wk1_kill_le_one G hdeg hs S 1 y)
      have h2 := mul_le_mul_of_nonneg_left h1 hz0
      linarith [wk1_z_lt_one hs]
    intro x
    have := wk1_cmp G hdeg hs S (killTail G d s S (0 + 1 + 1)) (killTail G d s S (0 + 1)) 1
      (fun x hx => (wk1_off_comb G hdeg hs S _ _ 1 hx).le) hon x
    linarith
  | succ k ih =>
    have hon : ∀ x ∈ S,
        killTail G d s S (k + 1 + 1 + 1) x - 1 * killTail G d s S (k + 1 + 1) x ≤ 0 := by
      intro x hx
      rw [wk1_on_comb G hdeg hs S S (k + 1) k 1 hx hx]
      exact wk1_step_nonpos G hdeg hs x _ _ 1 (fun y => by linarith [ih y])
    intro x
    have := wk1_cmp G hdeg hs S (killTail G d s S (k + 1 + 1 + 1))
      (killTail G d s S (k + 1 + 1)) 1 (fun x hx => (wk1_off_comb G hdeg hs S _ _ 1 hx).le) hon x
    linarith

/-- `f^A_{j+1}` is `z P₀`-superharmonic everywhere. -/
lemma wk1_kill_super (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (A : Finset V)
    (j : ℕ) (x : V) :
    (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d x y * killTail G d s A (j + 1) y ≤
      killTail G d s A (j + 1) x := by
  have hz0 := wk1_z_nonneg hs
  by_cases hxA : x ∈ A
  · rcases j with _ | j
    · rw [zero_add, wk1_kill_one G hdeg hs A hxA]
      have h1 := wk1_sum_P_le G hdeg x (fun y => wk1_kill_le_one G hdeg hs A 1 y)
      have h2 := mul_le_mul_of_nonneg_left h1 hz0
      linarith [wk1_z_lt_one hs]
    · rw [wk1_kill_succ_succ G hdeg hs A j hxA]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hz0
      exact mul_le_mul_of_nonneg_left (wk1_kill_antitone G hdeg hs A j y)
        (holdP0_nonneg G hdeg x y)
  · exact (wk1_kill_off G hdeg hs A (j + 1) hxA).ge

/-- Monotone in `S`: `B ⊆ A ⇒ f^B_j ≤ f^A_j`. -/
lemma wk1_kill_mono_set (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s)
    {B A : Finset V} (hBA : B ⊆ A) (j : ℕ) :
    ∀ x, killTail G d s B j x ≤ killTail G d s A j x := by
  induction j with
  | zero => intro x; rw [wk1_killTail_zero, wk1_killTail_zero]
  | succ k ih =>
    have hoff : ∀ x, x ∉ B → killTail G d s B (k + 1) x - 1 * killTail G d s A (k + 1) x ≤
        (1 + s)⁻¹ * ∑ y, SCGen.holdP0 G d x y *
          (killTail G d s B (k + 1) y - 1 * killTail G d s A (k + 1) y) := by
      intro x hx
      rw [wk1_sum_P_sub G x, wk1_kill_off G hdeg hs B (k + 1) hx]
      have := wk1_kill_super G hdeg hs A k x
      nlinarith
    have hon : ∀ x ∈ B, killTail G d s B (k + 1) x - 1 * killTail G d s A (k + 1) x ≤ 0 := by
      intro x hx
      rcases k with _ | k
      · rw [zero_add, wk1_kill_one G hdeg hs B hx, wk1_kill_one G hdeg hs A (hBA hx)]
        norm_num
      · rw [wk1_on_comb G hdeg hs B A k k 1 hx (hBA hx)]
        exact wk1_step_nonpos G hdeg hs x _ _ 1 (fun y => by linarith [ih y])
    intro x
    have := wk1_cmp G hdeg hs B (killTail G d s B (k + 1)) (killTail G d s A (k + 1)) 1
      hoff hon x
    linarith

/-- **Renewal inequality** (W-K Step 1, strong Markov at the `(i+1)`-st visit): if
`P_u(N_S ≥ k+1) ≤ c` for all `u ∈ S`, then `P_x(N_S ≥ i+1+k) ≤ c · P_x(N_S ≥ i+1)`. -/
lemma wk1_renewal (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) (S : Finset V)
    (k : ℕ) {c : ℝ} (h : ∀ u ∈ S, killTail G d s S (k + 1) u ≤ c) (i : ℕ) :
    ∀ x, killTail G d s S (i + 1 + k) x ≤ c * killTail G d s S (i + 1) x := by
  induction i with
  | zero =>
    have hon : ∀ x ∈ S, killTail G d s S (0 + 1 + k) x - c * killTail G d s S (0 + 1) x ≤ 0 := by
      intro x hx
      rw [show 0 + 1 + k = k + 1 by omega, zero_add, wk1_kill_one G hdeg hs S hx]
      linarith [h x hx]
    exact wk1_cmp G hdeg hs S (killTail G d s S (0 + 1 + k)) (killTail G d s S (0 + 1)) c
      (fun x hx => (wk1_off_comb G hdeg hs S _ _ c hx).le) hon
  | succ i ih =>
    have hon : ∀ x ∈ S,
        killTail G d s S (i + 1 + 1 + k) x - c * killTail G d s S (i + 1 + 1) x ≤ 0 := by
      intro x hx
      rw [show i + 1 + 1 + k = i + k + 1 + 1 by omega, wk1_on_comb G hdeg hs S S (i + k) i c hx hx,
        show i + k + 1 = i + 1 + k by omega]
      exact wk1_step_nonpos G hdeg hs x _ _ c ih
    exact wk1_cmp G hdeg hs S (killTail G d s S (i + 1 + 1 + k)) (killTail G d s S (i + 1 + 1)) c
      (fun x hx => (wk1_off_comb G hdeg hs S _ _ c hx).le) hon

/-! ### From the renewal inequality to `R_s 1_B ≤ 2m` -/

/-- A nonnegative sequence with `a₀ = 0`, `a ≤ 1` and `a_{i+1+m} ≤ a_{i+1}/2` has all partial
sums at most `2m`. -/
lemma wk1_seq_sum (a : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) (ha0 : a 0 = 0) (hle : ∀ j, a j ≤ 1)
    (hren : ∀ i, a (i + 1 + m) ≤ 1 / 2 * a (i + 1)) :
    ∀ M, ∑ j ∈ range M, a j ≤ 2 * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    by_cases hM : M ≤ m + 1
    · calc ∑ j ∈ range M, a j ≤ ∑ j ∈ range M, (1 : ℝ) := Finset.sum_le_sum fun j _ => hle j
        _ = M := by simp
        _ ≤ 2 * m := by
          have : (M : ℝ) ≤ m + 1 := by exact_mod_cast hM
          linarith
    · obtain ⟨n, rfl⟩ : ∃ n, M = (m + 1) + n := ⟨M - (m + 1), by omega⟩
      rw [Finset.sum_range_add]
      have h1 : ∑ j ∈ range (m + 1), a j ≤ m := by
        rw [Finset.sum_range_succ', ha0, add_zero]
        calc ∑ j ∈ range m, a (j + 1) ≤ ∑ j ∈ range m, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => hle _
          _ = m := by simp
      have h2 : ∑ x ∈ range n, a (m + 1 + x) ≤ 1 / 2 * ∑ x ∈ range (n + 1), a x := by
        rw [Finset.sum_range_succ', ha0, add_zero, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [show m + 1 + x = x + 1 + m by omega]
        exact hren x
      have h3 := ih (n + 1) (by omega)
      linarith

/-- If all partial sums `Σ_{j<M} f^S_j(x)` are at most `L`, then `R_s 1_S ≤ L` everywhere
(`(1+s) R_s 1_S = Σ_j f^S_j = E N_S`). -/
lemma wk1_resolv_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s)
    (S : Finset V) {L : ℝ} (hpart : ∀ x M, ∑ j ∈ range M, killTail G d s S j x ≤ L) (x : V) :
    (resolv G d s *ᵥ ind S) x ≤ L := by
  obtain ⟨-, hR0, -, -, -, -, hRinv⟩ := resolv_basic_proof hd G hdeg hs
  have hsum : ∀ y, Summable (fun j => killTail G d s S j y) := fun y =>
    summable_of_sum_range_le (fun j => wk1_killTail_nonneg G hdeg hs S j y) (hpart y)
  have hsum1 : ∀ y, Summable (fun j => killTail G d s S (j + 1) y) := fun y =>
    (summable_nat_add_iff 1).2 (hsum y)
  set F : V → ℝ := fun y => ∑' j, killTail G d s S j y with hF
  have hFle : ∀ y, F y ≤ L := fun y =>
    Real.tsum_le_of_sum_range_le (fun j => wk1_killTail_nonneg G hdeg hs S j y) (hpart y)
  have hshift : ∀ y, F y = ∑' j, killTail G d s S (j + 1) y := by
    intro y
    simp only [hF]
    rw [(hsum y).tsum_eq_zero_add, wk1_killTail_zero, zero_add]
  have hswap : ∀ (y : V) (g : ℕ → V → ℝ), (∀ w, Summable (fun j => g j w)) →
      ∑' j, (1 + s)⁻¹ * ∑ w, SCGen.holdP0 G d y w * g j w =
        (1 + s)⁻¹ * ∑ w, SCGen.holdP0 G d y w * ∑' j, g j w := by
    intro y g hg
    rw [tsum_mul_left,
      Summable.tsum_finsetSum (fun w _ => (hg w).mul_left (SCGen.holdP0 G d y w))]
    congr 1
    exact Finset.sum_congr rfl fun w _ => tsum_mul_left
  have hFeq : ∀ y, F y = ind S y + (1 + s)⁻¹ * ∑ w, SCGen.holdP0 G d y w * F w := by
    intro y
    by_cases hy : y ∈ S
    · rw [hshift y, (hsum1 y).tsum_eq_zero_add]
      simp only [zero_add]
      rw [wk1_kill_one G hdeg hs S hy,
        tsum_congr (fun j => wk1_kill_succ_succ G hdeg hs S j hy),
        hswap y (fun j w => killTail G d s S (j + 1) w) hsum1]
      have hi : ind S y = 1 := by unfold ind; rw [if_pos hy]
      rw [hi]
      congr 2
      exact Finset.sum_congr rfl fun w _ => by rw [hshift w]
    · have hi : ind S y = 0 := by unfold ind; rw [if_neg hy]
      rw [hi, zero_add]
      simp only [hF]
      rw [tsum_congr (fun j => wk1_kill_off G hdeg hs S j hy),
        hswap y (fun j w => killTail G d s S j w) hsum]
  have hvec : ((1 + s) • (1 : Matrix V V ℝ) - SCGen.holdP0 G d) *ᵥ F = (1 + s) • ind S := by
    ext y
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    have h := hFeq y
    have hz : (1 + s) * (1 + s)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    simp only [Matrix.mulVec, dotProduct]
    rw [h]
    linear_combination (∑ w, SCGen.holdP0 G d y w * F w) * hz
  have hFR : F = (1 + s) • (resolv G d s *ᵥ ind S) := by
    have h := congrArg (fun v => resolv G d s *ᵥ v) hvec
    rw [Matrix.mulVec_mulVec, hRinv, Matrix.one_mulVec, Matrix.mulVec_smul] at h
    exact h
  have hx := congrFun hFR x
  rw [Pi.smul_apply, smul_eq_mul] at hx
  have hR0x : 0 ≤ (resolv G d s *ᵥ ind S) x := by
    rw [wk1_mulVec_ind]
    exact Finset.sum_nonneg fun w _ => hR0 x w
  have := hFle x
  nlinarith

/-- Symmetry of `R_s`: `Σ_{v∈X} R_s 1_Y(v) = Σ_{w∈Y} R_s 1_X(w)`. -/
lemma wk1_sym (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s)
    (X Y : Finset V) :
    ∑ v ∈ X, (resolv G d s *ᵥ ind Y) v = ∑ w ∈ Y, (resolv G d s *ᵥ ind X) w := by
  obtain ⟨-, -, -, hRs, -⟩ := resolv_basic_proof hd G hdeg hs
  simp_rw [wk1_mulVec_ind]
  calc ∑ v ∈ X, ∑ w ∈ Y, resolv G d s v w = ∑ w ∈ Y, ∑ v ∈ X, resolv G d s v w :=
        Finset.sum_comm
    _ = ∑ w ∈ Y, ∑ v ∈ X, resolv G d s w v :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => hRs v w

end WK1

/-- **[WK1]** (proof of the frozen node `wk_step1`; statement verbatim). W-K §3.1 Step 1:
"Hence `|H_s| ≤ 2|D_s|`." -/
theorem wk_step1_proof {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (m : ℕ)
    (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (A : Finset V) :
    ((Hset G d (4 * m) s A).card : ℝ) ≤
      2 * ((A.filter (fun v => 1 / 2 < killTail G d s A m v)).card : ℝ) := by
  set D := A.filter (fun v => 1 / 2 < killTail G d s A m v) with hD
  set H := Hset G d (4 * m) s A with hH
  have hDA : D ⊆ A := Finset.filter_subset _ _
  have hBA : A \ D ⊆ A := Finset.sdiff_subset
  have hHA : H ⊆ A := Finset.filter_subset _ _
  -- (i) for `u ∈ B`: `P_u(N_B ≥ m+1) ≤ P_u(N_B ≥ m) ≤ P_u(N_A ≥ m) ≤ 1/2`
  have hBu : ∀ u ∈ A \ D, killTail G d s (A \ D) (m + 1) u ≤ 1 / 2 := by
    intro u hu
    obtain ⟨huA, huD⟩ := Finset.mem_sdiff.1 hu
    have h1 : killTail G d s A m u ≤ 1 / 2 := by
      by_contra h
      push Not at h
      exact huD (Finset.mem_filter.2 ⟨huA, h⟩)
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hm'] at h1 ⊢
    calc killTail G d s (A \ D) (m' + 1 + 1) u ≤ killTail G d s (A \ D) (m' + 1) u :=
          wk1_kill_antitone G hdeg hs (A \ D) m' u
      _ ≤ killTail G d s A (m' + 1) u := wk1_kill_mono_set G hdeg hs hBA _ u
      _ ≤ 1 / 2 := h1
  -- (ii) the renewal inequality and (iii) the partial sums
  have hpart : ∀ x M, ∑ j ∈ range M, killTail G d s (A \ D) j x ≤ 2 * m := fun x =>
    wk1_seq_sum (fun j => killTail G d s (A \ D) j x) m hm (wk1_killTail_zero G s (A \ D) x)
      (fun j => wk1_kill_le_one G hdeg hs (A \ D) j x)
      (fun i => wk1_renewal G hdeg hs (A \ D) m hBu i x)
  -- (iv) `R_s 1_B ≤ 2m` everywhere
  have hRB : ∀ x, (resolv G d s *ᵥ ind (A \ D)) x ≤ 2 * m :=
    wk1_resolv_le G hd hdeg hs (A \ D) hpart
  -- (v) every `v ∈ H ∖ D` has `R_s 1_D(v) > 2m`
  have hHD : ∀ v ∈ H \ D, (2 * m : ℝ) < (resolv G d s *ᵥ ind D) v := by
    intro v hv
    obtain ⟨hvH, -⟩ := Finset.mem_sdiff.1 hv
    have hvH' : (4 * m : ℝ) < (resolv G d s *ᵥ ind A) v := by
      rw [hH] at hvH
      unfold Hset at hvH
      exact (Finset.mem_filter.1 hvH).2
    have hsplit : (resolv G d s *ᵥ ind A) v =
        (resolv G d s *ᵥ ind (A \ D)) v + (resolv G d s *ᵥ ind D) v := by
      rw [wk1_mulVec_ind, wk1_mulVec_ind, wk1_mulVec_ind, Finset.sum_sdiff hDA]
    have := hRB v
    linarith
  -- (vi) the double count with the symmetry of `R_s`
  have hHDB : H \ D ⊆ A \ D := Finset.sdiff_subset_sdiff hHA (Finset.Subset.refl D)
  have hcount : (2 * m : ℝ) * (H \ D).card ≤ 2 * m * D.card := by
    calc (2 * m : ℝ) * (H \ D).card = ∑ v ∈ H \ D, (2 * m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ H \ D, (resolv G d s *ᵥ ind D) v :=
          Finset.sum_le_sum fun v hv => (hHD v hv).le
      _ = ∑ w ∈ D, (resolv G d s *ᵥ ind (H \ D)) w := wk1_sym G hd hdeg hs (H \ D) D
      _ ≤ ∑ w ∈ D, (resolv G d s *ᵥ ind (A \ D)) w :=
          Finset.sum_le_sum fun w _ => resolv_mulVec_mono hd G hdeg hs hHDB w
      _ ≤ ∑ w ∈ D, (2 * m : ℝ) := Finset.sum_le_sum fun w _ => hRB w
      _ = 2 * m * D.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hm0 : (0 : ℝ) < 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcard : ((H \ D).card : ℝ) ≤ D.card := le_of_mul_le_mul_left hcount hm0
  have hHc : (H.card : ℝ) ≤ (H \ D).card + D.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  linarith

/-- [WK1] in the Prop form of `SCTransportStmts` (`WK1Stmt d`). -/
theorem wk_step1_stmt.{u} {d : ℕ} (hd : 2 ≤ d) : WK1Stmt.{u} d := by
  intro V _ _ G _ hdeg m hm s hs A
  exact wk_step1_proof hd G hdeg m hm hs A

end SCTransport
end CritFPTAS
