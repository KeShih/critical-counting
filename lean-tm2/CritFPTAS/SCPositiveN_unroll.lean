import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveN_ext_sup
import CritFPTAS.WalksModel
import CritFPTAS.SCAngTree

/-!
# SC-POSITIVE node `[UNROLL]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §13–§14 (and §16, round-1 prover
result). Proves

`unroll_proof {d : ℕ} (hd : 2 ≤ d) : PosUnrollStmt d`

(the frozen statement `PosUnrollStmt` of `SCPositiveSplit.lean:175`, sha256 `0c0e53a5…eeee`; no
`may_assume`), with the constant `C = treeC (q/(q−1)) · (C₄+2)²`, `treeC p = 8/(1 − √(4·2^{−p}))²`.

Source (positive.md §2, cycle estimate): "At a live head choose dual weights `w_i≥0` attaining the
normalized `q`-norm, zero on failed slots, `d^{-1}Σw_i^{p'}≤1`. With `B=C(b+τf)` and sufficiently
large `C`, the local value satisfies `u≤e^{−τ_v}(B(v)+d^{-1}Σ_iw_iu_i)`. This uses `u≤f(v)` to pay
the additional discount. Under the nominal walk the products `W_j` of these weights up to arrival
have `p'`-th powers that are nonnegative supermartingales starting at one. Hence `E max W_j² ≤ C`.
Iterate and use Cauchy–Schwarz to get `u_a² ≤ C E(Σ_{j live} B(X_j)e^{−Σ_{l=0}^jτ_{X_l}})²`."

## Proof

**Part A (abstract tree with fuel; `X` nodes, children `C x`, `step x z`, weight `κ` per child).**
`tS F n x = F x + κ Σ_z tS F (n−1) (step x z)` (tree sums), `tL` (path products `c·W` of edge
weights `w`), `tLM` (running maximum of `c·W`), `tXI y` (nodes where the running maximum reached
`y`). With `κ|C x| ≤ 1`, `κ Σ_z w^b ≤ 1` (`b > 2`), `a ≥ 0`, `g ≥ a` super-additive along the tree
(`g(step x z) ≥ g x + a(step x z)`):
* `tree_sq`: `P² + 2(g−a)P ≤ 2Q`, `P = tS a`, `Q = tS (a·g)` (the expectation form of
  `(Σ_jY_j)² ≤ 2Σ_{j≤j'}Y_jY_{j'}`);
* `cross`: if `M < y` then `tXI y n c M x ² ≤ 2 (c/y)^b Q` (first crossing + Cauchy–Schwarz over the
  children with the row condition: the supermartingale `W^b`);
* `layer_tree`: `tLM ≤ 2 Σ_{j<J} 2^j tXI (2^j)` (dyadic layer cake, `SCAng.layer_cake`);
* `tree_main`: `tL n 1 x ² ≤ treeC b · Q` (`tL ≤ tLM`, then `Σ_j 2^j 2^{−jb/2}` is geometric).

**Part B (Hölder duality).** `holder_eq`: `N = κΣ w_z u_z` for `N = (κΣu^q)^{1/q}`,
`w_z = (u_z/N)^{q−1}` (`0` if `N = 0`); `holder_row`: `κ Σ w_z^{q/(q−1)} ≤ 1`.

**Part C (the extension tree of the dart `x → v`).** Nodes are the paths `h` from `v`, newest vertex
first, with `h ++ [x]` simple (`IsNode`); the `extUN` history is `h ++ [x]`; the children are the
neighbours of the head outside the history (`ch`, at most `d`: `card_ch`). `loc_step`: `cubInv c Y ≤
Y`, Hölder, `u ≤ f(head)` (`extUN_anti_hist`, `extUN_mono_fuel`, `extDart_le_fPos`) and
`e^τ ≤ 1 + (e−1)τ` (convexity) give `e^{τ_y}u ≤ B'(y) + d^{-1}Σ_z w_z u_z`, `B' = (C₄+2)(b+τf)`;
`unroll_le`: the discounted node value is at most `tL` with node terms `aN h = e^{−Σ_{z∈h}τ_z}B'(head)`.
`tS_le_RF`/`decomp`: the tree sum of `aN·gN` (`gN h = Σ_{z∈h}B'(z)`) is at most the sum over the live
prefixes from `v` avoiding `x` (`Walks.liveSet`); `live_sum`: these are the reversed supports of the
simple paths from `v`; `RF_eq_unroll`: the root sum is `(C₄+2)² · unrollSum`.

## Reuse (exact names)
`CritFPTAS.SCPositive.cubInv_le`, `extUN_anti_hist`, `extUN_mono_fuel` (`SCPositiveN_ext_sup`);
`extUN_nonneg`, `extDart_le_fPos`, `b_le_fPos` (`SCPositiveBasic`); `CritFPTAS.SCAng.layer_cake`
(`SCAngTree`; the recursion of `cross` follows `SCAng.cross_le`); `CritFPTAS.Walks.liveSet`,
`Walks.mem_liveSet`, `Walks.IsLive` (`WalksModel`; `live_sum` adapts the bijection of
`Walks.sum_path_eq_sum_live` to general summands and all endpoints); Mathlib
`sq_sum_le_card_mul_sum_sq`, `Finset.sum_mul_sq_le_sq_mul_sq`, `Real.le_sqrt_of_sq_le`,
`Real.sqrt_mul`, `Real.one_le_rpow`, `Real.mul_rpow`, `Real.rpow_pow_comm`, `Real.rpow_rpow_inv`,
`Real.rpow_inv_rpow`, `Real.rpow_add'`, `Real.div_rpow`, `Real.rpow_mul`, `convexOn_exp`,
`Real.exp_one_lt_d9`, `geom_sum_eq`, `pow_unbounded_of_one_lt`, `List.suffix_of_suffix_length_le`,
`List.IsSuffix.eq_of_length`, `List.dropLast_append_getLast?`, `List.isChain_reverse`,
`SimpleGraph.Walk.ofSupport`, `SimpleGraph.Walk.support_injective`, `Finset.sum_fiberwise`,
`Finset.sum_bij`, `Finset.sum_biUnion`.

Not reused (checked): `SCAng.maxMoment_le` / `SCAng.cross_le` bound maximal moments over fixed-length
words with substochastic rows, where killed walks lose their maximum (docstring of `maxMoment_le`);
here the tree is substochastic with history-dependent children and the Cauchy–Schwarz pairing with
the pair sum `Q` must happen inside the crossing induction, so `cross` is a new recursive variant.

All helpers live in the namespace `CritFPTAS.SCPositive.Unroll` (node prefix).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive.Unroll

open Finset

/-! ## Part A: an abstract finitely branching tree with fuel -/

section tree

variable {X α : Type*} (C : X → Finset α) (step : X → α → X) (κ : ℝ)

/-- Tree sum with fuel: `Σ_{nodes y below x, depth < n} κ^{depth} F y`. -/
def tS (F : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => F x + κ * ∑ z ∈ C x, tS F n (step x z)

/-- The unrolled sum with path products of the edge weights `w` (current product `c`). -/
def tL (a : X → ℝ) (w : ℕ → X → α → ℝ) : ℕ → ℝ → X → ℝ
  | 0, _, _ => 0
  | n + 1, c, x => c * a x + κ * ∑ z ∈ C x, tL a w n (c * w n x z) (step x z)

/-- The same sum with the running maximum `M` of the path products in place of the product. -/
def tLM (a : X → ℝ) (w : ℕ → X → α → ℝ) : ℕ → ℝ → ℝ → X → ℝ
  | 0, _, _, _ => 0
  | n + 1, c, M, x => M * a x +
      κ * ∑ z ∈ C x, tLM a w n (c * w n x z) (max M (c * w n x z)) (step x z)

/-- The sum over the nodes where the running maximum has reached the level `y`. -/
def tXI (a : X → ℝ) (w : ℕ → X → α → ℝ) (y : ℝ) : ℕ → ℝ → ℝ → X → ℝ
  | 0, _, _, _ => 0
  | n + 1, c, M, x => (if y ≤ M then a x else 0) +
      κ * ∑ z ∈ C x, tXI a w y n (c * w n x z) (max M (c * w n x z)) (step x z)

variable {C step κ}

lemma tS_nonneg (hκ : 0 ≤ κ) {F : X → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∀ n x, 0 ≤ tS C step κ F n x
  | 0, _ => le_rfl
  | n + 1, x => add_nonneg (hF x) (mul_nonneg hκ (sum_nonneg fun z _ => tS_nonneg hκ hF n _))

lemma tL_nonneg (hκ : 0 ≤ κ) {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) {w : ℕ → X → α → ℝ}
    (hw : ∀ n x z, 0 ≤ w n x z) : ∀ n c x, 0 ≤ c → 0 ≤ tL C step κ a w n c x
  | 0, _, _, _ => le_rfl
  | n + 1, c, x, hc => add_nonneg (mul_nonneg hc (ha x)) (mul_nonneg hκ (sum_nonneg fun z _ =>
      tL_nonneg hκ ha hw n _ _ (mul_nonneg hc (hw n x z))))

lemma tXI_nonneg (hκ : 0 ≤ κ) {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) {w : ℕ → X → α → ℝ} (y : ℝ) :
    ∀ n c M x, 0 ≤ tXI C step κ a w y n c M x
  | 0, _, _, _ => le_rfl
  | n + 1, c, M, x => add_nonneg (by split_ifs <;> simp [ha x])
      (mul_nonneg hκ (sum_nonneg fun z _ => tXI_nonneg hκ ha y n _ _ _))

lemma tXI_of_le {a : X → ℝ} {w : ℕ → X → α → ℝ} {y : ℝ} :
    ∀ n c M x, y ≤ M → tXI C step κ a w y n c M x = tS C step κ a n x
  | 0, _, _, _, _ => rfl
  | n + 1, c, M, x, h => by
    simp only [tXI, tS, if_pos h]
    congr 2
    exact sum_congr rfl fun z _ => tXI_of_le n _ _ _ (le_trans h (le_max_left _ _))

lemma tL_le_tLM (hκ : 0 ≤ κ) {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) {w : ℕ → X → α → ℝ}
    (hw : ∀ n x z, 0 ≤ w n x z) :
    ∀ n c M x, 0 ≤ c → c ≤ M → tL C step κ a w n c x ≤ tLM C step κ a w n c M x
  | 0, _, _, _, _, _ => le_rfl
  | n + 1, c, M, x, hc, hcM => by
    simp only [tL, tLM]
    refine add_le_add (mul_le_mul_of_nonneg_right hcM (ha x)) (mul_le_mul_of_nonneg_left
      (sum_le_sum fun z _ => tL_le_tLM hκ ha hw n _ _ _ (mul_nonneg hc (hw n x z))
        (le_max_right _ _)) hκ)

/-- `(κ Σ P)² ≤ κ Σ P²` when `κ |s| ≤ 1`. -/
lemma sq_sum_le (hκ : 0 ≤ κ) {s : Finset α} (hs : κ * s.card ≤ 1) (P : α → ℝ) :
    (κ * ∑ z ∈ s, P z) ^ 2 ≤ κ * ∑ z ∈ s, P z ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := P)
  have h0 : 0 ≤ ∑ z ∈ s, P z ^ 2 := sum_nonneg fun z _ => sq_nonneg _
  calc (κ * ∑ z ∈ s, P z) ^ 2 = κ ^ 2 * (∑ z ∈ s, P z) ^ 2 := by ring
    _ ≤ κ ^ 2 * ((s.card : ℝ) * ∑ z ∈ s, P z ^ 2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = κ * (κ * s.card) * ∑ z ∈ s, P z ^ 2 := by ring
    _ ≤ κ * 1 * ∑ z ∈ s, P z ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hκ) h0
    _ = κ * ∑ z ∈ s, P z ^ 2 := by ring

/-- `P² + 2(g − a)P ≤ 2Q` on the tree (`(Σ_j Y_j)² ≤ 2Σ_{j≤j'}Y_jY_{j'}` in expectation). -/
lemma tree_sq (hκ : 0 ≤ κ) (I : X → Prop) (hI : ∀ x, I x → ∀ z ∈ C x, I (step x z))
    (hcard : ∀ x, I x → κ * (C x).card ≤ 1) {a g : X → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hgs : ∀ x, I x → ∀ z ∈ C x, g x + a (step x z) ≤ g (step x z)) :
    ∀ n x, I x → tS C step κ a n x ^ 2 + 2 * (g x - a x) * tS C step κ a n x ≤
      2 * tS C step κ (fun y => a y * g y) n x := by
  intro n
  induction n with
  | zero => intro x _; simp [tS]
  | succ n ih =>
    intro x hx
    simp only [tS]
    set R := κ * ∑ z ∈ C x, tS C step κ a n (step x z) with hR
    set SQ := ∑ z ∈ C x, tS C step κ (fun y => a y * g y) n (step x z) with hSQ
    have hP : ∀ z ∈ C x, 0 ≤ tS C step κ a n (step x z) := fun z _ => tS_nonneg hκ ha n _
    have hz : ∀ z ∈ C x, tS C step κ a n (step x z) ^ 2 + 2 * g x * tS C step κ a n (step x z) ≤
        2 * tS C step κ (fun y => a y * g y) n (step x z) := by
      intro z hz
      have h1 := ih (step x z) (hI x hx z hz)
      have h2 : g x ≤ g (step x z) - a (step x z) := by linarith [hgs x hx z hz]
      nlinarith [hP z hz]
    have hsum : κ * ∑ z ∈ C x, tS C step κ a n (step x z) ^ 2 + 2 * g x * R ≤ 2 * (κ * SQ) := by
      have h1 := mul_le_mul_of_nonneg_left (sum_le_sum hz) hκ
      have e1 : κ * ∑ z ∈ C x, (tS C step κ a n (step x z) ^ 2 +
          2 * g x * tS C step κ a n (step x z)) =
          κ * ∑ z ∈ C x, tS C step κ a n (step x z) ^ 2 + 2 * g x * R := by
        rw [sum_add_distrib, ← mul_sum, hR]; ring
      have e2 : κ * ∑ z ∈ C x, 2 * tS C step κ (fun y => a y * g y) n (step x z) = 2 * (κ * SQ) := by
        rw [← mul_sum, hSQ]; ring
      linarith
    have hR2 := sq_sum_le hκ (hcard x hx) (fun z => tS C step κ a n (step x z))
    rw [← hR] at hR2
    nlinarith [sq_nonneg (a x)]

/-- Crossing bound: the mass of the nodes where the running maximum of `c·W` crosses `y` (from
below) is controlled by `(c/y)^{b/2} √(2Q)`. -/
lemma cross (hκ : 0 ≤ κ) (I : X → Prop) (hI : ∀ x, I x → ∀ z ∈ C x, I (step x z))
    (hcard : ∀ x, I x → κ * (C x).card ≤ 1) {a g : X → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hg : ∀ x, a x ≤ g x) (hgs : ∀ x, I x → ∀ z ∈ C x, g x + a (step x z) ≤ g (step x z))
    {w : ℕ → X → α → ℝ} (hw : ∀ n x z, 0 ≤ w n x z) {b : ℝ} (hb : 0 ≤ b)
    (hrow : ∀ n x, I x → κ * ∑ z ∈ C x, w n x z ^ b ≤ 1) {y : ℝ} (hy : 0 < y) :
    ∀ n x c M, I x → 0 ≤ c → M < y →
      tXI C step κ a w y n c M x ^ 2 ≤ 2 * (c / y) ^ b * tS C step κ (fun z => a z * g z) n x := by
  have hag : ∀ x, 0 ≤ a x * g x := fun x => mul_nonneg (ha x) (le_trans (ha x) (hg x))
  have hPQ : ∀ n x, I x → tS C step κ a n x ^ 2 ≤ 2 * tS C step κ (fun z => a z * g z) n x := by
    intro n x hx
    have h1 := tree_sq hκ I hI hcard ha hgs n x hx
    have h2 : 0 ≤ 2 * (g x - a x) * tS C step κ a n x :=
      mul_nonneg (mul_nonneg zero_le_two (by linarith [hg x])) (tS_nonneg hκ ha n x)
    linarith
  intro n
  induction n with
  | zero => intro x c M _ _ _; simp [tXI, tS]
  | succ n ih =>
    intro x c M hx hc hM
    simp only [tXI, if_neg (not_le.2 hM), zero_add, tS]
    set Q := ∑ z ∈ C x, tS C step κ (fun z => a z * g z) n (step x z) with hQ
    have hz : ∀ z ∈ C x, tXI C step κ a w y n (c * w n x z) (max M (c * w n x z)) (step x z) ^ 2 ≤
        2 * ((c * w n x z) / y) ^ b * tS C step κ (fun z => a z * g z) n (step x z) := by
      intro z hz
      have hxz := hI x hx z hz
      by_cases hMz : max M (c * w n x z) < y
      · exact ih (step x z) _ _ hxz (mul_nonneg hc (hw n x z)) hMz
      · push Not at hMz
        have hcw : y ≤ c * w n x z := by
          rcases le_max_iff.1 hMz with h | h
          · linarith
          · exact h
        rw [tXI_of_le n _ _ _ hMz]
        have h1 : 1 ≤ ((c * w n x z) / y) ^ b :=
          Real.one_le_rpow (by rw [le_div_iff₀ hy]; linarith) hb
        have h2 := hPQ n _ hxz
        have h3 := tS_nonneg (C := C) (step := step) hκ hag n (step x z)
        nlinarith
    -- Cauchy–Schwarz
    set A : α → ℝ := fun z => κ * ((c * w n x z) / y) ^ b with hA
    set B : α → ℝ := fun z => κ * (2 * tS C step κ (fun z => a z * g z) n (step x z)) with hB
    have hA0 : ∀ z, 0 ≤ A z := fun z =>
      mul_nonneg hκ (Real.rpow_nonneg (div_nonneg (mul_nonneg hc (hw n x z)) hy.le) _)
    have hB0 : ∀ z, 0 ≤ B z := fun z =>
      mul_nonneg hκ (mul_nonneg zero_le_two (tS_nonneg (C := C) (step := step) hκ hag n _))
    have hXle : ∀ z ∈ C x, κ * tXI C step κ a w y n (c * w n x z) (max M (c * w n x z)) (step x z) ≤
        Real.sqrt (A z) * Real.sqrt (B z) := by
      intro z hzC
      rw [← Real.sqrt_mul (hA0 z)]
      refine Real.le_sqrt_of_sq_le ?_
      have := hz z hzC
      calc (κ * tXI C step κ a w y n (c * w n x z) (max M (c * w n x z)) (step x z)) ^ 2
          = κ ^ 2 * tXI C step κ a w y n (c * w n x z) (max M (c * w n x z)) (step x z) ^ 2 := by
            ring
        _ ≤ κ ^ 2 * (2 * ((c * w n x z) / y) ^ b * tS C step κ (fun z => a z * g z) n (step x z)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg κ)
        _ = A z * B z := by rw [hA, hB]; ring
    have hcs := sum_mul_sq_le_sq_mul_sq (C x) (fun z => Real.sqrt (A z)) (fun z => Real.sqrt (B z))
    simp only [Real.sq_sqrt (hA0 _), Real.sq_sqrt (hB0 _)] at hcs
    have hsumA : ∑ z ∈ C x, A z ≤ (c / y) ^ b := by
      have e : ∀ z, A z = (c / y) ^ b * (κ * w n x z ^ b) := by
        intro z
        simp only [hA]
        rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hc hy.le) (hw n x z)]
        ring
      rw [sum_congr rfl fun z _ => e z, ← mul_sum, ← mul_sum]
      have := hrow n x hx
      have h0 : 0 ≤ (c / y) ^ b := Real.rpow_nonneg (div_nonneg hc hy.le) _
      nlinarith
    have hsumB : ∑ z ∈ C x, B z ≤ 2 * (a x * g x + κ * Q) := by
      rw [hB, ← mul_sum, ← mul_sum, hQ]
      nlinarith [hag x]
    have hX0 : 0 ≤ κ * ∑ z ∈ C x,
        tXI C step κ a w y n (c * w n x z) (max M (c * w n x z)) (step x z) :=
      mul_nonneg hκ (sum_nonneg fun z _ => tXI_nonneg hκ ha y n _ _ _)
    have hle : κ * ∑ z ∈ C x, tXI C step κ a w y n (c * w n x z) (max M (c * w n x z)) (step x z)
        ≤ ∑ z ∈ C x, Real.sqrt (A z) * Real.sqrt (B z) := by
      rw [mul_sum]; exact sum_le_sum hXle
    have hSA0 : 0 ≤ ∑ z ∈ C x, A z := sum_nonneg fun z _ => hA0 z
    have hSB0 : 0 ≤ ∑ z ∈ C x, B z := sum_nonneg fun z _ => hB0 z
    calc (κ * ∑ z ∈ C x, tXI C step κ a w y n (c * w n x z) (max M (c * w n x z)) (step x z)) ^ 2
        ≤ (∑ z ∈ C x, Real.sqrt (A z) * Real.sqrt (B z)) ^ 2 := pow_le_pow_left₀ hX0 hle 2
      _ ≤ (∑ z ∈ C x, A z) * ∑ z ∈ C x, B z := hcs
      _ ≤ (c / y) ^ b * (2 * (a x * g x + κ * Q)) :=
          mul_le_mul hsumA hsumB hSB0 (Real.rpow_nonneg (div_nonneg hc hy.le) _)
      _ = 2 * (c / y) ^ b * (a x * g x + κ * Q) := by ring

/-- Discrete layer cake with the factor `A ≥ 0`. -/
lemma layer_a {M A : ℝ} (J : ℕ) (h1 : 1 ≤ M) (h2 : M < 2 ^ J) (hA : 0 ≤ A) :
    M * A ≤ 2 * ∑ j ∈ range J, (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ M then A else 0) := by
  have h := CritFPTAS.SCAng.layer_cake (p := 1) zero_le_one J h1 h2
  simp only [Real.rpow_one] at h
  calc M * A ≤ (2 * ∑ j ∈ range J, (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ M then 1 else 0)) * A :=
        mul_le_mul_of_nonneg_right h hA
    _ = 2 * ∑ j ∈ range J, (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ M then A else 0) := by
        rw [mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring

lemma layer_tree (hκ : 0 ≤ κ) (I : X → Prop) (hI : ∀ x, I x → ∀ z ∈ C x, I (step x z))
    {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) {w : ℕ → X → α → ℝ} (hw : ∀ n x z, 0 ≤ w n x z)
    {R : ℝ} (hR1 : 1 ≤ R) (hR : ∀ n x, I x → ∀ z ∈ C x, w n x z ≤ R) (J : ℕ) :
    ∀ n x c M, I x → 0 ≤ c → c ≤ M → 1 ≤ M → M * R ^ n < 2 ^ J →
      tLM C step κ a w n c M x ≤
        2 * ∑ j ∈ range J, (2 : ℝ) ^ j * tXI C step κ a w (2 ^ j) n c M x := by
  intro n
  induction n with
  | zero => intro x c M _ _ _ _ _; simp [tLM, tXI]
  | succ n ih =>
    intro x c M hx hc hcM hM1 hMJ
    have hRn : 1 ≤ R ^ (n + 1) := one_le_pow₀ hR1
    have hM0 : 0 ≤ M := by linarith
    have hMJ' : M < 2 ^ J := by nlinarith
    have hroot := layer_a J hM1 hMJ' (ha x)
    have hkid : ∀ z ∈ C x, tLM C step κ a w n (c * w n x z) (max M (c * w n x z)) (step x z) ≤
        2 * ∑ j ∈ range J, (2 : ℝ) ^ j *
          tXI C step κ a w (2 ^ j) n (c * w n x z) (max M (c * w n x z)) (step x z) := by
      intro z hz
      have hwz := hR n x hx z hz
      have hw0 := hw n x z
      have hMz : max M (c * w n x z) ≤ M * R := by
        refine max_le (by nlinarith) ?_
        calc c * w n x z ≤ M * w n x z := mul_le_mul_of_nonneg_right hcM hw0
          _ ≤ M * R := mul_le_mul_of_nonneg_left hwz hM0
      refine ih (step x z) _ _ (hI x hx z hz) (mul_nonneg hc hw0) (le_max_right _ _)
        (le_trans hM1 (le_max_left _ _)) ?_
      calc max M (c * w n x z) * R ^ n ≤ M * R * R ^ n :=
            mul_le_mul_of_nonneg_right hMz (pow_nonneg (by linarith) n)
        _ = M * R ^ (n + 1) := by ring
        _ < 2 ^ J := hMJ
    simp only [tLM, tXI]
    calc M * a x + κ * ∑ z ∈ C x, tLM C step κ a w n (c * w n x z) (max M (c * w n x z)) (step x z)
        ≤ 2 * ∑ j ∈ range J, (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ M then a x else 0) +
          κ * ∑ z ∈ C x, 2 * ∑ j ∈ range J, (2 : ℝ) ^ j *
            tXI C step κ a w (2 ^ j) n (c * w n x z) (max M (c * w n x z)) (step x z) :=
          add_le_add hroot (mul_le_mul_of_nonneg_left (sum_le_sum hkid) hκ)
      _ = 2 * ∑ j ∈ range J, (2 : ℝ) ^ j * ((if (2 : ℝ) ^ j ≤ M then a x else 0) +
          κ * ∑ z ∈ C x,
            tXI C step κ a w (2 ^ j) n (c * w n x z) (max M (c * w n x z)) (step x z)) := by
          rw [← mul_sum, sum_comm]
          simp only [mul_add, sum_add_distrib, mul_sum]
          congr 1
          refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
          ring

/-- The constant of the tree maximal inequality. -/
def treeC (b : ℝ) : ℝ := 8 / (1 - Real.sqrt (4 * (1 / 2 : ℝ) ^ b)) ^ 2

/-- **Tree maximal inequality.** On a substochastic tree (`κ|C x| ≤ 1`) with edge weights whose
`b`-th powers have `κ`-row sums at most one (`b > 2`), the unrolled sum `Σ m W a` is bounded by
`√(treeC b · Q)` with `Q = Σ m a g` and `g` super-additive along the tree. -/
theorem tree_main (hκ : 0 < κ) (I : X → Prop) (hI : ∀ x, I x → ∀ z ∈ C x, I (step x z))
    (hcard : ∀ x, I x → κ * (C x).card ≤ 1) {a g : X → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hg : ∀ x, a x ≤ g x) (hgs : ∀ x, I x → ∀ z ∈ C x, g x + a (step x z) ≤ g (step x z))
    {w : ℕ → X → α → ℝ} (hw : ∀ n x z, 0 ≤ w n x z) {b : ℝ} (hb : 2 < b)
    (hrow : ∀ n x, I x → κ * ∑ z ∈ C x, w n x z ^ b ≤ 1) :
    ∀ n x, I x → tL C step κ a w n 1 x ^ 2 ≤ treeC b * tS C step κ (fun z => a z * g z) n x := by
  intro n x hx
  have hκ0 := hκ.le
  have hb0 : 0 ≤ b := by linarith
  -- a uniform bound on the weights
  set R : ℝ := max 1 ((κ⁻¹) ^ b⁻¹) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : ∀ n x, I x → ∀ z ∈ C x, w n x z ≤ R := by
    intro n x hx z hz
    have h1 : κ * w n x z ^ b ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ0) (hrow n x hx)
      exact single_le_sum (f := fun z => w n x z ^ b) (fun z _ => Real.rpow_nonneg (hw n x z) _) hz
    have h2 : w n x z ^ b ≤ κ⁻¹ := by
      calc w n x z ^ b = κ⁻¹ * (κ * w n x z ^ b) := by field_simp
        _ ≤ κ⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hκ0)
        _ = κ⁻¹ := mul_one _
    rw [← Real.rpow_rpow_inv (hw n x z) (ne_of_gt (by linarith : (0 : ℝ) < b))]
    exact le_trans (Real.rpow_le_rpow (Real.rpow_nonneg (hw n x z) _) h2 (inv_nonneg.2 hb0))
      (le_max_right _ _)
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (R ^ n) (one_lt_two (α := ℝ))
  have h1 := tL_le_tLM (C := C) (step := step) hκ0 ha hw n 1 1 x zero_le_one le_rfl
  have h2 := layer_tree hκ0 I hI ha hw hR1 hR J n x 1 1 hx zero_le_one le_rfl le_rfl
    (by simpa using hJ)
  set Q := tS C step κ (fun z => a z * g z) n x with hQ
  have hQ0 : 0 ≤ Q := tS_nonneg hκ0 (fun z => mul_nonneg (ha z) (le_trans (ha z) (hg z))) n x
  set ρ : ℝ := (1 / 2 : ℝ) ^ b with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ4 : ρ < 1 / 4 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hb
    have e : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by rw [Real.rpow_two]; norm_num
    linarith
  set s := Real.sqrt (4 * ρ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 4 * ρ := Real.sq_sqrt (by linarith)
  have hs1 : s < 1 := by nlinarith
  have hPQ : tS C step κ a n x ^ 2 ≤ 2 * Q := by
    have h1 := tree_sq hκ0 I hI hcard ha hgs n x hx
    have h2 : 0 ≤ 2 * (g x - a x) * tS C step κ a n x :=
      mul_nonneg (mul_nonneg zero_le_two (by linarith [hg x])) (tS_nonneg hκ0 ha n x)
    linarith
  have hj : ∀ j, (2 : ℝ) ^ j * tXI C step κ a w (2 ^ j) n 1 1 x ≤ Real.sqrt (2 * Q) * s ^ j := by
    intro j
    have hsq : tXI C step κ a w (2 ^ j) n 1 1 x ^ 2 ≤ 2 * ρ ^ j * Q := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [tXI_of_le n 1 1 x (by norm_num)]; simpa using hPQ
      · have hlt : (1 : ℝ) < 2 ^ j := one_lt_pow₀ one_lt_two hjpos.ne'
        have h := cross hκ0 I hI hcard ha hg hgs hw hb0 hrow (by positivity : (0 : ℝ) < 2 ^ j)
          n x 1 1 hx zero_le_one hlt
        have e : ((1 : ℝ) / 2 ^ j) ^ b = ρ ^ j := by
          rw [hρ, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_pow]
        rw [e] at h; exact h
    have hX0 := tXI_nonneg hκ0 ha (2 ^ j) n 1 1 x (C := C) (step := step) (w := w)
    have hR0 : 0 ≤ Real.sqrt (2 * Q) * s ^ j := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hs0 j)
    refine (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) hX0) hR0 two_ne_zero).1 ?_
    have e4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc ((2 : ℝ) ^ j * tXI C step κ a w (2 ^ j) n 1 1 x) ^ 2
        = ((2 : ℝ) ^ j) ^ 2 * tXI C step κ a w (2 ^ j) n 1 1 x ^ 2 := mul_pow _ _ _
      _ ≤ ((2 : ℝ) ^ j) ^ 2 * (2 * ρ ^ j * Q) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 2 * Q * (4 * ρ) ^ j := by rw [e4, mul_pow]; ring
      _ = (Real.sqrt (2 * Q) * s ^ j) ^ 2 := by
          rw [mul_pow (Real.sqrt (2 * Q)), Real.sq_sqrt (by linarith), ← pow_mul, mul_comm j 2,
            pow_mul, hs2]
  have hgeom : ∑ j ∈ range J, s ^ j ≤ 1 / (1 - s) := by
    rw [geom_sum_eq hs1.ne J, ← neg_sub 1 (s ^ J), ← neg_sub 1 s, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hs0 J]) (by linarith)
  have hsum : ∑ j ∈ range J, (2 : ℝ) ^ j * tXI C step κ a w (2 ^ j) n 1 1 x ≤
      Real.sqrt (2 * Q) / (1 - s) :=
    calc ∑ j ∈ range J, (2 : ℝ) ^ j * tXI C step κ a w (2 ^ j) n 1 1 x
        ≤ ∑ j ∈ range J, Real.sqrt (2 * Q) * s ^ j := sum_le_sum fun j _ => hj j
      _ = Real.sqrt (2 * Q) * ∑ j ∈ range J, s ^ j := (mul_sum _ _ _).symm
      _ ≤ Real.sqrt (2 * Q) * (1 / (1 - s)) := mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * Q) / (1 - s) := by ring
  have hL0 := tL_nonneg hκ0 ha hw n 1 x zero_le_one (C := C) (step := step)
  have hLle : tL C step κ a w n 1 x ≤ 2 * (Real.sqrt (2 * Q) / (1 - s)) := by linarith
  have hs1' : (1 - s) ≠ 0 := by linarith
  calc tL C step κ a w n 1 x ^ 2 ≤ (2 * (Real.sqrt (2 * Q) / (1 - s))) ^ 2 :=
        pow_le_pow_left₀ hL0 hLle 2
    _ = treeC b * Q := by
        unfold treeC
        rw [← hρ, ← hs, mul_pow, div_pow, Real.sq_sqrt (by linarith)]
        field_simp
        ring

end tree

/-! ## Part B: Hölder dual weights -/

section holder

variable {ι : Type*}

/-- Hölder duality: with `N = (κΣu^q)^{1/q}` and `w = (u/N)^{q−1}`, `N = κΣ w u`. -/
lemma holder_eq (s : Finset ι) (u : ι → ℝ) (hu : ∀ z, 0 ≤ u z) {q κ : ℝ} (hq : 1 < q)
    (hκ : 0 ≤ κ) :
    (κ * ∑ z ∈ s, u z ^ q) ^ (1 / q) = κ * ∑ z ∈ s,
      (if 0 < (κ * ∑ z ∈ s, u z ^ q) ^ (1 / q) then
        (u z / (κ * ∑ z ∈ s, u z ^ q) ^ (1 / q)) ^ (q - 1) else 0) * u z := by
  set S := κ * ∑ z ∈ s, u z ^ q with hS
  have hS0 : 0 ≤ S := mul_nonneg hκ (sum_nonneg fun z _ => Real.rpow_nonneg (hu z) _)
  set N := S ^ (1 / q) with hN
  have hq0 : q ≠ 0 := by linarith
  by_cases hNpos : 0 < N
  · simp only [if_pos hNpos]
    have hNq : N ^ q = S := by rw [hN, one_div, Real.rpow_inv_rpow hS0 hq0]
    have hsplit : ∀ t : ℝ, 0 ≤ t → t ^ q = t ^ (q - 1) * t := fun t ht => by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add' ht (by linarith : (q - 1) + 1 ≠ 0), Real.rpow_one]
    have hNq1 : 0 < N ^ (q - 1) := Real.rpow_pos_of_pos hNpos _
    have e : ∀ z, (u z / N) ^ (q - 1) * u z = u z ^ q / N ^ (q - 1) := fun z => by
      rw [Real.div_rpow (hu z) hNpos.le, hsplit (u z) (hu z)]; ring
    calc N = N ^ q / N ^ (q - 1) := by rw [hsplit N hNpos.le]; field_simp
      _ = S / N ^ (q - 1) := by rw [hNq]
      _ = κ * ∑ z ∈ s, u z ^ q / N ^ (q - 1) := by rw [hS, mul_div_assoc, sum_div]
      _ = κ * ∑ z ∈ s, (u z / N) ^ (q - 1) * u z := by simp only [e]
  · have hN0 : N = 0 := le_antisymm (not_lt.1 hNpos) (Real.rpow_nonneg hS0 _)
    simp only [if_neg hNpos, zero_mul, sum_const_zero, mul_zero]
    exact hN0

/-- The dual weights have `κ Σ w^{p'} ≤ 1`, `p' = q/(q−1)`. -/
lemma holder_row (s : Finset ι) (u : ι → ℝ) (hu : ∀ z, 0 ≤ u z) {q κ : ℝ} (hq : 1 < q)
    (hκ : 0 ≤ κ) :
    κ * ∑ z ∈ s, (if 0 < (κ * ∑ z ∈ s, u z ^ q) ^ (1 / q) then
      (u z / (κ * ∑ z ∈ s, u z ^ q) ^ (1 / q)) ^ (q - 1) else 0) ^ (q / (q - 1)) ≤ 1 := by
  set S := κ * ∑ z ∈ s, u z ^ q with hS
  have hS0 : 0 ≤ S := mul_nonneg hκ (sum_nonneg fun z _ => Real.rpow_nonneg (hu z) _)
  set N := S ^ (1 / q) with hN
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hexp : q / (q - 1) ≠ 0 := div_ne_zero hq0 hq1
  by_cases hNpos : 0 < N
  · simp only [if_pos hNpos]
    have hNq : N ^ q = S := by rw [hN, one_div, Real.rpow_inv_rpow hS0 hq0]
    have e : ∀ z, ((u z / N) ^ (q - 1)) ^ (q / (q - 1)) = u z ^ q / S := fun z => by
      rw [← Real.rpow_mul (div_nonneg (hu z) hNpos.le),
        show (q - 1) * (q / (q - 1)) = q by field_simp, Real.div_rpow (hu z) hNpos.le, hNq]
    simp only [e]
    have hSpos : 0 < S := by rw [← hNq]; exact Real.rpow_pos_of_pos hNpos _
    rw [← sum_div, ← mul_div_assoc, ← hS, div_self hSpos.ne']
  · simp only [if_neg hNpos, Real.zero_rpow hexp, sum_const_zero, mul_zero]
    exact zero_le_one

end holder

/-! ## Part C: the simple-extension tree of a dart `x → v` -/

section concrete

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
  (q c C₄ : ℝ) (b τ : V → ℝ) (x v : V)

/-- The children of the node `h` (a path, newest vertex first; the `extUN` history is `h ++ [x]`):
the neighbours of the head outside the history. -/
def ch : List V → Finset V
  | [] => ∅
  | y :: t => (G.neighborFinset y).filter (fun w => w ∉ y :: (t ++ [x]))

/-- The node value `u(n, h) = extUN n (h ++ [x])`. -/
def uN (n : ℕ) (h : List V) : ℝ := extUN G d q c C₄ b n (h ++ [x])

/-- The normalized `q`-norm of the children values. -/
def nrm (n : ℕ) (h : List V) : ℝ :=
  ((d : ℝ)⁻¹ * ∑ z ∈ ch G x h, uN G d q c C₄ b x n (z :: h) ^ q) ^ (1 / q)

/-- The Hölder dual weight of the child `z` of `h` (zero at a vanishing norm). -/
def wt (n : ℕ) (h : List V) (z : V) : ℝ :=
  if 0 < nrm G d q c C₄ b x n h then
    (uN G d q c C₄ b x n (z :: h) / nrm G d q c C₄ b x n h) ^ (q - 1) else 0

/-- `B'(y) = (C₄ + 2)(b(y) + τ(y) f(y))`. -/
def Bv (y : V) : ℝ := (C₄ + 2) * (b y + τ y * fPos G d q c C₄ b y)

/-- The node term `D(h) B'(head h)`, `D(h) = exp(−Σ_{z∈h} τ_z)`. -/
def aN : List V → ℝ
  | [] => 0
  | y :: t => Real.exp (-((y :: t).map τ).sum) * Bv G d q c C₄ b τ y

/-- The prefix value `Σ_{z∈h} B'(z)`. -/
def gN (h : List V) : ℝ := (h.map (Bv G d q c C₄ b τ)).sum

/-- The tree nodes: simple paths from `v` (newest first) avoiding `x`, with `h ++ [x]` a path. -/
def IsNode (h : List V) : Prop :=
  h ≠ [] ∧ (h ++ [x]).Nodup ∧ (h ++ [x]).IsChain G.Adj ∧ h.getLast? = some v

/-- The live prefixes from `v` that extend `h` and avoid `x`. -/
def liveA (h : List V) : Finset (List V) :=
  (Walks.liveSet G v).filter (fun l => h <:+ l ∧ x ∉ l)

/-- The path sum below `h`. -/
def RF (F : List V → ℝ) (h : List V) : ℝ :=
  ∑ l ∈ liveA G x v h, ((d : ℝ)⁻¹) ^ (l.length - h.length) * F l

lemma inv_step {h : List V} (hI : IsNode G x v h) {z : V} (hz : z ∈ ch G x h) :
    IsNode G x v (z :: h) := by
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hI.1
  simp only [ch, mem_filter, SimpleGraph.mem_neighborFinset] at hz
  obtain ⟨hne, hnd, hch, hlast⟩ := hI
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · show (z :: y :: (t ++ [x])).Nodup
    exact List.nodup_cons.2 ⟨hz.2, hnd⟩
  · show (z :: y :: (t ++ [x])).IsChain G.Adj
    exact List.isChain_cons_cons.2 ⟨hz.1.symm, hch⟩
  · simpa [List.getLast?_cons_cons] using hlast

lemma card_ch (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {h : List V} (hI : IsNode G x v h) :
    (d : ℝ)⁻¹ * ((ch G x h).card : ℝ) ≤ 1 := by
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hI.1
  obtain ⟨y', rest, hyr⟩ : ∃ y' rest, t ++ [x] = y' :: rest :=
    List.exists_cons_of_ne_nil (by simp)
  have hadj : G.Adj y y' := by
    have h := hI.2.2.1
    rw [List.cons_append, hyr, List.isChain_cons_cons] at h
    exact h.1
  have hsub : ch G x (y :: t) ⊆ (G.neighborFinset y).erase y' := by
    intro w hw
    simp only [ch, mem_filter] at hw
    refine mem_erase.2 ⟨fun h => hw.2 (by rw [h, hyr]; simp), hw.1⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj), G.card_neighborFinset_eq_degree] at hc
  have := hdeg y
  have hcd : (ch G x (y :: t)).card ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [inv_mul_le_iff₀ hd0, mul_one]
  exact_mod_cast hcd

lemma uN_nonneg (n : ℕ) (h : List V) : 0 ≤ uN G d q c C₄ b x n h :=
  extUN_nonneg G d q c C₄ b n _

lemma wt_nonneg (n : ℕ) (h : List V) (z : V) : 0 ≤ wt G d q c C₄ b x n h z := by
  unfold wt
  split_ifs with hN
  · exact Real.rpow_nonneg (div_nonneg (uN_nonneg G d q c C₄ b x _ _) hN.le) _
  · exact le_rfl

lemma wt_row (hq : 1 < q) (n : ℕ) (h : List V) :
    (d : ℝ)⁻¹ * ∑ z ∈ ch G x h, wt G d q c C₄ b x n h z ^ (q / (q - 1)) ≤ 1 :=
  holder_row (ch G x h) (fun z => uN G d q c C₄ b x n (z :: h))
    (fun z => uN_nonneg G d q c C₄ b x _ _) hq (inv_nonneg.2 (Nat.cast_nonneg d))

/-- **The local step** (positive.md §2: "the local value satisfies
`u≤e^{−τ_v}(B(v)+d^{-1}Σ_iw_iu_i)`. This uses `u≤f(v)` to pay the additional discount"). -/
lemma loc_step (hq : 1 < q) (hc : 0 < c) (hC₄ : 0 ≤ C₄) (hb : ∀ z, 0 ≤ b z ∧ b z ≤ 1)
    (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) {n : ℕ} (hn : n + 1 ≤ Fintype.card V - 1) {y : V}
    {t : List V} (hI : IsNode G x v (y :: t)) :
    Real.exp (τ y) * uN G d q c C₄ b x (n + 1) (y :: t) ≤ Bv G d q c C₄ b τ y +
      (d : ℝ)⁻¹ * ∑ z ∈ ch G x (y :: t),
        wt G d q c C₄ b x n (y :: t) z * uN G d q c C₄ b x n (z :: y :: t) := by
  have hb0 : ∀ z, 0 ≤ b z := fun z => (hb z).1
  have hq0 : 0 < q := by linarith
  set N := nrm G d q c C₄ b x n (y :: t) with hN
  have hN0 : 0 ≤ N := Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
    (sum_nonneg fun z _ => Real.rpow_nonneg (uN_nonneg G d q c C₄ b x _ _) _)) _
  -- (1) drop the cubic
  have hY : 0 ≤ C₄ * b y + N := add_nonneg (mul_nonneg hC₄ (hb0 y)) hN0
  have hu1 : uN G d q c C₄ b x (n + 1) (y :: t) ≤ C₄ * b y + N := by
    have e : uN G d q c C₄ b x (n + 1) (y :: t) = cubInv c (C₄ * b y + N) := rfl
    rw [e]
    exact cubInv_le hc hY hY (by nlinarith [pow_nonneg hY 3])
  -- (2) Hölder duality
  have hH : N = (d : ℝ)⁻¹ * ∑ z ∈ ch G x (y :: t),
      wt G d q c C₄ b x n (y :: t) z * uN G d q c C₄ b x n (z :: y :: t) :=
    holder_eq (ch G x (y :: t)) (fun z => uN G d q c C₄ b x n (z :: y :: t))
      (fun z => uN_nonneg G d q c C₄ b x _ _) hq (inv_nonneg.2 (Nat.cast_nonneg d))
  -- (3) `u ≤ f(head)`
  obtain ⟨y', rest, hyr⟩ : ∃ y' rest, t ++ [x] = y' :: rest :=
    List.exists_cons_of_ne_nil (by simp)
  have hadj : G.Adj y y' := by
    have h := hI.2.2.1
    rw [List.cons_append, hyr, List.isChain_cons_cons] at h
    exact h.1
  have huf : uN G d q c C₄ b x (n + 1) (y :: t) ≤ fPos G d q c C₄ b y := by
    have e : uN G d q c C₄ b x (n + 1) (y :: t) = extUN G d q c C₄ b (n + 1) (y :: y' :: rest) := by
      unfold uN; rw [List.cons_append, hyr]
    rw [e]
    calc extUN G d q c C₄ b (n + 1) (y :: y' :: rest) ≤ extUN G d q c C₄ b (n + 1) [y, y'] :=
          extUN_anti_hist G d hc hq0 hC₄ hb0 (n + 1) y [y'] (y' :: rest) (by simp)
      _ ≤ extUN G d q c C₄ b (Fintype.card V - 1) [y, y'] :=
          extUN_mono_fuel G d hc hq0 hC₄ hb0 _ _ _ hn
      _ = extDart G d q c C₄ b y' y := by
          unfold extDart extU; congr 1
      _ ≤ fPos G d q c C₄ b y := extDart_le_fPos G d q c C₄ hb0 hadj.symm
  -- (4) convexity: `e^τ ≤ 1 + (e − 1)τ` on `[0, 1]`
  have hexp : Real.exp (τ y) ≤ 1 + (Real.exp 1 - 1) * τ y := by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1)
      (by linarith [(hτ y).2] : 0 ≤ 1 - τ y) (hτ y).1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
    linarith
  have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hf0 : 0 ≤ fPos G d q c C₄ b y := le_trans (hb0 y) (b_le_fPos G d q c C₄ b y)
  have hu0 := uN_nonneg G d q c C₄ b x (n + 1) (y :: t)
  have hτ0 := (hτ y).1
  have h1 : Real.exp (τ y) * uN G d q c C₄ b x (n + 1) (y :: t) ≤
      uN G d q c C₄ b x (n + 1) (y :: t) + 2 * τ y * fPos G d q c C₄ b y := by
    have h2 : (Real.exp 1 - 1) * τ y * uN G d q c C₄ b x (n + 1) (y :: t) ≤
        2 * τ y * fPos G d q c C₄ b y :=
      mul_le_mul (mul_le_mul_of_nonneg_right he hτ0) huf hu0 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hexp hu0]
  rw [← hH]
  unfold Bv
  nlinarith [hb0 y, mul_nonneg hC₄ (mul_nonneg hτ0 hf0)]

/-- **Unrolling** (positive.md §2: "Iterate"): along the tree, the discounted node value is at most
the unrolled sum of the weighted node terms. -/
lemma unroll_le (hq : 1 < q) (hc : 0 < c) (hC₄ : 0 ≤ C₄) (hb : ∀ z, 0 ≤ b z ∧ b z ≤ 1)
    (hτ : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) :
    ∀ n, n ≤ Fintype.card V - 1 → ∀ h, IsNode G x v h → ∀ cc : ℝ, 0 ≤ cc →
      cc * Real.exp (-(h.tail.map τ).sum) * uN G d q c C₄ b x n h ≤
        tL (ch G x) (fun h z => z :: h) ((d : ℝ)⁻¹) (aN G d q c C₄ b τ) (wt G d q c C₄ b x)
          n cc h := by
  have hκ : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
  intro n
  induction n with
  | zero => intro _ h _ cc _; simp [uN, extUN, tL]
  | succ n ih =>
    intro hn h hI cc hcc
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hI.1
    have hstep := loc_step G d q c C₄ b τ x v hq hc hC₄ hb hτ hn hI
    have hkid : ∀ z ∈ ch G x (y :: t),
        cc * wt G d q c C₄ b x n (y :: t) z * Real.exp (-((y :: t).map τ).sum) *
          uN G d q c C₄ b x n (z :: y :: t) ≤
        tL (ch G x) (fun h z => z :: h) ((d : ℝ)⁻¹) (aN G d q c C₄ b τ) (wt G d q c C₄ b x)
          n (cc * wt G d q c C₄ b x n (y :: t) z) (z :: y :: t) := by
      intro z hz
      have := ih (by omega) (z :: y :: t) (inv_step G x v hI hz) _
        (mul_nonneg hcc (wt_nonneg G d q c C₄ b x n (y :: t) z))
      simpa only [List.tail_cons] using this
    set E := Real.exp (-(t.map τ).sum) with hE
    have hD : Real.exp (-((y :: t).map τ).sum) = Real.exp (-τ y) * E := by
      rw [hE, ← Real.exp_add]; simp [List.map_cons, List.sum_cons]; ring
    have hpos : 0 ≤ cc * E * Real.exp (-τ y) := by positivity
    simp only [tL, aN, List.tail_cons]
    rw [← hE]
    calc cc * E * uN G d q c C₄ b x (n + 1) (y :: t)
        = cc * E * Real.exp (-τ y) * (Real.exp (τ y) * uN G d q c C₄ b x (n + 1) (y :: t)) := by
          rw [show cc * E * Real.exp (-τ y) * (Real.exp (τ y) * uN G d q c C₄ b x (n + 1) (y :: t))
            = cc * E * (Real.exp (-τ y) * Real.exp (τ y)) * uN G d q c C₄ b x (n + 1) (y :: t) by
              ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ cc * E * Real.exp (-τ y) * (Bv G d q c C₄ b τ y + (d : ℝ)⁻¹ * ∑ z ∈ ch G x (y :: t),
            wt G d q c C₄ b x n (y :: t) z * uN G d q c C₄ b x n (z :: y :: t)) :=
          mul_le_mul_of_nonneg_left hstep hpos
      _ = cc * (Real.exp (-((y :: t).map τ).sum) * Bv G d q c C₄ b τ y) +
          (d : ℝ)⁻¹ * ∑ z ∈ ch G x (y :: t), cc * wt G d q c C₄ b x n (y :: t) z *
            Real.exp (-((y :: t).map τ).sum) * uN G d q c C₄ b x n (z :: y :: t) := by
          rw [hD, mul_add]
          congr 1
          · ring
          · rw [mul_sum, mul_sum, mul_sum]
            exact sum_congr rfl fun z _ => by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum hkid) hκ)

/-! ### The tree sums are path sums -/

lemma inv_mem {h : List V} (hI : IsNode G x v h) : h ∈ liveA G x v h := by
  simp only [liveA, mem_filter, Walks.mem_liveSet, Walks.IsLive]
  obtain ⟨hne, hnd, hch, hlast⟩ := hI
  refine ⟨⟨hlast, hnd.sublist (List.sublist_append_left _ _), hch.left_of_append⟩,
    List.suffix_refl _, fun hx => ?_⟩
  exact (List.nodup_append.1 hnd).2.2 x hx x (by simp) rfl

lemma decomp {F : List V → ℝ} (hF : ∀ l, 0 ≤ F l) {h : List V} (hI : IsNode G x v h) :
    F h + (d : ℝ)⁻¹ * ∑ z ∈ ch G x h, RF G d x v F (z :: h) ≤ RF G d x v F h := by
  have hκ : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
  have hsub : ∀ z ∈ ch G x h, liveA G x v (z :: h) ⊆ liveA G x v h := by
    intro z _ l hl
    simp only [liveA, mem_filter] at hl ⊢
    exact ⟨hl.1, (List.suffix_cons z h).trans hl.2.1, hl.2.2⟩
  have hdisj : (↑(ch G x h) : Set V).PairwiseDisjoint (fun z => liveA G x v (z :: h)) := by
    intro z _ z' _ hzz'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [liveA, mem_filter] at hl hl'
    apply hzz'
    have e : z :: h = z' :: h :=
      (List.suffix_of_suffix_length_le hl.2.1 hl'.2.1 (by simp)).eq_of_length (by simp)
    exact (List.cons.inj e).1
  have hnot : h ∉ (ch G x h).biUnion (fun z => liveA G x v (z :: h)) := by
    intro hm
    obtain ⟨z, _, hl⟩ := mem_biUnion.1 hm
    simp only [liveA, mem_filter] at hl
    have := hl.2.1.length_le
    simp at this
  have hU : insert h ((ch G x h).biUnion (fun z => liveA G x v (z :: h))) ⊆ liveA G x v h := by
    intro l hl
    rcases mem_insert.1 hl with rfl | hl
    · exact inv_mem G x v hI
    · obtain ⟨z, hz, hl⟩ := mem_biUnion.1 hl; exact hsub z hz hl
  unfold RF
  calc F h + (d : ℝ)⁻¹ * ∑ z ∈ ch G x h, ∑ l ∈ liveA G x v (z :: h),
        ((d : ℝ)⁻¹) ^ (l.length - (z :: h).length) * F l
      = ∑ l ∈ insert h ((ch G x h).biUnion (fun z => liveA G x v (z :: h))),
          ((d : ℝ)⁻¹) ^ (l.length - h.length) * F l := by
        rw [sum_insert hnot, sum_biUnion hdisj, Nat.sub_self, pow_zero, one_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l hl => ?_
        simp only [liveA, mem_filter] at hl
        have hlen := hl.2.1.length_le
        simp only [List.length_cons] at hlen ⊢
        rw [← mul_assoc, ← pow_succ']
        congr 2
        omega
    _ ≤ ∑ l ∈ liveA G x v h, ((d : ℝ)⁻¹) ^ (l.length - h.length) * F l :=
        sum_le_sum_of_subset_of_nonneg hU fun l _ _ => mul_nonneg (pow_nonneg hκ _) (hF l)

lemma tS_le_RF {F : List V → ℝ} (hF : ∀ l, 0 ≤ F l) :
    ∀ n h, IsNode G x v h → tS (ch G x) (fun h z => z :: h) ((d : ℝ)⁻¹) F n h ≤ RF G d x v F h := by
  have hκ : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
  intro n
  induction n with
  | zero =>
    intro h _
    exact sum_nonneg fun l _ => mul_nonneg (pow_nonneg hκ _) (hF l)
  | succ n ih =>
    intro h hI
    simp only [tS]
    calc F h + (d : ℝ)⁻¹ * ∑ z ∈ ch G x h, tS (ch G x) (fun h z => z :: h) ((d : ℝ)⁻¹) F n (z :: h)
        ≤ F h + (d : ℝ)⁻¹ * ∑ z ∈ ch G x h, RF G d x v F (z :: h) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (sum_le_sum fun z hz => ih _ (inv_step G x v hI hz)) hκ)
      _ ≤ RF G d x v F h := decomp G d x v hF hI

lemma suffix_v {l : List V} (hl : l ∈ Walks.liveSet G v) : [v] <:+ l := by
  rw [Walks.mem_liveSet] at hl
  exact ⟨l.dropLast, List.dropLast_append_getLast? v (Option.mem_def.2 hl.1)⟩

lemma RF_root (F : List V → ℝ) :
    RF G d x v F [v] = ∑ l ∈ Walks.liveSet G v,
      if x ∈ l then 0 else ((d : ℝ)⁻¹) ^ (l.length - 1) * F l := by
  unfold RF liveA
  rw [sum_filter]
  refine sum_congr rfl fun l hl => ?_
  have hs := suffix_v G v hl
  by_cases hx : x ∈ l
  · simp [hx]
  · simp [hx, hs]

lemma headD_reverse_support {y : V} (p : G.Walk v y) : p.support.reverse.headD v = y := by
  have h1 : p.support.reverse.head? = some y := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast p.support_ne_nil,
      SimpleGraph.Walk.getLast_support]
  cases hs : p.support.reverse with
  | nil => rw [hs] at h1; simp at h1
  | cons a l => rw [hs] at h1; simp only [List.head?_cons, Option.some.injEq] at h1; simp [h1]

/-- Sums over live prefixes from `v` are sums over simple paths from `v` (reversed supports). -/
lemma live_sum (H : List V → ℝ) :
    ∑ l ∈ Walks.liveSet G v, H l = ∑ y, ∑ p : G.Path v y, H p.1.support.reverse := by
  rw [← Finset.sum_fiberwise (Walks.liveSet G v) (fun l => l.headD v) H]
  refine sum_congr rfl fun y _ => ?_
  symm
  refine Finset.sum_bij (fun p _ => p.1.support.reverse) ?_ ?_ ?_ ?_
  · intro p _
    rw [mem_filter, Walks.mem_liveSet]
    refine ⟨⟨?_, List.nodup_reverse.2 p.2.support_nodup, ?_⟩, headD_reverse_support G v p.1⟩
    · rw [List.getLast?_reverse, List.head?_eq_some_head p.1.support_ne_nil,
        SimpleGraph.Walk.head_support]
    · rw [List.isChain_reverse]
      exact p.1.isChain_adj_support.imp fun a b h => h.symm
  · intro p _ p' _ h
    exact Subtype.ext (SimpleGraph.Walk.support_injective (List.reverse_injective h))
  · intro l hl
    rw [mem_filter, Walks.mem_liveSet] at hl
    obtain ⟨⟨hlast, hnd, hch⟩, hhead⟩ := hl
    have hne : l ≠ [] := by rintro rfl; simp at hlast
    have hne' : l.reverse ≠ [] := by simpa using hne
    have hch' : l.reverse.IsChain G.Adj := List.isChain_reverse.2 (hch.imp fun a b h => h.symm)
    have h1 : l.reverse.head hne' = v := by
      rw [List.head_reverse]
      rw [List.getLast?_eq_some_getLast hne] at hlast
      simpa using hlast
    have h2 : l.reverse.getLast hne' = y := by
      rw [List.getLast_reverse]
      cases l with
      | nil => exact absurd rfl hne
      | cons a l => simpa using hhead
    let w : G.Walk v y := (SimpleGraph.Walk.ofSupport l.reverse hne' hch').copy h1 h2
    have hw : w.support = l.reverse := by
      simp [w, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    refine ⟨⟨w, SimpleGraph.Walk.isPath_def _ |>.2 (hw ▸ List.nodup_reverse.2 hnd)⟩, mem_univ _, ?_⟩
    simp [hw]
  · intro p _; rfl

/-! ### Node terms -/

lemma Bv_nonneg (hC₄ : 0 ≤ C₄) (hb : ∀ z, 0 ≤ b z) (hτ : ∀ z, 0 ≤ τ z) (y : V) :
    0 ≤ Bv G d q c C₄ b τ y := by
  unfold Bv
  have hf := le_trans (hb y) (b_le_fPos G d q c C₄ b y)
  exact mul_nonneg (by linarith) (add_nonneg (hb y) (mul_nonneg (hτ y) hf))

lemma sum_map_nonneg {f : V → ℝ} (hf : ∀ z, 0 ≤ f z) (l : List V) : 0 ≤ (l.map f).sum :=
  List.sum_nonneg fun r hr => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hr
    exact hf z

lemma aN_nonneg (hC₄ : 0 ≤ C₄) (hb : ∀ z, 0 ≤ b z) (hτ : ∀ z, 0 ≤ τ z) (l : List V) :
    0 ≤ aN G d q c C₄ b τ l := by
  cases l with
  | nil => simp [aN]
  | cons y t => exact mul_nonneg (Real.exp_pos _).le (Bv_nonneg G d q c C₄ b τ hC₄ hb hτ y)

lemma aN_cons_le (hC₄ : 0 ≤ C₄) (hb : ∀ z, 0 ≤ b z) (hτ : ∀ z, 0 ≤ τ z) (y : V) (t : List V) :
    aN G d q c C₄ b τ (y :: t) ≤ Bv G d q c C₄ b τ y := by
  simp only [aN]
  have h1 : Real.exp (-((y :: t).map τ).sum) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [sum_map_nonneg hτ (y :: t)])
  nlinarith [mul_le_mul_of_nonneg_right h1 (Bv_nonneg G d q c C₄ b τ hC₄ hb hτ y)]

lemma aN_le_gN (hC₄ : 0 ≤ C₄) (hb : ∀ z, 0 ≤ b z) (hτ : ∀ z, 0 ≤ τ z) (l : List V) :
    aN G d q c C₄ b τ l ≤ gN G d q c C₄ b τ l := by
  cases l with
  | nil => simp [aN, gN]
  | cons y t =>
    have h1 := aN_cons_le G d q c C₄ b τ hC₄ hb hτ y t
    have h2 := sum_map_nonneg (Bv_nonneg G d q c C₄ b τ hC₄ hb hτ) t
    simp only [gN, List.map_cons, List.sum_cons]
    linarith

lemma gN_step (hC₄ : 0 ≤ C₄) (hb : ∀ z, 0 ≤ b z) (hτ : ∀ z, 0 ≤ τ z) (h : List V) (z : V) :
    gN G d q c C₄ b τ h + aN G d q c C₄ b τ (z :: h) ≤ gN G d q c C₄ b τ (z :: h) := by
  have h1 := aN_cons_le G d q c C₄ b τ hC₄ hb hτ z h
  simp only [gN, List.map_cons, List.sum_cons]
  linarith

lemma aN_gN_live {l : List V} (hne : l ≠ []) :
    aN G d q c C₄ b τ l * gN G d q c C₄ b τ l = (C₄ + 2) ^ 2 * (Real.exp (-(l.map τ).sum) *
      (b (l.headD v) + τ (l.headD v) * fPos G d q c C₄ b (l.headD v)) *
      (l.map (fun z => b z + τ z * fPos G d q c C₄ b z)).sum) := by
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have e : gN G d q c C₄ b τ (y :: t) =
      (C₄ + 2) * ((y :: t).map (fun z => b z + τ z * fPos G d q c C₄ b z)).sum := by
    unfold gN Bv; rw [List.sum_map_mul_left]
  rw [e]
  simp only [aN, Bv, List.headD_cons]
  ring

/-- The root path sum is the unrolled path sum of the statement. -/
lemma RF_eq_unroll :
    RF G d x v (fun l => aN G d q c C₄ b τ l * gN G d q c C₄ b τ l) [v] =
      (C₄ + 2) ^ 2 * unrollSum G d τ (fun z => b z + τ z * fPos G d q c C₄ b z) x v := by
  rw [RF_root, live_sum, unrollSum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hne : p.1.support.reverse ≠ [] := by simp
  simp only [List.mem_reverse]
  split_ifs with hx
  · simp
  · rw [aN_gN_live G d q c C₄ b τ v hne, headD_reverse_support G v p.1, List.length_reverse,
      SimpleGraph.Walk.length_support, Nat.add_sub_cancel, List.map_reverse, List.sum_reverse,
      List.map_reverse, List.sum_reverse]
    ring

end concrete

end CritFPTAS.SCPositive.Unroll

namespace CritFPTAS.SCPositive

/-- **[UNROLL]** (positive.md §2, cycle estimate: "At a live head choose dual weights `w_i≥0`
attaining the normalized `q`-norm, zero on failed slots, `d^{-1}Σw_i^{p'}≤1`. With `B=C(b+τf)` and
sufficiently large `C`, the local value satisfies `u≤e^{−τ_v}(B(v)+d^{-1}Σ_iw_iu_i)`. This uses
`u≤f(v)` to pay the additional discount. Under the nominal walk the products `W_j` of these weights up
to arrival have `p'`-th powers that are nonnegative supermartingales starting at one. Hence
`E max W_j² ≤ C`. Iterate and use Cauchy–Schwarz to get
`u_a² ≤ C E(Σ_{j live} B(X_j)e^{−Σ_{l=0}^jτ_{X_l}})²`"). Constant
`C = treeC (q/(q−1)) · (C₄+2)²`, `treeC p = 8/(1 − 2^{1−p/2})²`. -/
theorem unroll_proof {d : ℕ} (hd : 2 ≤ d) : PosUnrollStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄
  have hT0 : 0 ≤ Unroll.treeC (q / (q - 1)) := by unfold Unroll.treeC; positivity
  refine ⟨Unroll.treeC (q / (q - 1)) * (C₄ + 2) ^ 2, mul_nonneg hT0 (sq_nonneg _), ?_⟩
  intro V _ _ G _ hdeg τ hτ b hb x v hxv
  have hd1 : 1 ≤ d := by omega
  have hb0 : ∀ z, 0 ≤ b z := fun z => (hb z).1
  have hτ0 : ∀ z, 0 ≤ τ z := fun z => (hτ z).1
  have hκ : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have hq1' : 0 < q - 1 := by linarith
  have hp : 2 < q / (q - 1) := by rw [lt_div_iff₀ hq1']; linarith
  have hinv : Unroll.IsNode G x v [v] := by
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, rfl⟩
    · show [v, x].Nodup
      simp [hxv.ne']
    · show [v, x].IsChain G.Adj
      simp [hxv.symm]
  have e1 : extDart G d q c C₄ b x v = Unroll.uN G d q c C₄ b x (Fintype.card V - 1) [v] := by
    unfold extDart extU Unroll.uN
    congr 1
  have hun := Unroll.unroll_le G d q c C₄ b τ x v hq1 hc hC₄ hb hτ (Fintype.card V - 1) le_rfl [v]
    hinv 1 zero_le_one
  simp only [List.tail_cons, List.map_nil, List.sum_nil, neg_zero, Real.exp_zero, one_mul,
    mul_one] at hun
  have hmain := Unroll.tree_main (C := Unroll.ch G x) (step := fun h z => z :: h) hκ
    (Unroll.IsNode G x v) (fun h hI z hz => Unroll.inv_step G x v hI hz)
    (fun h hI => Unroll.card_ch G d x v hd1 hdeg hI)
    (a := Unroll.aN G d q c C₄ b τ) (g := Unroll.gN G d q c C₄ b τ)
    (Unroll.aN_nonneg G d q c C₄ b τ hC₄ hb0 hτ0) (Unroll.aN_le_gN G d q c C₄ b τ hC₄ hb0 hτ0)
    (fun h _ z _ => Unroll.gN_step G d q c C₄ b τ hC₄ hb0 hτ0 h z)
    (w := Unroll.wt G d q c C₄ b x) (fun n h z => Unroll.wt_nonneg G d q c C₄ b x n h z) hp
    (fun n h _ => Unroll.wt_row G d q c C₄ b x hq1 n h) (Fintype.card V - 1) [v] hinv
  have hRF := Unroll.tS_le_RF G d x v
    (F := fun l => Unroll.aN G d q c C₄ b τ l * Unroll.gN G d q c C₄ b τ l)
    (fun l => mul_nonneg (Unroll.aN_nonneg G d q c C₄ b τ hC₄ hb0 hτ0 l)
      (le_trans (Unroll.aN_nonneg G d q c C₄ b τ hC₄ hb0 hτ0 l)
        (Unroll.aN_le_gN G d q c C₄ b τ hC₄ hb0 hτ0 l))) (Fintype.card V - 1) [v] hinv
  rw [Unroll.RF_eq_unroll] at hRF
  have hu0 := Unroll.uN_nonneg G d q c C₄ b x (Fintype.card V - 1) [v]
  rw [e1]
  calc Unroll.uN G d q c C₄ b x (Fintype.card V - 1) [v] ^ 2
      ≤ Unroll.tL (Unroll.ch G x) (fun h z => z :: h) ((d : ℝ)⁻¹) (Unroll.aN G d q c C₄ b τ)
          (Unroll.wt G d q c C₄ b x) (Fintype.card V - 1) 1 [v] ^ 2 := pow_le_pow_left₀ hu0 hun 2
    _ ≤ Unroll.treeC (q / (q - 1)) * Unroll.tS (Unroll.ch G x) (fun h z => z :: h) ((d : ℝ)⁻¹)
          (fun l => Unroll.aN G d q c C₄ b τ l * Unroll.gN G d q c C₄ b τ l)
          (Fintype.card V - 1) [v] := hmain
    _ ≤ Unroll.treeC (q / (q - 1)) * ((C₄ + 2) ^ 2 *
          unrollSum G d τ (fun z => b z + τ z * fPos G d q c C₄ b z) x v) :=
        mul_le_mul_of_nonneg_left hRF hT0
    _ = Unroll.treeC (q / (q - 1)) * (C₄ + 2) ^ 2 *
          unrollSum G d τ (fun z => b z + τ z * fPos G d q c C₄ b z) x v := by ring

end CritFPTAS.SCPositive
