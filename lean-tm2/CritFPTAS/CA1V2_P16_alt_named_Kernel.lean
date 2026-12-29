import CritFPTAS.CA1V2_D0
import CritFPTAS.CA1V2_D3

/-!
# P16 (named alternate). Raw centred factors and the named kernel at D0 prices

CA1V2-design.md, "P16 option (B)" (R2 restated at word names). A marked
word keeps one retained side and absorbs every other factor of its span,
including the raw side at an interior centred pivot, into a bounded
multiplier (words.md:25, :116–126; W3 sup norms, words.md:27–30). It is
named at its final site (packets.md:108) and priced at that name
(ties.md:50–52, (M3)).

* `sideVal_abs_le`, `rowWeight_raw_le` (copied from
  `scratch/p16two-claudeB/Named.lean`): the raw centred factor is a
  multiplier of modulus at most `|priority − μ| · 3^(d−1)`.
* `kernel π θ G N j i`: the span-discounted weight of word shapes of degree
  `k+1 ≥ 1` and continuation length `l` whose span `G (k+1) + l` reaches
  from the centred time `j` to the name `i`. One unit of degree costs `π`
  after the first (pivots.md:131: each selected side costs one unit of
  degree; the first unit is the `ρu` kept outside in R2), one continuation
  costs `θ` (W3). `shape_le_kernel` is the domination used by R2.
* `kernel_row_le`, `kernel_col_le`: the row and column sums are at most
  `bound π θ G = 2 (G+1) / ((1−π)² (1−θ)²)`, uniformly in `t` and `N`.
* D0 prices: `degPrice` (the activity times the D0 per-degree constants,
  `≤ small/2`) and `contPrice = θ_W · e^{small}` (the W3 tilt at
  `η = small`), both `< 1`. `named_row_le`, `named_col_le`: the named
  kernel has row and column sums at most `namedBound G ≤ 8 (G+1)/(1−θ₀)²`.

Reused: `D0.activity` (`ActGood`, its `ρmax` bound), `D0.reference`,
`D0.small_le_early`, `SC.Words.w3_rate`, `thetaW_pos`, Mathlib
`Real.abs_exp_sub_one_sub_id_le`. Not used: `D0.margin`, `D5.window`,
`D10.tickets`, `D11.reach` (Revisions 3 and 4).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altNamed
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

/-! ## 1. The raw centred factor of a marked word is a bounded multiplier -/

theorem sideVal_abs_le {d : ℕ} (hd : 2 ≤ d) (a z : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (c : D2.SideChoice) :
    |D2.sideVal d a z c| ≤ 3 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  unfold D2.sideVal
  by_cases hs : D2.selected c = true
  · rw [if_pos hs]
    have hy : |SC.Words.yInc d a z| ≤ 1 := by
      unfold SC.Words.yInc
      rw [abs_le]
      have h1 : 0 ≤ 1 / (d : ℝ) * (1 - a) := by positivity
      have h2 : 1 / (d : ℝ) * (1 - a) ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hdpos]; linarith
      constructor <;> linarith
    have hq : 0 < qd d := by unfold qd; apply div_pos <;> linarith
    have hp : 0 ≤ AH.p0 d ∧ AH.p0 d ≤ 1 := by
      unfold AH.p0; constructor
      · positivity
      · rw [div_le_one (by linarith)]; linarith
    have hpi : (1 - AH.p0 d)⁻¹ ≤ 3 / 2 := by
      unfold AH.p0
      have : (1 : ℝ) - 1 / ((d : ℝ) + 1) = d / (d + 1) := by field_simp; ring
      rw [this, inv_div, div_le_iff₀ hdpos]; linarith
    have hpi0 : 0 < (1 - AH.p0 d)⁻¹ := by
      apply inv_pos.mpr; unfold AH.p0
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hA : |(if c.1 then AH.p0 d else 1)| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg hp.1]; exact hp.2
      · simp
    have hB : |(if c.2.isSome then (1 - AH.p0 d)⁻¹ else 1)| ≤ 3 / 2 := by
      split_ifs
      · rw [abs_of_pos hpi0]; exact hpi
      · norm_num
    have hC : |SC.Words.yInc d a z / qd d| ≤ 2 := by
      rw [abs_div, abs_of_pos hq, div_eq_mul_one_div]
      have hqi : 1 / qd d ≤ 2 := by
        unfold qd; rw [one_div_div, div_le_iff₀ (by linarith)]; linarith
      calc |SC.Words.yInc d a z| * (1 / qd d) ≤ 1 * 2 := by gcongr
      _ = 2 := by ring
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * (3 / 2) * 2 :=
          mul_le_mul (mul_le_mul hA hB (abs_nonneg _) (by norm_num)) hC (abs_nonneg _)
            (by norm_num)
    _ = 3 := by norm_num
  · rw [if_neg hs]; norm_num

/-- The raw centred factor kept by a marked word at a centred pivot whose
sides are not kept is at most `|priority − μ| · 3^(d−1)` at 0/1 spins. -/
theorem rowWeight_raw_le {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (s : Source d t) (e : D3.Draw d m t) (keep : List (Side d)) (σ : D3.Spins d)
    (k : Fin t) (hk : k ∈ s.centered) (hkeep : ∀ j, (⟨k.val, j⟩ : Side d) ∉ keep)
    (ha : 0 ≤ σ.a k.val ∧ σ.a k.val ≤ 1) (hz : ∀ j, 0 ≤ σ.z k.val j ∧ σ.z k.val j ≤ 1) :
    |D3.rowWeight Q s e keep σ k| ≤
      |D2.priority Q (D2.row s k) (e k) -
          D2.priorityMean Q (D2.row s k) (N.RD8S.slotL (e k).1)| * 3 ^ (d - 1) := by
  simp only [D3.rowWeight, hk, if_true, hkeep, if_false, abs_mul, Finset.abs_prod]
  gcongr
  calc ∏ j, |D2.sideVal d (σ.a k.val) (σ.z k.val j) (D2.row s k j)|
      ≤ ∏ _j : Fin (d - 1), (3 : ℝ) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _)
          fun j _ => sideVal_abs_le hd _ _ ha.1 ha.2 (hz j).1 (hz j).2 _
    _ = 3 ^ (d - 1) := by simp

/-! ## 2. The span-discounted shape kernel -/

/-- Distance between two sites. -/
def sep {t : ℕ} (j i : Fin t) : ℕ := max j.val i.val - min j.val i.val

lemma sep_comm {t : ℕ} (j i : Fin t) : sep j i = sep i j := by
  unfold sep; rw [max_comm, min_comm]

lemma card_sep_le {t : ℕ} (j : Fin t) (D : ℕ) :
    (univ.filter fun i : Fin t => sep j i ≤ D).card ≤ 2 * D + 1 := by
  calc (univ.filter fun i : Fin t => sep j i ≤ D).card
      = ((univ.filter fun i : Fin t => sep j i ≤ D).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Icc (j.val - D) (j.val + D)).card := by
        apply card_le_card
        intro n hn
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hn
        obtain ⟨i, hi, rfl⟩ := hn
        simp only [mem_Icc]
        unfold sep at hi
        omega
    _ = j.val + D + 1 - (j.val - D) := Nat.card_Icc _ _
    _ ≤ 2 * D + 1 := by omega

/-- Shapes of degree `k+1` (k < N) and continuation length `l` (l < N) whose
span `G·(k+1) + l` covers the distance from `j` to `i`, weighted by `π^k θ^l`. -/
def kernel (π θ : ℝ) (G N : ℕ) {t : ℕ} (j i : Fin t) : ℝ :=
  ∑ k ∈ range N, ∑ l ∈ range N, if sep j i ≤ G * (k + 1) + l then π ^ k * θ ^ l else 0

variable {π θ : ℝ} {G N t : ℕ}

lemma kernel_nonneg (hπ : 0 ≤ π) (hθ : 0 ≤ θ) (j i : Fin t) : 0 ≤ kernel π θ G N j i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

lemma kernel_symm (j i : Fin t) : kernel π θ G N j i = kernel π θ G N i j := by
  unfold kernel; rw [sep_comm]

/-- Every admissible shape is dominated by the kernel entry. -/
theorem shape_le_kernel (hπ : 0 ≤ π) (hθ : 0 ≤ θ) {j i : Fin t} {k l : ℕ}
    (hk : k < N) (hl : l < N) (hs : sep j i ≤ G * (k + 1) + l) :
    π ^ k * θ ^ l ≤ kernel π θ G N j i := by
  unfold kernel
  have hn : ∀ a ∈ range N, ∀ b ∈ range N,
      0 ≤ (if sep j i ≤ G * (a + 1) + b then π ^ a * θ ^ b else 0) := fun _ _ _ _ => by
    split <;> positivity
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ b ∈ range N,
    if sep j i ≤ G * (a + 1) + b then π ^ a * θ ^ b else 0)
    (fun a ha => sum_nonneg (hn a ha)) (mem_range.mpr hk))
  refine le_trans ?_ (single_le_sum (f := fun b =>
    if sep j i ≤ G * (k + 1) + b then π ^ k * θ ^ b else 0)
    (hn k (mem_range.mpr hk)) (mem_range.mpr hl))
  simp [hs]

lemma succ_pow_identity (x : ℝ) (n : ℕ) :
    (1 - x) ^ 2 * ∑ k ∈ range n, ((k : ℝ) + 1) * x ^ k =
      1 - ((n : ℝ) + 1) * x ^ n + (n : ℝ) * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma sum_succ_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) * x ^ k ≤ 1 / (1 - x) ^ 2 := by
  have hp : 0 < (1 - x) ^ 2 := by have : 0 < 1 - x := by linarith
                                  positivity
  rw [le_div_iff₀ hp, mul_comm, succ_pow_identity]
  have hxn : 0 ≤ x ^ n := pow_nonneg h0 n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (n : ℝ) * x ^ (n + 1) ≤ ((n : ℝ) + 1) * x ^ n := by
    rw [pow_succ]
    have h2 : (n : ℝ) * (x ^ n * x) ≤ (n : ℝ) * x ^ n :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hxn h1.le) hn
    nlinarith
  linarith

/-- The Schur constant of the kernel. -/
def bound (π θ : ℝ) (G : ℕ) : ℝ := 2 * ((G : ℝ) + 1) / ((1 - π) ^ 2 * (1 - θ) ^ 2)

lemma bound_nonneg (hπ1 : π < 1) (hθ1 : θ < 1) : 0 ≤ bound π θ G := by
  unfold bound
  have : 0 < 1 - π := by linarith
  have : 0 < 1 - θ := by linarith
  positivity

theorem kernel_row_le (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (j : Fin t) : ∑ i, kernel π θ G N j i ≤ bound π θ G := by
  have hc (k l : ℕ) : ((univ.filter fun i : Fin t => sep j i ≤ G * (k + 1) + l).card : ℝ) ≤
      2 * ((G : ℝ) + 1) * ((k : ℝ) + 1) * ((l : ℝ) + 1) := by
    have h := card_sep_le j (G * (k + 1) + l)
    have h' : ((univ.filter fun i : Fin t => sep j i ≤ G * (k + 1) + l).card : ℝ) ≤
        2 * ((G : ℝ) * ((k : ℝ) + 1) + l) + 1 := by exact_mod_cast h
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith [mul_nonneg hG hk, mul_nonneg hG hl, mul_nonneg (mul_nonneg hG hk) hl,
      mul_nonneg hk hl]
  calc ∑ i, kernel π θ G N j i
      = ∑ k ∈ range N, ∑ l ∈ range N, ∑ i : Fin t,
          (if sep j i ≤ G * (k + 1) + l then π ^ k * θ ^ l else 0) := by
        unfold kernel
        rw [Finset.sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ k ∈ range N, ∑ l ∈ range N,
          ((univ.filter fun i : Fin t => sep j i ≤ G * (k + 1) + l).card : ℝ) *
            (π ^ k * θ ^ l) := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ range N, ∑ l ∈ range N,
          2 * ((G : ℝ) + 1) * (((k : ℝ) + 1) * π ^ k) * (((l : ℝ) + 1) * θ ^ l) := by
        refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
        have := mul_le_mul_of_nonneg_right (hc k l) (by positivity : 0 ≤ π ^ k * θ ^ l)
        calc _ ≤ 2 * ((G : ℝ) + 1) * ((k : ℝ) + 1) * ((l : ℝ) + 1) * (π ^ k * θ ^ l) := this
          _ = _ := by ring
    _ = 2 * ((G : ℝ) + 1) * (∑ k ∈ range N, ((k : ℝ) + 1) * π ^ k) *
          (∑ l ∈ range N, ((l : ℝ) + 1) * θ ^ l) := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun l _ => by ring
    _ ≤ 2 * ((G : ℝ) + 1) * (1 / (1 - π) ^ 2) * (1 / (1 - θ) ^ 2) := by
        have h1 := sum_succ_pow_le hπ0 hπ1 N
        have h2 := sum_succ_pow_le hθ0 hθ1 N
        have hs1 : 0 ≤ ∑ k ∈ range N, ((k : ℝ) + 1) * π ^ k :=
          sum_nonneg fun _ _ => by positivity
        gcongr
    _ = bound π θ G := by unfold bound; field_simp

theorem kernel_col_le (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (i : Fin t) : ∑ j, kernel π θ G N j i ≤ bound π θ G := by
  simp_rw [kernel_symm (G := G) (N := N) _ i]
  exact kernel_row_le hπ0 hπ1 hθ0 hθ1 i

/-! ## 3. The D0 prices -/

section Prices
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "a₀" => (Exists.choose (D0.activity hd ε h))

/-- One unit of degree: the D0 activity times the per-degree constants that
`D0.reference` divides out (envelope and the M4/W3 count). -/
def degPrice : ℝ :=
  (1 + D0.envelope hd ε h + |(D0.words hd ε).choose / ConcreteCA1.L.epsM4T τ₀ ^ 5|) * a₀

/-- One continuation: `θ_W` times the W3 tilt `e^{η}` at `η = small`. -/
def contPrice : ℝ := thetaW d * Real.exp (D0.small hd ε)

theorem degPrice_nonneg : 0 ≤ degPrice hd ε h := by
  have := D0.envelope_pos hd ε h
  have ha := (D0.activity hd ε h).choose_spec.1
  unfold degPrice
  positivity

theorem degPrice_le : degPrice hd ε h ≤ D0.small hd ε / 2 := by
  have he := D0.envelope_pos hd ε h
  have ha : a₀ ≤ D0.reference hd ε h τ₀ :=
    (D0.activity hd ε h).choose_spec.2.1.trans (min_le_right _ _)
  set c := 1 + D0.envelope hd ε h + |(D0.words hd ε).choose / ConcreteCA1.L.epsM4T τ₀ ^ 5|
    with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hr : D0.reference hd ε h τ₀ ≤ D0.small hd ε / (2 * c) := by
    unfold D0.reference
    rw [← hc]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  unfold degPrice
  rw [← hc]
  calc c * a₀ ≤ c * (D0.small hd ε / (2 * c)) :=
        mul_le_mul_of_nonneg_left (ha.trans hr) hc0.le
    _ = D0.small hd ε / 2 := by field_simp

include h in
lemma small_le_quarter : D0.small hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
  (D0.small_le_early hd h).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

theorem degPrice_lt_one : degPrice hd ε h < 1 := by
  have hs := small_le_quarter hd ε h
  have hθ := (thetaW_pos hd).le
  have hq := Real.sqrt_nonneg (d : ℝ)
  have : 0 ≤ thetaW d * Real.sqrt d := mul_nonneg hθ hq
  linarith [degPrice_le hd ε h]

theorem contPrice_pos : 0 < contPrice hd ε := by
  unfold contPrice
  exact mul_pos (thetaW_pos hd) (Real.exp_pos _)

include h in
theorem contPrice_lt_one : contPrice hd ε < 1 := by
  have hs0 := (D0.small_pos hd h).le
  have hs := small_le_quarter hd ε h
  have hr := SC.Words.w3_rate hd
  have hθ := thetaW_pos hd
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
  have hθ1 : thetaW d ≤ thetaW d * Real.sqrt d := le_mul_of_one_le_right hθ.le hd1
  have hs1 : D0.small hd ε ≤ 1 := by linarith [mul_nonneg hθ.le (zero_le_one.trans hd1)]
  have he : Real.exp (D0.small hd ε) ≤ 1 + 2 * D0.small hd ε := by
    have hab := Real.abs_exp_sub_one_sub_id_le (x := D0.small hd ε)
      (by rw [abs_of_nonneg hs0]; exact hs1)
    have := (abs_le.mp hab).2
    nlinarith
  unfold contPrice
  calc thetaW d * Real.exp (D0.small hd ε) ≤ thetaW d * (1 + 2 * D0.small hd ε) :=
        mul_le_mul_of_nonneg_left he hθ.le
    _ ≤ thetaW d * Real.sqrt d + 2 * D0.small hd ε := by nlinarith
    _ < 1 := by linarith

/-- The named kernel at the D0 prices. -/
def named (G N : ℕ) {t : ℕ} (j i : Fin t) : ℝ := kernel (degPrice hd ε h) (contPrice hd ε) G N j i

/-- Its Schur constant, independent of the instance. -/
def namedBound (G : ℕ) : ℝ := bound (degPrice hd ε h) (contPrice hd ε) G

theorem named_nonneg (G N : ℕ) {t : ℕ} (j i : Fin t) : 0 ≤ named hd ε h G N j i :=
  kernel_nonneg (degPrice_nonneg hd ε h) (contPrice_pos hd ε).le j i

theorem named_row_le (G N : ℕ) {t : ℕ} (j : Fin t) :
    ∑ i, named hd ε h G N j i ≤ namedBound hd ε h G :=
  kernel_row_le (degPrice_nonneg hd ε h) (degPrice_lt_one hd ε h) (contPrice_pos hd ε).le
    (contPrice_lt_one hd ε h) j

theorem named_col_le (G N : ℕ) {t : ℕ} (i : Fin t) :
    ∑ j, named hd ε h G N j i ≤ namedBound hd ε h G :=
  kernel_col_le (degPrice_nonneg hd ε h) (degPrice_lt_one hd ε h) (contPrice_pos hd ε).le
    (contPrice_lt_one hd ε h) i

theorem namedBound_nonneg (G : ℕ) : 0 ≤ namedBound hd ε h G :=
  bound_nonneg (degPrice_lt_one hd ε h) (contPrice_lt_one hd ε h)

/-- The Schur constant is `O(G)` with a constant depending only on `θ₀`. -/
theorem namedBound_le (G : ℕ) :
    namedBound hd ε h G ≤ 8 * ((G : ℝ) + 1) / (1 - contPrice hd ε) ^ 2 := by
  have hp0 := degPrice_nonneg hd ε h
  have hs := small_le_quarter hd ε h
  have hθ := (thetaW_pos hd).le
  have hq := Real.sqrt_nonneg (d : ℝ)
  have hpq : degPrice hd ε h ≤ 1 / 2 := by
    have := degPrice_le hd ε h
    nlinarith [mul_nonneg hθ hq]
  have hc1 : 0 < 1 - contPrice hd ε := by linarith [contPrice_lt_one hd ε h]
  have hp1 : 1 / 4 ≤ (1 - degPrice hd ε h) ^ 2 := by nlinarith
  unfold namedBound bound
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hsq : 0 < (1 - contPrice hd ε) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hp1 (mul_nonneg (by positivity : (0:ℝ) ≤ 8 * (G + 1))
    hsq.le)]

end Prices

end CritFPTAS.CA1V2J.P16.altNamed
end
