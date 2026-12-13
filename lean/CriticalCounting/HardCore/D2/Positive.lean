import CriticalCounting.HardCore.D2.Ledger
import CriticalCounting.HardCore.Forecast.SlotPath

/-!
# D.2: the positive-side two-way recursion, (H1) and (H2)

Paper (App. D.2, "Chronological sharing", "Exact factors" and "Reroll"):

> `Σ_i ‖U_i u‖² / (h_i + h^fl_0)^ν ≤ p‖u‖²`.                                          (H1)
> An individual summand has this bound without (G4).
> ... If `h_i` are the ratios of the raw conditional probabilities of an event from parent to
> child (ones at a zero denominator), their product on the event is its inverse probability.
> Consequently the R-product without numerical weights, tested on the event, has expected
> squared norm at most `p` times its probability to power `ν = 2σ = 1 − 4/Q` times `‖u‖²`.
> ... On the positive side the expected square arriving at a first crossing is at most
> `C‖u‖²`. Each individual branch from there costs at most `C` times the arriving square by
> the `K^η` bound. In each restarted interval the next crossing costs at most `CΘ^{2ϑ}` times
> that square ... Choose `2CΘ^{2ϑ} < 1/2`; summing this two-way recursion conditionally gives
> total hit squares at most `C(2b_0+1)‖u‖²` per original piece. ... For target `i` the hit
> probability is at most `h_i` ... Cauchy bounds the squared result by `p h_i^ν` times its
> positive hit square. This proves (H1) in a full tree; the individual bound follows by using
> only individual factors. ... The remaining angular expansion at the first end uses
> individual factors throughout on that rare event, hence has squared norm `≤ p e^{−νA′L}‖u‖²`.
> Take `A′` large enough after `A_0` to pay the floor and all indices.
> [Reroll] `Σ_p P(p)‖U_p u‖² ≤ p(G(x,y) + e^{−AL})‖u‖²`.                                 (H2)
> Multiply by `(h_p + h^fl_0)^ν ≤ C_{A_0}(h_p + h^fl_0)` and absorb the floor by `A_0` large.

What is proved.
* `ratio_telescope`, `square_on_event`: the product of the conditional-probability ratios
  along a path telescopes to the inverse probability, and an unweighted square equals the
  `h^σ`-weighted square times `π^{2σ} = π^ν`.
* `gen_le`, `two_way_sum`: the generational form of the two-way recursion; `forest_total`: on
  a finite crossing forest (nodes = crossings, with expected arriving squares, probability
  included), the node-level inputs (first arrival `≤ Γ M`, individual branches `≤ (2b_0+1)Γ`
  times the arriving square, restarted next crossings summing to `≤ q` times it) give total
  hit squares `≤ (2b_0+1)Γ·ΓM/(1 − q)`; with `q ≤ 1/2` this is `≤ 2(2b_0+1)Γ²M`
  (`forest_total_half`).
* `theta_choice`, `theta_of_power`, `theta_schedule`: `2ΓΘ^{2ϑ} ≤ 1/2` for all `Θ ≤ Θ_0`;
  `Θ = L^{−r} ≤ Θ_0` for one fixed `r ≥ 1` and all `L ≥ 2`; hence one `r` with `L^{−r} < 1` and
  `2Γ(L^{−r})^{2ϑ} ≤ 1/2` for all `L ≥ 2` (the order `r` of `PlanH1b`).
* `h1_of_split`: (H1) from the hit/residual split of each `U_i u`, the Cauchy hit bound, the
  rare-end residual bound, and the per-piece positive total; constant `2p(K·P_+ + e^{−Λ})`.
* `h1_of_positive`: (H1) from the named Props `PositiveSide` (per piece, on its crossing
  forest) and `HitSplit`, through `forest_total_half`; constant `2p(K·2(2b_0+1)Γ² + e^{−Λ})`.
* `h1_individual`: the individual bound `‖U_i u‖² ≤ 2p(Γ+1)(h_i + f)^ν‖u‖²`.
* `reroll_term`, `floor_absorb`: the numerical steps of the Reroll.

Named Props: `H1Bound`, `H1Individual`, `H2Bound` (on the physical slot tree, `SlotPath`'s
`raw (step P)` from a good start, ambient Green `green G d x y`), and the remaining analytic
inputs `PositiveSide`, `HitSplit`.

Deviations / open.
* Lifted operators are not formalized: `U i` (`= U_i u`), its hit and residual parts, and the
  positive hit squares are abstract. The analytic inputs (first arrival, `K^η` branch, the
  `Θ^{2ϑ}`-weighted next crossing, the Cauchy step, the rare-end residual) are hypotheses.
  Their paper proofs use (T1)–(T3) and (A3b)/(A3c), not formalized.
* "Conditionally" is modelled by a finite forest whose node values already include the
  probability of reaching the node; the conditional bounds become the linear node inequalities.
* The (H1) ⇒ (H2) reroll (concatenation of prefixes and residual Green paths into simple words
  and regrouping of the permitted splits of each word, bad words through (G4)) is not
  formalized; only its two numerical steps are. `H2Bound` is stated, not proved.
* The link from (H1b) to `PositiveSide`/`HitSplit` (verifying the transport hypotheses of the
  shared rows with `D + D′` and running (T1)–(T3) on the `K^*`, `K^η` and ratio-weighted rows)
  is the lifted analytic step of D.2 and is not formalized.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace CriticalCounting.HardCore.D2.Positive
open Ledger

/-! ## The rare-event exponent -/

/-- Conditional-probability ratios from parent to child telescope along a path. -/
theorem ratio_telescope (pr : ℕ → ℝ) (hpr : ∀ j, pr j ≠ 0) (N : ℕ) :
    ∏ j ∈ range N, (pr j / pr (j+1)) = pr 0 / pr N := by
  induction N with
  | zero => simp [div_self (hpr 0)]
  | succ N ih =>
    rw [prod_range_succ, ih]
    field_simp [hpr N, hpr (N+1)]

/-- If the weighted vector is `W = π^{−σ}X` on an event of probability `π > 0`, then
`X² = W²π^{2σ}`: with `E W² ≤ p‖u‖²`, the unweighted square on the event is `≤ pπ^ν‖u‖²`. -/
theorem square_on_event {pr X W σ : ℝ} (hpr : 0 < pr) (hW : W = pr⁻¹ ^ σ * X) :
    X ^ 2 = W ^ 2 * pr ^ (2 * σ) := by
  have h1 : pr⁻¹ ^ σ * pr ^ σ = 1 := by
    rw [inv_rpow hpr.le, inv_mul_cancel₀ (rpow_pos_of_pos hpr σ).ne']
  have h2 : pr ^ (2 * σ) = (pr ^ σ) ^ 2 := by
    rw [mul_comm, rpow_mul hpr.le, rpow_two]
  rw [hW, h2]
  calc X ^ 2 = (pr⁻¹ ^ σ * pr ^ σ) ^ 2 * X ^ 2 := by rw [h1]; ring
    _ = _ := by ring

/-! ## The two-way recursion -/

theorem gen_le {A : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hstep : ∀ g, A (g+1) ≤ q * A g) (g : ℕ) :
    A g ≤ q ^ g * A 0 := by
  induction g with
  | zero => rw [pow_zero, one_mul]
  | succ g ih =>
    calc A (g+1) ≤ q * A g := hstep g
      _ ≤ q * (q ^ g * A 0) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (g+1) * A 0 := by ring

/-- Generational form: arriving squares shrink by `q < 1` per restart generation, hits cost
`c` times the arriving square; the total over any number of generations is `≤ cA₀/(1−q)`. -/
theorem two_way_sum {A H : ℕ → ℝ} {c q : ℝ} (hA0 : 0 ≤ A 0) (hq0 : 0 ≤ q) (hq : q < 1)
    (hc : 0 ≤ c) (hstep : ∀ g, A (g+1) ≤ q * A g) (hhit : ∀ g, H g ≤ c * A g) (G : ℕ) :
    ∑ g ∈ range G, H g ≤ c * A 0 / (1 - q) := by
  have hgeo : ∑ g ∈ range G, q ^ g ≤ 1 / (1 - q) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := G) hq0 hq
    rw [← range_eq_Ico, pow_zero] at this
    exact this
  calc ∑ g ∈ range G, H g ≤ ∑ g ∈ range G, c * (q ^ g * A 0) :=
        sum_le_sum fun g _ => (hhit g).trans (mul_le_mul_of_nonneg_left (gen_le hq0 hstep g) hc)
    _ = c * A 0 * ∑ g ∈ range G, q ^ g := by
        rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
    _ ≤ c * A 0 * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeo (mul_nonneg hc hA0)
    _ = c * A 0 / (1 - q) := by ring

/-- A finite forest of crossings of one original piece. A node is a crossing reached along a
specific history; `arrive x` is the expected square arriving there (its probability included)
and `hits x` the expected hit squares of the individual targets treated from there. Every
non-root node has a parent one generation earlier. -/
structure CrossingForest (ι : Type*) where
  nodes : Finset ι
  gen : ι → ℕ
  par : ι → ι
  arrive : ι → ℝ
  hits : ι → ℝ
  par_mem : ∀ y ∈ nodes, 0 < gen y → par y ∈ nodes ∧ gen (par y) + 1 = gen y

namespace CrossingForest
variable {ι : Type*} (F : CrossingForest ι)

/-- Total arriving square at generation `g`. -/
def genArrive (g : ℕ) : ℝ := ∑ x ∈ F.nodes.filter (fun x => F.gen x = g), F.arrive x

/-- Total hit square at generation `g`. -/
def genHits (g : ℕ) : ℝ := ∑ x ∈ F.nodes.filter (fun x => F.gen x = g), F.hits x

theorem genArrive_step {q : ℝ} (harr : ∀ x ∈ F.nodes, 0 ≤ F.arrive x)
    (hkids : ∀ x ∈ F.nodes,
      ∑ y ∈ F.nodes.filter (fun y => 0 < F.gen y ∧ F.par y = x), F.arrive y ≤ q * F.arrive x)
    (g : ℕ) : F.genArrive (g+1) ≤ q * F.genArrive g := by
  unfold genArrive
  have hmaps : ∀ y ∈ F.nodes.filter (fun y => F.gen y = g+1),
      F.par y ∈ F.nodes.filter (fun x => F.gen x = g) := by
    intro y hy
    obtain ⟨hyN, hyg⟩ := mem_filter.1 hy
    obtain ⟨hp, hpg⟩ := F.par_mem y hyN (by omega)
    exact mem_filter.2 ⟨hp, by omega⟩
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_le_sum fun x hx => ?_
  refine le_trans ?_ (hkids x (mem_filter.1 hx).1)
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    simp only [mem_filter] at hy ⊢
    exact ⟨hy.1.1, by omega, hy.2⟩
  · intro y hy _
    exact harr y (mem_filter.1 hy).1

theorem sum_by_gen (f : ι → ℝ) :
    ∑ x ∈ F.nodes, f x =
      ∑ g ∈ range (F.nodes.sup F.gen + 1), ∑ x ∈ F.nodes.filter (fun x => F.gen x = g), f x := by
  rw [sum_fiberwise_of_maps_to]
  intro x hx
  exact mem_range.2 (Nat.lt_succ_of_le (le_sup hx))

/-- The two-way recursion summed over a finite crossing forest. -/
theorem forest_total {Γ q M : ℝ} (b0 : ℕ) (hΓ : 0 ≤ Γ) (hq0 : 0 ≤ q) (hq : q < 1)
    (harr : ∀ x ∈ F.nodes, 0 ≤ F.arrive x)
    (hroot : F.genArrive 0 ≤ Γ * M)
    (hind : ∀ x ∈ F.nodes, F.hits x ≤ (2 * b0 + 1) * Γ * F.arrive x)
    (hkids : ∀ x ∈ F.nodes,
      ∑ y ∈ F.nodes.filter (fun y => 0 < F.gen y ∧ F.par y = x), F.arrive y ≤ q * F.arrive x) :
    ∑ x ∈ F.nodes, F.hits x ≤ (2 * b0 + 1) * Γ * (Γ * M) / (1 - q) := by
  have hA0 : 0 ≤ F.genArrive 0 := sum_nonneg fun x hx => harr x (mem_filter.1 hx).1
  have hc : (0:ℝ) ≤ (2 * b0 + 1) * Γ := by positivity
  have hhit : ∀ g, F.genHits g ≤ (2 * b0 + 1) * Γ * F.genArrive g := by
    intro g
    unfold genHits genArrive
    rw [mul_sum]
    exact sum_le_sum fun x hx => hind x (mem_filter.1 hx).1
  rw [sum_by_gen]
  refine (two_way_sum hA0 hq0 hq hc (F.genArrive_step harr hkids) hhit _).trans ?_
  have h1 : (0:ℝ) < 1 - q := by linarith
  rw [div_le_div_iff_of_pos_right h1]
  exact mul_le_mul_of_nonneg_left hroot hc

/-- With `q ≤ 1/2` (the paper's `2CΘ^{2ϑ} < 1/2`): total hit squares `≤ 2(2b_0+1)Γ²M`. -/
theorem forest_total_half {Γ q M : ℝ} (b0 : ℕ) (hΓ : 0 ≤ Γ) (hM : 0 ≤ M) (hq0 : 0 ≤ q)
    (hq : q ≤ 1/2)
    (harr : ∀ x ∈ F.nodes, 0 ≤ F.arrive x)
    (hroot : F.genArrive 0 ≤ Γ * M)
    (hind : ∀ x ∈ F.nodes, F.hits x ≤ (2 * b0 + 1) * Γ * F.arrive x)
    (hkids : ∀ x ∈ F.nodes,
      ∑ y ∈ F.nodes.filter (fun y => 0 < F.gen y ∧ F.par y = x), F.arrive y ≤ q * F.arrive x) :
    ∑ x ∈ F.nodes, F.hits x ≤ 2 * (2 * b0 + 1) * Γ ^ 2 * M := by
  refine (F.forest_total b0 hΓ hq0 (by linarith) harr hroot hind hkids).trans ?_
  have h1 : (1:ℝ)/2 ≤ 1 - q := by linarith
  rw [div_le_iff₀ (by linarith)]
  have hX : 0 ≤ (2 * (b0:ℝ) + 1) * Γ * (Γ * M) := by positivity
  nlinarith

end CrossingForest

/-- One fixed small `Θ_0` makes `2ΓΘ^{2ϑ} ≤ 1/2` for all `0 ≤ Θ ≤ Θ_0`. -/
theorem theta_choice {Γ ϑ : ℝ} (hΓ : 0 < Γ) (hϑ : 0 < ϑ) :
    ∃ Θ0 > 0, ∀ Θ : ℝ, 0 ≤ Θ → Θ ≤ Θ0 → 2 * Γ * Θ ^ (2 * ϑ) ≤ 1/2 := by
  refine ⟨(4 * Γ) ^ (-(1 / (2 * ϑ))), rpow_pos_of_pos (by positivity) _, ?_⟩
  intro Θ h0 hΘ
  have hp : 0 < 2 * ϑ := by positivity
  have h1 : Θ ^ (2 * ϑ) ≤ ((4 * Γ) ^ (-(1 / (2 * ϑ)))) ^ (2 * ϑ) :=
    rpow_le_rpow h0 hΘ hp.le
  rw [← rpow_mul (by positivity), show -(1 / (2 * ϑ)) * (2 * ϑ) = -1 by field_simp,
    rpow_neg_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * Γ)
  calc 2 * Γ * Θ ^ (2 * ϑ) ≤ 2 * Γ * (4 * Γ)⁻¹ := h2
    _ = 1/2 := by field_simp; ring

/-- `Θ = L^{−r}` is below any fixed `Θ_0 > 0` for one `r ≥ 1` and all `L ≥ 2`. -/
theorem theta_of_power {Θ0 : ℝ} (h : 0 < Θ0) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ L : ℝ, 2 ≤ L → (L ^ r)⁻¹ ≤ Θ0 := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (Θ0⁻¹) (by norm_num : (1:ℝ) < 2)
  refine ⟨r + 1, by omega, fun L hL => ?_⟩
  have h2 : (2:ℝ) ^ r ≤ L ^ (r + 1) := by
    calc (2:ℝ) ^ r ≤ L ^ r := pow_le_pow_left₀ (by norm_num) hL r
      _ ≤ L ^ (r + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hpos : (0:ℝ) < 2 ^ r := by positivity
  rw [inv_le_comm₀ (by positivity) h]
  linarith

/-- The schedule: one fixed `r ≥ 1` such that, for all `L ≥ 2`, `Θ = L^{−r} < 1` and
`2ΓΘ^{2ϑ} ≤ 1/2`. -/
theorem theta_schedule {Γ ϑ : ℝ} (hΓ : 0 < Γ) (hϑ : 0 < ϑ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ L : ℝ, 2 ≤ L →
      (L ^ r)⁻¹ < 1 ∧ 2 * Γ * ((L ^ r)⁻¹) ^ (2 * ϑ) ≤ 1/2 := by
  obtain ⟨Θ0, hΘ0, hch⟩ := theta_choice hΓ hϑ
  obtain ⟨r, hr, hpow⟩ := theta_of_power hΘ0
  refine ⟨r, hr, fun L hL => ⟨?_, hch _ (by positivity) (hpow L hL)⟩⟩
  have h1 : (1:ℝ) < L ^ r := one_lt_pow₀ (by linarith) (by omega)
  exact inv_lt_one_of_one_lt₀ h1

/-! ## (H1) -/

section H1
variable {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}

/-- (H1): the normalized sum over the indices `s` of the word, `U i = U_i u` the lifted angle
difference of deleting `z_i` in addition, `h i` the simple Green from `y` to `z_i` retaining
the common fixed restrictions, floor `f`, exponent `ν`. -/
def H1Bound (s : Finset ι) (U : ι → E) (h : ι → ℝ) (f ν p : ℝ) (u : E) : Prop :=
  ∑ i ∈ s, ‖U i‖ ^ 2 / (h i + f) ^ ν ≤ p * ‖u‖ ^ 2

/-- The individual bound for each summand of (H1) (without (G4)). -/
def H1Individual (s : Finset ι) (U : ι → E) (h : ι → ℝ) (f ν p : ℝ) (u : E) : Prop :=
  ∀ i ∈ s, ‖U i‖ ^ 2 ≤ p * (h i + f) ^ ν * ‖u‖ ^ 2

/-- (H1) from the hit/residual split. Each `U i = Uh i + Ur i`: the hit part satisfies the
Cauchy bound `‖Uh i‖² ≤ p h_i^ν S_i` with the positive hit square `S_i`, the residual (rare
transport end, refactored from the origin with individual factors) `‖Ur i‖² ≤ p e^{−νA′Λ}‖u‖²`.
The indices are grouped into `K` original pieces, each with positive total `≤ P₊‖u‖²`.
With `Q ≥ 8`, `A′ ≥ A_0 + 4`, `|s| ≤ e^Λ`, (H1) holds with constant `2p(K·P₊ + e^{−Λ})`. -/
theorem h1_of_split (s : Finset ι) (U Uh Ur : ι → E) (hU : ∀ i ∈ s, U i = Uh i + Ur i)
    (h S : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) (hS : ∀ i ∈ s, 0 ≤ S i)
    (piece : ι → ℕ) (K : ℕ) (hpiece : ∀ i ∈ s, piece i < K)
    {p Ppos A0 A' Λ Q : ℝ} (u : E) (hp : 0 ≤ p)
    (hQ : 8 ≤ Q) (hA : A0 + 4 ≤ A') (hΛ : 0 ≤ Λ) (hcard : (s.card : ℝ) ≤ exp Λ)
    (hhit : ∀ i ∈ s, ‖Uh i‖ ^ 2 ≤ p * h i ^ nu Q * S i)
    (hres : ∀ i ∈ s, ‖Ur i‖ ^ 2 ≤ p * exp (-(nu Q * (A' * Λ))) * ‖u‖ ^ 2)
    (hpos : ∀ k < K, ∑ i ∈ s.filter (fun i => piece i = k), S i ≤ Ppos * ‖u‖ ^ 2) :
    H1Bound s U h (floorW A0 Λ) (nu Q) (2 * p * (K * Ppos + exp (-Λ))) u := by
  unfold H1Bound
  set f := floorW A0 Λ
  set ν := nu Q
  have hf : 0 < f := floorW_pos A0 Λ
  have hν : 0 < ν := nu_pos hQ
  have hu : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hrare : exp (-(ν * (A' * Λ))) / f ^ ν = exp (-(ν * ((A' - A0) * Λ))) :=
    rare_div_floor A0 A' Λ ν
  have hterm : ∀ i ∈ s, ‖U i‖ ^ 2 / (h i + f) ^ ν ≤
      2 * p * S i + 2 * p * exp (-(ν * ((A' - A0) * Λ))) * ‖u‖ ^ 2 := by
    intro i hi
    have hpos' : 0 < (h i + f) ^ ν := rpow_pos_of_pos (by linarith [hh i hi]) ν
    have hfν : 0 < f ^ ν := rpow_pos_of_pos hf ν
    have hsq : ‖U i‖ ^ 2 ≤ 2 * ‖Uh i‖ ^ 2 + 2 * ‖Ur i‖ ^ 2 := by
      rw [hU i hi]
      have := norm_add_le (Uh i) (Ur i)
      nlinarith [norm_nonneg (Uh i + Ur i), norm_nonneg (Uh i), norm_nonneg (Ur i),
        sq_nonneg (‖Uh i‖ - ‖Ur i‖)]
    have hratio : h i ^ ν / (h i + f) ^ ν ≤ 1 :=
      (div_le_one hpos').2 (hit_rpow_le (hh i hi) hQ)
    have hfl : f ^ ν ≤ (h i + f) ^ ν := rpow_le_rpow hf.le (by linarith [hh i hi]) hν.le
    have hA1 : ‖Uh i‖ ^ 2 / (h i + f) ^ ν ≤ p * S i := by
      rw [div_le_iff₀ hpos']
      calc ‖Uh i‖ ^ 2 ≤ p * h i ^ ν * S i := hhit i hi
        _ = p * S i * (h i ^ ν / (h i + f) ^ ν) * (h i + f) ^ ν := by
          field_simp
        _ ≤ p * S i * 1 * (h i + f) ^ ν := by
          gcongr
          exact mul_nonneg hp (hS i hi)
        _ = p * S i * (h i + f) ^ ν := by ring
    have hA2 : ‖Ur i‖ ^ 2 / (h i + f) ^ ν ≤ p * exp (-(ν * ((A' - A0) * Λ))) * ‖u‖ ^ 2 := by
      calc ‖Ur i‖ ^ 2 / (h i + f) ^ ν ≤ ‖Ur i‖ ^ 2 / f ^ ν :=
            div_le_div_of_nonneg_left (sq_nonneg _) hfν hfl
        _ ≤ p * exp (-(ν * (A' * Λ))) * ‖u‖ ^ 2 / f ^ ν :=
            div_le_div_of_nonneg_right (hres i hi) hfν.le
        _ = p * (exp (-(ν * (A' * Λ))) / f ^ ν) * ‖u‖ ^ 2 := by ring
        _ = _ := by rw [hrare]
    calc ‖U i‖ ^ 2 / (h i + f) ^ ν ≤ (2 * ‖Uh i‖ ^ 2 + 2 * ‖Ur i‖ ^ 2) / (h i + f) ^ ν :=
          div_le_div_of_nonneg_right hsq hpos'.le
      _ = 2 * (‖Uh i‖ ^ 2 / (h i + f) ^ ν) + 2 * (‖Ur i‖ ^ 2 / (h i + f) ^ ν) := by ring
      _ ≤ _ := by linarith
  have hsumS : ∑ i ∈ s, S i ≤ K * (Ppos * ‖u‖ ^ 2) := by
    rw [← sum_fiberwise_of_maps_to (g := piece) (t := range K)
      (fun i hi => mem_range.2 (hpiece i hi))]
    calc ∑ k ∈ range K, ∑ i ∈ s.filter (fun i => piece i = k), S i
        ≤ ∑ _k ∈ range K, Ppos * ‖u‖ ^ 2 := sum_le_sum fun k hk => hpos k (mem_range.1 hk)
      _ = K * (Ppos * ‖u‖ ^ 2) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hall : (s.card : ℝ) * exp (-(ν * ((A' - A0) * Λ))) ≤ exp (-Λ) :=
    rare_all_indices hQ hA hΛ hcard
  calc ∑ i ∈ s, ‖U i‖ ^ 2 / (h i + f) ^ ν
      ≤ ∑ i ∈ s, (2 * p * S i + 2 * p * exp (-(ν * ((A' - A0) * Λ))) * ‖u‖ ^ 2) :=
        sum_le_sum hterm
    _ = 2 * p * ∑ i ∈ s, S i +
          2 * p * ((s.card : ℝ) * exp (-(ν * ((A' - A0) * Λ)))) * ‖u‖ ^ 2 := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; ring
    _ ≤ 2 * p * (K * (Ppos * ‖u‖ ^ 2)) + 2 * p * exp (-Λ) * ‖u‖ ^ 2 := by
        gcongr
    _ = 2 * p * (K * Ppos + exp (-Λ)) * ‖u‖ ^ 2 := by ring

/-- The individual bound: with only individual factors the positive hit square of each
target is `≤ Γ‖u‖²`, and then `‖U_i u‖² ≤ 2p(Γ + 1)(h_i + f)^ν‖u‖²` for `A′ ≥ A_0`. -/
theorem h1_individual (s : Finset ι) (U Uh Ur : ι → E) (hU : ∀ i ∈ s, U i = Uh i + Ur i)
    (h S : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i)
    {p Γ A0 A' Λ Q : ℝ} (u : E) (hp : 0 ≤ p) (hΓ : 0 ≤ Γ)
    (hQ : 8 ≤ Q) (hA : A0 ≤ A') (hΛ : 0 ≤ Λ)
    (hhit : ∀ i ∈ s, ‖Uh i‖ ^ 2 ≤ p * h i ^ nu Q * S i)
    (hS : ∀ i ∈ s, S i ≤ Γ * ‖u‖ ^ 2)
    (hres : ∀ i ∈ s, ‖Ur i‖ ^ 2 ≤ p * exp (-(nu Q * (A' * Λ))) * ‖u‖ ^ 2) :
    H1Individual s U h (floorW A0 Λ) (nu Q) (2 * p * (Γ + 1)) u := by
  intro i hi
  set f := floorW A0 Λ
  set ν := nu Q
  have hf : 0 < f := floorW_pos A0 Λ
  have hν : 0 < ν := nu_pos hQ
  have hu : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hsq : ‖U i‖ ^ 2 ≤ 2 * ‖Uh i‖ ^ 2 + 2 * ‖Ur i‖ ^ 2 := by
    rw [hU i hi]
    have := norm_add_le (Uh i) (Ur i)
    nlinarith [norm_nonneg (Uh i + Ur i), norm_nonneg (Uh i), norm_nonneg (Ur i),
      sq_nonneg (‖Uh i‖ - ‖Ur i‖)]
  have hhf : h i ^ ν ≤ (h i + f) ^ ν := hit_rpow_le (hh i hi) hQ
  have hexp : exp (-(ν * (A' * Λ))) ≤ f ^ ν := by
    rw [show f = floorW A0 Λ from rfl, floorW, ← exp_mul]
    apply exp_le_exp.mpr
    have : ν * (A0 * Λ) ≤ ν * (A' * Λ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hΛ) hν.le
    linarith
  have hff : f ^ ν ≤ (h i + f) ^ ν := rpow_le_rpow hf.le (by linarith [hh i hi]) hν.le
  have hX : 0 ≤ (h i + f) ^ ν := (rpow_pos_of_pos (by linarith [hh i hi]) ν).le
  have h1 : ‖Uh i‖ ^ 2 ≤ p * Γ * (h i + f) ^ ν * ‖u‖ ^ 2 := by
    have hS0 : S i ≤ Γ * ‖u‖ ^ 2 := hS i hi
    have hh0 : 0 ≤ h i ^ ν := rpow_nonneg (hh i hi) ν
    calc ‖Uh i‖ ^ 2 ≤ p * h i ^ ν * S i := hhit i hi
      _ ≤ p * h i ^ ν * (Γ * ‖u‖ ^ 2) := by gcongr
      _ ≤ p * (h i + f) ^ ν * (Γ * ‖u‖ ^ 2) := by gcongr
      _ = p * Γ * (h i + f) ^ ν * ‖u‖ ^ 2 := by ring
  have h2 : ‖Ur i‖ ^ 2 ≤ p * (h i + f) ^ ν * ‖u‖ ^ 2 :=
    (hres i hi).trans (by gcongr; exact hexp.trans hff)
  nlinarith

/-- The positive-side inputs on the crossing forest of one original piece (paper: the
expected square arriving at a first crossing is `≤ Γ‖u‖²`; each of the `≤ 2b_0+1` individual
branches costs `≤ Γ` times the arriving square (`K^η` bound); in each of the `≤ 2` restarted
intervals the next crossing costs `≤ ΓΘ^{2ϑ}` times it). The node values include the
probability of reaching the node. -/
def PositiveSide {κι : Type*} (F : CrossingForest κι) (b0 : ℕ) (Γ Θ ϑ M : ℝ) : Prop :=
  (∀ x ∈ F.nodes, 0 ≤ F.arrive x) ∧ F.genArrive 0 ≤ Γ * M ∧
  (∀ x ∈ F.nodes, F.hits x ≤ (2 * b0 + 1) * Γ * F.arrive x) ∧
  (∀ x ∈ F.nodes, ∑ y ∈ F.nodes.filter (fun y => 0 < F.gen y ∧ F.par y = x), F.arrive y ≤
    2 * Γ * Θ ^ (2 * ϑ) * F.arrive x)

/-- The hit/residual split of each target difference `U_i u`, with the Cauchy hit bound
`‖Uh_i‖² ≤ p h_i^ν S_i` (positive hit square `S_i`) and the rare-end residual
`‖Ur_i‖² ≤ p e^{−νA′Λ}‖u‖²`. -/
def HitSplit (s : Finset ι) (U Uh Ur : ι → E) (h S : ι → ℝ) (p ν A' Λ : ℝ) (u : E) : Prop :=
  (∀ i ∈ s, U i = Uh i + Ur i) ∧ (∀ i ∈ s, ‖Uh i‖ ^ 2 ≤ p * h i ^ ν * S i) ∧
  (∀ i ∈ s, ‖Ur i‖ ^ 2 ≤ p * exp (-(ν * (A' * Λ))) * ‖u‖ ^ 2)

/-- (H1) from the positive side and the hit/residual split, through the two-way recursion:
the indices of the word are grouped into `K` original pieces; the positive hit squares of the
targets of piece `k` are hits of that piece's crossing forest. With `2ΓΘ^{2ϑ} ≤ 1/2`,
`Q ≥ 8`, `A′ ≥ A_0 + 4`, `|s| ≤ e^Λ`, (H1) holds with constant
`2p(K·2(2b_0+1)Γ² + e^{−Λ})`. -/
theorem h1_of_positive {κι : Type*} (s : Finset ι) (U Uh Ur : ι → E) (h S : ι → ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i) (hS : ∀ i ∈ s, 0 ≤ S i)
    (piece : ι → ℕ) (K : ℕ) (hpiece : ∀ i ∈ s, piece i < K)
    (F : ℕ → CrossingForest κι) (b0 : ℕ)
    {p Γ Θ ϑ A0 A' Λ Q : ℝ} (u : E) (hp : 0 ≤ p) (hΓ : 0 ≤ Γ) (hΘ : 0 ≤ Θ)
    (hq : 2 * Γ * Θ ^ (2 * ϑ) ≤ 1/2)
    (hQ : 8 ≤ Q) (hA : A0 + 4 ≤ A') (hΛ : 0 ≤ Λ) (hcard : (s.card : ℝ) ≤ exp Λ)
    (hsplit : HitSplit s U Uh Ur h S p (nu Q) A' Λ u)
    (hside : ∀ k < K, PositiveSide (F k) b0 Γ Θ ϑ (‖u‖ ^ 2))
    (hassign : ∀ k < K, ∑ i ∈ s.filter (fun i => piece i = k), S i ≤
      ∑ x ∈ (F k).nodes, (F k).hits x) :
    H1Bound s U h (floorW A0 Λ) (nu Q) (2 * p * (K * (2 * (2 * b0 + 1) * Γ ^ 2) + exp (-Λ))) u := by
  have hq0 : 0 ≤ 2 * Γ * Θ ^ (2 * ϑ) := by positivity
  refine h1_of_split s U Uh Ur hsplit.1 h S hh hS piece K hpiece u hp hQ hA hΛ hcard
    hsplit.2.1 hsplit.2.2 ?_
  intro k hk
  obtain ⟨harr, hroot, hind, hkids⟩ := hside k hk
  refine (hassign k hk).trans ?_
  have := (F k).forest_total_half b0 hΓ (sq_nonneg ‖u‖) hq0 hq harr hroot hind hkids
  linarith

end H1

/-! ## (H2) and the numerical steps of the Reroll -/

section H2
variable {E : Type*} [SeminormedAddCommGroup E]
  {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

open CriticalCounting.ForecastSwap.LiftedPulse CriticalCounting.RawRowTrial in
/-- (H2): for raw prefixes `p : x ⇝ v` on the physical slot tree from a good start state with
pivot `x`, `Up t = U_p u` the lifted effect at a fixed `y` of deleting the pivot `v` of `t`
(retaining the inherited erasures and the common fixed restrictions),
`Σ_p P(p)‖U_p u‖² ≤ p(G(x,y) + e^{−AL})‖u‖²`, at every horizon. -/
def H2Bound (P : PortNumbering G d) (Up : Slot P → E) (s : HState V d) (hs : P.Good s)
    (y : V) (pp A L : ℝ) (u : E) : Prop :=
  ∀ n, raw (step P) (fun t => ‖Up t‖ ^ 2) n (start P s hs) ≤
    pp * (CriticalCounting.HardCore.Walk.green G d s.x y + exp (-(A * L))) * ‖u‖ ^ 2

end H2

/-- Reroll, first step: each ordinary term is at most `e^{4A_0Λ/Q}(h + f)` times its
normalized term. -/
theorem reroll_term {x h A0 Λ Q : ℝ} (hh : 0 ≤ h) (hQ : 8 ≤ Q) (hx : 0 ≤ x) :
    x ≤ exp (4 * A0 * Λ / Q) * (h + floorW A0 Λ) * (x / (h + floorW A0 Λ) ^ nu Q) := by
  have hpos : 0 < (h + floorW A0 Λ) ^ nu Q :=
    rpow_pos_of_pos (by linarith [floorW_pos A0 Λ]) _
  have hb := floor_rpow_le (A0 := A0) (Λ := Λ) hh (by linarith : (0:ℝ) < Q)
  rw [mul_div_assoc', le_div_iff₀ hpos]
  calc x * (h + floorW A0 Λ) ^ nu Q ≤ x * (exp (4 * A0 * Λ / Q) * (h + floorW A0 Λ)) :=
        mul_le_mul_of_nonneg_left hb hx
    _ = _ := by ring

/-- Reroll, floor absorption: the floor part of the converted bound over at most `n ≤ e^Λ`
units of raw prefix mass is `≤ e^{−AΛ}` once `A_0 ≥ 2A + 2` (`Q ≥ 8`, `A ≥ 0`). -/
theorem floor_absorb {n A A0 Λ Q : ℝ} (hQ : 8 ≤ Q) (hA0' : 0 ≤ A) (hA : 2 * A + 2 ≤ A0)
    (hΛ : 0 ≤ Λ) (hn : n ≤ exp Λ) :
    n * (exp (4 * A0 * Λ / Q) * floorW A0 Λ) ≤ exp (-(A * Λ)) := by
  have hν := half_le_nu hQ
  have hQ0 : 0 < Q := by linarith
  have heq : exp (4 * A0 * Λ / Q) * floorW A0 Λ = exp (-(nu Q * (A0 * Λ))) := by
    rw [floorW, ← exp_add]
    congr 1
    unfold nu
    field_simp
    ring
  rw [heq]
  have hA0 : 0 ≤ A0 * Λ := mul_nonneg (by linarith) hΛ
  have h2 : (1/2) * (A0 * Λ) ≤ nu Q * (A0 * Λ) := mul_le_mul_of_nonneg_right hν hA0
  calc n * exp (-(nu Q * (A0 * Λ))) ≤ exp Λ * exp (-((1/2) * (A0 * Λ))) :=
        mul_le_mul hn (exp_le_exp.mpr (by linarith)) (exp_pos _).le (exp_pos _).le
    _ = exp (Λ - (1/2) * (A0 * Λ)) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-(A * Λ)) := by
        apply exp_le_exp.mpr
        nlinarith

end CriticalCounting.HardCore.D2.Positive
