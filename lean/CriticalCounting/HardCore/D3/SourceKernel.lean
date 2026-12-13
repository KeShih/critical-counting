import CriticalCounting.HardCore.D3.Summation
import CriticalCounting.HardCore.Forecast.SlotPath
import CriticalCounting.HardCore.Walk.Visits.G1
import CriticalCounting.HardCore.Walk.GreenCut
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The source and remote costs of step 9: (U23), the kernel-tail telescope, the exponents

Paper (App. D.3, "Summation", lines ~1490–1512):

> For the fixed-length simple kernel one has  G G_j ≤ C log(2n) G.            (U23)
> … For q = 2/r the entrywise power satisfies G(G^{[q]}_{≤2W+R}) ≤ p(1+2W+R)^{2−q} G …
> Thus summing H_{pt}^q over p, χ, t costs p(1+2W+R)^{2−q} by dropping restrictions and using
> G s̄_0. Hölder with (U15) bounds the hit term by p(1+2W+R)^{r−1} ≤ p.

and the dependency audit, step 9: "(U23) and the kernel tail telescope bound the source cost
via n^{2−2/r} ≤ e^4, r = 1+2/P. Pay the remote outer score tail before projecting:
M = ⌈A(R+1)⌉ ordinary (G2) blocks pay e^{−MΛ}, overcoming the crude lifted whole-symbol bound
with A ≥ 2C_cr + 4."

We follow the refereed route of the Dot note `D3-U14-final-summation` §1 (a one-line tail-power
inequality instead of dyadic length bins).

Main results.
* `pow_sub_pow_le`, `tail_power`: for `q ≥ 1` and a nonnegative sequence with tails
  `T_j ≤ c/(1+j)`, `T_0^q ≤ q c^{q−1} Σ_j (1+j)^{1−q} g_j` (the kernel-tail telescope).
* `green_tail`: the (G1) pointwise cap `G_j ≤ C_pt/(j+1)²` (proved unconditionally in
  `Walk.Visits.G1_unconditional`) gives tails `≤ 2C_pt/(1+j)`.
* `U23` (a `Prop`, not proved here: the fixed-length first-intersection cut of the geometry
  lane) and `source_conv`: `U23 C₂₃ ⇒ G G^{[q]} ≤ q(2C_pt)^{q−1} C₂₃ n^{2−q} H_n · G`, entrywise.
* `hitSum_of_green`: the hit input `HitSum` of `Summation` on the actual raw slot tree, from
  the pointwise domination `Hs ≤ c_h·G(a_t, v)` of the (U20) source charge by the ambient
  Green function from the launch site to the tested vertex, with bound
  `c_h^q · C_src · sup_x (G s̄₀)(x)` (`s̄₀` the launch intensity).
* `two_sub_q`, `npow_two_sub_q`, `npow_r_sub_one`: `2 − 2/r = 4/(P+2)`, `n^{2−2/r} ≤ e⁴` and
  `n^{r−1} ≤ e²` for `r = 1+2/P`, `log n ≤ P`.
* `remote_tail`: `κn e^{−⌈A(R+1)⌉Λ}·(C e^{C_cr(R+1)Λ})² ≤ κn C² e^{−4(R+1)Λ}` for
  `A ≥ 2C_cr + 4`.

Deviations. `U23` is stated, not proved. The hit sum uses the ambient Green function
(dropping the residual-graph and length restrictions, as the paper does); the identification
`H_{pt} ≤ G(a_t, v)` of the physical (U20) charge is the hypothesis `hdom`.

Review note (adversarial referee, 2026-12-13). Unconditional: `tail_power`, `green_tail`,
`harmonic_power` and the exponent lemmas. `source_conv` and `hitSum_of_U23` are conditional on the
open Prop `U23` (a faithful statement of `GG_j ≤ C₂₃G`) and on `hdom`, `hA`. `remote_tail` is
scalar arithmetic only; nothing derives `Remote` from it, and the probabilistic setting in its
docstring is not proved.
-/

noncomputable section

open Finset Real

namespace CriticalCounting.HardCore.D3

section Scalar

/-- Tangent-line (Bernoulli) bound for `x ↦ x^q`, `q ≥ 1`. -/
theorem pow_sub_pow_le {a b q : ℝ} (hq : 1 ≤ q) (hb : 0 ≤ b) (hab : b ≤ a) :
    a ^ q - b ^ q ≤ q * a ^ (q - 1) * (a - b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have ha : 0 < a := hb.trans_lt hlt
  have hs : -1 ≤ b / a - 1 := by
    have := div_nonneg hb ha.le; linarith
  have hB := one_add_mul_self_le_rpow_one_add hs hq
  rw [show 1 + (b / a - 1) = b / a by ring, div_rpow hb ha.le] at hB
  have haq : 0 < a ^ q := rpow_pos_of_pos ha q
  have hsplit : a ^ q = a ^ (q - 1) * a := by
    rw [← rpow_add_one ha.ne']; ring_nf
  rw [le_div_iff₀ haq] at hB
  have : a ^ q * (q * (b / a - 1)) = q * a ^ (q - 1) * (b - a) := by
    rw [hsplit]; field_simp
  nlinarith

/-- **Kernel-tail telescope.** With tails `T_j = Σ_{j ≤ k < n} g_k ≤ c/(1+j)`,
`(Σ_{k<n} g_k)^q ≤ q c^{q−1} Σ_{j<n} (1+j)^{1−q} g_j` for `q ≥ 1`. -/
theorem tail_power (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (n : ℕ) {c q : ℝ} (hc : 0 < c)
    (hq : 1 ≤ q) (hT : ∀ j, j < n → ∑ k ∈ Ico j n, g k ≤ c / ((j : ℝ) + 1)) :
    (∑ k ∈ range n, g k) ^ q ≤
      q * c ^ (q - 1) * ∑ j ∈ range n, ((j : ℝ) + 1) ^ (1 - q) * g j := by
  set T : ℕ → ℝ := fun j => ∑ k ∈ Ico j n, g k
  have hT0 : T 0 = ∑ k ∈ range n, g k := by
    show ∑ k ∈ Ico 0 n, g k = _
    rw [Nat.Ico_zero_eq_range]
  have hTn : T n = 0 := by simp [T]
  have hTnn (j : ℕ) : 0 ≤ T j := sum_nonneg fun k _ => hg k
  have hstep (j : ℕ) (hj : j < n) : T j = g j + T (j+1) := by
    simp only [T]; rw [sum_eq_sum_Ico_succ_bot hj]
  have hq0 : (0:ℝ) < q := by linarith
  have htel : (T 0) ^ q = ∑ j ∈ range n, ((T j) ^ q - (T (j+1)) ^ q) := by
    rw [sum_range_sub', hTn, zero_rpow hq0.ne', sub_zero]
  rw [← hT0, htel, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have h1 := pow_sub_pow_le (a := T j) hq (hTnn (j+1)) (by rw [hstep j hj']; linarith [hg j])
  rw [show T j - T (j+1) = g j by rw [hstep j hj']; ring] at h1
  refine h1.trans ?_
  have hj1 : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have hpow : T j ^ (q - 1) ≤ c ^ (q - 1) * ((j:ℝ) + 1) ^ (1 - q) := by
    calc T j ^ (q - 1) ≤ (c / ((j:ℝ) + 1)) ^ (q - 1) :=
          rpow_le_rpow (hTnn j) (hT j hj') (by linarith)
      _ = c ^ (q - 1) * ((j:ℝ) + 1) ^ (1 - q) := by
          rw [div_rpow hc.le hj1.le, div_eq_mul_inv, ← rpow_neg hj1.le, neg_sub]
  have := mul_le_mul_of_nonneg_right hpow (hg j)
  have := mul_le_mul_of_nonneg_left this hq0.le
  nlinarith

/-- `Σ_{j ≤ k < n} 1/(k+1)² ≤ 2/(j+1)`. -/
theorem inv_sq_tail (j n : ℕ) :
    ∑ k ∈ Ico j n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 / ((j : ℝ) + 1) := by
  have key : ∀ n, j + 1 ≤ n →
      ∑ k ∈ Ico j n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 / ((j : ℝ) + 1) - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Nat.Ico_succ_singleton, sum_singleton]
      push_cast
      have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    | succ n hn ih =>
      rw [sum_Ico_succ_top (by omega), ]
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hbd : 1 / ((n:ℝ) + 1) ^ 2 ≤ 1 / (n:ℝ) - 1 / ((n:ℝ) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
  rcases Nat.lt_or_ge j n with h | h
  · refine (key n h).trans ?_
    have : 0 ≤ 1 / (n:ℝ) := by positivity
    linarith
  · rw [Ico_eq_empty_of_le h, sum_empty]; positivity

/-- `Σ_{j<n} (1+j)^{1−q} ≤ n^{2−q} H_n` for `q ≤ 2`. -/
theorem harmonic_power (n : ℕ) {q : ℝ} (hq : q ≤ 2) :
    ∑ j ∈ range n, ((j : ℝ) + 1) ^ (1 - q) ≤
      (n : ℝ) ^ (2 - q) * ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj1 : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have hjn : (j:ℝ) + 1 ≤ n := by exact_mod_cast (mem_range.mp hj)
  have e : ((j:ℝ) + 1) ^ (1 - q) = ((j:ℝ) + 1) ^ (2 - q) * (1 / ((j:ℝ) + 1)) := by
    rw [show (1 - q) = (2 - q) + (-1) by ring, rpow_add hj1, rpow_neg_one, one_div]
  rw [e]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hj1.le hjn (by linarith)) (by positivity)

/-- `2 − 2/r = 4/(P+2)` for `r = 1 + 2/P`. -/
theorem two_sub_q {P : ℝ} (hP : 0 < P) : 2 - 2 / (1 + 2 / P) = 4 / (P + 2) := by
  field_simp
  ring

theorem rpow_le_exp_of_log {x e K : ℝ} (hx : 0 < x) (h : e * log x ≤ K) : x ^ e ≤ exp K := by
  rw [rpow_def_of_pos hx, exp_le_exp, mul_comm]; exact h

/-- **`n^{2−2/r} ≤ e⁴`** for `r = 1+2/P` and `log n ≤ P + 2`. -/
theorem npow_two_sub_q {n P : ℝ} (hn : 1 ≤ n) (hP : 0 < P) (hlog : log n ≤ P + 2) :
    n ^ (2 - 2 / (1 + 2 / P)) ≤ exp 4 := by
  rw [two_sub_q hP]
  refine rpow_le_exp_of_log (by linarith) ?_
  have hl : 0 ≤ log n := log_nonneg hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- **`n^{r−1} ≤ e²`** for `r = 1+2/P` and `log n ≤ P`. -/
theorem npow_r_sub_one {n P : ℝ} (hn : 1 ≤ n) (hP : 0 < P) (hlog : log n ≤ P) :
    n ^ ((1 + 2 / P) - 1) ≤ exp 2 := by
  refine rpow_le_exp_of_log (by linarith) ?_
  rw [show (1 + 2 / P) - 1 = 2 / P by ring, div_mul_eq_mul_div, div_le_iff₀ hP]
  have hl : 0 ≤ log n := log_nonneg hn
  nlinarith

/-- **Remote outer score tail.** `M = ⌈A(R+1)⌉` complete (G2) blocks, each of conditional
probability at most `e^{−Λ}`, have raw mass `≤ κn e^{−MΛ}`; this pays the squared crude
whole-difference bound `C e^{C_cr(R+1)Λ}` when `A ≥ 2C_cr + 4`. -/
theorem remote_tail {A Ccr Λ C κn : ℝ} {R : ℕ} (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κn)
    (hA : 2 * Ccr + 4 ≤ A) :
    κn * exp (-(⌈A * ((R:ℝ) + 1)⌉ : ℝ) * Λ) * (C * exp (Ccr * ((R:ℝ) + 1) * Λ)) ^ 2 ≤
      κn * C ^ 2 * exp (-(4 * ((R:ℝ) + 1) * Λ)) := by
  have hR : (0:ℝ) ≤ (R:ℝ) + 1 := by positivity
  have hc : A * ((R:ℝ) + 1) ≤ (⌈A * ((R:ℝ) + 1)⌉ : ℝ) := Int.le_ceil _
  have he : exp (-(⌈A * ((R:ℝ) + 1)⌉ : ℝ) * Λ) * exp (Ccr * ((R:ℝ) + 1) * Λ) ^ 2 ≤
      exp (-(4 * ((R:ℝ) + 1) * Λ)) := by
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    have h1 : A * ((R:ℝ) + 1) * Λ ≤ (⌈A * ((R:ℝ) + 1)⌉ : ℝ) * Λ :=
      mul_le_mul_of_nonneg_right hc hΛ
    have h2 : (2 * Ccr + 4) * ((R:ℝ) + 1) * Λ ≤ A * ((R:ℝ) + 1) * Λ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hR) hΛ
    nlinarith
  calc κn * exp (-(⌈A * ((R:ℝ) + 1)⌉ : ℝ) * Λ) * (C * exp (Ccr * ((R:ℝ) + 1) * Λ)) ^ 2
      = κn * C ^ 2 * (exp (-(⌈A * ((R:ℝ) + 1)⌉ : ℝ) * Λ) *
          exp (Ccr * ((R:ℝ) + 1) * Λ) ^ 2) := by ring
    _ ≤ κn * C ^ 2 * exp (-(4 * ((R:ℝ) + 1) * Λ)) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg hκ (sq_nonneg C))

end Scalar

section Green

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

open CriticalCounting.HardCore.Walk

variable (G d) in
/-- **(U23)** for the fixed-length simple kernel: `G G_j ≤ C₂₃ G` entrywise, uniformly in `j`.
(Paper: `C₂₃ = C log(2n)`; the Dot note derives `C₂₃ = 2 C_row C_pt H_n` from (G1) and the
first-intersection cut.) Not proved here. -/
def U23 (C23 : ℝ) : Prop :=
  ∀ (j : ℕ) (x a : V), ∑ z, green G d x z * greenJ G d j z a ≤ C23 * green G d x a

/-- Tails of the simple kernels from the (G1) pointwise cap. -/
theorem green_tail {Cpt : ℝ} (hcap : ∀ j x y, greenJ G d j x y ≤ Cpt / ((j:ℝ) + 1) ^ 2)
    (y v : V) (j : ℕ) :
    ∑ k ∈ Ico j (Fintype.card V), greenJ G d k y v ≤ 2 * Cpt / ((j:ℝ) + 1) := by
  have hC : 0 ≤ Cpt := by
    have h := (greenJ_nonneg (G := G) (d := d) 0 y v).trans (hcap 0 y v)
    simpa using h
  calc ∑ k ∈ Ico j (Fintype.card V), greenJ G d k y v
      ≤ ∑ k ∈ Ico j (Fintype.card V), Cpt * (1 / ((k:ℝ) + 1) ^ 2) :=
        sum_le_sum fun k _ => by rw [mul_one_div]; exact hcap k y v
    _ = Cpt * ∑ k ∈ Ico j (Fintype.card V), 1 / ((k:ℝ) + 1) ^ 2 := by rw [mul_sum]
    _ ≤ Cpt * (2 / ((j:ℝ) + 1)) := mul_le_mul_of_nonneg_left (inv_sq_tail j _) hC
    _ = 2 * Cpt / ((j:ℝ) + 1) := by ring

/-- The entrywise power of the Green function by the kernel-tail telescope. -/
theorem green_pow {Cpt : ℝ} (hCpt : 0 < Cpt)
    (hcap : ∀ j x y, greenJ G d j x y ≤ Cpt / ((j:ℝ) + 1) ^ 2) {q : ℝ} (hq : 1 ≤ q) (y v : V) :
    green G d y v ^ q ≤ q * (2 * Cpt) ^ (q - 1) *
      ∑ j ∈ range (Fintype.card V), ((j:ℝ) + 1) ^ (1 - q) * greenJ G d j y v := by
  refine tail_power (fun j => greenJ G d j y v) (fun j => greenJ_nonneg j y v) _
    (by positivity) hq fun j _ => ?_
  have := green_tail (G := G) (d := d) hcap y v j
  rwa [mul_div_assoc] at this ⊢

/-- **Source convolution (2) of the Dot note.** `(G G^{[q]})(x,v) ≤ C_src G(x,v)` with
`C_src = q(2C_pt)^{q−1} C₂₃ n^{2−q} H_n`, for `1 ≤ q ≤ 2`. -/
theorem source_conv {Cpt C23 : ℝ} (hCpt : 0 < Cpt) (hC23 : 0 ≤ C23)
    (hcap : ∀ j x y, greenJ G d j x y ≤ Cpt / ((j:ℝ) + 1) ^ 2) (h23 : U23 G d C23)
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (x v : V) :
    ∑ a, green G d x a * green G d a v ^ q ≤
      q * (2 * Cpt) ^ (q - 1) * C23 * ((Fintype.card V : ℝ) ^ (2 - q) *
        ∑ j ∈ range (Fintype.card V), 1 / ((j:ℝ) + 1)) * green G d x v := by
  set K := q * (2 * Cpt) ^ (q - 1)
  have hK : 0 ≤ K := by positivity
  have hw (j : ℕ) : 0 ≤ ((j:ℝ) + 1) ^ (1 - q) := by positivity
  calc ∑ a, green G d x a * green G d a v ^ q
      ≤ ∑ a, green G d x a * (K * ∑ j ∈ range (Fintype.card V),
          ((j:ℝ) + 1) ^ (1 - q) * greenJ G d j a v) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (green_pow hCpt hcap hq1 a v)
          (green_nonneg x a)
    _ = K * ∑ j ∈ range (Fintype.card V), ((j:ℝ) + 1) ^ (1 - q) *
          ∑ a, green G d x a * greenJ G d j a v := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
    _ ≤ K * ∑ j ∈ range (Fintype.card V), ((j:ℝ) + 1) ^ (1 - q) * (C23 * green G d x v) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h23 j x v) (hw j)) hK
    _ = K * C23 * green G d x v * ∑ j ∈ range (Fintype.card V), ((j:ℝ) + 1) ^ (1 - q) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => by ring
    _ ≤ K * C23 * green G d x v * ((Fintype.card V : ℝ) ^ (2 - q) *
          ∑ j ∈ range (Fintype.card V), 1 / ((j:ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (harmonic_power _ hq2)
          (mul_nonneg (mul_nonneg hK hC23) (green_nonneg x v))
    _ = _ := by ring

end Green

section HitSum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

open CriticalCounting.HardCore.Walk CriticalCounting.ForecastSwap.LiftedPulse
  CriticalCounting.RawRowTrial

variable {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)] {ι : Type*} [Fintype ι]

/-- Ambient Green function from an optional launch site. -/
def launchGreen (o : Option V) (v : V) : ℝ := match o with
  | none => 0
  | some y => green G d y v

theorem launchGreen_nonneg (o : Option V) (v : V) : 0 ≤ launchGreen (G := G) (d := d) o v := by
  cases o <;> simp [launchGreen, green_nonneg]

/-- **The hit sum.** If the (U20) source charge of every launch is dominated by the ambient
Green function from its launch site to the tested vertex, `Hs ≤ c_h·G(a_k, v)`, then on the
actual raw slot tree, at every start and horizon,
`Σ_p P(p) ∫ Σ_k Hs^q dχ ≤ c_h^q · C_src · sup_x (G s̄₀)(x)`. -/
theorem hitSum_of_green (hinj : P.PortInj) {μ : ∀ j, Ω j → ℝ} (hμ : ∀ j a, 0 ≤ μ j a)
    (launch : ∀ j, Ω j → ι → Option V) (Hs : Slot P → ∀ j, Ω j → ι → ℝ)
    {r ch Csrc Amax : ℝ} (hr0 : 0 < r) (hch : 0 ≤ ch) (hCsrc : 0 ≤ Csrc)
    (hH : ∀ t j a i, 0 ≤ Hs t j a i)
    (hdead : ∀ t : Slot P, t.val = none → ∀ j a i, Hs t j a i = 0)
    (hdom : ∀ (t : Slot P) st, t.val = some st → ∀ j a i,
      Hs t j a i ≤ ch * launchGreen (G := G) (d := d) (launch j a i) st.x)
    (hsrc : ∀ x y : V, ∑ a, green G d x a * green G d a y ^ (2 / r) ≤ Csrc * green G d x y)
    (hA : ∀ x : V, ∑ j, ∑ a, μ j a * ∑ i,
      launchGreen (G := G) (d := d) (launch j a i) x ≤ Amax)
    (hAmax : 0 ≤ Amax) (n : ℕ) (s : Slot P) :
    HitSum (step P) μ Hs r n s (ch ^ (2 / r) * Csrc * Amax) := by
  set q := 2 / r
  have hq0 : 0 < q := by positivity
  let f : V → ℝ := fun v => ch ^ q * ∑ j, ∑ a, μ j a * ∑ i,
    launchGreen (G := G) (d := d) (launch j a i) v ^ q
  have hf (v : V) : 0 ≤ f v := mul_nonneg (rpow_nonneg hch q) (sum_nonneg fun j _ =>
    sum_nonneg fun a _ => mul_nonneg (hμ j a) (sum_nonneg fun i _ =>
      rpow_nonneg (launchGreen_nonneg _ _) q))
  have hpt (t : Slot P) : dens μ (fun t j a i => Hs t j a i ^ q) t ≤ collect P f t := by
    cases ht : t.val with
    | none =>
      have : dens μ (fun t j a i => Hs t j a i ^ q) t = 0 := by
        simp [dens, hdead t ht, zero_rpow hq0.ne']
      rw [this]; simp [collect, ht]
    | some st =>
      rw [show collect P f t = f st.x by simp [collect, ht]]
      simp only [f, dens]
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      calc μ j a * ∑ i, Hs t j a i ^ q
          ≤ μ j a * ∑ i, ch ^ q * launchGreen (G := G) (d := d) (launch j a i) st.x ^ q := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (hμ j a)
            rw [← mul_rpow hch (launchGreen_nonneg _ _)]
            exact rpow_le_rpow (hH t j a i) (hdom t st ht j a i) hq0.le
        _ = ch ^ q * (μ j a * ∑ i, launchGreen (G := G) (d := d) (launch j a i) st.x ^ q) := by
            rw [← mul_sum]; ring
  have hg (x : V) : ∑ y, green G d x y * f y ≤ ch ^ q * Csrc * Amax := by
    have h1 : ∑ y, green G d x y * f y = ch ^ q * ∑ j, ∑ a, μ j a * ∑ i,
        ∑ y, green G d x y * launchGreen (G := G) (d := d) (launch j a i) y ^ q := by
      simp only [f, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
    have h2 (o : Option V) : ∑ y, green G d x y * launchGreen (G := G) (d := d) o y ^ q ≤
        Csrc * launchGreen (G := G) (d := d) o x := by
      cases o with
      | none => simp [launchGreen, zero_rpow hq0.ne']
      | some z =>
        simp only [launchGreen]
        rw [green_symm z x]
        exact Eq.trans_le (sum_congr rfl fun y _ => by rw [green_symm z y]) (hsrc x z)
    rw [h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hch q)
    calc ∑ j, ∑ a, μ j a * ∑ i, ∑ y, green G d x y *
          launchGreen (G := G) (d := d) (launch j a i) y ^ q
        ≤ ∑ j, ∑ a, μ j a * ∑ i, Csrc * launchGreen (G := G) (d := d) (launch j a i) x :=
          sum_le_sum fun j _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun i _ => h2 _) (hμ j a)
      _ = Csrc * ∑ j, ∑ a, μ j a * ∑ i, launchGreen (G := G) (d := d) (launch j a i) x := by
          simp only [mul_sum]
          refine sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
            sum_congr rfl fun i _ => by ring
      _ ≤ Csrc * Amax := mul_le_mul_of_nonneg_left (hA x) hCsrc
  exact (raw_mono (step P) hpt n s).trans (raw_collect_uniform P hinj f hf
    (by positivity) hg n s)

/-- The (G1) pointwise constant, made positive. -/
def capConst (d : ℕ) : ℝ :=
  max (Walk.g1Const d (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) 242) 1

theorem capConst_pos (d : ℕ) : 0 < capConst d := lt_of_lt_of_le one_pos (le_max_right _ _)

/-- The source constant `C_src = q(2C_pt)^{q−1} C₂₃ n^{2−q} H_n` at `q = 2/r`. -/
def srcConst (V : Type*) [Fintype V] (d : ℕ) (C23 r : ℝ) : ℝ :=
  (2 / r) * (2 * capConst d) ^ (2 / r - 1) * C23 *
    ((Fintype.card V : ℝ) ^ (2 - 2 / r) * ∑ j ∈ range (Fintype.card V), 1 / ((j:ℝ) + 1))

/-- **Hit sum from (U23).** For graphs of maximum degree `≤ d+1` (where (G1) is proved),
(U23) gives the hit input of the summation with `𝓗 = c_h^{2/r} · C_src · sup_x (G s̄₀)(x)`,
for every `1 ≤ r ≤ 2`. -/
theorem hitSum_of_U23 (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : P.PortInj)
    {μ : ∀ j, Ω j → ℝ} (hμ : ∀ j a, 0 ≤ μ j a)
    (launch : ∀ j, Ω j → ι → Option V) (Hs : Slot P → ∀ j, Ω j → ι → ℝ)
    {r ch C23 Amax : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hch : 0 ≤ ch) (hC23 : 0 ≤ C23)
    (h23 : U23 G d C23)
    (hH : ∀ t j a i, 0 ≤ Hs t j a i)
    (hdead : ∀ t : Slot P, t.val = none → ∀ j a i, Hs t j a i = 0)
    (hdom : ∀ (t : Slot P) st, t.val = some st → ∀ j a i,
      Hs t j a i ≤ ch * launchGreen (G := G) (d := d) (launch j a i) st.x)
    (hA : ∀ x : V, ∑ j, ∑ a, μ j a * ∑ i,
      launchGreen (G := G) (d := d) (launch j a i) x ≤ Amax)
    (hAmax : 0 ≤ Amax) (n : ℕ) (s : Slot P) :
    HitSum (step P) μ Hs r n s (ch ^ (2 / r) * srcConst V d C23 r * Amax) := by
  have hr0 : 0 < r := by linarith
  have hq1 : 1 ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
  have hq2 : 2 / r ≤ 2 := by rw [div_le_iff₀ hr0]; linarith
  have hcap : ∀ j x y, greenJ G d j x y ≤ capConst d / ((j:ℝ) + 1) ^ 2 := fun j x y =>
    ((Walk.Visits.G1_unconditional hd hdeg).2.1 j x y).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsrc : ∀ x y : V, ∑ a, green G d x a * green G d a y ^ (2 / r) ≤
      srcConst V d C23 r * green G d x y := fun x y =>
    source_conv (capConst_pos d) hC23 hcap h23 hq1 hq2 x y
  have hS : 0 ≤ srcConst V d C23 r := by
    unfold srcConst
    have := capConst_pos d
    positivity
  exact hitSum_of_green P hinj hμ launch Hs hr0 hch hS hH hdead hdom hsrc hA hAmax n s

end HitSum

end CriticalCounting.HardCore.D3
