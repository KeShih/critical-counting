import CriticalCounting.Walks.HardCore.Accept
import CriticalCounting.HardCore.Main

/-!
# Walks/HardCore/AcceptProduct: clipped top ratios and the deletion product

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3
(before (3.1)) and §3.3, "Why acceptance is sufficient":

> The top vertex may have `Δ` children. Use its inverse vacancy probability
> `1 + λ ∏_i sech² y_i` just once per vertex deletion. These ratios telescope to the partition
> function.

> At the directed root the live law has one atom of mass one. Project the resulting angle
> estimates onto `[0, 2]`. Compute the top ratio within `θ`, project it onto `[1, 1 + λ]` and
> multiply the ratios exactly. Each partial derivative of the log of the top ratio has modulus at
> most two. The total log error is at most `n(2ΔH + 1)θ ≤ ε/2`, sufficient for relative error `ε`.

with `θ = ε/(16Δ(n+2)²)` and `H = n + 1` (§3.3).

## Formalization

* `clipTo a b x = max a (min x b)` (computable on any linear order; `clipTo_ratCast` for `ℚ → ℝ`);
  `abs_clipTo_sub_le`: projection onto an interval containing `y` does not increase `|x − y|`.
* `ratioProd ρ l S`: the product of the ratios `ρ(S, v)` along the deletion steps of the vertex
  list `l` (computable over any commutative monoid, `ratioProd_ratCast`).
* `delFactor_mem`: the exact ratio `1 + λ ∏ sech² y_i` lies in `[1, 1 + λ]` for every real `y`.
* `abs_log_ratioProd_sub_le`: if every port angle estimate is within `η` of the true angle and every
  ratio `ρ ≥ 1` is within `θ` of `1 + λ ∏ sech² ŷ_i` of the estimates, then
  `|log Ẑ − log Z| ≤ n (2Δη + θ)` (`Δ = d + 1` ports per deletion).
* `abs_log_ratioProd_clip_le`: the same for the ratios projected onto `[1, 1 + λ]`.
* `ratioProd_rel_err` (**the form needed by the final assembly**): with `θ = ε/(16Δ(n+2)²)`,
  angle errors `≤ Hθ` (`H ≤ n + 1`) and top-ratio errors `≤ θ`, the product `Ẑ` of the projected
  ratios satisfies `|log Ẑ − log Z| ≤ ε/2` and `|Ẑ/Z − 1| ≤ ε`.
* `thetaPar` (`θ = ε/(16Δ(n+2)²)`), its computable rational form `thetaParQ` (`thetaParQ_cast`),
  and `total_log_err_le`: `n(2ΔH + 1)θ ≤ ε/2` for `H ≤ n + 1`.
* `rootEst`, `hardcore_accuracy_of_accept` (**end-to-end accuracy on acceptance**): if for every
  directed root met by the algorithm the predictions pass every level (`LevelPass`, with the
  paper's parameters) and the port angle is the root prediction projected onto `[0, 2]`, then
  `|Ẑ/Z − 1| ≤ ε`, assuming (3.9) for subprobability weights (`CheckBoundSub d m τ`, HC-check);
  `hardcore_accuracy_of_accept_orderOK`: the same with (3.9) discharged from the paper's order
  condition `OrderOK m τ` by HC-check's `checkBound_sub` (no (3.9) hypothesis left).

## Deviations

* The paper's sequence of deletions is an arbitrary duplicate-free list `l` of all vertices;
  `Z = hcZ G λ_c univ`.  Port angles are indexed by the `Δ = d + 1` ports of the deleted vertex
  (missing ports and erased neighbours have angle `0`, as in `HardCore/Main.lean`).
* "Compute the top ratio within `θ`" is a hypothesis `|ρ̂ − (1 + λ ∏ sech² ŷ_i)| ≤ θ` (the rational
  evaluation is another lane's).  The angle estimates `ŷ` need not lie in `[0, 2]` for the bound;
  the projection onto `[0, 2]` is used only to transfer the root error (`abs_clipTo_sub_le`).
* The bound is proved in the sharper form `n(2Δη + θ)`; the paper's `n(2ΔH + 1)θ` is the case
  `η = Hθ`.
* Relative error: `|Ẑ/Z − 1| ≤ e^{ε/2} − 1 ≤ ε` uses `ε ≤ 1` (the paper: `0 < ε < 1`).
* (3.9) enters as `CheckBoundSub d m τ` (the shared `CheckBound` of `Rows.lean` plus the mass
  condition `∑ ω ≤ 1`).  The shared `CheckBound` itself is false for every `d ≥ 2`, `m`, `τ ≥ 0`
  (`CheckCounter.lean`); an earlier version of this file assumed it, which made the end-to-end
  theorem vacuous.  See the module docstring of `Accept.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-! ### Projection onto an interval -/

/-- Projection onto `[a, b]`: `max a (min x b)`. -/
def clipTo {α : Type*} [LinearOrder α] (a b x : α) : α := max a (min x b)

lemma clipTo_ratCast (a b x : ℚ) : ((clipTo a b x : ℚ) : ℝ) = clipTo (a : ℝ) b x := by
  simp only [clipTo, Rat.cast_max, Rat.cast_min]

lemma clipTo_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : a ≤ clipTo a b x ∧ clipTo a b x ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

lemma clipTo_of_mem {a b x : ℝ} (h : a ≤ x ∧ x ≤ b) : clipTo a b x = x := by
  unfold clipTo; rw [min_eq_left h.2, max_eq_right h.1]

/-- Projection onto an interval containing `y` does not increase the distance to `y`. -/
lemma abs_clipTo_sub_le {a b y : ℝ} (hy : a ≤ y ∧ y ≤ b) (x : ℝ) :
    |clipTo a b x - y| ≤ |x - y| := by
  unfold clipTo
  rcases le_total x b with hxb | hxb
  · rw [min_eq_left hxb]
    rcases le_total a x with hax | hax
    · rw [max_eq_right hax]
    · rw [max_eq_left hax, abs_of_nonpos (by linarith : a - y ≤ 0),
        abs_of_nonpos (by linarith : x - y ≤ 0)]
      linarith
  · rw [min_eq_right hxb, max_eq_right (hy.1.trans hy.2), abs_of_nonneg (by linarith : 0 ≤ b - y),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    linarith

/-! ### Products of ratios along the deletion steps -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The product of the ratios `ρ(S, v)` along the deletion steps of `l` from the alive set `S`. -/
def ratioProd {M : Type*} [CommMonoid M] (ρ : Finset V → V → M) : List V → Finset V → M
  | [], _ => 1
  | v :: l, S => ρ S v * ratioProd ρ l (S.erase v)

lemma ratioProd_ratCast (ρ : Finset V → V → ℚ) (l : List V) (S : Finset V) :
    ((ratioProd ρ l S : ℚ) : ℝ) = ratioProd (fun S v => (ρ S v : ℝ)) l S := by
  induction l generalizing S with
  | nil => simp [ratioProd]
  | cons v l ih => simp only [ratioProd, Rat.cast_mul, ih]

lemma ratioProd_pos (ρ : Finset V → V → ℝ) (l : List V) (S : Finset V)
    (h : ∀ p ∈ steps l S, 0 < ρ p.1 p.2) : 0 < ratioProd ρ l S := by
  induction l generalizing S with
  | nil => simp [ratioProd]
  | cons v l ih =>
    simp only [ratioProd]
    exact mul_pos (h (S, v) (by simp [steps])) (ih _ fun p hp => h p (by simp [steps, hp]))

/-- The exact ratio `1 + λ ∏ sech² y_i` lies in `[1, 1 + λ]`. -/
lemma delFactor_mem {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} (y : Fin k → ℝ) :
    1 ≤ delFactor lam y ∧ delFactor lam y ≤ 1 + lam := by
  unfold delFactor
  have h0 := prod_sech_pos y
  have h1 := prod_sech_le_one y
  have h2 : (∏ i, (cosh (y i))⁻¹) ^ 2 ≤ 1 := by nlinarith
  constructor
  · have : 0 ≤ lam * (∏ i, (cosh (y i))⁻¹) ^ 2 := by positivity
    linarith
  · nlinarith

/-- `|log a − log b| ≤ |a − b|` for `a, b ≥ 1`. -/
lemma abs_log_sub_log_le_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |log a - log b| ≤ |a - b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : log a - log b ≤ (a - b) / b := by
    rw [← log_div ha0.ne' hb0.ne']
    have := log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [sub_div, div_self hb0.ne'] at *; exact this
  have h2 : log b - log a ≤ (b - a) / a := by
    rw [← log_div hb0.ne' ha0.ne']
    have := log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [sub_div, div_self ha0.ne'] at *; exact this
  have h3 : (a - b) / b ≤ |a - b| := by
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (by linarith), div_le_iff₀ hb0]; nlinarith
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hb0.le).trans (abs_nonneg _)
  have h4 : (b - a) / a ≤ |a - b| := by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (by linarith), div_le_iff₀ ha0]; nlinarith
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le).trans (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

/-- One deletion step: `|log ρ − log(1 + λ∏ sech² y_i)| ≤ θ + 2 Σ_i |ŷ_i − y_i|` when `ρ ≥ 1` is
within `θ` of `1 + λ∏ sech² ŷ_i`. -/
lemma abs_log_step_le {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ} (y yh : Fin k → ℝ) {ρ θ η : ℝ}
    (hρ1 : 1 ≤ ρ) (hρ : |ρ - delFactor lam yh| ≤ θ) (hy : ∀ i, |yh i - y i| ≤ η) :
    |log ρ - log (delFactor lam y)| ≤ θ + 2 * k * η := by
  have h1 := abs_log_sub_log_le_of_one_le hρ1 (delFactor_mem hlam yh).1
  have h2 := log_factor_lipschitz hlam y yh
  have h3 : ∑ i, |yh i - y i| ≤ k * η := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin k))) => hy i
    simpa using this
  calc |log ρ - log (delFactor lam y)|
      ≤ |log ρ - log (delFactor lam yh)| + |log (delFactor lam yh) - log (delFactor lam y)| :=
        abs_sub_le _ _ _
    _ ≤ θ + 2 * (k * η) := add_le_add (h1.trans hρ) (h2.trans (by linarith))
    _ = θ + 2 * k * η := by ring

lemma abs_log_ratioProd_sub_hcEstimate_le {lam : ℝ} (hlam : 0 ≤ lam)
    (est est' : Finset V → V → Fin (d + 1) → ℝ) (ρ : Finset V → V → ℝ) {η θ : ℝ}
    (l : List V) (S : Finset V)
    (hest : ∀ p ∈ steps l S, ∀ i, |est p.1 p.2 i - est' p.1 p.2 i| ≤ η)
    (hρ1 : ∀ p ∈ steps l S, 1 ≤ ρ p.1 p.2)
    (hρ : ∀ p ∈ steps l S, |ρ p.1 p.2 - delFactor lam (est p.1 p.2)| ≤ θ) :
    |log (ratioProd ρ l S) - log (hcEstimate lam est' l S)|
      ≤ l.length * (θ + 2 * (d + 1) * η) := by
  induction l generalizing S with
  | nil => simp [ratioProd, hcEstimate]
  | cons v l ih =>
    have hmem : (S, v) ∈ steps (v :: l) S := by simp [steps]
    have hsub : ∀ p ∈ steps l (S.erase v), p ∈ steps (v :: l) S := fun p hp => by
      simp [steps, hp]
    simp only [ratioProd, hcEstimate]
    have hρ0 : 0 < ρ S v := by linarith [hρ1 _ hmem]
    have hP0 : 0 < ratioProd ρ l (S.erase v) :=
      ratioProd_pos ρ l _ fun p hp => by linarith [hρ1 p (hsub p hp)]
    rw [log_mul hρ0.ne' hP0.ne',
      log_mul (delFactor_pos hlam _).ne' (hcEstimate_pos hlam _ _ _).ne']
    have h1 := abs_log_step_le hlam (est' S v) (est S v) (hρ1 _ hmem) (hρ _ hmem)
      (fun i => hest _ hmem i)
    have h2 := ih (S.erase v) (fun p hp => hest p (hsub p hp)) (fun p hp => hρ1 p (hsub p hp))
      (fun p hp => hρ p (hsub p hp))
    have := abs_add_le (log (ρ S v) - log (delFactor lam (est' S v)))
      (log (ratioProd ρ l (S.erase v)) - log (hcEstimate lam est' l (S.erase v)))
    simp only [List.length_cons]
    push_cast at h1 ⊢
    calc |log (ρ S v) + log (ratioProd ρ l (S.erase v))
          - (log (delFactor lam (est' S v)) + log (hcEstimate lam est' l (S.erase v)))|
        = |(log (ρ S v) - log (delFactor lam (est' S v)))
          + (log (ratioProd ρ l (S.erase v)) - log (hcEstimate lam est' l (S.erase v)))| := by
          ring_nf
      _ ≤ (θ + 2 * (d + 1) * η) + l.length * (θ + 2 * (d + 1) * η) := by linarith
      _ = (l.length + 1) * (θ + 2 * (d + 1) * η) := by ring

/-- **The deletion product with approximate ratios.**  Let `l` list every vertex once.  If every
port angle estimate is within `η` of the true directed angle, and every ratio `ρ(S, v) ≥ 1` is
within `θ` of `1 + λ ∏_i sech² ŷ_i` of the estimates, then
`|log Ẑ − log Z(G)| ≤ n (2Δη + θ)` for `Ẑ = ∏ ρ(S, v)`. -/
theorem abs_log_ratioProd_sub_le (hd : 2 ≤ d) (P : PortNumbering G d) (l : List V)
    (hl : l.Nodup) (hcov : l.toFinset = univ) (est : Finset V → V → Fin (d + 1) → ℝ)
    (ρ : Finset V → V → ℝ) {η θ : ℝ}
    (hest : ∀ p ∈ steps l univ, ∀ i,
      |est p.1 p.2 i - PortNumbering.stAngle G (lamC d) (P.rootChild p.1 p.2 i)| ≤ η)
    (hρ1 : ∀ p ∈ steps l univ, 1 ≤ ρ p.1 p.2)
    (hρ : ∀ p ∈ steps l univ, |ρ p.1 p.2 - delFactor (lamC d) (est p.1 p.2)| ≤ θ) :
    |log (ratioProd ρ l univ) - log (hcZ G (lamC d) univ)|
      ≤ Fintype.card V * (2 * (d + 1) * η + θ) := by
  have hlam := (lamC_pos hd).le
  rw [P.hcZ_eq_hcEstimate_true hlam l hl univ hcov]
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl, hcov, card_univ]
  have := abs_log_ratioProd_sub_hcEstimate_le hlam est
    (fun S v i => PortNumbering.stAngle G (lamC d) (P.rootChild S v i)) ρ l univ hest hρ1 hρ
  rw [hlen] at this
  linarith

/-- The same with the computed ratios `ρ̂` projected onto `[1, 1 + λ]`. -/
theorem abs_log_ratioProd_clip_le (hd : 2 ≤ d) (P : PortNumbering G d) (l : List V)
    (hl : l.Nodup) (hcov : l.toFinset = univ) (est : Finset V → V → Fin (d + 1) → ℝ)
    (ρh : Finset V → V → ℝ) {η θ : ℝ}
    (hest : ∀ p ∈ steps l univ, ∀ i,
      |est p.1 p.2 i - PortNumbering.stAngle G (lamC d) (P.rootChild p.1 p.2 i)| ≤ η)
    (hρ : ∀ p ∈ steps l univ, |ρh p.1 p.2 - delFactor (lamC d) (est p.1 p.2)| ≤ θ) :
    |log (ratioProd (fun S v => clipTo 1 (1 + lamC d) (ρh S v)) l univ)
        - log (hcZ G (lamC d) univ)| ≤ Fintype.card V * (2 * (d + 1) * η + θ) := by
  have hlam := (lamC_pos hd).le
  refine abs_log_ratioProd_sub_le hd P l hl hcov est _ hest
    (fun p _ => (clipTo_mem (by linarith) _).1) fun p hp => ?_
  exact (abs_clipTo_sub_le (delFactor_mem hlam _) _).trans (hρ p hp)

/-! ### The paper's tolerance -/

/-- `θ = ε/(16Δ(n+2)²)` with `Δ = d + 1`. -/
def thetaPar (d n : ℕ) (ε : ℝ) : ℝ := ε / (16 * (d + 1) * (n + 2) ^ 2)

/-- `θ = ε/(16Δ(n+2)²)` over `ℚ`. -/
def thetaParQ (d n : ℕ) (ε : ℚ) : ℚ := ε / (16 * (d + 1) * (n + 2) ^ 2)

lemma thetaParQ_cast (d n : ℕ) (ε : ℚ) : ((thetaParQ d n ε : ℚ) : ℝ) = thetaPar d n ε := by
  simp [thetaParQ, thetaPar]

lemma thetaPar_nonneg (d n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ thetaPar d n ε := by
  unfold thetaPar; positivity

lemma thetaPar_le_one (d n : ℕ) {ε : ℝ} (hε1 : ε ≤ 1) : thetaPar d n ε ≤ 1 := by
  unfold thetaPar
  rw [div_le_one (by positivity)]
  have : (1 : ℝ) ≤ 16 * (d + 1) * (n + 2) ^ 2 := by
    have h1 : (1 : ℝ) ≤ d + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have h2 : (1 : ℝ) ≤ (n + 2) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    nlinarith
  linarith

/-- `n(2ΔH + 1)θ ≤ ε/2` for `H ≤ n + 1`, `θ = ε/(16Δ(n+2)²)`. -/
lemma total_log_err_le (d n H : ℕ) (hH : H ≤ n + 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (n : ℝ) * (2 * (d + 1) * (H * thetaPar d n ε) + thetaPar d n ε) ≤ ε / 2 := by
  have hθ := thetaPar_nonneg d n hε
  have hHr : (H : ℝ) ≤ n + 1 := by exact_mod_cast hH
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD : 0 < 16 * ((d : ℝ) + 1) * (n + 2) ^ 2 := by positivity
  -- n(2(d+1)H + 1) ≤ 8(d+1)(n+2)²
  have hcoef : (n : ℝ) * (2 * (d + 1) * H + 1) ≤ 8 * (d + 1) * (n + 2) ^ 2 := by
    have h1 : 2 * ((d : ℝ) + 1) * H + 1 ≤ 2 * (d + 1) * (n + 2) := by nlinarith
    have h2 : (n : ℝ) * (2 * (d + 1) * H + 1) ≤ n * (2 * (d + 1) * (n + 2)) :=
      mul_le_mul_of_nonneg_left h1 hn
    nlinarith
  have e : (n : ℝ) * (2 * (d + 1) * (H * thetaPar d n ε) + thetaPar d n ε)
      = (n * (2 * (d + 1) * H + 1)) * thetaPar d n ε := by ring
  rw [e]
  calc (n * (2 * (d + 1) * H + 1)) * thetaPar d n ε
      ≤ (8 * (d + 1) * (n + 2) ^ 2) * thetaPar d n ε := mul_le_mul_of_nonneg_right hcoef hθ
    _ = ε / 2 := by unfold thetaPar; field_simp; ring

/-- **The form needed by the final assembly.**  With `θ = ε/(16Δ(n+2)²)`, port angle errors
`≤ Hθ` (`H ≤ n + 1`) and top-ratio errors `≤ θ`, the product `Ẑ` of the ratios projected onto
`[1, 1 + λ]` satisfies `|log Ẑ − log Z| ≤ ε/2` and `|Ẑ/Z − 1| ≤ ε` (for `0 ≤ ε ≤ 1`). -/
theorem ratioProd_rel_err (hd : 2 ≤ d) (P : PortNumbering G d) (l : List V)
    (hl : l.Nodup) (hcov : l.toFinset = univ) (est : Finset V → V → Fin (d + 1) → ℝ)
    (ρh : Finset V → V → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {H : ℕ}
    (hH : H ≤ Fintype.card V + 1)
    (hest : ∀ p ∈ steps l univ, ∀ i,
      |est p.1 p.2 i - PortNumbering.stAngle G (lamC d) (P.rootChild p.1 p.2 i)|
        ≤ H * thetaPar d (Fintype.card V) ε)
    (hρ : ∀ p ∈ steps l univ,
      |ρh p.1 p.2 - delFactor (lamC d) (est p.1 p.2)| ≤ thetaPar d (Fintype.card V) ε) :
    |log (ratioProd (fun S v => clipTo 1 (1 + lamC d) (ρh S v)) l univ)
        - log (hcZ G (lamC d) univ)| ≤ ε / 2 ∧
    |ratioProd (fun S v => clipTo 1 (1 + lamC d) (ρh S v)) l univ / hcZ G (lamC d) univ - 1|
      ≤ ε := by
  have hlam := (lamC_pos hd).le
  set Zh := ratioProd (fun S v => clipTo 1 (1 + lamC d) (ρh S v)) l univ with hZh
  set Z := hcZ G (lamC d) univ
  have h1 := abs_log_ratioProd_clip_le hd P l hl hcov est ρh hest hρ
  have hlog : |log Zh - log Z| ≤ ε / 2 :=
    h1.trans (total_log_err_le d (Fintype.card V) H hH hε)
  refine ⟨hlog, ?_⟩
  have hZh0 : 0 < Zh := ratioProd_pos _ l univ fun p _ => by
    linarith [(clipTo_mem (by linarith : (1 : ℝ) ≤ 1 + lamC d) (ρh p.1 p.2)).1]
  have hZ0 : 0 < Z := hcZ_pos hlam univ
  have e : Zh / Z = exp (log Zh - log Z) := by
    rw [exp_sub, exp_log hZh0, exp_log hZ0]
  rw [e]
  have hx : |log Zh - log Z| ≤ 1 := hlog.trans (by linarith)
  refine (abs_exp_sub_one_le hx).trans ?_
  linarith

/-! ### End-to-end accuracy on acceptance -/

/-- The empty word (the directed root). -/
def word0 : Word d 0 := fun i => i.elim0

/-- The port angle used by the algorithm: `0` for a missing or erased port, otherwise the root
prediction of the query's run projected onto `[0, 2]`. -/
def rootEst (P : PortNumbering G d) (runs : Finset V → V → Fin (d + 1) → (t : ℕ) → Word d t → ℝ)
    (S : Finset V) (v : V) (i : Fin (d + 1)) : ℝ :=
  match P.rootChild S v i with
  | none => 0
  | some _ => clipTo 0 2 (runs S v i 0 word0)

/-- **End-to-end accuracy on acceptance** (§3.3, with the paper's parameters).  Let `l` list the
vertices once, `n = |V|`, `θ = ε/(16Δ(n+2)²)` with `0 ≤ ε ≤ 1`.  Suppose (3.9) holds
(`CheckBoundSub d m τ`), `0 ≤ τ ≤ 2θ`, `b₀ ∈ [0, √λ]` is within `τ` of `√λ`, and for every directed
root `st` met by the algorithm the run `runs S v i` consists of predictions of order `≤ h ≤ l'` with
coefficient sum `≤ A_h` all of whose `n + 1` levels pass (`LevelPass` with `R = 4(1+A_{l'})²`,
`ζ = (τ/R)²`, `J = 2m+1`).  If the computed top ratios are within `θ` of
`1 + λ ∏ sech² ŷ_i` of the projected root predictions `ŷ = rootEst`, then the product `Ẑ` of the
ratios projected onto `[1, 1 + λ]` satisfies `|Ẑ/Z − 1| ≤ ε`. -/
theorem hardcore_accuracy_of_accept (hd : 2 ≤ d) (P : PortNumbering G d) (l : List V)
    (hl : l.Nodup) (hcov : l.toFinset = univ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {h l' m : ℕ} (hhl : h ≤ l') {τ b₀ : ℝ} (hCB : CheckBoundSub d m τ) (hτ : 0 ≤ τ)
    (hτθ : τ ≤ 2 * thetaPar d (Fintype.card V) ε)
    (hb0 : 0 ≤ b₀) (hb0' : b₀ ≤ √(lamC d)) (hb0'' : √(lamC d) - b₀ ≤ τ)
    (runs : Finset V → V → Fin (d + 1) → (t : ℕ) → Word d t → ℝ)
    (hruns : ∀ p ∈ steps l univ, ∀ i st, P.rootChild p.1 p.2 i = some st →
      (∀ t ≤ Fintype.card V + 1, ∃ α : Pat V d t → ℝ, OrderLE h α ∧
        l1 α ≤ Acoef d (Fintype.card V) h ∧ ∀ w, runs p.1 p.2 i t w = linCyl P st α w) ∧
      (∀ t < Fintype.card V + 1, LevelPass P st l' m τ
        (zetaPar τ (Rpar d (Fintype.card V) l')) b₀ (thetaPar d (Fintype.card V) ε) t
        (runs p.1 p.2 i t) (runs p.1 p.2 i (t + 1))))
    (ρh : Finset V → V → ℝ)
    (hρ : ∀ p ∈ steps l univ, |ρh p.1 p.2 - delFactor (lamC d) (rootEst P runs p.1 p.2)|
      ≤ thetaPar d (Fintype.card V) ε) :
    |ratioProd (fun S v => clipTo 1 (1 + lamC d) (ρh S v)) l univ / hcZ G (lamC d) univ - 1|
      ≤ ε := by
  set n := Fintype.card V
  set θ := thetaPar d n ε
  have hθ0 : 0 ≤ θ := thetaPar_nonneg d n hε
  have hθ1 : θ ≤ 1 := thetaPar_le_one d n hε1
  refine (ratioProd_rel_err hd P l hl hcov (rootEst P runs) ρh hε hε1 (H := n + 1) le_rfl
    ?_ hρ).2
  intro p hp i
  unfold rootEst
  rcases hc : P.rootChild p.1 p.2 i with _ | st
  · simp only [PortNumbering.stAngle, sub_zero, abs_zero]
    positivity
  · simp only [PortNumbering.stAngle]
    have hs := P.rootChild_good hc
    obtain ⟨hpred, hpass⟩ := hruns p hp i st hc
    have hroot := (accept_accuracy_paper P st hd hs hhl hCB hτ hτθ hθ1 hb0 hb0' hb0''
      (runs p.1 p.2 i) hpred hpass).2 word0
    have hY := angF_mem_Ico hd (fun k => PortNumbering.stAngle G (lamC d) (P.child st k))
    rw [← P.gibbs (lamC_pos hd).le hs] at hY
    refine (abs_clipTo_sub_le ⟨hY.1, hY.2.le⟩ _).trans ?_
    push_cast at hroot ⊢
    exact hroot

/-- **End-to-end accuracy on acceptance, with (3.9) discharged**: as
`hardcore_accuracy_of_accept`, with the hypothesis (3.9) replaced by the paper's order condition
`OrderOK m τ` (`m ≥ 4`, `4(2/3)^m ≤ τ`), from which HC-check's `checkBound_sub` proves (3.9) for
subprobabilities; `τ > 0` follows from `OrderOK`. -/
theorem hardcore_accuracy_of_accept_orderOK (hd : 2 ≤ d) (P : PortNumbering G d) (l : List V)
    (hl : l.Nodup) (hcov : l.toFinset = univ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {h l' m : ℕ} (hhl : h ≤ l') {τ b₀ : ℝ} (hm : OrderOK m τ)
    (hτθ : τ ≤ 2 * thetaPar d (Fintype.card V) ε)
    (hb0 : 0 ≤ b₀) (hb0' : b₀ ≤ √(lamC d)) (hb0'' : √(lamC d) - b₀ ≤ τ)
    (runs : Finset V → V → Fin (d + 1) → (t : ℕ) → Word d t → ℝ)
    (hruns : ∀ p ∈ steps l univ, ∀ i st, P.rootChild p.1 p.2 i = some st →
      (∀ t ≤ Fintype.card V + 1, ∃ α : Pat V d t → ℝ, OrderLE h α ∧
        l1 α ≤ Acoef d (Fintype.card V) h ∧ ∀ w, runs p.1 p.2 i t w = linCyl P st α w) ∧
      (∀ t < Fintype.card V + 1, LevelPass P st l' m τ
        (zetaPar τ (Rpar d (Fintype.card V) l')) b₀ (thetaPar d (Fintype.card V) ε) t
        (runs p.1 p.2 i t) (runs p.1 p.2 i (t + 1))))
    (ρh : Finset V → V → ℝ)
    (hρ : ∀ p ∈ steps l univ, |ρh p.1 p.2 - delFactor (lamC d) (rootEst P runs p.1 p.2)|
      ≤ thetaPar d (Fintype.card V) ε) :
    |ratioProd (fun S v => clipTo 1 (1 + lamC d) (ρh S v)) l univ / hcZ G (lamC d) univ - 1|
      ≤ ε :=
  hardcore_accuracy_of_accept hd P l hl hcov hε hε1 hhl (checkBound_sub hd hm) hm.tau_pos.le hτθ
    hb0 hb0' hb0'' runs hruns ρh hρ

end CriticalCounting.Walks.HardCore
