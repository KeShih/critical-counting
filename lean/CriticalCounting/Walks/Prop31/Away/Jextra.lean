import CriticalCounting.Walks.Prop31.Away.PiBound
import CriticalCounting.Walks.Prop31.Lift.Mask

/-!
# Away/Jextra: the enlarged seminorm (eq:Jextra) and its expected sum (B4.3.1)

Lane L14 (paper §9.3, blueprint B4.3.1, review R-B4b). Paper (§9.3):

> Put `K = G_{≤R_0}`, `y = y_s`, and let `A_χ` be the fresh word's list. Include in `D_s(w)²` for
> both signs the additional quantity
>   `Σ_z K(y,z) ‖(J̃_z − J_z) w‖²`.                                                (eq:Jextra)
> From any subtree root its expected sum is bounded by `C α² (G K s̄)(root) ⪯ α²` for unit `w`, by
> (eq:J) and (eq:bubble). This is allowed by choosing `α` sufficiently small.

## Objects
* `jx ρ α s σ Dw T R₀ y w = Σ_{z ∈ T} K(y,z) ‖(J̃^σ_z − J_z) w‖²` with `K = G_{≤R₀}` of `G[T]`
  (`T` = the current vertex set `S_*`; `K(y,z) = 0` for `z ∉ T`, `y ∈ T`).

## Results
* `cont_count` (the O2-fact for live words of any directed state, B4 §1): the live words of length
  `t` of `⟨R, x, ι⟩` (predecessor deleted) ending at `y` have mass `≤ G_t(x, y)` in `G[T]`, `T ⊇ R`;
  `cont_visit`: summed over `t < N`, `≤ G_T(x, y)`.
* **`jextra_sum`** (B4.3.1): for every subtree root `⟨R, x, ι⟩` (`R ⊆ T`) and every fixed `w`,
  `Σ_{t<N} Σ_γ µ(γ) jx(y_γ, w) ≤ 4α² (R₀+1) K_d ℓ (Σ_z G_T(x,z) s̄(z)) ‖w‖²`
  given the coverage bound `Σ_j ℙ[z ∈ D_j] ≤ s̄(z)` and `α √s̄(z) ≤ 1` on `T` (L6 `mask_perturb_lin`,
  L3 `conv_onSet`). With `b_T(s̄) ≤ S` the right side is `≤ 4α²(R₀+1)K_d ℓ S ‖w‖² = α² P`.

## Deviations
The `z`-sum is restricted to `T` (the terms with `z ∉ T` vanish). The bound is stated for the full
live tree of the root (the stopped continuation subtree is a subset; all terms are nonnegative).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

lemma Kle_eq_greenLe (H : SimpleGraph V) [DecidableRel H.Adj] (R : ℕ) (y z : V) :
    Kle H d R y z = greenLe H d R y z := rfl

lemma sum_greenJ_le_green (H : SimpleGraph V) [DecidableRel H.Adj] (N : ℕ) (x y : V) :
    ∑ t ∈ range N, greenJ H d t x y ≤ green H d x y := by
  unfold green
  rcases le_total N (Fintype.card V) with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h)
      fun _ _ _ => greenJ_nonneg _ _ _
  · rw [← sum_range_add_sum_Ico _ h]
    have : ∑ t ∈ Ico (Fintype.card V) N, greenJ H d t x y = 0 :=
      sum_eq_zero fun t ht => greenJ_eq_zero_of_card_le (mem_Ico.1 ht).1 x y
    rw [this, add_zero]

variable (P : PortNumbering G d)

section Count

variable {R T : Finset V} {x q : V} {ι : Fin (d + 1)}

/-- **Live words of a directed state** ending at `y` have mass `≤ G_t(x, y)` in `G[T]`. -/
theorem cont_count (hinj : PortInj P) (hRT : R ⊆ T) (hx : x ∈ R) (hq : P.nbr x ι = some q)
    (hqR : q ∉ R) (t : ℕ) (y : V) :
    ∑ γ : Word d t, (if (P.runF ⟨R, x, ι⟩ t γ).map HState.x = some y
        then Hist.mu P ⟨R, x, ι⟩ t γ else 0) ≤ greenJ (Geom.onSet G T) d t x y := by
  unfold greenJ
  have hzero : ∀ γ : Word d t, (P.runF ⟨R, x, ι⟩ t γ).map HState.x = some y →
      ∃ s', P.runF ⟨R, x, ι⟩ t γ = some s' ∧ s'.x = y := by
    intro γ h
    rcases hr : P.runF ⟨R, x, ι⟩ t γ with _ | s'
    · rw [hr] at h; cases h
    · rw [hr] at h; exact ⟨s', rfl, by simpa using h⟩
  rw [← sum_filter]
  refine sum_le_sum_of_injOn' (fun γ => eOf P x q ι t γ ++ [x]) ?_ ?_ ?_ ?_
  · intro γ hγ γ' hγ' he
    obtain ⟨s₁, h₁, -⟩ := hzero γ (mem_filter.1 hγ).2
    obtain ⟨s₂, h₂, -⟩ := hzero γ' (mem_filter.1 hγ').2
    obtain ⟨e, hn, hl, -⟩ := live_data P hx hq hqR h₁
    obtain ⟨e', hn', hl', -⟩ := live_data P hx hq hqR h₂
    have he' : eOf P x q ι t γ ++ [x] = eOf P x q ι t γ' ++ [x] := he
    rw [eOf_eq P hn hl, eOf_eq P hn' hl'] at he'
    exact probe_inj P hinj hn hn' (List.append_cancel_right he')
  · intro γ hγ
    obtain ⟨s₁, h₁, -⟩ := hzero γ (mem_filter.1 hγ).2
    obtain ⟨e, hn, hl, hnd, hch, heS, -⟩ := live_data P hx hq hqR h₁
    rw [eOf_eq P hn hl]
    exact probe_mem_spaths hRT hx hl hnd hch heS
  · intro γ hγ
    obtain ⟨s₁, h₁, hy⟩ := hzero γ (mem_filter.1 hγ).2
    obtain ⟨e, hn, hl, -, -, -, hhead, -⟩ := live_data P hx hq hqR h₁
    beta_reduce
    rw [eOf_eq P hn hl, hhead, hy, if_pos rfl]
    simp [Hist.mu, h₁, inv_pow]
  · intro l _; split_ifs <;> positivity

/-- Summed over the depths: the visit mass of `y` is `≤ G_T(x, y)`. -/
theorem cont_visit (hinj : PortInj P) (hRT : R ⊆ T) (hx : x ∈ R) (hq : P.nbr x ι = some q)
    (hqR : q ∉ R) (N : ℕ) (y : V) :
    ∑ t ∈ range N, ∑ γ : Word d t, (if (P.runF ⟨R, x, ι⟩ t γ).map HState.x = some y
        then Hist.mu P ⟨R, x, ι⟩ t γ else 0) ≤ green (Geom.onSet G T) d x y :=
  (sum_le_sum fun t _ => cont_count P hinj hRT hx hq hqR t y).trans (sum_greenJ_le_green _ N x y)

/-- The last vertex of a word (`x` on a dead word). -/
def endV (st : HState V d) (t : ℕ) (γ : Word d t) : V := ((P.runF st t γ).map HState.x).getD st.x

lemma map_endV {st : HState V d} {t : ℕ} {γ : Word d t} (h : (P.runF st t γ).isSome) :
    (P.runF st t γ).map HState.x = some (endV P st t γ) := by
  unfold endV
  rcases hr : P.runF st t γ with _ | s'
  · rw [hr] at h; cases h
  · simp

/-- Regrouping a tree sum of a function of the last vertex by that vertex. -/
lemma sum_mu_endV (st : HState V d) (t : ℕ) (f : V → ℝ) :
    ∑ γ : Word d t, Hist.mu P st t γ * f (endV P st t γ) =
      ∑ y, f y * ∑ γ : Word d t, (if (P.runF st t γ).map HState.x = some y
        then Hist.mu P st t γ else 0) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun γ _ => ?_
  by_cases h : (P.runF st t γ).isSome
  · rw [sum_eq_single (endV P st t γ)]
    · rw [if_pos (map_endV P h)]; ring
    · intro y _ hy
      rw [if_neg (by rw [map_endV P h]; exact fun h' => hy (Option.some_injective _ h').symm)]
      ring
    · intro h'; exact absurd (mem_univ _) h'
  · have hmu : Hist.mu P st t γ = 0 := by simp [Hist.mu, h]
    rw [hmu, zero_mul]
    refine (sum_eq_zero fun y _ => ?_).symm
    have : (P.runF st t γ).map HState.x ≠ some y := by
      intro h'; apply h; rcases hr : P.runF st t γ with _ | s'
      · rw [hr] at h'; cases h'
      · rfl
    rw [if_neg this, mul_zero]

end Count

/-! ### The extra seminorm term and its expected sum -/

section Jx

open CriticalCounting.Walks.Prop31.Lift Asg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

variable (G) (d) in
/-- **(eq:Jextra)**: `Σ_{z ∈ T} K(y,z) ‖(J̃^σ_z − J_z) w‖²`, `K = G_{≤R₀}` of `G[T]`. -/
def jx (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (σ : Sgn) (Dw : ∀ j, Ω j → Finset V) (T : Finset V)
    (R₀ : ℕ) (y : V) (w : Asg Ω → ℂ) : ℝ :=
  ∑ z ∈ T, Kle (Geom.onSet G T) d R₀ y z *
    nrm2 ρ s (fun a => lift ρ α s σ (mask Dw ∅ z) w a - mulF (mask Dw ∅ z) w a)

/-- (eq:J) in the linear form used here: `‖(J̃_z − J_z) w‖² ≤ 4 α² s̄(z) ‖w‖²`. -/
lemma mask_err_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ)
    (σ : Sgn) (Dw : ∀ j, Ω j → Finset V) (z : V) {sb : ℝ} (hsb : 0 ≤ sb)
    (hcov : ∑ j, ∑ ω, ρ j ω * (if z ∈ Dw j ω then 1 else 0) ≤ sb) (hsmall : α * √sb ≤ 1)
    (w : Asg Ω → ℂ) :
    nrm2 ρ s (fun a => lift ρ α s σ (mask Dw ∅ z) w a - mulF (mask Dw ∅ z) w a) ≤
      4 * α ^ 2 * sb * nrm2 ρ s w := by
  refine (mask_perturb_lin hρ hα s Dw ∅ z hcov hsmall σ w).trans ?_
  have he : (Real.exp 1 - 1) ^ 2 ≤ 4 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
    nlinarith
  have hw := nrm2_nonneg hρ s w
  rw [mul_pow, mul_pow, Real.sq_sqrt hsb]
  have := mul_nonneg (sq_nonneg α) hsb
  have h3 : (Real.exp 1 - 1) ^ 2 * (α ^ 2 * sb) ≤ 4 * (α ^ 2 * sb) :=
    mul_le_mul_of_nonneg_right he this
  nlinarith

/-- **B4.3.1**: the expected sum of the extra term from any subtree root. -/
theorem jextra_sum (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : PortInj P)
    {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α) (s : ℕ) (σ : Sgn)
    (Dw : ∀ j, Ω j → Finset V) {T R : Finset V} (hRT : R ⊆ T) {x q : V} {ιx : Fin (d + 1)}
    (hx : x ∈ R) (hq : P.nbr x ιx = some q) (hqR : q ∉ R) (R₀ N : ℕ) (sb : V → ℝ)
    (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ T, ∑ j, ∑ ω, ρ j ω * (if z ∈ Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ T, α * √(sb z) ≤ 1) (w : Asg Ω → ℂ) :
    ∑ t ∈ range N, ∑ γ : Word d t, Hist.mu P ⟨R, x, ιx⟩ t γ *
        jx G d ρ α s σ Dw T R₀ (endV P ⟨R, x, ιx⟩ t γ) w ≤
      4 * α ^ 2 * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V))) *
        (∑ z ∈ T, green (Geom.onSet G T) d x z * sb z) * nrm2 ρ s w := by
  set H := Geom.onSet G T
  set st : HState V d := ⟨R, x, ιx⟩
  have hw := nrm2_nonneg hρ s w
  set CK := (R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) with hCK
  have hCK0 : 0 ≤ CK := by
    have := bubbleConst_pos d; have := ell_pos (Fintype.card V); positivity
  -- termwise (eq:J)
  have h1 : ∀ y, jx G d ρ α s σ Dw T R₀ y w ≤
      ∑ z ∈ T, Kle H d R₀ y z * (4 * α ^ 2 * sb z * nrm2 ρ s w) := fun y =>
    sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (mask_err_le hρ hα s σ Dw z (hsb z) (hcov z hz) (hsmall z hz) w) (Kle_nonneg _ _ _ _)
  calc ∑ t ∈ range N, ∑ γ : Word d t, Hist.mu P st t γ * jx G d ρ α s σ Dw T R₀ (endV P st t γ) w
      ≤ ∑ t ∈ range N, ∑ γ : Word d t, Hist.mu P st t γ *
          ∑ z ∈ T, Kle H d R₀ (endV P st t γ) z * (4 * α ^ 2 * sb z * nrm2 ρ s w) :=
        sum_le_sum fun t _ => sum_le_sum fun γ _ =>
          mul_le_mul_of_nonneg_left (h1 _) (Hist.mu_nonneg P st t γ)
    _ = ∑ t ∈ range N, ∑ y, (∑ z ∈ T, Kle H d R₀ y z * (4 * α ^ 2 * sb z * nrm2 ρ s w)) *
          ∑ γ : Word d t, (if (P.runF st t γ).map HState.x = some y
            then Hist.mu P st t γ else 0) :=
        sum_congr rfl fun t _ => sum_mu_endV P st t
          (fun y => ∑ z ∈ T, Kle H d R₀ y z * (4 * α ^ 2 * sb z * nrm2 ρ s w))
    _ = ∑ y, (∑ z ∈ T, Kle H d R₀ y z * (4 * α ^ 2 * sb z * nrm2 ρ s w)) *
          ∑ t ∈ range N, ∑ γ : Word d t, (if (P.runF st t γ).map HState.x = some y
            then Hist.mu P st t γ else 0) := by
        rw [sum_comm]; exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
    _ ≤ ∑ y, (∑ z ∈ T, Kle H d R₀ y z * (4 * α ^ 2 * sb z * nrm2 ρ s w)) * green H d x y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (cont_visit P hinj hRT hx hq hqR N y)
          (sum_nonneg fun z _ => mul_nonneg (Kle_nonneg _ _ _ _) (by
            have := hsb z; positivity))
    _ = 4 * α ^ 2 * nrm2 ρ s w * ∑ z ∈ T, sb z * ∑ y, green H d x y * greenLe H d R₀ y z := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
        rw [Kle_eq_greenLe]; ring
    _ ≤ 4 * α ^ 2 * nrm2 ρ s w * ∑ z ∈ T, sb z * (CK * green H d x z) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (conv_onSet hd hdeg T R₀ x z) (hsb z)) (by positivity)
    _ = 4 * α ^ 2 * CK * (∑ z ∈ T, green H d x z * sb z) * nrm2 ρ s w := by
        simp only [mul_sum, sum_mul]
        exact sum_congr rfl fun z _ => by ring

end Jx

end CriticalCounting.Walks.Prop31.Away
