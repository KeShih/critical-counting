import CritFPTAS.Residuals

/-!
# The stability lemma (A4) / paper Lemma "Stability" (packet D1)

Source: `proof/algorithm.md` §3 (A4); `paper/parts/ratios.tex`, Lemma `lem:residual`.

Writing `ξ = v - z a`, elimination of the children in (A3) gives the adjoint identity
`ξ = -z (r_{d+1} + d⁻¹ ∑_i B_i r_i) - d⁻¹ ∑_i (z/z_i)(B_i/b_i) ξ_i`. Averaging over the order and
unrolling along live histories, the ratios `z/z_i` telescope and cancel against the prefactor `z`,
and the remaining product is `A^∨/D`. Cauchy–Schwarz on each level and then over levels gives
`|v(∅) - z(∅)| ≤ q^{-d} √(d+1) · K · √N · ‖R(a,v)‖` whenever `a(∅) = 1` and
`‖A^∨/D‖_{L²(μ_t)} ≤ K` for every level `t < N`.
-/

namespace CritFPTAS

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- The averaged source term `ρ̄(w) = E_π [r_{d+1} + d⁻¹ ∑_i B_i r_i]`. -/
noncomputable def rhoBar (b : Factor d) (a v : Fn d) {t : ℕ} (w : Word d t) : ℝ :=
  ((d.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin d),
    (T.res b a v w π (Fin.last d) +
      (d : ℝ)⁻¹ * ∑ i : Fin d, T.Bw w π i * T.res b a v w π i.castSucc)

/-! ### Helpers for the adjoint identity -/

/-- Reindex words of length `t+1` as (word of length `t`, newest letter). -/
theorem stab_sum_ext {t : ℕ} (g : Word d (t + 1) → ℝ) :
    ∑ w : Word d t, ∑ ℓ : Letter d, g (ext w ℓ) = ∑ u : Word d (t + 1), g u := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Letter d)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- Step coefficient `z_j/q` indexed by naturals (`1` beyond `d`). -/
noncomputable def stabC {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : ℕ) : ℝ :=
  if h : j < d then T.zc w π ⟨j, h⟩ / qd d else 1

open Classical in
/-- Step source `r_j + [live] ξ_j/(z_j b_j)` indexed by naturals (`0` beyond `d`). -/
noncomputable def stabE (b : Factor d) (a v : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) (j : ℕ) : ℝ :=
  if h : j < d then T.res b a v w π ⟨j, by omega⟩ +
    (if T.live (ext w (π, ⟨j, h⟩)) then
      (v (t + 1) (ext w (π, ⟨j, h⟩)) - T.z (ext w (π, ⟨j, h⟩)) * a (t + 1) (ext w (π, ⟨j, h⟩))) /
        (T.z (ext w (π, ⟨j, h⟩)) * b t w (π, ⟨j, h⟩))
    else 0)
  else 0

/-- One step of the forward recursion: `X_{i+1} = (z_i/q)(X_i + r_i + [live] ξ_i/(z_i b_i))`. -/
theorem stab_Xs_succ (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) (a v : Fn d)
    {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (i : ℕ) (hi : i < d) :
    T.Xs b v w π (i + 1) = T.stabC w π i * (T.Xs b v w π i + T.stabE b a v w π i) := by
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  rw [Xs.eq_2]
  simp only [stabC, stabE, dif_pos hi, res, zc]
  by_cases hl : T.live (ext w (π, ⟨i, hi⟩))
  · simp only [hl, if_true]
    have hz := (T.z_pos _ hl).ne'
    have hbp := (hb t w (π, ⟨i, hi⟩)).ne'
    field_simp
    ring
  · simp [hl]
    field_simp

/-- Closed form of the forward recursion. -/
theorem stab_Xs_closed (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) (a v : Fn d)
    {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) :
    ∀ i, i ≤ d → T.Xs b v w π i = (∏ k ∈ Finset.range i, T.stabC w π k) * T.Xs b v w π 0 +
      ∑ j ∈ Finset.range i, (∏ k ∈ Finset.Ico j i, T.stabC w π k) * T.stabE b a v w π j := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [T.stab_Xs_succ hd b hb a v w π i (by omega), ih (by omega), Finset.prod_range_succ,
      Finset.sum_range_succ, Finset.prod_Ico_succ_top le_rfl, Finset.Ico_self, Finset.prod_empty]
    have : ∀ j ∈ Finset.range i, (∏ k ∈ Finset.Ico j (i + 1), T.stabC w π k) * T.stabE b a v w π j
        = T.stabC w π i * ((∏ k ∈ Finset.Ico j i, T.stabC w π k) * T.stabE b a v w π j) := by
      intro j hj
      rw [Finset.prod_Ico_succ_top (by simp at hj; omega)]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    ring

theorem stab_Bw_eq {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    T.Bw w π j = ∏ k ∈ Finset.Ico (j : ℕ) d, T.stabC w π k := by
  rw [Bw, Finset.prod_filter]
  have h1 : ∀ k : Fin d, (if j ≤ k then T.zc w π k / qd d else 1) =
      (fun m : ℕ => if (j : ℕ) ≤ m then T.stabC w π m else 1) k := by
    intro k
    have hk : (j ≤ k) ↔ ((j : ℕ) ≤ k) := Fin.le_iff_val_le_val
    simp only [stabC, dif_pos k.isLt, Fin.eta, hk]
  rw [Finset.prod_congr rfl (fun k _ => h1 k)]
  refine (Fin.prod_univ_eq_prod_range
    (fun m : ℕ => if (j : ℕ) ≤ m then T.stabC w π m else 1) d).trans ?_
  rw [← Finset.prod_filter]
  congr 1
  ext m
  simp
  omega

/-- `X_d = (∏_j z_j/q) X_0 + ∑_j B_j e_j`. -/
theorem stab_Xs_d (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) (a v : Fn d)
    {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) :
    T.Xs b v w π d = (∏ j : Fin d, T.zc w π j / qd d) * (v t w / qd d) +
      ∑ j : Fin d, T.Bw w π j * T.stabE b a v w π j := by
  rw [T.stab_Xs_closed hd b hb a v w π d le_rfl]
  have h1 : ∏ j : Fin d, T.zc w π j / qd d = ∏ k ∈ Finset.range d, T.stabC w π k := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp [stabC]
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun j => (∏ k ∈ Finset.Ico j d, T.stabC w π k) *
    T.stabE b a v w π j)]
  simp only [T.stab_Bw_eq]
  rfl

open Classical in
/-- The adjoint identity for a fixed order `π` (paper eq:adjoint). -/
theorem stab_adjoint_pi (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) (a v : Fn d)
    {t : ℕ} (w : Word d t) (hw : T.live w) (π : Equiv.Perm (Fin d)) :
    v t w - T.z w * a t w =
      -T.z w * (T.res b a v w π (Fin.last d) +
        (d : ℝ)⁻¹ * ∑ i : Fin d, T.Bw w π i * T.res b a v w π i.castSucc) -
      (d : ℝ)⁻¹ * ∑ i : Fin d,
          (if T.live (ext w (π, i)) then
            T.z w / T.z (ext w (π, i)) * (T.Bw w π i / b t w (π, i)) *
              (v (t + 1) (ext w (π, i)) - T.z (ext w (π, i)) * a (t + 1) (ext w (π, i)))
          else 0) := by
  have hz := (T.z_pos w hw).ne'
  have hX := T.stab_Xs_d hd b hb a v w π
  have hrec : 1 / T.z w = 1 + 1 / ((d : ℝ) * qd d) * ∏ j : Fin d, T.zc w π j / qd d :=
    T.recurrence w hw π
  have hlast : T.res b a v w π (Fin.last d) = a t w - v t w - T.Xs b v w π d / d := by
    simp [res]
  set G : Fin d → ℝ := fun i => if T.live (ext w (π, i)) then
      (v (t + 1) (ext w (π, i)) - T.z (ext w (π, i)) * a (t + 1) (ext w (π, i))) /
        (T.z (ext w (π, i)) * b t w (π, i)) else 0 with hG
  have hE : ∀ i : Fin d, T.stabE b a v w π i = T.res b a v w π i.castSucc + G i := by
    intro i
    simp only [stabE, dif_pos i.isLt, Fin.eta, hG]
    rfl
  have hS : ∑ i : Fin d, T.Bw w π i * T.stabE b a v w π i =
      ∑ i : Fin d, T.Bw w π i * T.res b a v w π i.castSucc + ∑ i : Fin d, T.Bw w π i * G i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hE]; ring)
  have hF : ∑ i : Fin d,
          (if T.live (ext w (π, i)) then
            T.z w / T.z (ext w (π, i)) * (T.Bw w π i / b t w (π, i)) *
              (v (t + 1) (ext w (π, i)) - T.z (ext w (π, i)) * a (t + 1) (ext w (π, i)))
          else 0) = T.z w * ∑ i : Fin d, T.Bw w π i * G i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hG]
    split_ifs with hl
    · have hzi := (T.z_pos _ hl).ne'
      have hbi := (hb t w (π, i)).ne'
      field_simp
    · simp
  rw [hF, hlast, hX, hS]
  set P := ∏ j : Fin d, T.zc w π j / qd d
  have h1 : T.z w * (1 + 1 / ((d : ℝ) * qd d) * P) = 1 := by
    rw [← hrec]; field_simp
  linear_combination (-v t w) * h1

open Classical in
/-- **Adjoint identity** (paper eq:adjoint, averaged over the order): at a live history,
`ξ = -z ρ̄ - (d!·d)⁻¹ ∑_{ℓ live} (z/z_ℓ)(B_ℓ/b_ℓ) ξ_ℓ`. -/
theorem adjoint_identity (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) (a v : Fn d)
    {t : ℕ} (w : Word d t) (hw : T.live w) :
    v t w - T.z w * a t w =
      -T.z w * T.rhoBar b a v w -
        (((d.factorial * d : ℕ) : ℝ))⁻¹ * ∑ ℓ : Letter d,
          (if T.live (ext w ℓ) then
            T.z w / T.z (ext w ℓ) * (T.Bw w ℓ.1 ℓ.2 / b t w ℓ) *
              (v (t + 1) (ext w ℓ) - T.z (ext w ℓ) * a (t + 1) (ext w ℓ))
          else 0) := by
  unfold rhoBar
  have hfac : ((d.factorial : ℝ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hcard : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) = d.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hsum : ∑ π : Equiv.Perm (Fin d), (v t w - T.z w * a t w) =
      (d.factorial : ℝ) * (v t w - T.z w * a t w) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hpi := fun π => T.stab_adjoint_pi hd b hb a v w hw π
  rw [Finset.sum_congr rfl (fun π _ => hpi π), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Fintype.sum_prod_type]
  have hX : v t w - T.z w * a t w =
      ((d.factorial : ℝ))⁻¹ * ((d.factorial : ℝ) * (v t w - T.z w * a t w)) := by
    field_simp
  rw [hX, ← hsum]
  push_cast
  rw [mul_inv]
  ring

/-! ### Helpers for the root error expansion -/

theorem stab_W_ext (b : Factor d) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    T.W b (t + 1) (ext w ℓ) = T.W b t w * T.Bw w ℓ.1 ℓ.2 / b t w ℓ := by
  simp only [W, ext, Fin.tail_cons, Fin.cons_zero]

theorem stab_mass_succ (t : ℕ) :
    mass d (t + 1) = mass d t * (((d.factorial * d : ℕ) : ℝ))⁻¹ := by
  simp only [mass, pow_succ]

theorem stab_mass_nonneg (t : ℕ) : 0 ≤ mass d t := by
  unfold mass; positivity

open Classical in
/-- `η(w) = [w live] μ(w) W(w) ξ(w)/z(w)` with `ξ = v - z a`. -/
noncomputable def stabEta (b : Factor d) (a v : Fn d) (t : ℕ) (w : Word d t) : ℝ :=
  if T.live w then mass d t * T.W b t w * ((v t w - T.z w * a t w) / T.z w) else 0

open Classical in
/-- One level of the unrolled adjoint identity: `η(w) + ∑_ℓ η(wℓ) = -[w live] μ W ρ̄`. -/
theorem stab_eta_level (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) (a v : Fn d)
    {t : ℕ} (w : Word d t) :
    T.stabEta b a v t w + ∑ ℓ : Letter d, T.stabEta b a v (t + 1) (ext w ℓ) =
      -(if T.live w then mass d t * T.W b t w * T.rhoBar b a v w else 0) := by
  by_cases hw : T.live w
  · have hz := (T.z_pos w hw).ne'
    have hsum : ∑ ℓ : Letter d, T.stabEta b a v (t + 1) (ext w ℓ) =
        mass d t * T.W b t w * (((d.factorial * d : ℕ) : ℝ))⁻¹ / T.z w * ∑ ℓ : Letter d,
          (if T.live (ext w ℓ) then
            T.z w / T.z (ext w ℓ) * (T.Bw w ℓ.1 ℓ.2 / b t w ℓ) *
              (v (t + 1) (ext w ℓ) - T.z (ext w ℓ) * a (t + 1) (ext w ℓ))
          else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      simp only [stabEta]
      split_ifs with hl
      · rw [T.stab_W_ext, stab_mass_succ]
        have hzl := (T.z_pos _ hl).ne'
        have hbl := (hb t w ℓ).ne'
        field_simp
      · simp
    rw [hsum, stabEta, if_pos hw, if_pos hw, T.adjoint_identity hd b hb a v w hw]
    field_simp
    ring
  · have h0 : ∀ ℓ, T.stabEta b a v (t + 1) (ext w ℓ) = 0 := fun ℓ => by
      simp only [stabEta]
      rw [if_neg (fun h => hw (T.live_of_ext w ℓ h))]
    rw [stabEta, if_neg hw, if_neg hw, Finset.sum_eq_zero (fun ℓ _ => h0 ℓ)]
    simp

/-- Alternating telescoping: `S_t + S_{t+1} = H_t` and `S_M = 0` give
`S_0 = ∑_{t<M} (-1)^t H_t`. -/
theorem stab_alt (S H : ℕ → ℝ) (h : ∀ t, S t + S (t + 1) = H t) (M : ℕ) (hM : S M = 0) :
    S 0 = ∑ t ∈ Finset.range M, (-1 : ℝ) ^ t * H t := by
  have key : ∀ m, S 0 = ∑ t ∈ Finset.range m, (-1 : ℝ) ^ t * H t + (-1 : ℝ) ^ m * S m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← h m, pow_succ]
      ring
  rw [key M, hM, mul_zero, add_zero]

open Classical in
/-- Unrolled form: `ξ(∅) = -z(∅) ∑_{t<N} (-1)^t ∑_{|w|=t, live} μ(w) W(w) ρ̄(w)`. -/
theorem root_error_expansion (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ)
    (a v : Fn d) (ha : a 0 (hroot d) = 1) :
    v 0 (hroot d) - T.z (hroot d) =
      -T.z (hroot d) * ∑ t ∈ Finset.range N, (-1 : ℝ) ^ t *
        ∑ w : Word d t, (if T.live w then mass d t * T.W b t w * T.rhoBar b a v w else 0) := by
  have hlev : ∀ t, (∑ w : Word d t, T.stabEta b a v t w) +
      ∑ u : Word d (t + 1), T.stabEta b a v (t + 1) u =
      -∑ w : Word d t, (if T.live w then mass d t * T.W b t w * T.rhoBar b a v w else 0) := by
    intro t
    rw [← stab_sum_ext (T.stabEta b a v (t + 1)), ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun w _ => T.stab_eta_level hd b hb a v w)
  have hN : ∑ w : Word d N, T.stabEta b a v N w = 0 :=
    Finset.sum_eq_zero (fun w _ => by simp [stabEta, T.not_live_N w])
  have h0 := stab_alt (fun t => ∑ w : Word d t, T.stabEta b a v t w) _ hlev N hN
  rw [Fintype.sum_subsingleton _ (hroot d)] at h0
  have hz := T.z_pos _ T.live_root
  have hW0 : T.W b 0 (hroot d) = 1 := rfl
  have hm0 : mass d 0 = 1 := by simp [mass]
  simp only [stabEta, if_pos T.live_root, ha, hm0, hW0, one_mul, mul_one] at h0
  rw [div_eq_iff hz.ne'] at h0
  rw [h0]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- Pointwise bound on the source term: `ρ̄² ≤ q^{-2d} (d+1) E_π ∑_k r_k²`. -/
theorem rhoBar_sq_le (hd : 2 ≤ d) (b : Factor d) (a v : Fn d) {t : ℕ} (w : Word d t) :
    (T.rhoBar b a v w) ^ 2 ≤ ((qd d)⁻¹ ^ d) ^ 2 * (d + 1) *
      (((d.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2) := by
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hM1 : 1 ≤ (qd d)⁻¹ ^ d := one_le_pow₀ ((one_le_inv₀ hq).mpr hq1.le)
  have hM0 : 0 ≤ (qd d)⁻¹ ^ d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have hdinv0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
  set ρ : Equiv.Perm (Fin d) → ℝ := fun π => T.res b a v w π (Fin.last d) +
      (d : ℝ)⁻¹ * ∑ i : Fin d, T.Bw w π i * T.res b a v w π i.castSucc with hρdef
  have hρ : ∀ π : Equiv.Perm (Fin d), (ρ π) ^ 2 ≤
      ((qd d)⁻¹ ^ d) ^ 2 * (d + 1) * ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2 := by
    intro π
    have h1 : |ρ π| ≤ (qd d)⁻¹ ^ d * ∑ k : Fin (d + 1), |T.res b a v w π k| := by
      rw [Fin.sum_univ_castSucc, mul_add, add_comm]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact le_mul_of_one_le_left (abs_nonneg _) hM1
      · rw [abs_mul, abs_of_nonneg hdinv0, Finset.mul_sum]
        calc (d : ℝ)⁻¹ * |∑ i : Fin d, T.Bw w π i * T.res b a v w π i.castSucc|
            ≤ 1 * ∑ i : Fin d, |T.Bw w π i * T.res b a v w π i.castSucc| :=
              mul_le_mul hdinv (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
          _ ≤ ∑ i : Fin d, (qd d)⁻¹ ^ d * |T.res b a v w π i.castSucc| := by
              rw [one_mul]
              refine Finset.sum_le_sum (fun i _ => ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (T.Bw_le hd w π i) (abs_nonneg _)
    have hcs : (∑ k : Fin (d + 1), |T.res b a v w π k|) ^ 2 ≤
        ((d : ℝ) + 1) * ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (d + 1))))
        (f := fun k => |T.res b a v w π k|)
      simpa [sq_abs] using this
    calc (ρ π) ^ 2 = |ρ π| ^ 2 := (sq_abs _).symm
      _ ≤ ((qd d)⁻¹ ^ d * ∑ k : Fin (d + 1), |T.res b a v w π k|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ((qd d)⁻¹ ^ d) ^ 2 * (∑ k : Fin (d + 1), |T.res b a v w π k|) ^ 2 := by ring
      _ ≤ ((qd d)⁻¹ ^ d) ^ 2 * (((d : ℝ) + 1) * ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2) := by
          gcongr
      _ = _ := by ring
  have hrb : T.rhoBar b a v w = ((d.factorial : ℝ))⁻¹ * ∑ π, ρ π := rfl
  have hJ : (∑ π, ρ π) ^ 2 ≤ (d.factorial : ℝ) * ∑ π, (ρ π) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin d)))) (f := ρ)
    rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [hrb, mul_pow]
  calc ((d.factorial : ℝ)⁻¹) ^ 2 * (∑ π, ρ π) ^ 2
      ≤ ((d.factorial : ℝ)⁻¹) ^ 2 * ((d.factorial : ℝ) * ∑ π, (ρ π) ^ 2) := by gcongr
    _ = ((d.factorial : ℝ))⁻¹ * ∑ π, (ρ π) ^ 2 := by field_simp
    _ ≤ ((d.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin d),
          ((qd d)⁻¹ ^ d) ^ 2 * (d + 1) * ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2 := by
        gcongr with π
        exact hρ π
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **Stability lemma (A4).** -/
theorem stability (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) (a v : Fn d)
    (ha : a 0 (hroot d) = 1) {K : ℝ} (hK : 0 ≤ K)
    (hW : ∀ t < N, T.levelNormSq (T.W b) t ≤ K ^ 2) :
    |v 0 (hroot d) - T.z (hroot d)| ≤
      (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt N * Real.sqrt (T.loss b a v) := by
  classical
  have hexp := T.root_error_expansion hd b hb a v ha
  have hz0 := T.z_pos _ T.live_root
  have hz1 := T.z_le_one _ T.live_root
  have hq := qd_pos hd
  have hM0 : 0 ≤ (qd d)⁻¹ ^ d := by positivity
  let Y : ℕ → ℝ := fun t => ∑ w : Word d t,
    (if T.live w then mass d t * T.W b t w * T.rhoBar b a v w else 0)
  let L : ℕ → ℝ := fun t => ∑ w : Word d t,
    (if T.live w then mass d t * (T.rhoBar b a v w) ^ 2 else 0)
  let Lo : ℕ → ℝ := fun t => ∑ w : Word d t,
    if T.live w then
      mass d t * (((d.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2)
    else 0
  have hloss : T.loss b a v = ∑ t ∈ Finset.range N, Lo t := rfl
  have hLo0 : ∀ t, 0 ≤ Lo t := fun t => Finset.sum_nonneg (fun w _ => by
    have hm := stab_mass_nonneg (d := d) t
    split_ifs
    · positivity
    · exact le_rfl)
  have hL0 : ∀ t, 0 ≤ L t := fun t => Finset.sum_nonneg (fun w _ => by
    have hm := stab_mass_nonneg (d := d) t
    split_ifs
    · positivity
    · exact le_rfl)
  have hloss0 : 0 ≤ T.loss b a v := by
    rw [hloss]; exact Finset.sum_nonneg (fun t _ => hLo0 t)
  -- the root error is bounded by the sum of the level sums
  have h1 : |v 0 (hroot d) - T.z (hroot d)| ≤ ∑ t ∈ Finset.range N, |Y t| := by
    rw [hexp, abs_mul, abs_neg, abs_of_pos hz0]
    calc T.z (hroot d) * |∑ t ∈ Finset.range N, (-1 : ℝ) ^ t * Y t|
        ≤ 1 * |∑ t ∈ Finset.range N, (-1 : ℝ) ^ t * Y t| := by gcongr
      _ ≤ ∑ t ∈ Finset.range N, |(-1 : ℝ) ^ t * Y t| := by
          rw [one_mul]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ Finset.range N, |Y t| := by simp [abs_mul]
  -- Cauchy–Schwarz on each level
  have h2 : ∀ t ∈ Finset.range N, (Y t) ^ 2 ≤ K ^ 2 * L t := by
    intro t ht
    have hm := stab_mass_nonneg (d := d) t
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Word d t))
      (r := fun w => if T.live w then mass d t * T.W b t w * T.rhoBar b a v w else 0)
      (f := fun w => if T.live w then mass d t * (T.W b t w) ^ 2 else 0)
      (g := fun w => if T.live w then mass d t * (T.rhoBar b a v w) ^ 2 else 0)
      (fun w _ => by split_ifs <;> [positivity; exact le_rfl])
      (fun w _ => by split_ifs <;> [positivity; exact le_rfl])
      (fun w _ => by split_ifs <;> [exact le_of_eq (by ring); simp])
    calc (Y t) ^ 2 ≤ T.levelNormSq (T.W b) t * L t := hcs
      _ ≤ K ^ 2 * L t := mul_le_mul_of_nonneg_right (hW t (Finset.mem_range.1 ht)) (hL0 t)
  -- the source term is controlled by the loss
  have h3 : ∀ t, L t ≤ ((qd d)⁻¹ ^ d) ^ 2 * (d + 1) * Lo t := by
    intro t
    simp only [L, Lo]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun w _ => ?_)
    split_ifs
    · have hm := stab_mass_nonneg (d := d) t
      have := T.rhoBar_sq_le hd b a v w
      calc mass d t * (T.rhoBar b a v w) ^ 2 ≤ mass d t * (((qd d)⁻¹ ^ d) ^ 2 * (d + 1) *
            (((d.factorial : ℝ))⁻¹ *
              ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2)) :=
            mul_le_mul_of_nonneg_left this hm
        _ = _ := by ring
    · simp
  -- Cauchy–Schwarz over the levels
  have h4 : (∑ t ∈ Finset.range N, |Y t|) ^ 2 ≤ N * ∑ t ∈ Finset.range N, (Y t) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun t => |Y t|)
    simpa [sq_abs] using this
  have hR : ((qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt N * Real.sqrt (T.loss b a v)) ^ 2
      = ((qd d)⁻¹ ^ d) ^ 2 * (d + 1) * K ^ 2 * N * T.loss b a v := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hloss0]
  have h5 : (∑ t ∈ Finset.range N, |Y t|) ^ 2 ≤
      ((qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt N * Real.sqrt (T.loss b a v)) ^ 2 := by
    rw [hR]
    calc (∑ t ∈ Finset.range N, |Y t|) ^ 2 ≤ N * ∑ t ∈ Finset.range N, (Y t) ^ 2 := h4
      _ ≤ N * ∑ t ∈ Finset.range N, K ^ 2 * (((qd d)⁻¹ ^ d) ^ 2 * (d + 1) * Lo t) := by
          gcongr with t ht
          exact (h2 t ht).trans (by gcongr; exact h3 t)
      _ = ((qd d)⁻¹ ^ d) ^ 2 * (d + 1) * K ^ 2 * N * ∑ t ∈ Finset.range N, Lo t := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = _ := by rw [hloss]
  have h6 : ∑ t ∈ Finset.range N, |Y t| ≤
      (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt N * Real.sqrt (T.loss b a v) :=
    (pow_le_pow_iff_left₀ (Finset.sum_nonneg (fun t _ => abs_nonneg _)) (by positivity)
      two_ne_zero).mp h5
  exact h1.trans h6

/-! ### Helpers for the boundedness of the residual map -/

open Classical in
/-- Local size `|α| + |β|` of the predictions at the children (indices `< d`) and at the
history itself (index `d`), for the order `π`. -/
noncomputable def stabG (α β : Fn d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : ℝ :=
  if h : (k : ℕ) < d then
    (if T.live (ext w (π, ⟨k, h⟩)) then
      |α (t + 1) (ext w (π, ⟨k, h⟩))| + |β (t + 1) (ext w (π, ⟨k, h⟩))| else 0)
  else |α t w| + |β t w|

open Classical in
/-- Local squared size `α² + β²`, indexed as `stabG`. -/
noncomputable def stabPhi (α β : Fn d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : ℝ :=
  if h : (k : ℕ) < d then
    (if T.live (ext w (π, ⟨k, h⟩)) then
      α (t + 1) (ext w (π, ⟨k, h⟩)) ^ 2 + β (t + 1) (ext w (π, ⟨k, h⟩)) ^ 2 else 0)
  else α t w ^ 2 + β t w ^ 2

theorem stabG_nonneg (α β : Fn d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : 0 ≤ T.stabG α β w π k := by
  unfold stabG
  split_ifs <;> positivity

theorem stabG_le_sum (α β : Fn d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : T.stabG α β w π k ≤ ∑ k', T.stabG α β w π k' :=
  Finset.single_le_sum (fun k' _ => T.stabG_nonneg α β w π k') (Finset.mem_univ k)

theorem stab_abs_add_sq (x y : ℝ) : (|x| + |y|) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]

theorem stabG_sq_le (α β : Fn d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : (T.stabG α β w π k) ^ 2 ≤ 2 * T.stabPhi α β w π k := by
  unfold stabG stabPhi
  split_ifs
  · exact stab_abs_add_sq _ _
  · simp
  · exact stab_abs_add_sq _ _

open Classical in
theorem stabPhi_sum (α β : Fn d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) :
    ∑ k, T.stabPhi α β w π k = (α t w ^ 2 + β t w ^ 2) + ∑ j : Fin d,
      (if T.live (ext w (π, j)) then
        α (t + 1) (ext w (π, j)) ^ 2 + β (t + 1) (ext w (π, j)) ^ 2 else 0) := by
  rw [Fin.sum_univ_castSucc, add_comm]
  congr 1
  · simp [stabPhi]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [stabPhi, j.isLt]

/-- `|X_i| ≤ (K/q)^{i+1} ∑_k G_k`. -/
theorem stab_Xs_bound (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) (b : Factor d)
    (hbK : ∀ t w ℓ, K⁻¹ ≤ b t w ℓ) (α β : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) (i : ℕ) :
    |T.Xs b β w π i| ≤ ((qd d)⁻¹ * K) ^ (i + 1) * ∑ k, T.stabG α β w π k := by
  have hq := qd_pos hd
  have hQ : 1 ≤ (qd d)⁻¹ := (one_le_inv₀ hq).mpr (qd_lt_one hd).le
  have hΛ : 1 ≤ (qd d)⁻¹ * K := by nlinarith
  have hF0 : 0 ≤ ∑ k, T.stabG α β w π k :=
    Finset.sum_nonneg (fun k _ => T.stabG_nonneg α β w π k)
  induction i with
  | zero =>
    rw [Xs.eq_1, abs_div, abs_of_pos hq, zero_add, pow_one]
    have hβ : |β t w| ≤ ∑ k, T.stabG α β w π k := by
      refine le_trans ?_ (T.stabG_le_sum α β w π (Fin.last d))
      simp [stabG]
    calc |β t w| / qd d = (qd d)⁻¹ * 1 * |β t w| := by ring
      _ ≤ (qd d)⁻¹ * K * ∑ k, T.stabG α β w π k := by gcongr
  | succ i ih =>
    rw [Xs.eq_2]
    have hpow : ((qd d)⁻¹ * K) ^ (i + 1) ≤ ((qd d)⁻¹ * K) ^ (i + 1 + 1) :=
      pow_le_pow_right₀ hΛ (by omega)
    have h1 : 1 ≤ ((qd d)⁻¹ * K) ^ (i + 1) := one_le_pow₀ hΛ
    split_ifs with h hl
    · have hbi := hbK t w (π, ⟨i, h⟩)
      have hbpos : 0 < b t w (π, ⟨i, h⟩) := lt_of_lt_of_le (by positivity) hbi
      have hinvb : (b t w (π, ⟨i, h⟩))⁻¹ ≤ K := by
        rw [inv_le_comm₀ hbpos (by positivity)]; exact hbi
      have hβi : |β (t + 1) (ext w (π, ⟨i, h⟩))| ≤ ∑ k, T.stabG α β w π k := by
        refine le_trans ?_ (T.stabG_le_sum α β w π ⟨i, by omega⟩)
        simp [stabG, h, hl]
      rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hbpos]
      calc |β (t + 1) (ext w (π, ⟨i, h⟩))| / (qd d * b t w (π, ⟨i, h⟩))
          = (qd d)⁻¹ * (b t w (π, ⟨i, h⟩))⁻¹ * |β (t + 1) (ext w (π, ⟨i, h⟩))| := by
            field_simp
        _ ≤ (qd d)⁻¹ * K * ∑ k, T.stabG α β w π k := by gcongr
        _ ≤ ((qd d)⁻¹ * K) ^ (i + 1) * ((qd d)⁻¹ * K) * ∑ k, T.stabG α β w π k :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h1) hF0
        _ = _ := by ring
    · rw [abs_div, abs_of_pos hq]
      calc |T.Xs b β w π i| / qd d = (qd d)⁻¹ * |T.Xs b β w π i| := by ring
        _ ≤ ((qd d)⁻¹ * K) * (((qd d)⁻¹ * K) ^ (i + 1) * ∑ k, T.stabG α β w π k) := by
            gcongr
            nlinarith
        _ = _ := by rw [pow_succ]; ring
    · exact ih.trans (by gcongr)

/-- Each residual is bounded by `2 (K/q)^{d+1} ∑_k G_k`. -/
theorem stab_res_bound (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) (b : Factor d)
    (hbK : ∀ t w ℓ, K⁻¹ ≤ b t w ℓ) (α β : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    |T.res b α β w π k| ≤ 2 * ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k := by
  have hq := qd_pos hd
  have hQ : 1 ≤ (qd d)⁻¹ := (one_le_inv₀ hq).mpr (qd_lt_one hd).le
  have hΛ : 1 ≤ (qd d)⁻¹ * K := by nlinarith
  have hF0 : 0 ≤ ∑ k, T.stabG α β w π k :=
    Finset.sum_nonneg (fun k _ => T.stabG_nonneg α β w π k)
  have hX : ∀ i, i ≤ d → |T.Xs b β w π i| ≤
      ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k := fun i hi =>
    (T.stab_Xs_bound hd hK b hbK α β w π i).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (by omega)) hF0)
  have hKΛ : K ≤ ((qd d)⁻¹ * K) ^ (d + 1) := by
    calc K ≤ (qd d)⁻¹ * K := by nlinarith
      _ = ((qd d)⁻¹ * K) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hΛ (by omega)
  have h1 : 1 ≤ ((qd d)⁻¹ * K) ^ (d + 1) := one_le_pow₀ hΛ
  unfold res
  split_ifs with h hl
  · have hbi := hbK t w (π, ⟨k, h⟩)
    have hbpos : 0 < b t w (π, ⟨k, h⟩) := lt_of_lt_of_le (by positivity) hbi
    have hinvb : (b t w (π, ⟨k, h⟩))⁻¹ ≤ K := by
      rw [inv_le_comm₀ hbpos (by positivity)]; exact hbi
    have hαk : |α (t + 1) (ext w (π, ⟨k, h⟩))| ≤ ∑ k, T.stabG α β w π k := by
      refine le_trans ?_ (T.stabG_le_sum α β w π k)
      simp [stabG, h, hl]
    have hXk := hX k (by omega)
    calc |α (t + 1) (ext w (π, ⟨k, h⟩)) / b t w (π, ⟨k, h⟩) - T.Xs b β w π k|
        ≤ |α (t + 1) (ext w (π, ⟨k, h⟩)) / b t w (π, ⟨k, h⟩)| + |T.Xs b β w π k| := abs_sub _ _
      _ = (b t w (π, ⟨k, h⟩))⁻¹ * |α (t + 1) (ext w (π, ⟨k, h⟩))| + |T.Xs b β w π k| := by
          rw [abs_div, abs_of_pos hbpos]; ring
      _ ≤ K * ∑ k, T.stabG α β w π k +
          ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k := by gcongr
      _ ≤ ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k +
          ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k := by gcongr
      _ = _ := by ring
  · simp only [abs_zero]; positivity
  · have hXd := hX d le_rfl
    have hαβ : |α t w| + |β t w| ≤ ∑ k, T.stabG α β w π k := by
      refine le_trans ?_ (T.stabG_le_sum α β w π (Fin.last d))
      simp [stabG]
    have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hdiv : |T.Xs b β w π d / d| ≤ |T.Xs b β w π d| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d)]
      exact div_le_self (abs_nonneg _) hd0
    calc |α t w - β t w - T.Xs b β w π d / d|
        ≤ |α t w - β t w| + |T.Xs b β w π d / d| := abs_sub _ _
      _ ≤ |α t w| + |β t w| + |T.Xs b β w π d| := by gcongr; exact abs_sub _ _
      _ ≤ 1 * ∑ k, T.stabG α β w π k +
          ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k := by
          rw [one_mul]; gcongr
      _ ≤ ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k +
          ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k := by gcongr
      _ = _ := by ring

/-- `∑_k r_k² ≤ 8 (d+1)² (K/q)^{2(d+1)} ∑_k Φ_k`. -/
theorem stab_res_sq_le (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) (b : Factor d)
    (hbK : ∀ t w ℓ, K⁻¹ ≤ b t w ℓ) (α β : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) :
    ∑ k : Fin (d + 1), (T.res b α β w π k) ^ 2 ≤
      8 * ((d : ℝ) + 1) ^ 2 * (((qd d)⁻¹ * K) ^ (d + 1)) ^ 2 *
        ∑ k, T.stabPhi α β w π k := by
  have h1 : ∀ k, (T.res b α β w π k) ^ 2 ≤
      4 * (((qd d)⁻¹ * K) ^ (d + 1)) ^ 2 * (∑ k, T.stabG α β w π k) ^ 2 := by
    intro k
    have hb := T.stab_res_bound hd hK b hbK α β w π k
    calc (T.res b α β w π k) ^ 2 = |T.res b α β w π k| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * ((qd d)⁻¹ * K) ^ (d + 1) * ∑ k, T.stabG α β w π k) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := by ring
  have h2 : (∑ k, T.stabG α β w π k) ^ 2 ≤ ((d : ℝ) + 1) * ∑ k, (T.stabG α β w π k) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (d + 1))))
      (f := T.stabG α β w π)
    simpa using this
  have h3 : ∑ k, (T.stabG α β w π k) ^ 2 ≤ 2 * ∑ k, T.stabPhi α β w π k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => T.stabG_sq_le α β w π k)
  calc ∑ k : Fin (d + 1), (T.res b α β w π k) ^ 2
      ≤ ∑ _k : Fin (d + 1),
          4 * (((qd d)⁻¹ * K) ^ (d + 1)) ^ 2 * (∑ k, T.stabG α β w π k) ^ 2 :=
        Finset.sum_le_sum (fun k _ => h1 k)
    _ = ((d : ℝ) + 1) *
          (4 * (((qd d)⁻¹ * K) ^ (d + 1)) ^ 2 * (∑ k, T.stabG α β w π k) ^ 2) := by simp
    _ ≤ ((d : ℝ) + 1) * (4 * (((qd d)⁻¹ * K) ^ (d + 1)) ^ 2 *
          (((d : ℝ) + 1) * (2 * ∑ k, T.stabPhi α β w π k))) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by ring

/-- **First inequality of the stability lemma**: the residual map is bounded, with a constant
depending only on `d` and the lower bound `K⁻¹` on the step factors (uniform in the tree). -/
theorem loss_le_dist (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : DeletionTree d N) (b : Factor d),
      (∀ t w ℓ, K⁻¹ ≤ b t w ℓ) → ∀ a v : Fn d,
        T.loss b a v ≤ C * ∑ t ∈ Finset.range N,
          (T.levelNormSq (a - T.exactA b) t + T.levelNormSq (v - T.exactV b) t) := by
  classical
  have hq := qd_pos hd
  have hK0 : 0 < K := by linarith
  refine ⟨8 * ((d : ℝ) + 1) ^ 2 * (((qd d)⁻¹ * K) ^ (d + 1)) ^ 2 * ((d : ℝ) + 1),
    by positivity, ?_⟩
  intro N T b hbK a v
  set C1 := 8 * ((d : ℝ) + 1) ^ 2 * (((qd d)⁻¹ * K) ^ (d + 1)) ^ 2 with hC1def
  have hC1 : 0 ≤ C1 := by positivity
  have hbpos : ∀ t w ℓ, 0 < b t w ℓ := fun t w ℓ => lt_of_lt_of_le (by positivity) (hbK t w ℓ)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  -- at live histories the residuals only see the differences from the exact pair
  have hres : ∀ t (w : Word d t), T.live w → ∀ π k,
      T.res b a v w π k = T.res b (a - T.exactA b) (v - T.exactV b) w π k := by
    intro t w hw π k
    rw [T.res_sub b a v (T.exactA b) (T.exactV b) w π k, T.res_exact hd b hbpos w hw π k,
      sub_zero]
  set α := a - T.exactA b with hα
  set β := v - T.exactV b with hβ
  let n : ℕ → ℝ := fun t => ∑ u : Word d t,
    (if T.live u then mass d t * (α t u ^ 2 + β t u ^ 2) else 0)
  have hn_eq : ∀ t, T.levelNormSq α t + T.levelNormSq β t = n t := by
    intro t
    simp only [levelNormSq, n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs <;> ring
  have hn0 : ∀ t, 0 ≤ n t := fun t => Finset.sum_nonneg (fun u _ => by
    have hm := stab_mass_nonneg (d := d) t
    split_ifs
    · positivity
    · exact le_rfl)
  have hnN : n N = 0 := Finset.sum_eq_zero (fun u _ => by simp [T.not_live_N u])
  -- pointwise bound at a history `w`
  have hpt : ∀ t (w : Word d t),
      (if T.live w then mass d t * (((d.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2) else 0) ≤
      C1 * ((if T.live w then mass d t * (α t w ^ 2 + β t w ^ 2) else 0) +
        (d : ℝ) * ∑ ℓ : Letter d, (if T.live (ext w ℓ) then
          mass d (t + 1) * (α (t + 1) (ext w ℓ) ^ 2 + β (t + 1) (ext w ℓ) ^ 2) else 0)) := by
    intro t w
    have hm := stab_mass_nonneg (d := d) t
    have hm1 := stab_mass_nonneg (d := d) (t + 1)
    have hch : 0 ≤ ∑ ℓ : Letter d, (if T.live (ext w ℓ) then
          mass d (t + 1) * (α (t + 1) (ext w ℓ) ^ 2 + β (t + 1) (ext w ℓ) ^ 2) else 0) :=
      Finset.sum_nonneg (fun ℓ _ => by split_ifs <;> positivity)
    split_ifs with hw
    · have hc : ∑ ℓ : Letter d, (if T.live (ext w ℓ) then
              mass d (t + 1) * (α (t + 1) (ext w ℓ) ^ 2 + β (t + 1) (ext w ℓ) ^ 2) else 0) =
            mass d (t + 1) * ∑ π : Equiv.Perm (Fin d), ∑ j : Fin d,
              (if T.live (ext w (π, j)) then
                α (t + 1) (ext w (π, j)) ^ 2 + β (t + 1) (ext w (π, j)) ^ 2 else 0) := by
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> simp
      have hstep : mass d t * (((d.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin d),
            ∑ k, T.stabPhi α β w π k) =
          mass d t * (α t w ^ 2 + β t w ^ 2) + (d : ℝ) * ∑ ℓ : Letter d,
            (if T.live (ext w ℓ) then
              mass d (t + 1) * (α (t + 1) (ext w ℓ) ^ 2 + β (t + 1) (ext w ℓ) ^ 2) else 0) := by
        rw [hc]
        simp only [T.stabPhi_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        rw [stab_mass_succ]
        push_cast
        field_simp
      calc mass d t * (((d.factorial : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2)
          = mass d t * (((d.factorial : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b α β w π k) ^ 2) := by
            simp only [hres t w hw]
        _ ≤ mass d t * (((d.factorial : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin d), C1 * ∑ k, T.stabPhi α β w π k) := by
            gcongr with π
            exact T.stab_res_sq_le hd hK b hbK α β w π
        _ = C1 * (mass d t * (((d.factorial : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin d), ∑ k, T.stabPhi α β w π k)) := by
            rw [← Finset.mul_sum]; ring
        _ = _ := by rw [hstep]
    · rw [zero_add]
      exact mul_nonneg hC1 (mul_nonneg hdpos.le hch)
  -- level bound
  have hlev : ∀ t, (∑ w : Word d t, (if T.live w then mass d t * (((d.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2) else 0)) ≤
      C1 * (n t + d * n (t + 1)) := by
    intro t
    have hsx : ∑ w : Word d t, ∑ ℓ : Letter d, (if T.live (ext w ℓ) then
          mass d (t + 1) * (α (t + 1) (ext w ℓ) ^ 2 + β (t + 1) (ext w ℓ) ^ 2) else 0) =
        n (t + 1) :=
      stab_sum_ext (fun u => if T.live u then
        mass d (t + 1) * (α (t + 1) u ^ 2 + β (t + 1) u ^ 2) else 0)
    calc _ ≤ ∑ w : Word d t, C1 * ((if T.live w then mass d t * (α t w ^ 2 + β t w ^ 2) else 0) +
          (d : ℝ) * ∑ ℓ : Letter d, (if T.live (ext w ℓ) then
            mass d (t + 1) * (α (t + 1) (ext w ℓ) ^ 2 + β (t + 1) (ext w ℓ) ^ 2) else 0)) :=
          Finset.sum_le_sum (fun w _ => hpt t w)
      _ = C1 * (n t + d * n (t + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsx]
  have hshift : ∑ t ∈ Finset.range N, n (t + 1) ≤ ∑ t ∈ Finset.range N, n t := by
    have e1 := Finset.sum_range_succ' n N
    have e2 := Finset.sum_range_succ n N
    linarith [hn0 0, hnN]
  calc T.loss b a v
      = ∑ t ∈ Finset.range N, ∑ w : Word d t, (if T.live w then mass d t *
          (((d.factorial : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2) else 0) := rfl
    _ ≤ ∑ t ∈ Finset.range N, C1 * (n t + d * n (t + 1)) :=
        Finset.sum_le_sum (fun t _ => hlev t)
    _ = C1 * (∑ t ∈ Finset.range N, n t + d * ∑ t ∈ Finset.range N, n (t + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ C1 * (∑ t ∈ Finset.range N, n t + d * ∑ t ∈ Finset.range N, n t) := by gcongr
    _ = C1 * ((d : ℝ) + 1) * ∑ t ∈ Finset.range N, n t := by ring
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl (fun t _ => (hn_eq t).symm)

end DeletionTree

end CritFPTAS
