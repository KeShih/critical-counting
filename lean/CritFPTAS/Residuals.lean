import CritFPTAS.Histories

/-!
# The signed linear residual system (A3)

Source: `proof/algorithm.md` §3 (A3), `paper/parts/ratios.tex` (eq:residual).

For predictions `a, v` (of `D·A` and `D·A·z`) and step factors `b`, at a live history `w` and an
order `π` the residuals are
`r_i = a_i/b_i - v_{i-1}/(q b_{i-1})` (`1 ≤ i ≤ d`) and `r_{d+1} = a - v - v_d/(d q b_d)`,
with `v_0 = v`, `b_0 = 1`, and at each failed slot `b_i = 1`, `v_i = a_i = v_{i-1}/(q b_{i-1})`.
We write `Xs i = v_i/(q b_i)` (after substitution); positions `1..d` are `Fin d` indices `0..d-1`
and `r_{d+1}` is the index `d : Fin (d+1)`.
-/

namespace CritFPTAS

/-- The scaling `D(P) = ∏ b` along a history. -/
noncomputable def Dw {d : ℕ} (b : Factor d) : Fn d
  | 0, _ => 1
  | t + 1, w => Dw b t (Fin.tail w) * b t (Fin.tail w) (w 0)

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

open Classical in
/-- `Xs i = v_i / (q b_i)` after substituting failed slots (`Xs 0 = v / q`). -/
noncomputable def Xs (b : Factor d) (v : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) : ℕ → ℝ
  | 0 => v t w / qd d
  | i + 1 =>
    if h : i < d then
      (if T.live (ext w (π, ⟨i, h⟩)) then
          v (t + 1) (ext w (π, ⟨i, h⟩)) / (qd d * b t w (π, ⟨i, h⟩))
        else Xs b v w π i / qd d)
    else Xs b v w π i

open Classical in
/-- The residuals `r_1, …, r_{d+1}` at `(w, π)`; index `k < d` is `r_{k+1}`, index `d` is
`r_{d+1}`. Failed slots have residual `0` by the substitution. -/
noncomputable def res (b : Factor d) (a v : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) : ℝ :=
  if h : (k : ℕ) < d then
    (if T.live (ext w (π, ⟨k, h⟩)) then
        a (t + 1) (ext w (π, ⟨k, h⟩)) / b t w (π, ⟨k, h⟩) - T.Xs b v w π k
      else 0)
  else a t w - v t w - T.Xs b v w π d / d

open Classical in
/-- The quadratic loss `‖R(a,v)‖²` of `proof/algorithm.md` §3 (unnormalized live measures,
average over orders, sum over the `d+1` residuals and over levels `t < N`). -/
noncomputable def loss (b : Factor d) (a v : Fn d) : ℝ :=
  ∑ t ∈ Finset.range N, ∑ w : Word d t,
    if T.live w then
      mass d t * (((d.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b a v w π k) ^ 2)
    else 0

/-- The adjoint weight `A^∨ / D` along a history (paper eq:reverse divided by `D`). -/
noncomputable def W (b : Factor d) : Fn d
  | 0, _ => 1
  | t + 1, w => W b t (Fin.tail w) * T.Bw (Fin.tail w) (w 0).1 (w 0).2 / b t (Fin.tail w) (w 0)

/-- The primal weight `A(P) = q^{-t-e(P)} Z(G_P)/Z(G)`, defined through (A1):
`A(P_i) = A(P) (z/q) ∏_{j<i} (z_j/q)`. -/
noncomputable def Aw : Fn d
  | 0, _ => 1
  | t + 1, w => Aw t (Fin.tail w) * (T.z (Fin.tail w) / qd d) *
      ∏ j ∈ Finset.univ.filter (fun j => j < (w 0).2), T.zc (Fin.tail w) (w 0).1 j / qd d

/-- The exact first unknown `D·A`. -/
noncomputable def exactA (b : Factor d) : Fn d := fun t w => Dw b t w * T.Aw t w

/-- The exact second unknown `D·A·z`. -/
noncomputable def exactV (b : Factor d) : Fn d := fun t w => Dw b t w * T.Aw t w * T.z w

/-- Linearity of the substituted sequence `Xs` in the prediction `v`. -/
private theorem res_Xs_sub (b : Factor d) (v v' : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) :
    ∀ i : ℕ, T.Xs b (v - v') w π i = T.Xs b v w π i - T.Xs b v' w π i
  | 0 => by simp only [Xs, Pi.sub_apply, sub_div]
  | i + 1 => by
    simp only [Xs]
    split_ifs
    · simp only [Pi.sub_apply, sub_div]
    · rw [res_Xs_sub b v v' w π i, sub_div]
    · exact res_Xs_sub b v v' w π i

private theorem res_Dw_ext (b : Factor d) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    Dw b (t + 1) (ext w ℓ) = Dw b t w * b t w ℓ := by
  simp only [Dw, ext, Fin.tail_cons, Fin.cons_zero]

private theorem res_Aw_ext {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    T.Aw (t + 1) (ext w (π, i)) = T.Aw t w * (T.z w / qd d) *
      ∏ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) < i), T.zc w π j / qd d := by
  simp only [Aw, ext, Fin.tail_cons, Fin.cons_zero]
  congr 2

private theorem res_filter_succ (i : ℕ) (h : i < d) :
    Finset.univ.filter (fun j : Fin d => (j : ℕ) < i + 1) =
      insert ⟨i, h⟩ (Finset.univ.filter (fun j : Fin d => (j : ℕ) < i)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Closed form of `Xs` at the exact pair: `Xs i = D A (z/q) ∏_{j<i} (z_j/q)`. -/
private theorem res_Xs_exact (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) {t : ℕ}
    (w : Word d t) (π : Equiv.Perm (Fin d)) :
    ∀ i : ℕ, i ≤ d → T.Xs b (T.exactV b) w π i = Dw b t w * T.Aw t w * (T.z w / qd d) *
      ∏ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) < i), T.zc w π j / qd d
  | 0, _ => by
    simp [Xs, exactV, mul_div_assoc]
  | i + 1, hi => by
    have h : i < d := hi
    have ih := res_Xs_exact hd b hb w π i h.le
    have hq := (qd_pos hd).ne'
    rw [res_filter_succ i h, Finset.prod_insert (by simp)]
    simp only [Xs, dif_pos h]
    split_ifs with hl
    · have hbne := (hb t w (π, ⟨i, h⟩)).ne'
      have hzc : T.zc w π ⟨i, h⟩ = T.z (ext w (π, ⟨i, h⟩)) := by simp [zc, hl]
      simp only [exactV, res_Dw_ext, res_Aw_ext, hzc]
      field_simp
    · have hzc : T.zc w π ⟨i, h⟩ = 1 := by simp [zc, hl]
      rw [ih, hzc]
      field_simp

/-- The residual map is linear in the predictions. -/
theorem res_sub (b : Factor d) (a v a' v' : Fn d) {t : ℕ} (w : Word d t)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    T.res b (a - a') (v - v') w π k = T.res b a v w π k - T.res b a' v' w π k := by
  unfold res
  split_ifs
  · simp only [Pi.sub_apply, res_Xs_sub]
    ring
  · simp
  · simp only [Pi.sub_apply, res_Xs_sub]
    ring

/-- **Exactness.** The exact pair `(D A, D A z)` has zero residuals at every live history; this is
(A1) combined with the failed-slot substitution. -/
theorem res_exact (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) {t : ℕ}
    (w : Word d t) (hw : T.live w) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    T.res b (T.exactA b) (T.exactV b) w π k = 0 := by
  have hq := (qd_pos hd).ne'
  unfold res
  split_ifs with hk hl
  · rw [res_Xs_exact T hd b hb w π k hk.le]
    have hbne := (hb t w (π, ⟨k, hk⟩)).ne'
    simp only [exactA, res_Dw_ext, res_Aw_ext]
    field_simp
    ring
  · rfl
  · rw [res_Xs_exact T hd b hb w π d le_rfl]
    have hall : Finset.univ.filter (fun j : Fin d => (j : ℕ) < d) = Finset.univ := by
      ext j
      simp
    rw [hall]
    have hz := (T.z_pos w hw).ne'
    have key : 1 / T.z w = 1 + 1 / ((d : ℝ) * qd d) * ∏ j : Fin d, T.zc w π j / qd d :=
      T.recurrence w hw π
    have key2 : T.z w * (1 + 1 / ((d : ℝ) * qd d) * ∏ j : Fin d, T.zc w π j / qd d) = 1 := by
      rw [← key]
      field_simp
    simp only [exactA, exactV]
    linear_combination (-(Dw b t w * T.Aw t w)) * key2

theorem loss_exact (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) :
    T.loss b (T.exactA b) (T.exactV b) = 0 := by
  unfold loss
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro w _
  split_ifs with hw
  · simp [T.res_exact hd b hb w hw]
  · rfl

theorem exactA_root (b : Factor d) : T.exactA b 0 (hroot d) = 1 := by
  simp [exactA, Dw, Aw]

theorem exactV_root (b : Factor d) : T.exactV b 0 (hroot d) = T.z (hroot d) := by
  simp [exactV, Dw, Aw]

end DeletionTree

end CritFPTAS
