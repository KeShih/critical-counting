import CriticalCounting.Walks.Prop31.Transport.WeightedPrep

/-!
# Transport/Weighted: Lemma 7.1, (eq:weighted)

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, Lemma 7.1):

> For `1 ≤ r ≤ 2`, `a > 0`, put `l_j = a + ‖Z_j‖` and `m_j = max(l_j, max_i l_{ji})`. Then
>   `E ∑_{j<σ} m_j^{r−2} D_j(Z_j)² ⪯ γ² (l_0^{r−2}‖Z_0‖² + E ∑_{j<σ} m_j^{r−2} S_j')`.  (eq:weighted)
> *Varying the weight.* Start at `s` and stop when `l_t` leaves `[l_s/2, 2l_s]`, or just before a
> step with `m_j > 4l_s`. … Apply (eq:variation) on the stopped segment with weight `l_s^{r−2}`.
> … Thus the expected sum `A` of weighted starting costs satisfies
> `A ≤ l_0^{r−2}‖Z_0‖² + C' E ∑_j m_j^{r−2} S_j' + C' ξ A`. Absorb and sum the second bound of
> (eq:variation) over the segments to get (eq:weighted).

`weighted`: with `G = (K+1)²γ²`, `ξ = 2 A₂ G`,
`β = 8ξ + 128 A₂ ξ + 16 d ξ + 4 d γ²` (`betaW`), under the hypotheses of `back`,
`E ∑_{j<σ} m_j^{r−2} D_j(Z_j)² ≤ β (l_v^{r−2}‖Z_v‖² + E ∑_{j<σ} m_j^{r−2} S_j')`.

Deviation: instead of the global absorption of `A`, we prove by strong induction on the depth
that `Φ(v) ≤ 4ξ l_v^{r−2}‖Z_v‖² + β Ψ(v)` for every subtree (renewal at scale exits and after
exceptional steps); the segments and the absorption are the same.  `β` depends linearly on `d`
("by bounded arity").
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]

/-- `β = 8ξ + 128 A₂ ξ + 16 d ξ + 4 d γ²` with `ξ = 2 A₂ (K+1)² γ²`. -/
def betaW (d : ℕ) (C c γ : ℝ) (K : ℕ) : ℝ :=
  (8 + 128 * A2 C c + 16 * d) * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) + 4 * d * γ ^ 2

variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {Z : Word d → ι → ℂ} {a r : ℝ}

/-- The weighted `D`-sum integrand `m^{r−2} D(Z)²`. -/
def fPhi (w : ι → ℝ) (R : Word d → Row d ι) (Z : Word d → ι → ℂ) (a r : ℝ) (y : Word d) : ℝ :=
  mW w Z a y ^ (r - 2) * (R y).D (Z y) ^ 2

/-- The weighted `S'`-sum integrand `m^{r−2} S'`. -/
def fPsi (w : ι → ℝ) (R : Word d → Row d ι) (Z : Word d → ι → ℂ) (a r : ℝ) (y : Word d) : ℝ :=
  mW w Z a y ^ (r - 2) * SpN w R Z y

/-- The starting cost `l^{r−2}‖Z‖²`. -/
def costW (w : ι → ℝ) (Z : Word d → ι → ℂ) (a r : ℝ) (y : Word d) : ℝ :=
  lW w Z a y ^ (r - 2) * nsq w (Z y)

lemma fPhi_nonneg (ha : 0 < a) (y : Word d) : 0 ≤ fPhi w R Z a r y :=
  mul_nonneg (Real.rpow_nonneg ((lW_pos ha y).le.trans (lW_le_mW y)) _) (sq_nonneg _)

lemma fPsi_nonneg (hw : ∀ x, 0 ≤ w x) (ha : 0 < a) (y : Word d) : 0 ≤ fPsi w R Z a r y :=
  mul_nonneg (Real.rpow_nonneg ((lW_pos ha y).le.trans (lW_le_mW y)) _) (SpN_nonneg hw y)

lemma costW_nonneg (hw : ∀ x, 0 ≤ w x) (ha : 0 < a) (y : Word d) : 0 ≤ costW w Z a r y :=
  mul_nonneg (Real.rpow_nonneg (lW_pos ha y).le _) (nsq_nonneg hw _)

lemma costW_le (hw : ∀ x, 0 ≤ w x) (ha : 0 < a) (y : Word d) :
    costW w Z a r y ≤ lW w Z a y ^ r := by
  unfold costW
  rw [← nrm_sq hw]
  exact rpow_cost_le' (lW_pos ha y) (nrm_nonneg _) (nrm_le_lW ha.le y)

section segment
variable {v : Word d} {n : ℕ}

/-- On the rows of the segment started at `v`, the weight is comparable to `l_v^{r−2}`. -/
lemma seg_weight (ha : 0 < a) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) {y : Word d}
    (hy : stopV stop w Z a v y = false) :
    mW w Z a y ^ (r - 2) ≤ 2 * lW w Z a v ^ (r - 2) ∧
      lW w Z a v ^ (r - 2) ≤ 4 * mW w Z a y ^ (r - 2) := by
  obtain ⟨_, h1, _, h3⟩ := stopV_false hy
  have hlv := lW_pos (w := w) (Z := Z) ha v
  have hm := (lW_pos (w := w) (Z := Z) ha y).trans_le (lW_le_mW y)
  refine ⟨?_, ?_⟩
  · exact (rpow_anti (by positivity) (h1.trans (lW_le_mW y)) hr2).trans (rpow_half_le hlv hr1)
  · exact (rpow_four_ge hlv hr1).trans (mul_le_mul_of_nonneg_left (rpow_anti hm h3 hr2)
      (by norm_num))

/-- The `D`-part of a segment: `≤ 8ξ Ψ_seg + 2ξ cost(v)`. -/
lemma seg_bound (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : 96 * C ^ 2 * γ ≤ c) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hG : 10 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) ≤ 1) (ha : 0 < a) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    tS (stopV stop w Z a v) (fPhi w R Z a r) v n ≤
      8 * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) *
          tS (stopV stop w Z a v) (fPsi w R Z a r) v n +
        2 * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) * costW w Z a r v := by
  have hw := h.w_nonneg
  set sV := stopV stop w Z a v
  have hTV := h.mono (stop' := sV) fun y hs => stop_le_stopV y hs
  set ξ := 2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)
  set lv := lW w Z a v
  have hlv := lW_pos (w := w) (Z := Z) ha v
  have hpv := Real.rpow_pos_of_pos hlv (r - 2)
  have hξ0 : 0 ≤ ξ := by have := A2_ge hC hc hc1; positivity
  have hJf : Jf sV R v n (Zp Z) = tS sV (fun y => (R y).D (Z y) ^ 2) v n := by
    rw [tS_eq_tE sV _ v n]; rfl
  have hJb := J_bound hTV hC hc hc1 hγ0 hγ1 hγ hK hG
  rw [hJf] at hJb
  set U := tS sV (SpN w R Z) v n
  set J := tS sV (fun y => (R y).D (Z y) ^ 2) v n
  have hS1 : tS sV (fPhi w R Z a r) v n ≤ 2 * lv ^ (r - 2) * J := by
    rw [← tS_mul_left]
    refine tS_mono sV fun x _ hs => ?_
    exact mul_le_mul_of_nonneg_right (seg_weight ha hr1 hr2 hs).1 (sq_nonneg _)
  have hS3 : lv ^ (r - 2) * U ≤ 4 * tS sV (fPsi w R Z a r) v n := by
    rw [← tS_mul_left, ← tS_mul_left]
    refine tS_mono sV fun x _ hs => ?_
    have := (seg_weight (stop := stop) ha hr1 hr2 hs).2
    have hS := SpN_nonneg (R := R) (Z := Z) hw (v ++ x)
    simp only [fPsi]; nlinarith
  have hZ0 := nsq_nonneg hw (Z v)
  have hU0 : 0 ≤ U := tS_nonneg' sV (SpN_nonneg hw) v n
  have k1 : 2 * lv ^ (r - 2) * J ≤ 2 * lv ^ (r - 2) * (ξ * (U + nsq w (Z v))) :=
    mul_le_mul_of_nonneg_left hJb (by positivity)
  have k2 : ξ * (lv ^ (r - 2) * U) ≤ ξ * (4 * tS sV (fPsi w R Z a r) v n) :=
    mul_le_mul_of_nonneg_left hS3 hξ0
  unfold costW
  nlinarith

/-- The exit costs of a segment: `≤ 128 A₂ ξ Ψ_seg + 32 G ξ cost(v)`. -/
lemma seg_exit (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : 96 * C ^ 2 * γ ≤ c) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hG : 10 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) ≤ 1) (ha : 0 < a) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    tEk (stopV stop w Z a v) (fun y _ =>
      if lW w Z a y < lW w Z a v / 2 ∨ 2 * lW w Z a v < lW w Z a y then
        4 * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) * costW w Z a r y else 0) v n ≤
      128 * A2 C c * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) *
          tS (stopV stop w Z a v) (fPsi w R Z a r) v n +
        32 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) *
          costW w Z a r v := by
  have hw := h.w_nonneg
  set sV := stopV stop w Z a v
  have hTV := h.mono (stop' := sV) fun y hs => stop_le_stopV y hs
  set G := ((K : ℝ) + 1) ^ 2 * γ ^ 2
  set ξ := 2 * A2 C c * G
  set lv := lW w Z a v
  have hlv := lW_pos (w := w) (Z := Z) ha v
  have hpv := Real.rpow_pos_of_pos hlv (r - 2)
  have hA2 := A2_ge hC hc hc1
  have hG0 : 0 ≤ G := by positivity
  have hξ0 : 0 ≤ ξ := by positivity
  have step1 : tEk sV (fun y _ => if lW w Z a y < lv / 2 ∨ 2 * lv < lW w Z a y then
      4 * ξ * costW w Z a r y else 0) v n ≤
      tEk sV (fun y _ => 16 * ξ * lv ^ (r - 2) * nsq w (Z y - Z v)) v n := by
    refine tEk_mono_term sV fun x _ _ => ?_
    split_ifs with hex
    · have := exit_cost (v := v) (Z := Z) hw ha hr1 hr2 hex
      unfold costW
      nlinarith
    · have := nsq_nonneg hw (Z (v ++ x) - Z v)
      positivity
  refine step1.trans ?_
  rw [show (fun (y : Word d) (_ : ℕ) => 16 * ξ * lv ^ (r - 2) * nsq w (Z y - Z v)) =
    fun y _ => (16 * ξ * lv ^ (r - 2)) * nsq w (Z y - Z v) from rfl, tEk_mul_left,
    tEk_eq_tE]
  have hV := (tE_incr_le_Vsup (stop := sV) (v := v) (n := n) (Z := Z) hw).trans
    (variation hTV hC hc hc1 hγ0 hγ1 hγ hK hG)
  set U := tS sV (SpN w R Z) v n
  have hS3 : lv ^ (r - 2) * U ≤ 4 * tS sV (fPsi w R Z a r) v n := by
    rw [← tS_mul_left, ← tS_mul_left]
    refine tS_mono sV fun x _ hs => ?_
    have := (seg_weight (stop := stop) ha hr1 hr2 hs).2
    have hS := SpN_nonneg (R := R) (Z := Z) hw (v ++ x)
    simp only [fPsi]; nlinarith
  have k1 : 16 * ξ * lv ^ (r - 2) * tE sV (fun y => nsq w (Z y - Z v)) v n ≤
      16 * ξ * lv ^ (r - 2) * (2 * A2 C c * U + 2 * G * nsq w (Z v)) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  have k2 : 32 * ξ * A2 C c * (lv ^ (r - 2) * U) ≤
      32 * ξ * A2 C c * (4 * tS sV (fPsi w R Z a r) v n) :=
    mul_le_mul_of_nonneg_left hS3 (by positivity)
  unfold costW
  nlinarith

end segment

/-- At an exceptional terminal node `y` of a segment (`l_y ≤ 2 l_v`, `m_y > 4 l_v`), the
children restart: `Φ(y) ≤ β Ψ(y)` given the renewal bound at the children. -/
lemma exc_bound {v : Word d} {n : ℕ} (h : THyp w C c γ stop R Z v n) (hγ0 : 0 ≤ γ) (ha : 0 < a)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) {x : Word d} (hx : x.length < n) (hs : stop (v ++ x) = false)
    (hly : lW w Z a (v ++ x) ≤ 2 * lW w Z a v) (hm : 4 * lW w Z a v < mW w Z a (v ++ x))
    {ξ β : ℝ} (hξ0 : 0 ≤ ξ) (hβ : 4 * d * γ ^ 2 + 16 * d * ξ ≤ β)
    (ih : ∀ i : Fin d, tS stop (fPhi w R Z a r) (v ++ x ++ [i]) (n - x.length - 1) ≤
      4 * ξ * costW w Z a r (v ++ x ++ [i]) +
        β * tS stop (fPsi w R Z a r) (v ++ x ++ [i]) (n - x.length - 1)) :
    tS stop (fPhi w R Z a r) (v ++ x) (n - x.length) ≤
      β * tS stop (fPsi w R Z a r) (v ++ x) (n - x.length) := by
  have hw := h.w_nonneg
  set y := v ++ x with hy
  have hk : n - x.length = (n - x.length - 1) + 1 := by omega
  rw [hk, tS_succ_of_not stop _ hs, tS_succ_of_not stop _ hs]
  set k := n - x.length - 1
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  set m := mW w Z a y
  have hm0 : 0 < m := (lW_pos ha y).trans_le (lW_le_mW y)
  set mr := m ^ (r - 2)
  have hmr : 0 < mr := Real.rpow_pos_of_pos hm0 _
  have hSp : m ^ 2 ≤ 4 * d * SpN w R Z y := by
    have h1 := exc_m_sq (R := R) hw ha hly hm
    have h2 : eSqN w R Z y ≤ SpN w R Z y := by
      unfold eSqN SpN Sp; nlinarith [sq_nonneg ((R y).D (Z y))]
    nlinarith
  have hD : (R y).D (Z y) ^ 2 ≤ γ ^ 2 * m ^ 2 := by
    have h1 := h.D_le hγ0 hx hs (Z y)
    have h2 : nrm w (Z y) ≤ m := (nrm_le_lW ha.le y).trans (lW_le_mW y)
    have h3 := apply_nonneg (R y).D (Z y)
    have h4 : (R y).D (Z y) ≤ γ * m := h1.trans (mul_le_mul_of_nonneg_left h2 hγ0)
    nlinarith
  have hPhi : fPhi w R Z a r y ≤ 4 * d * γ ^ 2 * fPsi w R Z a r y := by
    unfold fPhi fPsi
    have := mul_le_mul_of_nonneg_left hD hmr.le
    have := mul_le_mul_of_nonneg_left hSp (mul_nonneg hmr.le (sq_nonneg γ))
    nlinarith
  have hcost : ∀ i : Fin d, costW w Z a r (y ++ [i]) ≤ 4 * d * fPsi w R Z a r y := by
    intro i
    have h1 := costW_le (Z := Z) (r := r) hw ha (y ++ [i])
    have h2 : lW w Z a (y ++ [i]) ^ r ≤ m ^ r :=
      Real.rpow_le_rpow (lW_pos ha _).le (lW_child_le_mW y i) (by linarith)
    have h3 : m ^ r = mr * m ^ 2 := (rpow_mul_sq hm0).symm
    unfold fPsi
    have := mul_le_mul_of_nonneg_left hSp hmr.le
    nlinarith
  have hsum : (∑ i : Fin d, tS stop (fPhi w R Z a r) (y ++ [i]) k) / d ≤
      16 * d * ξ * fPsi w R Z a r y + β * ((∑ i : Fin d, tS stop (fPsi w R Z a r) (y ++ [i]) k) / d) := by
    rw [div_le_iff₀ hd]
    calc ∑ i : Fin d, tS stop (fPhi w R Z a r) (y ++ [i]) k
        ≤ ∑ i : Fin d, (4 * ξ * (4 * d * fPsi w R Z a r y) +
            β * tS stop (fPsi w R Z a r) (y ++ [i]) k) := by
          refine sum_le_sum fun i _ => (ih i).trans ?_
          have := mul_le_mul_of_nonneg_left (hcost i) (by positivity : (0 : ℝ) ≤ 4 * ξ)
          linarith
      _ = _ := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
          field_simp
          ring
  have hPsi0 := fPsi_nonneg (R := R) (Z := Z) (r := r) hw ha y
  have hb : (4 * d * γ ^ 2 + 16 * d * ξ) * fPsi w R Z a r y ≤ β * fPsi w R Z a r y :=
    mul_le_mul_of_nonneg_right hβ hPsi0
  nlinarith

/-- **Renewal induction**: `Φ(v) ≤ 4ξ cost(v) + β Ψ(v)` on every subtree. -/
theorem weighted_aux (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) {K : ℕ}
    (hsmall : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3) (ha : 0 < a)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (n : ℕ) :
    n ≤ 2 ^ K → ∀ v : Word d, THyp w C c γ stop R Z v n →
      tS stop (fPhi w R Z a r) v n ≤
        4 * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) * costW w Z a r v +
          betaW d C c γ K * tS stop (fPsi w R Z a r) v n := by
  obtain ⟨hG, hγ1, hγ96, -⟩ := small_facts hC hc hc1 hγ0 hsmall
  set G := ((K : ℝ) + 1) ^ 2 * γ ^ 2 with hGdef
  set ξ := 2 * A2 C c * G with hξdef
  set β := betaW d C c γ K with hβdef
  have hA2 := A2_ge hC hc hc1
  have hG0 : 0 ≤ G := by positivity
  have hξ0 : 0 ≤ ξ := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβeq : β = (8 + 128 * A2 C c + 16 * d) * ξ + 4 * d * γ ^ 2 := rfl
  have hβ0 : 0 ≤ β := by rw [hβeq]; positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hK v h
  have hw := h.w_nonneg
  set sV := stopV stop w Z a v with hsV
  have hst : ∀ y, stop y = true → sV y = true := fun y hs => stop_le_stopV y hs
  set lv := lW w Z a v
  have hcost0 := costW_nonneg (Z := Z) (r := r) hw ha v
  -- splitting at the segment stop
  rw [tS_split stop hst (fPhi w R Z a r) v n, tS_split stop hst (fPsi w R Z a r) v n]
  have hseg := seg_bound (R := R) h hC hc hc1 hγ0 hγ1 hγ96 hK hG ha hr1 hr2
  have hexit := seg_exit (R := R) h hC hc hc1 hγ0 hγ1 hγ96 hK hG ha hr1 hr2
  set Ψseg := tS sV (fPsi w R Z a r) v n
  have hΨseg0 : 0 ≤ Ψseg := tS_nonneg' sV (fPsi_nonneg hw ha) v n
  set exitf : Word d → ℕ → ℝ := fun y _ =>
    if lW w Z a y < lv / 2 ∨ 2 * lv < lW w Z a y then 4 * ξ * costW w Z a r y else 0
  -- the terminal nodes
  have hterm : tEk sV (fun y k => tS stop (fPhi w R Z a r) y k) v n ≤
      tEk sV (fun y k => exitf y k + β * tS stop (fPsi w R Z a r) y k) v n := by
    refine tEk_mono_term sV fun x hx ht => ?_
    have hexit0 : 0 ≤ exitf (v ++ x) (n - x.length) := by
      simp only [exitf]; split_ifs
      · exact mul_nonneg (by positivity) (costW_nonneg hw ha _)
      · exact le_rfl
    have hΨ0 : 0 ≤ β * tS stop (fPsi w R Z a r) (v ++ x) (n - x.length) :=
      mul_nonneg hβ0 (tS_nonneg' stop (fPsi_nonneg hw ha) _ _)
    by_cases hxn : x.length = n
    · have e : n - x.length = 0 := by omega
      rw [e] at hexit0 hΨ0 ⊢; rw [tS_zero]; linarith
    by_cases hsy : stop (v ++ x) = true
    · rw [tS_of_stop stop hsy]; linarith
    have hxlt : x.length < n := lt_of_le_of_ne hx hxn
    have hsyf : stop (v ++ x) = false := by simpa using hsy
    have hsVt : sV (v ++ x) = true := by
      rcases ht with ht | ht
      · exact absurd ht hxn
      · exact ht
    by_cases hex : lW w Z a (v ++ x) < lv / 2 ∨ 2 * lv < lW w Z a (v ++ x)
    · -- a scale exit: a new segment starts
      have hxne : x ≠ [] := by
        rintro rfl
        exact stopV_self_ok (w := w) (Z := Z) (v := v) ha (by simpa using hex)
      have hlen : 0 < x.length := List.length_pos_iff.mpr hxne
      have := ih (n - x.length) (by omega) (by omega) (v ++ x) (h.sub x hx)
      simp only [exitf, if_pos hex]
      linarith
    · -- an exceptional step: the children start new segments
      simp only [exitf, if_neg hex, zero_add]
      push Not at hex
      have hm : 4 * lv < mW w Z a (v ++ x) := by
        by_contra hcon
        push Not at hcon
        have hf : sV (v ++ x) = false := by
          simp only [hsV, stopV, hsyf, Bool.false_or, Bool.or_eq_false_iff,
            decide_eq_false_iff_not, not_or, not_lt]
          exact ⟨⟨hex.1, hex.2⟩, hcon⟩
        rw [hf] at hsVt; exact absurd hsVt (by simp)
      refine exc_bound h hγ0 ha hr1 hr2 hxlt hsyf hex.2 hm hξ0 (by rw [hβeq]; nlinarith) ?_
      intro i
      have hsub := h.sub (x ++ [i]) (by simp; omega)
      simp only [List.append_assoc, List.length_append, List.length_singleton] at hsub
      have e : n - (x.length + 1) = n - x.length - 1 := by omega
      rw [e] at hsub
      have := ih (n - x.length - 1) (by omega) (by omega) (v ++ x ++ [i]) (by
        simpa only [List.append_assoc] using hsub)
      exact this
  have hsplit : tEk sV (fun y k => exitf y k + β * tS stop (fPsi w R Z a r) y k) v n =
      tEk sV exitf v n + β * tEk sV (fun y k => tS stop (fPsi w R Z a r) y k) v n := by
    rw [tEk_add, tEk_mul_left]
  set T := tEk sV (fun y k => tS stop (fPsi w R Z a r) y k) v n
  have hT0 : 0 ≤ T := tEk_nonneg sV (fun y k => tS_nonneg' stop (fPsi_nonneg hw ha) y k) v n
  have hexit' : tEk sV exitf v n ≤ 128 * A2 C c * ξ * Ψseg + 32 * G * ξ * costW w Z a r v :=
    hexit
  have k1 : (8 * ξ + 128 * A2 C c * ξ) * Ψseg ≤ β * Ψseg := by
    refine mul_le_mul_of_nonneg_right ?_ hΨseg0
    rw [hβeq]; nlinarith
  have k2 : 32 * G * ξ * costW w Z a r v ≤ 2 * ξ * costW w Z a r v := by
    have : 32 * G ≤ 2 := by
      have hC7 : 1 ≤ C ^ 7 := one_le_pow₀ hC
      have hc3 : c ^ 3 ≤ 1 := pow_le_one₀ hc.le hc1
      have : G * 3 * 10 ^ 7 ≤ G * (3 * 10 ^ 7 * C ^ 7) := by nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hξ0 hcost0)
    linarith
  have hseg' : tS sV (fPhi w R Z a r) v n ≤ 8 * ξ * Ψseg + 2 * ξ * costW w Z a r v := hseg
  rw [hsplit] at hterm
  show tS sV (fPhi w R Z a r) v n + tEk sV (fun y k => tS stop (fPhi w R Z a r) y k) v n ≤
    4 * ξ * costW w Z a r v + β * (Ψseg + T)
  linarith

/-- **Lemma 7.1, (eq:weighted)**: for `1 ≤ r ≤ 2`, `a > 0`,
`E ∑_{j<σ} m_j^{r−2} D_j(Z_j)² ≤ β (l_v^{r−2}‖Z_v‖² + E ∑_{j<σ} m_j^{r−2} S_j')`, with
`β = betaW d C c γ K = (8 + 128 A₂ + 16 d)·2A₂(K+1)²γ² + 4dγ²`. -/
theorem weighted {v : Word d} {n : ℕ} (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c)
    (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hsmall : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3) (ha : 0 < a)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    tS stop (fun y => mW w Z a y ^ (r - 2) * (R y).D (Z y) ^ 2) v n ≤
      betaW d C c γ K * (lW w Z a v ^ (r - 2) * nsq w (Z v) +
        tS stop (fun y => mW w Z a y ^ (r - 2) * SpN w R Z y) v n) := by
  have := weighted_aux (stop := stop) (R := R) hC hc hc1 hγ0 hsmall ha hr1 hr2 n hK v h
  have hA2 := A2_ge hC hc hc1
  have hξ0 : 0 ≤ 2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2) := by positivity
  have hcost := costW_nonneg (Z := Z) (r := r) h.w_nonneg ha v
  have hβ : 4 * (2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2)) ≤ betaW d C c γ K := by
    unfold betaW
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [sq_nonneg γ]
  have h2 := mul_le_mul_of_nonneg_right hβ hcost
  show tS stop (fPhi w R Z a r) v n ≤
    betaW d C c γ K * (costW w Z a r v + tS stop (fPsi w R Z a r) v n)
  linarith

end CriticalCounting.Walks.Prop31.Transport
