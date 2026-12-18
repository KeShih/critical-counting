import CriticalCounting.Walks.Prop31.Transport.Dyadic
import CriticalCounting.Walks.Prop31.Transport.Interval

/-!
# Transport/Variation: the variation estimate (eq:variation)

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, proof of Lemma 7.1):

> Let `D_*` sum the second left terms. Then `D_* = E ∑_j ‖(1 − K̄_j²)^{1/2} R_j‖²`, and `1 − K̄²` is
> comparable to `B²`. Also `𝒱(R) ≲ 𝒱(Z) + D_*`. …
> Put `U_* = E ∑ S_j'`. The left side summed over the partition controls its variation sum for `Z`
> and `D_*`. By (eq:weak) it is at most `C(U_* + √((D_* + J(R)) U_*))`. Apply (eq:dyadic), absorb a
> small multiple of `D_* + 𝒱(Z)` and take the supremum. With `ξ = C' γ² log²(H+2)` this gives
>   `𝒱(Z) ≤ C' U_* + ξ ‖Z_0‖²,   J(Z) ≤ ξ (U_* + ‖Z_0‖²)`.                          (eq:variation)

Processes for a partition `π`: `Sproc` (step function `Z_{s(j)}`), `Yproc` (deviation
`(W_{s(j),j} − 1) Z_{s(j)}`), `Rproc = Sproc + Yproc` (`R_j = W_{s(j),j} Z_{s(j)}`); `Dst` is `D_*`.

Main results (constants explicit; `G = (K+1)² γ²` with `n ≤ 2^K`, `A₂ = 3A₁ + 1296 C²/c`,
`A₁ = 176 C³/c`):
* `part_bound`: for every full partition `π`, `V_π(Z) ≤ A₂ U_* + G(‖Z_0‖² + 𝒱(Z))`;
* `variation`: `𝒱(Z) ≤ 2 A₂ U_* + 2 G ‖Z_0‖²` (first half of (eq:variation));
* `J_bound`: `J(Z) ≤ 2 A₂ G (U_* + ‖Z_0‖²)` (second half, `ξ = 2 A₂ G`).
Hypotheses: `C ≥ 1`, `0 < c ≤ 1`, `0 ≤ γ ≤ 1`, `96 C² γ ≤ c`, `10 G ≤ 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]

/-- `Z` as a time-indexed process. -/
def Zp (Z : Word d → ι → ℂ) : ℕ → Word d → ι → ℂ := fun _ => Z

/-- The step function of interval starts, `S_j = Z_{s(j)}`. -/
def Sproc (Z : Word d → ι → ℂ) (v : Word d) (π : ℕ → ℕ) (n : ℕ) : ℕ → Word d → ι → ℂ :=
  fun j y => Z (cut v (st π n j) y)

/-- The deviation `Y_j = (W_{s(j),j} − 1) Z_{s(j)}`. -/
def Yproc (stop : Word d → Bool) (R : Word d → Row d ι) (Z : Word d → ι → ℂ) (v : Word d)
    (π : ℕ → ℕ) (n : ℕ) : ℕ → Word d → ι → ℂ :=
  fun j y => dg (Wn stop R v (st π n j) j y - 1) (Z (cut v (st π n j) y))

/-- `R_j = W_{s(j),j} Z_{s(j)}`. -/
def Rproc (stop : Word d → Bool) (R : Word d → Row d ι) (Z : Word d → ι → ℂ) (v : Word d)
    (π : ℕ → ℕ) (n : ℕ) : ℕ → Word d → ι → ℂ :=
  fun j y => dg (Wn stop R v (st π n j) j y) (Z (cut v (st π n j) y))

/-- The slot means along a path. -/
def kseq (stop : Word d → Bool) (R : Word d → Row d ι) (v ω : Word d) : ℕ → ι → ℝ :=
  fun i => kap stop R (cut v i ω)

/-- The values of `Z` along a path. -/
def zseq (Z : Word d → ι → ℂ) (v ω : Word d) : ℕ → ι → ℂ := fun j => Z (cut v j ω)

/-- `S' = e² + D(Z)²` at a node. -/
def SpN (w : ι → ℝ) (R : Word d → Row d ι) (Z : Word d → ι → ℂ) (y : Word d) : ℝ :=
  Sp w (R y) (Z y) fun i => Z (y ++ [i])

/-- `D_* = E ∑_l q_{1 − W^{(l)}²}(Z_{π l})`. -/
def Dst (w : ι → ℝ) (stop : Word d → Bool) (R : Word d → Row d ι) (Z : Word d → ι → ℂ)
    (v : Word d) (n : ℕ) (π : ℕ → ℕ) : ℝ :=
  tE stop (fun ω => ∑ l ∈ range n, muq w (kseq stop R v ω) π (zseq Z v ω) l) v n

/-- `A₁ = 176 C³ / c`. -/
def A1 (C c : ℝ) : ℝ := 176 * C ^ 3 / c

/-- `A₂ = 3 A₁ + 1296 C² / c`. -/
def A2 (C c : ℝ) : ℝ := 3 * A1 C c + 1296 * C ^ 2 / c

variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {Z : Word d → ι → ℂ} {v : Word d} {n : ℕ}

lemma cut_app (v x : Word d) (i : ℕ) : cut v i (v ++ x) = v ++ x.take i := by
  simp only [cut, List.take_append, List.take_of_length_le (by omega : v.length ≤ v.length + i)]
  congr 2; omega

lemma kseq_bounds (h : THyp w C c γ stop R Z v n) (hc : 0 ≤ c) (x : Word d) (i : ℕ) (hi : i < n)
    (y : ι) : 0 ≤ kseq stop R v (v ++ x) i y ∧ kseq stop R v (v ++ x) i y ≤ 1 := by
  simp only [kseq, kap, cut_app]
  split_ifs with hs
  · simp
  · have hr := h.row (x.take i) (by simp; omega) (by simpa using hs)
    exact ⟨hr.Kbar_nonneg y, hr.Kbar_le_one hc y⟩

lemma Wn_path {a t : ℕ} (hat : a ≤ t) (ω : Word d) :
    Wn stop R v a t (cut v t ω) = Wq (kseq stop R v ω) a t := by
  ext x; simp only [Wn, Wq, kseq]
  exact prod_congr rfl fun i hi => by rw [mem_Ico] at hi; rw [cut_cut v hi.2.le]

section part
variable {π : ℕ → ℕ} (hmono : Monotone π) (h0 : π 0 = 0) (hn : π n = n)
include hmono h0 hn

lemma pv_Yproc (t : ℕ) (ω : Word d) :
    pv v (Yproc stop R Z v π n) t ω = Yq (kseq stop R v ω) π n (zseq Z v ω) t := by
  have hst := st_le hmono h0 hn t
  simp only [pv, Yproc, Yq, zseq]
  rw [Wn_path hst, cut_cut v hst]

lemma pv_Sproc (t : ℕ) (ω : Word d) :
    pv v (Sproc Z v π n) t ω = pv v (Zp Z) (st π n t) ω := by
  simp only [pv, Sproc, Zp]; rw [cut_cut v (st_le hmono h0 hn t)]

lemma Rproc_eq (j : ℕ) (y : Word d) :
    Rproc stop R Z v π n j y = Sproc Z v π n j y + Yproc stop R Z v π n j y := by
  simp only [Rproc, Sproc, Yproc]; rw [dg_sub_left, dg_one]; abel

end part

/-- The variation of the step function is at most `𝒱(Z)`. -/
lemma Vsum_Sproc_le (hw : ∀ x, 0 ≤ w x) (π τ : Part n) :
    Vsum w stop v n (Sproc Z v π.1 n) τ.1 ≤ Vsup w stop v n (Zp Z) := by
  obtain ⟨π, hmono, h0, hn⟩ := π
  have hpart : Monotone (fun l => st π n (τ.1 l)) ∧ st π n (τ.1 0) = 0 ∧ st π n (τ.1 n) = n :=
    ⟨fun a b hab => st_mono hmono h0 hn (τ.2.1 hab), by rw [τ.2.2.1, st_zero hmono h0 hn],
      by rw [τ.2.2.2, st_n hmono h0 hn]⟩
  refine le_trans (le_of_eq ?_) (le_Vsup hw (Zp Z) ⟨_, hpart⟩)
  simp only [Vsum]
  refine sum_congr rfl fun l _ => ?_
  simp only [pv_Sproc hmono h0 hn]

/-- The variation of the deviations is at most `5 D_*`. -/
lemma Vsum_Yproc_le (h : THyp w C c γ stop R Z v n) (hc : 0 ≤ c) (π τ : Part n) :
    Vsum w stop v n (Yproc stop R Z v π.1 n) τ.1 ≤ 5 * Dst w stop R Z v n π.1 := by
  obtain ⟨π, hmono, h0, hn⟩ := π
  simp only [Vsum, Dst]
  rw [← tE_sum, ← tE_mul_left]
  refine tE_mono stop fun x _ _ => ?_
  simp only [pv_Yproc hmono h0 hn]
  exact dev_var _ h.w_nonneg hmono h0 hn (fun i hi y => kseq_bounds h hc x i hi y) τ.2.1
    (fun l hl => τ.le_n hl)

lemma qf_dg (k W : ι → ℝ) (u : ι → ℂ) : qf w k (dg W u) = qf w (fun x => k x * W x ^ 2) u := by
  simp only [qf, dg_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact sum_congr rfl fun x _ => by ring

lemma SpN_nonneg (hw : ∀ x, 0 ≤ w x) (y : Word d) : 0 ≤ SpN w R Z y := by
  unfold SpN Sp eSq
  have h1 : 0 ≤ (∑ i, nsq w (Z (y ++ [i]) - Z y)) / d :=
    div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) (Nat.cast_nonneg _)
  have h2 := nsq_nonneg hw (dg (R y).B (Z y))
  exact add_nonneg (add_nonneg h1 h2) (sq_nonneg _)

/-- (eq:weak) combined with AM–GM at one row. -/
lemma row_cross {y : Word d} (hw : ∀ x, 0 ≤ w x) (hr : RowHyp w C c γ (R y)) (hC : 1 ≤ C)
    (hc : 0 < c) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hz : Z y = vavg fun i => (R y).op i (Z (y ++ [i]))) {θ : ℝ} (hθ : 0 < θ) (p : ι → ℂ) :
    2 * (ip w p (Z y - dg (R y).Kbar (zbar Z y))).re ≤
      2 * θ / c * qf w (fun x => 1 - (R y).Kbar x ^ 2) p + 2 * θ * (R y).D p ^ 2 +
        36 * C ^ 2 / θ * SpN w R Z y := by
  have hweak : ‖ip w p (Z y - dg (R y).Kbar (zbar Z y))‖ ≤
      6 * C * (nrm w (dg (R y).B p) + (R y).D p) * √(SpN w R Z y) :=
    local_weak hw hr hC hc.le hγ0 hγ1 hz p
  set b := nrm w (dg (R y).B p)
  set D := (R y).D p
  set S := SpN w R Z y
  have hS0 : 0 ≤ S := SpN_nonneg hw y
  have hb0 : 0 ≤ b := nrm_nonneg _
  have hD0 : 0 ≤ D := apply_nonneg _ _
  have h1 : 2 * (ip w p (Z y - dg (R y).Kbar (zbar Z y))).re ≤ 2 * (b + D) * (6 * C * √S) := by
    have := (Complex.re_le_norm _).trans hweak
    linarith
  have h2 : 2 * (b + D) * (6 * C * √S) ≤ θ * (b + D) ^ 2 + (6 * C * √S) ^ 2 / θ := amgm hθ
  have h3 : (6 * C * √S) ^ 2 / θ = 36 * C ^ 2 / θ * S := by
    rw [mul_pow, Real.sq_sqrt hS0]; ring
  have h4 : c * b ^ 2 ≤ qf w (fun x => 1 - (R y).Kbar x ^ 2) p := by
    rw [nrm_sq hw, nsq_dg, ← qf_smul]
    refine qf_mono hw (fun x => ?_) p
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    have := hr.cB_le_Kbar x; nlinarith
  have h5 : θ * (b + D) ^ 2 ≤ 2 * θ / c * qf w (fun x => 1 - (R y).Kbar x ^ 2) p + 2 * θ * D ^ 2 := by
    have : 2 * θ * b ^ 2 ≤ 2 * θ / c * qf w (fun x => 1 - (R y).Kbar x ^ 2) p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith
    nlinarith [sq_nonneg (b - D)]
  linarith

/-- Pathwise form of the cross-term bound at time `j < n`. -/
lemma path_cross (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {θ : ℝ} (hθ : 0 < θ) {π : ℕ → ℕ} (hmono : Monotone π) (h0 : π 0 = 0)
    (hn : π n = n) (x : Word d) {j : ℕ} (hj : j < n) :
    2 * rowPart stop (hI w stop R Z v (st π n j) j) (cut v j (v ++ x)) ≤
      2 * θ / c * qf w (fun y => (1 - kseq stop R v (v ++ x) j y ^ 2) *
          Wq (kseq stop R v (v ++ x)) (st π n j) j y ^ 2) (zseq Z v (v ++ x) (st π n j)) +
        2 * θ * rowPart stop (fun y => (R y).D (Rproc stop R Z v π n j y) ^ 2) (cut v j (v ++ x)) +
        36 * C ^ 2 / θ * rowPart stop (SpN w R Z) (cut v j (v ++ x)) := by
  have hst : st π n j ≤ j := st_le hmono h0 hn j
  by_cases hs : stop (cut v j (v ++ x)) = true
  · simp only [rowPart, hs, if_true, mul_zero, kseq, kap]
    simp [qf]
  · have hsf : stop (v ++ x.take j) = false := by
      rw [← cut_app]; simpa using hs
    have hlen : (x.take j).length < n := by simp; omega
    have hr := h.row (x.take j) hlen hsf
    have hz := h.recur (x.take j) hlen hsf
    rw [← cut_app] at hr hz
    simp only [rowPart, hs, if_false, Bool.false_eq_true, hI, Rproc]
    have key := row_cross h.w_nonneg hr hC hc hγ0 hγ1 hz hθ
      (dg (Wn stop R v (st π n j) j (cut v j (v ++ x))) (Z (cut v (st π n j) (cut v j (v ++ x)))))
    have hk : kseq stop R v (v ++ x) j = (R (cut v j (v ++ x))).Kbar := by
      simp [kseq, kap, hs]
    rw [qf_dg, Wn_path hst, cut_cut v hst] at key
    rw [hk]
    simpa only [zseq, Wn_path hst, cut_cut v hst] using key

/-- Pathwise telescoping of `D_*`. -/
lemma Dst_telescope {π : ℕ → ℕ} (hmono : Monotone π) (h0 : π 0 = 0) (hn : π n = n)
    (κ : ℕ → ι → ℝ) (z : ℕ → ι → ℂ) :
    ∑ j ∈ range n, qf w (fun y => (1 - κ j y ^ 2) * Wq κ (st π n j) j y ^ 2) (z (st π n j)) =
      ∑ l ∈ range n, muq w κ π z l := by
  rw [← sum_intervals hmono h0 hn
    (fun a j => qf w (fun y => (1 - κ j y ^ 2) * Wq κ a j y ^ 2) (z a))]
  exact sum_congr rfl fun l _ => qf_telescope w κ (hmono (Nat.le_succ l)) _

lemma J_Rproc_le {π : ℕ → ℕ} (hmono : Monotone π) (h0 : π 0 = 0) (hn : π n = n) :
    Jf stop R v n (Rproc stop R Z v π n) ≤
      2 * Jf stop R v n (Sproc Z v π n) + 2 * Jf stop R v n (Yproc stop R Z v π n) := by
  unfold Jf
  rw [← tE_mul_left, ← tE_mul_left, ← tE_add]
  refine tE_mono stop fun x _ _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold rowPart
  split_ifs
  · simp
  · dsimp only
    rw [Rproc_eq hmono h0 hn]
    set y := cut v j (v ++ x)
    have h1 := map_add_le_add (R y).D (Sproc Z v π n j y) (Yproc stop R Z v π n j y)
    have h2 := apply_nonneg (R y).D (Sproc Z v π n j y + Yproc stop R Z v π n j y)
    have h3 := apply_nonneg (R y).D (Sproc Z v π n j y)
    have h4 := apply_nonneg (R y).D (Yproc stop R Z v π n j y)
    nlinarith [sq_nonneg ((R y).D (Sproc Z v π n j y) - (R y).D (Yproc stop R Z v π n j y))]

lemma A1_ge (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) : 176 ≤ A1 C c := by
  unfold A1; rw [le_div_iff₀ hc]
  have : 1 ≤ C ^ 3 := one_le_pow₀ hC
  nlinarith

lemma A2_ge (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) : 528 ≤ A2 C c := by
  unfold A2
  have := A1_ge hC hc hc1
  have : 0 ≤ 1296 * C ^ 2 / c := by positivity
  linarith

/-- The energy increment is controlled by `U_*`. -/
lemma energy_le (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ : 96 * C ^ 2 * γ ≤ c) :
    tS stop (DltN w Z) v n ≤ A1 C c * tS stop (SpN w R Z) v n := by
  rw [← tS_mul_left]
  refine tS_mono stop fun x hx hs => ?_
  have := local_abs h.w_nonneg (h.row x hx hs) hC hc hc1 hγ0 hγ (h.recur x hx hs)
  exact (le_abs_self _).trans this

/-- **One partition.** `V_π(Z) ≤ A₂ U_* + G(‖Z_0‖² + 𝒱(Z))`, `G = (K+1)²γ²`. -/
theorem part_bound (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : 96 * C ^ 2 * γ ≤ c) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hG : 10 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) ≤ 1) (π : Part n) :
    Vsum w stop v n (Zp Z) π.1 ≤ A2 C c * tS stop (SpN w R Z) v n +
      ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (nsq w (Z v) + Vsup w stop v n (Zp Z)) := by
  have hw := h.w_nonneg
  set G := ((K : ℝ) + 1) ^ 2 * γ ^ 2 with hGdef
  set U := tS stop (SpN w R Z) v n
  set V := Vsup w stop v n (Zp Z)
  have hG0 : 0 ≤ G := by positivity
  have hU0 : 0 ≤ U := tS_nonneg' stop (SpN_nonneg hw) v n
  have hV0 : 0 ≤ V := Vsup_nonneg hw _
  have hZ0 : 0 ≤ nsq w (Z v) := nsq_nonneg hw _
  -- the processes of the partition
  have hJS := dyadic_J h hK (Sproc Z v π.1 n) (fun τ => Vsum_Sproc_le hw π τ)
  have hJY := dyadic_J h hK (Yproc stop R Z v π.1 n) (fun τ => Vsum_Yproc_le h hc.le π τ)
  obtain ⟨π, hmono, h0, hn⟩ := π
  simp only at hJS hJY ⊢
  set D := Dst w stop R Z v n π
  have hD0 : 0 ≤ D := tE_nonneg stop fun x _ _ => sum_nonneg fun l hl =>
    muq_nonneg _ hw hmono h0 hn (fun i hi y => kseq_bounds h hc.le x i hi y) l (mem_range.mp hl)
  have hS0 : Sproc Z v π n 0 v = Z v := by
    simp only [Sproc]; rw [st_zero hmono h0 hn]; simp [cut]
  have hY0 : nsq w (Yproc stop R Z v π n 0 v) = 0 := by
    simp only [Yproc]; rw [st_zero hmono h0 hn]; simp [Wn, Wq_self, nsq, dg]
  rw [hS0] at hJS; rw [hY0] at hJY
  have hJR : Jf stop R v n (Rproc stop R Z v π n) ≤ 2 * G * (nsq w (Z v) + V) + 10 * G * D := by
    have := J_Rproc_le (stop := stop) (R := R) (Z := Z) (v := v) hmono h0 hn
    linarith
  -- (E4) the partition sum and `D_*` are controlled by the interval left sides
  set L := ∑ l ∈ range n, tE stop (LI w stop R Z v (π l) (π (l + 1))) v (π (l + 1)) with hL
  have hE4 : Vsum w stop v n (Zp Z) π + D ≤ 3 * L := by
    have e1 : L = ∑ l ∈ range n, tE stop (fun ω =>
        LI w stop R Z v (π l) (π (l + 1)) (cut v (π (l + 1)) ω)) v n :=
      sum_congr rfl fun l hl => (tE_cut stop _ (by
        rw [← hn]; exact hmono (by rw [mem_range] at hl; omega)) v).symm
    have e2 : D = ∑ l ∈ range n,
        tE stop (fun ω => muq w (kseq stop R v ω) π (zseq Z v ω) l) v n := tE_sum stop _ _ v n
    rw [e1, e2, Vsum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [mem_range] at hl
    rw [← tE_add, ← tE_mul_left]
    refine tE_mono stop fun x _ _ => ?_
    have hab : π l ≤ π (l + 1) := hmono (Nat.le_succ l)
    have hbn : π (l + 1) ≤ n := by rw [← hn]; exact hmono (by omega)
    simp only [LI, pv, Zp, muq, zseq, Wn_path hab, cut_cut v hab]
    set W := Wq (kseq stop R v (v ++ x)) (π l) (π (l + 1))
    set za := Z (cut v (π l) (v ++ x))
    set zb := Z (cut v (π (l + 1)) (v ++ x))
    have hW0 : ∀ y, 0 ≤ W y := fun y => Wq_nonneg
      (fun i _ hi y => (kseq_bounds h hc.le x i (by omega) y).1) y
    have hW1 : ∀ y, W y ≤ 1 := fun y => Wq_le_one
      (fun i _ hi y => kseq_bounds h hc.le x i (by omega) y) y
    have k1 : nsq w (zb - za) ≤ 2 * nsq w (zb - dg W za) + 2 * nsq w (za - dg W za) := by
      have := nsq_sub_le hw (zb - dg W za) (za - dg W za)
      rwa [show zb - dg W za - (za - dg W za) = zb - za by abel] at this
    have k2 : nsq w (za - dg W za) ≤ qf w (fun y => 1 - W y ^ 2) za := by
      rw [show za - dg W za = dg (1 - W) za by rw [dg_sub_left, dg_one], nsq_dg]
      refine qf_mono hw (fun y => ?_) za
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
      nlinarith [hW0 y, hW1 y]
    have k3 : 0 ≤ nsq w (zb - dg W za) := nsq_nonneg hw _
    linarith
  -- (E1) the interval identities
  have hE1 : L = tS stop (DltN w Z) v n +
      2 * ∑ j ∈ range n, tE stop (rowPart stop (hI w stop R Z v (st π n j) j)) v j := by
    have := part_identity (w := w) (stop := stop) (R := R) (Z := Z) (v := v) n ⟨π, hmono, h0, hn⟩
    simp only at this
    rw [hL, this, energy]; ring
  -- (E2) the energy increment
  have hE2 := energy_le h hC hc hc1 hγ0 hγ
  -- (E3) the cross terms, by (eq:weak)
  set θ := c / 12 with hθdef
  have hθ : 0 < θ := by positivity
  have hE3 : 2 * ∑ j ∈ range n, tE stop (rowPart stop (hI w stop R Z v (st π n j) j)) v j ≤
      2 * θ / c * D + 2 * θ * Jf stop R v n (Rproc stop R Z v π n) + 36 * C ^ 2 / θ * U := by
    have e1 : ∑ j ∈ range n, tE stop (rowPart stop (hI w stop R Z v (st π n j) j)) v j =
        tE stop (fun ω => ∑ j ∈ range n,
          rowPart stop (hI w stop R Z v (st π n j) j) (cut v j ω)) v n := by
      rw [tE_sum]; exact sum_congr rfl fun j hj => (tE_cut stop _ (mem_range.mp hj).le v).symm
    have eU : U = tE stop (fun ω => ∑ j ∈ range n, rowPart stop (SpN w R Z) (cut v j ω)) v n :=
      tS_eq_tE stop _ v n
    rw [e1, eU, ← tE_mul_left]
    simp only [D, Dst, Jf]
    rw [← tE_mul_left, ← tE_mul_left, ← tE_mul_left, ← tE_add, ← tE_add]
    refine tE_mono stop fun x _ _ => ?_
    rw [mul_sum]
    refine (sum_le_sum fun j (hj : j ∈ range n) =>
      path_cross h hC hc hγ0 hγ1 hθ hmono h0 hn x (mem_range.mp hj)).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      Dst_telescope hmono h0 hn]
  -- assemble
  have t1 : 2 * θ / c = 1 / 6 := by rw [hθdef]; field_simp; ring
  have t2 : 2 * θ = c / 6 := by rw [hθdef]; ring
  have t3 : 36 * C ^ 2 / θ = 432 * C ^ 2 / c := by rw [hθdef]; field_simp; ring
  rw [t1, t2, t3] at hE3
  have f1 : c / 6 * Jf stop R v n (Rproc stop R Z v π n) ≤
      c / 6 * (2 * G * (nsq w (Z v) + V) + 10 * G * D) :=
    mul_le_mul_of_nonneg_left hJR (by positivity)
  have f2 : c * (G * (nsq w (Z v) + V)) ≤ G * (nsq w (Z v) + V) :=
    mul_le_of_le_one_left (by positivity) hc1
  have f3 : c * (G * D) ≤ G * D := mul_le_of_le_one_left (by positivity) hc1
  have f4 : G * D ≤ D / 10 := by nlinarith
  have hA2 : A2 C c * U = 3 * (A1 C c * U) + 3 * (432 * C ^ 2 / c * U) := by
    unfold A2; ring
  rw [hA2]
  nlinarith

/-- **(eq:variation), first half**: `𝒱(Z) ≤ 2 A₂ U_* + 2 G ‖Z_0‖²`. -/
theorem variation (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : 96 * C ^ 2 * γ ≤ c) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hG : 10 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) ≤ 1) :
    Vsup w stop v n (Zp Z) ≤ 2 * A2 C c * tS stop (SpN w R Z) v n +
      2 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) * nsq w (Z v) := by
  have hb := Vsup_le (fun π => part_bound h hC hc hc1 hγ0 hγ1 hγ hK hG π)
  set G := ((K : ℝ) + 1) ^ 2 * γ ^ 2
  have hV0 : 0 ≤ Vsup w stop v n (Zp Z) := Vsup_nonneg h.w_nonneg _
  have hG0 : 0 ≤ G := by positivity
  have : G * Vsup w stop v n (Zp Z) ≤ Vsup w stop v n (Zp Z) / 10 := by nlinarith
  have hU0 : 0 ≤ tS stop (SpN w R Z) v n := tS_nonneg' stop (SpN_nonneg h.w_nonneg) v n
  have hA : 0 ≤ A2 C c := le_trans (by norm_num) (A2_ge hC hc hc1)
  have hZ : 0 ≤ G * nsq w (Z v) := mul_nonneg hG0 (nsq_nonneg h.w_nonneg _)
  nlinarith

/-- **(eq:variation), second half**: `J(Z) ≤ ξ (U_* + ‖Z_0‖²)` with `ξ = 2 A₂ G`. -/
theorem J_bound (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : 96 * C ^ 2 * γ ≤ c) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hG : 10 * (((K : ℝ) + 1) ^ 2 * γ ^ 2) ≤ 1) :
    Jf stop R v n (Zp Z) ≤ 2 * A2 C c * (((K : ℝ) + 1) ^ 2 * γ ^ 2) *
      (tS stop (SpN w R Z) v n + nsq w (Z v)) := by
  have hd := dyadic_J h hK (Zp Z) (fun π => le_Vsup h.w_nonneg (Zp Z) π)
  have hv := variation h hC hc hc1 hγ0 hγ1 hγ hK hG
  simp only [Zp] at hd
  set G := ((K : ℝ) + 1) ^ 2 * γ ^ 2
  set U := tS stop (SpN w R Z) v n
  have hG0 : 0 ≤ G := by positivity
  have hU0 : 0 ≤ U := tS_nonneg' stop (SpN_nonneg h.w_nonneg) v n
  have hZ0 : 0 ≤ nsq w (Z v) := nsq_nonneg h.w_nonneg _
  have hA := A2_ge hC hc hc1
  have h1 : G * Vsup w stop v n (Zp Z) ≤ G * (2 * A2 C c * U + 2 * G * nsq w (Z v)) :=
    mul_le_mul_of_nonneg_left hv hG0
  have h2 : G * (2 * G * nsq w (Z v)) ≤ G * (A2 C c * nsq w (Z v)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hZ0) hG0; linarith
  have h3 : G * nsq w (Z v) ≤ G * (A2 C c * nsq w (Z v)) := by
    refine mul_le_mul_of_nonneg_left ?_ hG0; nlinarith
  nlinarith

end CriticalCounting.Walks.Prop31.Transport
