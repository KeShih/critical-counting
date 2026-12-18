import CriticalCounting.Walks.Prop31.Transport.Cond

/-!
# Transport/Interval: the interval telescoping identity

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, proof of Lemma 7.1):

> On each interval `[s,t]` of a partition let `W_j = ∏_{s≤i<j} K̄_i` and set `R_j = W_j Z_s` for
> `s ≤ j < t`, resetting `R_H = Z_H`. Telescoping the cross term gives
>   `E[‖Z_t − W_t Z_s‖² + ‖(1 − W_t²)^{1/2} Z_s‖²]
>      = E(‖Z_t‖² − ‖Z_s‖²) + 2 Re ∑_{j=s}^{t−1} E⟨R_j, Z_j − K̄_j E_j Z_{j+1}⟩`.
> Here `E_j` conditions on the prefix through `j`.

Node-level objects (for a node `y` reached at time `j` from the root `v`):
* `kap y` — the slot mean `K̄` at a row, `1` at a stopped node (frozen row);
* `Wn a j y = ∏_{a≤i<j} kap (cut v i y)` — the product along the path of `y`;
* `zbar y = E_i Z(y·i)`;
* `gI a b y = Re⟪W_{a,b} Z_a, Z_b⟫`, `hI a j y = Re⟪W_{a,j} Z_a, Z_j − K̄_j Z̄_j⟫`,
  `LI a b y = ‖Z_b − W_{a,b} Z_a‖² + q_{1−W_{a,b}²}(Z_a)`.

Results: `interval_step` (one step of the cross term, no hypotheses needed),
`LI_tE` (the displayed identity, with `E_j` realized by the one-step rule of `tE`), `energy`
(`E‖Z_σ‖² = ‖Z_0‖² + E∑_{j<σ} Δ_j`), and `part_identity` (sum over the intervals of a partition).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]

/-- Effective slot mean: `K̄` at a row, `1` at a stopped node. -/
def kap (stop : Word d → Bool) (R : Word d → Row d ι) (y : Word d) : ι → ℝ :=
  if stop y then 1 else (R y).Kbar

/-- `W_{a,j}` along the path of the node `y`. -/
def Wn (stop : Word d → Bool) (R : Word d → Row d ι) (v : Word d) (a j : ℕ) (y : Word d) :
    ι → ℝ :=
  Wq (fun i => kap stop R (cut v i y)) a j

/-- The child mean `Z̄ = E_i Z(y·i)`. -/
def zbar (Z : Word d → ι → ℂ) (y : Word d) : ι → ℂ := vavg fun i => Z (y ++ [i])

section defs
variable (w : ι → ℝ) (stop : Word d → Bool) (R : Word d → Row d ι) (Z : Word d → ι → ℂ)
  (v : Word d)

/-- `Re⟪W_{a,b} Z_a, Z_b⟫` at the node `y` (time `b`). -/
def gI (a b : ℕ) (y : Word d) : ℝ :=
  (ip w (dg (Wn stop R v a b y) (Z (cut v a y))) (Z y)).re

/-- `Re⟪R_j, Z_j − K̄_j Z̄_j⟫` with `R_j = W_{a,j} Z_a`, at the node `y` (time `j`). -/
def hI (a j : ℕ) (y : Word d) : ℝ :=
  (ip w (dg (Wn stop R v a j y) (Z (cut v a y))) (Z y - dg (R y).Kbar (zbar Z y))).re

/-- `‖Z_b − W_{a,b} Z_a‖² + q_{1 − W_{a,b}²}(Z_a)` at the node `y` (time `b`). -/
def LI (a b : ℕ) (y : Word d) : ℝ :=
  nsq w (Z y - dg (Wn stop R v a b y) (Z (cut v a y))) +
    qf w (fun x => 1 - Wn stop R v a b y x ^ 2) (Z (cut v a y))

/-- `Δ = E_i ‖Z_i‖² − ‖Z‖²` at the node `y`. -/
def DltN (y : Word d) : ℝ := Dlt w (Z y) fun i => Z (y ++ [i])

end defs

variable {w : ι → ℝ} {stop : Word d → Bool} {R : Word d → Row d ι} {Z : Word d → ι → ℂ}
  {v : Word d}

lemma cut_child {y : Word d} {b i : ℕ} (hy : y.length = v.length + b) (hi : i ≤ b) (c : Fin d) :
    cut v i (y ++ [c]) = cut v i y := by
  simp only [cut]; rw [List.take_append_of_le_length (by omega)]

lemma cut_self {y : Word d} {b : ℕ} (hy : y.length ≤ v.length + b) : cut v b y = y := by
  simp only [cut]; exact List.take_of_length_le hy

lemma Wn_child {y : Word d} {a b : ℕ} (hab : a ≤ b) (hy : y.length = v.length + b) (c : Fin d)
    (x : ι) : Wn stop R v a (b + 1) (y ++ [c]) x = Wn stop R v a b y x * kap stop R y x := by
  simp only [Wn]
  rw [Wq_succ _ hab, cut_child hy le_rfl, cut_self hy.le]
  congr 1
  simp only [Wq]
  exact prod_congr rfl fun i hi => by rw [mem_Ico] at hi; rw [cut_child hy hi.2.le]

lemma Wn_succ_stopped {y : Word d} {a b : ℕ} (hab : a ≤ b) (hy : y.length ≤ v.length + b)
    (hs : stop y = true) : Wn stop R v a (b + 1) y = Wn stop R v a b y := by
  ext x; simp only [Wn]; rw [Wq_succ _ hab, cut_self hy]; simp [kap, hs]

/-- One step of the cross term: `E Re⟪W_{a,b+1}Z_a, Z_{b+1}⟫ = E Re⟪W_{a,b}Z_a, Z_b⟫ − E[row_b hI]`. -/
lemma interval_step {a b : ℕ} (hab : a ≤ b) :
    tE stop (gI w stop R Z v a (b + 1)) v (b + 1) =
      tE stop (gI w stop R Z v a b) v b - tE stop (rowPart stop (hI w stop R Z v a b)) v b := by
  rw [tE_step, ← tE_sub]
  refine tE_congr stop fun x hx ht => ?_
  have hlen : (v ++ x).length ≤ v.length + b := by simp; omega
  unfold step
  by_cases hs : stop (v ++ x) = true
  · simp only [hs, if_true, rowPart, sub_zero, gI]
    rw [Wn_succ_stopped hab hlen hs]
  · have hxb : x.length = b := by
      rcases ht with ht | ht
      · exact ht
      · exact absurd ht hs
    have hy : (v ++ x).length = v.length + b := by simp [hxb]
    simp only [hs, if_false, Bool.false_eq_true, rowPart, gI, hI]
    have hc : ∀ c : Fin d, (ip w (dg (Wn stop R v a (b + 1) (v ++ x ++ [c]))
        (Z (cut v a (v ++ x ++ [c])))) (Z (v ++ x ++ [c]))).re =
        (ip w (dg (Wn stop R v a b (v ++ x) * kap stop R (v ++ x)) (Z (cut v a (v ++ x))))
          (Z (v ++ x ++ [c]))).re := by
      intro c
      rw [cut_child hy hab c]
      congr 3; ext x'; rw [Wn_child hab hy c x']; rfl
    simp only [hc]
    rw [← re_ip_vavg_right]
    have hk : kap stop R (v ++ x) = (R (v ++ x)).Kbar := by simp [kap, hs]
    rw [hk, ip_sub_right, Complex.sub_re, mul_comm, ← dg_mul, ip_dg_left]
    simp only [zbar]; ring

lemma gI_self (a : ℕ) {y : Word d} (hy : y.length ≤ v.length + a) :
    gI w stop R Z v a a y = nsq w (Z y) := by
  simp only [gI, Wn, Wq_self, dg_one, cut_self hy, re_ip_self]

/-- Iterating `interval_step`. -/
lemma interval_sum {a b : ℕ} (hab : a ≤ b) :
    tE stop (gI w stop R Z v a b) v b = tE stop (fun y => nsq w (Z y)) v a -
      ∑ j ∈ Ico a b, tE stop (rowPart stop (hI w stop R Z v a j)) v j := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Ico_self, sum_empty, sub_zero]
    refine tE_congr stop fun x hx _ => gI_self a (by simp; omega)
  | succ b hab ih =>
    rw [interval_step hab, ih, sum_Ico_succ_top hab]; ring

lemma LI_eq (a b : ℕ) (y : Word d) :
    LI w stop R Z v a b y = nsq w (Z y) + nsq w (Z (cut v a y)) - 2 * gI w stop R Z v a b y := by
  simp only [LI, gI]
  rw [nsq_sub, nsq_dg, re_ip_comm]
  have : qf w (fun x => 1 - Wn stop R v a b y x ^ 2) (Z (cut v a y)) =
      nsq w (Z (cut v a y)) - qf w (Wn stop R v a b y * Wn stop R v a b y) (Z (cut v a y)) := by
    rw [nsq_eq_qf_one, ← qf_sub]; congr 1; ext x; simp [sq]
  rw [this]; ring

/-- **The interval identity** (paper display before (eq:variation)), `a ≤ b ≤ n`. -/
lemma LI_tE {a b : ℕ} (hab : a ≤ b) :
    tE stop (LI w stop R Z v a b) v b =
      tE stop (fun y => nsq w (Z y)) v b - tE stop (fun y => nsq w (Z y)) v a +
        2 * ∑ j ∈ Ico a b, tE stop (rowPart stop (hI w stop R Z v a j)) v j := by
  have e1 : tE stop (LI w stop R Z v a b) v b = tE stop (fun y => nsq w (Z y)) v b +
      tE stop (fun y => nsq w (Z (cut v a y))) v b - 2 * tE stop (gI w stop R Z v a b) v b := by
    rw [← tE_mul_left, ← tE_add, ← tE_sub]
    exact tE_congr stop fun x _ _ => LI_eq a b _
  rw [e1, tE_cut stop (fun y => nsq w (Z y)) hab, interval_sum hab]; ring

/-- `E‖Z_σ‖² = ‖Z_0‖² + E ∑_{j<σ} Δ_j` (no hypotheses needed). -/
lemma energy (n : ℕ) :
    tE stop (fun y => nsq w (Z y)) v n = nsq w (Z v) + tS stop (DltN w Z) v n := by
  rw [tS_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tE_step, sum_range_succ, ← add_assoc, ← ih, ← tE_add]
    refine tE_congr stop fun x _ _ => ?_
    simp only [step, rowPart, DltN, Dlt]
    split_ifs <;> ring

/-- Regrouping a double sum over the intervals of a partition. -/
lemma sum_intervals {π : ℕ → ℕ} {n : ℕ} (hmono : Monotone π) (h0 : π 0 = 0) (hn : π n = n)
    (F : ℕ → ℕ → ℝ) :
    ∑ l ∈ range n, ∑ j ∈ Ico (π l) (π (l + 1)), F (π l) j = ∑ j ∈ range n, F (st π n j) j := by
  have key : ∀ N, N ≤ n → ∑ l ∈ range N, ∑ j ∈ Ico (π l) (π (l + 1)), F (π l) j =
      ∑ j ∈ Ico 0 (π N), F (st π n j) j := by
    intro N hN
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [sum_range_succ, ih (by omega), ← sum_Ico_consecutive _ (Nat.zero_le _)
        (hmono (Nat.le_succ N))]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Ico] at hj
      rw [show st π n j = π N by unfold st; rw [ix_of_mem hmono h0 hn (by omega) hj.1 hj.2]]
  rw [key n le_rfl, hn, range_eq_Ico]

/-- **Sum of the interval identities over a full partition.** -/
lemma part_identity (n : ℕ) (π : Part n) :
    ∑ l ∈ range n, tE stop (LI w stop R Z v (π.1 l) (π.1 (l + 1))) v (π.1 (l + 1)) =
      tE stop (fun y => nsq w (Z y)) v n - nsq w (Z v) +
        2 * ∑ j ∈ range n, tE stop (rowPart stop (hI w stop R Z v (st π.1 n j) j)) v j := by
  obtain ⟨π, hmono, h0, hn⟩ := π
  simp only
  rw [sum_congr rfl fun l _ => LI_tE (hmono (Nat.le_succ l)), sum_add_distrib, ← mul_sum,
    sum_range_sub (fun l => tE stop (fun y => nsq w (Z y)) v (π l)), hn, h0, tE_zero,
    sum_intervals hmono h0 hn (fun a j => tE stop (rowPart stop (hI w stop R Z v a j)) v j)]

end CriticalCounting.Walks.Prop31.Transport
