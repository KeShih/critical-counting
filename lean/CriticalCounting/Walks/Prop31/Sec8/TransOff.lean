import CriticalCounting.Walks.Prop31.Sec8.TransS810
import CriticalCounting.Walks.Prop31.Sec8.SecD

/-!
# Sec8/TransOff: pointwise comparison (S8.9), the offset `w̃` (eq:offset) and its size (S8.20)

Lane L8, sub-task "transverse". Paper (§8, tex 672–676):

> For the second, write the denominator as `K_i(v+w)`, with `w` centered, initially zero and
> replaced by (eq:offset) `\widetilde{π a(z)} − \widetilde{π b}` in the lifted formula. …
> Apply (eq:transverse) to `π b` via the intermediate diagonal tuple.

Blueprint B3 S8.9 (pointwise comparison, not in the paper): `|Y²_p − Y¹_p|² ≤ A_0² ρ_p`, `ρ_p` the
probability from `p` of a nonzero stop; S8.20 (size of the offset, not in the paper):
`‖w̃‖ ≤ C_w(β + √a)` at rows where the hitting probabilities are `< a`.

Contents:
* `pointwise_cmp` (**S8.9**, abstract Setting C, via the RMS contraction `angF_sq_sub_le`):
  `(Y²_p − Y¹_p)² ≤ 4 · E_p[nonzero stop]` (with `A_0 ≤ 2`: the angles lie in `[0,2]`), and
  `pointwise_child`: at a nonstopped row, `|Y²_{p·k} − Y¹_{p·k}| ≤ 2√(d ρ_p)`.
* `HoloB` — **needed from sub-lane Holo (S8.3(g))**: a holomorphic extension `bC` of the chord
  slopes `b_i(y,y') = secant y y' i` to a polyrectangle of width `r` about `[0,2]^{d+d}`, bounded
  by `M`. From it: `piC` (`π b` extended), the two transverse functions
  `kap1 i = πb_i(ζ₁,ζ₂) − πb_i(ζ₁,ζ₁)` and `kap2 i = πb_i(ζ₂,ζ₂) − πb_i(ζ₁,ζ₁)`, with
  `trans1 : TransHyp (kap1 i) …` and `trans2 : TransHyp (kap2 i) …` (constant `4M`); this uses
  `center_secant_const` (`π b(c𝟏, c'𝟏) = 0`, S8.3(f)).
* `wS_split`: the offset symbol is `w = −[πb(y,y') − πb(y,y)] − [πb(y,y) − πb(z,z)]`, so
  `w̃ = −κ̃₁(y,y') − κ̃₂(z,y)` (the intermediate diagonal tuple `y`).
* **`offset_size` (S8.20)**: if the child tuples satisfy `|y' − y| ≤ η`, `|y − z| ≤ η` pointwise,
  then `‖w̃_i‖ ≤ 16dMη/r + 8 K₁(r) M β`; `offset_size_hit`: the same with `η = 2√(da)` from
  `ρ₁(y), ρ₂(y) ≤ a` (S8.9 for the target pair `(D^{(j)}, D^{(j)+})` and the reference pair
  `(D^{ref}, D^{(j)})`, each with any stopping rule for which the recursion holds).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-! ### S8.9: pointwise comparison by nonzero-stop probabilities -/

/-- **S8.9**: `(Y²_p − Y¹_p)² ≤ 4 · E_p[𝟙 nonzero stop]` (any depth). -/
theorem pointwise_cmp (hd : 2 ≤ d) {P : CmpData d ι} (H : CmpHyp P) :
    ∀ (n : ℕ) (p : Word d) (x : ι), (P.Y2 p x - P.Y1 p x) ^ 2 ≤ 4 * tE P.stop (nzStop P) p n := by
  have hbase : ∀ p x, (P.Y2 p x - P.Y1 p x) ^ 2 ≤ 4 * nzStop P p := by
    intro p x
    unfold nzStop
    split_ifs with h
    · rw [h]; simp
    · have a := H.box1 p x; have b := H.box2 p x
      rw [mul_one]
      nlinarith [a.1, a.2, b.1, b.2]
  intro n
  induction n with
  | zero => intro p x; exact hbase p x
  | succ n ih =>
    intro p x
    by_cases hs : P.stop p = true
    · rw [tE_of_stop _ hs]; exact hbase p x
    · have hsf : P.stop p = false := by simpa using hs
      rw [tE_succ_of_not _ _ hsf, H.rec2 p hsf x, H.rec1 p hsf x, ← mul_sub, mul_pow]
      have hJ : (1 - P.J p x) ^ 2 ≤ 1 := by
        rcases H.J01 p x with h | h <;> rw [h] <;> norm_num
      have hF := angF_sq_sub_le hd (P.ch1 p x) (P.ch2 p x)
      have hc : (∑ i, (P.ch2 p x i - P.ch1 p x i) ^ 2) ≤ ∑ i, 4 * tE P.stop (nzStop P) (p ++ [i]) n :=
        sum_le_sum fun i _ => ih (p ++ [i]) x
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have h0 := sq_nonneg (angF (lamC d) (P.ch2 p x) - angF (lamC d) (P.ch1 p x))
      rw [← mul_sum] at hc
      have h3 : (∑ i, (P.ch2 p x i - P.ch1 p x i) ^ 2) / d ≤
          4 * ((∑ i, tE P.stop (nzStop P) (p ++ [i]) n) / d) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hc hd0.le
      calc (1 - P.J p x) ^ 2 * (angF (lamC d) (P.ch2 p x) - angF (lamC d) (P.ch1 p x)) ^ 2
          ≤ 1 * (angF (lamC d) (P.ch2 p x) - angF (lamC d) (P.ch1 p x)) ^ 2 :=
            mul_le_mul_of_nonneg_right hJ h0
        _ ≤ _ := by rw [one_mul]; exact hF.trans h3

/-- S8.9 at the children of a nonstopped row: `|Y²_{p·k} − Y¹_{p·k}| ≤ 2√(d ρ_p)`. -/
theorem pointwise_child (hd : 2 ≤ d) {P : CmpData d ι} (H : CmpHyp P) {p : Word d}
    (hp : P.stop p = false) (n : ℕ) (k : Fin d) (x : ι) :
    |P.Y2 (p ++ [k]) x - P.Y1 (p ++ [k]) x| ≤ 2 * √(d * tE P.stop (nzStop P) p (n + 1)) := by
  have h := pointwise_cmp hd H n (p ++ [k]) x
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hnn : ∀ q, 0 ≤ tE P.stop (nzStop P) q n := fun q =>
    tE_nonneg' _ (fun y => by unfold nzStop; split_ifs <;> norm_num) _ _
  have hk : tE P.stop (nzStop P) (p ++ [k]) n ≤ d * tE P.stop (nzStop P) p (n + 1) := by
    rw [tE_succ_of_not _ _ hp, mul_div_cancel₀ _ hd0.ne']
    exact single_le_sum (f := fun i => tE P.stop (nzStop P) (p ++ [i]) n) (fun i _ => hnn _)
      (mem_univ k)
  have h2 : (P.Y2 (p ++ [k]) x - P.Y1 (p ++ [k]) x) ^ 2 ≤
      (2 * √(d * tE P.stop (nzStop P) p (n + 1))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith [hnn (p ++ [k])])]
    nlinarith
  have h3 := abs_le_of_sq_le_sq' h2 (by positivity)
  exact abs_le.mpr ⟨h3.1, h3.2⟩

/-! ### `π b` at pairs of constant tuples -/

lemma center_const_eq_zero (hd : 2 ≤ d) {v : Fin d → ℝ} (hv : ∀ i j, v i = v j) (i : Fin d) :
    center v i = 0 := by
  unfold center slotAvg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have : ∑ j, v j = d * v i := by
    rw [show (∑ j, v j) = ∑ _j : Fin d, v i from sum_congr rfl fun j _ => hv j i]
    simp
  rw [this, mul_div_cancel_left₀ _ hd0.ne', sub_self]

/-- S8.3(f): `π b(c𝟏, c'𝟏) = 0`. -/
lemma center_secant_const (hd : 2 ≤ d) (c c' : ℝ) (i : Fin d) :
    center (secant (fun _ : Fin d => c) (fun _ => c')) i = 0 := by
  refine center_const_eq_zero hd (fun i j => ?_) i
  simp only [secant, AngularLoss.slope, move_apply, diff]

/-! ### The holomorphic extension of the chord slopes (needed from sub-lane Holo, S8.3(g)) -/

/-- **Hypothesis S8.3(g)** (to be supplied by `Holo*.lean`): `bC i` is analytic on an open set
containing the polyrectangle of width `r` about `[0,2]^{d+d}`, bounded by `M` there, and equals the
chord slope `b_i(y,y')` at real points of the box. -/
structure HoloB (bC : Fin d → (Fin (d + d) → ℂ) → ℂ) (r M : ℝ) : Prop where
  r_pos : 0 < r
  holo : ∃ U, IsOpen U ∧ polyRect (lo2 d) (hi2 d) r ⊆ U ∧ ∀ i, AnalyticOnNhd ℂ (bC i) U
  bound : ∀ i, ∀ ζ ∈ polyRect (lo2 d) (hi2 d) r, ‖bC i ζ‖ ≤ M
  real : ∀ i y y', Box y → Box y' → bC i (pr2 y y') = (secant y y' i : ℂ)

/-- `π b` extended: `bC_i − (1/d) Σ_j bC_j`. -/
def piC (bC : Fin d → (Fin (d + d) → ℂ) → ℂ) (i : Fin d) (ζ : Fin (d + d) → ℂ) : ℂ :=
  bC i ζ - (∑ j, bC j ζ) / d

/-- Index map duplicating the second block. -/
def dupIdx2 (d : ℕ) : Fin (d + d) → Fin (d + d) :=
  Fin.append (fun i => Fin.natAdd d i) (fun i => Fin.natAdd d i)

/-- `(ζ₁, ζ₂) ↦ (ζ₂, ζ₂)`. -/
def dup2 (ζ : Fin (d + d) → ℂ) : Fin (d + d) → ℂ := fun l => ζ (dupIdx2 d l)

lemma dup2_pr2 (y y' : Fin d → ℝ) : dup2 (pr2 y y') = pr2 y' y' := by
  funext l
  induction l using Fin.addCases with
  | left i => simp only [dup2, dupIdx2, Fin.append_left, pr2_right, pr2_left]
  | right i => simp only [dup2, dupIdx2, Fin.append_right, pr2_right]

lemma dup2_mem {ρ : ℝ} {ζ : Fin (d + d) → ℂ} (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) ρ) :
    dup2 ζ ∈ polyRect (lo2 d) (hi2 d) ρ := fun l => by
  simpa [dup2, lo2, hi2] using hζ (dupIdx2 d l)

/-- An index-permutation map is analytic (a continuous linear map). -/
lemma analyticAt_reindex {N : ℕ} (f : Fin N → Fin N) (ζ : Fin N → ℂ) :
    AnalyticAt ℂ (fun ζ : Fin N → ℂ => fun l => ζ (f l)) ζ := by
  have e : (fun ζ : Fin N → ℂ => fun l => ζ (f l)) =
      ⇑(ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ)
        (f l)) := by
    funext ζ l; rfl
  rw [e]; exact ContinuousLinearMap.analyticAt _ _

/-- The first transverse function `πb_i(ζ₁,ζ₂) − πb_i(ζ₁,ζ₁)`. -/
def kap1 (bC : Fin d → (Fin (d + d) → ℂ) → ℂ) (i : Fin d) (ζ : Fin (d + d) → ℂ) : ℂ :=
  piC bC i ζ - piC bC i (dup1 ζ)

/-- The second transverse function `πb_i(ζ₂,ζ₂) − πb_i(ζ₁,ζ₁)`. -/
def kap2 (bC : Fin d → (Fin (d + d) → ℂ) → ℂ) (i : Fin d) (ζ : Fin (d + d) → ℂ) : ℂ :=
  piC bC i (dup2 ζ) - piC bC i (dup1 ζ)

/-- The real first form `πb_i(y,y') − πb_i(y,y)`. -/
def kapR1 (i : Fin d) (y y' : Fin d → ℝ) : ℝ := center (secant y y') i - center (secant y y) i
/-- The real second form `πb_i(y',y') − πb_i(y,y)`. -/
def kapR2 (i : Fin d) (y y' : Fin d → ℝ) : ℝ := center (secant y' y') i - center (secant y y) i

section Holo

variable {bC : Fin d → (Fin (d + d) → ℂ) → ℂ} {r M : ℝ}

lemma piC_real (hb : HoloB bC r M) (i : Fin d) {y y' : Fin d → ℝ} (hy : Box y) (hy' : Box y') :
    piC bC i (pr2 y y') = (center (secant y y') i : ℂ) := by
  unfold piC center slotAvg
  rw [hb.real i y y' hy hy']
  simp_rw [hb.real _ y y' hy hy']
  push_cast; ring

lemma piC_bound (hb : HoloB bC r M) (i : Fin d) {ζ : Fin (d + d) → ℂ}
    (hζ : ζ ∈ polyRect (lo2 d) (hi2 d) r) (hd : 2 ≤ d) : ‖piC bC i ζ‖ ≤ 2 * M := by
  unfold piC
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : ‖(∑ j, bC j ζ) / d‖ ≤ M := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd0]
    calc ‖∑ j, bC j ζ‖ ≤ ∑ j, ‖bC j ζ‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, M := sum_le_sum fun j _ => hb.bound j ζ hζ
      _ = M * d := by simp [mul_comm]
  have := norm_sub_le (bC i ζ) ((∑ j, bC j ζ) / d)
  linarith [hb.bound i ζ hζ]

lemma piC_analytic {U : Set (Fin (d + d) → ℂ)} (hU : ∀ i, AnalyticOnNhd ℂ (bC i) U) (i : Fin d) :
    AnalyticOnNhd ℂ (piC bC i) U := by
  intro ζ hζ
  unfold piC
  refine (hU i ζ hζ).sub ?_
  have : AnalyticAt ℂ (fun ζ => ∑ j, bC j ζ) ζ := by
    have := Finset.analyticAt_sum (𝕜 := ℂ) (N := univ) (f := fun j => bC j) (c := ζ)
      fun j _ => hU j ζ hζ
    have e : (fun ζ => ∑ j, bC j ζ) = ∑ j, bC j := by funext z; simp [Finset.sum_apply]
    rw [e]; exact this
  exact this.div analyticAt_const (by
    have : (d : ℂ) ≠ 0 := by
      intro h; exact absurd (by exact_mod_cast h : d = 0) (by intro h0; subst h0; exact absurd i.isLt (by omega))
    exact this)

/-- `kap1 i` is a transverse function (TransHyp, constant `4M`). -/
theorem trans1 (hd : 2 ≤ d) (hb : HoloB bC r M) (i : Fin d) :
    TransHyp (kap1 bC i) (kapR1 i) r (4 * M) where
  r_pos := hb.r_pos
  holo := by
    obtain ⟨U, hU, hRU, hκ⟩ := hb.holo
    refine ⟨U ∩ {ζ | dup1 ζ ∈ U}, hU.inter (hU.preimage differentiable_dup1.continuous),
      fun ζ hζ => ⟨hRU hζ, hRU (dup1_mem hζ)⟩, fun ζ hζ => ?_⟩
    unfold kap1
    exact (piC_analytic hκ i ζ hζ.1).sub
      ((piC_analytic hκ i (dup1 ζ) hζ.2).comp (analyticAt_reindex (dupIdx d) ζ))
  bound ζ hζ := by
    unfold kap1
    have h1 := piC_bound hb i hζ hd
    have h2 := piC_bound hb i (dup1_mem hζ) hd
    have := norm_sub_le (piC bC i ζ) (piC bC i (dup1 ζ))
    linarith
  real y y' hy hy' := by
    unfold kap1 kapR1
    rw [dup1_pr2, piC_real hb i hy hy', piC_real hb i hy hy]
    push_cast; ring
  diag y _ := by unfold kapR1; ring
  const c c' _ _ := by
    unfold kapR1
    rw [center_secant_const hd, center_secant_const hd, sub_zero]

/-- `kap2 i` is a transverse function (TransHyp, constant `4M`). -/
theorem trans2 (hd : 2 ≤ d) (hb : HoloB bC r M) (i : Fin d) :
    TransHyp (kap2 bC i) (kapR2 i) r (4 * M) where
  r_pos := hb.r_pos
  holo := by
    obtain ⟨U, hU, hRU, hκ⟩ := hb.holo
    have hc2 : Continuous (dup2 (d := d)) := by unfold dup2; fun_prop
    refine ⟨{ζ | dup2 ζ ∈ U} ∩ {ζ | dup1 ζ ∈ U}, (hU.preimage hc2).inter
      (hU.preimage differentiable_dup1.continuous),
      fun ζ hζ => ⟨hRU (dup2_mem hζ), hRU (dup1_mem hζ)⟩, fun ζ hζ => ?_⟩
    unfold kap2
    exact ((piC_analytic hκ i (dup2 ζ) hζ.1).comp (analyticAt_reindex (dupIdx2 d) ζ)).sub
      ((piC_analytic hκ i (dup1 ζ) hζ.2).comp (analyticAt_reindex (dupIdx d) ζ))
  bound ζ hζ := by
    unfold kap2
    have h1 := piC_bound hb i (dup2_mem hζ) hd
    have h2 := piC_bound hb i (dup1_mem hζ) hd
    have := norm_sub_le (piC bC i (dup2 ζ)) (piC bC i (dup1 ζ))
    linarith
  real y y' hy hy' := by
    unfold kap2 kapR2
    rw [dup2_pr2, dup1_pr2, piC_real hb i hy' hy', piC_real hb i hy hy]
    push_cast; ring
  diag y _ := by unfold kapR2; ring
  const c c' _ _ := by
    unfold kapR2
    rw [center_secant_const hd, center_secant_const hd, sub_zero]

end Holo

end CriticalCounting.Walks.Prop31.Sec8
