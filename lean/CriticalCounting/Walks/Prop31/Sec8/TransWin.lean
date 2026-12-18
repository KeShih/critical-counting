import CriticalCounting.Walks.Prop31.Sec8.TransSize

/-!
# Sec8/TransWin: (eq:car) of the second factor, one comparison window at a time (B3 S8.23)

Lane L8, sub-task "transverse". Paper (§8, "Choosing the common reference", tex 676):

> From any pre-crossing row compare the two actual tuples and the reference until first reaching
> `N_I`, or until failure or a fresh auxiliary cutoff. Their fixed rules agree up to that hit, of
> probability below `a`. In an individual stage compare just until reaching `z_j` with its fixed
> restrictions. Apply (eq:transverse) to `π b` via the intermediate diagonal tuple, continuing the
> comparison beyond a stage change if necessary but counting only that stage's costs. For
> (eq:offset) this gives squared sum at most `C(a + e^{-10L⁴})‖u‖²` per stage for each sign. …
> Summing conditionally at stage starts proves (eq:car) for these differences and likewise for the
> original input errors by (eq:trial).

## Per-window statement (`window_car`, **S8.23 per window**)
A window starts at a row `q`; its rows are the non-stopped rows of a stopping rule `stW` (window
end: stage end, target stop, `D^{(j)}`-row, death, outer cutoff — whatever the stage structure
uses). Two Setting-C comparisons are run from `q`:
* `P₁` — the target pair `(Y^{D^{(j)}}, Y^{D^{(j)+}})` with its comparison stop `st₁`;
* `P₂` — the reference pair `(Y^{ref}, Y^{D^{(j)}})` (`P₂.Y2 = P₁.Y1`) with comparison stop `st₂`;
and a fresh cutoff indicator `ct`. Hypotheses: every comparison stop is a window end or a fresh
cutoff (`hst1`, `hst2`: rows of the window before the fresh cutoff are live for both comparisons,
S8.22(e)), and a crude per-row bound `wPart(v) ≤ K_c‖v‖²` at window rows (S8.20 via
`offset_size_hit` + `wPart_crude`). Conclusion:
`E_q Σ_{window rows} Σ_± Σ_i ‖w̃^±_i u‖² ≤ C_win (ρ₁(q) + ρ₂(q)) ‖u‖² + K_c n ε_cut(q) ‖u‖²`,
`ρ_k(q) = P_q(nonzero stop of P_k)`, `ε_cut(q) = P_q(window cut by the fresh cutoff)` (stops of
`stW ∨ ct` not in `stW`), `C_win = 4d C_T(r,4M) C'_ch (2+2β)²`.

## Reduction of `hCar2` (`sec_car`)
`E_x Σ_{rows} D^{(2)}_y(u)² ≤ 2(3d+1)(2γ_J² + 4d²β² + W)‖u‖²` whenever the offset part satisfies
`E_x Σ_{rows} wPart(u) ≤ W‖u‖²` (the `y, y', J` parts as in S8.7(car)). With `W` from summing
`window_car` over the windows of target `j` this is exactly `hCar2` of `lemma81_split` for
`D2 j = secD hw Λ (P j) (Yr j)`.

## What the stage structure must provide (summation, done at integration)
For every target `j` and every subtree root `x` before `τ_j ∧ σ`: a decomposition of the rows of
`(P j)`'s tree from `x` into windows (stage pieces) such that, conditionally at each window start
`q_s`: (i) `ρ₁(q_s), ρ₂(q_s) ≤ a` for that window's comparisons (individual stage: `s_j(q_s) < a`;
interval stage: `s(I')(q_s) < a`, B3 S8.22(e) + S8.9/S8.13), (ii) `ε_cut(q_s) ≤ e^{-10L⁴}` (I-51(b)),
(iii) the window rows satisfy `hst1/hst2` and the crude bound (S8.22(e) at every row), and
(iv) the expected number of windows from any row is `≤ 4` (S8.22(d)). Then
`W = 4(2 C_win a + K_c n e^{-10L⁴})`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-! ### Two tree lemmas -/

/-- A row function bounded by `c` has row sum `≤ c k` over `k` levels. -/
lemma tS_le_const [NeZero d] (stop : Word d → Bool) {f : Word d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y, stop y = false → f y ≤ c) : ∀ (k : ℕ) (y : Word d), tS stop f y k ≤ c * k
  | 0, y => by simp
  | k + 1, y => by
    by_cases hs : stop y = true
    · rw [tS_of_stop _ hs]; positivity
    · have hsf : stop y = false := by simpa using hs
      rw [tS_succ_of_not _ _ hsf]
      have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
      have hsum : (∑ i, tS stop f (y ++ [i]) k) / d ≤ c * k := by
        rw [div_le_iff₀ hd0]
        calc ∑ i, tS stop f (y ++ [i]) k ≤ ∑ _i : Fin d, c * k :=
              sum_le_sum fun i _ => tS_le_const stop hc hf k (y ++ [i])
          _ = c * k * d := by simp [mul_comm]
      have := hf y hsf
      push_cast; linarith

/-- `tEk ≤ tE` when the fuel-dependent terminal function is dominated. -/
lemma tEk_le_tE (stop : Word d → Bool) {g : Word d → ℕ → ℝ} {h : Word d → ℝ} :
    ∀ (n : ℕ) (v : Word d), (∀ y k, k ≤ n → g y k ≤ h y) → tEk stop g v n ≤ tE stop h v n
  | 0, v, hg => by simp only [tEk, tE_zero]; exact hg v 0 le_rfl
  | n + 1, v, hg => by
    rw [tEk, tE_succ]
    split_ifs with hs
    · exact hg v (n + 1) le_rfl
    · refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
      exact tEk_le_tE stop n (v ++ [i]) fun y k hk => hg y k (by omega)

/-! ### The window bound -/

/-- `C_win = 4d C_T(r, 4M) C'_ch (2+2β)²`. -/
def CWin (d : ℕ) (r M Cp β : ℝ) : ℝ := 4 * d * CTr d r (4 * M) * CprCh d Cp * (2 + 2 * β) ^ 2

/-- The indicator of a window cut: a stop of `stW ∨ ct` that is not a window end. -/
def cutInd (stW : Word d → Bool) (y : Word d) : ℝ := if stW y = true then 0 else 1

/-- **S8.23, one window**: the offset part of (eq:car) over the rows of one comparison window. -/
theorem window_car (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ)
    {P1 P2 : CmpData d ι} (H1 : CmpHyp P1) (H2 : CmpHyp P2) (h21 : P2.Y2 = P1.Y1)
    {β γJ Cp γ : ℝ} (hβ0 : 0 ≤ β) (h1 : TrialSub Λ P1.Y1 β) (h2 : TrialSub Λ P1.Y2 β)
    (hr : TrialSub Λ P2.Y1 β) (hJ1 : TrialSub Λ P1.J γJ) (hJ2 : TrialSub Λ P2.J γJ)
    (hAO1 : ∀ s p, P1.stop p = false → PertHyp w Cp γ (chordR hw Λ s P1 p))
    (hAO2 : ∀ s p, P2.stop p = false → PertHyp w Cp γ (chordR hw Λ s P2 p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    {bC : Fin d → (Fin (d + d) → ℂ) → ℂ} {r M : ℝ} (hb : HoloB bC r M) (hβr : β ≤ r / 8)
    (stW ct : Word d → Bool)
    (hst1 : ∀ y, P1.stop y = true → (stW y || ct y) = true)
    (hst2 : ∀ y, P2.stop y = true → (stW y || ct y) = true)
    {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hcrude : ∀ y, stW y = false → ∀ v, wPart Λ P1 P2.Y1 v y ≤ Kc * nsq w v)
    (u : ι → ℂ) (q : Word d) :
    tS stW (wPart Λ P1 P2.Y1 u) q n ≤
      CWin d r M Cp β * (tE P1.stop (nzStop P1) q n + tE P2.stop (nzStop P2) q n) * nsq w u +
        Kc * n * tE (fun y => stW y || ct y) (cutInd stW) q n * nsq w u := by
  have : NeZero d := ⟨by omega⟩
  set stop' : Word d → Bool := fun y => stW y || ct y
  have hstW : ∀ y, stW y = true → stop' y = true := fun y h => by simp [stop', h]
  set f := wPart Λ P1 P2.Y1 u
  have hf0 : ∀ y, 0 ≤ f y := wPart_nonneg hw Λ P1 P2.Y1 u
  have hu0 := nsq_nonneg hw u
  -- the two transverse parts
  set f1 : Word d → ℝ := fun y => ∑ σ : Bool, ∑ i,
    nsq w (Λ.L σ (fun x => kap1 bC i (pr2 (P1.ch1 y x) (P1.ch2 y x))) u)
  set f2 : Word d → ℝ := fun y => ∑ σ : Bool, ∑ i,
    nsq w (Λ.L σ (fun x => kap2 bC i (pr2 (P2.ch1 y x) (P2.ch2 y x))) u)
  have hch : ∀ y x, P1.ch1 y x = P2.ch2 y x := fun y x => by
    funext i; show P1.Y1 (y ++ [i]) x = P2.Y2 (y ++ [i]) x; rw [h21]
  have hpt : ∀ y, f y ≤ 2 * f1 y + 2 * f2 y := by
    intro y
    simp only [f, f1, f2, wPart, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun σ _ => sum_le_sum fun i _ => ?_
    have := nsq_wS_le hd hw Λ σ hb H1 (fun q x => H2.box1 q x) y i u
    have e : (fun x => kap2 bC i (pr2 (refCh P2.Y1 y x) (P1.ch1 y x))) =
        fun x => kap2 bC i (pr2 (P2.ch1 y x) (P2.ch2 y x)) := by
      funext x; rw [hch y x]; rfl
    rw [e] at this
    exact this
  have hf10 : ∀ y, 0 ≤ f1 y := fun y => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nsq_nonneg hw _
  have hf20 : ∀ y, 0 ≤ f2 y := fun y => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nsq_nonneg hw _
  have hβr' : β ≤ r / 8 := hβr
  have hh1 : TrialSub Λ P2.Y2 β := by rw [h21]; exact h1
  set K := CTr d r (4 * M) * CprCh d Cp * (2 + 2 * β) ^ 2
  have hT1 : tS P1.stop f1 q n ≤ 2 * d * (K * nsq w u * tE P1.stop (nzStop P1) q n) := by
    simp only [f1]
    rw [tS_sum]
    calc ∑ σ : Bool, tS P1.stop (fun y => ∑ i,
          nsq w (Λ.L σ (fun x => kap1 bC i (pr2 (P1.ch1 y x) (P1.ch2 y x))) u)) q n
        ≤ ∑ _σ : Bool, ∑ _i : Fin d, K * nsq w u * tE P1.stop (nzStop P1) q n := by
          refine sum_le_sum fun σ _ => ?_
          rw [tS_sum]
          exact sum_le_sum fun i _ => (transverse_nz hd hw hFC σ H1 hβ0 h1 h2 hJ1 (hAO1 σ) hγ0 hγ
            n hsmall (trans1 hd hb i) hβr' u q).trans (le_of_eq (by simp only [K]))
      _ = _ := by simp; ring
  have hT2 : tS P2.stop f2 q n ≤ 2 * d * (K * nsq w u * tE P2.stop (nzStop P2) q n) := by
    simp only [f2]
    rw [tS_sum]
    calc ∑ σ : Bool, tS P2.stop (fun y => ∑ i,
          nsq w (Λ.L σ (fun x => kap2 bC i (pr2 (P2.ch1 y x) (P2.ch2 y x))) u)) q n
        ≤ ∑ _σ : Bool, ∑ _i : Fin d, K * nsq w u * tE P2.stop (nzStop P2) q n := by
          refine sum_le_sum fun σ _ => ?_
          rw [tS_sum]
          exact sum_le_sum fun i _ => (transverse_nz hd hw hFC σ H2 hβ0 hr hh1 hJ2 (hAO2 σ) hγ0 hγ
            n hsmall (trans2 hd hb i) hβr' u q).trans (le_of_eq (by simp only [K]))
      _ = _ := by simp; ring
  -- part A: rows before the fresh cutoff
  have hA : tS stop' f q n ≤ 2 * tS P1.stop f1 q n + 2 * tS P2.stop f2 q n := by
    calc tS stop' f q n ≤ tS stop' (fun y => 2 * f1 y + 2 * f2 y) q n :=
          tS_mono _ fun x _ _ => hpt _
      _ = 2 * tS stop' f1 q n + 2 * tS stop' f2 q n := by
          rw [tS_add, tS_mul_left, tS_mul_left]
      _ ≤ 2 * tS P1.stop f1 q n + 2 * tS P2.stop f2 q n := by
          have a := tS_le_of_le_stop P1.stop hst1 hf10 q n
          have b := tS_le_of_le_stop P2.stop hst2 hf20 q n
          linarith
  -- part B: rows after a fresh cutoff (crude)
  have hB : tEk stop' (fun y k => tS stW f y k) q n ≤
      Kc * nsq w u * n * tE stop' (cutInd stW) q n := by
    rw [← tE_mul_left]
    refine tEk_le_tE stop' n q fun y k hk => ?_
    unfold cutInd
    split_ifs with hy
    · rw [tS_of_stop _ hy, mul_zero]
    · have hyf : stW y = false := by simpa using hy
      have := tS_le_const stW (mul_nonneg hKc hu0) (fun z hz => hcrude z hz u) k y
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
      rw [mul_one]
      nlinarith [mul_nonneg hKc hu0]
  rw [tS_split stW hstW f q n]
  have hK0 : 0 ≤ K := by
    have := CTr_nonneg d r (4 * M)
    have : 0 ≤ CprCh d Cp := by
      unfold CprCh
      have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) Cp)
      positivity
    positivity
  have hcw : CWin d r M Cp β = 4 * d * K := by simp only [CWin, K]; ring
  rw [hcw]
  nlinarith

/-- The crude per-row bound from S8.20 at a row where both comparisons (without the fresh cutoff)
are live and have nonzero-stop probability `≤ a`: `wPart(v) ≤ 2d C_w(2√(da), β)² ‖v‖²`. -/
lemma wPart_hit (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ)
    {P1 P2 : CmpData d ι} (H1 : CmpHyp P1) (H2 : CmpHyp P2) (h21 : P2.Y2 = P1.Y1)
    {β : ℝ} (hβ0 : 0 ≤ β) (h1 : TrialSub Λ P1.Y1 β) (h2 : TrialSub Λ P1.Y2 β)
    (hr : TrialSub Λ P2.Y1 β) {bC : Fin d → (Fin (d + d) → ℂ) → ℂ} {r M : ℝ}
    (hb : HoloB bC r M) (hβr : β ≤ r / 4) {y : Word d} (hy1 : P1.stop y = false)
    (hy2 : P2.stop y = false) (n : ℕ) {a : ℝ}
    (hρ1 : tE P1.stop (nzStop P1) y (n + 1) ≤ a) (hρ2 : tE P2.stop (nzStop P2) y (n + 1) ≤ a)
    (v : ι → ℂ) :
    wPart Λ P1 P2.Y1 v y ≤ 2 * d * CwOff d r M (2 * √(d * a)) β ^ 2 * nsq w v :=
  wPart_crude hw Λ P1 P2.Y1 y (fun σ i => offset_size_hit hd hw hFC σ H1 H2 h21 hβ0 h1 h2 hr hb
    hβr hy1 hy2 n hρ1 hρ2 i) v

/-! ### Reduction of `hCar2` to the offset part -/

/-- The non-offset part of the second-row error sum: `Σ_± (‖(J̃−J)u‖² + Σ_i (‖(ỹ_i−y_i)u‖² +
‖(ỹ'_i−y'_i)u‖²))`. -/
def yjPart (Λ : LiftSys ι w) (P : CmpData d ι) (u : ι → ℂ) (y : Word d) : ℝ :=
  ∑ σ : Bool, (nsq w (Λ.err σ (P.J y) u) +
    ∑ i, (nsq w (Λ.err σ (P.Y1 (y ++ [i])) u) + nsq w (Λ.err σ (P.Y2 (y ++ [i])) u)))

lemma secErr_sum (Λ : LiftSys ι w) (P : CmpData d ι) (Yr : Word d → ι → ℝ) (u : ι → ℂ)
    (y : Word d) :
    ∑ e : SecIx d, nsq w (secErr Λ P Yr y e u) = yjPart Λ P u y + wPart Λ P Yr u y := by
  unfold yjPart wPart
  rw [← sum_add_distrib, Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, secErr]
  rw [add_assoc, ← sum_add_distrib]

/-- **`hCar2` from the offset part**: `E Σ D^{(2)}(u)² ≤ 2(3d+1)(2γ_J² + 4d²β² + W)‖u‖²`.
The reference system may depend on the row (`R y`: the reference of the stage current at `y`). -/
theorem sec_car (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (P : CmpData d ι)
    (R : Word d → Word d → ι → ℝ) {β γJ : ℝ} (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β)
    (hJ : TrialSub Λ P.J γJ) (x : Word d) (m : ℕ) (u : ι → ℂ) {W : ℝ}
    (hW : tS P.stop (fun y => wPart Λ P (R y) u y) x m ≤ W * nsq w u) :
    tS P.stop (fun y => secD hw Λ P (R y) y u ^ 2) x m ≤
      2 * (3 * (d : ℝ) + 1) * (2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 + W) * nsq w u := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set K : ℝ := 2 * (3 * (d : ℝ) + 1)
  have hcard : ((univ : Finset (SecIx d)).card : ℝ) = K := by
    rw [card_univ, card_SecIx]; push_cast; ring
  have hgn : ∀ (Y : Word d → ι → ℝ) (σ : Bool) (y : Word d), 0 ≤ nsq w (Λ.err σ (Y y) u) :=
    fun _ _ _ => nsq_nonneg hw _
  have hyj : tS P.stop (yjPart Λ P u) x m ≤ (2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2) * nsq w u := by
    unfold yjPart
    rw [tS_sum]
    have hσ : ∀ σ : Bool, tS P.stop (fun y => nsq w (Λ.err σ (P.J y) u) +
        ∑ i, (nsq w (Λ.err σ (P.Y1 (y ++ [i])) u) + nsq w (Λ.err σ (P.Y2 (y ++ [i])) u))) x m ≤
        (γJ ^ 2 + 2 * (d : ℝ) ^ 2 * β ^ 2) * nsq w u := by
      intro σ
      rw [tS_add, tS_sum]
      have hJt := (tS_le_of_le_stop (fun _ => false) (stop' := P.stop) (by simp)
        (fun y => hgn P.J σ y) x m).trans (hJ σ x m u)
      have hi : ∀ i, tS P.stop (fun y => nsq w (Λ.err σ (P.Y1 (y ++ [i])) u) +
          nsq w (Λ.err σ (P.Y2 (y ++ [i])) u)) x m ≤ 2 * d * β ^ 2 * nsq w u := by
        intro i
        rw [tS_add]
        have a := (tS_child_le hd P.stop (fun y => hgn P.Y1 σ y) i x m).trans
          (mul_le_mul_of_nonneg_left (h1 σ x (m + 1) u) hd0.le)
        have b := (tS_child_le hd P.stop (fun y => hgn P.Y2 σ y) i x m).trans
          (mul_le_mul_of_nonneg_left (h2 σ x (m + 1) u) hd0.le)
        linarith
      calc _ ≤ γJ ^ 2 * nsq w u + ∑ _i : Fin d, 2 * d * β ^ 2 * nsq w u :=
            add_le_add hJt (sum_le_sum fun i _ => hi i)
        _ = _ := by simp; ring
    calc ∑ σ : Bool, _ ≤ ∑ _σ : Bool, (γJ ^ 2 + 2 * (d : ℝ) ^ 2 * β ^ 2) * nsq w u :=
          sum_le_sum fun σ _ => hσ σ
      _ = _ := by simp; ring
  calc tS P.stop (fun y => secD hw Λ P (R y) y u ^ 2) x m
      ≤ tS P.stop (fun y => K * (yjPart Λ P u y + wPart Λ P (R y) u y)) x m := by
        refine tS_mono _ fun z _ _ => ?_
        have := sumSN_sq_le hw univ (secErr Λ P (R (x ++ z)) (x ++ z)) u
        rw [hcard, secErr_sum] at this
        exact this
    _ = K * (tS P.stop (yjPart Λ P u) x m + tS P.stop (fun y => wPart Λ P (R y) u y) x m) := by
        rw [tS_mul_left, tS_add]
    _ ≤ K * ((2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2) * nsq w u + W * nsq w u) :=
        mul_le_mul_of_nonneg_left (add_le_add hyj hW) (by positivity)
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.Sec8
