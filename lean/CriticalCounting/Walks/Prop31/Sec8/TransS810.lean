import CriticalCounting.Walks.Prop31.Sec8.TransLift
import CriticalCounting.Walks.Prop31.Sec8.ChordT

/-!
# Sec8/TransS810: (eq:transverse) in Setting C (B3 S8.10)

Lane L8, sub-task "transverse". Paper (§8, tex 630–636):

> Write `πv = v − v̄𝟏`. For any fixed analytic row function `T(y,y')` constant when both tuples
> are constant, we will use
> `E Σ_{j<σ} ‖(T(ỹ,ỹ') − T(ỹ,ỹ))u‖² ≲_T E‖Z_σ‖²`.                                (eq:transverse)
> Indeed integrate its derivative in the second argument. The centered child difference is
> controlled by `e` in Lemma 7.1. The derivative along `𝟏` vanishes at neutrality and hence
> factors through the row offsets. Commute the lifted offsets next to the mean child difference.
> The resulting cost is bounded by `C(e + D(Z))`, since `‖Z̄_child − Z‖ ≤ e`. Sum by (eq:back).
> The same proof compares `T(y',y')` with `T(y,y)`.

Setting C as in `Chord.lean`; the lifted row function is the lift of the composed symbol
`x ↦ κC(y(x), y'(x))` with `y = (Y¹_{p·i})_i`, `y' = (Y²_{p·i})_i` (I-Lift(c)).

* `transverse_row` (per row): `‖κ(ỹ,ỹ') u‖² ≤ C_T · S'_p` with `S'_p = e_p² + D_p(Z_p)²` of the
  chord rows (`SpN … (chordR …)`), at **every** row (no recursion needed: the identity
  `(ỹ'_i − ỹ_i)u = ±Z_{p·i}` holds by definition of `Z`).
* **`transverse` (S8.10)**: `E_q Σ_{q ≤ p < σ} ‖κ(ỹ,ỹ')u‖² ≤ C_T C'_ch E_q ‖Z_σ‖²` from every node.
* `transverse_nz`: the same bounded by `C_T C'_ch (2+2β)² ‖u‖² P_q(nonzero stop)`.

**Both forms of (eq:transverse)** are instances: the hypothesis `TransHyp κC κR r M` only asks
that `κR` vanish on the diagonal and on pairs of constant tuples, which holds for
`κR = T(y,y') − T(y,y)` and for `κR = T(y',y') − T(y,y)` whenever `T(c𝟏, c'𝟏)` is constant
(`TransOff.lean` instantiates both with `T = π b`). The bound holds for the row sum over any
subset of rows (it is a sum of nonnegative terms, `tS_mono`).

Constant: `C_T = 3(K_C² d² + 16 d³ K_H² + 4 K_H²)`, `K_C = K₀(r/2)·2M/r`, `K_H = K₀(r/2)·16dM/r²`
(fixed: depends on `d`, `r`, `M` only). Hypotheses: `LiftFC Λ` (cross-lane), `β ≤ r/8`, the chord
transport hypotheses (as `chord_transport`).

Deviation: the paper commutes the offsets next to the mean child `Z̄`; we use `Z_p` (B3 S8.10).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- `K_C = K₀(r/2) · 2M/r`. -/
def KCc (d : ℕ) (r M : ℝ) : ℝ := K0 (lo2 d) (hi2 d) (r / 2) * (2 * M / r)
/-- `K_H = K₀(r/2) · 16dM/r²`. -/
def KHc (d : ℕ) (r M : ℝ) : ℝ := K0 (lo2 d) (hi2 d) (r / 2) * (d * (16 * M / r ^ 2))
/-- `C_T = 3(K_C² d² + 16 d³ K_H² + 4 K_H²)`. -/
def CTr (d : ℕ) (r M : ℝ) : ℝ :=
  3 * (KCc d r M ^ 2 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 3 * KHc d r M ^ 2 + 4 * KHc d r M ^ 2)

lemma CTr_nonneg (d : ℕ) (r M : ℝ) : 0 ≤ CTr d r M := by unfold CTr; positivity

/-- The child-angle symbols of the two systems at row `p`. -/
def chA (P : CmpData d ι) (p : Word d) : Fin d → ι → ℝ := fun k => P.Y1 (p ++ [k])
/-- The child-angle symbols of the second system at row `p`. -/
def chB (P : CmpData d ι) (p : Word d) : Fin d → ι → ℝ := fun k => P.Y2 (p ++ [k])

lemma ptX_ch (P : CmpData d ι) (p : Word d) (x : ι) :
    ptX (chA P p) (chB P p) x = pr2 (P.ch1 p x) (P.ch2 p x) := rfl

/-- Offsets from `y_*` are bounded by `√d B`: `‖(y_k − y_*) v‖ ≤ √d ‖B v‖`. -/
lemma nrm_dg_off_le (hw : ∀ x, 0 ≤ w x) {P : CmpData d ι} (p : Word d)
    (Y : Word d → ι → ℝ) (hY : ∀ x, AngularLoss.energy (fun i => Y (p ++ [i]) x) ≤ P.Bch p x ^ 2)
    (k : Fin d) (v : ι → ℂ) :
    nrm w (dg (fun x => Y (p ++ [k]) x - yStar d) v) ≤ √(d : ℝ) * nrm w (dg (P.Bch p) v) := by
  set ξ : ι → ℝ := fun x => Y (p ++ [k]) x - yStar d
  have hpt : ∀ x, (ξ * ξ) x ≤ ((d : ℝ) • (P.Bch p * P.Bch p)) x := by
    intro x
    have h1 : (Y (p ++ [k]) x - yStar d) ^ 2 ≤ ∑ i, (Y (p ++ [i]) x - yStar d) ^ 2 :=
      single_le_sum (f := fun i => (Y (p ++ [i]) x - yStar d) ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ k)
    have h2 := hY x
    unfold AngularLoss.energy slotAvg at h2
    have hd0 : (0 : ℝ) < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact absurd k.isLt (by omega)
      · exact_mod_cast h
    rw [div_le_iff₀ hd0] at h2
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ξ]
    nlinarith
  have h := qf_mono hw hpt v
  rw [qf_smul, ← nsq_dg, ← nsq_dg] at h
  unfold nrm
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt h

/-- The input errors of a chord row are dominated by its seminorm `D_p`. -/
lemma sum_err_le_chordD (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (P : CmpData d ι) (p : Word d)
    (s : Bool) (v : ι → ℂ) :
    ∑ k, (nrm w (Λ.err s (P.Y1 (p ++ [k])) v) + nrm w (Λ.err s (P.Y2 (p ++ [k])) v)) ≤
      chordD hw Λ P p v := by
  have hnn : ∀ e, 0 ≤ nrm w (chordErr Λ P p e v) := fun _ => nrm_nonneg _
  calc ∑ k, (nrm w (Λ.err s (P.Y1 (p ++ [k])) v) + nrm w (Λ.err s (P.Y2 (p ++ [k])) v))
      = ∑ j : Fin d × Bool, nrm w (chordErr Λ P p (s, some j) v) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_bool]; simp only [chordErr]; ring
    _ ≤ ∑ o : Option (Fin d × Bool), nrm w (chordErr Λ P p (s, o) v) := by
        rw [Fintype.sum_option]; linarith [hnn (s, none)]
    _ ≤ ∑ e : ErrIx d, nrm w (chordErr Λ P p e v) := by
        rw [Fintype.sum_prod_type]
        exact single_le_sum (f := fun σ => ∑ o, nrm w (chordErr Λ P p (σ, o) v))
          (fun σ _ => sum_nonneg fun o _ => hnn _) (mem_univ s)
    _ = chordD hw Λ P p v := rfl

/-- **Per-row transverse bound**: `‖κ(ỹ,ỹ')u‖² ≤ C_T S'_p`. -/
theorem transverse_row (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ)
    (s : Bool) {P : CmpData d ι} (H : CmpHyp P) {β : ℝ} (hβ0 : 0 ≤ β)
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β)
    {κC : (Fin (d + d) → ℂ) → ℂ} {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {r M : ℝ}
    (hT : TransHyp κC κR r M) (hβr : β ≤ r / 8) (u : ι → ℂ) (p : Word d) :
    nsq w (Λ.L s (fun x => κC (pr2 (P.ch1 p x) (P.ch2 p x))) u) ≤
      CTr d r M * SpN w (chordR hw Λ s P) (Zc Λ s P u) p := by
  set ya := chA P p
  set yb := chB P p
  have ha : ∀ k x, ya k x ∈ Icc (0 : ℝ) 2 := fun k x => H.box1 _ x
  have hb : ∀ k x, yb k x ∈ Icc (0 : ℝ) 2 := fun k x => H.box2 _ x
  have hea : ∀ k, OpLe w (Λ.err s (ya k)) β := fun k v => TrialSub.nrm_le hw hβ0 h1 s _ v
  have heb : ∀ k, OpLe w (Λ.err s (yb k)) β := fun k v => TrialSub.nrm_le hw hβ0 h2 s _ v
  set Z := Zc Λ s P u
  set σ : ℂ := (-1 : ℂ) ^ (p.length + 1)
  have hσ : ‖σ‖ = 1 := by simp [σ]
  have hσ2 : σ * σ = 1 := by
    simp only [σ]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hdiff : ∀ i, (Λ.Lr s (yb i) - Λ.Lr s (ya i)) u = σ • Z (p ++ [i]) := by
    intro i
    simp only [Z, Zc, List.length_append, List.length_singleton, smul_smul]
    rw [hσ2, one_smul]; rfl
  -- the lifted factorization applied to `u`
  have hfac := congrArg (fun T : Op ι => T u) (lift_kappa_eq (Λ := Λ) s hT ha hb)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply] at hfac
  have hfac' : Λ.L s (fun x => κC (ptX ya yb x)) u = σ • (∑ i,
      Λ.L s (fun x => Cc κC i (ptX ya yb x)) (Z (p ++ [i]) - Z p) +
      Λ.L s (fun x => ∑ i, Cc κC i (ptX ya yb x)) (Z p)) := by
    rw [hfac]
    have hS : (fun x => ∑ i, Cc κC i (ptX ya yb x)) = ∑ i, fun x => Cc κC i (ptX ya yb x) := by
      funext x; simp
    rw [hS, Λ.map_sum, LinearMap.sum_apply, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hdiff, map_smul, map_sub]; abel_nf
  -- norms
  set KC := KCc d r M
  set KH := KHc d r M
  have hC : ∀ i, OpLe w (Λ.L s (fun x => Cc κC i (ptX ya yb x))) KC :=
    fun i => lift_Cc_le hw hFC s hT ha hb hβ0 hβr hea heb i
  have hSb : nrm w (Λ.L s (fun x => ∑ i, Cc κC i (ptX ya yb x)) (Z p)) ≤
      KH * (2 * ∑ k, Ek Λ s ya yb (Z p) k) := lift_sumC_le hw hFC s hT ha hb hd hβ0 hβr hea heb (Z p)
  set a := ∑ i, nrm w (Z (p ++ [i]) - Z p)
  set b := nrm w (dg (P.Bch p) (Z p))
  set c := chordD hw Λ P p (Z p)
  have hEk : ∑ k, Ek Λ s ya yb (Z p) k ≤ 2 * d * √(d : ℝ) * b + c := by
    have hY1 : ∀ x, AngularLoss.energy (fun i => P.Y1 (p ++ [i]) x) ≤ P.Bch p x ^ 2 := fun x => by
      rw [Bch_sq H]; unfold B0sq
      have h0 : AngularLoss.energy (fun i => P.Y1 (p ++ [i]) x) =
          AngularLoss.energy (P.ch1 p x) := rfl
      have := energy_nonneg (P.ch2 p x); have := H.J_nonneg p x
      linarith
    have hY2 : ∀ x, AngularLoss.energy (fun i => P.Y2 (p ++ [i]) x) ≤ P.Bch p x ^ 2 := fun x => by
      rw [Bch_sq H]; unfold B0sq
      have h0 : AngularLoss.energy (fun i => P.Y2 (p ++ [i]) x) =
          AngularLoss.energy (P.ch2 p x) := rfl
      have := energy_nonneg (P.ch1 p x); have := H.J_nonneg p x
      linarith
    have hdg : ∀ k, nrm w (dg (fun x => ya k x - yStar d) (Z p)) +
        nrm w (dg (fun x => yb k x - yStar d) (Z p)) ≤ 2 * √(d : ℝ) * b := fun k => by
      have := nrm_dg_off_le hw p P.Y1 hY1 k (Z p)
      have := nrm_dg_off_le hw p P.Y2 hY2 k (Z p)
      simp only [ya, yb, chA, chB]; linarith
    have herr := sum_err_le_chordD hw Λ P p s (Z p)
    calc ∑ k, Ek Λ s ya yb (Z p) k
        = ∑ k, (nrm w (dg (fun x => ya k x - yStar d) (Z p)) +
            nrm w (dg (fun x => yb k x - yStar d) (Z p))) +
          ∑ k, (nrm w (Λ.err s (P.Y1 (p ++ [k])) (Z p)) +
            nrm w (Λ.err s (P.Y2 (p ++ [k])) (Z p))) := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_
          simp only [Ek, ya, yb, chA, chB]; ring
      _ ≤ (∑ k : Fin d, 2 * √(d : ℝ) * b) + c :=
          add_le_add (sum_le_sum fun k _ => hdg k) herr
      _ = 2 * d * √(d : ℝ) * b + c := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hKH : 0 ≤ KH := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hT.bound _ (qst_mem hd hT.r_pos.le))
    have := K0_nonneg (half_pos hT.r_pos).le (lo_le_hi2 (d := d))
    have := hT.r_pos
    simp only [KH, KHc]; positivity
  have hKC : 0 ≤ KC := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hT.bound _ (qst_mem hd hT.r_pos.le))
    have := K0_nonneg (half_pos hT.r_pos).le (lo_le_hi2 (d := d))
    have := hT.r_pos
    simp only [KC, KCc]; positivity
  have hb0 : 0 ≤ b := nrm_nonneg _
  have hc0 : 0 ≤ c := apply_nonneg _ _
  have ha0 : 0 ≤ a := sum_nonneg fun i _ => nrm_nonneg _
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hnorm : nrm w (Λ.L s (fun x => κC (ptX ya yb x)) u) ≤
      KC * a + 4 * d * √(d : ℝ) * KH * b + 2 * KH * c := by
    rw [hfac', nrm_smul, hσ, one_mul]
    refine (nrm_add_le hw _ _).trans ?_
    have h1' : nrm w (∑ i, Λ.L s (fun x => Cc κC i (ptX ya yb x)) (Z (p ++ [i]) - Z p)) ≤
        KC * a := by
      refine (nrm_sum_le hw _ _).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun i _ => hC i _
    have h2' : nrm w (Λ.L s (fun x => ∑ i, Cc κC i (ptX ya yb x)) (Z p)) ≤
        4 * d * √(d : ℝ) * KH * b + 2 * KH * c := by
      refine hSb.trans ?_
      have := mul_le_mul_of_nonneg_left hEk (by positivity : 0 ≤ KH * 2)
      nlinarith
    linarith
  -- squares
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ha2 : a ^ 2 ≤ d * ∑ i, nsq w (Z (p ++ [i]) - Z p) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
      (f := fun i => nrm w (Z (p ++ [i]) - Z p))
    simpa [nrm_sq hw] using this
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt hd0.le
  have hSp : SpN w (chordR hw Λ s P) Z p =
      (∑ i, nsq w (Z (p ++ [i]) - Z p)) / d + b ^ 2 + c ^ 2 := by
    simp only [SpN, Sp, eSq, chordR, chordRow, b, c, nrm_sq hw]
  have hnorm' : nrm w (Λ.L s (fun x => κC (pr2 (P.ch1 p x) (P.ch2 p x))) u) ≤
      KC * a + 4 * d * √(d : ℝ) * KH * b + 2 * KH * c := hnorm
  have hfin := nsq_le_of_nrm_le hw hnorm'
  rw [hSp]
  set e1 := (∑ i, nsq w (Z (p ++ [i]) - Z p)) / d
  have he1 : ∑ i, nsq w (Z (p ++ [i]) - Z p) = d * e1 := by
    simp only [e1]; field_simp
  rw [he1] at ha2
  have he0 : 0 ≤ e1 := div_nonneg (sum_nonneg fun i _ => nsq_nonneg hw _) hd0.le
  -- (x + y + z)² ≤ 3(x² + y² + z²)
  have h3 : (KC * a + 4 * d * √(d : ℝ) * KH * b + 2 * KH * c) ^ 2 ≤
      3 * ((KC * a) ^ 2 + (4 * d * √(d : ℝ) * KH * b) ^ 2 + (2 * KH * c) ^ 2) := by
    nlinarith [sq_nonneg (KC * a - 4 * d * √(d : ℝ) * KH * b),
      sq_nonneg (KC * a - 2 * KH * c), sq_nonneg (4 * d * √(d : ℝ) * KH * b - 2 * KH * c)]
  have h4 : (KC * a) ^ 2 ≤ KC ^ 2 * (d : ℝ) ^ 2 * e1 := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left ha2 (sq_nonneg KC)
    nlinarith
  have h5 : (4 * d * √(d : ℝ) * KH * b) ^ 2 = 16 * (d : ℝ) ^ 3 * KH ^ 2 * b ^ 2 := by
    have : (4 * d * √(d : ℝ) * KH * b) ^ 2 = 16 * (d : ℝ) ^ 2 * (√(d : ℝ)) ^ 2 * KH ^ 2 * b ^ 2 := by
      ring
    rw [this, hsq]; ring
  have h6 : (2 * KH * c) ^ 2 = 4 * KH ^ 2 * c ^ 2 := by ring
  unfold CTr
  simp only [KC, KH] at h3 h4 h5 h6 ⊢
  have hb2 := sq_nonneg b
  have hc2 := sq_nonneg c
  have hKC2 := sq_nonneg (KCc d r M)
  have hKH2 := sq_nonneg (KHc d r M)
  nlinarith [mul_nonneg (mul_nonneg hKC2 (sq_nonneg (d : ℝ))) (add_nonneg hb2 hc2),
    mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * (d : ℝ) ^ 3) hKH2) (add_nonneg he0 hc2),
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hKH2) (add_nonneg he0 hb2)]

/-- **S8.10 (eq:transverse)** in Setting C: `E_q Σ_{q ≤ p < σ} ‖κ(ỹ,ỹ')u‖² ≤ C_T C'_ch E_q ‖Z_σ‖²`. -/
theorem transverse (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ)
    (s : Bool) {P : CmpData d ι} (H : CmpHyp P) {β γJ Cp γ : ℝ} (hβ0 : 0 ≤ β)
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hJ : TrialSub Λ P.J γJ)
    (hAO : ∀ p, P.stop p = false → PertHyp w Cp γ (chordR hw Λ s P p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    {κC : (Fin (d + d) → ℂ) → ℂ} {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {r M : ℝ}
    (hT : TransHyp κC κR r M) (hβr : β ≤ r / 8) (u : ι → ℂ) (v : Word d) :
    tS P.stop (fun p => nsq w (Λ.L s (fun x => κC (pr2 (P.ch1 p x) (P.ch2 p x))) u)) v n ≤
      CTr d r M * CprCh d Cp * tE P.stop (fun y => nsq w (Zc Λ s P u y)) v n := by
  have hrow := fun p => transverse_row hd hw hFC s H hβ0 h1 h2 hT hβr u p
  have hT1 := chord_transport hd hw Λ s H h1 h2 hJ hAO hγ0 hγ n hsmall u v
  have hZ := nsq_nonneg hw (Zc Λ s P u v)
  calc tS P.stop (fun p => nsq w (Λ.L s (fun x => κC (pr2 (P.ch1 p x) (P.ch2 p x))) u)) v n
      ≤ tS P.stop (fun p => CTr d r M * SpN w (chordR hw Λ s P) (Zc Λ s P u) p) v n :=
        tS_mono _ fun x _ _ => hrow _
    _ = CTr d r M * tS P.stop (SpN w (chordR hw Λ s P) (Zc Λ s P u)) v n := tS_mul_left _ _ _ _ _
    _ ≤ CTr d r M * (CprCh d Cp * tE P.stop (fun y => nsq w (Zc Λ s P u y)) v n) :=
        mul_le_mul_of_nonneg_left (by linarith) (CTr_nonneg d r M)
    _ = _ := by ring

/-- (eq:transverse) with the terminal values bounded: `≤ C_T C'_ch (2+2β)² ‖u‖² P(nonzero stop)`. -/
theorem transverse_nz (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ)
    (s : Bool) {P : CmpData d ι} (H : CmpHyp P) {β γJ Cp γ : ℝ} (hβ0 : 0 ≤ β)
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hJ : TrialSub Λ P.J γJ)
    (hAO : ∀ p, P.stop p = false → PertHyp w Cp γ (chordR hw Λ s P p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    {κC : (Fin (d + d) → ℂ) → ℂ} {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {r M : ℝ}
    (hT : TransHyp κC κR r M) (hβr : β ≤ r / 8) (u : ι → ℂ) (v : Word d) :
    tS P.stop (fun p => nsq w (Λ.L s (fun x => κC (pr2 (P.ch1 p x) (P.ch2 p x))) u)) v n ≤
      CTr d r M * CprCh d Cp * (2 + 2 * β) ^ 2 * nsq w u * tE P.stop (nzStop P) v n := by
  have h := transverse hd hw hFC s H hβ0 h1 h2 hJ hAO hγ0 hγ n hsmall hT hβr u v
  have hE : tE P.stop (fun y => nsq w (Zc Λ s P u y)) v n ≤
      tE P.stop (fun y => (2 + 2 * β) ^ 2 * nsq w u * nzStop P y) v n := by
    refine tE_mono _ fun x _ _ => ?_
    unfold nzStop
    split_ifs with hq
    · rw [Zc_eq_zero_of_eq Λ s u hq, nsq_zero, mul_zero]
    · rw [mul_one]; exact Zc_nsq_le hw Λ s H hβ0 h1 h2 u _
  rw [tE_mul_left] at hE
  have hC : 0 ≤ CTr d r M * CprCh d Cp := by
    refine mul_nonneg (CTr_nonneg d r M) ?_
    unfold CprCh
    have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) Cp)
    positivity
  calc _ ≤ CTr d r M * CprCh d Cp * tE P.stop (fun y => nsq w (Zc Λ s P u y)) v n := h
    _ ≤ CTr d r M * CprCh d Cp * ((2 + 2 * β) ^ 2 * nsq w u * tE P.stop (nzStop P) v n) :=
        mul_le_mul_of_nonneg_left hE hC
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.Sec8
