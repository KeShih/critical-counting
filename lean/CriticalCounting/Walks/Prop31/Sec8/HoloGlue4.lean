import CriticalCounting.Walks.Prop31.Sec8.HoloGlue3
import CriticalCounting.Walks.Prop31.Sec8.SecD

/-!
# Sec8/HoloGlue4: `PertHyp` of the second-factor rows (`hPert2`) from the analytic data

Lane L8 (analytic inputs of §8). Paper (§8, tex 666 and 678–680):

> For the second factor first use the diagonal row `f b_i h_i^{σ_1}/K_i(v)` with
> `B² = B_0² + J + Var h`. … For the second, write the denominator as `K_i(v + w)`, with `w`
> centered, initially zero and replaced by (eq:offset) in the lifted formula. … The analytic
> observation with `l = √Var h` proves (eq:pert).

The second-factor row at `p` (`secRow Λ s Q (QdS P) t (BS P tl) D p`, `Sharing.lean`) has diagonal
`K_i = h_i^σ QdS_i` and errors `A_i = h_i^σ (Λ.Lr s (QS_i) − QdS_i)` where `QS = K^{ch}/K^*`
(`SecD.lean`). In L7's setting with inputs `(y, y', J, ω)`:
original inputs `z = (y_{p·}, y'_{p·}, J_p, 0)` (`zIn`), lifted symbols
`zw = (y_{p·}, y'_{p·}, J_p, wS)` (`zwIn`; `wS = πa(z_ref) − πb` is the offset (eq:offset));
then `κ_i(z) = h_i^σ QdS_i` (`Q2_ofReal`) and `κ_i(zw) = h_i^σ QS_i` (`Q2_ofReal_gen`: since `wS`
is centred, `π b + π wS = π a(z_ref)`). The offset errors are exactly the input errors listed in
`secD` (`secErr_idx`), so (A4) holds with `D = secD`.

**`pertHyp_secRow_holo`**: `IsSimLift Λ s Ψ`, `CmpHyp P`, reference angles in `[0,2]`, a tilt `h`
(`E h = 1`, `0 ≤ h ≤ d`), `σ ∈ (0,1]`, and input closeness (`OpLe w (Λ.err s (chordIn P p x)) γ`,
`OpLe w (Λ.Lr s (wS P Yr p k)) γ`, `γ ≤ rS2 d hd / 4`) give
`PertHyp w (CSec d hd) γ (secRow Λ s Q (QdS P) t (BS P tl) D p)` whenever `Q p = QS P Yr p`,
`t p = h^σ`, `tl p = h`, `D p = secD … P Yr p`. The constant `CSec d hd` is fixed.

## Deviations

None.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC
open CriticalCounting.AngularLoss.Chord CriticalCounting.Walks.Prop31.Glue Transport

variable {d : ℕ}

/-! ### The fixed data of `second_AOIn` -/

/-- Tube width of the second factor. -/
def rS2 (d : ℕ) (hd : 2 ≤ d) : ℝ := Classical.choose (second_AOIn hd)
/-- Bound of the second factor. -/
def MS2 (d : ℕ) (hd : 2 ≤ d) : ℝ := Classical.choose (Classical.choose_spec (second_AOIn hd))

lemma rS2_pos (hd : 2 ≤ d) : 0 < rS2 d hd :=
  (Classical.choose_spec (Classical.choose_spec (second_AOIn hd))).fst

lemma second_spec (hd : 2 ≤ d) : ∀ (h : Fin d → ℝ) (σ : ℝ), slotAvg h = 1 → (∀ i, 0 ≤ h i) →
    (∀ i, h i ≤ d) → 0 < σ → σ ≤ 1 →
    AOIn (lo2 d) (hi2c d) (rS2 d hd)
      (constTD (lo2 d) (hi2c d) (rS2 d hd) (n2 d) (n2_mem hd (by have := rS2_pos hd; positivity)))
      (U2 d) (fun i => k2 d h σ i) (MS2 d hd) (fun i => ((h i ^ σ : ℝ) : ℂ)) (CQ2 d)
      (√(Sec8.var h)) :=
  (Classical.choose_spec (Classical.choose_spec (second_AOIn hd))).snd

/-- The fixed constant of (eq:pert) for the second-factor rows. -/
def CSec (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  aoConst (2 * d + 1 + d) (FC.K0 (lo2 d) (hi2c d) (rS2 d hd / 2))
    (FC.K1 (lo2 d) (hi2c d) (rS2 d hd / 2)) 1 (MS2 d hd) (rS2 d hd) (CQ2 d) (cBch d)

/-! ### Inputs -/

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- Original inputs `(y_{p·}, y'_{p·}, J_p, 0)`. -/
def zIn (P : CmpData d ι) (p : Word d) (l : Fin (2 * d + 1 + d)) : ι → ℝ :=
  Fin.addCases (motive := fun _ => ι → ℝ) (fun l' => chordIn P p (inpCh d l')) (fun _ => 0) l

/-- Lifted symbols `(y_{p·}, y'_{p·}, J_p, wS)`. -/
def zwIn (P : CmpData d ι) (Yr : Word d → ι → ℝ) (p : Word d) (l : Fin (2 * d + 1 + d)) :
    ι → ℝ :=
  Fin.addCases (motive := fun _ => ι → ℝ) (fun l' => chordIn P p (inpCh d l'))
    (fun k => wS P Yr p k) l

/-- The `secErr` index of a chord input. -/
def idxOf : Option (Fin d × Bool) → Option (Fin d × Fin 3)
  | none => none
  | some (i, false) => some (i, 0)
  | some (i, true) => some (i, 1)

/-- The `secErr` index of an input. -/
def secIdx (l : Fin (2 * d + 1 + d)) : Option (Fin d × Fin 3) :=
  Fin.addCases (motive := fun _ => Option (Fin d × Fin 3)) (fun l' => idxOf (inpCh d l'))
    (fun k => some (k, 2)) l

lemma dgL_zero' : dgL (0 : ι → ℝ) = 0 := by ext u a; simp [dg]

/-- The input errors are the `secErr` operators. -/
lemma secErr_idx (Λ : LiftSys ι w) (P : CmpData d ι) (Yr : Word d → ι → ℝ) (p : Word d)
    (τ : Bool) (l : Fin (2 * d + 1 + d)) :
    Λ.Lr τ (zwIn P Yr p l) - dgL (zIn P p l) = secErr Λ P Yr p (τ, secIdx l) := by
  refine Fin.addCases (motive := fun l => Λ.Lr τ (zwIn P Yr p l) - dgL (zIn P p l) =
    secErr Λ P Yr p (τ, secIdx l)) (fun l' => ?_) (fun k => ?_) l
  · simp only [zwIn, zIn, secIdx, Fin.addCases_left]
    rcases h : inpCh d l' with _ | ⟨i, _ | _⟩ <;> rfl
  · simp only [zwIn, zIn, secIdx, Fin.addCases_right, dgL_zero', sub_zero]
    rfl

lemma zIn_castAdd (P : CmpData d ι) (p : Word d) (l' : Fin (2 * d + 1)) :
    zIn P p (Fin.castAdd d l') = chordIn P p (inpCh d l') := by
  simp [zIn]

lemma zIn_natAdd (P : CmpData d ι) (p : Word d) (k : Fin d) :
    zIn P p (Fin.natAdd (2 * d + 1) k) = 0 := by simp [zIn]

lemma zwIn_castAdd (P : CmpData d ι) (Yr : Word d → ι → ℝ) (p : Word d) (l' : Fin (2 * d + 1)) :
    zwIn P Yr p (Fin.castAdd d l') = chordIn P p (inpCh d l') := by
  simp [zwIn]

lemma zwIn_natAdd (P : CmpData d ι) (Yr : Word d → ι → ℝ) (p : Word d) (k : Fin d) :
    zwIn P Yr p (Fin.natAdd (2 * d + 1) k) = wS P Yr p k := by simp [zwIn]

lemma chordIn_mem (P : CmpData d ι) (H : CmpHyp P) (p : Word d) (l : Fin (2 * d + 1)) (a : ι) :
    chordIn P p (inpCh d l) a ∈ Icc (loCh d l) (hiCh d l) := by
  rcases idx_cases l with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [chordIn_inpCh_iy]; simpa [loCh, hiCh, iy_lt k] using H.box1 _ a
  · rw [chordIn_inpCh_iy']; simpa [loCh, hiCh, iy'_lt k] using H.box2 _ a
  · rw [chordIn_inpCh_iJ]
    simp only [loCh, hiCh, if_neg iJ_not_lt]
    rcases H.J01 p a with h | h <;> rw [h] <;> norm_num

lemma a2_castAdd (l : Fin (2 * d + 1)) : a2 d (Fin.castAdd d l) = aCh d l := by
  simp [a2, aCh]

lemma a2_natAdd (k : Fin d) : a2 d (Fin.natAdd (2 * d + 1) k) = 0 := by
  simp only [a2, Fin.coe_natAdd]; rw [if_neg (by omega)]

/-! ### Real values of the second-factor formula at the two input vectors -/

lemma yR_zIn (P : CmpData d ι) (p : Word d) (a : ι) :
    yR (fun l => zIn P p l a) = P.ch1 p a := by
  funext k; simp only [yR, zIn_castAdd, chordIn_inpCh_iy]; rfl

lemma y'R_zIn (P : CmpData d ι) (p : Word d) (a : ι) :
    y'R (fun l => zIn P p l a) = P.ch2 p a := by
  funext k; simp only [y'R, zIn_castAdd, chordIn_inpCh_iy']; rfl

lemma JR_zIn (P : CmpData d ι) (p : Word d) (a : ι) : JR (fun l => zIn P p l a) = P.J p a := by
  simp only [JR, zIn_castAdd, chordIn_inpCh_iJ]

lemma yR_zwIn (P : CmpData d ι) (Yr : Word d → ι → ℝ) (p : Word d) (a : ι) :
    yR (fun l => zwIn P Yr p l a) = P.ch1 p a := by
  funext k; simp only [yR, zwIn_castAdd, chordIn_inpCh_iy]; rfl

lemma y'R_zwIn (P : CmpData d ι) (Yr : Word d → ι → ℝ) (p : Word d) (a : ι) :
    y'R (fun l => zwIn P Yr p l a) = P.ch2 p a := by
  funext k; simp only [y'R, zwIn_castAdd, chordIn_inpCh_iy']; rfl

lemma JR_zwIn (P : CmpData d ι) (Yr : Word d → ι → ℝ) (p : Word d) (a : ι) :
    JR (fun l => zwIn P Yr p l a) = P.J p a := by
  simp only [JR, zwIn_castAdd, chordIn_inpCh_iJ]

lemma ωR_zwIn (P : CmpData d ι) (Yr : Word d → ι → ℝ) (p : Word d) (a : ι) :
    ωR (fun l => zwIn P Yr p l a) = fun k => wS P Yr p k a := by
  funext k; simp only [ωR, zwIn_natAdd]

/-- `κ_i` at the original inputs is the diagonal row `QdS`. -/
lemma Q2_zIn (hd : 2 ≤ d) (P : CmpData d ι) (H : CmpHyp P) (p : Word d) (a : ι) (i : Fin d) :
    Q2 d i (ofRealV fun l => zIn P p l a) = (QdS P p i a : ℂ) := by
  rw [Q2_ofReal hd (fun k => by simp only [zIn_natAdd, Pi.zero_apply])
    (by rw [yR_zIn]; exact H.ch1_box p a) (by rw [y'R_zIn]; exact H.ch2_box p a),
    yR_zIn, y'R_zIn, JR_zIn]
  rfl

/-- `κ_i` at the lifted symbols is the lifted row symbol `QS = K^{ch}/K^*`. -/
lemma Q2_zwIn (hd : 2 ≤ d) (P : CmpData d ι) {Yr : Word d → ι → ℝ}
    (hYr : ∀ y a, Yr y a ∈ Icc (0 : ℝ) 2) (p : Word d) (a : ι) (i : Fin d) :
    Q2 d i (ofRealV fun l => zwIn P Yr p l a) = (QS P Yr p i a : ℂ) := by
  have hbox : Box (refCh Yr p a) := fun j => hYr _ a
  have hmean : slotAvg (fun k => wS P Yr p k a) = 0 := by
    have e : (fun k => wS P Yr p k a) = fun k =>
        Sec8.center (slope (refCh Yr p a)) k -
          Sec8.center (RealPair.secant (P.ch1 p a) (P.ch2 p a)) k := rfl
    rw [e, slotAvg_sub, slotAvg_center hd, slotAvg_center hd, sub_zero]
  have hsum : Sec8.center (RealPair.secant (P.ch1 p a) (P.ch2 p a)) +
      Sec8.center (fun k => wS P Yr p k a) = Sec8.center (slope (refCh Yr p a)) := by
    rw [center_of_mean_zero hmean]
    funext k; simp only [Pi.add_apply, wS]; ring
  have hrad : 0 ≤ rad d (Sec8.center (RealPair.secant (yR fun l => zwIn P Yr p l a)
      (y'R fun l => zwIn P Yr p l a)) + Sec8.center (ωR fun l => zwIn P Yr p l a)) := by
    rw [yR_zwIn, y'R_zwIn, ωR_zwIn, hsum]
    exact (r0_pos hd).le.trans (rad_center_slope_ge hd hbox)
  rw [Q2_ofReal_gen hrad, yR_zwIn, y'R_zwIn, ωR_zwIn, JR_zwIn, hsum]
  rfl

lemma mulL_const_mul (c : ℂ) (g : ι → ℂ) : mulL (fun a => c * g a) = c • mulL g := by
  ext u a; simp [mulL_apply, mul_assoc]

/-! ### `PertHyp` of the second-factor rows -/

variable [DecidableEq ι]

/-- Constants do not change the (generalised) lift error. -/
lemma offset_err (Λ : LiftSys ι w) (τ : Bool) (f g : ι → ℝ) (c : ℝ) :
    Λ.L τ (fun a => (f a : ℂ) - (c : ℂ)) - mulL (fun a => (g a : ℂ) - (c : ℂ)) =
      Λ.Lr τ f - dgL g := by
  have e1 : (fun a => (f a : ℂ) - (c : ℂ)) = cx f - fun _ => (c : ℂ) := rfl
  rw [e1, Λ.map_sub, Λ.map_const, dgL_eq_mulL]
  ext u a
  simp [mulL_apply, cx, LiftSys.Lr, sub_mul]

/-- **L8's `hPert2` at one row, from the formalized analytic data.** -/
theorem pertHyp_secRow_holo (hd : 2 ≤ d) (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ s Ψ)
    (P : CmpData d ι) (H : CmpHyp P) {Yr : Word d → ι → ℝ} (hYr : ∀ y a, Yr y a ∈ Icc (0 : ℝ) 2)
    (p : Word d) {h : Fin d → ℝ} (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i) (hD : ∀ i, h i ≤ d)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (Q : Word d → Fin d → ι → ℝ) (hQ : Q p = QS P Yr p)
    (t : Word d → Fin d → ℝ) (ht : t p = fun i => h i ^ σ)
    (tl : Word d → Fin d → ℝ) (htl : tl p = h)
    (D : Word d → Seminorm ℂ (ι → ℂ)) (hDp : D p = secD (fun a => (hw a).le) Λ P Yr p)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ rS2 d hd / 4)
    (hin : ∀ x, OpLe w (Λ.err s (chordIn P p x)) γ)
    (hω : ∀ k, OpLe w (Λ.Lr s (wS P Yr p k)) γ) :
    PertHyp w (CSec d hd) γ (secRow Λ s Q (QdS P) t (BS P tl) D p) := by
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw a).le
  have hd0 : 0 < d := by omega
  have hA := second_spec hd h σ hm h0 hD hσ0 hσ1
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Sec8.d_pos hd)
  set z := zIn P p
  set zw := zwIn P Yr p
  have hsymz : ∀ i, symOf z (k2 d h σ i) = fun a => ((h i ^ σ : ℝ) : ℂ) * cx (QdS P p i) a := by
    intro i; funext a
    show ((h i ^ σ : ℝ) : ℂ) * Q2 d i (ofRealV fun l => z l a) = _
    rw [Q2_zIn hd P H p a i]; rfl
  have hsymzw : ∀ i, symOf zw (k2 d h σ i) =
      fun a => ((h i ^ σ : ℝ) : ℂ) * cx (QS P Yr p i) a := by
    intro i; funext a
    show ((h i ^ σ : ℝ) : ℂ) * Q2 d i (ofRealV fun l => zw l a) = _
    rw [Q2_zwIn hd P hYr p a i]; rfl
  have hstar : ∀ (c : ℝ) (q : ι → ℝ), star (fun a => (c : ℂ) * cx q a) =
      fun a => (c : ℂ) * cx q a := by
    intro c q; funext a; simp [cx, Complex.conj_ofReal]
  have hξ : ∀ (zz : Fin (2 * d + 1 + d) → ι → ℝ) l,
      symOf zz ((constTD (lo2 d) (hi2c d) (rS2 d hd) (n2 d)
        (n2_mem hd (by have := rS2_pos hd; positivity))).ξ l) =
        fun a => (zz l a : ℂ) - (a2 d l : ℂ) := by
    intro zz l; funext a; rfl
  have hstarξ : ∀ (zz : Fin (2 * d + 1 + d) → ι → ℝ) l,
      star (fun a => (zz l a : ℂ) - (a2 d l : ℂ)) = fun a => (zz l a : ℂ) - (a2 d l : ℂ) := by
    intro zz l; funext a; simp [Complex.conj_ofReal]
  refine pertHyp_of_ao_gen hw hΨ hd0 (lo2 d) (hi2c d) (rS2_pos hd) hγ0 hγ (lo2_le_hi2c d) z zw
    (fun l a => ?_) (fun l => ?_) _ hA.hU hA.hRU (fun i => k2 d h σ i) hA.hκ hA.hM _ hA.h0
    zero_le_one hA.hV hA.hC hA.hl hA.hH1 _ (fun i => ?_) (fun i => ?_) (inv_pos.mpr hsd)
    (fun a l => ?_) (fun a => ?_) (fun l u => ?_)
  · -- inputs in the box
    refine Fin.addCases (motive := fun l => z l a ∈ Icc (lo2 d l) (hi2c d l))
      (fun l' => ?_) (fun k => ?_) l
    · show zIn P p (Fin.castAdd d l') a ∈ _
      rw [zIn_castAdd, hi2c_castAdd]
      exact chordIn_mem P H p l' a
    · show zIn P p (Fin.natAdd (2 * d + 1) k) a ∈ _
      rw [zIn_natAdd]
      simp only [lo2, hi2c, Fin.coe_natAdd, Pi.zero_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact ⟨le_rfl, le_rfl⟩
  · -- input closeness
    refine Fin.addCases (motive := fun l => OpLe w (Λ.Lr s (zw l) - dgL (z l)) γ)
      (fun l' => ?_) (fun k => ?_) l
    · show OpLe w (Λ.Lr s (zwIn P Yr p (Fin.castAdd d l')) - dgL (zIn P p (Fin.castAdd d l'))) γ
      rw [zwIn_castAdd, zIn_castAdd]; exact hin _
    · show OpLe w (Λ.Lr s (zwIn P Yr p (Fin.natAdd (2 * d + 1) k)) -
        dgL (zIn P p (Fin.natAdd (2 * d + 1) k))) γ
      rw [zwIn_natAdd, zIn_natAdd, dgL_zero', sub_zero]; exact hω k
  · -- `A_i`
    show ((t p i : ℝ) : ℂ) • (Λ.Lr s (Q p i) - dgL (QdS P p i)) =
      Λ.L s (symOf zw (k2 d h σ i)) - mulL (symOf z (k2 d h σ i))
    rw [hsymzw, hsymz, Λ.map_smul_const, mulL_const_mul, ← dgL_eq_mulL, ht, hQ, smul_sub]
    rfl
  · show ((t p i : ℝ) : ℂ) • (Λ.Lr (!s) (Q p i) - dgL (QdS P p i)) =
      Λ.L (!s) (star (symOf zw (k2 d h σ i))) - mulL (star (symOf z (k2 d h σ i)))
    rw [hsymzw, hsymz, hstar, hstar, Λ.map_smul_const, mulL_const_mul, ← dgL_eq_mulL, ht, hQ,
      smul_sub]
    rfl
  · -- `c_B |ξ_l| ≤ B`
    rw [hξ]
    show (√(d : ℝ))⁻¹ * ‖(z l a : ℂ) - (a2 d l : ℂ)‖ ≤ BS P tl p a
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, BS, htl]
    have hX : 0 ≤ B0sq (P.ch1 p a) (P.ch2 p a) + P.J p a :=
      add_nonneg (B0sq_nonneg _ _) (H.J_nonneg p a)
    have hsq : (z l a - a2 d l) ^ 2 ≤
        d * (B0sq (P.ch1 p a) (P.ch2 p a) + P.J p a + Sec8.var h) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Sec8.var_nonneg h)) (Nat.cast_nonneg _))
      refine Fin.addCases (motive := fun l => (z l a - a2 d l) ^ 2 ≤
        d * (B0sq (P.ch1 p a) (P.ch2 p a) + P.J p a)) (fun l' => ?_) (fun k => ?_) l
      · show (zIn P p (Fin.castAdd d l') a - a2 d (Fin.castAdd d l')) ^ 2 ≤ _
        rw [zIn_castAdd, a2_castAdd]
        exact sq_offset_le hd P H p a l'
      · show (zIn P p (Fin.natAdd (2 * d + 1) k) a - a2 d (Fin.natAdd (2 * d + 1) k)) ^ 2 ≤ _
        rw [zIn_natAdd, a2_natAdd, Pi.zero_apply, sub_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (Nat.cast_nonneg _) hX
    rw [inv_mul_le_iff₀ hsd, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  · -- `c_B l ≤ B`
    show (√(d : ℝ))⁻¹ * √(Sec8.var h) ≤ BS P tl p a
    rw [BS, htl]
    have h1 : (√(d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by
        have := Sec8.two_le_d hd; linarith))
    calc (√(d : ℝ))⁻¹ * √(Sec8.var h) ≤ 1 * √(Sec8.var h) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ ≤ _ := by
          rw [one_mul]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left
            (add_nonneg (B0sq_nonneg _ _) (H.J_nonneg p a)))
  · -- (A4): offset errors are `secErr` operators
    rw [hξ, hξ, hstarξ, hstarξ, offset_err, offset_err, secErr_idx, secErr_idx]
    show nrm w (secErr Λ P Yr p (s, secIdx l) u) ≤ D p u ∧
      nrm w (secErr Λ P Yr p (!s, secIdx l) u) ≤ D p u
    rw [hDp]
    exact ⟨nrm_le_sumSN hw0 (secErr Λ P Yr p) (Finset.mem_univ _) u,
      nrm_le_sumSN hw0 (secErr Λ P Yr p) (Finset.mem_univ _) u⟩

end CriticalCounting.Walks.Prop31.Sec8.Holo
