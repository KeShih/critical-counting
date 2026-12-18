import CriticalCounting.Walks.Prop31.Sec8.HoloFirst

/-!
# Sec8/HoloSecond: analytic inputs for the second-factor rows (B3 S8.14(g), S8.21 (pert), m4)

Lane L8 (analytic inputs of §8). Paper (§8, "Two factors", tex 666 and 678–680):

> For the second factor first use the diagonal row `f b_i h_i^{σ_1}/K_i(v)` with
> `B² = B_0² + J + Var h`. … For the second, write the denominator as `K_i(v + w)`, with `w`
> centered, initially zero and replaced by (eq:offset) in the lifted formula. All input operators
> of one sign commute. At `h = 𝟏` the slot averages have zero first derivatives in the offsets at
> neutrality, including `w` since it is centered. For arbitrary `h` these derivatives are
> `O(√Var h)` by boundedness and smoothness near `𝟏`.

Review R-B3 m4: the formula is `K_i(π b + π ω)` with **free** inputs `ω` (original value `0`); then
`∂(b_i/K_i(πb+πω))` at neutrality is `∂b̄ − ∂(πω)_i`, whose slot mean is `∂ b̄ = 0` (S8.7(B)).

Inputs: `N = 2d + 1 + d` complex variables `ζ = (y, y', J, ω)` (`Fin.castAdd d` embeds the chord
inputs, `Fin.natAdd (2d+1)` the `ω`'s); real box `[0,2]^{2d} × [0,1] × {0}^d` (`lo2`, `hi2c`).

* `Q2 d i ζ = (1 − J²) b_i(y,y') / K_i(π b(y,y') + π ω)`, `k2 d h σ i = h_i^σ Q2 d i`;
* `U2 d` (open), `analyticOnNhd_Q2`; `k2_ofReal`: at real points with `y, y' ∈ Box`, `ω = 0` it
  is `h_i^σ (1 − J²) b_i / Kf d (center b) i` (`Second.lean`, `QdS`);
* `Q2_n2`: base value `1` at the neutral point `n2 = (y_*𝟏, y_*𝟏, 0, 0)`;
* `sum_fderiv_Q2` (S8.21 (B) at `h = 𝟏`): `Σ_i DQ_i(n2) = 0` (via `sum_fderiv_kch`, S8.7(B), and
  `Σ_i (π ·)_i = 0`);
* **`second_AOIn`**: `∃ r M C`, for every tilt `h` and `σ ∈ (0,1]`,
  `AOIn lo2 hi2c r (constTD … n2) (U2 d) (k2 d h σ) M (h^σ) C (√Var h)`.

## Deviations

* `σ ∈ (0, 1]` (the paper uses `σ_1 = 1/2 − 2/P_1`).
* `C = Σ_i ‖DQ_i(n2)‖` (a fixed number); `r`, `M` from compactness.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC
open CriticalCounting.AngularLoss.Chord

variable {d : ℕ}

/-- The chord inputs `(y, y', J)` of `ζ`. -/
def Pc (ζ : Fin (2 * d + 1 + d) → ℂ) : Fin (2 * d + 1) → ℂ := fun l => ζ (Fin.castAdd d l)
/-- The free centred-offset inputs `ω` of `ζ`. -/
def ωOf (ζ : Fin (2 * d + 1 + d) → ℂ) : Fin d → ℂ := fun k => ζ (Fin.natAdd (2 * d + 1) k)

/-- `Pc` as a continuous linear map. -/
def PcL (d : ℕ) : (Fin (2 * d + 1 + d) → ℂ) →L[ℂ] (Fin (2 * d + 1) → ℂ) :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (Fin.castAdd d l)

lemma PcL_apply (ζ : Fin (2 * d + 1 + d) → ℂ) : PcL d ζ = Pc ζ := by
  funext l; simp [PcL, Pc]

/-- The complex chord slopes as a vector. -/
def bvec (d : ℕ) (ζ : Fin (2 * d + 1) → ℂ) : Fin d → ℂ := fun k => bC d (yOf ζ) (y'Of ζ) k

/-- `π b(y, y') + π ω`. -/
def W2 (d : ℕ) (ζ : Fin (2 * d + 1 + d) → ℂ) : Fin d → ℂ :=
  centerC (bvec d (Pc ζ)) + centerC (ωOf ζ)

/-- The second-factor ratio `Q_i = (1 − J²) b_i / K_i(π b + π ω)`. -/
def Q2 (d : ℕ) (i : Fin d) (ζ : Fin (2 * d + 1 + d) → ℂ) : ℂ :=
  kch d i (Pc ζ) / KC d (W2 d ζ) i

/-- **The tilted second-factor row** `h_i^σ Q_i`. -/
def k2 (d : ℕ) (h : Fin d → ℝ) (σ : ℝ) (i : Fin d) (ζ : Fin (2 * d + 1 + d) → ℂ) : ℂ :=
  ((h i ^ σ : ℝ) : ℂ) * Q2 d i ζ

/-- Box: lower ends. -/
def lo2 (d : ℕ) : Fin (2 * d + 1 + d) → ℝ := fun _ => 0
/-- Box: upper ends (`2` for angles, `1` for `J`, `0` for `ω`). -/
def hi2c (d : ℕ) : Fin (2 * d + 1 + d) → ℝ :=
  fun l => if (l : ℕ) < 2 * d then 2 else if (l : ℕ) < 2 * d + 1 then 1 else 0
/-- The real neutral point. -/
def a2 (d : ℕ) : Fin (2 * d + 1 + d) → ℝ := fun l => if (l : ℕ) < 2 * d then yStar d else 0
/-- The neutral point `(y_*𝟏, y_*𝟏, 0, 0)`. -/
def n2 (d : ℕ) : Fin (2 * d + 1 + d) → ℂ := ofRealV (a2 d)

/-- The open domain. -/
def U2 (d : ℕ) : Set (Fin (2 * d + 1 + d) → ℂ) :=
  {ζ | Pc ζ ∈ UCh d ∧ radC d (W2 d ζ) ∈ slitPlane ∧ ∀ i, KC d (W2 d ζ) i ≠ 0}

/-! ### Differentiability -/

lemma differentiable_centerC : Differentiable ℂ (centerC (d := d)) := by
  rw [differentiable_pi]; intro i; unfold centerC meanC; fun_prop

lemma differentiableOn_bCy (k : Fin d) :
    DifferentiableOn ℂ (fun ζ => bC d (yOf ζ) (y'Of ζ) k) (UCh d) := by
  have hb' : DifferentiableOn ℂ ((fun p : PP d => bC d p.1 p.2 k) ∘ PyL d) (UCh d) :=
    (differentiableOn_bC d k).comp (PyL d).differentiableOn fun ζ hζ => hζ
  have e : (fun ζ => bC d (yOf ζ) (y'Of ζ) k) = (fun p : PP d => bC d p.1 p.2 k) ∘ PyL d := by
    funext ζ; simp only [Function.comp, PyL_apply]
  rw [e]; exact hb'

lemma differentiableAt_bvec {ζ : Fin (2 * d + 1) → ℂ} (hζ : ζ ∈ UCh d) :
    DifferentiableAt ℂ (bvec d) ζ :=
  differentiableAt_pi.mpr fun k =>
    (differentiableOn_bCy k).differentiableAt ((isOpen_UCh d).mem_nhds hζ)

lemma differentiableAt_Pc (ζ : Fin (2 * d + 1 + d) → ℂ) : DifferentiableAt ℂ Pc ζ := by
  have : (Pc : (Fin (2 * d + 1 + d) → ℂ) → _) = PcL d := by funext ζ; exact (PcL_apply ζ).symm
  rw [this]; exact (PcL d).differentiableAt

lemma differentiableAt_W2 {ζ : Fin (2 * d + 1 + d) → ℂ} (hζ : Pc ζ ∈ UCh d) :
    DifferentiableAt ℂ (W2 d) ζ := by
  have h1 : DifferentiableAt ℂ (fun ζ => centerC (bvec d (Pc ζ))) ζ :=
    differentiable_centerC.differentiableAt.comp ζ
      ((differentiableAt_bvec hζ).comp ζ (differentiableAt_Pc ζ))
  have h2 : DifferentiableAt ℂ (fun ζ : Fin (2 * d + 1 + d) → ℂ => centerC (ωOf ζ)) ζ := by
    refine differentiable_centerC.differentiableAt.comp ζ ?_
    rw [differentiableAt_pi]; intro k; unfold ωOf; fun_prop
  exact h1.add h2

lemma differentiableAt_kchPc {ζ : Fin (2 * d + 1 + d) → ℂ} (hζ : Pc ζ ∈ UCh d) (i : Fin d) :
    DifferentiableAt ℂ (fun ζ => kch d i (Pc ζ)) ζ :=
  ((differentiableOn_kch i).differentiableAt ((isOpen_UCh d).mem_nhds hζ)).comp ζ
    (differentiableAt_Pc ζ)

lemma differentiableAt_Q2 {ζ : Fin (2 * d + 1 + d) → ℂ} (hζ : ζ ∈ U2 d) (i : Fin d) :
    DifferentiableAt ℂ (Q2 d i) ζ := by
  have hK : DifferentiableAt ℂ (fun ζ => KC d (W2 d ζ) i) ζ :=
    DifferentiableAt.comp (g := fun v => KC d v i) (f := W2 d) ζ (differentiableAt_KC hζ.2.1 i)
      (differentiableAt_W2 hζ.1)
  have e : Q2 d i = fun ζ => kch d i (Pc ζ) * (KC d (W2 d ζ) i)⁻¹ := by
    funext ζ; rw [Q2, div_eq_mul_inv]
  rw [e]
  exact (differentiableAt_kchPc hζ.1 i).mul (hK.inv (hζ.2.2 i))

lemma isOpen_U2 (d : ℕ) : IsOpen (U2 d) := by
  have hV1 : IsOpen {ζ : Fin (2 * d + 1 + d) → ℂ | Pc ζ ∈ UCh d} := by
    have : {ζ : Fin (2 * d + 1 + d) → ℂ | Pc ζ ∈ UCh d} = PcL d ⁻¹' UCh d := by
      ext ζ; simp [PcL_apply]
    rw [this]; exact (isOpen_UCh d).preimage (PcL d).continuous
  have hOr : IsOpen {v : Fin d → ℂ | radC d v ∈ slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_radC d)
  have hG : ∀ i : Fin d, IsOpen ({v : Fin d → ℂ | radC d v ∈ slitPlane} ∩
      (fun v => KC d v i) ⁻¹' {0}ᶜ) := fun i =>
    ContinuousOn.isOpen_inter_preimage (fun v hv => (differentiableAt_KC hv i).continuousAt
      |>.continuousWithinAt) hOr isOpen_compl_singleton
  set G : Set (Fin d → ℂ) := {v | radC d v ∈ slitPlane} ∩
    ⋂ i, ({v : Fin d → ℂ | radC d v ∈ slitPlane} ∩ (fun v => KC d v i) ⁻¹' {0}ᶜ)
  have hGo : IsOpen G := hOr.inter (isOpen_iInter_of_finite hG)
  have hWc : ContinuousOn (W2 d) {ζ | Pc ζ ∈ UCh d} := fun ζ hζ =>
    (differentiableAt_W2 hζ).continuousAt.continuousWithinAt
  have e : U2 d = {ζ | Pc ζ ∈ UCh d} ∩ W2 d ⁻¹' G := by
    ext ζ
    simp only [U2, G, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun i => ⟨h2, h3 i⟩⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun i => (h3 i).2⟩
  rw [e]
  exact hWc.isOpen_inter_preimage hV1 hGo

lemma analyticOnNhd_Q2 (i : Fin d) : AnalyticOnNhd ℂ (Q2 d i) (U2 d) :=
  analyticOnNhd_of_differentiableOn (isOpen_U2 d) fun _ hζ =>
    (differentiableAt_Q2 hζ i).differentiableWithinAt

lemma analyticOnNhd_k2 (h : Fin d → ℝ) (σ : ℝ) (i : Fin d) :
    AnalyticOnNhd ℂ (k2 d h σ i) (U2 d) := fun ζ hζ =>
  analyticAt_const.mul (analyticOnNhd_Q2 i ζ hζ)

/-! ### Real points -/

/-- The `y`, `y'`, `J` components of a real input vector. -/
def yR (x : Fin (2 * d + 1 + d) → ℝ) : Fin d → ℝ := fun k => x (Fin.castAdd d (iy k))
def y'R (x : Fin (2 * d + 1 + d) → ℝ) : Fin d → ℝ := fun k => x (Fin.castAdd d (iy' k))
def JR (x : Fin (2 * d + 1 + d) → ℝ) : ℝ := x (Fin.castAdd d (iJ d))

lemma bvec_ofReal (x : Fin (2 * d + 1) → ℝ) :
    bvec d (ofRealV x) = ofRealV (RealPair.secant (fun k => x (iy k)) (fun k => x (iy' k))) := by
  funext k; exact bC_ofReal _ _ k

lemma W2_ofReal {x : Fin (2 * d + 1 + d) → ℝ} (hω : ∀ k, x (Fin.natAdd (2 * d + 1) k) = 0)
    (hd : d ≠ 0) :
    W2 d (ofRealV x) = ofRealV (Sec8.center (RealPair.secant (yR x) (y'R x))) := by
  have e1 : Pc (ofRealV x) = ofRealV (fun l => x (Fin.castAdd d l)) := rfl
  have e2 : ωOf (ofRealV x) = fun _ => (0 : ℂ) := by
    funext k; simp [ωOf, ofRealV, hω k]
  rw [W2, e1, e2, bvec_ofReal, centerC_const hd, add_zero, centerC_ofReal]
  rfl

theorem Q2_ofReal (hd : 2 ≤ d) {x : Fin (2 * d + 1 + d) → ℝ}
    (hω : ∀ k, x (Fin.natAdd (2 * d + 1) k) = 0) (hy : Box (yR x)) (hy' : Box (y'R x))
    (i : Fin d) :
    Q2 d i (ofRealV x) = (((1 - JR x ^ 2) * RealPair.secant (yR x) (y'R x) i /
      Kf d (Sec8.center (RealPair.secant (yR x) (y'R x))) i : ℝ) : ℂ) := by
  have e1 : Pc (ofRealV x) = ofRealV (fun l => x (Fin.castAdd d l)) := rfl
  rw [Q2, W2_ofReal hω (by omega), e1, kch_ofReal,
    KC_ofReal (rad_chord_nonneg hd hy hy')]
  push_cast; rfl

/-- **Real agreement of the second-factor row** (`= h_i^σ · QdS`). -/
theorem k2_ofReal (hd : 2 ≤ d) (h : Fin d → ℝ) (σ : ℝ) {x : Fin (2 * d + 1 + d) → ℝ}
    (hω : ∀ k, x (Fin.natAdd (2 * d + 1) k) = 0) (hy : Box (yR x)) (hy' : Box (y'R x))
    (i : Fin d) :
    k2 d h σ i (ofRealV x) = ((h i ^ σ * ((1 - JR x ^ 2) * RealPair.secant (yR x) (y'R x) i /
      Kf d (Sec8.center (RealPair.secant (yR x) (y'R x))) i) : ℝ) : ℂ) := by
  rw [k2, Q2_ofReal hd hω hy hy']; push_cast; ring

lemma lo2_le_hi2c (d : ℕ) : ∀ l, lo2 d l ≤ hi2c d l := fun l => by
  unfold lo2 hi2c; split_ifs <;> norm_num

lemma hi2c_castAdd (l : Fin (2 * d + 1)) : hi2c d (Fin.castAdd d l) = hiCh d l := by
  simp only [hi2c, hiCh, Fin.coe_castAdd]
  split_ifs with h1 h2 <;> first | rfl | omega

lemma realbox_sub_U2 (hd : 2 ≤ d) : polyRect (lo2 d) (hi2c d) 0 ⊆ U2 d := by
  intro ζ hζ
  rw [eq_ofRealV_of_mem hζ]
  set x : Fin (2 * d + 1 + d) → ℝ := fun l => (ζ l).re
  have hx : ∀ l, x l ∈ Icc (lo2 d l) (hi2c d l) := fun l => by
    obtain ⟨⟨a1, a2⟩, -⟩ := hζ l
    simp only [sub_zero, add_zero] at a1 a2
    exact ⟨a1, a2⟩
  have hω : ∀ k, x (Fin.natAdd (2 * d + 1) k) = 0 := fun k => by
    have := hx (Fin.natAdd (2 * d + 1) k)
    simp only [lo2, hi2c, Fin.coe_natAdd] at this
    rw [if_neg (by omega), if_neg (by omega)] at this
    exact le_antisymm this.2 this.1
  have hbox : ∀ l : Fin (2 * d + 1), (l : ℕ) < 2 * d → x (Fin.castAdd d l) ∈ Icc (0 : ℝ) 2 :=
    fun l hl => by
      have := hx (Fin.castAdd d l)
      simpa [lo2, hi2c, Fin.coe_castAdd, hl] using this
  have hy : Box (yR x) := fun k => hbox (iy k) (iy_lt k)
  have hy' : Box (y'R x) := fun k => hbox (iy' k) (iy'_lt k)
  refine ⟨?_, ?_, fun i => ?_⟩
  · have e1 : Pc (ofRealV x) = ofRealV (fun l => x (Fin.castAdd d l)) := rfl
    rw [e1]
    refine polyRect_sub_UCh d (ofRealV_mem (fun l => ?_) (rCh_pos d).le)
    have := hx (Fin.castAdd d l)
    rwa [hi2c_castAdd] at this
  · rw [W2_ofReal hω (by omega), radC_ofReal]
    exact Complex.ofReal_mem_slitPlane.mpr ((r0_pos hd).trans_le (rad_chord_ge_r0 hd hy hy'))
  · rw [W2_ofReal hω (by omega), KC_ofReal (rad_chord_nonneg hd hy hy'), Ne,
      Complex.ofReal_eq_zero]
    exact ((kappa0_pos hd).trans_le (Kf_chord_bounds hd hy hy' i).1).ne'

/-! ### The neutral point -/

lemma Pc_n2 : Pc (n2 d) = nCh d := by
  funext l
  simp only [Pc, n2, nCh, ofRealV, a2, aCh, Fin.coe_castAdd]

lemma ωOf_n2 : ωOf (n2 d) = 0 := by
  funext k
  simp only [ωOf, n2, ofRealV, a2, Fin.coe_natAdd, Pi.zero_apply]
  rw [if_neg (by omega)]; simp

lemma W2_n2 (hd : 2 ≤ d) : W2 d (n2 d) = 0 := by
  have hd0 : d ≠ 0 := by omega
  have hb : bvec d (nCh d) = fun _ => (1 : ℂ) := by
    funext k
    have e1 : yOf (nCh d) = ofRealV (fun _ => yStar d) := by
      funext k'; simp [yOf, nCh, ofRealV, aCh_iy]
    have e2 : y'Of (nCh d) = ofRealV (fun _ => yStar d) := by
      funext k'; simp [y'Of, nCh, ofRealV, aCh_iy']
    rw [bvec, e1, e2, bC_ofReal, secant_neutral hd]; simp
  rw [W2, Pc_n2, hb, ωOf_n2, centerC_const hd0, show (0 : Fin d → ℂ) = fun _ => 0 from rfl,
    centerC_const hd0, add_zero]

lemma Q2_n2 (hd : 2 ≤ d) (i : Fin d) : Q2 d i (n2 d) = 1 := by
  rw [Q2, Pc_n2, kch_nCh hd, W2_n2 hd, KC_zero, div_one]

lemma a2_mem (hd : 2 ≤ d) : ∀ l, a2 d l ∈ Icc (lo2 d l) (hi2c d l) := fun l => by
  unfold a2 lo2 hi2c
  split_ifs
  · exact yStar_mem hd
  · norm_num
  · norm_num

lemma n2_mem (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r) : n2 d ∈ polyRect (lo2 d) (hi2c d) r :=
  ofRealV_mem (a2_mem hd) hr

lemma n2_mem_U2 (hd : 2 ≤ d) : n2 d ∈ U2 d := realbox_sub_U2 hd (n2_mem hd le_rfl)

/-! ### S8.21 (B): the derivative of the mean ratio vanishes at neutrality -/

theorem sum_fderiv_Q2 (hd : 2 ≤ d) : ∑ i, fderiv ℂ (Q2 d i) (n2 d) = 0 := by
  have hd0 : d ≠ 0 := by omega
  have hU := n2_mem_U2 hd
  set W' := fderiv ℂ (W2 d) (n2 d)
  have hW : HasFDerivAt (W2 d) W' (n2 d) := (differentiableAt_W2 hU.1).hasFDerivAt
  have hPc : HasFDerivAt (Pc (d := d)) (PcL d) (n2 d) := by
    have : (Pc : (Fin (2 * d + 1 + d) → ℂ) → _) = PcL d := by funext ζ; exact (PcL_apply ζ).symm
    rw [this]; exact (PcL d).hasFDerivAt
  have hQ : ∀ i, HasFDerivAt (Q2 d i) ((fderiv ℂ (kch d i) (nCh d)).comp (PcL d) -
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).comp W') (n2 d) := by
    intro i
    have hk : HasFDerivAt (fun ζ => kch d i (Pc ζ)) ((fderiv ℂ (kch d i) (nCh d)).comp (PcL d))
        (n2 d) := by
      have h1 : HasFDerivAt (kch d i) (fderiv ℂ (kch d i) (nCh d)) (Pc (n2 d)) := by
        rw [Pc_n2]; exact (differentiableAt_kch hd i).hasFDerivAt
      exact HasFDerivAt.comp (g := kch d i) (f := Pc) (n2 d) h1 hPc
    have hKC : HasFDerivAt (fun v => KC d v i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i) (W2 d (n2 d)) := by
      rw [W2_n2 hd]; exact hasFDerivAt_KC_zero i
    have hKW : HasFDerivAt (fun ζ => KC d (W2 d ζ) i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).comp W') (n2 d) :=
      HasFDerivAt.comp (g := fun v => KC d v i) (f := W2 d) (n2 d) hKC hW
    have hK1 : KC d (W2 d (n2 d)) i = 1 := by rw [W2_n2 hd, KC_zero]
    have hinv := (hasDerivAt_inv (by rw [hK1]; exact one_ne_zero)).comp_hasFDerivAt (n2 d) hKW
    have hmul := hk.mul hinv
    have e : Q2 d i = fun ζ => kch d i (Pc ζ) * ((fun y => y⁻¹) ∘ fun ζ => KC d (W2 d ζ) i) ζ := by
      funext ζ; simp [Q2, div_eq_mul_inv]
    rw [e]
    refine hmul.congr_fderiv ?_
    simp only [Function.comp_apply, hK1, Pc_n2, kch_nCh hd, one_pow, inv_one, one_smul]
    ext v
    simp
    ring
  have hsumW : ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).comp W' =
      0 := by
    have h1 : HasFDerivAt (fun ζ => ∑ i, W2 d ζ i)
        (∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).comp W') (n2 d) :=
      HasFDerivAt.fun_sum fun i _ =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt.comp _ hW
    have e : (fun ζ => ∑ i, W2 d ζ i) = fun _ => (0 : ℂ) := by
      funext ζ
      simp only [W2, Pi.add_apply, Finset.sum_add_distrib, sum_centerC hd0, add_zero]
    rw [e] at h1
    exact h1.unique (hasFDerivAt_const (0 : ℂ) _)
  rw [Finset.sum_congr rfl fun i _ => (hQ i).fderiv, Finset.sum_sub_distrib, hsumW, sub_zero]
  have hc : ∑ i, (fderiv ℂ (kch d i) (nCh d)).comp (PcL d) =
      (∑ i, fderiv ℂ (kch d i) (nCh d)).comp (PcL d) := by
    ext v; simp
  rw [hc, sum_fderiv_kch hd, ContinuousLinearMap.zero_comp]

/-- A tilted mean of linear forms whose untilted sum vanishes. -/
lemma norm_tilt_mean_le (hd : 2 ≤ d) {h : Fin d → ℝ} (hm : slotAvg h = 1) (h0 : ∀ i, 0 ≤ h i)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : Fin d → ℂ) (hz : ∑ i, z i = 0) {C : ℝ}
    (hC : ∀ i, ‖z i‖ ≤ C) :
    ‖(d : ℂ)⁻¹ * ∑ i, ((h i ^ q : ℝ) : ℂ) * z i‖ ≤ C * √(Sec8.var h) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, by omega⟩)
  have hdpos : (0 : ℝ) < d := Sec8.d_pos hd
  have hrw : ∑ i, ((h i ^ q : ℝ) : ℂ) * z i = ∑ i, (((h i ^ q : ℝ) : ℂ) - 1) * z i := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hz, sub_zero]
  rw [hrw]
  calc ‖(d : ℂ)⁻¹ * ∑ i, (((h i ^ q : ℝ) : ℂ) - 1) * z i‖
      ≤ (d : ℝ)⁻¹ * ∑ i, |h i ^ q - 1| * C := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
        rw [norm_mul]
        have e : ((h i ^ q : ℝ) : ℂ) - 1 = ((h i ^ q - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC i) (abs_nonneg _)
    _ = C * ((d : ℝ)⁻¹ * ∑ i, |h i ^ q - 1|) := by rw [← Finset.sum_mul]; ring
    _ ≤ C * √(Sec8.var h) :=
        mul_le_mul_of_nonneg_left (mean_abs_rpow_sub_one_le hd hm h0 hq0 hq1) hC0

/-- The constant of (H1) for the second factor. -/
def CQ2 (d : ℕ) : ℝ := ∑ i : Fin d, ‖fderiv ℂ (Q2 d i) (n2 d)‖

/-- **Analytic inputs of the second-factor rows (S8.14(g) + S8.21 (pert), review m4).** The
width `r`, the bound `M` and `C = CQ2 d` are uniform in the tilt `h` and in `σ ∈ (0,1]`. -/
theorem second_AOIn (hd : 2 ≤ d) :
    ∃ r M : ℝ, ∃ hr : 0 < r, ∀ (h : Fin d → ℝ) (σ : ℝ), slotAvg h = 1 → (∀ i, 0 ≤ h i) →
      (∀ i, h i ≤ d) → 0 < σ → σ ≤ 1 →
      AOIn (lo2 d) (hi2c d) r (constTD (lo2 d) (hi2c d) r (n2 d) (n2_mem hd (by positivity)))
        (U2 d) (fun i => k2 d h σ i) M (fun i => ((h i ^ σ : ℝ) : ℂ)) (CQ2 d)
        (√(Sec8.var h)) := by
  obtain ⟨r, hr, hrU⟩ := exists_polyRect_subset (lo2_le_hi2c d) (isOpen_U2 d) (realbox_sub_U2 hd)
  obtain ⟨MQ, hMQ⟩ := exists_bound_fin (isCompact_polyRect (lo2 d) (hi2c d) r)
    (fun i => Q2 d i) fun i => fun ζ hζ =>
      (differentiableAt_Q2 (hrU hζ) i).continuousAt.continuousWithinAt
  refine ⟨r, d * MQ, hr, fun h σ hm h0 hD hσ0 hσ1 => ⟨hr, isOpen_U2 d, hrU,
    fun i => analyticOnNhd_k2 h σ i, fun i ζ hζ => ?_, fun i ζ _ => ?_,
    fun j => (l1n_single j).le, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Real.sqrt_nonneg _, fun j ζ _ => ?_⟩⟩
  · rw [k2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (h0 i) _)]
    exact mul_le_mul (rpow_le_d' hd (h0 i) (hD i) hσ0.le hσ1) (hMQ i ζ hζ) (norm_nonneg _)
      (Nat.cast_nonneg _)
  · show ((h i ^ σ : ℝ) : ℂ) * Q2 d i (n2 d) = _
    rw [Q2_n2 hd]; ring
  · show ‖fderiv ℂ (fun y => (d : ℂ)⁻¹ * ∑ i, k2 d h σ i y) (n2 d) (Pi.single j 1)‖ ≤ _
    have hU := n2_mem_U2 hd
    have hbar : HasFDerivAt (fun y => (d : ℂ)⁻¹ * ∑ i, k2 d h σ i y)
        ((d : ℂ)⁻¹ • ∑ i, ((h i ^ σ : ℝ) : ℂ) • fderiv ℂ (Q2 d i) (n2 d)) (n2 d) :=
      (HasFDerivAt.fun_sum fun i _ =>
        ((differentiableAt_Q2 hU i).hasFDerivAt.const_mul ((h i ^ σ : ℝ) : ℂ))).const_mul _
    rw [hbar.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      smul_eq_mul]
    refine norm_tilt_mean_le hd hm h0 hσ0.le hσ1 (fun i => fderiv ℂ (Q2 d i) (n2 d)
      (Pi.single j 1)) ?_ fun i => ?_
    · have := congrArg (fun L => L (Pi.single j (1 : ℂ))) (sum_fderiv_Q2 hd)
      simpa using this
    · refine ((fderiv ℂ (Q2 d i) (n2 d)).le_opNorm _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact Finset.single_le_sum (f := fun i => ‖fderiv ℂ (Q2 d i) (n2 d)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

end CriticalCounting.Walks.Prop31.Sec8.Holo
