import CritFPTAS.SCClkSibMajN_presc_bulk_inst

/-!
# SIB-MAJ `presc_bulk`, part APPROX: a bulk pivot against its ball reference (sorry-free helper)

`pbRef d R G T pos r`: the canonical functional `asg` evaluated in the ball `B = B_r(pos (2R+1))`
of `G[T]` at constant activity `λ_c` (occupancies `occf G λ_c B`, cavity sets `B − pos (i−1)`).
`pb_approx`: for every `η > 0` there is `r₀` such that for every `r ≥ r₀` there is `s₀ > 0` with
`|presAssigned − pbRef … r| ≤ η` at every bulk pivot of radius `r` and time `≤ s₀`
(SIBMAJ-design.md §4 PRESC-BULK items 1–3, via `pb_prim` and `asg_cont`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace CritFPTAS.SCClkSib.SM.PB

open SCClkRows SCClkRows.NP

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The ball reference of the normalized covariance (`U` in the `(1-p)Δ/q` form below). -/
def pbRefU (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (pos : ℕ → V)
    (i : ℕ) (z : V) : ℝ :=
  if z ∈ B.erase (pos (i - 1)) then
    SCGen.covf G (fun _ => lamc d) (B.erase (pos (i - 1))) (pos i) z /
      (SCGen.occf G (fun _ => lamc d) (B.erase (pos (i - 1))) (pos i) *
        SCGen.occf G (fun _ => lamc d) (B.erase (pos (i - 1))) z)
  else 0

/-- **The ball reference** of the assigned truncated sum at radius `r`. -/
def pbRef (d R : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (pos : ℕ → V)
    (r : ℕ) : ℝ :=
  asg (restr G (pbBall G T (pos (2 * R + 1)) r)) (Icc 1 (4 * R + 1)) pos (fun _ => 2)
    (fun z => SCGen.occf G (fun _ => lamc d) (pbBall G T (pos (2 * R + 1)) r) z)
    (fun i z => SCGen.occf G (fun _ => lamc d) ((pbBall G T (pos (2 * R + 1)) r).erase (pos (i - 1))) z)
    (pbRefU d G (pbBall G T (pos (2 * R + 1)) r) pos) R (2 * R + 1)

/-- `U = Cov/(p q) = (1 − p) Δ / q`. -/
theorem pb_U_form (G : SimpleGraph V) [DecidableRel G.Adj] {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    {K : Finset V} {w z : V} (hw : w ∈ K) (hp : SCGen.occf G a K w ≠ 0) :
    SCGen.covf G a K w z / (SCGen.occf G a K w * SCGen.occf G a K z) =
      (1 - SCGen.occf G a K w) * ((if w = z then 1 else 0) + SCGen.occf G a (delN G K w) z -
        SCGen.occf G a (K.erase w) z) / SCGen.occf G a K z := by
  have hZ : ∀ S ⊆ K, SCGen.Zf G a S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf ha S)).ne'
  rw [SCGen.covf_eq_one_step a hw z hZ]
  unfold SCGen.varf SCGen.opDelta
  by_cases hq : SCGen.occf G a K z = 0
  · rw [hq]; simp
  · field_simp

/-- The numerical step for `U`. -/
theorem pb_U_num {p q a b p' q' a' b' ι c₀ δ : ℝ} (hc₀ : 0 < c₀) (hc1 : c₀ ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hp' : 0 ≤ p' ∧ p' ≤ 1) (hq : c₀ ≤ q) (hq' : c₀ ≤ q')
    (ha : 0 ≤ a ∧ a ≤ 1) (ha' : 0 ≤ a' ∧ a' ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hb' : 0 ≤ b' ∧ b' ≤ 1)
    (hι : 0 ≤ ι ∧ ι ≤ 1) (dp : |p - p'| ≤ δ) (dq : |q - q'| ≤ δ) (da : |a - a'| ≤ δ)
    (db : |b - b'| ≤ δ) :
    |(1 - p) * (ι + a - b) / q| ≤ 2 / c₀ ∧ |(1 - p') * (ι + a' - b') / q'| ≤ 2 / c₀ ∧
      |(1 - p) * (ι + a - b) / q - (1 - p') * (ι + a' - b') / q'| ≤ 6 * δ / c₀ ^ 2 := by
  have hq0 : 0 < q := lt_of_lt_of_le hc₀ hq
  have hq0' : 0 < q' := lt_of_lt_of_le hc₀ hq'
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) dp
  have hX : ∀ {p a b : ℝ}, 0 ≤ p ∧ p ≤ 1 → 0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 →
      |(1 - p) * (ι + a - b)| ≤ 2 := fun {p a b} hp ha hb => by
    rw [abs_mul]
    have h1 : |1 - p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |ι + a - b| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - p), abs_nonneg (ι + a - b)]
  have hdiv : ∀ {x y : ℝ}, |x| ≤ 2 → c₀ ≤ y → |x / y| ≤ 2 / c₀ := fun {x y} hx hy => by
    have hy0 : 0 < y := lt_of_lt_of_le hc₀ hy
    rw [abs_div, abs_of_pos hy0, div_le_div_iff₀ hy0 hc₀]
    nlinarith [abs_nonneg x]
  refine ⟨hdiv (hX hp ha hb) hq, hdiv (hX hp' ha' hb') hq', ?_⟩
  set X := (1 - p) * (ι + a - b)
  set X' := (1 - p') * (ι + a' - b')
  have hXX : |X - X'| ≤ 4 * δ := by
    have e : X - X' = (p' - p) * (ι + a - b) + (1 - p') * ((a - a') - (b - b')) := by
      simp only [X, X']; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |ι + a - b| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |1 - p'| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : |a - a' - (b - b')| ≤ 2 * δ := (abs_sub _ _).trans (by linarith)
    have h4 : |p' - p| ≤ δ := by rw [abs_sub_comm]; exact dp
    nlinarith [abs_nonneg (p' - p), abs_nonneg (1 - p'), abs_nonneg (a - a' - (b - b'))]
  have hX' : |X'| ≤ 2 := hX hp' ha' hb'
  have e2 : X / q - X' / q' = (X - X') / q + X' * (q' - q) / (q * q') := by
    field_simp; ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos hq0, abs_of_pos (mul_pos hq0 hq0')]
  have hc2 : 0 < c₀ ^ 2 := by positivity
  have t1 : |X - X'| / q ≤ 4 * δ / c₀ ^ 2 := by
    rw [div_le_div_iff₀ hq0 hc2]
    have : c₀ ^ 2 ≤ q := by nlinarith
    nlinarith [abs_nonneg (X - X')]
  have t2 : |X'| * |q' - q| / (q * q') ≤ 2 * δ / c₀ ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hq0 hq0') hc2]
    have h5 : |q' - q| ≤ δ := by rw [abs_sub_comm]; exact dq
    have h6 : c₀ ^ 2 ≤ q * q' := by nlinarith
    have h7 : |X'| * |q' - q| ≤ 2 * δ := by nlinarith [abs_nonneg X', abs_nonneg (q' - q)]
    nlinarith [abs_nonneg X', abs_nonneg (q' - q)]
  have e3 : 4 * δ / c₀ ^ 2 + 2 * δ / c₀ ^ 2 = 6 * δ / c₀ ^ 2 := by ring
  linarith

theorem pb_inter_erase {W B : Finset V} (h : B ⊆ W) (y : V) : (W.erase y) ∩ B = B.erase y := by
  ext v; simp only [mem_inter, mem_erase]; constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h h3⟩, h3⟩

theorem pb_inter_delN (G : SimpleGraph V) [DecidableRel G.Adj] (X B : Finset V) (w : V) :
    (delN G X w) ∩ B = delN G (X ∩ B) w := by
  ext v; simp only [delN, mem_inter, mem_filter, mem_erase]; tauto

theorem pb_inter_erase' (X B : Finset V) (w : V) : (X.erase w) ∩ B = (X ∩ B).erase w := by
  ext v; simp only [mem_inter, mem_erase]; tauto

/-- The clipped activities `b e^{-t}` on `T`, `0` off `T`. -/
def pbClip (T : Finset V) (b : V → ℝ) (g : ℝ) : V → ℝ := fun v => if v ∈ T then b v * Real.exp (-g) else 0

/-- **Per-instance bound**: at a bulk pivot of radius `r ≥ 5R+m+2` and time `≤ s₀ ≤ 1`,
`|presAssigned − pbRef r| ≤ (d+2)^R · asgK (2/c₀) (4R+1) · 6δ/c₀²`, `δ` the bound of `pb_prim`. -/
theorem pb_inst_bound {d R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R) {C : ℝ} (hC : 0 ≤ C)
    (hprim : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (x : V) (r e m : ℕ),
      e + m + 2 ≤ r → ∀ (c : V → ℝ), (∀ v, 0 ≤ c v ∧ c v ≤ lamc d) → ∀ τ : ℝ, 0 ≤ τ →
      (∀ v ∈ pbBall G T x r, |Real.sqrt (c v) - Real.sqrt (lamc d)| ≤ τ) →
      ∀ X : Finset V, X ⊆ T → ∀ w : V, (restr G T).edist x w ≤ e →
      |SCGen.occf G c X w - SCGen.occf G (fun _ => lamc d) (X ∩ pbBall G T x r) w| ≤
        2 * (τ + (d + 1) * (C / Real.sqrt (m + 1) + m * τ)))
    {m r : ℕ} (hr : 5 * R + m + 2 ≤ r) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V)
    (b : V → ℝ) (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) (L : PresList V) (kt : ℕ → ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (A : Finset V) (k s : ℕ) (hA : A ∈ indepSets G T)
    (hg : SCClock.gridT ε k ≤ s₀)
    (hB : IsBulk (presM G T b ε) L kt d R r A k (2 * R + 1 + s)) :
    |presAssigned (presM G T b ε) L kt R A k (2 * R + 1 + s) - pbRef d R G T (pbPos L s) r| ≤
      ((d : ℝ) + 2) ^ R * (asgK (2 / (lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d)))
        (4 * R + 1) * (6 * (2 * (Real.sqrt (lamc d) * s₀ + (d + 1) * (C / Real.sqrt (m + 1) +
          m * (Real.sqrt (lamc d) * s₀)))) /
          (lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d)) ^ 2)) := by
  set lam := lamc d with hlam
  have hl : 0 < lam := lamc_pos hd
  set c₀ := lam * Real.exp (-1) / ((1 + lam) ^ (d + 1) + lam) with hc₀def
  have hK0 : 0 < (1 + lam) ^ (d + 1) + lam := by
    have : 0 < (1 + lam) ^ (d + 1) := pow_pos (by linarith) _
    linarith
  have hc₀ : 0 < c₀ := div_pos (mul_pos hl (Real.exp_pos _)) hK0
  have hc₀1 : c₀ ≤ 1 := by
    rw [hc₀def, div_le_one hK0]
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have : 1 ≤ (1 + lam) ^ (d + 1) := one_le_pow₀ (by linarith)
    nlinarith
  set τ := Real.sqrt lam * s₀ with hτdef
  have hτ0 : 0 ≤ τ := by positivity
  set δ := 2 * (τ + (d + 1) * (C / Real.sqrt (m + 1) + m * τ)) with hδdef
  have hD : 2 * R + 2 ≤ r := by omega
  set M := presM G T b ε with hM
  set x := L.x (2 * R + 1 + s) with hx
  set B := pbBall G T x r with hBdef
  set pos := pbPos L s with hpos
  have hI := pb_inst_PBInst hB hD
  have hAT : A ⊆ T := (SCClock.mem_indepSets.1 hA).1
  have hBav := pb_ball_sub_avail hB hAT le_rfl
  have hB2 := hB
  obtain ⟨-, hxav, -, -, -, hseg, -, -, -, hreg, -⟩ := hB2
  have hxT : x ∈ T := (SCClock.ClockData.mem_avail.1 hxav).1
  have havT : M.avail A ⊆ T := fun v hv => (SCClock.ClockData.mem_avail.1 hv).1
  have hBT : B ⊆ T := filter_subset _ _
  -- activities
  set g := SCClock.gridT ε k with hgdef
  have hg0 : 0 ≤ g := le_trans (mul_nonneg (Nat.cast_nonneg k) hε0.le) (SCClock.gridT_bounds hε1 k).1
  set ct := pbClip T b g with hct
  have hct1 : ∀ v, 0 ≤ ct v ∧ ct v ≤ lam := fun v => by
    simp only [hct, pbClip]
    split_ifs with hv
    · have h1 := hb v hv
      have h2 : Real.exp (-g) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact ⟨mul_nonneg h1.1.le (Real.exp_pos _).le, by nlinarith [Real.exp_pos (-g)]⟩
    · exact ⟨le_rfl, hl.le⟩
  have hact : ∀ v ∈ T, M.actK k v = ct v := fun v hv => by
    rw [SCClock.ClockData.actK_eq_exp (M := M) hε1]
    simp [hM, presM, rdA, hv, hct, pbClip, hgdef]
  have hactnn : ∀ v, 0 ≤ M.actK k v := fun v => by
    simp only [hM, SCClock.ClockData.actK, presM, rdA]
    split_ifs with h1
    · exact mul_nonneg (hb v h1).1.le (pow_nonneg (by linarith) _)
    · exact zero_le_one
  have hcong : ∀ X ⊆ T, ∀ w, SCGen.occf G (M.actK k) X w = SCGen.occf G ct X w :=
    fun X hX w => rd_occf_congr G (fun v hv => hact v (hX hv)) w
  have hτB : ∀ v ∈ B, |Real.sqrt (ct v) - Real.sqrt lam| ≤ τ := by
    intro v hv
    rw [hBdef, pbBall, mem_filter] at hv
    have hbv : b v = lam := by
      have := (hreg v hv.2).2
      simpa [hM, presM, rdA, hv.1] using this
    have hcv : ct v = lam * Real.exp (-g) := by simp [hct, pbClip, hv.1, hbv]
    rw [hcv, Real.sqrt_mul hl.le]
    set t := Real.exp (-g)
    have ht0 : 0 < t := Real.exp_pos _
    have ht1 : t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hst : t ≤ Real.sqrt t := by
      have h1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
      calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0.le).symm
        _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = Real.sqrt t := mul_one _
    have hst1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
    have h1t : 1 - t ≤ g := by have := Real.add_one_le_exp (-g); linarith
    rw [show Real.sqrt lam * Real.sqrt t - Real.sqrt lam = -(Real.sqrt lam * (1 - Real.sqrt t)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]
    calc Real.sqrt lam * (1 - Real.sqrt t) ≤ Real.sqrt lam * g := by
          gcongr; linarith
      _ ≤ τ := by rw [hτdef]; gcongr
  have hP := hprim G hdeg T x r (2 * R) m (by omega) ct hct1 τ hτ0 hτB
  have hlow : ∀ X ⊆ T, ∀ w ∈ X, w ∈ B →
      c₀ ≤ SCGen.occf G ct X w ∧ c₀ ≤ SCGen.occf G (fun _ => lam) (X ∩ B) w := by
    intro X hX w hw hwB
    have hwT := hX hw
    have h1 := rd_occ_lower G hdeg (c := ct) (fun v => (hct1 v).1) (lam := lam)
      (fun v => (hct1 v).2) hw
    have h2 := rd_occ_lower G hdeg (c := fun _ => lam) (fun _ => hl.le) (lam := lam)
      (fun _ => le_rfl) (mem_inter.2 ⟨hw, hwB⟩)
    rw [← SCGen.occf_eq_hcOcc] at h1 h2
    have hcw : ct w = lam * Real.exp (-g) := by
      rw [hBdef, pbBall, mem_filter] at hwB
      have hbv : b w = lam := by
        have := (hreg w hwB.2).2
        simpa [hM, presM, rdA, hwB.1] using this
      simp [hct, pbClip, hwB.1, hbv]
    rw [hcw] at h1
    have he : Real.exp (-1) ≤ Real.exp (-g) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    constructor
    · refine le_trans ?_ h1
      rw [hc₀def]; gcongr
    · refine le_trans ?_ h2
      rw [hc₀def]
      gcongr
      nlinarith
  have hmem01 : ∀ (a : V → ℝ), (∀ v, 0 ≤ a v) → ∀ X w, 0 ≤ SCGen.occf G a X w ∧
      SCGen.occf G a X w ≤ 1 := fun a ha X w => rd_occf_mem G ha X w
  have habs1 : ∀ (a : V → ℝ), (∀ v, 0 ≤ a v) → ∀ X w, |SCGen.occf G a X w| ≤ 1 := fun a ha X w =>
    abs_le.2 ⟨by linarith [(hmem01 a ha X w).1], (hmem01 a ha X w).2⟩
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ C / Real.sqrt (m + 1) := div_nonneg hC (Real.sqrt_nonneg _)
    have : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ0
    rw [hδdef]; positivity
  have hδδ : δ ≤ 6 * δ / c₀ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : c₀ ^ 2 ≤ 1 := pow_le_one₀ hc₀.le hc₀1
    nlinarith
  -- window facts
  have hposT : ∀ i, i ≤ 2 * (2 * R + 1) → pos i ∈ T := fun i hi =>
    pb_mem_of_edist G (by rw [hI.dist i hi]; exact ENat.natCast_ne_top _) hxT
  have hposd : ∀ i ∈ Icc 1 (4 * R + 1), (restr G T).edist x (pos i) ≤ ((2 * R : ℕ) : ℕ∞) :=
    fun i hi => by
      rw [mem_Icc] at hi
      rw [hI.dist i (by omega)]; exact_mod_cast (by omega)
  have hposB : ∀ i, i ≤ 2 * (2 * R + 1) → pos i ∈ B := fun i hi => by
    rw [hBdef, pbBall, mem_filter]
    refine ⟨hposT i hi, ?_⟩
    rw [hI.dist i hi]; exact_mod_cast (by omega)
  have hpos_c : pos (2 * R + 1) = x := rfl
  have hzB : ∀ z, (restr G T).edist x z ≤ (R : ℕ∞) → z ∈ B := fun z hz => by
    rw [hBdef, pbBall, mem_filter]
    exact ⟨pb_mem_of_edist G (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hz) hxT,
      hz.trans (by exact_mod_cast (by omega))⟩
  -- the comparison
  rw [pb_inst_eq hB hD hR]
  rw [show pbRef d R G T (pbPos L s) r = asg (restr G B) (Icc 1 (4 * R + 1)) pos (fun _ => 2)
      (fun z => SCGen.occf G (fun _ => lam) B z)
      (fun i z => SCGen.occf G (fun _ => lam) (B.erase (pos (i - 1))) z) (pbRefU d G B pos) R
      (2 * R + 1) from rfl]
  have hcI : 2 * R + 1 ∈ Icc 1 (4 * R + 1) := mem_Icc.2 ⟨by omega, by omega⟩
  have hdist : ∀ z, ((restr G T).edist (pos (2 * R + 1)) z ≤ (R : ℕ∞) ∨
      (restr G B).edist (pos (2 * R + 1)) z ≤ (R : ℕ∞)) →
      ∀ i ∈ Icc 1 (4 * R + 1), (restr G T).edist (pos i) z = (restr G B).edist (pos i) z := by
    intro z hz i hi
    have hz' : (restr G T).edist x z ≤ (R : ℕ∞) := by
      rcases hz with h | h
      · exact h
      · have hle : restr G B ≤ restr G T := fun _ _ h => ⟨h.1, hBT h.2.1, hBT h.2.2⟩
        exact (SimpleGraph.edist_anti hle).trans h
    have hi' := mem_Icc.1 hi
    have h3 : (restr G T).edist (pos i) z ≤ ((3 * R : ℕ) : ℕ∞) := by
      calc (restr G T).edist (pos i) z ≤ (restr G T).edist (pos i) x + (restr G T).edist x z :=
            SimpleGraph.edist_triangle
        _ ≤ ((2 * R : ℕ) : ℕ∞) + (R : ℕ∞) := by
            gcongr
            · rw [SimpleGraph.edist_comm]; exact hposd i hi
        _ = ((3 * R : ℕ) : ℕ∞) := by push_cast; ring
    exact (pb_edist_ball G T x r (hposT i (by omega)) (hposd i hi) h3 (by omega)).symm
  have hM0 : 0 ≤ 2 / c₀ := by positivity
  have hδ' : 0 ≤ 6 * δ / c₀ ^ 2 := by positivity
  have hbb : ∀ z, (restr G T).edist (pos (2 * R + 1)) z ≤ (R : ℕ∞) →
      |presP M A k z| ≤ 1 ∧ |SCGen.occf G (fun _ => lam) B z| ≤ 1 ∧
      |presP M A k z - SCGen.occf G (fun _ => lam) B z| ≤ 6 * δ / c₀ ^ 2 ∧
      ∀ i ∈ Icc 1 (4 * R + 1), (restr G T).edist (pos i) z ≤ (R : ℕ∞) →
        |presPv M L (i + s) A k z| ≤ 1 ∧
        |SCGen.occf G (fun _ => lam) (B.erase (pos (i - 1))) z| ≤ 1 ∧
        |presU M L (i + s) A k z| ≤ 2 / c₀ ∧ |pbRefU d G B pos i z| ≤ 2 / c₀ ∧
        |presPv M L (i + s) A k z - SCGen.occf G (fun _ => lam) (B.erase (pos (i - 1))) z| ≤
          6 * δ / c₀ ^ 2 ∧
        |presU M L (i + s) A k z - pbRefU d G B pos i z| ≤ 6 * δ / c₀ ^ 2 := by
    intro z hz
    have hzB' := hzB z hz
    have hzav := hBav hzB'
    have hz2 : (restr G T).edist x z ≤ ((2 * R : ℕ) : ℕ∞) := hz.trans (by exact_mod_cast (by omega))
    have hPz : presP M A k z = SCGen.occf G ct (M.avail A) z := hcong _ havT z
    have hP'z : SCGen.occf G (fun _ => lam) B z =
        SCGen.occf G (fun _ => lam) (M.avail A ∩ B) z := by rw [inter_eq_right.2 hBav]
    refine ⟨habs1 _ hactnn _ _, habs1 _ (fun _ => hl.le) _ _, ?_, fun i hi hiz => ?_⟩
    · rw [hPz, hP'z]; exact (hP _ havT z hz2).trans hδδ
    have hi' := mem_Icc.1 hi
    set y := pos (i - 1) with hy
    have hu : L.u (i + s) = some y := by
      have := (hseg (i + s) (by omega) (by omega)).2.1
      rw [this]; show some (L.x (i + s - 1)) = some (L.x (i - 1 + s)); congr 2; omega
    have hK : presK M L (i + s) A = (M.avail A).erase y := by unfold presK; rw [hu]
    set K := (M.avail A).erase y with hKdef
    have hKT : K ⊆ T := (erase_subset _ _).trans havT
    have hKB : K ∩ B = B.erase y := pb_inter_erase hBav y
    have hPv : presPv M L (i + s) A k z = SCGen.occf G ct K z := by
      show SCGen.occf M.G (M.actK k) (presK M L (i + s) A) z = _
      rw [hK]; exact hcong K hKT z
    have hPv' : SCGen.occf G (fun _ => lam) (B.erase y) z = SCGen.occf G (fun _ => lam) (K ∩ B) z := by
      rw [hKB]
    have hU : |presU M L (i + s) A k z| ≤ 2 / c₀ ∧ |pbRefU d G B pos i z| ≤ 2 / c₀ ∧
        |presU M L (i + s) A k z - pbRefU d G B pos i z| ≤ 6 * δ / c₀ ^ 2 := by
      by_cases hzK : z ∈ B.erase y
      · have hzK' : z ∈ K := by
          rw [mem_erase] at hzK ⊢; exact ⟨hzK.1, hBav hzK.2⟩
        set w := pos i with hw
        have hwB : w ∈ B := hposB i (by omega)
        have hwy : w ≠ y := fun h => by
          have := hI.inj i (by omega) (i - 1) (by omega) h; omega
        have hwK : w ∈ K := mem_erase.2 ⟨hwy, hBav hwB⟩
        have hwK' : w ∈ B.erase y := mem_erase.2 ⟨hwy, hwB⟩
        have hw2 : (restr G T).edist x w ≤ ((2 * R : ℕ) : ℕ∞) := hposd i hi
        obtain ⟨lp, lp'⟩ := hlow K hKT w hwK hwB
        obtain ⟨lq, lq'⟩ := hlow K hKT z hzK' hzB'
        rw [hKB] at lp' lq'
        have hdT : delN G K w ⊆ T := SCGen.delN_subset.trans hKT
        have heT : K.erase w ⊆ T := (erase_subset _ _).trans hKT
        have e1 : presU M L (i + s) A k z = (1 - SCGen.occf G ct K w) *
            ((if w = z then 1 else 0) + SCGen.occf G ct (delN G K w) z -
              SCGen.occf G ct (K.erase w) z) / SCGen.occf G ct K z := by
          show (if z ∈ presK M L (i + s) A then SCGen.covf M.G (M.actK k) (presK M L (i + s) A)
              (L.x (i + s)) z / (SCGen.occf M.G (M.actK k) (presK M L (i + s) A) (L.x (i + s)) *
                SCGen.occf M.G (M.actK k) (presK M L (i + s) A) z) else 0) = _
          rw [hK, if_pos hzK']
          change SCGen.covf G (M.actK k) K w z / (SCGen.occf G (M.actK k) K w *
            SCGen.occf G (M.actK k) K z) = _
          rw [pb_U_form G hactnn hwK (by rw [hcong K hKT w]; linarith), hcong K hKT w,
            hcong K hKT z, hcong _ hdT z, hcong _ heT z]
        have e2 : pbRefU d G B pos i z = (1 - SCGen.occf G (fun _ => lam) (B.erase y) w) *
            ((if w = z then 1 else 0) + SCGen.occf G (fun _ => lam) (delN G (B.erase y) w) z -
              SCGen.occf G (fun _ => lam) ((B.erase y).erase w) z) /
              SCGen.occf G (fun _ => lam) (B.erase y) z := by
          unfold pbRefU
          rw [← hy, if_pos hzK, pb_U_form G (fun _ => hl.le) hwK' (by linarith)]
        rw [e1, e2]
        have m1 := hmem01 ct (fun v => (hct1 v).1)
        have m2 := hmem01 (fun _ => lam) (fun _ => hl.le)
        have d1 := hP K hKT w hw2
        have d2 := hP K hKT z hz2
        have d3 := hP _ hdT z hz2
        have d4 := hP _ heT z hz2
        rw [hKB] at d1 d2
        rw [pb_inter_delN, hKB] at d3
        rw [pb_inter_erase', hKB] at d4
        exact pb_U_num hc₀ hc₀1 (m1 K w) (m2 _ w) lq lq'
          (m1 _ z) (m2 _ z) (m1 _ z) (m2 _ z) (by split_ifs <;> norm_num) d1 d2 d3 d4
      · have hzK' : z ∉ K := fun h => hzK (by
          rw [mem_erase] at h ⊢; exact ⟨h.1, hzB'⟩)
        have e1 : presU M L (i + s) A k z = 0 := by
          show (if z ∈ presK M L (i + s) A then _ else 0) = 0
          rw [hK, if_neg hzK']
        have e2 : pbRefU d G B pos i z = 0 := by unfold pbRefU; rw [← hy, if_neg hzK]
        rw [e1, e2]; simp only [abs_zero, sub_self]; exact ⟨hM0, hM0, hδ'⟩
    refine ⟨habs1 _ hactnn _ _, habs1 _ (fun _ => hl.le) _ _, hU.1, hU.2.1, ?_, hU.2.2⟩
    rw [hPv, hPv']; exact (hP K hKT z hz2).trans hδδ
  refine (asg_cont (H := restr G T) (H' := restr G B) (pos := pos) (ex := fun _ => 2)
    (P := presP M A k) (P' := fun z => SCGen.occf G (fun _ => lam) B z)
    (Pv := fun i => presPv M L (i + s) A k)
    (Pv' := fun i z => SCGen.occf G (fun _ => lam) (B.erase (pos (i - 1))) z)
    (U := fun i => presU M L (i + s) A k) (U' := pbRefU d G B pos) hcI hdist
    (fun _ _ => le_rfl) hM0 hδ' hbb).trans ?_
  have hdegT : ∀ v, (restr G T).degree v ≤ d + 1 := fun v =>
    (SimpleGraph.degree_le_of_le (restr_le G T)).trans (hdeg v)
  have hcard := pb_ball_card hdegT x R
  have hIcc : (Icc 1 (4 * R + 1)).card = 4 * R + 1 := by simp
  rw [hIcc]
  have hK1 : 0 ≤ asgK (2 / c₀) (4 * R + 1) * (6 * δ / c₀ ^ 2) :=
    mul_nonneg (by unfold asgK; positivity) hδ'
  refine mul_le_mul_of_nonneg_right ?_ hK1
  refine hcard.trans (le_of_eq ?_)
  push_cast; ring

end CritFPTAS.SCClkSib.SM.PB
