import CritFPTAS.PublicTableLemmas

/-!
# APPROXHYP FT-0 (nodes A1, A2): the generic assembly of `ApproxHypT`

Design: `formalization/reports/APPROXHYP-design.md` §1.2 S5, §2.2 A1/A2, §3 FT-0.

Source: `proof/readout.md:133–135` (S5, "Thus the approximation hypothesis follows from (V8) and
(B25), using a smaller constant multiple of `s` in the separate truncations and choosing the
inverse-polynomial precision above after their weights are fixed"), with the target hypothesis
`proof/algorithm.md:25–35` (`CritFPTAS.ApproxHypT`, `PublicTable.lean`).

* `levelNorm_add_le` (A2) — Minkowski for the live level norm `√levelNormSq`.
* `TabRes` — the resource clauses of `ApproxHypT` for one table, verbatim (the same predicate as
  `UADAT.TableRes`; restated here so that this file depends only on the frozen `PublicTable.lean`).
* `approxHypT_of_family` (A1) — if, for the damping parameters, there are a table construction with
  the resource clauses at a constant `C₀`, and, for every precision exponent `D₀`, a constant `C₁`
  such that in every directed problem `UA` is `s/2`-close to a combination `∑ γ_i F_i` with
  `∑|γ_i| ≤ e^{C₀ L}` whose members are each `e^{-D₀ L}`-approximable at gauge `e^{C₁ L}` on the
  table, then `ApproxHypT` holds.  (Constants are quantified before the graph, as in `ApproxHypT`.)
-/

namespace CritFPTAS.AH

open Finset


/-! ### Helpers: the live level norm as a weighted `ℓ²` norm -/

/-- Minkowski's inequality for a weighted finite sum with nonnegative weights. -/
theorem sqrt_wsum_add_le {ι : Type*} (s : Finset ι) (a x y : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i * (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i * x i ^ 2) + Real.sqrt (∑ i ∈ s, a i * y i ^ 2) := by
  set A := ∑ i ∈ s, a i * x i ^ 2 with hAdef
  set B := ∑ i ∈ s, a i * y i ^ 2 with hBdef
  have hA : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)
  have hCS : ∑ i ∈ s, a i * (x i * y i) ≤ Real.sqrt A * Real.sqrt B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i) * x i)
      (fun i => Real.sqrt (a i) * y i)
    have e1 : ∑ i ∈ s, Real.sqrt (a i) * x i * (Real.sqrt (a i) * y i) =
        ∑ i ∈ s, a i * (x i * y i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Real.mul_self_sqrt (ha i hi)
      calc Real.sqrt (a i) * x i * (Real.sqrt (a i) * y i)
          = (Real.sqrt (a i) * Real.sqrt (a i)) * (x i * y i) := by ring
        _ = a i * (x i * y i) := by rw [this]
    have e2 : ∀ z : ι → ℝ, ∑ i ∈ s, (Real.sqrt (a i) * z i) ^ 2 = ∑ i ∈ s, a i * z i ^ 2 := by
      intro z
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (ha i hi)]
    rw [e1, e2, e2] at h
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  rw [Real.sqrt_le_left (by positivity)]
  have hexp : ∑ i ∈ s, a i * (x i + y i) ^ 2 = A + 2 * ∑ i ∈ s, a i * (x i * y i) + B := by
    rw [hAdef, hBdef, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith [hCS]

/-- The live mass `1{live w} (d!d)^{-t}`. -/
noncomputable def liveMass {d N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t) : ℝ :=
  open Classical in if T.live w then mass d t else 0

theorem liveMass_nonneg {d N : ℕ} (T : DeletionTree d N) {t : ℕ} (w : Word d t) :
    0 ≤ liveMass T w := by
  unfold liveMass
  split_ifs
  · unfold mass; positivity
  · exact le_rfl

theorem levelNormSq_eq {d N : ℕ} (T : DeletionTree d N) (f : Fn d) (t : ℕ) :
    T.levelNormSq f t = ∑ w : Word d t, liveMass T w * f t w ^ 2 := by
  classical
  unfold DeletionTree.levelNormSq liveMass
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem levelNormSq_nonneg' {d N : ℕ} (T : DeletionTree d N) (f : Fn d) (t : ℕ) :
    0 ≤ T.levelNormSq f t := by
  rw [levelNormSq_eq]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (liveMass_nonneg T w) (sq_nonneg _)

/-- **A2 (Minkowski for the live level norm)** (design §2.2 A2, needed for the error budget of
`proof/readout.md:135`): `√‖f+g‖² ≤ √‖f‖² + √‖g‖²` in `L²(μ_t)` restricted to live histories. -/
theorem levelNorm_add_le {d N : ℕ} (T : DeletionTree d N) (f g : Fn d) (t : ℕ) :
    Real.sqrt (T.levelNormSq (f + g) t) ≤
      Real.sqrt (T.levelNormSq f t) + Real.sqrt (T.levelNormSq g t) := by
  rw [levelNormSq_eq, levelNormSq_eq, levelNormSq_eq]
  exact sqrt_wsum_add_le _ _ _ _ fun w _ => liveMass_nonneg T w

/-- The resource clauses of `ApproxHypT` (`PublicTable.lean`, `proof/algorithm.md:25–32`) for one
table, verbatim: at most `C` trials, tuples of length at most `⌊C·L⌋`, explicit supports and law
entries of at most `⌊e^{C·L}⌋` tuples resp. bits, and (A2) with exponent `a` and a majorant of row
and column sums at most `CJ` (`L = scaleL n s`). -/
def TabRes {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (C a CJ : ℝ) (n : ℕ) (s : ℝ)
    (𝔗 : PublicTable V d) : Prop :=
  (𝔗.k : ℝ) ≤ C ∧ 𝔗.TupleLenLE ⌊C * scaleL n s⌋₊ ∧ 𝔗.SuppCardLE ⌊gaugeExp C n s⌋₊ ∧
    𝔗.LawBitsLE ⌊gaugeExp C n s⌋₊ ∧ ∃ J : V → V → ℝ, RowColBounded J CJ ∧ 𝔗.A2 a J


/-- `√∑ a (c h)² = |c| √∑ a h²`. -/
theorem sqrt_wsum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ) (c : ℝ) (x : ι → ℝ)
    (_ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i * (c * x i) ^ 2) = |c| * Real.sqrt (∑ i ∈ s, a i * x i ^ 2) := by
  have e : ∑ i ∈ s, a i * (c * x i) ^ 2 = c ^ 2 * ∑ i ∈ s, a i * x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Minkowski for finite sums. -/
theorem sqrt_wsum_sum_le {ι κ : Type*} (s : Finset ι) (a : ι → ℝ) (u : Finset κ)
    (x : κ → ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i * (∑ j ∈ u, x j i) ^ 2) ≤
      ∑ j ∈ u, Real.sqrt (∑ i ∈ s, a i * x j i ^ 2) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert j u hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (sqrt_wsum_add_le s a _ _ ha).trans (add_le_add le_rfl ih)

theorem scaleL_pos' {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) : 0 < scaleL n s := by
  unfold scaleL
  apply Real.log_pos
  rw [one_lt_div hs0]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem exp_neg_scaleL_le {n : ℕ} {s : ℝ} (hs0 : 0 < s) : Real.exp (-scaleL n s) ≤ s / 2 := by
  unfold scaleL
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < (2 * (n : ℝ) + 2) / s := div_pos (by linarith) hs0
  rw [Real.exp_neg, Real.exp_log hpos, inv_div]
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- Resource clauses are monotone in the constant (for `L ≥ 0`). -/
theorem TabRes.mono {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {C C' a CJ : ℝ} {n : ℕ}
    {s : ℝ} {𝔗 : PublicTable V d} (h : TabRes C a CJ n s 𝔗) (hC : C ≤ C') (hL : 0 ≤ scaleL n s) :
    (𝔗.k : ℝ) ≤ C' ∧ 𝔗.TupleLenLE ⌊C' * scaleL n s⌋₊ ∧ 𝔗.SuppCardLE ⌊gaugeExp C' n s⌋₊ ∧
      𝔗.LawBitsLE ⌊gaugeExp C' n s⌋₊ ∧ ∃ J : V → V → ℝ, RowColBounded J CJ ∧ 𝔗.A2 a J := by
  obtain ⟨hk, hlen, hcard, hbits, hJ⟩ := h
  have hg : ⌊gaugeExp C n s⌋₊ ≤ ⌊gaugeExp C' n s⌋₊ := by
    apply Nat.floor_le_floor
    unfold gaugeExp
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC hL)
  refine ⟨hk.trans hC, ?_, ?_, ?_, hJ⟩
  · intro i t p c ℓ T hT
    exact (hlen i t p c ℓ T hT).trans
      (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hC hL))
  · intro i t p c ℓ
    exact (hcard i t p c ℓ).trans hg
  · intro i t p c ℓ T
    have := hbits i t p c ℓ T
    exact ⟨this.1.trans (Nat.pow_le_pow_right (by norm_num) hg),
      this.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

/-- **A1, `approxHypT_of_family`** (`proof/readout.md:133–135`, S5 of design §1.2; target
`proof/algorithm.md:35`).  For every large damping radius and exponent, suppose there are constants
`C₀ ≥ 0`, `a > 0`, `CJ ≥ 0` and a table construction `tab` (all before the graph) with the resource
clauses `TabRes C₀ a CJ`, and for every `D₀` a constant `C₁ ≥ 0` (before the graph) such that in
every directed problem, for every rational `D⁺` in the sandwich, every level `t` and `s ∈ (0,1/2)`:
there is a finite family `(γ_i, F_i)` with `∑|γ_i| ≤ e^{C₀ L}`, `‖UA − ∑ γ_i F_i‖_{L²(μ_t)} ≤ s/2`,
and every `F_i` within `e^{-D₀ L}` in `L²(μ_t)` of a function of gauge `e^{C₁ L}` on the table.
Then `ApproxHypT d hd`. -/
theorem approxHypT_of_family (d : ℕ) (hd : 2 ≤ d)
    (h : ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
      ∃ (C₀ a CJ : ℝ) (tab : ∀ {V : Type} [Fintype V] [DecidableEq V],
          DirectedProblem V d → (V → ℚ) → ℕ → ℕ → ℝ → PublicTable V d),
        0 ≤ C₀ ∧ 0 < a ∧ 0 ≤ CJ ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
          (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
          P.DampSandwich (fun v => (Dp v : ℝ)) n →
          TabRes C₀ a CJ n s (tab P Dp n t s)) ∧
        ∀ D₀ : ℝ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧
          ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
            (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
            P.DampSandwich (fun v => (Dp v : ℝ)) n →
            ∃ (ι : Type) (_ : Fintype ι) (γ : ι → ℝ) (F : ι → Fn d),
              (∑ i, |γ i| ≤ gaugeExp C₀ n s) ∧
              (P.toTree hd).levelNormSq (fun tt w =>
                  (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w -
                    ∑ i, γ i * F i tt w) t ≤ (s / 2) ^ 2 ∧
              ∀ i, ∃ f : Fn d, InGaugeT P (tab P Dp n t s) (gaugeExp C₁ n s) f ∧
                (P.toTree hd).levelNormSq (fun tt w => f tt w - F i tt w) t ≤
                  Real.exp (-D₀ * scaleL n s) ^ 2) :
    ApproxHypT d hd := by
  classical
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  obtain ⟨C₀, a, CJ, tab, hC₀, ha, hCJ, hres, hfam⟩ := hb bexp hbexp
  obtain ⟨C₁, hC₁, hfam'⟩ := hfam (C₀ + 1)
  refine ⟨C₀ + C₁, a, CJ, tab, by linarith, ha, hCJ, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hD
  have hL := scaleL_pos' hs0 hs1 (n := n)
  refine ⟨TabRes.mono (hres V P Dp n t s hs0 hs1 hn hD) (by linarith) hL.le, ?_⟩
  obtain ⟨ι, hι, γ, F, hγ, hUA, hF⟩ := hfam' V P Dp n t s hs0 hs1 hn hD
  choose f hfg hfe using hF
  set T := P.toTree hd
  set L := scaleL n s
  refine ⟨fun tt w => ∑ i, γ i * f i tt w, ?_, ?_⟩
  · refine (InGaugeT.mix Finset.univ γ fun i _ => hfg i).mono ?_
    calc ∑ i, |γ i| * gaugeExp C₁ n s = (∑ i, |γ i|) * gaugeExp C₁ n s := by
          rw [Finset.sum_mul]
      _ ≤ gaugeExp C₀ n s * gaugeExp C₁ n s :=
          mul_le_mul_of_nonneg_right hγ (Real.exp_pos _).le
      _ = gaugeExp (C₀ + C₁) n s := by
          unfold gaugeExp; rw [← Real.exp_add]; ring_nf
  · -- the error budget
    have hsplit : ∀ w : Word d t, (∑ i, γ i * f i t w) - T.exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w =
        (∑ i, γ i * (f i t w - F i t w)) + (-(T.exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w - ∑ i, γ i * F i t w)) := by
      intro w
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [levelNormSq_eq]
    beta_reduce
    simp_rw [hsplit]
    rw [← Real.sqrt_le_left hs0.le]
    refine (sqrt_wsum_add_le _ _ _ _ fun w _ => liveMass_nonneg T w).trans ?_
    have h1 : Real.sqrt (∑ w : Word d t, liveMass T w * (∑ i, γ i * (f i t w - F i t w)) ^ 2) ≤
        ∑ i, |γ i| * Real.exp (-(C₀ + 1) * L) := by
      refine (sqrt_wsum_sum_le _ _ _ _ fun w _ => liveMass_nonneg T w).trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sqrt_wsum_smul _ _ _ _ fun w _ => liveMass_nonneg T w]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := hfe i
      rw [levelNormSq_eq] at this
      calc Real.sqrt (∑ w : Word d t, liveMass T w * (f i t w - F i t w) ^ 2)
          ≤ Real.sqrt (Real.exp (-(C₀ + 1) * L) ^ 2) := Real.sqrt_le_sqrt this
        _ = Real.exp (-(C₀ + 1) * L) := Real.sqrt_sq (Real.exp_pos _).le
    have h2 : Real.sqrt (∑ w : Word d t, liveMass T w * (-(T.exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w - ∑ i, γ i * F i t w)) ^ 2) ≤
        s / 2 := by
      simp_rw [neg_sq]
      have := hUA
      rw [levelNormSq_eq] at this
      calc _ ≤ Real.sqrt ((s / 2) ^ 2) := Real.sqrt_le_sqrt this
        _ = s / 2 := Real.sqrt_sq (by linarith)
    have h3 : ∑ i, |γ i| * Real.exp (-(C₀ + 1) * L) ≤ s / 2 := by
      rw [← Finset.sum_mul]
      calc (∑ i, |γ i|) * Real.exp (-(C₀ + 1) * L)
          ≤ gaugeExp C₀ n s * Real.exp (-(C₀ + 1) * L) :=
            mul_le_mul_of_nonneg_right hγ (Real.exp_pos _).le
        _ = Real.exp (-L) := by
            unfold gaugeExp; rw [← Real.exp_add]; congr 1; ring
        _ ≤ s / 2 := exp_neg_scaleL_le hs0
    linarith

end CritFPTAS.AH
