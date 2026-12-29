import CritFPTAS.UADATMult
import CritFPTAS.UADATCut

/-!
# UA-DA-T, part 9: constants (algorithm.md §2–§3)

Sources (verbatim), `proof/algorithm.md`:

* §2: "For `s ∈ (0,1/2)` put `L = log((2n+2)/s)`. Require the tables to be deterministically
  constructible in `exp(O_d(L))` bit operations, with tuples of length `O_d(L)`."
* §3: "Shrinking the accuracy parameter of the hypothesis by a factor `e^{-O(H₀)}` gives gauge
  `e^{O(L)}` and error at most `s` for `DA`."

All constants are fixed before the graph: `C₁ = log Cb + bexp log 2`, the cutoff slope `C_H`
(`cut_const`), the companion constant `C_v = √((q Cb)² d! d + 1)`.  With
`G₀ = C₁ C_H L + 1` and the shrunk accuracy `s' = s / (2 C_v e^{G₀})` (`uadaG0`, `uadaAcc`):
`e^{G₀} s' = s/(2C_v)`, and `L' = L(n, s') = L + log(2C_v) + G₀ = O(L)` (`uadaAcc_facts`), so all
gauges `e^{C_A L'} · multGauge n G₀ · K₀` are `e^{O(L)}` (`uada_gauge_const`).

Also: copies `TableResA`, `InGaugeLA` of the two definitions of the frozen `UADAT.lean` (so that the
assembly, which `UADAT.lean` imports, can state the frozen conclusion; they are definitionally the
frozen ones), monotonicity of the table size predicates, and `momentBound_of_parts` (the argument of
`hypm_momentBound` for the explicit table of HYP-M).
-/

namespace CritFPTAS

open Finset

section Copies

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Copy of `UADAT.InGaugeL` (definitionally equal). -/
def InGaugeLA (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (N : ℝ) (f : Fn d) : Prop :=
  ∀ t : ℕ, ∃ g : Fn d, InGaugeT P (tabs t) N g ∧ ∀ w : Word d t, g t w = f t w

/-- Copy of `UADAT.TableRes` (definitionally equal). -/
def TableResA [Fintype V] (C a CJ : ℝ) (n : ℕ) (s : ℝ) (𝔗 : PublicTable V d) : Prop :=
  (𝔗.k : ℝ) ≤ C ∧ 𝔗.TupleLenLE ⌊C * scaleL n s⌋₊ ∧ 𝔗.SuppCardLE ⌊gaugeExp C n s⌋₊ ∧
    𝔗.LawBitsLE ⌊gaugeExp C n s⌋₊ ∧ ∃ J : V → V → ℝ, RowColBounded J CJ ∧ 𝔗.A2 a J

end Copies

namespace PublicTable

variable {V : Type*} {d : ℕ} {𝔗 : PublicTable V d}

theorem TupleLenLE.mono {m m' : ℕ} (h : 𝔗.TupleLenLE m) (hm : m ≤ m') : 𝔗.TupleLenLE m' :=
  fun i t p c ℓ T hT => (h i t p c ℓ T hT).trans hm

theorem SuppCardLE.mono {N N' : ℕ} (h : 𝔗.SuppCardLE N) (hN : N ≤ N') : 𝔗.SuppCardLE N' :=
  fun i t p c ℓ => (h i t p c ℓ).trans hN

theorem LawBitsLE.mono {B B' : ℕ} (h : 𝔗.LawBitsLE B) (hB : B ≤ B') : 𝔗.LawBitsLE B' := by
  intro i t p c ℓ T
  have hp : (2 : ℕ) ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by norm_num) hB
  exact ⟨(h i t p c ℓ T).1.trans hp, (h i t p c ℓ T).2.trans hp⟩

end PublicTable

/-! ## The shrunk accuracy -/

/-- `G₀ = C₁ C_H L + 1` (the cutoff of the counter; `H₀ = C_H L`). -/
noncomputable def uadaG0 (C₁ CH : ℝ) (n : ℕ) (s : ℝ) : ℝ := C₁ * (CH * scaleL n s) + 1

/-- The shrunk accuracy `s' = s / (2 C_v e^{G₀})` passed to the approximation hypothesis. -/
noncomputable def uadaAcc (Cv C₁ CH : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  s / (2 * Cv * Real.exp (uadaG0 C₁ CH n s))

/-- `scaleL n (s / x) = scaleL n s + log x`. -/
theorem scaleL_div (n : ℕ) {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    scaleL n (s / x) = scaleL n s + Real.log x := by
  unfold scaleL
  have h1 : (2 * (n : ℝ) + 2) / (s / x) = (2 * (n : ℝ) + 2) / s * x := by
    field_simp
  rw [h1, Real.log_mul (by positivity) hx.ne']

theorem uadaAcc_facts {Cv C₁ CH : ℝ} (hCv : 1 ≤ Cv) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (n : ℕ) {s : ℝ}
    (hs : 0 < s) (hs2 : s < 1 / 2) :
    0 < uadaAcc Cv C₁ CH n s ∧ uadaAcc Cv C₁ CH n s < 1 / 2 ∧ 0 ≤ uadaG0 C₁ CH n s ∧
      Real.exp (uadaG0 C₁ CH n s) * uadaAcc Cv C₁ CH n s = s / (2 * Cv) ∧
      scaleL n (uadaAcc Cv C₁ CH n s) =
        scaleL n s + (Real.log (2 * Cv) + uadaG0 C₁ CH n s) := by
  have hL := one_le_scaleL n hs hs2
  have hG : 0 ≤ uadaG0 C₁ CH n s := by unfold uadaG0; positivity
  have hE : 1 ≤ Real.exp (uadaG0 C₁ CH n s) := Real.one_le_exp hG
  have hX : 0 < 2 * Cv * Real.exp (uadaG0 C₁ CH n s) := by positivity
  have hX1 : 1 ≤ 2 * Cv * Real.exp (uadaG0 C₁ CH n s) := by nlinarith
  refine ⟨div_pos hs hX, ?_, hG, ?_, ?_⟩
  · calc uadaAcc Cv C₁ CH n s ≤ s / 1 := div_le_div_of_nonneg_left hs.le one_pos hX1
      _ < 1 / 2 := by rw [div_one]; exact hs2
  · unfold uadaAcc
    field_simp
  · unfold uadaAcc
    rw [scaleL_div n hs hX, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

/-- **The gauge constant** (algorithm.md §3, "gives gauge `e^{O(L)}`"): there is one constant `C`,
fixed before the graph, such that for all `n` and `s ∈ (0, 1/2)`:
`K₀ · e^{C_A L(n,s')} · multGauge n G₀ ≤ e^{C L}`, `C_A L(n, s') ≤ C L`, `M₀ ≤ C L`, and `Ck ≤ C`. -/
theorem uada_gauge_const {CA C₁ CH Cv K₀ M₀ Ck : ℝ} (hCA : 0 ≤ CA) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH)
    (hCv : 1 ≤ Cv) (hK₀ : 0 ≤ K₀) (hM₀ : 0 ≤ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧ Ck ≤ C ∧ ∀ (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 →
      K₀ * (gaugeExp CA n (uadaAcc Cv C₁ CH n s) * multGauge n (uadaG0 C₁ CH n s)) ≤
          gaugeExp C n s ∧
        CA * scaleL n (uadaAcc Cv C₁ CH n s) ≤ C * scaleL n s ∧ M₀ ≤ C * scaleL n s := by
  set κ : ℝ := Real.log (2 * Cv) with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg (by linarith)
  set a₁ : ℝ := CA * (2 + κ + C₁ * CH) with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  set lK : ℝ := Real.log (K₀ + 1) with hlK
  have hlK0 : 0 ≤ lK := Real.log_nonneg (by linarith)
  set C₂ : ℝ := lK + a₁ + 3 + 2 * (C₁ * CH) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨max (max Ck M₀) C₂, le_trans hC₂0 (le_max_right _ _),
    le_trans (le_max_left _ _) (le_max_left _ _), fun n s hs hs2 => ?_⟩
  set C := max (max Ck M₀) C₂ with hCdef
  have hC₂C : C₂ ≤ C := le_max_right _ _
  have hM₀C : M₀ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC0 : 0 ≤ C := le_trans hC₂0 hC₂C
  obtain ⟨-, -, hG0, -, hL'⟩ := uadaAcc_facts hCv hC₁ hCH n hs hs2
  set L := scaleL n s with hL
  have hL1 : 1 ≤ L := one_le_scaleL n hs hs2
  set G := uadaG0 C₁ CH n s with hG
  have hGdef : G = C₁ * CH * L + 1 := by rw [hG, uadaG0]; ring
  -- `C_A L' ≤ a₁ L`
  have hCC : 0 ≤ C₁ * CH := mul_nonneg hC₁ hCH
  have hCAL : CA * scaleL n (uadaAcc Cv C₁ CH n s) ≤ a₁ * L := by
    rw [hL', ← hκ, hGdef]
    have h1 : κ ≤ κ * L := by nlinarith
    have h2 : (1 : ℝ) ≤ L := hL1
    have : L + (κ + (C₁ * CH * L + 1)) ≤ (2 + κ + C₁ * CH) * L := by nlinarith
    calc CA * (L + (κ + (C₁ * CH * L + 1))) ≤ CA * ((2 + κ + C₁ * CH) * L) :=
          mul_le_mul_of_nonneg_left this hCA
      _ = a₁ * L := by rw [ha₁]; ring
  -- `n + 1 ≤ e^L`
  have hnL : (n : ℝ) + 1 ≤ Real.exp L := by
    have h := exp_neg_scaleL n hs
    rw [← hL, Real.exp_neg] at h
    have hE : Real.exp L = (2 * (n : ℝ) + 2) / s := by
      have hpos : 0 < Real.exp L := Real.exp_pos _
      field_simp at h ⊢
      linarith
    rw [hE, le_div_iff₀ hs]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  -- the multiplier gauge
  have hmg : multGauge n G ≤ Real.exp ((3 + 2 * (C₁ * CH)) * L) := by
    unfold multGauge
    set x : ℝ := (⌊((n : ℝ) + 1) * G⌋₊ : ℝ) + 1 with hx
    have hx1 : 1 ≤ x := by rw [hx]; have := Nat.cast_nonneg (α := ℝ) ⌊((n : ℝ) + 1) * G⌋₊; linarith
    have hsq : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hxle : x ≤ ((n : ℝ) + 1) * (G + 1) := by
      rw [hx]
      have := Nat.floor_le (show 0 ≤ ((n : ℝ) + 1) * G by positivity)
      nlinarith
    have hG1 : G + 1 ≤ Real.exp G := by linarith [Real.add_one_le_exp G]
    have hprod : ((n : ℝ) + 1) * (G + 1) ≤ Real.exp L * Real.exp G :=
      mul_le_mul hnL hG1 (by linarith) (Real.exp_pos _).le
    calc Real.sqrt x * Real.exp G ≤ (Real.exp L * Real.exp G) * Real.exp G :=
          mul_le_mul_of_nonneg_right (hsq.trans (hxle.trans hprod)) (Real.exp_pos _).le
      _ = Real.exp (L + 2 * G) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((3 + 2 * (C₁ * CH)) * L) := by
          apply Real.exp_le_exp.2
          rw [hGdef]
          nlinarith
  -- `K₀ ≤ e^{lK L}`
  have hK : K₀ ≤ Real.exp (lK * L) := by
    have h1 : K₀ + 1 = Real.exp lK := by rw [hlK, Real.exp_log (by linarith)]
    have h2 : Real.exp lK ≤ Real.exp (lK * L) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have ha₁C₂ : a₁ ≤ C₂ := by rw [hC₂]; linarith
  refine ⟨?_, hCAL.trans (mul_le_mul_of_nonneg_right (le_trans ha₁C₂ hC₂C) (by linarith)), ?_⟩
  · have hA : gaugeExp CA n (uadaAcc Cv C₁ CH n s) ≤ Real.exp (a₁ * L) :=
      Real.exp_le_exp.2 hCAL
    calc K₀ * (gaugeExp CA n (uadaAcc Cv C₁ CH n s) * multGauge n G)
        ≤ Real.exp (lK * L) * (Real.exp (a₁ * L) * Real.exp ((3 + 2 * (C₁ * CH)) * L)) := by
          refine mul_le_mul hK (mul_le_mul hA hmg (by unfold multGauge; positivity)
            (Real.exp_pos _).le) (by unfold gaugeExp multGauge; positivity) (Real.exp_pos _).le
      _ = Real.exp (C₂ * L) := by
          rw [← Real.exp_add, ← Real.exp_add, hC₂]; ring_nf
      _ ≤ gaugeExp C n s := by
          unfold gaugeExp
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC₂C (by linarith))
  · nlinarith

/-! ## `MomentBound` for the explicit HYP-M table -/

/-- The HYP-M table factor is at least `Cb⁻¹` (table values on live moves, `1` otherwise). -/
theorem tableFactor_ge_inv {V : Type*} [DecidableEq V] {d r : ℕ} (P : DirectedProblem V d)
    (tab : LocalTable d r) {Cb : ℝ} (hCb : 1 ≤ Cb) (htab : TableBounded tab Cb) (t : ℕ)
    (w : Word d t) (ℓ : Letter d) : Cb⁻¹ ≤ P.tableFactor tab t w ℓ := by
  have hinv1 : Cb⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCb
  unfold DirectedProblem.tableFactor
  split
  · split_ifs
    · exact (htab _ _).1
    · exact hinv1
  · exact hinv1

/-- The argument of `hypm_momentBound` (ScaleMain), for the explicit table of HYP-M: with
`K = max Cb (1 + |C|)`, `MomentBound` holds in every directed problem. -/
theorem momentBound_of_parts {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) {Cb p₀ C : ℝ}
    (hCb : 1 ≤ Cb) (hp₀ : 2 < p₀) (htab : TableBounded tab Cb)
    (hmm : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentMax (P.toTree hd) (P.tableFactor tab) p₀ C) :
    1 ≤ max Cb (1 + |C|) ∧ ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) (max Cb (1 + |C|)) (P.tableFactor tab) := by
  classical
  have hK1 : 1 ≤ max Cb (1 + |C|) := le_trans hCb (le_max_left _ _)
  refine ⟨hK1, ?_⟩
  intro V _ P
  set K := max Cb (1 + |C|) with hKdef
  have hKpos : 0 < K := by linarith
  have hinv1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hb : ∀ t w ℓ, K⁻¹ ≤ P.tableFactor tab t w ℓ := by
    intro t w ℓ
    unfold DirectedProblem.tableFactor
    split
    · split_ifs
      · exact le_trans (inv_anti₀ (by linarith) (le_max_left _ _)) (htab _ _).1
      · exact hinv1
    · exact hinv1
  refine ⟨hb, ?_⟩
  intro t _
  have hbpos : ∀ t w ℓ, 0 < P.tableFactor tab t w ℓ :=
    fun t w ℓ => lt_of_lt_of_le (inv_pos.2 hKpos) (hb t w ℓ)
  set T := P.toTree hd with hTdef
  set F : Fn d := fun t w => T.exactA (P.tableFactor tab) t w ^ p₀ + T.W (P.tableFactor tab) t w ^ p₀
    with hFdef
  have hmom : nomE (liveMax T.liveP F) t ≤ C := hmm V P t
  have hpt : ∀ w : Word d t,
      (if T.live w then mass d t * (T.W (P.tableFactor tab) t w) ^ 2 else 0) ≤
        (if T.live w then mass d t * 1 else 0) + mass d t * liveMax T.liveP F t w := by
    intro w
    have hm : 0 ≤ mass d t := by unfold mass; positivity
    have hL := liveMaxFrom_nonneg T.liveP 0 F t w
    by_cases hw : T.live w
    · rw [if_pos hw, if_pos hw]
      have hW0 := T.W_nonneg hd _ hbpos t w
      have hA0 : 0 ≤ T.exactA (P.tableFactor tab) t w :=
        mul_nonneg (Dw_pos _ hbpos t w).le (T.Aw_nonneg hd t w hw)
      have hFle : T.W (P.tableFactor tab) t w ^ p₀ ≤ liveMax T.liveP F t w := by
        refine le_trans ?_ (le_liveMax T.liveP F t w hw)
        simp only [hFdef]
        linarith [Real.rpow_nonneg hA0 p₀]
      have hsq := sq_le_one_add_rpow hW0 hp₀.le
      nlinarith [mul_le_mul_of_nonneg_left hsq hm, mul_le_mul_of_nonneg_left hFle hm]
    · rw [if_neg hw, if_neg hw]
      positivity
  have hlive := T.am_live_mass hd t
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Word d t))) => hpt w
  rw [Finset.sum_add_distrib] at hsum
  have hK2 : 1 + C ≤ K ^ 2 := by
    have h1 : 1 + |C| ≤ K := le_max_right _ _
    have h2 : C ≤ |C| := le_abs_self C
    nlinarith
  calc T.levelNormSq (T.W (P.tableFactor tab)) t
      = ∑ w : Word d t, (if T.live w then mass d t * (T.W (P.tableFactor tab) t w) ^ 2 else 0) := rfl
    _ ≤ _ := hsum
    _ ≤ 1 + C := by
        have : ∑ w : Word d t, mass d t * liveMax T.liveP F t w = nomE (liveMax T.liveP F) t := rfl
        linarith
    _ ≤ K ^ 2 := hK2

end CritFPTAS
