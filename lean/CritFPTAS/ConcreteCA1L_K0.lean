import CritFPTAS.ConcreteCA1Defs
import CritFPTAS.SCProjFinal
import CritFPTAS.ProbeG9Core
import CritFPTAS.Probe2LAYOUTCore

/-!
# CA-1 node K0: the d-only and loss-indexed analytic constants

Node K0 of `reports/CA1-DEFS-plan.md` (§0.1 table "K0", §2 N1). Every constant is a function of the
degree `d` and the target loss `εT > 0` (decision J4b, plan §0.3). The block lengths `LblkT`, `bblkT`
are the explicit `Classical.choose` terms of the root (K5), (K6) and (K5-CHAIN) theorems
(`SCProjFinal.lean:389, 467, 705`) at the exponent `alphaK5T d εT`, arity `n := d - 1` (rule (R-b)).
Sanity lemmas K0-1..K0-5 are proved here; K0-4 is stated for every `L ≥ LblkT`, `b ≥ bblkT`.
-/

noncomputable section

namespace CritFPTAS.ConcreteCA1.L

open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SC.Proj

/-! ## Analytic constants -/

/-- α of (K5)/(K6), `1 − εT/(4 log d)` (PARAMS-SC rows 40, 45a; `proof/projection.md:78`). -/
def alphaK5T (d : ℕ) (εT : ℝ) : ℝ := 1 - εT / (4 * Real.log d)

/-- ω of (K4), `min (1/8) (εT/(4 log d))` (PARAMS-SC rows 39, 41; `proof/shortening.md:32`). -/
def omegaT (d : ℕ) (εT : ℝ) : ℝ := min (1 / 8) (εT / (4 * Real.log d))

/-- C₋ of the stops, `97 > 96` with `A = A₀ = 4` (PARAMS-SC rows 29a, 29b, 30; `proof/levels.md:235`). -/
def CmT : ℕ := 97

/-- γ of (G1), `1/(4 C₋)` (PARAMS-SC row 36). -/
def gammaT : ℝ := 1 / (4 * (CmT : ℝ))

/-- δ of (Z1), `min (ω/2) (γ/100)` (PARAMS-SC row 41; `proof/shortening.md:32`). -/
def deltaT (d : ℕ) (εT : ℝ) : ℝ := min (omegaT d εT / 2) (gammaT / 100)

/-! ## Block lengths (rule (R-b)) -/

/-- `α < 1` at a positive loss and `d ≥ 2` (sanity K0-2; PARAMS-SC row 40). -/
theorem alpha_lt_one {d : ℕ} {εT : ℝ} (hε : 0 < εT) (hd : 2 ≤ d) : alphaK5T d εT < 1 := by
  have hlog : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  unfold alphaK5T
  have : 0 < εT / (4 * Real.log d) := by positivity
  linarith

/-- `2 ≤ (d - 1) + 1` from `2 ≤ d` (the SCProj arity `n + 1 = d`, `SCProjFinal.lean:467`). -/
theorem two_le_pred_succ {d : ℕ} (hd : 2 ≤ d) : 2 ≤ d - 1 + 1 := by omega

/-- L₀ of (K5) at `alphaK5T` (`SCProjFinal.lean:467`; PARAMS-SC row 46). -/
private def L5T (d : ℕ) (εT : ℝ) (h : 2 ≤ d ∧ 0 < εT) : ℕ :=
  Classical.choose (SC.Proj.k5 (n := d - 1) (two_le_pred_succ h.1) (alphaK5T d εT)
    (alpha_lt_one h.2 h.1))

/-- b₀ of (K5) at `alphaK5T` (`SCProjFinal.lean:467`; PARAMS-SC row 46). -/
private def b5T (d : ℕ) (εT : ℝ) (h : 2 ≤ d ∧ 0 < εT) : ℕ :=
  Classical.choose (Classical.choose_spec (SC.Proj.k5 (n := d - 1) (two_le_pred_succ h.1)
    (alphaK5T d εT) (alpha_lt_one h.2 h.1)))

/-- L₀ of (K6) at `alphaK5T` (`SCProjFinal.lean:705`; PARAMS-SC rows 45a, 46). -/
private def L6T (d : ℕ) (εT : ℝ) (h : 2 ≤ d ∧ 0 < εT) : ℕ :=
  Classical.choose (SC.Proj.k6 (n := d - 1) (two_le_pred_succ h.1) (alphaK5T d εT)
    (alpha_lt_one h.2 h.1))

/-- b₀ of (K6) at `alphaK5T` (`SCProjFinal.lean:705`; PARAMS-SC rows 45a, 46). -/
private def b6T (d : ℕ) (εT : ℝ) (h : 2 ≤ d ∧ 0 < εT) : ℕ :=
  Classical.choose (Classical.choose_spec (SC.Proj.k6 (n := d - 1) (two_le_pred_succ h.1)
    (alphaK5T d εT) (alpha_lt_one h.2 h.1)))

/-- b₀ of (K5-CHAIN) at `alphaK5T` (`SCProjFinal.lean:389`; PARAMS-SC row 46). -/
private def bChT (d : ℕ) (εT : ℝ) (h : 2 ≤ d ∧ 0 < εT) : ℕ :=
  Classical.choose (Classical.choose_spec (SC.Proj.k5_chain (n := d - 1) (two_le_pred_succ h.1)
    (alphaK5T d εT) (alpha_lt_one h.2 h.1)))

/-- L_blk, `max 1 (max L₅ L₆)` (PARAMS-SC row 46; `SCProjFinal.lean:467, 705`); fallback `1`. -/
def LblkT (d : ℕ) (εT : ℝ) : ℕ :=
  if h : 2 ≤ d ∧ 0 < εT then max 1 (max (L5T d εT h) (L6T d εT h)) else 1

/-- b_blk, `max 2 (max b₅ (max b₆ b_ch))` (PARAMS-SC row 46; `SCProjFinal.lean:389, 467, 705`); fallback `2`. -/
def bblkT (d : ℕ) (εT : ℝ) : ℕ :=
  if h : 2 ≤ d ∧ 0 < εT then max 2 (max (b5T d εT h) (max (b6T d εT h) (bChT d εT h))) else 2

/-! ## Layout lengths -/

/-- B_last, `4(L+b+1)` = `Probe2Layout.Blast` (PARAMS-SC row 46a; `proof/cuts.md:47`). -/
def BlastT (d : ℕ) (εT : ℝ) : ℕ := Probe2Layout.Blast (LblkT d εT) (bblkT d εT)

/-- D_c, `B_last + 1` (PARAMS-SC row 47: `D₀ ≥ B_last`, `D_c = D₀ + 1`; `proof/cover.md:7`). -/
def DcT (d : ℕ) (εT : ℝ) : ℕ := BlastT d εT + 1

/-- B_buf, `B_last + D_c` (PARAMS-SC row 47: `B_buf ≥ B_last + D₀ + 1`). -/
def BbufT (d : ℕ) (εT : ℝ) : ℕ := BlastT d εT + DcT d εT

/-- g, `max 6 (4 B_buf + 5)` (PARAMS-SC row 51: `g ≥ 6`, `g > 4B_buf + 4`; `proof/cover.md:7`). -/
def gT (d : ℕ) (εT : ℝ) : ℕ := max 6 (4 * BbufT d εT + 5)

/-- τ of (Z5), `min 1 (d^{L_blk/4}/2 − 1)`, provisional (R-c) (PARAMS-SC row 49; `proof/shortening.md:50`). -/
def tauZ5T (d : ℕ) (εT : ℝ) : ℝ := min 1 ((d : ℝ) ^ ((1 / 4 : ℝ) * (LblkT d εT : ℝ)) / 2 - 1)

/-! ## Sanity lemmas -/

theorem log_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : 0 < Real.log (d : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < d by omega))

theorem omegaT_pos {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) : 0 < omegaT d εT := by
  have := log_pos_of_two_le hd
  unfold omegaT
  exact lt_min (by norm_num) (by positivity)

theorem omegaT_le {d : ℕ} {εT : ℝ} : omegaT d εT ≤ εT / (4 * Real.log d) := min_le_right _ _

theorem gammaT_pos : 0 < gammaT := by unfold gammaT CmT; norm_num

/-- (K0-1) `ProbeG9.ParamOK δ ω`, i.e. `0 < 2δ ≤ ω < 1/4` (`proof/shortening.md:32`). -/
theorem paramOK_T {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) :
    ProbeG9.ParamOK (deltaT d εT) (omegaT d εT) := by
  have hω := omegaT_pos hd hε
  have hγ := gammaT_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold deltaT; exact lt_min (by linarith) (by linarith)
  · unfold deltaT
    have := min_le_left (omegaT d εT / 2) (gammaT / 100)
    linarith
  · unfold omegaT
    have := min_le_left (1 / 8 : ℝ) (εT / (4 * Real.log d))
    linarith

/-- (K0-3) the `U5StaticStmt` side condition `(1 − α(1−ω)) log d ≤ εT/2` (`SCStopsDefs.lean:583`). -/
theorem u5_side {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) :
    (1 - alphaK5T d εT * (1 - omegaT d εT)) * Real.log d ≤ εT / 2 := by
  have hlog := log_pos_of_two_le hd
  have hω := omegaT_pos hd hε
  have hωle : omegaT d εT ≤ εT / (4 * Real.log d) := omegaT_le
  set u := εT / (4 * Real.log d) with hu
  have hu0 : 0 < u := by positivity
  have hulog : u * Real.log d = εT / 4 := by
    rw [hu]; field_simp
  have key : 1 - alphaK5T d εT * (1 - omegaT d εT) ≤ 2 * u := by
    unfold alphaK5T
    rw [← hu]
    nlinarith [mul_pos hu0 hω]
  calc (1 - alphaK5T d εT * (1 - omegaT d εT)) * Real.log d ≤ 2 * u * Real.log d :=
        mul_le_mul_of_nonneg_right key hlog.le
    _ = εT / 2 := by rw [mul_assoc, hulog]; ring

/-- (K0-4a) the block lengths are admissible: `1 ≤ LblkT`, `2 ≤ bblkT` (PARAMS-SC row 46). -/
theorem blocks_pos (d : ℕ) (εT : ℝ) : 1 ≤ LblkT d εT ∧ 2 ≤ bblkT d εT := by
  unfold LblkT bblkT
  split_ifs <;> omega

/-- (K0-4b) (K5) at `alphaK5T` for every `L ≥ LblkT`, `b ≥ bblkT` (`SCProjFinal.lean:467`). -/
theorem blocks_spec_k5 {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) :
    ∀ L : ℕ, LblkT d εT ≤ L → ∀ b : ℕ, bblkT d εT ≤ b →
      ∀ (Bbuf : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 → ∀ (g : ℕ) (T0 : PTree (d - 1))
        (stopped : Pos (d - 1) → Bool),
        StopOK L b T0 stopped → ∀ (st : Pos (d - 1) → Bool) (J : ℕ → Fin (d - 1 + 1)) (σu : Bool)
        (σ : Pos (d - 1) → Bool),
        |k4U L b Bbuf ω g T0 J (fun p => stopped p = true) (actT b T0 stopped st)
            (isRegOf L b T0 stopped) σu σ| ≤
          CK5 (d - 1) L Bbuf * dpow (d - 1) (alphaK5T d εT * (1 - ω) * g) := by
  have h : 2 ≤ d ∧ 0 < εT := ⟨hd, hε⟩
  intro L hL b hb
  have hs := Classical.choose_spec (Classical.choose_spec (SC.Proj.k5 (n := d - 1)
    (two_le_pred_succ h.1) (alphaK5T d εT) (alpha_lt_one h.2 h.1)))
  have hL' : L5T d εT h ≤ L := by
    have : LblkT d εT = max 1 (max (L5T d εT h) (L6T d εT h)) := by unfold LblkT; rw [dif_pos h]
    omega
  have hb' : b5T d εT h ≤ b := by
    have : bblkT d εT = max 2 (max (b5T d εT h) (max (b6T d εT h) (bChT d εT h))) := by
      unfold bblkT; rw [dif_pos h]
    omega
  exact hs.2.2 L hL' b hb'

/-- (K0-4c) (K6) at `alphaK5T` for every `L ≥ LblkT`, `b ≥ bblkT` (`SCProjFinal.lean:705`). -/
theorem blocks_spec_k6 {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) :
    ∀ L : ℕ, LblkT d εT ≤ L → ∀ b : ℕ, bblkT d εT ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6All (d - 1) (alphaK5T d εT) L b C := by
  have h : 2 ≤ d ∧ 0 < εT := ⟨hd, hε⟩
  intro L hL b hb
  have hs := Classical.choose_spec (Classical.choose_spec (SC.Proj.k6 (n := d - 1)
    (two_le_pred_succ h.1) (alphaK5T d εT) (alpha_lt_one h.2 h.1)))
  have hL' : L6T d εT h ≤ L := by
    have : LblkT d εT = max 1 (max (L5T d εT h) (L6T d εT h)) := by unfold LblkT; rw [dif_pos h]
    omega
  have hb' : b6T d εT h ≤ b := by
    have : bblkT d εT = max 2 (max (b5T d εT h) (max (b6T d εT h) (bChT d εT h))) := by
      unfold bblkT; rw [dif_pos h]
    omega
  exact hs.2.2 L hL' b hb'

/-- (K0-4d) (K5-CHAIN) at `alphaK5T` for every `b ≥ bblkT` (`SCProjFinal.lean:389`). -/
theorem blocks_spec_chain {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, bblkT d εT ≤ b →
      ∀ (L Bbuf : ℕ), 1 ≤ L → ∀ (ω : ℝ) (g : ℕ) (T0 : PTree (d - 1))
        (stopped : Pos (d - 1) → Bool),
        StopOK L b T0 stopped → ∀ (st : Pos (d - 1) → Bool) (J : ℕ → Fin (d - 1 + 1))
        (σ : Pos (d - 1) → Bool),
        SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
        |tv (actT b T0 stopped st) σ [] -
            tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN (d - 1)) []| ≤
          C / Real.sqrt b * dpow (d - 1) (alphaK5T d εT * (la L (lamK ω g Bbuf) : ℝ)) := by
  have h : 2 ≤ d ∧ 0 < εT := ⟨hd, hε⟩
  have hex := SC.Proj.k5_chain (n := d - 1) (two_le_pred_succ h.1) (alphaK5T d εT)
    (alpha_lt_one h.2 h.1)
  have hs := Classical.choose_spec (Classical.choose_spec hex)
  refine ⟨Classical.choose hex, hs.1, fun b hb => hs.2.2 b ?_⟩
  have : bblkT d εT = max 2 (max (b5T d εT h) (max (b6T d εT h) (bChT d εT h))) := by
    unfold bblkT; rw [dif_pos h]
  have : bChT d εT h ≤ b := by omega
  exact this

/-- (K0-4) `blocks_spec`: the conjunction of K0-4a..d at `alphaK5T` (`SCProjFinal.lean:389, 467, 705`). -/
theorem blocks_spec {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) :
    (1 ≤ LblkT d εT ∧ 2 ≤ bblkT d εT) ∧
    (∀ L : ℕ, LblkT d εT ≤ L → ∀ b : ℕ, bblkT d εT ≤ b →
      ∀ (Bbuf : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 → ∀ (g : ℕ) (T0 : PTree (d - 1))
        (stopped : Pos (d - 1) → Bool),
        StopOK L b T0 stopped → ∀ (st : Pos (d - 1) → Bool) (J : ℕ → Fin (d - 1 + 1)) (σu : Bool)
        (σ : Pos (d - 1) → Bool),
        |k4U L b Bbuf ω g T0 J (fun p => stopped p = true) (actT b T0 stopped st)
            (isRegOf L b T0 stopped) σu σ| ≤
          CK5 (d - 1) L Bbuf * dpow (d - 1) (alphaK5T d εT * (1 - ω) * g)) ∧
    (∀ L : ℕ, LblkT d εT ≤ L → ∀ b : ℕ, bblkT d εT ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6All (d - 1) (alphaK5T d εT) L b C) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, bblkT d εT ≤ b →
      ∀ (L Bbuf : ℕ), 1 ≤ L → ∀ (ω : ℝ) (g : ℕ) (T0 : PTree (d - 1))
        (stopped : Pos (d - 1) → Bool),
        StopOK L b T0 stopped → ∀ (st : Pos (d - 1) → Bool) (J : ℕ → Fin (d - 1 + 1))
        (σ : Pos (d - 1) → Bool),
        SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
        |tv (actT b T0 stopped st) σ [] -
            tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN (d - 1)) []| ≤
          C / Real.sqrt b * dpow (d - 1) (alphaK5T d εT * (la L (lamK ω g Bbuf) : ℝ))) :=
  ⟨blocks_pos d εT, blocks_spec_k5 hd hε, blocks_spec_k6 hd hε, blocks_spec_chain hd hε⟩

/-- (K0-5) the gap facts `6 ≤ g`, `4B_buf+4 < g`, `B_last+1 ≤ D_c`, `B_last+D_c ≤ B_buf` (PARAMS-SC rows 47, 51). -/
theorem gap_facts (d : ℕ) (εT : ℝ) :
    6 ≤ gT d εT ∧ 4 * BbufT d εT + 4 < gT d εT ∧ BlastT d εT + 1 ≤ DcT d εT ∧
      BlastT d εT + DcT d εT ≤ BbufT d εT := by
  simp only [gT, BbufT, DcT]
  omega

/-- `BlastT` is the closed form `4(L+b+1)` (PARAMS-SC row 46a). -/
theorem BlastT_eq (d : ℕ) (εT : ℝ) : BlastT d εT = 4 * (LblkT d εT + bblkT d εT + 1) := rfl

/-- `τ ≤ 1` (PARAMS-SC row 49). -/
theorem tauZ5T_le_one (d : ℕ) (εT : ℝ) : tauZ5T d εT ≤ 1 := min_le_left _ _

/-- `τ > 0` exactly when `d^{L_blk/4} > 2` (the row-49 condition `(1+τ)d^{-L/4} ≤ 1/2` is then solvable). -/
theorem tauZ5T_pos_iff (d : ℕ) (εT : ℝ) :
    0 < tauZ5T d εT ↔ 2 < (d : ℝ) ^ ((1 / 4 : ℝ) * (LblkT d εT : ℝ)) := by
  unfold tauZ5T
  constructor
  · intro h
    have := lt_of_lt_of_le h (min_le_right _ _)
    linarith
  · intro h
    exact lt_min (by norm_num) (by linarith)

/-- The row-49 inequality `(1+τ) d^{-L_blk/4} ≤ 1/2` (PARAMS-SC row 49; meaningful when `τ > 0`). -/
theorem tauZ5T_row49 {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) :
    (1 + tauZ5T d εT) * (d : ℝ) ^ (-((1 / 4 : ℝ) * (LblkT d εT : ℝ))) ≤ 1 / 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set P := (d : ℝ) ^ ((1 / 4 : ℝ) * (LblkT d εT : ℝ)) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hdpos _
  have hneg : (d : ℝ) ^ (-((1 / 4 : ℝ) * (LblkT d εT : ℝ))) = P⁻¹ := by
    rw [Real.rpow_neg hdpos.le]
  rw [hneg]
  have hle : 1 + tauZ5T d εT ≤ P / 2 := by
    have := min_le_right (1 : ℝ) (P / 2 - 1)
    unfold tauZ5T at *
    linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hPpos]
  linarith

end CritFPTAS.ConcreteCA1.L
