import CritFPTAS.ConcreteCA1L_K0
import CritFPTAS.SCWordsFinal
import CritFPTAS.SCStopsDefs
import CritFPTAS.RD4LDefs
import CritFPTAS.RD12LDefs

/-!
# CA-1 node K: the three constant records `K2TrueAt`, `CTrueAt` and their ingredients

Node K of `reports/CA1-DEFS-plan.md` (§0.1 table "K", §2 N2). Every constant is a function of the degree `d` and
the target loss `εT > 0` (decision J4b, plan §0.3), built on node K0 (`ConcreteCA1L_K0.lean`).
Existentially produced constants are explicit `Classical.choose` terms of root theorems (rule (R-b)):
`w4L`, `w4C` (`SC.Words.w4_uniform`, `SCWordsFinal.lean:666`), `KWT` (`SC.Words.w3_forall`, `:515`),
`M20At` (`SCAn.A20.a20Dens_nonneg`, `SCAnA20.lean:261`). Reused closed forms: `RD4L.Ccode` (`RD4LDefs.lean:412`),
`RD12L.w3CW` (`RD12LDefs.lean:175`), `SC.Proj.CK5` (`SCProjDefs.lean:383`), `SC.Phi.N2.{hStep, thBump, M0}`
(`d6phi2N_ok_satisfiable.lean:27–33`).

Decisions recorded in the node report:
* `codeR0T d := 2` is d-only (planned type `ℕ → ℕ`): the read charge is the letter count of a step-by-step read
  description over the fixed alphabet `codeAT d` (`proof/shortening.md:147`: "the center is within `O(l)` graph
  steps and each description has `O(l)` letters"), so the block-dependent window `2R + O(1)`
  (`proof/shortening.md:143`) is paid in the charge, i.e. in the free `C0` of `ReadChargeCode`, not in `R₀`.
  The plan's formula `2·D_c + 2` would need the loss (`DcT` depends on `εT`).
* `Krun := 1`: the root (R-W3-1) bound `SC.Words.run_ratio_bound` has prefactor `1` (`SCWordsFinal.lean:655`).
* (K-4) `1 < rHol` is proved under `2 < d^{LblkT/4}`, hence whenever `8 ≤ LblkT` or `17 ≤ d`; the unconditional
  form needs the staged K0 patch `LblkT := max 8 …` (`staged/ca1-K/`), since K0's `LblkT` is a `Classical.choose`.
-/

noncomputable section

namespace CritFPTAS.ConcreteCA1.L

open CritFPTAS.ConcreteA (RawConst RestConst RawFam)

/-! ## Code parameters and the tag constant -/

/-- The span constant `C_d = 4(d+1)` of `c1WL ≥ C_d + g` (PARAMS-SC row 52; `proof/pivots.md:127`). -/
def cSpanT (d : ℕ) : ℕ := 4 * (d + 1)

/-- (Z12) code base `A = (d+2)^2` (reads of charge `ℓ` per issuer `≤ A^ℓ`; `proof/shortening.md:149`). -/
def codeAT (d : ℕ) : ℕ := (d + 2) ^ 2

/-- (Z12) read radius per unit charge `R₀ = 2` (charge = letters of a stepwise description; `proof/shortening.md:147`). -/
def codeR0T (_d : ℕ) : ℕ := 2

/-- (Z12) labels per vertex `ρ₀ = 2` (`emit ≤ 2`, `LocalPrices.emit`; `proof/shortening.md:149`). -/
def codeRho0T (_d : ℕ) : ℕ := 2

/-- The tag constant `C_tag = 3(d+2) d^{D_c}` (PARAMS-SC row 58; `Probe2A6A4R18.lean:395`). -/
def CtagT (d : ℕ) (εT : ℝ) : ℝ := 3 * ((d : ℝ) + 2) * (d : ℝ) ^ (DcT d εT)

/-- The (A20) loss `ε0 = εT / (2 C_tag)`, so `ε0 C_tag = εT/2` (PARAMS-SC row 58; `proof/cover.md:48`). -/
def eps0At (d : ℕ) (εT : ℝ) : ℝ := εT / (2 * CtagT d εT)

/-- The (A20) truncation degree from A20-POS (`SCAnA20.lean:261`; `proof/cover.md:48`); fallback `N2.M0`. -/
def M20At (ε0 : ℝ) : ℕ :=
  if h : 0 < ε0 then Classical.choose (SCAn.A20.a20Dens_nonneg (ε := ε0) h) else SC.Phi.N2.M0

/-- Auxiliary degree bound `C_aux = ⌈C_tag⌉ + 4`, provisional monotone (`proof/packets.md:27`). -/
def CauxT (d : ℕ) (εT : ℝ) : ℕ := ⌈CtagT d εT⌉₊ + 4

/-! ## (W4) block length and constant (rule (R-b)) -/

/-- (W4) block length `L₀` of `SC.Words.w4_uniform` (`SCWordsFinal.lean:666`; `proof/words.md:43`); fallback `1`. -/
def w4L (d : ℕ) : ℕ := if hd : 2 ≤ d then Classical.choose (SC.Words.w4_uniform hd) else 1

/-- `w4L d` is at least the `L₀` of `w4_uniform` (`SCWordsFinal.lean:666`). -/
theorem w4L_ge {d : ℕ} (hd : 2 ≤ d) : Classical.choose (SC.Words.w4_uniform hd) ≤ w4L d := by
  unfold w4L; rw [dif_pos hd]

/-- (W4) constant `C` of `w4_uniform` at `L := w4L d` (`SCWordsFinal.lean:666`; `proof/words.md:36`); fallback `1`. -/
def w4C (d : ℕ) : ℝ :=
  if hd : 2 ≤ d then
    Classical.choose (Classical.choose_spec (SC.Words.w4_uniform hd) (w4L d) (w4L_ge hd))
  else 1

/-- (W4) at `w4L d` with constant `w4C d`: the decomposition and the uniform bound (`SCWordsFinal.lean:666`). -/
theorem w4C_spec {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ w4C d ∧
      ∀ (m : ℕ) (D : Finset (ℕ × ℕ)) (W : SC.Words.Cat.CatΩ d m D → ℝ), SC.Words.Cat.MeanZero d m D W →
        W = ∑ v ∈ SC.Words.Cat.catFree d m D,
            (SC.Words.Cat.w4dec d m D (w4L d) W v -
              SC.Words.Cat.catP d m D v (SC.Words.Cat.w4dec d m D (w4L d) W v)) ∧
        ∀ v : ℕ × ℕ, ‖SC.Words.Cat.w4dec d m D (w4L d) W v‖ ≤ w4C d * ‖W‖ := by
  have hs := Classical.choose_spec (Classical.choose_spec (SC.Words.w4_uniform hd) (w4L d) (w4L_ge hd))
  have he : w4C d =
      Classical.choose (Classical.choose_spec (SC.Words.w4_uniform hd) (w4L d) (w4L_ge hd)) := by
    unfold w4C; rw [dif_pos hd]
  rw [he]
  exact hs

theorem w4C_nonneg (d : ℕ) : 0 ≤ w4C d := by
  by_cases hd : 2 ≤ d
  · exact (w4C_spec hd).1
  · unfold w4C; rw [dif_neg hd]; norm_num

/-! ## The D6 constants `K2TrueAt` -/

theorem two_le_gT (d : ℕ) (εT : ℝ) : 2 ≤ gT d εT := by
  have := (gap_facts d εT).1; omega

/-- **The D6 constants at target loss `εT`** (plan §0.1 table "K"; `SCPhi2Const.lean:59`). -/
def K2TrueAt (d : ℕ) (εT : ℝ) : SC.Phi.PhiConst2 where
  g := gT d εT
  Bbuf := BbufT d εT
  Blast := BlastT d εT
  Dc := DcT d εT
  c1WL := cSpanT d + gT d εT
  Hc := 0
  ε0 := eps0At d εT
  M20 := M20At (eps0At d εT)
  Lblk := LblkT d εT
  bblk := bblkT d εT
  deltaZ1 := deltaT d εT
  omegaK4 := omegaT d εT
  epsZ12 := 1
  CZ12 := RD4L.Ccode d (codeAT d) (codeR0T d) (codeRho0T d)
  KmarkB21 := 1
  Caux := CauxT d εT
  hProm := SC.Phi.N2.hStep
  thDens := SC.Phi.N2.thBump.normed MeasureTheory.volume

/-! ## The (W3) constant and `CTrueAt` -/

/-- The (R-W3-1) run constant `Krun = 1`, the prefactor of `SC.Words.run_ratio_bound` (`SCWordsFinal.lean:655`). -/
def KrunT : ℝ := 1

/-- `Krun` dominates the integrated run factor: `0 ≤ runRatio β ≤ Krun · θ^{|β|}` (`SCWordsFinal.lean:655`). -/
theorem KrunT_spec {d : ℕ} (hd : 2 ≤ d) (β : List Bool) :
    0 ≤ SC.Words.runRatio d β ∧ SC.Words.runRatio d β ≤ KrunT * thetaW d ^ β.length := by
  rw [KrunT, one_mul]; exact SC.Words.run_ratio_bound hd β

/-- The (W3) constant `K_W` of `SC.Words.w3_forall` at `g = gT`, `c₁ = c1WL` (`SCWordsFinal.lean:515`); fallback `1`. -/
def KWT (d : ℕ) (εT : ℝ) : ℝ :=
  if hd : 2 ≤ d then
    Classical.choose (SC.Words.w3_forall (d := d) (g := gT d εT) (c₁ := cSpanT d + gT d εT) hd (two_le_gT d εT))
  else 1

theorem KWT_spec {d : ℕ} (εT : ℝ) (hd : 2 ≤ d) :
    KWT d εT = Classical.choose (SC.Words.w3_forall (d := d) (g := gT d εT) (c₁ := cSpanT d + gT d εT) hd
      (two_le_gT d εT)) := by
  unfold KWT; rw [dif_pos hd]

theorem one_le_KWT (d : ℕ) (εT : ℝ) : 1 ≤ KWT d εT := by
  by_cases hd : 2 ≤ d
  · rw [KWT_spec εT hd]
    exact (Classical.choose_spec (SC.Words.w3_forall (d := d) (g := gT d εT) (c₁ := cSpanT d + gT d εT) hd
      (two_le_gT d εT))).1
  · unfold KWT; rw [dif_neg hd]

/-- **The raw A-constants at target loss `εT`** (plan §0.1 table "CTrueAt"; `ConcreteADefs.lean:77`). -/
def CTrueAt (d : ℕ) (εT : ℝ) : RawConst where
  K2 := K2TrueAt d εT
  rHol := 1 + tauZ5T d εT
  Wmax := 1
  Bmax := 1
  CW := fun ε => RD12L.w3CW (KWT d εT) (min (ε / 2) 1) (w4C d * ((d : ℝ) + 2)) (2 * (d : ℝ)) KrunT
  ηW := fun ε => min (ε / 2) 1
  Cpr := fun _ => 2 ^ d
  CU := fun _ => SC.Proj.CK5 (d - 1) (LblkT d εT) (BbufT d εT)
  ε₁ := fun ε => 3 * ε / 4
  εA := fun _ => eps0At d εT
  Ctag := fun _ => CtagT d εT
  εZ := fun _ => 1
  Cside := fun _ => 4 * (d : ℝ)
  p12 := fun _ => 3

/-! ## Sanity lemmas -/

/-- `C_U` is the (K5) prefactor `C_α = 2 d^{L+4B_buf+5}` (PARAMS-SC row 47d; `SCProjDefs.lean:383`). -/
theorem CU_eq {d : ℕ} (hd : 1 ≤ d) (εT ε : ℝ) :
    (CTrueAt d εT).CU ε = 2 * (d : ℝ) ^ (LblkT d εT + 4 * BbufT d εT + 5) := by
  show SC.Proj.CK5 (d - 1) (LblkT d εT) (BbufT d εT) = _
  unfold SC.Proj.CK5
  rw [Nat.sub_add_cancel hd]

theorem CtagT_pos {d : ℕ} (hd : 1 ≤ d) (εT : ℝ) : 0 < CtagT d εT := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold CtagT; positivity

theorem eps0At_pos {d : ℕ} {εT : ℝ} (hd : 1 ≤ d) (hε : 0 < εT) : 0 < eps0At d εT := by
  have := CtagT_pos hd εT
  unfold eps0At; positivity

/-- (K-3) `ε0 C_tag = εT/2` (PARAMS-SC row 58), for `d ≥ 1` (at `d = 0`, `C_tag = 0`). -/
theorem ctag_eps0 {d : ℕ} (hd : 1 ≤ d) (εT : ℝ) : eps0At d εT * CtagT d εT = εT / 2 := by
  have := (CtagT_pos hd εT).ne'
  unfold eps0At; field_simp

/-- A20-POS at `M20At ε0` and every larger degree (`SCAnA20.lean:261`). -/
theorem M20At_spec {ε0 : ℝ} (h : 0 < ε0) :
    ∀ M : ℕ, M20At ε0 ≤ M → ∀ u v : ℝ, 0 ≤ SCAn.A20.a20Dens ε0 (SCAn.A20.a20C ε0) M u v := by
  have hs := Classical.choose_spec (SCAn.A20.a20Dens_nonneg (ε := ε0) h)
  have he : M20At ε0 = Classical.choose (SCAn.A20.a20Dens_nonneg (ε := ε0) h) := by
    unfold M20At; rw [dif_pos h]
  rw [he]; exact hs

theorem Ccode_nonneg (d A R0 ρ0 : ℕ) : 0 ≤ RD4L.Ccode d A R0 ρ0 := by
  unfold RD4L.Ccode
  have h1 : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)])
  have h2 : 0 ≤ Real.log ((ρ0 : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg ρ0 : (0 : ℝ) ≤ ρ0)])
  have h3 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have h4 : (0 : ℝ) ≤ (R0 : ℝ) + 1 := by positivity
  nlinarith [mul_nonneg h4 h3]

/-- (K-1) `K2TrueAt d εT` satisfies `PhiConst2.Ok` (`SCPhi2Const.lean:125`): non-vacuity of the constants. -/
theorem K2TrueAt_ok {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) : (K2TrueAt d εT).Ok := by
  have hgap := gap_facts d εT
  have hK0 := SC.Phi.N2.K0_ok
  refine ⟨⟨hgap.1, hgap.2.1, by show 1 ≤ DcT d εT; unfold DcT; omega, hgap.2.2.2,
      eps0At_pos (by omega) hε⟩,
    (blocks_pos d εT).1, le_rfl, paramOK_T hd hε, one_pos, Ccode_nonneg _ _ _ _,
    hK0.2.2.2.2.2.2.1, hK0.2.2.2.2.2.2.2.1, hK0.2.2.2.2.2.2.2.2.1, hK0.2.2.2.2.2.2.2.2.2.1,
    hK0.2.2.2.2.2.2.2.2.2.2.1, hK0.2.2.2.2.2.2.2.2.2.2.2.1, hK0.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, hgap.2.2.1⟩
  exact M20At_spec (eps0At_pos (by omega) hε) _ le_rfl

/-- With K-1, the normalized D6 constants are the true ones (no fallback to `N2.K0`; `ConcreteADefs.lean:101`). -/
theorem K2N_true {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) : (CTrueAt d εT).K2N = K2TrueAt d εT :=
  RawConst.K2N_eq _ (K2TrueAt_ok hd hε)

theorem one_le_CW {d : ℕ} (εT : ℝ) {ε : ℝ} (hε : 0 < ε) : 1 ≤ (CTrueAt d εT).CW ε := by
  show 1 ≤ RD12L.w3CW (KWT d εT) (min (ε / 2) 1) (w4C d * ((d : ℝ) + 2)) (2 * (d : ℝ)) KrunT
  unfold RD12L.w3CW KrunT
  have hη0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have hη1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have hp : min (ε / 2) 1 ^ 5 ≤ 1 := pow_le_one₀ hη0.le hη1
  have hp0 : 0 < min (ε / 2) 1 ^ 5 := pow_pos hη0 5
  have hK := one_le_KWT d εT
  have h1 : 1 ≤ KWT d εT / min (ε / 2) 1 ^ 5 := by
    rw [le_div_iff₀ hp0]; nlinarith
  have h2 : (1 : ℝ) ≤ max 1 (w4C d * ((d : ℝ) + 2) * (2 * (d : ℝ)) ^ 2 * 1 ^ 4) := le_max_left _ _
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-- The normalizers of `ConcreteADefs.lean:117–153` are the identity on `CTrueAt` for `ε ≥ εT` (J6 guard). -/
theorem normalizers_id {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) {ε : ℝ} (hεε : εT ≤ ε) :
    (CTrueAt d εT).CWN ε = (CTrueAt d εT).CW ε ∧ (CTrueAt d εT).CprN ε = (CTrueAt d εT).Cpr ε ∧
      (CTrueAt d εT).CUN ε = (CTrueAt d εT).CU ε ∧ (CTrueAt d εT).εAN ε = (CTrueAt d εT).εA ε ∧
      (CTrueAt d εT).εZN ε = (CTrueAt d εT).εZ ε ∧ (CTrueAt d εT).CsideN ε = (CTrueAt d εT).Cside ε ∧
      (CTrueAt d εT).ηWN ε = (CTrueAt d εT).ηW ε ∧ (CTrueAt d εT).ε₁N ε = (CTrueAt d εT).ε₁ ε ∧
      (CTrueAt d εT).CtagN ε = (CTrueAt d εT).Ctag ε := by
  have hε' : 0 < ε := lt_of_lt_of_le hε hεε
  have hd1 : 1 ≤ d := by omega
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 := (eps0At_pos hd1 hε).le
  have hCU : 0 ≤ SC.Proj.CK5 (d - 1) (LblkT d εT) (BbufT d εT) := by unfold SC.Proj.CK5; positivity
  have hεAN : (CTrueAt d εT).εAN ε = eps0At d εT := max_eq_right he0
  refine ⟨max_eq_right (one_le_CW εT hε'),
    max_eq_right (show (1 : ℝ) ≤ 2 ^ d from one_le_pow₀ (by norm_num)), max_eq_right hCU,
    hεAN, max_eq_right (show (0 : ℝ) ≤ 1 from zero_le_one),
    max_eq_right (show (0 : ℝ) ≤ 4 * (d : ℝ) by positivity), ?_, ?_, ?_⟩
  · show min (min (ε / 2) 1) (3 * ε / 4) = min (ε / 2) 1
    exact min_eq_left (le_trans (min_le_left _ _) (by linarith))
  · show min (3 * ε / 4) (3 * ε / 4) = 3 * ε / 4
    exact min_self _
  · unfold RawConst.CtagN
    rw [if_pos]
    rw [hεAN]
    show eps0At d εT * CtagT d εT ≤ ε / 2
    rw [ctag_eps0 hd1]; linarith

/-- (K-2) the nine `RD12ConstOK4` clauses (`ReadoutAsm4Defs.lean:263`) at `CTrueAt`'s normalized functions,
for every loss `ε ≥ εT`. -/
theorem rd12_budget {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) : ∀ ε : ℝ, εT ≤ ε →
    1 ≤ (CTrueAt d εT).CWN ε ∧ 1 ≤ (CTrueAt d εT).CprN ε ∧ 0 ≤ (CTrueAt d εT).CUN ε ∧
      0 ≤ (CTrueAt d εT).εAN ε ∧ 0 ≤ (CTrueAt d εT).εZN ε ∧ 0 ≤ (CTrueAt d εT).CsideN ε ∧
      (CTrueAt d εT).ηWN ε + ε / 4 ≤ ε ∧ (CTrueAt d εT).ε₁N ε + ε / 4 ≤ ε ∧
      (CTrueAt d εT).εAN ε * (CTrueAt d εT).CtagN ε ≤ ε / 2 := by
  intro ε hεε
  have hε' : 0 < ε := lt_of_lt_of_le hε hεε
  obtain ⟨-, -, -, hA, -, -, hη, h1, hT⟩ := normalizers_id hd hε hεε
  refine ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    le_max_left _ _, ?_, ?_, ?_⟩
  · rw [hη]; show min (ε / 2) 1 + ε / 4 ≤ ε
    have := min_le_left (ε / 2) 1; linarith
  · rw [h1]; show 3 * ε / 4 + ε / 4 ≤ ε
    linarith
  · rw [hA, hT]; show eps0At d εT * CtagT d εT ≤ ε / 2
    rw [ctag_eps0 (by omega)]; linarith

/-- (K-2, family form) `RD12ConstOK4` holds at every `famOf4` built on `CTrueAt d εT`, for every `ε ≥ εT`. -/
theorem rd12ConstOK4_true {d m : ℕ} {Qd : AH.Quadrature d m} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT)
    (D : RestConst) (raw : RawFam (CTrueAt d εT) d m) (rest : ConcreteA4.RestFam4 (CTrueAt d εT) hd raw)
    (ε : ℝ) (hεε : εT ≤ ε) :
    ReadoutAsm4.RD12ConstOK4 (ConcreteA4.famOf4 (Qd := Qd) hd (CTrueAt d εT) D raw rest) ε :=
  rd12_budget hd hε ε hεε

/-- The `U5StaticStmt` side condition (`SCStopsDefs.lean:583`) at `ε₁N ε` for every `ε ≥ 2εT/3` (J4b guard). -/
theorem u5_side_eps1 {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hε : 0 < εT) {ε : ℝ} (hεε : 2 * εT / 3 ≤ ε) :
    (1 - alphaK5T d εT * (1 - omegaT d εT)) * Real.log d ≤ (CTrueAt d εT).ε₁N ε := by
  have h := u5_side hd hε
  show _ ≤ min (3 * ε / 4) (3 * ε / 4)
  rw [min_self]; linarith

/-- (K-4, conditional) `1 < rHol` iff `2 < d^{LblkT/4}`, i.e. iff `tauZ5T > 0` (PARAMS-SC row 49). -/
theorem rHol_gt_one_iff (d : ℕ) (εT : ℝ) :
    1 < (CTrueAt d εT).rHol ↔ 2 < (d : ℝ) ^ ((1 / 4 : ℝ) * (LblkT d εT : ℝ)) := by
  rw [← tauZ5T_pos_iff]
  show 1 < 1 + tauZ5T d εT ↔ _
  constructor <;> intro h <;> linarith

/-- (K-4) `1 < rHol` under the (Z5) solvability condition `2 < d^{LblkT/4}` (PARAMS-SC row 49). -/
theorem rHol_gt_one {d : ℕ} {εT : ℝ} (h : 2 < (d : ℝ) ^ ((1 / 4 : ℝ) * (LblkT d εT : ℝ))) :
    1 < (CTrueAt d εT).rHol := (rHol_gt_one_iff d εT).2 h

/-- `d^{L/4} ≥ d^{L₀/4}` for `d ≥ 1`, `L₀ ≤ L`. -/
private theorem rpow_quarter_mono {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hab : a ≤ b) :
    (d : ℝ) ^ ((1 / 4 : ℝ) * a) ≤ (d : ℝ) ^ ((1 / 4 : ℝ) * b) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by linarith)

/-- (K-4) `1 < rHol` whenever `LblkT ≥ 8` (then `d^{L/4} ≥ d² ≥ 4`); the K0 patch that makes K-4 unconditional. -/
theorem rHol_gt_one_of_L8 {d : ℕ} {εT : ℝ} (hd : 2 ≤ d) (hL : 8 ≤ LblkT d εT) : 1 < (CTrueAt d εT).rHol := by
  apply rHol_gt_one
  have hm := rpow_quarter_mono (d := d) (by omega) (a := 8) (b := (LblkT d εT : ℝ)) (by exact_mod_cast hL)
  have h2 : (d : ℝ) ^ ((1 / 4 : ℝ) * 8) = (d : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : (4 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by nlinarith
  rw [h2] at hm
  linarith

/-- (K-4) `1 < rHol` for every `d ≥ 17` (then `d^{L/4} ≥ d^{1/4} > 2`, since `LblkT ≥ 1`). -/
theorem rHol_gt_one_of_17 {d : ℕ} {εT : ℝ} (hd : 17 ≤ d) : 1 < (CTrueAt d εT).rHol := by
  apply rHol_gt_one
  have hm := rpow_quarter_mono (d := d) (by omega) (a := 1) (b := (LblkT d εT : ℝ))
    (by exact_mod_cast (blocks_pos d εT).1)
  have hdpos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set x := (d : ℝ) ^ ((1 / 4 : ℝ) * 1) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hdpos _
  have hx4 : x ^ (4 : ℕ) = d := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hdpos]; norm_num
  have hd17 : (17 : ℝ) ≤ d := by exact_mod_cast hd
  have : 2 < x := by
    by_contra hc
    rw [not_lt] at hc
    have : x ^ (4 : ℕ) ≤ 2 ^ (4 : ℕ) := pow_le_pow_left₀ hx0 hc 4
    rw [hx4] at this; norm_num at this; linarith
  linarith

/-- (K-5) the `TgtZ12Record` binder `Ccode … ≤ CZ12` (`RD4V4Defs.lean:529`). -/
theorem CZ12_ge (d : ℕ) (εT : ℝ) :
    RD4L.Ccode d (codeAT d) (codeR0T d) (codeRho0T d) ≤ (K2TrueAt d εT).CZ12 := le_rfl

/-- `C_tag ≤ C_aux` (the provisional `C_aux` dominates the tag constant; `proof/packets.md:27`). -/
theorem CtagT_le_CauxT (d : ℕ) (εT : ℝ) : CtagT d εT ≤ (CauxT d εT : ℝ) := by
  unfold CauxT
  have := Nat.le_ceil (CtagT d εT)
  push_cast; linarith

end CritFPTAS.ConcreteCA1.L
