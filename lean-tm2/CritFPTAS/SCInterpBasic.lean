import CritFPTAS.SCInterpDefs

/-!
# SC-INTERP (obligation `scinterp`): proved lemmas, proved nodes and the proved assembly

Design report: `formalization/reports/SCINTERP-design.md`. Imports only the sorry-free
`SCInterpDefs`. Everything here is proved (no `sorry`).

* `augLiveSum_eq` — `AH.augLiveSum P Qd F t = augLiveAt P Qd t (F t)` (definitional).
* `evalC2_Hpoly` — **[HEVAL]** `H(x,w) = Hlab(slotLab x w)`: the polynomial `AH.Hpoly` of (I1)
  evaluated at complex `(x,w)` is `Hlab` at the slot labels `u_i(x,w)` (`interpolation.md:14,19`).
* `wpre_self` — the full prefix of a word is the word (`SCGreen.wpre w N le_rfl = w`).
* `labFC_ofReal` — the complex exterior function at real labels is `SCScores.labF`.
* `i2Hyp_of_parts` — **the proved assembly** `XTubeStmt ∧ WDiskStmt ⇒ AH.I2Hyp` (common damping, the
  smaller radius, the larger exponent).
* `i8c_of_i8` — **[I8C]** polarization: the real three-direction form of (I8) gives the complex span
  form with constant `12C` (`interpolation.md:161`, "By polarization (I8) also controls the quadratic
  term in (I7) with any bounded complex coefficients on this span").
* non-vacuity facts: `ordRoots_subset`, `ordSep_subset`, `ordFar_subset`, `farFromD_ordFar` (the
  selection of `interpolation.md:143` satisfies SPARSE-CORE's hypothesis `FarFromD`),
  `pinGlue_mem_cube`, `isHardLabel_pinGlue`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp

open Finset AH MvPolynomial

section basic

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- **[HEVAL]** `H(x,w) = Hlab(slotLab x w)` (`interpolation.md:14,19–22`). -/
theorem evalC2_Hpoly {m : ℕ} (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ}
    (w : Word d t) (ρ : Fin t → Fin m) (x y : ℂ) :
    evalC2 x y (Hpoly P Qd Dp rb bexp t w ρ) = Hlab P Dp rb bexp w (slotLab Qd w ρ x y) := by
  unfold evalC2 Hpoly Hlab slotLab dirDs dirEs
  split_ifs with h
  · simp only [map_mul, map_sum, map_prod, map_add, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Complex.coe_algebraMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast
    refine congrArg (fun z : ℂ => (_ : ℂ) * z) ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    refine congrArg (fun z : ℂ => (_ : ℂ) * z) ?_
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun s _ => ?_
    ring
  · simp

end basic

section fintype

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `augLiveSum` at level `t` is `augLiveAt` of the level-`t` slice. -/
theorem augLiveSum_eq {m : ℕ} (Qd : Quadrature d m) (F : AugFn d m) (t : ℕ) :
    augLiveSum P Qd F t = augLiveAt P Qd t (F t) := rfl

/-- The complex exterior function at real labels is `SCScores.labF`. -/
theorem labFC_ofReal (l : List V) (u : V → ℝ) :
    labFC P l (fun i => (u i : ℂ)) = ((SCScores.labF P l u : ℝ) : ℂ) := by
  rw [SCScores.labF_eq_maEval]
  unfold labFC maEvalC SCScores.maEval
  push_cast
  rfl

theorem ordRoots_subset {t : ℕ} (w : Word d t) :
    ordRoots P w ⊆ SCForest.exX P (SCGreen.barePath P w) := filter_subset _ _

theorem ordSep_subset {t : ℕ} (w : Word d t) : ordSep P w ⊆ ordRoots P w := inter_subset_left

theorem ordFar_subset {t : ℕ} (w : Word d t) (par : V → Option V) (L : ℕ) :
    ordFar P w par L ⊆ ordRoots P w := filter_subset _ _

/-- The selection of `interpolation.md:143` satisfies SPARSE-CORE's hypothesis `FarFromD`. -/
theorem farFromD_ordFar {t : ℕ} (w : Word d t) (par : V → Option V) (L : ℕ) :
    SCSparse.FarFromD (SCForest.exH P (SCGreen.barePath P w))
      (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) par L) (ordFar P w par L) := by
  intro i hi z hz
  exact (mem_filter.1 hi).2 z hz

end fintype

/-- `pinGlue` of `[0,1]`-labels lies in the cube. -/
theorem pinGlue_mem_cube {V : Type*} [DecidableEq V] (X Y : Finset V) (u : V → ℝ) (U : Finset V)
    (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1) : pinGlue Y u U ∈ SCScores.cube X := by
  intro i _
  unfold pinGlue
  split_ifs with h1 h2
  · exact hu i h1
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Marks glued with pins are zero-one labels (the hard labels of (I5)). -/
theorem isHardLabel_pinGlue {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (Y : Finset V) (u : V → ℝ) (U : Finset V)
    (hu : ∀ i ∈ Y, u i = 0 ∨ u i = 1) : SCClkHard.IsHardLabel P l (pinGlue Y u U) := by
  intro i _
  unfold pinGlue
  split_ifs with h1 h2
  · exact hu i h1
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The full prefix of a word is the word. -/
theorem wpre_self {d N : ℕ} (w : Word d N) : SCGreen.wpre w N le_rfl = w := by
  funext i
  unfold SCGreen.wpre
  congr 1
  ext
  simp


/-! ## The bare data depend only on the chosen slots (non-vacuity of `YselOK`) -/

section chosen

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem chosenSeq_tail {t : ℕ} {w w' : Word d (t + 1)} (h : chosenSeq w = chosenSeq w') :
    chosenSeq (Fin.tail w) = chosenSeq (Fin.tail w') := by
  funext j
  exact congrFun h j.succ

/-- The bare run depends only on the chosen slots (`bareStep` reads only the selected slot). -/
theorem bareRun_congr : ∀ {t : ℕ} {w w' : Word d t}, chosenSeq w = chosenSeq w' →
    P.bareRun w = P.bareRun w'
  | 0, _, _, _ => rfl
  | t + 1, w, w', h => by
    simp only [DirectedProblem.bareRun]
    rw [bareRun_congr (chosenSeq_tail h)]
    have h0 : (w 0).1 (w 0).2 = (w' 0).1 (w' 0).2 := congrFun h 0
    congr 1
    funext bs
    unfold DirectedProblem.bareStep
    rw [h0]

theorem barePath_congr : ∀ {t : ℕ} {w w' : Word d t}, chosenSeq w = chosenSeq w' →
    SCGreen.barePath P w = SCGreen.barePath P w'
  | 0, _, _, _ => rfl
  | t + 1, w, w', h => by
    simp only [SCGreen.barePath]
    rw [bareRun_congr P h, barePath_congr (chosenSeq_tail h)]

theorem stepHist_bareRun_congr : ∀ {t : ℕ} {w w' : Word d t} (j : Fin t),
    chosenSeq w = chosenSeq w' →
    P.bareRun (stepHist t w j).2 = P.bareRun (stepHist t w' j).2
  | 0, _, _, j, _ => j.elim0
  | t + 1, w, w', j, h => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [stepHist_zero]
      exact bareRun_congr P (chosenSeq_tail h)
    · simp only [stepHist_succ]
      exact stepHist_bareRun_congr j' (chosenSeq_tail h)

theorem bareAt_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t) :
    bareAt P w k = bareAt P w' k :=
  stepHist_bareRun_congr P (Fin.rev k) h

theorem slotAt_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t)
    (s : Fin d) : slotAt P w k s = slotAt P w' k s := by
  unfold slotAt
  rw [bareAt_congr P h k]

theorem sideSlots_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') (k : Fin t) :
    sideSlots (letterAt w k) = sideSlots (letterAt w' k) := by
  unfold sideSlots letterAt
  have : (w (Fin.rev k)).1 (w (Fin.rev k)).2 = (w' (Fin.rev k)).1 (w' (Fin.rev k)).2 :=
    congrFun h (Fin.rev k)
  rw [this]

end chosen

section chosenF

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The ordinary roots depend only on the chosen slots (hence on the bare site path). -/
theorem ordRoots_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    ordRoots P w = ordRoots P w' := by
  have hsl : ∀ k v, slotsTo P w k v = slotsTo P w' k v := fun k v => by
    unfold slotsTo
    rw [sideSlots_congr h k]
    exact Finset.filter_congr fun s _ => by rw [slotAt_congr P h k s]
  have hac : ∀ v, addrCount P w v = addrCount P w' v := fun v => by
    unfold addrCount
    exact Finset.sum_congr rfl fun k _ => by rw [hsl k v]
  have hterm : termV P w = termV P w' := by
    unfold termV
    rw [bareRun_congr P h]
  unfold ordRoots
  rw [barePath_congr P h, hterm]
  exact Finset.filter_congr fun i _ => by rw [hac i]

/-- **Non-vacuity of `YselOK`**: the full ordinary set is an admissible selection. -/
theorem yselOK_ordRoots (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v) (rb : ℕ) {CY : ℝ} (hCY : 0 ≤ CY)
    (t : ℕ) : YselOK P Dp rb CY (fun w : Word d t => ordRoots P w) := by
  refine ⟨fun w w' h => ordRoots_congr P h, fun w _ => ⟨subset_rfl, ?_⟩⟩
  have hR : 0 ≤ P.dampCharge Dp rb t w := by
    unfold DirectedProblem.dampCharge
    refine sdl_cumSum_nonneg _ _ (fun s u => ?_) t w
    have h1 : 0 ≤ P.chargeD Dp s u := by
      unfold DirectedProblem.chargeD
      split
      · exact hDp _
      · exact le_rfl
    have h2 : 0 ≤ P.bareCloseInd (rb + 1) s u := by
      unfold DirectedProblem.bareCloseInd
      split_ifs <;> norm_num
    linarith
  rw [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg hCY (by linarith)

end chosenF

/-! ## The proved assembly -/

/-- **The proved assembly of (I2)**: the x-tube half and the endpoint-disk half give `AH.I2Hyp`
(common damping `max`, radius `min`, exponent `max`). -/
theorem i2Hyp_of_parts {d m : ℕ} {Qd : Quadrature d m} (hX : XTubeStmt d Qd)
    (hW : WDiskStmt d Qd) : AH.I2Hyp d Qd := by
  obtain ⟨cX, hcX, rbX, hX⟩ := hX
  obtain ⟨cW, hcW, rbW, hW⟩ := hW
  obtain ⟨bX, hbX⟩ := hX (max rbX rbW) (le_max_left _ _)
  obtain ⟨bW, hbW⟩ := hW (max rbX rbW) (le_max_right _ _)
  obtain ⟨CX, hCX⟩ := hbX (max bX bW) (le_max_left _ _)
  obtain ⟨CW, hCW⟩ := hbW (max bX bW) (le_max_right _ _)
  refine ⟨min cX cW, max CX CW, max rbX rbW, max bX bW, lt_min hcX hcW, ?_⟩
  intro V _ _ P Dp n hn hD t
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hmono : ∀ C : ℝ, C ≤ max CX CW →
      ((2 * (n : ℝ) + 2) ^ C) ^ 2 ≤ ((2 * (n : ℝ) + 2) ^ (max CX CW)) ^ 2 := fun C hC =>
    pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le h1 hC) 2
  refine ⟨fun x y hx hy => ?_, fun y hy => ?_⟩
  · have hx' : x ∈ InterpLog.tube cX := by
      obtain ⟨r, h0, hr1, hr⟩ := hx
      exact ⟨r, h0, hr1, hr.trans (min_le_left _ _)⟩
    exact (hCX V P (fun v => (Dp v : ℝ)) n hn hD t x y hx' (hy.trans (min_le_left _ _))).trans
      (hmono _ (le_max_left _ _))
  · have hy' : ‖y‖ ≤ 1 + cW := hy.trans (by linarith [min_le_right cX cW])
    exact (hCW V P (fun v => (Dp v : ℝ)) n hn hD t y hy').trans (hmono _ (le_max_right _ _))

/-! ## [I8C] polarization -/

section polar

variable {ι : Type*} (Y : Finset ι) (N : ι → ι → ℝ) (a b : ι → ℝ)

/-- The real quadratic form on `span{1, a, b}`. -/
def qR (p₁ p₂ p₃ : ℝ) : ℝ :=
  ∑ i ∈ Y, ∑ j ∈ Y, (p₁ + p₂ * a i + p₃ * b i) * N i j * (p₁ + p₂ * a j + p₃ * b j)

/-- The polarization identity on `span{1, a, b}`. -/
theorem polar_id (α β γ : ℂ) :
    ∑ i ∈ Y, ∑ j ∈ Y, (α + β * (a i : ℂ) + γ * (b i : ℂ)) * (N i j : ℂ) *
        (α + β * (a j : ℂ) + γ * (b j : ℂ)) =
      α ^ 2 * (qR Y N a b 1 0 0 : ℂ) + β ^ 2 * (qR Y N a b 0 1 0 : ℂ) +
        γ ^ 2 * (qR Y N a b 0 0 1 : ℂ) +
        α * β * ((qR Y N a b 1 1 0 : ℂ) - qR Y N a b 1 0 0 - qR Y N a b 0 1 0) +
        α * γ * ((qR Y N a b 1 0 1 : ℂ) - qR Y N a b 1 0 0 - qR Y N a b 0 0 1) +
        β * γ * ((qR Y N a b 0 1 1 : ℂ) - qR Y N a b 0 1 0 - qR Y N a b 0 0 1) := by
  unfold qR
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The polarization bound: a bound `K` on the six real forms gives `12K` on the complex span. -/
theorem polar_bound (K : ℝ) (hK : ∀ p₁ p₂ p₃ : ℝ, |p₁| ≤ 1 → |p₂| ≤ 1 → |p₃| ≤ 1 →
    |qR Y N a b p₁ p₂ p₃| ≤ K) (α β γ : ℂ) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hγ : ‖γ‖ ≤ 1) :
    ‖∑ i ∈ Y, ∑ j ∈ Y, (α + β * (a i : ℂ) + γ * (b i : ℂ)) * (N i j : ℂ) *
        (α + β * (a j : ℂ) + γ * (b j : ℂ))‖ ≤ 12 * K := by
  rw [polar_id]
  have h0 : (0 : ℝ) ≤ |(0 : ℝ)| := abs_nonneg _
  have e1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have e0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have k100 := hK 1 0 0 e1 e0 e0
  have k010 := hK 0 1 0 e0 e1 e0
  have k001 := hK 0 0 1 e0 e0 e1
  have k110 := hK 1 1 0 e1 e1 e0
  have k101 := hK 1 0 1 e1 e0 e1
  have k011 := hK 0 1 1 e0 e1 e1
  have nq : ∀ q : ℝ, ‖(q : ℂ)‖ = |q| := fun q => Complex.norm_real q
  have hsq : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z ^ 2‖ ≤ 1 := fun z hz => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have hpr : ∀ z z' : ℂ, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → ‖z * z'‖ ≤ 1 := fun z z' hz hz' => by
    rw [norm_mul]; exact mul_le_one₀ hz (norm_nonneg _) hz'
  have term1 : ∀ (z : ℂ) (q : ℝ), ‖z‖ ≤ 1 → |q| ≤ K → ‖z * (q : ℂ)‖ ≤ K := fun z q hz hq => by
    rw [norm_mul, nq]
    calc ‖z‖ * |q| ≤ 1 * |q| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      _ ≤ K := by linarith
  have term3 : ∀ (z : ℂ) (q₁ q₂ q₃ : ℝ), ‖z‖ ≤ 1 → |q₁| ≤ K → |q₂| ≤ K → |q₃| ≤ K →
      ‖z * ((q₁ : ℂ) - q₂ - q₃)‖ ≤ 3 * K := fun z q₁ q₂ q₃ hz h₁ h₂ h₃ => by
    have e : ((q₁ : ℂ) - q₂ - q₃) = ((q₁ - q₂ - q₃ : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_mul, nq]
    have : |q₁ - q₂ - q₃| ≤ 3 * K := by
      calc |q₁ - q₂ - q₃| ≤ |q₁| + |q₂| + |q₃| := by
            have := abs_sub (q₁ - q₂) q₃
            have := abs_sub q₁ q₂
            linarith
        _ ≤ 3 * K := by linarith
    calc ‖z‖ * |q₁ - q₂ - q₃| ≤ 1 * |q₁ - q₂ - q₃| :=
          mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      _ ≤ 3 * K := by linarith
  have t1 := term1 _ _ (hsq α hα) k100
  have t2 := term1 _ _ (hsq β hβ) k010
  have t3 := term1 _ _ (hsq γ hγ) k001
  have t4 := term3 _ _ _ _ (hpr α β hα hβ) k110 k100 k010
  have t5 := term3 _ _ _ _ (hpr α γ hα hγ) k101 k100 k001
  have t6 := term3 _ _ _ _ (hpr β γ hβ hγ) k011 k010 k001
  calc _ ≤ ‖α ^ 2 * (qR Y N a b 1 0 0 : ℂ)‖ + ‖β ^ 2 * (qR Y N a b 0 1 0 : ℂ)‖ +
          ‖γ ^ 2 * (qR Y N a b 0 0 1 : ℂ)‖ +
          ‖α * β * ((qR Y N a b 1 1 0 : ℂ) - qR Y N a b 1 0 0 - qR Y N a b 0 1 0)‖ +
          ‖α * γ * ((qR Y N a b 1 0 1 : ℂ) - qR Y N a b 1 0 0 - qR Y N a b 0 0 1)‖ +
          ‖β * γ * ((qR Y N a b 0 1 1 : ℂ) - qR Y N a b 0 1 0 - qR Y N a b 0 0 1)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ K + K + K + 3 * K + 3 * K + 3 * K := by linarith
    _ = 12 * K := by ring

end polar

/-- **[I8C]** (`interpolation.md:161`, "By polarization"): the real form of (I8) gives the complex span
form, constant `12C`. -/
theorem i8c_of_i8 {d m : ℕ} {Qd : Quadrature d m} (h : I8Stmt d Qd) : I8CStmt d Qd := by
  obtain ⟨c, C₁, C, hc, hC, H⟩ := h
  refine ⟨c, C₁, 12 * C, hc, by positivity, fun V _ _ P n hn t => ?_⟩
  obtain ⟨Z, hZ, HZ⟩ := H V P n hn t
  refine ⟨Z, hZ, fun w hw ρ par hpar Y hY α β γ hα hβ hγ => ?_⟩
  have := polar_bound Y (SCForest.NMat (SCForest.exH P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w)) d par) (dirD P Qd w ρ) (dirE P Qd w ρ)
    (C * (Z w ρ + ((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ)))
    (fun p₁ p₂ p₃ h₁ h₂ h₃ => HZ w hw ρ par hpar Y hY p₁ p₂ p₃ h₁ h₂ h₃) α β γ hα hβ hγ
  calc _ ≤ 12 * (C * (Z w ρ + ((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ))) := this
    _ = 12 * C * (Z w ρ + ((SCForest.exX P (SCGreen.barePath P w) \ Y).card : ℝ)) := by ring

end SCInterp
end CritFPTAS
