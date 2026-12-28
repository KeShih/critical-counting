import CritFPTAS.SCArmsDefsNodes

/-!
# SC-ARMS (obligation `scarms`): the assembly of the target from the nodes (sorry-free)

Design report: `formalization/reports/SCARMS-design.md` §3. `arms_of_nodes` derives the export
statement `ArmsStmt d` (sparse (S3) + (S9) in the active-set form M-10) from
* the interface hypotheses `ForestBundleStmt d` (SC-FOREST, frozen `SCForestStmt.lean`) and
  `ObsO1ExpStmt d` (SC-OBS, verbatim `obs_O1_exp`), and
* the node statements `A3Stmt` (static errors), `A4GStmt` (`‖G^H w‖ ≤ C₀`), `A4EStmt` (first-repeat
  term), `A4LStmt` (`L⁰` term), `A7Stmt` (the pointwise §4 assembly; itself proved from
  `A1Stmt`, `A2Stmt`, `A5Stmt`, `A6Stmt`, `PinJStmt` in the node file).

The proof is the source's: arms.md (A4) "Apply the weighted fourth moment (O1)" with `w = w4`
(`‖G^H w‖ ≤ C₀` by [A4-G]), its right side paid by [A4-E] and [A4-L] (with `b = η/4 < η/2`, W-J §4
table: "(A4) `b < η/2`"); the static term by [A3]; the forest bounds `W_h ≤ C₂ h Z`, `lowW h ≤
C₂(h+1)Z` from the SC-FOREST bundle; and the pointwise bound [A7]. One charge `Z = Z_f + Z_3 + Z_e`
(`isCharge_add`), `B_ω = Z + #(X∖Y) + s9Lhs(ω)`, `c' = c_O1/(C₇+1)`.

Also proved here (generic, sorry-free): `exH_degree_le`, `rootAct_mem`, `extAct_mem`, `hcE_mono_pos`,
`hcE_exp_add`, `jSet_inter`, `s9Lhs_inter`, `s9Lhs_nonneg`, `w4_nonneg`, `sum_w4_eRep_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCArms

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock

/-! ## Generic lemmas -/

/-- The exterior graph has maximum degree `d + 1` (it is a subgraph of `G[S]`, `GS_degree_le`). -/
theorem exH_degree_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (l : List V) (v : V) : (exH P l).degree v ≤ d + 1 := by
  classical
  refine le_trans ?_ (P.GS_degree_le v)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card fun y hy => ?_
  rw [mem_neighborFinset] at hy ⊢
  exact (show P.GS.Adj v y ∧ _ from hy).1

/-- Root activities of labels in `[0, 1]` lie in `[0, λ_c]`. -/
theorem rootAct_mem {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ rootAct d u ∧ rootAct d u ≤ lamc d := by
  have hl := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden : 1 ≤ 1 + u / ((d : ℝ) - 1) := by
    have : 0 ≤ u / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
    linarith
  have hnum0 : 0 ≤ lamc d * (1 - u) := mul_nonneg hl.le (by linarith)
  have hnum1 : lamc d * (1 - u) ≤ lamc d := by nlinarith
  unfold rootAct
  refine ⟨div_nonneg hnum0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Admissible labels give exterior activities in `[0, λ_c]`. -/
theorem extAct_mem {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {X Y' Y : Finset V} {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    (v : V) : 0 ≤ extAct d X u v ∧ extAct d X u v ≤ lamc d := by
  unfold extAct
  split_ifs with hv
  · obtain ⟨h1, h2, h3⟩ := hu
    by_cases hvY : v ∈ Y
    · by_cases hvY' : v ∈ Y'
      · obtain ⟨a0, a1⟩ := h1 v hvY'
        exact rootAct_mem hd a0 (by linarith)
      · rw [h2 v (mem_sdiff.2 ⟨hvY, hvY'⟩)]
        exact rootAct_mem hd zero_le_one le_rfl
    · rcases h3 v (mem_sdiff.2 ⟨hv, hvY⟩) with ⟨a0, a1⟩ | h
      · exact rootAct_mem hd a0 (by linarith)
      · rw [h]; exact rootAct_mem hd zero_le_one le_rfl
  · exact ⟨(lamc_pos hd).le, le_rfl⟩

/-- Monotonicity of the hard-core expectation, needing the inequality only at configurations of
positive weight. -/
theorem hcE_mono_pos {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {f g : Finset V → ℝ}
    (h : ∀ I ∈ indepSets G T, 0 < ∏ v ∈ I, b v → f I ≤ g I) :
    hcE G b T f ≤ hcE G b T g := by
  unfold hcE
  refine div_le_div_of_nonneg_right (sum_le_sum fun I hI => ?_) (Zw_pos (G := G) hb T).le
  rcases (prod_nonneg fun v _ => hb v : 0 ≤ ∏ v ∈ I, b v).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (h I hI hpos) hpos.le

/-- `E exp(K + f) = e^K E exp f`. -/
theorem hcE_exp_add {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) (K : ℝ) (f : Finset V → ℝ) :
    hcE G b T (fun I => Real.exp (K + f I)) = Real.exp K * hcE G b T (fun I => Real.exp (f I)) := by
  unfold hcE
  simp_rw [Real.exp_add]
  rw [mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun I _ => by ring

section objects

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- `J` reads the observation on `D` only. -/
theorem jSet_inter (act : V → ℝ) (D ω : Finset V) : jSet H act D (ω ∩ D) = jSet H act D ω := by
  ext v
  simp only [jSet, mem_filter, mem_univ, true_and, mem_inter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun z hz hzω => h3 z hz ⟨hzω, hz⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun z hz hzω => h3 z hz hzω.1⟩

/-- `s9Lhs` reads the observation on `D` only. -/
theorem s9Lhs_inter (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' Y D : Finset V) (A δ : ℝ)
    (ω : Finset V) : s9Lhs H X d par u Y' Y D A δ (ω ∩ D) = s9Lhs H X d par u Y' Y D A δ ω := by
  unfold s9Lhs
  rw [jSet_inter]

omit [DecidableRel H.Adj] in
lemma expDistWt_nonneg (κ : ℝ) (v : V) (B : Finset V) : 0 ≤ expDistWt H κ v B := by
  unfold expDistWt
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

omit [DecidableRel H.Adj] in
lemma alphaArm_nonneg (par : V → Option V) (δ : ℝ) (Wset : Finset V) (x y : V) :
    0 ≤ alphaArm H X par δ Wset x y :=
  sum_nonneg fun v _ => expDistWt_nonneg H δ v _

omit [DecidableRel H.Adj] in
lemma s9Term_nonneg (d : ℕ) (par : V → Option V) (u p : V → ℝ) (Wset : Finset V) {A : ℝ}
    (hA : 0 ≤ A) (δ : ℝ) (xy : V × V) : 0 ≤ s9Term H X d par u p Wset A δ xy := by
  unfold s9Term
  have h1 : 0 ≤ Real.exp (A * alphaArm H X par δ Wset xy.1 xy.2) - 1 := by
    have : 0 ≤ A * alphaArm H X par δ Wset xy.1 xy.2 :=
      mul_nonneg hA (alphaArm_nonneg H X par δ Wset _ _)
    linarith [Real.add_one_le_exp (A * alphaArm H X par δ Wset xy.1 xy.2)]
  have h2 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have := mul_nonneg (sq_nonneg (gArm H X par p xy.1)) h1
  have := mul_nonneg h2 (add_nonneg (abs_nonneg (p xy.1 - pZero d))
    (abs_nonneg (p (treeRoot H X par xy.1) - bRef d (u (treeRoot H X par xy.1)))))
  positivity

/-- The left side of (S9) is nonnegative. -/
theorem s9Lhs_nonneg (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' Y D : Finset V) {A : ℝ}
    (hA : 0 ≤ A) (δ : ℝ) (ω : Finset V) : 0 ≤ s9Lhs H X d par u Y' Y D A δ ω := by
  unfold s9Lhs
  refine add_nonneg (sum_nonneg fun xy _ => s9Term_nonneg H X d par u _ _ hA δ xy)
    (sum_nonneg fun xy _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)

omit [DecidableRel H.Adj] in
lemma w4_nonneg (d : ℕ) (par : V → Option V) (D Y' : Finset V) (b : ℝ) (v : V) :
    0 ≤ w4 H X d par D Y' b v := by
  unfold w4
  split_ifs
  · exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (by positivity)
  · refine mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
      (le_min (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · exact le_rfl

/-- `Σ_i w_i e(i) ≤ eRepSum`. -/
theorem sum_w4_eRep_le (d : ℕ) (par : V → Option V) (D Y' : Finset V) (b : ℝ) :
    ∑ i, w4 H X d par D Y' b i * eRep H d i ≤ eRepSum H X d := by
  classical
  unfold eRepSum
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  have he := eRep_nonneg H d i
  have hp : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X i) := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have hq : 0 ≤ (1 + (depth H X i : ℝ)) ^ (4 * armsU) := by positivity
  unfold w4
  by_cases hR : Rooted H X i ∧ treeRoot H X par i ∈ Y'
  · rw [if_pos hR, if_pos hR.1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hp) he
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · rw [if_neg hR, zero_mul]
    split_ifs
    · exact mul_nonneg (mul_nonneg hp hq) he
    · exact le_rfl

end objects

/-! ## The assembly -/

/-- **SC-ARMS from the nodes** (arms.md §§1–4; M-10). -/
theorem arms_of_nodes {d : ℕ} (hd : 2 ≤ d) (hF : ForestBundleStmt d) (hO : ObsO1ExpStmt d)
    (h3 : A3Stmt d) (hG : A4GStmt d) (hE : A4EStmt d) (hL : A4LStmt d) (h7 : A7Stmt d) :
    ArmsStmt d := by
  intro a ha A δ hA hδ
  obtain ⟨C₀, hC₀⟩ := hG
  obtain ⟨co, Co, η, hco, hCo, hη, hOb⟩ := hO C₀
  have hb : 0 < η / 4 := by positivity
  have hbη : 2 * (η / 4) < η := by linarith
  obtain ⟨L₀, hL₀⟩ := h7 a A δ (η / 4) ha hA hδ hb
  refine ⟨L₀, fun L hLL => ?_⟩
  obtain ⟨C₇, hC₇, H₇⟩ := hL₀ L hLL
  obtain ⟨CL, hCL, HL⟩ := hL η (η / 4) hb hbη L
  obtain ⟨cf, C₁f, C₂f, hcf, hC₂f, HF⟩ := hF
  obtain ⟨c₃, C₁₃, C₃, hc₃, hC₃, H₃⟩ := h3 a ha
  obtain ⟨ce, C₁e, Ce, hce, hCe, HE⟩ := hE
  have hc' : 0 < co / (C₇ + 1) := div_pos hco (by linarith)
  have hc'C : co / (C₇ + 1) * C₇ ≤ co := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨min (min cf c₃ / 2) ce / 2, max (max C₁f C₁₃) C₁e, co / (C₇ + 1),
    max 1 (co / (C₇ + 1) + co / (C₇ + 1) * C₇ * (C₂f + C₃ + 1) + Co * (Ce + CL * C₂f)),
    by positivity, hc', le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro V _ _ P n hn N
  obtain ⟨Zf, hZf, HZf⟩ := HF V P n hn N
  obtain ⟨Z3, hZ3, HZ3⟩ := H₃ V P n hn N
  obtain ⟨Ze, hZe, HZe⟩ := HE V P n hn N
  have hZ12 := isCharge_add hcf hc₃ hZf hZ3
  have hZ := isCharge_add (by positivity) hce hZ12 hZe
  refine ⟨_, hZ, ?_⟩
  intro w t ht hlive
  have hFw := HZf w t ht hlive
  have h3w := HZ3 w t ht hlive
  have hEw := HZe w t ht hlive
  dsimp only at hFw h3w hEw ⊢
  generalize barePath P (wpre w t ht) = l at hFw h3w hEw ⊢
  intro par hpar Y' Y hY' hY u hu
  obtain ⟨hW, -, -, -, -, hLow⟩ := hFw par hpar
  have hS3 := h3w par hpar Y' Y hY' hY u hu
  have hdeg := exH_degree_le P l
  have hZf1 := hZf.1 w
  have hZ31 := hZ3.1 w
  have hZe1 := hZe.1 w
  have hk0 : (0 : ℝ) ≤ ((exX P l \ Y).card : ℝ) := Nat.cast_nonneg _
  -- the forest bounds with `M = C₂ Z_f`
  have hW' : ∀ h : ℕ, 1 ≤ h → crowdW (exH P l) (exX P l) d par h ≤ h * (C₂f * Zf w) :=
    fun h hh => by have := hW h hh; linarith
  have hLow' : ∀ h : ℕ, 1 ≤ h → lowW (exH P l) (exX P l) d par h ≤ ((h : ℝ) + 1) * (C₂f * Zf w) :=
    fun h hh => by have := hLow h hh; linarith
  have hact := extAct_mem (X := exX P l) hd ha hu
  have hact0 : ∀ v, 0 ≤ extAct d (exX P l) u v := fun v => (hact v).1
  refine ⟨fun ω => Zf w + Z3 w + Ze w + ((exX P l \ Y).card : ℝ) +
      s9Lhs (exH P l) (exX P l) d par u Y' Y (crowdSet (exH P l) (exX P l) par L) A δ ω,
    fun ω => ?_, ?_, fun ω => ?_⟩
  · have := s9Lhs_nonneg (exH P l) (exX P l) d par u Y' Y (crowdSet (exH P l) (exX P l) par L)
      hA.le δ ω
    linarith
  · -- (S3): the exponential moment
    set D := crowdSet (exH P l) (exX P l) par L with hD
    set k : ℝ := ((exX P l \ Y).card : ℝ) with hk
    set c' := co / (C₇ + 1) with hc'_def
    set S3 := s3Sum (exH P l) (exX P l) d par u Y' with hS3_def
    set M := C₂f * Zf w with hM
    set K₀ : ℝ := c' * (Zf w + Z3 w + Ze w + k) + c' * C₇ * (M + S3 + k) with hK₀
    have hpt : ∀ I ∈ indepSets (exH P l) univ, 0 < ∏ v ∈ I, extAct d (exX P l) u v →
        Real.exp (c' * (Zf w + Z3 w + Ze w + k +
          s9Lhs (exH P l) (exX P l) d par u Y' Y D A δ (I ∩ D))) ≤
        Real.exp (K₀ + co * s4Sum (exH P l) (exX P l) d par u D Y' (η / 4) I) := by
      intro I hI hpos
      rw [s9Lhs_inter]
      refine Real.exp_le_exp.mpr ?_
      have h7I := H₇ V (exH P l) (exX P l) par hdeg hpar M hW' hLow' Y' Y hY' hY u hu I hI hpos
      have hS4 : 0 ≤ s4Sum (exH P l) (exX P l) d par u D Y' (η / 4) I :=
        sum_nonneg fun i _ => mul_nonneg (w4_nonneg _ _ _ _ _ _ _ _) (by positivity)
      have h1 : c' * s9Lhs (exH P l) (exX P l) d par u Y' Y D A δ I ≤
          c' * (C₇ * (M + S3 + s4Sum (exH P l) (exX P l) d par u D Y' (η / 4) I + k)) :=
        mul_le_mul_of_nonneg_left h7I hc'.le
      have h2 : c' * C₇ * s4Sum (exH P l) (exX P l) d par u D Y' (η / 4) I ≤
          co * s4Sum (exH P l) (exX P l) d par u D Y' (η / 4) I :=
        mul_le_mul_of_nonneg_right hc'C hS4
      rw [hK₀]
      nlinarith
    have hmono := hcE_mono_pos hact0 hpt
    rw [hcE_exp_add] at hmono
    have hw0 : ∀ i, 0 ≤ w4 (exH P l) (exX P l) d par D Y' (η / 4) i :=
      fun i => w4_nonneg _ _ _ _ _ _ _ i
    have hObs := hOb (exH P l) hdeg (extAct d (exX P l) u) hact D
      (w4 (exH P l) (exX P l) d par D Y' (η / 4)) hw0
      (fun x => hC₀ V P l par hpar D Y' (η / 4) x)
    have hsplit : ∑ i, w4 (exH P l) (exX P l) d par D Y' (η / 4) i *
        (eRep (exH P l) d i + L0 (exH P l) d D i ^ (1 + η)) =
        ∑ i, w4 (exH P l) (exX P l) d par D Y' (η / 4) i * eRep (exH P l) d i +
        ∑ i, w4 (exH P l) (exX P l) d par D Y' (η / 4) i * L0 (exH P l) d D i ^ (1 + η) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    have hEr := le_trans (sum_w4_eRep_le (exH P l) (exX P l) d par D Y' (η / 4)) hEw
    have hL0 := HL V (exH P l) (exX P l) par hdeg hpar M hW' Y'
    have hT : ∑ i, w4 (exH P l) (exX P l) d par D Y' (η / 4) i *
        (eRep (exH P l) d i + L0 (exH P l) d D i ^ (1 + η)) ≤ Ce * Ze w + CL * M := by
      rw [hsplit]; linarith
    have hfinal : K₀ + Co * (∑ i, w4 (exH P l) (exX P l) d par D Y' (η / 4) i *
        (eRep (exH P l) d i + L0 (exH P l) d D i ^ (1 + η))) ≤
        max 1 (c' + c' * C₇ * (C₂f + C₃ + 1) + Co * (Ce + CL * C₂f)) *
          (Zf w + Z3 w + Ze w + k) := by
      have hZs : 0 ≤ Zf w + Z3 w + Ze w + k := by linarith
      have hc7 : 0 ≤ c' * C₇ := mul_nonneg hc'.le hC₇
      have e1 : Co * (∑ i, w4 (exH P l) (exX P l) d par D Y' (η / 4) i *
          (eRep (exH P l) d i + L0 (exH P l) d D i ^ (1 + η))) ≤ Co * (Ce * Ze w + CL * M) :=
        mul_le_mul_of_nonneg_left hT hCo.le
      have e2 : c' * C₇ * S3 ≤ c' * C₇ * (C₃ * (Z3 w + k)) := mul_le_mul_of_nonneg_left hS3 hc7
      have e3 : c' * C₇ * C₂f * Zf w ≤ c' * C₇ * C₂f * (Zf w + Z3 w + Ze w + k) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc7 hC₂f)
      have e4 : c' * C₇ * C₃ * (Z3 w + k) ≤ c' * C₇ * C₃ * (Zf w + Z3 w + Ze w + k) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc7 hC₃)
      have e5 : c' * C₇ * k ≤ c' * C₇ * (Zf w + Z3 w + Ze w + k) :=
        mul_le_mul_of_nonneg_left (by linarith) hc7
      have e6 : Co * Ce * Ze w ≤ Co * Ce * (Zf w + Z3 w + Ze w + k) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCo.le hCe)
      have e7 : Co * CL * C₂f * Zf w ≤ Co * CL * C₂f * (Zf w + Z3 w + Ze w + k) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hCo.le hCL) hC₂f)
      have e8 : (c' + c' * C₇ * (C₂f + C₃ + 1) + Co * (Ce + CL * C₂f)) *
          (Zf w + Z3 w + Ze w + k) ≤
          max 1 (c' + c' * C₇ * (C₂f + C₃ + 1) + Co * (Ce + CL * C₂f)) *
            (Zf w + Z3 w + Ze w + k) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hZs
      have hK : K₀ = c' * (Zf w + Z3 w + Ze w + k) + c' * C₇ * C₂f * Zf w + c' * C₇ * S3 +
          c' * C₇ * k := by rw [hK₀, hM]; ring
      have hR : Co * (Ce * Ze w + CL * M) = Co * Ce * Ze w + Co * CL * C₂f * Zf w := by
        rw [hM]; ring
      have hE' : (c' + c' * C₇ * (C₂f + C₃ + 1) + Co * (Ce + CL * C₂f)) *
          (Zf w + Z3 w + Ze w + k) =
          c' * (Zf w + Z3 w + Ze w + k) + c' * C₇ * C₂f * (Zf w + Z3 w + Ze w + k) +
          c' * C₇ * C₃ * (Zf w + Z3 w + Ze w + k) + c' * C₇ * (Zf w + Z3 w + Ze w + k) +
          Co * Ce * (Zf w + Z3 w + Ze w + k) + Co * CL * C₂f * (Zf w + Z3 w + Ze w + k) := by ring
      have e2' : c' * C₇ * (C₃ * (Z3 w + k)) = c' * C₇ * C₃ * (Z3 w + k) := by ring
      linarith
    calc hcE (exH P l) (extAct d (exX P l) u) univ
          (fun I => Real.exp (c' * (Zf w + Z3 w + Ze w + k +
            s9Lhs (exH P l) (exX P l) d par u Y' Y D A δ (I ∩ D))))
        ≤ Real.exp K₀ * hcE (exH P l) (extAct d (exX P l) u) univ
            (fun I => Real.exp (co * s4Sum (exH P l) (exX P l) d par u D Y' (η / 4) I)) := hmono
      _ = Real.exp K₀ * obsMoment (exH P l) (extAct d (exX P l) u) D
            (w4 (exH P l) (exX P l) d par D Y' (η / 4)) co := rfl
      _ ≤ Real.exp K₀ * Real.exp (Co * ∑ i, w4 (exH P l) (exX P l) d par D Y' (η / 4) i *
            (eRep (exH P l) d i + L0 (exH P l) d D i ^ (1 + η))) :=
          mul_le_mul_of_nonneg_left hObs (Real.exp_pos _).le
      _ = Real.exp (K₀ + Co * ∑ i, w4 (exH P l) (exX P l) d par D Y' (η / 4) i *
            (eRep (exH P l) d i + L0 (exH P l) d D i ^ (1 + η))) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hfinal
  · -- (S9)
    have hs := s9Lhs_nonneg (exH P l) (exX P l) d par u Y' Y (crowdSet (exH P l) (exX P l) par L)
      hA.le δ ω
    have hB : 0 ≤ Zf w + Z3 w + Ze w + ((exX P l \ Y).card : ℝ) +
        s9Lhs (exH P l) (exX P l) d par u Y' Y (crowdSet (exH P l) (exX P l) par L) A δ ω := by
      linarith
    refine le_trans (by linarith) (le_mul_of_one_le_left hB (le_max_left _ _))

end SCArms
end CritFPTAS
