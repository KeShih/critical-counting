import CritFPTAS.SCSparseDefsNodes
import CritFPTAS.SCForestFinal
import CritFPTAS.SCForestCharge

/-!
# SPARSE-CORE (obligation `scsparse`): the charged assembly (PROVED, sorry-free)

Design report: `formalization/reports/SCSPARSE-design.md` §3. This module proves

* `sparse_core_of_nodes (hd) (hA : ArmsStmt d) (hS6 : S6Stmt d) (hDet : CoreDetStmt d) :
  SparseCoreStmt d` — the charged layer of sparse §§1–6: one charge `Z = Z_arms + Z_forest + Z_(S6)`
  (`isCharge_add`), the error `B_ω = B^arms_ω + Z_forest + Z_(S6)` (`B^arms` from SC-ARMS (S3)/(S9)),
  (S3) for `B_ω` at the arms rate, the deterministic conclusions `CoreAt` from the glue `CoreDetStmt`
  (its hypotheses are paid by (S9) (`s9Lhs ≤ C B^arms`), SC-FOREST (S2) first half
  (`W_t ≤ C₂tZ_forest`, root theorem `SCForest.sparse_S2`) and (S6)), and PE(c) from PE(b) and the lag
  sum of (S6) (G4-check: "PE(c) follows from PE(b) at `y = u` plus (S6) with time discount"); v1
  (statement review MEDIUM): also the (S6) square and lag sums against the same `B_ω` (`Z_(S6) ≤ B_ω`);
* `pe_of_core : SparseCoreStmt d → SparsePEStmt d` (the PE export, M-9);
* generic lemmas: `sc_exH_degree_le` (adapted from `SCArms.exH_degree_le`, `SCArmsAssembly`, which is
  not imported: §4c), `hcE_mul_left`, `KMat_nonneg`, `abs_NMat_le_KMat`, `sum_Icc_mul_geom_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms

/-! ## Generic lemmas -/

/-- The exterior graph has maximum degree `d + 1` (adapted verbatim from `SCArms.exH_degree_le`). -/
theorem sc_exH_degree_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (l : List V) (v : V) : (exH P l).degree v ≤ d + 1 := by
  classical
  refine le_trans ?_ (P.GS_degree_le v)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card fun y hy => ?_
  rw [mem_neighborFinset] at hy ⊢
  exact (show P.GS.Adj v y ∧ _ from hy).1

/-- The hard-core expectation is linear in a constant factor. -/
theorem hcE_mul_left {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) (K : ℝ) (f : Finset V → ℝ) :
    hcE G b T (fun J => K * f J) = K * hcE G b T f := by
  unfold hcE
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun J _ => by ring

section geomLemmas

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

lemma KMat_nonneg (d : ℕ) (par : V → Option V) (m : ℕ) (i j : V) : 0 ≤ KMat H X d par m i j := by
  unfold KMat
  split_ifs
  · exact le_rfl
  · refine mul_nonneg ?_ (sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
    · positivity
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

lemma kStar_nonneg (d : ℕ) (par : V → Option V) (m : ℕ) (i : V) : 0 ≤ kStar H X d par m i :=
  sum_nonneg fun _ _ => KMat_nonneg H X d par m i _

/-- `|N_ij| ≤ K_ij` (sparse.md:31: `K` is "the corresponding nonnegative sum with absolute values
inside"). -/
theorem abs_NMat_le_KMat (d : ℕ) (par : V → Option V) (i j : V) :
    |NMat H X d par i j| ≤ KMat H X d par 0 i j := by
  classical
  unfold NMat KMat
  split_ifs with hij
  · simp
  · have hc : 0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) := by
      refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
      · positivity
      · rw [sub_nonneg, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    rw [abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine sum_congr ?_ fun xy _ => ?_
    · ext xy
      simp only [mem_filter, mem_univ, true_and, Nat.zero_le, and_true]
    · rw [abs_pow, abs_neg, abs_inv, Nat.abs_cast]

end geomLemmas

/-- `Σ_{1≤t≤n} t q^t ≤ q/(1−q)²` for `0 ≤ q < 1`. -/
theorem sum_Icc_mul_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ t ∈ Icc 1 n, (t : ℝ) * q ^ t ≤ q / (1 - q) ^ 2 := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hs : Summable (fun t : ℕ => (t : ℝ) * q ^ t) := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    simpa using this
  rw [← tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  exact hs.sum_le_tsum _ (fun t _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))

/-! ## The charged assembly -/

/-- **SPARSE-CORE from its nodes** (charged layer; design report §3): the glue `CoreDetStmt`, the
charged (S6) and the interface `ArmsStmt` (SC-ARMS (S3), (S9)), with SC-FOREST's proved `sparse_S2`. -/
theorem sparse_core_of_nodes {d : ℕ} (hd : 2 ≤ d) (hA : ArmsStmt d) (hS6 : S6Stmt d)
    (hDet : CoreDetStmt d) : SparseCoreStmt d := by
  intro a ha
  obtain ⟨A, δ, κ, hA0, hδ0, hκ0, L₀d, hDetL⟩ := hDet a ha
  obtain ⟨L₀a, hArmsL⟩ := hA a ha A δ hA0 hδ0
  obtain ⟨cf, C₁f, C₂f, hcf, hC₂f, Hf⟩ := SCForest.sparse_S2 hd
  obtain ⟨c6, C₁6, C₂6, hc6, hC₂6, H6⟩ := hS6
  refine ⟨max L₀d L₀a, fun L hL => ?_⟩
  obtain ⟨ca, C₁a, c'a, Ca, hca, hc'a, hCa, Ha⟩ := hArmsL L (le_of_max_le_right hL)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set q : ℝ := Real.exp (-κ) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  set Sκ : ℝ := q / (1 - q) ^ 2 with hSκ
  have hSκ0 : 0 ≤ Sκ := div_nonneg hq0.le (sq_nonneg _)
  set M : ℝ := Ca + C₂f * Sκ + C₂6 with hMdef
  have hM : 0 ≤ M := by
    have := mul_nonneg hC₂f hSκ0
    linarith
  obtain ⟨τ, Cd, cd, hτ, hCd, hcd, Hd⟩ := hDetL L (le_of_max_le_left hL) M hM
  have hcaf : 0 < min ca cf / 2 := by have := lt_min hca hcf; linarith
  refine ⟨τ, min (min ca cf / 2) c6 / 2, max (max C₁a C₁f) C₁6, c'a, max c'a Ca, Cd,
    Cd + 2 * C₂6, cd, hτ, by have := lt_min hcaf hc6; linarith, hc'a,
    le_trans hc'a.le (le_max_left _ _), hCd, by linarith, hcd, ?_⟩
  intro V _ _ P n hn N
  obtain ⟨Za, hZa, HZa⟩ := Ha V P n hn N
  obtain ⟨Zf, hZf, HZf⟩ := Hf V P n hn N
  obtain ⟨Z6, hZ6, HZ6⟩ := H6 V P n hn N
  have hZ := isCharge_add hcaf hc6 (isCharge_add hca hcf hZa hZf) hZ6
  refine ⟨fun w => Za w + Zf w + Z6 w, hZ, ?_⟩
  intro w t ht hlive
  dsimp only
  intro par hpar Y' Y hY' hY hFar u hu
  obtain ⟨Ba, hBa1, hBa3, hBa9⟩ := HZa w t ht hlive par hpar Y' Y hY' hY u hu
  have hW := (HZf w t ht hlive par hpar).1
  obtain ⟨hK2, hLag⟩ := HZ6 w t ht hlive par hpar
  have hZa1 := hZa.1 w
  have hZf1 := hZf.1 w
  have hZ61 := hZ6.1 w
  have hcard : (0 : ℝ) ≤ ((exX P (barePath P (wpre w t ht)) \ Y).card : ℝ) := Nat.cast_nonneg _
  refine ⟨fun ω => Ba ω + Zf w + Z6 w, fun ω => by linarith [hBa1 ω], ?_, ?_⟩
  · -- (S3) for `B_ω = B^arms_ω + Z_forest + Z_(S6)` at the arms rate
    have hfun : (fun I : Finset V => Real.exp (c'a * (Ba (I ∩
          crowdSet (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) par L) +
            Zf w + Z6 w))) =
        (fun I : Finset V => Real.exp (c'a * (Zf w + Z6 w)) * Real.exp (c'a * Ba (I ∩
          crowdSet (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) par L))) := by
      funext I
      rw [← Real.exp_add]
      ring_nf
    rw [hfun, hcE_mul_left]
    refine le_trans (mul_le_mul_of_nonneg_left hBa3 (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : c'a * (Zf w + Z6 w) ≤ max c'a Ca * (Zf w + Z6 w) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have h2 : Ca * (Za w + ((exX P (barePath P (wpre w t ht)) \ Y).card : ℝ)) ≤
        max c'a Ca * (Za w + ((exX P (barePath P (wpre w t ht)) \ Y).card : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    nlinarith
  · intro ω
    set Bω : ℝ := Ba ω + Zf w + Z6 w with hBω
    have hBa1' := hBa1 ω
    have hB1 : 1 ≤ Bω := by linarith
    -- the budget: (S9) and (S2)
    have hbud : peBudget (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par u
        Y' Y (crowdSet (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) par L)
        A δ κ ω ≤ M * Bω := by
      unfold peBudget
      have h9 := hBa9 ω
      have hsum : ∑ t' ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * t')) *
          crowdW (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par t' ≤
          C₂f * Sκ * Zf w := by
        calc ∑ t' ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * t')) *
              crowdW (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par t'
            ≤ ∑ t' ∈ Icc 1 (Fintype.card V), q ^ t' * (C₂f * t' * Zf w) := by
              refine sum_le_sum fun t' ht' => ?_
              have ht1 : 1 ≤ t' := (mem_Icc.1 ht').1
              have hqt : Real.exp (-(κ * t')) = q ^ t' := by
                rw [hq, ← Real.exp_nat_mul]
                congr 1
                ring
              rw [hqt]
              exact mul_le_mul_of_nonneg_left (hW t' ht1) (pow_nonneg hq0.le _)
          _ = C₂f * Zf w * ∑ t' ∈ Icc 1 (Fintype.card V), (t' : ℝ) * q ^ t' := by
              rw [mul_sum]
              refine sum_congr rfl fun t' _ => by ring
          _ ≤ C₂f * Zf w * Sκ :=
              mul_le_mul_of_nonneg_left (sum_Icc_mul_geom_le hq0.le hq1 _)
                (mul_nonneg hC₂f (by linarith))
          _ = C₂f * Sκ * Zf w := by ring
      have hBa0 : 0 ≤ Ba ω := by linarith
      have e1 : Ca * Ba ω ≤ M * Ba ω := mul_le_mul_of_nonneg_right (by
        have := mul_nonneg hC₂f hSκ0; linarith) hBa0
      have e2 : C₂f * Sκ * Zf w ≤ M * Zf w := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have e3 : 0 ≤ M * Z6 w := mul_nonneg hM (by linarith)
      have : M * Bω = M * Ba ω + M * Zf w + M * Z6 w := by rw [hBω]; ring
      linarith
    -- the depth-resolved square sums of (S6)
    have hks : ∀ m : ℕ, ∑ i ∈ exX P (barePath P (wpre w t ht)),
        kStar (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par m i ^ 2 ≤
          M * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Bω := by
      intro m
      refine le_trans (hK2 m) ?_
      have hf : 0 ≤ ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m := by positivity
      have h1 : C₂6 ≤ M := by have := mul_nonneg hC₂f hSκ0; linarith
      have h2 : Z6 w ≤ Bω := by linarith
      calc C₂6 * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Z6 w
          = C₂6 * (((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m) * Z6 w := by ring
        _ ≤ M * (((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m) * Bω :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hf) h2 (by linarith)
              (mul_nonneg hM hf)
        _ = M * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Bω := by ring
    have hcore := Hd V (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) par
      (sc_exH_degree_le P _) hpar Y' Y hY' hY hFar u hu ω Bω hB1 hbud hks
    have hC₂C₄ : C₂6 ≤ Cd + 2 * C₂6 := by linarith
    have hZ6B : Z6 w ≤ Bω := by linarith
    refine ⟨hcore, ?_, ?_, ?_⟩
    rotate_left
    · -- (v1) the depth-resolved (S6) square sums relative to `B_ω`
      intro m
      refine le_trans (hK2 m) ?_
      have hf : 0 ≤ ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m := by positivity
      calc C₂6 * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Z6 w
          = C₂6 * (((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m) * Z6 w := by ring
        _ ≤ (Cd + 2 * C₂6) * (((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m) * Bω :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC₂C₄ hf) hZ6B (by linarith)
              (mul_nonneg (by linarith) hf)
        _ = (Cd + 2 * C₂6) * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Bω := by ring
    · -- (v1) the (S6) lag sum relative to `B_ω`
      intro asg hasg q hq0 hq1
      refine le_trans (hLag asg hasg q hq0 hq1) ?_
      have hpos : 0 < 1 - q := by linarith
      have h1 : C₂6 / (1 - q) ≤ (Cd + 2 * C₂6) / (1 - q) := div_le_div_of_nonneg_right hC₂C₄ hpos.le
      exact mul_le_mul h1 hZ6B (by linarith) (div_nonneg (by linarith) hpos.le)
    -- PE(c): PE(b) and the lag sum of (S6)
    intro asg hasg
    have hPEb := hcore.2.2.2.2.2.1
    have hlag := hLag asg hasg ((d : ℝ)⁻¹) (inv_nonneg.2 hd0.le)
      (inv_lt_one_of_one_lt₀ hd1)
    have hinv2 : 1 / (1 - (d : ℝ)⁻¹) ≤ 2 := by
      have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hpos : 0 < 1 - (d : ℝ)⁻¹ := by
        have := inv_lt_one_of_one_lt₀ hd1; linarith
      rw [div_le_iff₀ hpos]
      have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hd0 (by norm_num)]; linarith
      linarith
    set Hx := exH P (barePath P (wpre w t ht))
    set Xx := exX P (barePath P (wpre w t ht))
    set Dx := crowdSet Hx Xx par L
    set Fx := Fw Hx Xx d u Y' Dx ω
    have hpt : ∀ i j, ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j *
        ‖hessLog Fx i j (cl u)‖ ≤ ‖hessLog Fx i j (cl u) - (NMat Hx Xx d par i j : ℂ)‖ +
          ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * KMat Hx Xx d par 0 i j := by
      intro i j
      have hp0 : 0 ≤ ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j :=
        pow_nonneg (inv_nonneg.2 hd0.le) _
      have hp1 : ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j ≤ 1 :=
        pow_le_one₀ (inv_nonneg.2 hd0.le) (inv_lt_one_of_one_lt₀ hd1).le
      have htri : ‖hessLog Fx i j (cl u)‖ ≤
          ‖hessLog Fx i j (cl u) - (NMat Hx Xx d par i j : ℂ)‖ + |NMat Hx Xx d par i j| := by
        have := norm_add_le (hessLog Fx i j (cl u) - (NMat Hx Xx d par i j : ℂ))
          ((NMat Hx Xx d par i j : ℂ))
        simpa [Complex.norm_real] using this
      have hN := abs_NMat_le_KMat Hx Xx d par i j
      have hnn : 0 ≤ ‖hessLog Fx i j (cl u) - (NMat Hx Xx d par i j : ℂ)‖ := norm_nonneg _
      calc ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * ‖hessLog Fx i j (cl u)‖
          ≤ ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j *
              (‖hessLog Fx i j (cl u) - (NMat Hx Xx d par i j : ℂ)‖ + KMat Hx Xx d par 0 i j) :=
            mul_le_mul_of_nonneg_left (by linarith) hp0
        _ ≤ _ := by nlinarith
    have hsplit : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j *
          ‖hessLog Fx i j (cl u)‖ ≤
        ∑ i ∈ Y', ∑ j ∈ Y'.erase i, ‖hessLog Fx i j (cl u) - (NMat Hx Xx d par i j : ℂ)‖ +
          ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
            ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * KMat Hx Xx d par 0 i j := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun j _ => hpt i j
    have hsub : ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * KMat Hx Xx d par 0 i j ≤
        ∑ i ∈ Xx, ∑ j ∈ Xx,
          ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * KMat Hx Xx d par 0 i j := by
      have hnn : ∀ i j, 0 ≤ ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j *
          KMat Hx Xx d par 0 i j := fun i j =>
        mul_nonneg (pow_nonneg (inv_nonneg.2 hd0.le) _) (KMat_nonneg Hx Xx d par 0 i j)
      have hYX : Y' ⊆ Xx := hY'.trans hY
      have step1 : ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
            ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * KMat Hx Xx d par 0 i j ≤
          ∑ i ∈ Y', ∑ j ∈ Xx,
            ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * KMat Hx Xx d par 0 i j :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg ((erase_subset i Y').trans hYX)
          fun j _ _ => hnn i j
      have step2 : ∑ i ∈ Y', ∑ j ∈ Xx,
            ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * KMat Hx Xx d par 0 i j ≤
          ∑ i ∈ Xx, ∑ j ∈ Xx,
            ((d : ℝ)⁻¹) ^ lagD (barePath P (wpre w t ht)) asg i j * KMat Hx Xx d par 0 i j :=
        sum_le_sum_of_subset_of_nonneg hYX fun i _ _ => sum_nonneg fun j _ => hnn i j
      exact step1.trans step2
    have hlag2 : C₂6 / (1 - (d : ℝ)⁻¹) * Z6 w ≤ 2 * C₂6 * Bω := by
      have : C₂6 / (1 - (d : ℝ)⁻¹) ≤ 2 * C₂6 := by
        rw [div_eq_mul_one_div]
        calc C₂6 * (1 / (1 - (d : ℝ)⁻¹)) ≤ C₂6 * 2 := mul_le_mul_of_nonneg_left hinv2 hC₂6
          _ = 2 * C₂6 := by ring
      have hZB : Z6 w ≤ Bω := by linarith
      calc C₂6 / (1 - (d : ℝ)⁻¹) * Z6 w ≤ 2 * C₂6 * Z6 w :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ ≤ 2 * C₂6 * Bω := mul_le_mul_of_nonneg_left hZB (by linarith)
    have hfin : (Cd + 2 * C₂6) * Bω = Cd * Bω + 2 * C₂6 * Bω := by ring
    rw [hfin]
    refine le_trans hsplit (add_le_add hPEb ?_)
    exact le_trans hsub (le_trans hlag hlag2)

/-- **PE** (merge M-9), the projection of `SparseCoreStmt` to PE(a), PE(b), PE(c). -/
theorem pe_of_core {d : ℕ} (h : SparseCoreStmt d) : SparsePEStmt d := by
  intro a ha
  obtain ⟨L₀, hL⟩ := h a ha
  refine ⟨L₀, fun L hL₀ => ?_⟩
  obtain ⟨τ, c, C₁, c', C₃, C, C₄, κ, hτ, hc, hc', hC₃, hC, hC₄, hκ, H⟩ := hL L hL₀
  refine ⟨τ, c, C₁, c', C₃, C, C₄, κ, hτ, hc, hc', hC₃, hC, hC₄, hκ, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, HZ⟩ := H V P n hn N
  refine ⟨Z, hZ, fun w t ht hlive => ?_⟩
  dsimp only
  intro par hpar Y' Y hY' hY hFar u hu
  obtain ⟨B, hB1, hB3, hBω⟩ := HZ w t ht hlive par hpar Y' Y hY' hY hFar u hu
  refine ⟨B, hB1, hB3, fun ω => ?_⟩
  obtain ⟨hcore, hPEc, -, -⟩ := hBω ω
  exact ⟨hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2, hPEc⟩

end SCSparse
end CritFPTAS
