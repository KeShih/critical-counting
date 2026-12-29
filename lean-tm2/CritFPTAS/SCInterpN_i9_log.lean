import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `[I9]` (`i9_log`): linear bound and small-step log estimate

Proves `CritFPTAS.SCInterp.N.i9_log_proof : I9Stmt d Qd` (`proof/interpolation.md:163–167`,
frozen statement `CritFPTAS/SCInterpNodes.lean:139`) from `I7Stmt d` and `I8CStmt d Qd`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

/-! ## §1. Hard-core expectation scaling and augmented charge algebra -/

private lemma hcE_mul_left {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (T : Finset V) (K : ℝ) (f : Finset V → ℝ) :
    SCClock.hcE G b T (fun J => K * f J) = K * SCClock.hcE G b T f := by
  unfold SCClock.hcE
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun J _ => by ring

private lemma augCharge_of_isCharge {d m t n : ℕ} (hd : 2 ≤ d) (Qd : Quadrature d m)
    {c C : ℝ} {Z : Word d t → ℝ} (hZ : SCForest.IsCharge d t n c C Z) :
    AugCharge Qd t n c C (fun w _ => Z w) := by
  refine ⟨fun w _ => hZ.1 w, ?_⟩
  have h1 : ∀ w : Word d t,
      ∑ ρ : Fin t → Fin m, postW Qd w ρ * Real.exp (c * Z w) = Real.exp (c * Z w) := fun w => by
    rw [← Finset.sum_mul, postW_sum Qd hd w, one_mul]
  simp_rw [h1]
  exact hZ.2

private lemma augCharge_add {d m t n : ℕ} {Qd : Quadrature d m} {c₁ c₂ C₁ C₂ : ℝ}
    {Z₁ Z₂ : Word d t → (Fin t → Fin m) → ℝ} (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h₁ : AugCharge Qd t n c₁ C₁ Z₁) (h₂ : AugCharge Qd t n c₂ C₂ Z₂) :
    AugCharge Qd t n (min c₁ c₂ / 2) (max C₁ C₂) (fun w ρ => Z₁ w ρ + Z₂ w ρ) := by
  refine ⟨fun w ρ => by linarith [h₁.1 w ρ, h₂.1 w ρ], ?_⟩
  set c := min c₁ c₂
  have hn : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : ∀ w : Word d t, 0 ≤ mass d t := fun _ => by unfold mass; positivity
  have hp : ∀ (w : Word d t) (ρ : Fin t → Fin m), 0 ≤ postW Qd w ρ := fun w ρ =>
    postW_nonneg Qd w ρ
  have key : ∀ w ρ, Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ)) ≤
      (Real.exp (c₁ * Z₁ w ρ) + Real.exp (c₂ * Z₂ w ρ)) / 2 := by
    intro w ρ
    have e : Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ)) =
        Real.exp (c / 2 * Z₁ w ρ) * Real.exp (c / 2 * Z₂ w ρ) := by
      rw [← Real.exp_add]; ring_nf
    have a1 : Real.exp (c / 2 * Z₁ w ρ) ^ 2 ≤ Real.exp (c₁ * Z₁ w ρ) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : c ≤ c₁ := min_le_left _ _
      have := h₁.1 w ρ
      push_cast
      nlinarith
    have a2 : Real.exp (c / 2 * Z₂ w ρ) ^ 2 ≤ Real.exp (c₂ * Z₂ w ρ) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : c ≤ c₂ := min_le_right _ _
      have := h₂.1 w ρ
      push_cast
      nlinarith
    rw [e]
    nlinarith [sq_nonneg (Real.exp (c / 2 * Z₁ w ρ) - Real.exp (c / 2 * Z₂ w ρ))]
  calc ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ))
      ≤ ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
          ((Real.exp (c₁ * Z₁ w ρ) + Real.exp (c₂ * Z₂ w ρ)) / 2) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (key w ρ) (hp w ρ)) (hm w)
    _ = ((∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c₁ * Z₁ w ρ)) +
          (∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c₂ * Z₂ w ρ))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => by ring
    _ ≤ ((2 * (n : ℝ) + 2) ^ C₁ + (2 * (n : ℝ) + 2) ^ C₂) / 2 := by linarith [h₁.2, h₂.2]
    _ ≤ ((2 * (n : ℝ) + 2) ^ max C₁ C₂ + (2 * (n : ℝ) + 2) ^ max C₁ C₂) / 2 := by
        have h1' := Real.rpow_le_rpow_of_exponent_le hn (le_max_left C₁ C₂)
        have h2' := Real.rpow_le_rpow_of_exponent_le hn (le_max_right C₁ C₂)
        linarith
    _ = (2 * (n : ℝ) + 2) ^ max C₁ C₂ := by ring

/-! ## §2. Quadrature margin, ordinary roots, label admissibility and complex domain -/

private lemma quad_margin {d m : ℕ} (hd : 2 ≤ d) (Qd : Quadrature d m) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ p0 d ≤ 1 - a ∧ ∀ l : Fin m, Qd.node l ≤ 1 - a := by
  have hne : (univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hex := Qd.exact 0 (by omega)
    rw [hemp] at hex
    norm_num at hex
  set rMax : ℝ := (univ : Finset (Fin m)).sup' hne Qd.node
  have hrMax_lt : rMax < 1 :=
    (Finset.sup'_lt_iff hne).2 fun l _ => (Qd.node_mem l).2
  have hp0_pos : 0 < p0 d := p0_pos d
  have hp0_lt : p0 d < 1 := p0_lt_one (by omega)
  set a : ℝ := min (1 - p0 d) (1 - rMax)
  refine ⟨a, lt_min (by linarith) (by linarith), ?_, ?_, fun l => ?_⟩
  · have : a ≤ 1 - p0 d := min_le_left _ _
    linarith
  · have : a ≤ 1 - p0 d := min_le_left _ _
    linarith
  · have hl : Qd.node l ≤ rMax := Finset.le_sup' Qd.node (mem_univ l)
    have ha : a ≤ 1 - rMax := min_le_right _ _
    linarith

private lemma ordRoot_unique_slot {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (P : DirectedProblem V d) (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    {i : V} (hi : i ∈ ordRoots P w) :
    ∃ (k₀ : Fin t) (s₀ : Fin d),
      dirD P Qd w ρ i = dirDs Qd ρ k₀ ∧ dirE P Qd w ρ i = dirEs Qd w ρ k₀ s₀ := by
  have hac : addrCount P w i = 1 := (Finset.mem_filter.1 hi).2.1
  unfold addrCount at hac
  have hex : ∃ k₀ : Fin t, (slotsTo P w k₀ i).card ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : Fin t, (slotsTo P w k i).card = 0 :=
      Finset.sum_eq_zero fun k _ => hall k
    omega
  obtain ⟨k₀, hk₀⟩ := hex
  have hsplit := Finset.add_sum_erase (univ : Finset (Fin t))
    (fun k => (slotsTo P w k i).card) (mem_univ k₀)
  rw [hac] at hsplit
  have hcard1 : (slotsTo P w k₀ i).card = 1 := by omega
  have hrest0 : ∑ k ∈ (univ : Finset (Fin t)).erase k₀, (slotsTo P w k i).card = 0 := by omega
  have hzero : ∀ k : Fin t, k ≠ k₀ → (slotsTo P w k i).card = 0 := fun k hk =>
    (Finset.sum_eq_zero_iff.1 hrest0) k (Finset.mem_erase.2 ⟨hk, mem_univ k⟩)
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 hcard1
  refine ⟨k₀, s₀, ?_, ?_⟩
  · unfold dirD
    rw [Finset.sum_eq_single k₀]
    · rw [hcard1]; simp
    · intro k _ hk; rw [hzero k hk]; simp
    · intro h; exact absurd (mem_univ k₀) h
  · unfold dirE
    rw [Finset.sum_eq_single k₀]
    · rw [hs₀, Finset.sum_singleton]
    · intro k _ hk
      rw [Finset.card_eq_zero.1 (hzero k hk), Finset.sum_empty]
    · intro h; exact absurd (mem_univ k₀) h

private lemma ordRoot_bounds {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    {a x₀ : ℝ} (hp0a : p0 d ≤ 1 - a) (hQa : ∀ l : Fin m, Qd.node l ≤ 1 - a)
    (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1) {i : V} (hi : i ∈ ordRoots P w) :
    (0 ≤ rootLabR P Qd w ρ x₀ 0 i ∧ rootLabR P Qd w ρ x₀ 0 i ≤ 1 - a) ∧
      |dirD P Qd w ρ i| ≤ 1 ∧ |dirE P Qd w ρ i| ≤ 1 := by
  obtain ⟨k₀, s₀, hD, hE⟩ := ordRoot_unique_slot P Qd w ρ hi
  have hp0_pos : 0 < p0 d := p0_pos d
  have hp0_lt : p0 d < 1 := p0_lt_one (by omega)
  have hQmem := Qd.node_mem (ρ (Fin.rev k₀))
  have hQle := hQa (ρ (Fin.rev k₀))
  have hlab : rootLabR P Qd w ρ x₀ 0 i =
      (1 - x₀) * p0 d + x₀ * Qd.node (ρ (Fin.rev k₀)) := by
    unfold rootLabR
    rw [hD]
    unfold dirDs
    ring
  have hmark : 0 ≤ markOf (letterAt w k₀) s₀ ∧ markOf (letterAt w k₀) s₀ ≤ 1 := by
    unfold markOf
    split_ifs <;> norm_num
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hlab]
    nlinarith
  · rw [hlab]
    nlinarith
  · rw [hD]
    unfold dirDs
    rw [abs_le]
    constructor <;> linarith
  · rw [hE]
    unfold dirEs
    rw [abs_le]
    constructor <;> linarith

private lemma labelsAdm_pinGlue_base {V : Type*} [Fintype V] [DecidableEq V] {d m t : ℕ}
    (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    {a x₀ : ℝ} (ha1 : a < 1) (hp0a : p0 d ≤ 1 - a) (hQa : ∀ l : Fin m, Qd.node l ≤ 1 - a)
    (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1)
    {Y' U : Finset V} (hY' : Y' ⊆ ordRoots P w) :
    SCArms.LabelsAdm a (SCForest.exX P (SCGreen.barePath P w)) Y' Y'
      (pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U) := by
  refine ⟨fun i hi => ?_, fun i hi => absurd (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2, fun i hi => ?_⟩
  · simp only [pinGlue, hi, if_true]
    exact (ordRoot_bounds hd P Qd w ρ hp0a hQa hx₀0 hx₀1 (hY' hi)).1
  · have hni : i ∉ Y' := (mem_sdiff.1 hi).2
    simp only [pinGlue, hni, if_false]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl ⟨le_rfl, by linarith⟩

private lemma inDom_shift {V : Type*} {Y' : Finset V} {u D E : V → ℝ} {τ : ℝ} {v₁ v₂ : ℂ}
    (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1)
    (hDE : ∀ i ∈ Y', |D i| ≤ 1 ∧ |E i| ≤ 1)
    (hv : ‖v₁‖ + ‖v₂‖ ≤ τ) :
    SCSparse.InDom τ Y' (fun i => (u i : ℂ) + v₁ * (D i : ℂ) + v₂ * (E i : ℂ)) ∧
      ∀ i ∈ Y', ‖((u i : ℂ) + v₁ * (D i : ℂ) + v₂ * (E i : ℂ)) - SCSparse.cl u i‖ ≤
        ‖v₁‖ + ‖v₂‖ := by
  have hdiff : ∀ i ∈ Y',
      ‖((u i : ℂ) + v₁ * (D i : ℂ) + v₂ * (E i : ℂ)) - SCSparse.cl u i‖ ≤ ‖v₁‖ + ‖v₂‖ := by
    intro i hi
    have heq : ((u i : ℂ) + v₁ * (D i : ℂ) + v₂ * (E i : ℂ)) - SCSparse.cl u i =
        v₁ * (D i : ℂ) + v₂ * (E i : ℂ) := by
      unfold SCSparse.cl
      ring
    rw [heq]
    calc ‖v₁ * (D i : ℂ) + v₂ * (E i : ℂ)‖
        ≤ ‖v₁ * (D i : ℂ)‖ + ‖v₂ * (E i : ℂ)‖ := norm_add_le _ _
      _ = ‖v₁‖ * |D i| + ‖v₂‖ * |E i| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖v₁‖ * 1 + ‖v₂‖ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hDE i hi).1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hDE i hi).2 (norm_nonneg _))
      _ = ‖v₁‖ + ‖v₂‖ := by ring
  refine ⟨fun i hi => ⟨u i, (hu i hi).1, (hu i hi).2, (hdiff i hi).trans hv⟩, hdiff⟩

/-! ## §3. Reality of the base score, scaled quadratic bound, and real-test extraction -/

private lemma conj_fNum_cl {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ)
    (u : V → ℝ) (Y' D ω : Finset V) (r : V → ℝ) :
    starRingEnd ℂ (SCSparse.fNum H X d u Y' D ω (SCSparse.cl r)) =
      SCSparse.fNum H X d u Y' D ω (SCSparse.cl r) := by
  unfold SCSparse.fNum SCSparse.cl SCSparse.ellC
  simp only [map_sum, map_mul, map_prod, map_div₀, map_add, map_one, Complex.conj_ofReal]

private lemma conj_Fw_cl {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ)
    (u : V → ℝ) (Y' D ω : Finset V) (r : V → ℝ) :
    starRingEnd ℂ (SCSparse.Fw H X d u Y' D ω (SCSparse.cl r)) =
      SCSparse.Fw H X d u Y' D ω (SCSparse.cl r) := by
  unfold SCSparse.Fw
  rw [map_div₀, conj_fNum_cl, conj_fNum_cl]

private lemma conj_gradLog_Fw_cl {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ)
    (u : V → ℝ) (Y' D ω : Finset V) (i : V) :
    starRingEnd ℂ (SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u)) =
      SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) := by
  have hupd1 : Function.update (SCSparse.cl u) i (1 : ℂ) =
      SCSparse.cl (Function.update u i (1 : ℝ)) := by
    funext v
    by_cases hv : v = i <;> simp [Function.update, SCSparse.cl, hv]
  have hupd0 : Function.update (SCSparse.cl u) i (0 : ℂ) =
      SCSparse.cl (Function.update u i (0 : ℝ)) := by
    funext v
    by_cases hv : v = i <;> simp [Function.update, SCSparse.cl, hv]
  unfold SCSparse.gradLog SCSparse.dPart
  rw [hupd1, hupd0, map_div₀, map_sub, conj_Fw_cl, conj_Fw_cl, conj_Fw_cl]

private lemma sum_gradLog_mul_real_im {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ)
    (u : V → ℝ) (Y' D ω : Finset V) (dir : V → ℝ) :
    (∑ i ∈ Y', SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) *
      (dir i : ℂ)).im = 0 := by
  refine Complex.conj_eq_iff_im.1 ?_
  simp only [map_sum, map_mul, Complex.conj_ofReal, conj_gradLog_Fw_cl]

private lemma quad_bound_scaled {V : Type*} (Y' : Finset V) (N : V → V → ℝ) (D E : V → ℝ)
    {M : ℝ}
    (hI8 : ∀ α β γ : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ‖γ‖ ≤ 1 →
      ‖∑ i ∈ Y', ∑ j ∈ Y', (α + β * (D i : ℂ) + γ * (E i : ℂ)) * (N i j : ℂ) *
          (α + β * (D j : ℂ) + γ * (E j : ℂ))‖ ≤ M)
    {r : ℝ} (hr : 0 < r) {v₁ v₂ : ℂ} (hv₁ : ‖v₁‖ ≤ r) (hv₂ : ‖v₂‖ ≤ r) :
    ‖∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (v₁ * (D i : ℂ) + v₂ * (E i : ℂ)) *
        (v₁ * (D j : ℂ) + v₂ * (E j : ℂ))‖ ≤ r ^ 2 * M := by
  set β : ℂ := v₁ / (r : ℂ)
  set γ : ℂ := v₂ / (r : ℂ)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hα : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have hβ : ‖β‖ ≤ 1 := by
    rw [norm_div, hr_norm, div_le_one hr]
    exact hv₁
  have hγ : ‖γ‖ ≤ 1 := by
    rw [norm_div, hr_norm, div_le_one hr]
    exact hv₂
  have hv₁_eq : (r : ℂ) * β = v₁ := mul_div_cancel₀ v₁ hrC
  have hv₂_eq : (r : ℂ) * γ = v₂ := mul_div_cancel₀ v₂ hrC
  have hsum :
      ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (v₁ * (D i : ℂ) + v₂ * (E i : ℂ)) *
          (v₁ * (D j : ℂ) + v₂ * (E j : ℂ)) =
        (r : ℂ) ^ 2 * ∑ i ∈ Y', ∑ j ∈ Y',
          ((0 : ℂ) + β * (D i : ℂ) + γ * (E i : ℂ)) * (N i j : ℂ) *
            ((0 : ℂ) + β * (D j : ℂ) + γ * (E j : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hv₁_eq, ← hv₂_eq]
    ring
  rw [hsum, norm_mul, norm_pow, hr_norm]
  exact mul_le_mul_of_nonneg_left (hI8 0 β γ hα hβ hγ) (sq_nonneg r)

private lemma real_test_pair_bound {μ Fpos Fneg Lpos Lneg Qpos Qneg Rpos Rneg : ℂ}
    {aT MQ MR : ℝ} (hμ_im : μ.im = 0) (haT : 0 < aT)
    (hexp_pos : Complex.exp Lpos = Fpos) (hexp_neg : Complex.exp Lneg = Fneg)
    (hrem_pos : Rpos = Lpos - ((aT : ℂ) * μ + (1 / 2 : ℂ) * Qpos))
    (hrem_neg : Rneg = Lneg - (((-aT : ℝ) : ℂ) * μ + (1 / 2 : ℂ) * Qneg))
    (hQpos : ‖Qpos‖ ≤ MQ) (hQneg : ‖Qneg‖ ≤ MQ)
    (hRpos : ‖Rpos‖ ≤ MR) (hRneg : ‖Rneg‖ ≤ MR) :
    ‖μ‖ ≤ aT⁻¹ * (max 0 (Real.log ‖Fpos‖) + max 0 (Real.log ‖Fneg‖)) +
      aT⁻¹ * ((1 / 2) * MQ + MR) := by
  have hlog_pos : Real.log ‖Fpos‖ = Lpos.re := by
    rw [← hexp_pos, Complex.norm_exp, Real.log_exp]
  have hlog_neg : Real.log ‖Fneg‖ = Lneg.re := by
    rw [← hexp_neg, Complex.norm_exp, Real.log_exp]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hLpos_re : Lpos.re = aT * μ.re + (1 / 2) * Qpos.re + Rpos.re := by
    have heq : Lpos = (aT : ℂ) * μ + ((1 / 2 : ℝ) : ℂ) * Qpos + Rpos := by
      rw [hrem_pos, hhalf]; ring
    have := congrArg Complex.re heq
    simpa [Complex.add_re, Complex.re_ofReal_mul] using this
  have hLneg_re : Lneg.re = (-aT) * μ.re + (1 / 2) * Qneg.re + Rneg.re := by
    have heq : Lneg = ((-aT : ℝ) : ℂ) * μ + ((1 / 2 : ℝ) : ℂ) * Qneg + Rneg := by
      rw [hrem_neg, hhalf]; ring
    have := congrArg Complex.re heq
    simpa [Complex.add_re, Complex.re_ofReal_mul] using this
  have hQp : -Qpos.re ≤ MQ := (neg_le_abs _).trans ((Complex.abs_re_le_norm Qpos).trans hQpos)
  have hQn : -Qneg.re ≤ MQ := (neg_le_abs _).trans ((Complex.abs_re_le_norm Qneg).trans hQneg)
  have hRp : -Rpos.re ≤ MR := (neg_le_abs _).trans ((Complex.abs_re_le_norm Rpos).trans hRpos)
  have hRn : -Rneg.re ≤ MR := (neg_le_abs _).trans ((Complex.abs_re_le_norm Rneg).trans hRneg)
  have hlp0 : 0 ≤ max 0 (Real.log ‖Fpos‖) := le_max_left _ _
  have hln0 : 0 ≤ max 0 (Real.log ‖Fneg‖) := le_max_left _ _
  have hlp : Lpos.re ≤ max 0 (Real.log ‖Fpos‖) := hlog_pos ▸ le_max_right 0 (Real.log ‖Fpos‖)
  have hln : Lneg.re ≤ max 0 (Real.log ‖Fneg‖) := hlog_neg ▸ le_max_right 0 (Real.log ‖Fneg‖)
  have hub1 : aT * μ.re ≤
      max 0 (Real.log ‖Fpos‖) + max 0 (Real.log ‖Fneg‖) + ((1 / 2) * MQ + MR) := by
    linarith
  have hub2 : -(aT * μ.re) ≤
      max 0 (Real.log ‖Fpos‖) + max 0 (Real.log ‖Fneg‖) + ((1 / 2) * MQ + MR) := by
    linarith
  have habs : aT * |μ.re| ≤
      max 0 (Real.log ‖Fpos‖) + max 0 (Real.log ‖Fneg‖) + ((1 / 2) * MQ + MR) := by
    have h1 : |aT * μ.re| ≤
        max 0 (Real.log ‖Fpos‖) + max 0 (Real.log ‖Fneg‖) + ((1 / 2) * MQ + MR) :=
      abs_le.2 ⟨by linarith, hub1⟩
    rwa [abs_mul, abs_of_pos haT] at h1
  have hμ_norm : ‖μ‖ = |μ.re| := by
    have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [hμ_im])
    conv_lhs => rw [hμ_eq]
    exact (Complex.norm_real μ.re).trans (Real.norm_eq_abs μ.re)
  rw [hμ_norm]
  have hmul := mul_le_mul_of_nonneg_left habs (inv_nonneg.2 haT.le)
  rw [inv_mul_cancel_left₀ haT.ne'] at hmul
  linarith

/-- Per-observation deterministic extraction of the linear and `logSeg` bounds from (S5) and (I8C). -/
private lemma i9_obs_step {V : Type*} [DecidableEq V] (Y' : Finset V) (F : (V → ℂ) → ℂ) (u D E : V → ℝ)
    (N : V → V → ℝ) {τ₇ C₇ C₈ aT B₇ B Clin : ℝ} {v₀ : ℝ → ℝ}
    (haT0 : 0 < aT) (haT_le : aT ≤ τ₇) (hC₇ : 0 ≤ C₇) (hC₈ : 0 ≤ C₈)
    (hB₇_le : B₇ ≤ B) (hB_nn : 0 ≤ B)
    (hClin_a : aT⁻¹ ≤ Clin) (hClin_b : (C₈ + 2 * C₇) * aT ≤ Clin)
    (hv₀_pos : ∀ ε : ℝ, 0 < ε → 0 < v₀ ε)
    (hv₀_tau : ∀ ε : ℝ, 0 < ε → 2 * v₀ ε ≤ τ₇)
    (hv₀_one : ∀ ε : ℝ, 0 < ε → v₀ ε ≤ 1)
    (hv₀_eps : ∀ ε : ℝ, 0 < ε → v₀ ε * (Clin + C₈ / 2 + 4 * C₇) ≤ ε)
    (hu_unit : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1)
    (hDE_le1 : ∀ i ∈ Y', |D i| ≤ 1 ∧ |E i| ≤ 1)
    (hμD_im : (∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (D i : ℂ)).im = 0)
    (hμE_im : (∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (E i : ℂ)).im = 0)
    (hS5 : SCSparse.S5Shape Y' F (SCSparse.cl u) N τ₇ C₇ B₇)
    (hI8 : ∀ α β γ : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ‖γ‖ ≤ 1 →
      ‖∑ i ∈ Y', ∑ j ∈ Y', (α + β * (D i : ℂ) + γ * (E i : ℂ)) * (N i j : ℂ) *
          (α + β * (D j : ℂ) + γ * (E j : ℂ))‖ ≤ C₈ * B) :
    (‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (D i : ℂ)‖ +
      ‖∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (E i : ℂ)‖ ≤
      Clin * (B + ∑ b : Fin 4, max 0 (Real.log ‖F (fun i =>
        (u i : ℂ) + ((testPt aT b).1 : ℂ) * (D i : ℂ) + ((testPt aT b).2 : ℂ) * (E i : ℂ))‖))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ v₁ v₂ : ℂ, ‖v₁‖ ≤ v₀ ε → ‖v₂‖ ≤ v₀ ε →
      ‖SCSparse.logSeg F Y' (SCSparse.cl u) (fun i =>
        (u i : ℂ) + v₁ * (D i : ℂ) + v₂ * (E i : ℂ))‖ ≤
        ε * (B + ∑ b : Fin 4, max 0 (Real.log ‖F (fun i =>
          (u i : ℂ) + ((testPt aT b).1 : ℂ) * (D i : ℂ) + ((testPt aT b).2 : ℂ) * (E i : ℂ))‖)) := by
  set μD : ℂ := ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (D i : ℂ)
  set μE : ℂ := ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) * (E i : ℂ)
  set yShift : ℂ → ℂ → V → ℂ := fun v₁ v₂ i => (u i : ℂ) + v₁ * (D i : ℂ) + v₂ * (E i : ℂ)
  set Qform : ℂ → ℂ → ℂ := fun v₁ v₂ =>
    ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) * (v₁ * (D i : ℂ) + v₂ * (E i : ℂ)) *
      (v₁ * (D j : ℂ) + v₂ * (E j : ℂ))
  set Lplus : Fin 4 → ℝ := fun b =>
    max 0 (Real.log ‖F (yShift ((testPt aT b).1 : ℂ) ((testPt aT b).2 : ℂ))‖)
  set SL : ℝ := ∑ b : Fin 4, Lplus b
  have hSL_nn : 0 ≤ SL := Finset.sum_nonneg fun b _ => le_max_left _ _
  have hrem_eq : ∀ v₁ v₂ : ℂ,
      SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂) =
        SCSparse.logSeg F Y' (SCSparse.cl u) (yShift v₁ v₂) -
          (v₁ * μD + v₂ * μE + (1 / 2 : ℂ) * Qform v₁ v₂) := by
    intro v₁ v₂
    unfold SCSparse.remQ
    have hdiff : ∀ i : V, yShift v₁ v₂ i - SCSparse.cl u i =
        v₁ * (D i : ℂ) + v₂ * (E i : ℂ) := fun i => by dsimp only [yShift, SCSparse.cl]; ring
    have hlin : ∑ i ∈ Y', SCSparse.gradLog F i (SCSparse.cl u) *
          (yShift v₁ v₂ i - SCSparse.cl u i) = v₁ * μD + v₂ * μE := by
      dsimp only [μD, μE]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdiff i]
      ring
    have hquad : ∑ i ∈ Y', ∑ j ∈ Y', (N i j : ℂ) *
          (yShift v₁ v₂ i - SCSparse.cl u i) * (yShift v₁ v₂ j - SCSparse.cl u j) =
        Qform v₁ v₂ :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hdiff i, hdiff j]
    rw [hlin, hquad]
  have hQ_le : ∀ {r : ℝ}, 0 < r → ∀ {v₁ v₂ : ℂ}, ‖v₁‖ ≤ r → ‖v₂‖ ≤ r →
      ‖Qform v₁ v₂‖ ≤ r ^ 2 * (C₈ * B) := fun {r} hr {v₁ v₂} hv₁ hv₂ =>
    quad_bound_scaled Y' N D E hI8 hr hv₁ hv₂
  have hs5_test : ∀ b : Fin 4,
      Complex.exp (SCSparse.logSeg F Y' (SCSparse.cl u)
          (yShift ((testPt aT b).1 : ℂ) ((testPt aT b).2 : ℂ))) =
        F (yShift ((testPt aT b).1 : ℂ) ((testPt aT b).2 : ℂ)) ∧
      ‖SCSparse.remQ F Y' (SCSparse.cl u) N
          (yShift ((testPt aT b).1 : ℂ) ((testPt aT b).2 : ℂ))‖ ≤
        aT ^ 2 * (C₇ * B) := by
    intro b
    have hsum_norm : ‖((testPt aT b).1 : ℂ)‖ + ‖((testPt aT b).2 : ℂ)‖ = aT := by
      fin_cases b <;> simp [testPt, Complex.norm_real, abs_of_pos haT0]
    have hdom := inDom_shift hu_unit hDE_le1 (hsum_norm.le.trans haT_le)
    have hs5 := hS5 _ hdom.1
    refine ⟨hs5.1, ?_⟩
    have hrem := (hs5.2 aT haT0.le fun i hi => (hdom.2 i hi).trans hsum_norm.le).1
    calc ‖SCSparse.remQ F Y' (SCSparse.cl u) N
            (yShift ((testPt aT b).1 : ℂ) ((testPt aT b).2 : ℂ))‖
        ≤ C₇ * B₇ * aT ^ 2 := hrem
      _ ≤ C₇ * B * aT ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB₇_le hC₇) (sq_nonneg aT)
      _ = aT ^ 2 * (C₇ * B) := by ring
  have haT_norm : ‖(aT : ℂ)‖ ≤ aT := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos haT0]
  have hnaT_norm : ‖((-aT : ℝ) : ℂ)‖ ≤ aT := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos haT0]
  have h0_norm : ‖(0 : ℂ)‖ ≤ aT := by simp [haT0.le]
  have hμD_le : ‖μD‖ ≤ aT⁻¹ * (Lplus 0 + Lplus 1) + ((1 / 2) * C₈ + C₇) * aT * B := by
    have h0 := hs5_test 0
    have h1 := hs5_test 1
    have h0_pt : ((testPt aT 0).1 : ℂ) = (aT : ℂ) ∧ ((testPt aT 0).2 : ℂ) = 0 := by simp [testPt]
    have h1_pt : ((testPt aT 1).1 : ℂ) = ((-aT : ℝ) : ℂ) ∧ ((testPt aT 1).2 : ℂ) = 0 := by
      simp [testPt]
    have hrem0 : SCSparse.remQ F Y' (SCSparse.cl u) N (yShift (aT : ℂ) 0) =
        SCSparse.logSeg F Y' (SCSparse.cl u) (yShift (aT : ℂ) 0) -
          ((aT : ℂ) * μD + (1 / 2 : ℂ) * Qform (aT : ℂ) 0) := by rw [hrem_eq]; ring
    have hrem1 : SCSparse.remQ F Y' (SCSparse.cl u) N (yShift ((-aT : ℝ) : ℂ) 0) =
        SCSparse.logSeg F Y' (SCSparse.cl u) (yShift ((-aT : ℝ) : ℂ) 0) -
          (((-aT : ℝ) : ℂ) * μD + (1 / 2 : ℂ) * Qform ((-aT : ℝ) : ℂ) 0) := by
      rw [hrem_eq]; ring
    rw [h0_pt.1, h0_pt.2] at h0
    rw [h1_pt.1, h1_pt.2] at h1
    have hpair := real_test_pair_bound hμD_im haT0 h0.1 h1.1 hrem0 hrem1
      (hQ_le haT0 haT_norm h0_norm) (hQ_le haT0 hnaT_norm h0_norm) h0.2 h1.2
    have hL0 : Lplus 0 = max 0 (Real.log ‖F (yShift (aT : ℂ) 0)‖) := by
      dsimp only [Lplus]; rw [h0_pt.1, h0_pt.2]
    have hL1 : Lplus 1 = max 0 (Real.log ‖F (yShift ((-aT : ℝ) : ℂ) 0)‖) := by
      dsimp only [Lplus]; rw [h1_pt.1, h1_pt.2]
    rw [← hL0, ← hL1] at hpair
    have hsimp : aT⁻¹ * ((1 / 2) * (aT ^ 2 * (C₈ * B)) + aT ^ 2 * (C₇ * B)) =
        ((1 / 2) * C₈ + C₇) * aT * B := by field_simp [haT0.ne']
    linarith
  have hμE_le : ‖μE‖ ≤ aT⁻¹ * (Lplus 2 + Lplus 3) + ((1 / 2) * C₈ + C₇) * aT * B := by
    have h2 := hs5_test 2
    have h3 := hs5_test 3
    have h2_pt : ((testPt aT 2).1 : ℂ) = 0 ∧ ((testPt aT 2).2 : ℂ) = (aT : ℂ) := by simp [testPt]
    have h3_pt : ((testPt aT 3).1 : ℂ) = 0 ∧ ((testPt aT 3).2 : ℂ) = ((-aT : ℝ) : ℂ) := by
      simp [testPt]
    have hrem2 : SCSparse.remQ F Y' (SCSparse.cl u) N (yShift 0 (aT : ℂ)) =
        SCSparse.logSeg F Y' (SCSparse.cl u) (yShift 0 (aT : ℂ)) -
          ((aT : ℂ) * μE + (1 / 2 : ℂ) * Qform 0 (aT : ℂ)) := by rw [hrem_eq]; ring
    have hrem3 : SCSparse.remQ F Y' (SCSparse.cl u) N (yShift 0 ((-aT : ℝ) : ℂ)) =
        SCSparse.logSeg F Y' (SCSparse.cl u) (yShift 0 ((-aT : ℝ) : ℂ)) -
          (((-aT : ℝ) : ℂ) * μE + (1 / 2 : ℂ) * Qform 0 ((-aT : ℝ) : ℂ)) := by
      rw [hrem_eq]; ring
    rw [h2_pt.1, h2_pt.2] at h2
    rw [h3_pt.1, h3_pt.2] at h3
    have hpair := real_test_pair_bound hμE_im haT0 h2.1 h3.1 hrem2 hrem3
      (hQ_le haT0 h0_norm haT_norm) (hQ_le haT0 h0_norm hnaT_norm) h2.2 h3.2
    have hL2 : Lplus 2 = max 0 (Real.log ‖F (yShift 0 (aT : ℂ))‖) := by
      dsimp only [Lplus]; rw [h2_pt.1, h2_pt.2]
    have hL3 : Lplus 3 = max 0 (Real.log ‖F (yShift 0 ((-aT : ℝ) : ℂ))‖) := by
      dsimp only [Lplus]; rw [h3_pt.1, h3_pt.2]
    rw [← hL2, ← hL3] at hpair
    have hsimp : aT⁻¹ * ((1 / 2) * (aT ^ 2 * (C₈ * B)) + aT ^ 2 * (C₇ * B)) =
        ((1 / 2) * C₈ + C₇) * aT * B := by field_simp [haT0.ne']
    linarith
  have hSL_four : SL = Lplus 0 + Lplus 1 + Lplus 2 + Lplus 3 := by
    dsimp only [SL]; rw [Fin.sum_univ_four]
  have hlin_bound : ‖μD‖ + ‖μE‖ ≤ Clin * (B + SL) := by
    have hsum_L : aT⁻¹ * (Lplus 0 + Lplus 1) + aT⁻¹ * (Lplus 2 + Lplus 3) = aT⁻¹ * SL := by
      rw [hSL_four]; ring
    have hsum_B : ((1 / 2) * C₈ + C₇) * aT * B + ((1 / 2) * C₈ + C₇) * aT * B =
        (C₈ + 2 * C₇) * aT * B := by ring
    have h1 : aT⁻¹ * SL ≤ Clin * SL := mul_le_mul_of_nonneg_right hClin_a hSL_nn
    have h2 : (C₈ + 2 * C₇) * aT * B ≤ Clin * B := mul_le_mul_of_nonneg_right hClin_b hB_nn
    linarith
  refine ⟨hlin_bound, fun ε hε v₁ v₂ hv₁ hv₂ => ?_⟩
  set r : ℝ := v₀ ε
  have hr_pos : 0 < r := hv₀_pos ε hε
  have hr_tau : 2 * r ≤ τ₇ := hv₀_tau ε hε
  have hr_one : r ≤ 1 := hv₀_one ε hε
  have hr_eps : r * (Clin + C₈ / 2 + 4 * C₇) ≤ ε := hv₀_eps ε hε
  have hv_sum : ‖v₁‖ + ‖v₂‖ ≤ 2 * r := by linarith
  have hdom := inDom_shift hu_unit hDE_le1 (hv_sum.trans hr_tau)
  have hrem_bound : ‖SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂)‖ ≤
      4 * C₇ * r ^ 2 * B := by
    have hs5 := (hS5 _ hdom.1).2 (2 * r) (by positivity)
      (fun i hi => (hdom.2 i hi).trans hv_sum)
    calc ‖SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂)‖
        ≤ C₇ * B₇ * (2 * r) ^ 2 := hs5.1
      _ ≤ C₇ * B * (2 * r) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB₇_le hC₇) (sq_nonneg _)
      _ = 4 * C₇ * r ^ 2 * B := by ring
  have hQ_bound : ‖(1 / 2 : ℂ) * Qform v₁ v₂‖ ≤ (C₈ / 2) * r ^ 2 * B := by
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real]
      norm_num
    rw [norm_mul, hhalf_norm]
    have hq := hQ_le hr_pos hv₁ hv₂
    linarith
  have hlog_eq : SCSparse.logSeg F Y' (SCSparse.cl u) (yShift v₁ v₂) =
      v₁ * μD + v₂ * μE + (1 / 2 : ℂ) * Qform v₁ v₂ +
        SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂) := by rw [hrem_eq]; ring
  have hlog_tri : ‖SCSparse.logSeg F Y' (SCSparse.cl u) (yShift v₁ v₂)‖ ≤
      ‖v₁‖ * ‖μD‖ + ‖v₂‖ * ‖μE‖ + ‖(1 / 2 : ℂ) * Qform v₁ v₂‖ +
        ‖SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂)‖ := by
    rw [hlog_eq]
    calc ‖v₁ * μD + v₂ * μE + (1 / 2 : ℂ) * Qform v₁ v₂ +
            SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂)‖
        ≤ ‖v₁ * μD + v₂ * μE + (1 / 2 : ℂ) * Qform v₁ v₂‖ +
            ‖SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂)‖ := norm_add_le _ _
      _ ≤ ‖v₁ * μD + v₂ * μE‖ + ‖(1 / 2 : ℂ) * Qform v₁ v₂‖ +
            ‖SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖v₁ * μD‖ + ‖v₂ * μE‖ + ‖(1 / 2 : ℂ) * Qform v₁ v₂‖ +
            ‖SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂)‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = ‖v₁‖ * ‖μD‖ + ‖v₂‖ * ‖μE‖ + ‖(1 / 2 : ℂ) * Qform v₁ v₂‖ +
            ‖SCSparse.remQ F Y' (SCSparse.cl u) N (yShift v₁ v₂)‖ := by
          rw [norm_mul, norm_mul]
  have hlin_term : ‖v₁‖ * ‖μD‖ + ‖v₂‖ * ‖μE‖ ≤ r * Clin * (B + SL) := by
    have h1 : ‖v₁‖ * ‖μD‖ ≤ r * ‖μD‖ := mul_le_mul_of_nonneg_right hv₁ (norm_nonneg _)
    have h2 : ‖v₂‖ * ‖μE‖ ≤ r * ‖μE‖ := mul_le_mul_of_nonneg_right hv₂ (norm_nonneg _)
    have h3 : r * (‖μD‖ + ‖μE‖) ≤ r * (Clin * (B + SL)) :=
      mul_le_mul_of_nonneg_left hlin_bound hr_pos.le
    linarith
  have hr_sq : r ^ 2 ≤ r := by
    rw [sq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr_one hr_pos.le
  have hcoef_le : r * Clin + (C₈ / 2 + 4 * C₇) * r ^ 2 ≤ ε := by
    have hstep1 : (C₈ / 2 + 4 * C₇) * r ^ 2 ≤ (C₈ / 2 + 4 * C₇) * r :=
      mul_le_mul_of_nonneg_left hr_sq (by linarith)
    linarith
  have hquad_rem : (C₈ / 2) * r ^ 2 * B + 4 * C₇ * r ^ 2 * B ≤
      (C₈ / 2 + 4 * C₇) * r ^ 2 * (B + SL) := by
    have hnn : 0 ≤ (C₈ / 2 + 4 * C₇) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
    have h1 : (C₈ / 2 + 4 * C₇) * r ^ 2 * B ≤ (C₈ / 2 + 4 * C₇) * r ^ 2 * (B + SL) :=
      mul_le_mul_of_nonneg_left (by linarith) hnn
    linarith
  have hcomb : r * Clin * (B + SL) + (C₈ / 2 + 4 * C₇) * r ^ 2 * (B + SL) =
      (r * Clin + (C₈ / 2 + 4 * C₇) * r ^ 2) * (B + SL) := by ring
  calc ‖SCSparse.logSeg F Y' (SCSparse.cl u) (yShift v₁ v₂)‖
      ≤ r * Clin * (B + SL) + (C₈ / 2) * r ^ 2 * B + 4 * C₇ * r ^ 2 * B := by linarith
    _ ≤ (r * Clin + (C₈ / 2 + 4 * C₇) * r ^ 2) * (B + SL) := by linarith
    _ ≤ ε * (B + SL) := mul_le_mul_of_nonneg_right hcoef_le (by linarith)

/-! ## §4. Main theorem `[I9]` (`i9_log_proof`) -/

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[I9] proved** (`proof/interpolation.md:163–167`, frozen statement `SCInterpNodes.lean:139`). -/
theorem i9_log_proof {m : ℕ} (Qd : Quadrature d m) (H_i7 : I7Stmt d) (H_i8 : I8CStmt d Qd) :
    I9Stmt d Qd := by
  obtain ⟨a, ha0, ha1, hp0a, hQa⟩ := quad_margin hd Qd
  obtain ⟨L₀, hL₀⟩ := H_i7 a ha0
  obtain ⟨c₈, C1₈, C₈, hc₈, hC₈, H₈⟩ := H_i8
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨τ₇, c₇, C1₇, c'₇, C3₇, C₇, hτ₇, hc₇, hc'₇, hC3₇, hC₇, H₇⟩ := hL₀ L hL
  refine ⟨τ₇, hτ₇, fun aT haT0 haT_le => ?_⟩
  set c₁ : ℝ := min c₇ c₈ / 2
  set C₁ : ℝ := max C1₇ C1₈
  set c' : ℝ := c'₇
  set C₃ : ℝ := max C3₇ c'₇
  set Clin : ℝ := max aT⁻¹ ((C₈ + 2 * C₇) * aT)
  set Deps : ℝ := Clin + C₈ / 2 + 4 * C₇
  set v₀ : ℝ → ℝ := fun ε => min (τ₇ / 2) (min 1 (ε / (Deps + 1)))
  have hc₁ : 0 < c₁ := by positivity
  have hC₃ : 0 ≤ C₃ := le_trans hC3₇ (le_max_left _ _)
  have hClin : 0 ≤ Clin := le_trans (inv_nonneg.2 haT0.le) (le_max_left _ _)
  have hDeps : 0 ≤ Deps := by dsimp only [Deps]; linarith
  have hv₀_pos : ∀ ε : ℝ, 0 < ε → 0 < v₀ ε := fun ε hε =>
    lt_min (by positivity) (lt_min zero_lt_one (div_pos hε (by linarith)))
  have hv₀_tau : ∀ ε : ℝ, 0 < ε → 2 * v₀ ε ≤ τ₇ := fun ε _ => by
    have : v₀ ε ≤ τ₇ / 2 := min_le_left _ _
    linarith
  have hv₀_one : ∀ ε : ℝ, 0 < ε → v₀ ε ≤ 1 := fun ε _ =>
    (min_le_right _ _).trans (min_le_left _ _)
  have hv₀_eps : ∀ ε : ℝ, 0 < ε → v₀ ε * Deps ≤ ε := fun ε hε => by
    have h1 : v₀ ε ≤ ε / (Deps + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : v₀ ε * Deps ≤ (ε / (Deps + 1)) * Deps := mul_le_mul_of_nonneg_right h1 hDeps
    have h3 : (ε / (Deps + 1)) * Deps ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    exact h2.trans h3
  refine ⟨c₁, C₁, c', C₃, Clin, v₀, hc₁, hc'₇, hC₃, hClin, hv₀_pos, ?_⟩
  intro V _ _ P n hn t
  obtain ⟨Z₇, hZ₇, HZ₇⟩ := H₇ V P n hn t
  obtain ⟨Z₈, hZ₈, HZ₈⟩ := H₈ V P n hn t
  have hZ₇_aug : AugCharge Qd t n c₇ C1₇ (fun w _ => Z₇ w) :=
    augCharge_of_isCharge hd Qd hZ₇
  refine ⟨fun w ρ => Z₇ w + Z₈ w ρ, augCharge_add hc₇ hc₈ hZ₇_aug hZ₈, ?_⟩
  intro w hw ρ par hpar Y' hY' hFar x₀ hx₀0 hx₀1 U _hU
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set Dset := SCArms.crowdSet H X par L
  set Nmat := SCForest.NMat H X d par
  set u : V → ℝ := pinGlue Y' (rootLabR P Qd w ρ x₀ 0) U
  have hwpre : SCGreen.wpre w t le_rfl = w := wpre_self w
  have hw' : P.bareLiveP t (SCGreen.wpre w t le_rfl) := by rw [hwpre]; exact hw
  have hY'X : Y' ⊆ X := hY'.trans (ordRoots_subset P w)
  have hu_adm : SCArms.LabelsAdm a X Y' Y' u :=
    labelsAdm_pinGlue_base hd P Qd w ρ ha1 hp0a hQa hx₀0 hx₀1 hY'
  have hI7_w := HZ₇ w t le_rfl hw'
  rw [hwpre] at hI7_w
  obtain ⟨B₇, hB₇_lb, hB₇_mom, hB₇_s5⟩ := hI7_w par hpar Y' hY'X hFar u hu_adm
  have hI8_w := HZ₈ w hw ρ par hpar Y' hY'
  have hZ₇_ge : 1 ≤ Z₇ w := hZ₇.1 w
  have hZ₈_ge : 1 ≤ Z₈ w ρ := hZ₈.1 w ρ
  set B : Finset V → ℝ := fun ω => B₇ ω + Z₈ w ρ
  refine ⟨B, fun ω => ?_, ?_, fun ω => ?_⟩
  · dsimp only [B]
    linarith [hB₇_lb ω]
  · have hfun : (fun I => Real.exp (c' * B (I ∩ Dset))) =
        (fun I => Real.exp (c' * Z₈ w ρ) * Real.exp (c' * B₇ (I ∩ Dset))) := by
      funext I
      dsimp only [B]
      rw [mul_add, Real.exp_add, mul_comm]
    rw [hfun, hcE_mul_left]
    have hcard_nn : (0 : ℝ) ≤ ((X \ Y').card : ℝ) := Nat.cast_nonneg _
    have hZsq_nn : (0 : ℝ) ≤ ∑ i ∈ Y', ‖SCSparse.gradLog
        (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc Real.exp (c' * Z₈ w ρ) * SCClock.hcE H (SCArms.extAct d X u) univ
            (fun I => Real.exp (c' * B₇ (I ∩ Dset)))
        ≤ Real.exp (c' * Z₈ w ρ) * Real.exp (C3₇ * (Z₇ w + ((X \ Y').card : ℝ) +
            ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hB₇_mom (Real.exp_pos _).le
      _ = Real.exp (c' * Z₈ w ρ + C3₇ * (Z₇ w + ((X \ Y').card : ℝ) +
            ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (C₃ * (Z₇ w + Z₈ w ρ + ((X \ Y').card : ℝ) +
            ∑ i ∈ Y', ‖SCSparse.gradLog (SCSparse.Fw H X d u Y' ∅ ∅) i (SCSparse.cl u)‖ ^ 2)) := by
          refine Real.exp_le_exp.2 ?_
          have hle1 : C3₇ ≤ C₃ := le_max_left _ _
          have hle2 : c' ≤ C₃ := le_max_right _ _
          nlinarith
  · have hB₇_le : B₇ ω ≤ B ω := by dsimp only [B]; linarith
    have hcard_nn : (0 : ℝ) ≤ ((X \ Y').card : ℝ) := Nat.cast_nonneg _
    have hsq_nn : (0 : ℝ) ≤ ∑ i ∈ Y', ‖SCSparse.gradLog
        (SCSparse.Fw H X d u Y' Dset ω) i (SCSparse.cl u)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB_nn : 0 ≤ B ω := by dsimp only [B]; linarith [hB₇_lb ω]
    have hZ₈card_le_B : Z₈ w ρ + ((X \ Y').card : ℝ) ≤ B ω := by
      dsimp only [B]; linarith [hB₇_lb ω]
    exact i9_obs_step Y' (SCSparse.Fw H X d u Y' Dset ω) u (dirD P Qd w ρ) (dirE P Qd w ρ) Nmat
      haT0 haT_le hC₇ hC₈ hB₇_le hB_nn (le_max_left _ _) (le_max_right _ _)
      hv₀_pos hv₀_tau hv₀_one hv₀_eps
      (fun i hi => ⟨(hu_adm.1 i hi).1, by linarith [(hu_adm.1 i hi).2]⟩)
      (fun i hi => (ordRoot_bounds hd P Qd w ρ hp0a hQa hx₀0 hx₀1 (hY' hi)).2)
      (sum_gradLog_mul_real_im H X d u Y' Dset ω (dirD P Qd w ρ))
      (sum_gradLog_mul_real_im H X d u Y' Dset ω (dirE P Qd w ρ))
      (hB₇_s5 ω)
      (fun α β γ hα hβ hγ =>
        (hI8_w α β γ hα hβ hγ).trans (mul_le_mul_of_nonneg_left hZ₈card_le_B hC₈))

end N
end SCInterp
end CritFPTAS
