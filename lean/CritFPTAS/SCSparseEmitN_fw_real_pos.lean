import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [FW-REAL-POS] `fw_real_pos` (PROVED)

Proves `FwRealPosStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:17–23`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset SCSparse SCArms

private lemma fNum_update_local {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V)
    (y : V → ℂ) {i : V} (hi : i ∈ Y') :
    ∃ A B : ℂ, ∀ z : ℂ, fNum H X d u Y' D ω (Function.update y i z) = A + z * B := by
  set J := jSet H (extAct d X u) D ω
  let c : Finset V → ℂ := fun I => ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ)
  let R : Finset V → ℂ := fun I =>
    ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I))
  let e : Finset V → ℂ := fun I => ellC d (u i : ℂ) (decide (i ∈ I))
  let x : Finset V → ℂ := fun I => (xSpin d (decide (i ∈ I)) : ℂ)
  refine ⟨∑ I ∈ indepSets H J, c I * (1 / e I) * R I, ∑ I ∈ indepSets H J, c I * (x I / e I) * R I,
    fun z => ?_⟩
  unfold fNum
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_prod_erase Y' _ hi]
  have hrest : ∏ k ∈ Y'.erase i, ellC d (Function.update y i z k) (decide (k ∈ I)) /
      ellC d (u k : ℂ) (decide (k ∈ I)) = R I :=
    prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [hrest, Function.update_self]
  show c I * (ellC d z (decide (i ∈ I)) / e I * R I) =
    c I * (1 / e I) * R I + z * (c I * (x I / e I) * R I)
  unfold ellC
  rw [add_div]
  ring

private lemma fNum_cl_real_pos {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) {d : ℕ} (hd : 2 ≤ d) (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1)
    (x : V → ℝ) (hx : ∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ fNum H X d u Y' D ω (cl x) = (r : ℂ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let ellR : ℝ → Bool → ℝ := fun y b => 1 + y * xSpin d b
  have hell_eq : ∀ (y : ℝ) (b : Bool), ellC d (y : ℂ) b = ((ellR y b : ℝ) : ℂ) := by
    intro y b; simp [ellC, ellR]
  have hell_u_pos : ∀ i ∈ Y', ∀ b : Bool, 0 < ellR (u i) b := by
    intro i hi b
    unfold ellR xSpin
    cases b
    · have : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu i hi).1 (by positivity)
      simp only [Bool.false_eq_true, if_false]; linarith
    · simp only [if_true]; linarith [(hu i hi).2]
  have hell_x_nn : ∀ i ∈ Y', ∀ b : Bool, 0 ≤ ellR (x i) b := by
    intro i hi b
    unfold ellR xSpin
    cases b
    · have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
      simp only [Bool.false_eq_true, if_false]; linarith
    · simp only [if_true]; linarith [(hx i hi).2]
  have hell_x_false_pos : ∀ i ∈ Y', 0 < ellR (x i) false := by
    intro i hi
    unfold ellR xSpin
    have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
    simp only [Bool.false_eq_true, if_false]; linarith
  set J := jSet H (extAct d X u) D ω
  set r : ℝ := ∑ I ∈ indepSets H J, (∏ v ∈ I, extAct d X u v) *
      ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) with hr_def
  refine ⟨r, ?_, ?_⟩
  · have h0 : (∅ : Finset V) ∈ indepSets H J :=
      SCClock.mem_indepSets.2 ⟨empty_subset _, fun v hv => absurd hv (notMem_empty v)⟩
    have hterm_pos : 0 < (∏ v ∈ (∅ : Finset V), extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ (∅ : Finset V))) /
          ellR (u i) (decide (i ∈ (∅ : Finset V))) := by
      rw [prod_empty, one_mul]
      refine Finset.prod_pos fun i hi => ?_
      simp only [notMem_empty, decide_false]
      exact div_pos (hell_x_false_pos i hi) (hell_u_pos i hi false)
    have hterm_nn : ∀ I ∈ indepSets H J, 0 ≤ (∏ v ∈ I, extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) := fun I _ =>
      mul_nonneg (prod_nonneg fun v _ => hact v)
        (prod_nonneg fun i hi => div_nonneg (hell_x_nn i hi _) (hell_u_pos i hi _).le)
    exact lt_of_lt_of_le hterm_pos (single_le_sum hterm_nn h0)
  · unfold fNum
    rw [hr_def]
    push_cast
    refine sum_congr rfl fun I _ => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [cl, hell_eq]

/-- `SCSparse.Fw` is multiaffine, real-positive on `[0,1]^{Y'}` with real `μ` (`proof/sparse.md:17–23`). -/
theorem fw_real_pos_proof {d : ℕ} (hd : 2 ≤ d) : FwRealPosStmt d := by
  intro V _ _ H _ X u Y' D ω hact hu
  have hMA : IsMultiAffine Y' (Fw H X d u Y' D ω) := by
    refine ⟨fun y y' hyy' => ?_, fun i hi y => ?_⟩
    · unfold Fw fNum
      congr 1
      refine sum_congr rfl fun I _ => ?_
      congr 1
      exact prod_congr rfl fun k hk => by rw [hyy' k hk]
    · obtain ⟨A, B, hAB⟩ := fNum_update_local H X d u Y' D ω y hi
      have hy : y = Function.update y i (y i) := (Function.update_eq_self i y).symm
      unfold dPart Fw
      conv_lhs => rw [hy]
      rw [hAB (y i), hAB 0, hAB 1]
      ring
  have hRPos : RealPosOn Y' (Fw H X d u Y' D ω) := by
    intro x hx
    obtain ⟨rx, hrx, hfx⟩ := fNum_cl_real_pos H X hd u Y' D ω hact hu x hx
    obtain ⟨ru, hru, hfu⟩ :=
      fNum_cl_real_pos H X hd u Y' D ω hact hu u (fun i hi => ⟨(hu i hi).1, (hu i hi).2.le⟩)
    unfold Fw
    rw [hfx, hfu, ← Complex.ofReal_div]
    exact ⟨by simp, by simpa using div_pos hrx hru⟩
  refine ⟨hMA, hRPos, fun i hi => ?_⟩
  have hcl_upd : ∀ (c : ℝ), Function.update (cl u) i (c : ℂ) = cl (Function.update u i c) := by
    intro c; funext v
    by_cases hvi : v = i
    · subst hvi; simp [cl]
    · simp [cl, Function.update_of_ne hvi]
  have h1 : (Fw H X d u Y' D ω (Function.update (cl u) i 1)).im = 0 := by
    have h := hRPos (Function.update u i 1) fun j hj => by
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; exact ⟨(hu j hj).1, (hu j hj).2.le⟩
    have heq : Function.update (cl u) i (1 : ℂ) = cl (Function.update u i 1) := by
      simpa using hcl_upd 1
    rw [heq]; exact h.1
  have h0 : (Fw H X d u Y' D ω (Function.update (cl u) i 0)).im = 0 := by
    have h := hRPos (Function.update u i 0) fun j hj => by
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; exact ⟨(hu j hj).1, (hu j hj).2.le⟩
    have heq : Function.update (cl u) i (0 : ℂ) = cl (Function.update u i 0) := by
      simpa using hcl_upd 0
    rw [heq]; exact h.1
  have huR := hRPos u (fun j hj => ⟨(hu j hj).1, (hu j hj).2.le⟩)
  unfold gradLog dPart
  set a := Fw H X d u Y' D ω (Function.update (cl u) i 1)
  set b := Fw H X d u Y' D ω (Function.update (cl u) i 0)
  set c := Fw H X d u Y' D ω (cl u)
  have ha : a = (a.re : ℂ) := Complex.ext rfl (by simpa using h1)
  have hb : b = (b.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have hc : c = (c.re : ℂ) := Complex.ext rfl (by simpa using huR.1)
  rw [ha, hb, hc, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  simp

end N
end SCSparseEmit
end CritFPTAS
