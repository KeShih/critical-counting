import CritFPTAS.CA1V2_P16_alt_agy_OptVar

/-!
# CA-1 v2, P16 (`altAgy`). Permanent-Collision Discrepancy of Bucket 1 (`OptDisc`)

Bounds `|(∑ γ ∈ predOptComps, cutOptW γ).re - P16.linear (rPred ...) w| ≤ C_disc * ρu * scoreE`
via a 1D Schur distance kernel + `schur_sq_sum_le` + `target_pi_count_rObs` (`bWall_paid1`) under
the single hypothesis `hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 4. Permanent-collision discrepancy of Bucket 1 (`perm_collision_discrepancy_le`) -/

section PermDiscrepancy
open scoped Classical
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- Elementary linear-times-geometric sum bound: `∑ n ∈ range N, n * q^n ≤ (1 - q)⁻²`. -/
private lemma sum_nat_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ range N, (n : ℝ) * q ^ n ≤ (1 - q)⁻¹ ^ 2 := by
  have h1 := altNamed.sum_succ_pow_le hq0 hq1 N
  have hle : ∑ n ∈ range N, (n : ℝ) * q ^ n ≤ ∑ n ∈ range N, ((n : ℝ) + 1) * q ^ n :=
    sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0 n)
  refine hle.trans (h1.trans (le_of_eq ?_))
  rw [one_div, inv_pow]

/-- Elementary `k ≥ 1` linear-times-geometric sum bound: `∑ k ∈ range K, (if 1 ≤ k then k * r^k else 0) ≤ 4 * r`
for `0 ≤ r ≤ 1/2`. -/
private lemma sum_pos_nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (K : ℕ) :
    ∑ k ∈ range K, (if 1 ≤ k then (k : ℝ) * r ^ k else 0) ≤ 4 * r := by
  cases K with
  | zero => simp; linarith
  | succ K =>
    rw [Finset.sum_range_succ']
    have h0 : ¬ (1 ≤ 0) := by omega
    have hs : ∀ k : ℕ, 1 ≤ k + 1 := fun _ => Nat.succ_le_succ (Nat.zero_le _)
    simp only [h0, hs, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_one, pow_succ']
    have hpull : ∑ k ∈ range K, ((k : ℝ) + 1) * (r * r ^ k) =
        r * ∑ k ∈ range K, ((k : ℝ) + 1) * r ^ k := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun k _ => by ring
    rw [hpull]
    have h1 := altNamed.sum_succ_pow_le hr0 (by linarith : r < 1) K
    have hinv : 1 / (1 - r) ^ 2 ≤ 4 := by
      have hpos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
      rw [div_le_iff₀ hpos]
      nlinarith
    calc r * ∑ k ∈ range K, ((k : ℝ) + 1) * r ^ k ≤ r * 4 :=
          mul_le_mul_of_nonneg_left (h1.trans hinv) hr0
      _ = 4 * r := mul_comm r 4

/-- Explicit constant for the 1D Schur row/column sum of the permanent-collision kernel. -/
def discKernelConst : ℝ :=
  let g := D0.gap d (D0.small hd ε)
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  let iL := (1 - optLRate hd ε)⁻¹
  let iG := (1 - optGRate hd ε)⁻¹
  optDegBase hd ε h *
    (8 * (spanK : ℝ) * iL * iG +
      4 * iL ^ 2 * iG +
      4 * iL * iG ^ 2 +
      2 * (4 * (g : ℝ) + 1) * iL * iG)

theorem discKernelConst_nonneg : 0 ≤ discKernelConst hd ε h := by
  have h1 := optDegBase_nonneg hd ε h
  have hL : 0 < 1 - optLRate hd ε := by linarith [optLRate_lt_one hd ε h]
  have hG : 0 < 1 - optGRate hd ε := by linarith [optGRate_lt_one hd ε]
  unfold discKernelConst; dsimp only; positivity

/-- Explicit constant `C_disc` for the permanent-collision discrepancy of Bucket 1. -/
def C_disc : ℝ :=
  ((d : ℝ) - 1) * (d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
    discKernelConst hd ε h * Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1))

theorem C_disc_nonneg : 0 ≤ C_disc hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := (optPref_pos hd ε h).le
  have h2 := n16ASumConst_nonneg hd ε h
  have h3 := discKernelConst_nonneg hd ε h
  unfold C_disc
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) h1) h2) h3)
    (Real.sqrt_nonneg _)

/-- Symmetric ℕ distance `|a - b|`. -/
private def natDist (a b : ℕ) : ℕ := max (a - b) (b - a)

private lemma card_natDist_le {N : ℕ} (a B : ℕ) :
    ((univ : Finset (Fin N)).filter fun b => natDist a b.val ≤ B).card ≤ 2 * B + 1 := by
  have hsub : ((univ : Finset (Fin N)).filter fun b => natDist a b.val ≤ B).image Fin.val ⊆
      Icc (a - B) (a + B) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hd : natDist a b.val ≤ B := (mem_filter.mp hb).2
    unfold natDist at hd
    rw [mem_Icc]
    omega
  rw [← Finset.card_image_of_injOn (f := Fin.val) (fun _ _ _ _ h => Fin.ext h)]
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

private lemma sum_le_five_fiber {α : Type*} {n1 n2 : ℕ}
    (S : Finset α) (Kmax Lmax Gmax : ℕ)
    (f1 : α → ℕ) (f2 : α → Fin n2) (f3 f4 f5 : α → ℕ)
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h1 : ∀ x ∈ S, f1 x < n1) (h3 : ∀ x ∈ S, f3 x < Kmax)
    (h4 : ∀ x ∈ S, f4 x < Lmax) (h5 : ∀ x ∈ S, f5 x < Gmax) :
    ∑ x ∈ S, w x ≤
      ∑ j : Fin n1, ∑ s : Fin n2, ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        ∑ x ∈ S.filter (fun x => f1 x = j.val ∧ f2 x = s ∧ f3 x = k ∧ f4 x = l ∧ f5 x = G), w x := by
  classical
  have step1 := sum_le_sum_filter_of_exists S (univ : Finset (Fin n1)) (fun j x => f1 x = j.val) w hw
    (fun x hx => ⟨⟨f1 x, h1 x hx⟩, mem_univ _, rfl⟩)
  refine step1.trans (sum_le_sum fun j _ => ?_)
  let S1 := S.filter (fun x => f1 x = j.val)
  have step2 := sum_le_sum_filter_of_exists S1 (univ : Finset (Fin n2)) (fun s x => f2 x = s) w hw
    (fun x _ => ⟨f2 x, mem_univ _, rfl⟩)
  refine step2.trans (sum_le_sum fun s _ => ?_)
  let S2 := S1.filter (fun x => f2 x = s)
  have step3 := sum_le_sum_filter_of_exists S2 (range Kmax) (fun k x => f3 x = k) w hw
    (fun x hx => ⟨f3 x, mem_range.mpr (h3 x (mem_filter.mp (mem_filter.mp hx).1).1), rfl⟩)
  refine step3.trans (sum_le_sum fun k _ => ?_)
  let S3 := S2.filter (fun x => f3 x = k)
  have step4 := sum_le_sum_filter_of_exists S3 (range Lmax) (fun l x => f4 x = l) w hw
    (fun x hx => ⟨f4 x, mem_range.mpr (h4 x (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1), rfl⟩)
  refine step4.trans (sum_le_sum fun l _ => ?_)
  let S4 := S3.filter (fun x => f4 x = l)
  have step5 := sum_le_sum_filter_of_exists S4 (range Gmax) (fun G x => f5 x = G) w hw
    (fun x hx => ⟨f5 x, mem_range.mpr (h5 x (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1), rfl⟩)
  refine step5.trans (sum_le_sum fun G _ => le_of_eq (sum_congr ?_ fun _ _ => rfl))
  ext x; simp only [S4, S3, S2, S1, mem_filter]; tauto

/-- Pure arithmetic bound for the 1D Schur distance kernel triple sum. -/
private lemma disc_triple_sum_le {r0 qL qG : ℝ} (hr0 : 0 ≤ r0) (hr1 : r0 ≤ 1 / 2)
    (hL0 : 0 ≤ qL) (hL1 : qL < 1) (hG0 : 0 ≤ qG) (hG1 : qG < 1)
    (spanK g Kmax Lmax Gmax : ℕ) :
    ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
      (if 1 ≤ k then
        (2 * (spanK : ℝ) * (k : ℝ) + 2 * (l : ℝ) + 2 * (G : ℝ) + (4 * (g : ℝ) + 1)) *
          r0 ^ k * qL ^ l * qG ^ G
      else 0) ≤
    (8 * (spanK : ℝ) * (1 - qL)⁻¹ * (1 - qG)⁻¹ +
      4 * (1 - qL)⁻¹ ^ 2 * (1 - qG)⁻¹ +
      4 * (1 - qL)⁻¹ * (1 - qG)⁻¹ ^ 2 +
      2 * (4 * (g : ℝ) + 1) * (1 - qL)⁻¹ * (1 - qG)⁻¹) * r0 := by
  let sK := ∑ k ∈ range Kmax, (if 1 ≤ k then r0 ^ k else 0)
  let sK1 := ∑ k ∈ range Kmax, (if 1 ≤ k then (k : ℝ) * r0 ^ k else 0)
  let sL := ∑ l ∈ range Lmax, qL ^ l
  let sL1 := ∑ l ∈ range Lmax, (l : ℝ) * qL ^ l
  let sG := ∑ G ∈ range Gmax, qG ^ G
  let sG1 := ∑ G ∈ range Gmax, (G : ℝ) * qG ^ G
  have hfac (A : ℝ) (f1 f2 f3 : ℕ → ℝ) :
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax, A * f1 k * f2 l * f3 G =
      A * (∑ k ∈ range Kmax, f1 k) * (∑ l ∈ range Lmax, f2 l) * (∑ G ∈ range Gmax, f3 G) := by
    calc ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax, A * f1 k * f2 l * f3 G
        = ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, (A * f1 k * f2 l) * ∑ G ∈ range Gmax, f3 G := by
          refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ k ∈ range Kmax, ∑ l ∈ range Lmax, (A * f1 k) * f2 l) * ∑ G ∈ range Gmax, f3 G := by
          simp_rw [← Finset.sum_mul]
      _ = (∑ k ∈ range Kmax, (A * f1 k) * ∑ l ∈ range Lmax, f2 l) * ∑ G ∈ range Gmax, f3 G := by
          congr 1; refine sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ((∑ k ∈ range Kmax, A * f1 k) * ∑ l ∈ range Lmax, f2 l) * ∑ G ∈ range Gmax, f3 G := by
          rw [← Finset.sum_mul]
      _ = A * (∑ k ∈ range Kmax, f1 k) * (∑ l ∈ range Lmax, f2 l) * ∑ G ∈ range Gmax, f3 G := by
          rw [← Finset.mul_sum]
  have hterm_eq (k l G : ℕ) :
      (if 1 ≤ k then
        (2 * (spanK : ℝ) * (k : ℝ) + 2 * (l : ℝ) + 2 * (G : ℝ) + (4 * (g : ℝ) + 1)) *
          r0 ^ k * qL ^ l * qG ^ G else 0) =
      ((2 * (spanK : ℝ)) * (if 1 ≤ k then (k : ℝ) * r0 ^ k else 0) * qL ^ l * qG ^ G +
        2 * (if 1 ≤ k then r0 ^ k else 0) * ((l : ℝ) * qL ^ l) * qG ^ G) +
      (2 * (if 1 ≤ k then r0 ^ k else 0) * qL ^ l * ((G : ℝ) * qG ^ G) +
        (4 * (g : ℝ) + 1) * (if 1 ≤ k then r0 ^ k else 0) * qL ^ l * qG ^ G) := by
    by_cases hk : 1 ≤ k <;> simp [hk]
    ring
  have hdecomp :
      ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        (if 1 ≤ k then
          (2 * (spanK : ℝ) * (k : ℝ) + 2 * (l : ℝ) + 2 * (G : ℝ) + (4 * (g : ℝ) + 1)) *
            r0 ^ k * qL ^ l * qG ^ G else 0) =
      2 * (spanK : ℝ) * sK1 * sL * sG +
      2 * sK * sL1 * sG +
      2 * sK * sL * sG1 +
      (4 * (g : ℝ) + 1) * sK * sL * sG := by
    simp_rw [hterm_eq, Finset.sum_add_distrib]
    rw [hfac (2 * (spanK : ℝ)) (fun k => if 1 ≤ k then (k : ℝ) * r0 ^ k else 0) (fun l => qL ^ l) (fun G => qG ^ G),
        hfac 2 (fun k => if 1 ≤ k then r0 ^ k else 0) (fun l => (l : ℝ) * qL ^ l) (fun G => qG ^ G),
        hfac 2 (fun k => if 1 ≤ k then r0 ^ k else 0) (fun l => qL ^ l) (fun G => (G : ℝ) * qG ^ G),
        hfac (4 * (g : ℝ) + 1) (fun k => if 1 ≤ k then r0 ^ k else 0) (fun l => qL ^ l) (fun G => qG ^ G)]
    dsimp only [sK, sK1, sL, sL1, sG, sG1]
    ring
  rw [hdecomp]
  have hK_le : sK ≤ 2 * r0 := geom_sum_pos_le hr0 hr1 Kmax
  have hK1_le : sK1 ≤ 4 * r0 := sum_pos_nat_mul_pow_le hr0 hr1 Kmax
  have hL_le : sL ≤ (1 - qL)⁻¹ := geom_sum_le_inv hL0 hL1 Lmax
  have hL1_le : sL1 ≤ (1 - qL)⁻¹ ^ 2 := sum_nat_mul_pow_le hL0 hL1 Lmax
  have hG_le : sG ≤ (1 - qG)⁻¹ := geom_sum_le_inv hG0 hG1 Gmax
  have hG1_le : sG1 ≤ (1 - qG)⁻¹ ^ 2 := sum_nat_mul_pow_le hG0 hG1 Gmax
  have hsK_nn : 0 ≤ sK := sum_nonneg fun k _ => by split_ifs <;> positivity
  have hsK1_nn : 0 ≤ sK1 := sum_nonneg fun k _ => by split_ifs <;> positivity
  have hsL_nn : 0 ≤ sL := sum_nonneg fun _ _ => pow_nonneg hL0 _
  have hsL1_nn : 0 ≤ sL1 := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hL0 _)
  have hsG_nn : 0 ≤ sG := sum_nonneg fun _ _ => pow_nonneg hG0 _
  have hsG1_nn : 0 ≤ sG1 := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hG0 _)
  have hiL_nn : 0 ≤ (1 - qL)⁻¹ := inv_nonneg.mpr (by linarith only [hL1])
  have hiG_nn : 0 ≤ (1 - qG)⁻¹ := inv_nonneg.mpr (by linarith only [hG1])
  have h1 : 2 * (spanK : ℝ) * sK1 * sL * sG ≤
      2 * (spanK : ℝ) * (4 * r0) * (1 - qL)⁻¹ * (1 - qG)⁻¹ := by gcongr
  have h2 : 2 * sK * sL1 * sG ≤
      2 * (2 * r0) * (1 - qL)⁻¹ ^ 2 * (1 - qG)⁻¹ := by gcongr
  have h3 : 2 * sK * sL * sG1 ≤
      2 * (2 * r0) * (1 - qL)⁻¹ * (1 - qG)⁻¹ ^ 2 := by gcongr
  have h4 : (4 * (g : ℝ) + 1) * sK * sL * sG ≤
      (4 * (g : ℝ) + 1) * (2 * r0) * (1 - qL)⁻¹ * (1 - qG)⁻¹ := by gcongr
  refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans (le_of_eq (by ring))

/-- A failed obstacle test for a predicted record forces its mark close to a permanent. -/
private lemma collision_witness (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t) :
  let Sbad := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => ¬ D4.obstacles (plan hd Q ε h).block (permanents x.P w) xI.2.recd)
  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  ∀ xI ∈ Sbad, ∃ o : Fin (x.t + 1),
      o.val ∈ permanents x.P w ∧
      natDist xI.2.recd.base.tmark o.val ≤
        xI.2.recd.base.Gst + spanK * xI.2.recd.base.kDeg + xI.2.recd.base.lCont + 2 * g := by
  classical
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  let Sbad := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => ¬ D4.obstacles (plan hd Q ε h).block (permanents x.P w) xI.2.recd)
  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  have hcoll : ∀ xI ∈ Sbad, ∃ o : Fin (x.t + 1),
      o.val ∈ permanents x.P w ∧
      natDist xI.2.recd.base.tmark o.val ≤
        xI.2.recd.base.Gst + spanK * xI.2.recd.base.kDeg + xI.2.recd.base.lCont + 2 * g := by
    intro xI hxI
    obtain ⟨hmem, hnotObs⟩ := mem_filter.mp hxI
    obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
    have hnw : xI.2.recd.base.tkind ≠ .wall := by rw [hpred.1.1]; decide
    have hforb : xI.2.recd.base.forb = ∅ := by
      obtain ⟨_, _, _, _, front, q_back, _, _, _, _, _, _, _, _, _, _, hfa, hqb, hIeq⟩ :=
        optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec (isOptForePart_of_isPredPart hpred)
      have hrows_list : xI.2.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
        rw [hIeq, emit_nil_recd]; simp [D4.project]
      have hall_none : ∀ r ∈ xI.2.recd.base.rows, r.alt = none := by
        intro r hr_m
        rw [hrows_list] at hr_m
        rcases List.mem_append.mp hr_m with hf | hb
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
          obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa hq; rfl
        · rcases List.mem_singleton.mp hb with rfl
          rcases hqb with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      unfold IRec.forb
      clear hrows_list
      revert hall_none
      generalize xI.2.recd.base.rows = ls
      intro hall_none
      induction ls with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.map_cons, List.foldr_cons]
        have hr0 : r.forbWin = ∅ := by unfold RowD.forbWin; rw [hall_none r List.mem_cons_self]
        rw [hr0, empty_union]
        exact ih (fun r' hr' => hall_none r' (List.mem_cons_of_mem _ hr'))
    have hnotDisj : ¬ Disjoint (xI.2.recd.base.pad (plan hd Q ε h).block.toV1) (obsOf g (permanents x.P w)) := by
      intro hdj
      apply hnotObs
      unfold D4.obstacles
      rw [hforb, if_neg hnw]
      exact ⟨Finset.disjoint_empty_left _, hdj⟩
    rw [Finset.not_disjoint_iff] at hnotDisj
    obtain ⟨t0, ht0_pad, ht0_obs⟩ := hnotDisj
    obtain ⟨o, ho_perm, ht0_o⟩ := mem_biUnion.mp ht0_obs
    have ho_le : o ≤ x.t := P3.perm_bound x w o ho_perm
    refine ⟨⟨o, Nat.lt_succ_of_le ho_le⟩, ho_perm, ?_⟩
    have hpad_card := free_pad_card_le hd Q ε h p x hr ⟨hidx, hsp, hnw⟩
    have hpad_icc := mem_Icc.mp ht0_pad
    have ho_icc := mem_Icc.mp ht0_o
    -- Also `first ≤ tmark ≤ last` from `free_one_part`
    obtain ⟨B, v0, ha, _, _, _, _, _, hw_B, hterm₀, hstr₀, hpiv, hmark, _, _, _, hord⟩ :=
      free_one_part hd hr hg ⟨hidx, hsp, hnw⟩
    have hin := (P23.sentinel_valid (plan hd Q ε h) p x (n := rounds (plan hd Q ε h) p x ∅) hr hg ha).1
    have hpiv_in : ∀ u0 ∈ B.stretch ++ [v0], u0.s ≤ P12.pivot u0 ∧ P12.pivot u0 ≤ u0.e := by
      intro u0 hu0
      have hle : u0.s ≤ u0.e := hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp (hw_B.symm ▸ hu0))
      have hpos := (hin.pos u0 (hw_B.symm ▸ hu0)).2
      unfold WWord.StPos at hpos; unfold P12.pivot
      cases hst : u0.st <;> simp [hst, WSt.cdPiv, hle] at hpos ⊢
      exact hpos
    have htm_bounds : xI.2.recd.base.first ≤ xI.2.recd.base.tmark ∧
        xI.2.recd.base.tmark ≤ xI.2.recd.base.last := by
      have hv0_p := hpiv_in v0 (by simp)
      have hlast : xI.2.recd.base.last = v0.e := by rw [IRec.last, hterm₀]
      rw [hmark, hlast]
      refine ⟨?_, hv0_p.2⟩
      cases hBs : B.stretch with
      | nil => rw [IRec.first, hstr₀, hBs, hterm₀]; exact hv0_p.1
      | cons w0 ws =>
        rw [IRec.first, hstr₀, hBs]; change w0.s ≤ P12.pivot v0
        have hw0_p := hpiv_in w0 (by rw [hBs]; simp)
        rw [hBs] at hord
        have hlt : P12.pivot w0 < P12.pivot v0 := (List.pairwise_cons.mp hord).1 _ (by simp)
        omega
    have hcard_pad : (xI.2.recd.base.pad (plan hd Q ε h).block.toV1).card =
        xI.2.recd.base.last + g - 1 + 1 - (xI.2.recd.base.first - 1) := by
      simp only [IRec.pad, padIv, ell0, Nat.card_Icc]; rfl
    dsimp only at hpad_card
    rw [hcard_pad] at hpad_card
    dsimp only [IRec.pad, padIv, ell0, spanK, g] at hpad_icc ho_icc hpad_card ⊢
    change xI.2.recd.base.first - 1 ≤ t0 ∧ t0 ≤ xI.2.recd.base.last + (plan hd Q ε h).block.g - 1 at hpad_icc
    change o - 1 ≤ t0 ∧ t0 ≤ o + (plan hd Q ε h).block.g - 1 at ho_icc
    unfold natDist
    omega
  exact hcoll

/-- Sum the routes at a given mark, slot, profile size, and terminal type. -/
private lemma collision_term (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (j : Fin x.t) (s : Fin d) (k l G : ℕ) (hk : 1 ≤ k) (t_back : CTerm) :
  let Sbad := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => ¬ D4.obstacles (plan hd Q ε h).block (permanents x.P w) xI.2.recd)
  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  let r0 : ℝ := D0.tube hd ε h * optDegBase hd ε h
  let Ssub := Sbad.filter (fun xI =>
    xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s ∧
    xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G)
  ∑ xI ∈ Ssub.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some t_back),
    ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
  optPref hd ε h * (r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G) *
    Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
    |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
      { D4.vacant j.val s .fore with term := t_back }| := by
  classical
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  let Sbad := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => ¬ D4.obstacles (plan hd Q ε h).block (permanents x.P w) xI.2.recd)
  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  let r0 : ℝ := D0.tube hd ε h * optDegBase hd ε h
  let Ssub := Sbad.filter (fun xI =>
    xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s ∧
    xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G)
  let St := Ssub.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some t_back)
  let F0 : ℝ := Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
    |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
      { D4.vacant j.val s .fore with term := t_back }|
  have hF0 : 0 ≤ F0 := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  let padB : ℕ := G + spanK * k + l + (g + 1)
  have h1 : ∑ xI ∈ St, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      ∑ z ∈ P12.profiles hd ε h k l G,
        ∑ xI ∈ St.filter (fun xI => P12.FitsProfile xI.2 z),
          ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
    sum_le_sum_filter_of_exists St (P12.profiles hd ε h k l G)
      (fun z xI => P12.FitsProfile xI.2 z) _ (fun _ => norm_nonneg _) fun xI hxI => by
        obtain ⟨hxSub, _⟩ := mem_filter.mp hxI
        obtain ⟨hxBad, _, _, hk', hl', hG'⟩ := mem_filter.mp hxSub
        obtain ⟨hiso, hpred, _, _, _, _⟩ := mem_filter.mp (mem_filter.mp hxBad).1
        obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
        obtain ⟨_, z, hz, hfit⟩ := free_has_profile hd Q ε h p x hr ⟨hidx, hsp, by rw [hpred.1.1]; decide⟩
        rw [hk', hl', hG'] at hz
        exact ⟨z, hz, hfit⟩
  have hz_bd (z : Profile d) (_ : z ∈ P12.profiles hd ε h k l G) :
      ∑ xI ∈ St.filter (fun xI => P12.FitsProfile xI.2 z),
        ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      P12.altCodex.routeCount hd Q ε h k z *
        P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
        (∏ i : Fin z.1,
          ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
        Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
          D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
        (D0.tube hd ε h) ^ k * F0 := by
    let Sz := St.filter (fun xI => P12.FitsProfile xI.2 z)
    have hinj : Set.InjOn Prod.fst (Sz : Set (P21.Path.Index d x.t × Part d x.t)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hx₁t, _⟩ := mem_filter.mp hx₁
      obtain ⟨hx₂t, _⟩ := mem_filter.mp hx₂
      obtain ⟨hx₁s, htb₁⟩ := mem_filter.mp hx₁t
      obtain ⟨hx₂s, htb₂⟩ := mem_filter.mp hx₂t
      obtain ⟨hx₁b, htm₁, hts₁, _, _, _⟩ := mem_filter.mp hx₁s
      obtain ⟨hx₂b, htm₂, hts₂, _, _, _⟩ := mem_filter.mp hx₂s
      obtain ⟨hiso₁, hpred₁, hdec₁, _, _, _⟩ := mem_filter.mp (mem_filter.mp hx₁b).1
      obtain ⟨hiso₂, hpred₂, hdec₂, _, _, _⟩ := mem_filter.mp (mem_filter.mp hx₂b).1
      obtain ⟨hidx₁, hsp₁⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso₁)
      obtain ⟨hidx₂, hsp₂⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso₂)
      have hrows_eq : x₁.2.recd.base.rows.getLast? = x₂.2.recd.base.rows.getLast? := by
        obtain ⟨_, _, _, j₁, f₁, qb₁, _, _, _, _, _, _, _, htm₁', _, _, _, hqb₁, hI₁⟩ :=
          optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx₁ hsp₁ hdec₁ (isOptForePart_of_isPredPart hpred₁)
        obtain ⟨_, _, _, j₂, f₂, qb₂, _, _, _, _, _, _, _, htm₂', _, _, _, hqb₂, hI₂⟩ :=
          optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx₂ hsp₂ hdec₂ (isOptForePart_of_isPredPart hpred₂)
        have hr1 : x₁.2.recd.base.rows = f₁.map Prod.fst ++ [qb₁.1] := by
          rw [hI₁, emit_nil_recd]; simp [D4.project]
        have hr2 : x₂.2.recd.base.rows = f₂.map Prod.fst ++ [qb₂.1] := by
          rw [hI₂, emit_nil_recd]; simp [D4.project]
        rw [hr1, List.getLast?_append_of_ne_nil _ (by simp)] at htb₁ ⊢
        rw [hr2, List.getLast?_append_of_ne_nil _ (by simp)] at htb₂ ⊢
        have ht1 : qb₁.1.term = t_back := by simpa using htb₁
        have ht2 : qb₂.1.term = t_back := by simpa using htb₂
        have hqb1_eq : qb₁.1 = { D4.vacant j.val s .fore with term := t_back } := by
          rw [htm₁'.symm.trans htm₁, hts₁] at hqb₁
          rcases hqb₁ with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rw [← ht1] <;> rfl
        have hqb2_eq : qb₂.1 = { D4.vacant j.val s .fore with term := t_back } := by
          rw [htm₂'.symm.trans htm₂, hts₂] at hqb₂
          rcases hqb₂ with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rw [← ht2] <;> rfl
        simp [hqb1_eq, hqb2_eq]
      exact Prod.ext heq (optFore_unique_of_idx_tslot_term hd (plan hd Q ε h) p x hr hg w hidx₂
        (heq ▸ hsp₁) hsp₂ hdec₁ hdec₂ (isOptForePart_of_isPredPart hpred₁)
        (isOptForePart_of_isPredPart hpred₂) (hts₁.trans hts₂.symm) hrows_eq)
    have hcard_le : (Sz.card : ℝ) ≤ P12.altCodex.routeCount hd Q ε h k z := by
      rw [← Finset.card_image_of_injOn hinj]
      refine free_count_routes_tmark hd Q ε h p x hr ht (j := j.val) (k := k) (z := z)
        (Sz.image Prod.fst) fun idx0 hidx0 => ?_
      obtain ⟨xI, hxI, rfl⟩ := mem_image.mp hidx0
      obtain ⟨hxIt, hfit⟩ := mem_filter.mp hxI
      obtain ⟨hxIs, _⟩ := mem_filter.mp hxIt
      obtain ⟨hxIb, htm, _, hk', _, _⟩ := mem_filter.mp hxIs
      obtain ⟨hiso, hpred, _, _, _, _⟩ := mem_filter.mp (mem_filter.mp hxIb).1
      obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
      exact ⟨xI.2, ⟨hidx, hsp, by rw [hpred.1.1]; decide⟩, htm, hk', hfit⟩
    have hterm : ∀ xI ∈ Sz, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
        (D0.tube hd ε h) ^ k * P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
          Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
            D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F0 := by
      intro xI hxI
      obtain ⟨hxIt, hfit⟩ := mem_filter.mp hxI
      obtain ⟨hxIs, htb⟩ := mem_filter.mp hxIt
      obtain ⟨hxIb, htm, hts, hk', hl', hG'⟩ := mem_filter.mp hxIs
      obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp (mem_filter.mp hxIb).1
      obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
      have hbd := optFore_rawExactNoMul_le hd Q ε h p x hr ht w η a hu hzv hidx hsp hdec
        (isOptForePart_of_isPredPart hpred) hfit htm hts htb
      dsimp only at hbd
      rw [hk', hl', hG'] at hbd
      exact hbd.trans (le_of_eq (by unfold F0 padB spanK g; ring))
    have hfac_nn : 0 ≤ (D0.tube hd ε h) ^ k *
        P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
        (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
        Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
          D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F0 := by
      have hsc : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
        unfold P12.altCodex.scale
        exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
          (pow_nonneg (zero_le_one.trans (stagePrice_one d)) _))
          (pow_nonneg (thetaW_pos hd).le _)
      have hpr : 0 ≤ ∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i) :=
        prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (by linarith only [hd']) (abs_nonneg _))
          (pow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.exp_pos _).le) _)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hsc) hpr)
        (Real.exp_pos _).le) hF0
    calc ∑ xI ∈ Sz, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖
        ≤ ∑ _xI ∈ Sz, _ := sum_le_sum hterm
      _ = (Sz.card : ℝ) * _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ P12.altCodex.routeCount hd Q ε h k z * _ := mul_le_mul_of_nonneg_right hcard_le hfac_nn
      _ = _ := by ring
  refine (h1.trans (sum_le_sum hz_bd)).trans ?_
  have hprof := profile_weighted_sum_le hd ε h Q (k := k) (l := l) (G := G) hk
  dsimp only at hprof
  have hfact : ∑ z ∈ P12.profiles hd ε h k l G,
      P12.altCodex.routeCount hd Q ε h k z *
        P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
        (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
        Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
          D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
        (D0.tube hd ε h) ^ k * F0 =
      ((∑ z ∈ P12.profiles hd ε h k l G,
        P12.altCodex.routeCount hd Q ε h k z *
          P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i))) *
        Real.exp ((D0.small hd ε / 2) * (padB : ℝ) +
          D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ))) *
      ((D0.tube hd ε h) ^ k * F0) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; ring
  rw [hfact]
  refine (mul_le_mul_of_nonneg_right hprof
    (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hF0)).trans (le_of_eq ?_)
  unfold F0; rw [mul_pow]; ring

/-- Sum over terminal types and keep the support condition for the distance kernel. -/
private lemma collision_slice (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (j : Fin x.t) (s : Fin d) (k l G : ℕ) :
  let Sbad := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => ¬ D4.obstacles (plan hd Q ε h).block (permanents x.P w) xI.2.recd)
  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  let r0 : ℝ := D0.tube hd ε h * optDegBase hd ε h
  let W_vec : Fin x.t → ℝ := fun j =>
    altNamed.Wone hd Q ε h p x w η (Fin.rev j) + altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)
  ∑ xI ∈ Sbad.filter (fun xI =>
      xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s ∧
      xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
    ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
  (if 1 ≤ k ∧ ∃ o : Fin (x.t + 1), o.val ∈ permanents x.P w ∧
        natDist j.val o.val ≤ G + spanK * k + l + 2 * g then
    optPref hd ε h * n16ASumConst hd ε h *
      (r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G) * W_vec j
  else 0) := by
  classical
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  have ht1 : 1 ≤ x.t := by omega
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  let Sbad := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => ¬ D4.obstacles (plan hd Q ε h).block (permanents x.P w) xI.2.recd)
  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  let r0 : ℝ := D0.tube hd ε h * optDegBase hd ε h
  let W_vec : Fin x.t → ℝ := fun j =>
    altNamed.Wone hd Q ε h p x w η (Fin.rev j) + altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)
  have hcoll := collision_witness hd Q ε h p x hr w
  let Ssub := Sbad.filter (fun xI =>
    xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s ∧
    xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G)
  by_cases hcond : 1 ≤ k ∧ ∃ o : Fin (x.t + 1), o.val ∈ permanents x.P w ∧
      natDist j.val o.val ≤ G + spanK * k + l + 2 * g
  · rw [if_pos hcond]
    have hk : 1 ≤ k := hcond.1
    let R := D4.depth x w j.val s
    have hslice_term := collision_term hd Q ε h p x hr ht w η a hu hzv j s k l G hk
    -- Now combine `.static` + `∑_{r < R} .n16A r` on `Ssub`
    have hspl : ∑ xI ∈ Ssub, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
        (∑ xI ∈ Ssub.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some .static),
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖) +
        ∑ r ∈ range R,
          ∑ xI ∈ Ssub.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
      sum_le_filter_add_range_filter Ssub (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term)
        (some .static) R (fun r => some (.n16A r)) _ (fun _ => norm_nonneg _) fun xI hxI => by
          obtain ⟨hxBad, htm, hts, _, _, _⟩ := mem_filter.mp hxI
          obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp (mem_filter.mp hxBad).1
          obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
          obtain ⟨_, _, _, j0, f0, qb0, _, _, _, _, _, _, _, htm0, _, _, _, hqb0, hIeq⟩ :=
            optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec (isOptForePart_of_isPredPart hpred)
          have hrl : xI.2.recd.base.rows = f0.map Prod.fst ++ [qb0.1] := by
            rw [hIeq, emit_nil_recd]; simp [D4.project]
          rw [htm0.symm.trans htm, hts] at hqb0
          rcases hqb0 with rfl | ⟨r, hr_lt, rfl⟩ | ⟨r, _, hqe⟩
          · exact Or.inl (by rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)]; rfl)
          · exact Or.inr ⟨r, hr_lt, by rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)]; rfl⟩
          · exfalso
            have hp0 := hpred.2 qb0 (by rw [hIeq, emit_nil_recd, rows_project_eq']; simp)
            rw [hqe] at hp0
            rcases hp0.2.2 with ⟨_, h1 | ⟨_, h2⟩⟩ | ⟨h3, _⟩
            · cases h1
            · cases h2
            · cases h3
    obtain ⟨hstat_dir, hn16A_dir⟩ := foreTerm_dir_le hd Q ε h p x ht1 w hbr η j s
    let baseK : ℝ := optPref hd ε h * (r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G)
    have hbaseK_nn : 0 ≤ baseK := mul_nonneg (optPref_pos hd ε h).le
      (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (D0.tube_pos hd ε h).le
        (optDegBase_nonneg hd ε h)) _) (pow_nonneg (optLRate_pos hd ε).le _))
        (pow_nonneg (optGRate_pos hd ε).le _))
    have hst1 : ∑ xI ∈ Ssub.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some .static),
          ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
        baseK * (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
          Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by
      have h0 := hslice_term .static
      simp only [foreTermKappa, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left hstat_dir hbaseK_nn)
    have hδW : 0 < (D0.stops hd ε h).δW := by
      change 0 < D0.levelRate hd / 16; linarith only [D0.levelRate_pos hd]
    have h16_sum : ∑ r ∈ range R,
          ∑ xI ∈ Ssub.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
        baseK * (Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
          altNamed.Wone hd Q ε h p x w η (Fin.rev j) := by
      have heach (r : ℕ) :
          ∑ xI ∈ Ssub.filter (fun xI => xI.2.recd.base.rows.getLast?.map RowD.term = some (.n16A r)),
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
          baseK * Real.exp (D0.tube hd ε h) * altNamed.Wone hd Q ε h p x w η (Fin.rev j) *
            (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r := by
        have h0 := (hslice_term (.n16A r)).trans (mul_le_mul_of_nonneg_left (hn16A_dir r)
          (mul_nonneg hbaseK_nn (Real.exp_pos _).le))
        have hexp : Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
            Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) ≤
            Real.exp (D0.tube hd ε h) * (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have ht_le := tube_le_deltaW_half hd ε h
          simp only [foreTermKappa, Nat.cast_add, Nat.cast_one]
          nlinarith only [ht_le, Nat.cast_nonneg (α := ℝ) r]
        refine h0.trans ?_
        calc baseK * Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
                (Real.exp (-((D0.stops hd ε h).δW * (r : ℝ))) * altNamed.Wone hd Q ε h p x w η (Fin.rev j))
            = (baseK * altNamed.Wone hd Q ε h p x w η (Fin.rev j)) *
                (Real.exp (D0.tube hd ε h * (foreTermKappa (.n16A r) : ℝ)) *
                  Real.exp (-((D0.stops hd ε h).δW * (r : ℝ)))) := by ring
          _ ≤ (baseK * altNamed.Wone hd Q ε h p x w η (Fin.rev j)) *
                (Real.exp (D0.tube hd ε h) * (Real.exp (-((D0.stops hd ε h).δW / 2))) ^ r) :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg hbaseK_nn (altNamed.Wone_nonneg hd Q ε h p x w η _))
          _ = _ := by ring
      refine (sum_le_sum fun r _ => heach r).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (geom_sum_le_inv (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith only [hδW])) R)
        (mul_nonneg (mul_nonneg hbaseK_nn (Real.exp_pos _).le)
          (altNamed.Wone_nonneg hd Q ε h p x w η _))).trans (le_of_eq (by ring))
    refine hspl.trans ((add_le_add hst1 h16_sum).trans ?_)
    have hW0 := altNamed.Wone_nonneg hd Q ε h p x w η (Fin.rev j)
    have hB0 := altAgyR2.bStat_nonneg hd Q ε h p x w η (Fin.rev j)
    calc baseK * (altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) +
          baseK * (Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
            altNamed.Wone hd Q ε h p x w η (Fin.rev j)
        = baseK * ((1 + Real.exp (D0.tube hd ε h) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹) *
              altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            Real.sqrt (altAgyR2.statConst hd ε h) * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) := by ring
      _ ≤ baseK * (n16ASumConst hd ε h * altNamed.Wone hd Q ε h p x w η (Fin.rev j) +
            n16ASumConst hd ε h * altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hW0)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0)) hbaseK_nn
      _ = _ := by unfold baseK r0; ring
  · rw [if_neg hcond]
    have hemp : Ssub = ∅ := eq_empty_of_forall_notMem fun xI hxI => hcond (by
      obtain ⟨hxBad, htm, _, hk', hl', hG'⟩ := mem_filter.mp hxI
      obtain ⟨hiso, hpred, _, _, _, _⟩ := mem_filter.mp (mem_filter.mp hxBad).1
      obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
      have hk1 := (free_has_profile hd Q ε h p x hr ⟨hidx, hsp, by rw [hpred.1.1]; decide⟩).1
      obtain ⟨o, ho, hdist⟩ := hcoll xI hxBad
      rw [htm, hk', hl', hG'] at hdist
      exact ⟨hk' ▸ hk1, o, ho, hdist⟩)
    change ∑ xI ∈ Ssub, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤ 0
    rw [hemp, sum_empty]

/-- **Permanent-collision discrepancy of Bucket 1**:
`|(∑ γ ∈ predOptComps, cutOptW γ).re - P16.linear (rPred ...) w| ≤ C_disc * ρu * scoreE`. -/
theorem perm_collision_discrepancy_le (p : Par) (x : Instc d)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν) (v : ℂ) (θ : Fin x.t → Fin m)
    (hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2) :
    let L₀ := plan hd Q ε h
    |(∑ γ ∈ predOptComps hd Q ε h p x w, cutOptW hd Q ε h p x w η a u zv v θ γ).re -
        P16.linear (rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u zv v) w| ≤
      C_disc hd ε h * L₀.K.ρu * P16K.scoreE hd Q ε h p x w η a := by
  classical
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  have ht1 : 1 ≤ x.t := by omega
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  rw [predOptComps_sub_linear_rPred hd Q ε h p x w hx hw η a u zv v θ, abs_neg]
  let Sbad := (emptyPredPlaced hd Q ε h p x w).filter
    (fun xI => ¬ D4.obstacles (plan hd Q ε h).block (permanents x.P w) xI.2.recd)
  have hstep1 : |(∑ xI ∈ Sbad, rawExact hd Q ε h p x w η a u zv v θ [xI.2]).re| ≤
      ∑ xI ∈ Sbad, ((d : ℝ) - 1) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun xI hxI => ?_))
    have hmem := (mem_filter.mp hxI).1
    obtain ⟨hiso, hpred, hdec, _, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem (plan hd Q ε h) p x).mp (List.mem_toFinset.mp hiso)
    have hjt := emptyPredPlaced_tmark_lt hd Q ε h p x hr w hmem
    rw [rawExact_eq_slotMul_mul_noMul hd Q ε h p x hr w η a u zv v θ hidx hsp hdec hpred hjt,
      norm_mul]
    have hsm : ‖SCB25.slotMul d (rawSlot (letterAt w ⟨xI.2.recd.base.tmark, hjt⟩))
        xI.2.recd.base.tslot‖ ≤ (d : ℝ) - 1 := by
      unfold SCB25.slotMul
      by_cases he : rawSlot (letterAt w ⟨xI.2.recd.base.tmark, hjt⟩) = xI.2.recd.base.tslot
      · rw [if_pos he, mul_one, show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hd'])]; linarith only [hd']
      · rw [if_neg he, mul_zero, sub_zero, norm_one]; linarith only [hd']
    exact mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
  -- Step 2: every `xI ∈ Sbad` collides with some `o ∈ permanents x.P w` (`o ≤ x.t`) within
  -- `natDist xI.2.recd.base.tmark o ≤ G + spanK * k + l + 2 * g`
  let g := (plan hd Q ε h).block.g
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  -- Step 3: Partition `Sbad` by `(j, k, l, G)` and bound via the 1D kernel `M j o`
  let Kmax : ℕ := Sbad.sup (fun xI => xI.2.recd.base.kDeg) + 1
  let Lmax : ℕ := Sbad.sup (fun xI => xI.2.recd.base.lCont) + 1
  let Gmax : ℕ := Sbad.sup (fun xI => xI.2.recd.base.Gst) + 1
  let r0 : ℝ := D0.tube hd ε h * optDegBase hd ε h
  let M : Fin x.t → Fin (x.t + 1) → ℝ := fun j o =>
    ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
      if 1 ≤ k ∧ natDist j.val o.val ≤ G + spanK * k + l + 2 * g then
        r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G
      else 0
  let P_ind : Fin (x.t + 1) → ℝ := fun o => if o.val ∈ permanents x.P w then 1 else 0
  let W_vec : Fin x.t → ℝ := fun j =>
    altNamed.Wone hd Q ε h p x w η (Fin.rev j) + altAgyR2.bStat hd Q ε h p x w η (Fin.rev j)
  have hM_nn : ∀ j o, 0 ≤ M j o := fun j o =>
    sum_nonneg fun k _ => sum_nonneg fun l _ => sum_nonneg fun G _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (D0.tube_pos hd ε h).le
          (optDegBase_nonneg hd ε h)) _) (pow_nonneg (optLRate_pos hd ε).le _))
          (pow_nonneg (optGRate_pos hd ε).le _)
      · exact le_rfl
  -- Bound `∑ xI ∈ Sbad, ‖rawExactNoMul‖ ≤ d * optPref * n16ASumConst * ∑ j, (∑ o, M j o * P_ind o) * W_vec j`
  have hkernel_dom :
      ∑ xI ∈ Sbad, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
      (d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
        ∑ j : Fin x.t, (∑ o : Fin (x.t + 1), M j o * P_ind o) * W_vec j := by
    -- Partition `Sbad` by `(j, s, k, l, G)` without `DecidableEq` on `Part`
    have hfib_j : ∑ xI ∈ Sbad, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ ≤
        ∑ j : Fin x.t, ∑ s : Fin d, ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          ∑ xI ∈ Sbad.filter (fun xI =>
              xI.2.recd.base.tmark = j.val ∧ xI.2.recd.base.tslot = s ∧
              xI.2.recd.base.kDeg = k ∧ xI.2.recd.base.lCont = l ∧ xI.2.recd.base.Gst = G),
            ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ :=
      sum_le_five_fiber Sbad Kmax Lmax Gmax
        (fun xI => xI.2.recd.base.tmark) (fun xI => xI.2.recd.base.tslot)
        (fun xI => xI.2.recd.base.kDeg) (fun xI => xI.2.recd.base.lCont)
        (fun xI => xI.2.recd.base.Gst)
        (fun xI => ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖)
        (fun _ => norm_nonneg _)
        (fun xI hxI => emptyPredPlaced_tmark_lt hd Q ε h p x hr w (mem_filter.mp hxI).1)
        (fun xI hxI => Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.kDeg) hxI))
        (fun xI hxI => Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.lCont) hxI))
        (fun xI hxI => Nat.lt_succ_of_le (le_sup (f := fun y : P21.Path.Index d x.t × Part d x.t => y.2.recd.base.Gst) hxI))
    refine hfib_j.trans ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hinner_j := collision_slice hd Q ε h p x hr ht w hw η a hu hzv j
    dsimp only at hinner_j
    refine (sum_le_sum fun s _ => sum_le_sum fun k _ => sum_le_sum fun l _ =>
      sum_le_sum fun G _ => hinner_j s k l G).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hex_le (k l G : ℕ) :
        (if 1 ≤ k ∧ ∃ o : Fin (x.t + 1), o.val ∈ permanents x.P w ∧
              natDist j.val o.val ≤ G + spanK * k + l + 2 * g then
          optPref hd ε h * n16ASumConst hd ε h *
            (r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G) * W_vec j
        else 0) ≤
        optPref hd ε h * n16ASumConst hd ε h *
          (∑ o : Fin (x.t + 1),
            (if 1 ≤ k ∧ natDist j.val o.val ≤ G + spanK * k + l + 2 * g then
              r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) * P_ind o) * W_vec j := by
      have hterm_nn : 0 ≤ r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G :=
        mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (D0.tube_pos hd ε h).le
          (optDegBase_nonneg hd ε h)) _) (pow_nonneg (optLRate_pos hd ε).le _))
          (pow_nonneg (optGRate_pos hd ε).le _)
      have hW0 : 0 ≤ W_vec j := add_nonneg (altNamed.Wone_nonneg hd Q ε h p x w η _)
        (altAgyR2.bStat_nonneg hd Q ε h p x w η _)
      have hP0 : ∀ o : Fin (x.t + 1), 0 ≤ P_ind o := fun o => by unfold P_ind; split_ifs <;> norm_num
      by_cases hc : 1 ≤ k ∧ ∃ o : Fin (x.t + 1), o.val ∈ permanents x.P w ∧
          natDist j.val o.val ≤ G + spanK * k + l + 2 * g
      · rw [if_pos hc]
        obtain ⟨hk1, o₀, ho₀, hd₀⟩ := hc
        have hsingle : r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G ≤
            ∑ o : Fin (x.t + 1),
              (if 1 ≤ k ∧ natDist j.val o.val ≤ G + spanK * k + l + 2 * g then
                r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) * P_ind o := by
          have hval : (if 1 ≤ k ∧ natDist j.val o₀.val ≤ G + spanK * k + l + 2 * g then
                r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) * P_ind o₀ =
              r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G := by
            simp [hk1, hd₀, P_ind, ho₀]
          exact le_trans (le_of_eq hval.symm)
            (single_le_sum (f := fun o : Fin (x.t + 1) =>
              (if 1 ≤ k ∧ natDist j.val o.val ≤ G + spanK * k + l + 2 * g then
                r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) * P_ind o)
              (fun o _ => mul_nonneg (by split_ifs; exact hterm_nn; exact le_rfl) (hP0 o)) (mem_univ o₀))
        have hfac := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsingle (mul_nonneg (optPref_pos hd ε h).le (n16ASumConst_nonneg hd ε h)))
          hW0
        exact hfac
      · rw [if_neg hc]
        exact mul_nonneg (mul_nonneg (mul_nonneg (optPref_pos hd ε h).le (n16ASumConst_nonneg hd ε h))
          (sum_nonneg fun o _ => mul_nonneg (by split_ifs; exact hterm_nn; exact le_rfl) (hP0 o))) hW0
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun l _ =>
      sum_le_sum fun G _ => hex_le k l G) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    have hM_expand : ∑ o : Fin (x.t + 1), M j o * P_ind o =
        ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          ∑ o : Fin (x.t + 1),
            (if 1 ≤ k ∧ natDist j.val o.val ≤ G + spanK * k + l + 2 * g then
              r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) * P_ind o := by
      simp_rw [M, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
    rw [hM_expand]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  -- Step 4: Bound row sums and column sums of `M` by `discKernelConst * D0.tube`
  have hrc_common (N : ℕ) (a0 : ℕ) :
      ∑ b : Fin N, ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
        (if 1 ≤ k ∧ natDist a0 b.val ≤ G + spanK * k + l + 2 * g then
          r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G
        else 0) ≤
      discKernelConst hd ε h * D0.tube hd ε h := by
    have hswap :
        ∑ b : Fin N, ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          (if 1 ≤ k ∧ natDist a0 b.val ≤ G + spanK * k + l + 2 * g then
            r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) =
        ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          ∑ b : Fin N,
            (if 1 ≤ k ∧ natDist a0 b.val ≤ G + spanK * k + l + 2 * g then
              r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
    rw [hswap]
    have hpt (k l G : ℕ) :
        ∑ b : Fin N,
          (if 1 ≤ k ∧ natDist a0 b.val ≤ G + spanK * k + l + 2 * g then
            r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) ≤
        (if 1 ≤ k then
          (2 * (spanK : ℝ) * (k : ℝ) + 2 * (l : ℝ) + 2 * (G : ℝ) + (4 * (g : ℝ) + 1)) *
            r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G
        else 0) := by
      by_cases hk : 1 ≤ k
      · rw [if_pos hk]
        have hfilt : ∑ b : Fin N,
            (if 1 ≤ k ∧ natDist a0 b.val ≤ G + spanK * k + l + 2 * g then
              r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) =
            (((univ : Finset (Fin N)).filter fun b =>
                natDist a0 b.val ≤ G + spanK * k + l + 2 * g).card : ℝ) *
              (r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G) := by
          simp only [hk, true_and, ← Finset.sum_filter, sum_const, nsmul_eq_mul]
        rw [hfilt]
        have hc_nat := card_natDist_le (N := N) a0 (G + spanK * k + l + 2 * g)
        have hc_r : (((univ : Finset (Fin N)).filter fun b =>
              natDist a0 b.val ≤ G + spanK * k + l + 2 * g).card : ℝ) ≤
            2 * (spanK : ℝ) * (k : ℝ) + 2 * (l : ℝ) + 2 * (G : ℝ) + (4 * (g : ℝ) + 1) := by
          have : (((univ : Finset (Fin N)).filter fun b =>
              natDist a0 b.val ≤ G + spanK * k + l + 2 * g).card : ℝ) ≤
              ((2 * (G + spanK * k + l + 2 * g) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hc_nat
          refine this.trans (le_of_eq ?_)
          push_cast; ring
        have hnn : 0 ≤ r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G :=
          mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (D0.tube_pos hd ε h).le
            (optDegBase_nonneg hd ε h)) _) (pow_nonneg (optLRate_pos hd ε).le _))
            (pow_nonneg (optGRate_pos hd ε).le _)
        exact (mul_le_mul_of_nonneg_right hc_r hnn).trans (le_of_eq (by ring))
      · rw [if_neg hk]
        simp [hk]
    refine (sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun G _ => hpt k l G).trans ?_
    have hr0_nn : 0 ≤ r0 := mul_nonneg (D0.tube_pos hd ε h).le (optDegBase_nonneg hd ε h)
    have hsum := disc_triple_sum_le hr0_nn hTube (optLRate_pos hd ε).le (optLRate_lt_one hd ε h)
      (optGRate_pos hd ε).le (optGRate_lt_one hd ε) spanK g Kmax Lmax Gmax
    refine hsum.trans (le_of_eq ?_)
    have hg_eq : g = D0.gap d (D0.small hd ε) := rfl
    unfold discKernelConst r0 spanK
    rw [hg_eq]
    dsimp only
    ring
  have hrow : ∀ j : Fin x.t, ∑ o : Fin (x.t + 1), M j o ≤ discKernelConst hd ε h * D0.tube hd ε h :=
    fun j => hrc_common (x.t + 1) j.val
  have hcol : ∀ o : Fin (x.t + 1), ∑ j : Fin x.t, M j o ≤ discKernelConst hd ε h * D0.tube hd ε h :=
    fun o => by
      have hsym : ∀ j : Fin x.t, M j o = ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax,
          (if 1 ≤ k ∧ natDist o.val j.val ≤ G + spanK * k + l + 2 * g then
            r0 ^ k * (optLRate hd ε) ^ l * (optGRate hd ε) ^ G else 0) := fun j => by
        simp only [M, natDist, max_comm]; rfl
      simp_rw [hsym]
      exact hrc_common x.t o.val
  -- Step 5: Cauchy-Schwarz + Schur test (`schur_sq_sum_le`) + `target_pi_count_rObs` + `envelope_paid` + `bStat_paid1`
  have hschur := altAgy.schur_sq_sum_le M P_ind
    (mul_nonneg (discKernelConst_nonneg hd ε h) (D0.tube_pos hd ε h).le)
    (mul_nonneg (discKernelConst_nonneg hd ε h) (D0.tube_pos hd ε h).le)
    hM_nn (fun o => by unfold P_ind; split_ifs <;> norm_num) hrow hcol
  have hobs : 1 ≤ D0.obstacle hd ε := by
    unfold D0.obstacle; exact le_add_of_nonneg_left (by positivity)
  have hP_sq : ∑ o : Fin (x.t + 1), P_ind o ^ 2 ≤
      SCB25.cPiB25 d * P16K.scoreE hd Q ε h p x w η a := by
    have hE := SCB25.scoreB26_ge (D6.Grid (plan hd Q ε h) p x) x.P (D6.hidden x (plan hd Q ε h) p)
      (Predict.pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x))
      (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) hobs w η a
    have hPi := (SCB25.target_pi_count_rObs (by omega) x.P w hbr).2.2 _ hE
    have hsq : ∀ o : Fin (x.t + 1), P_ind o ^ 2 = if o.val ∈ permBare x.P w then (1 : ℝ) else 0 :=
      fun o => by unfold P_ind; change (if o.val ∈ permBare x.P w then (1 : ℝ) else 0) ^ 2 = _; split_ifs <;> norm_num
    simp_rw [hsq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (univ.filter fun o : Fin (x.t + 1) => o.val ∈ permBare x.P w).card ≤
        (permBare x.P w).card := by
      rw [← Finset.card_image_of_injOn (f := Fin.val) (fun _ _ _ _ h => Fin.ext h)]
      exact card_le_card fun n hn => by
        obtain ⟨o, ho, rfl⟩ := mem_image.mp hn; exact (mem_filter.mp ho).2
    exact (Nat.cast_le.mpr hcard).trans hPi
  have hW_sq : ∑ j : Fin x.t, W_vec j ^ 2 ≤
      2 * (D0.envelope hd ε h + 1) * P16K.scoreE hd Q ε h p x w η a := by
    have hpt (j : Fin x.t) : W_vec j ^ 2 ≤
        2 * (altNamed.Wone hd Q ε h p x w η (Fin.rev j) ^ 2 +
          altAgyR2.bStat hd Q ε h p x w η (Fin.rev j) ^ 2) := by
      unfold W_vec
      nlinarith only [sq_nonneg (altNamed.Wone hd Q ε h p x w η (Fin.rev j) -
        altAgyR2.bStat hd Q ε h p x w η (Fin.rev j))]
    refine (sum_le_sum fun j _ => hpt j).trans ?_
    have hrev1 : ∑ j : Fin x.t, altNamed.Wone hd Q ε h p x w η j.rev ^ 2 =
        ∑ j : Fin x.t, altNamed.Wone hd Q ε h p x w η j ^ 2 :=
      Equiv.sum_comp Fin.revPerm (fun j => altNamed.Wone hd Q ε h p x w η j ^ 2)
    have hrev2 : ∑ j : Fin x.t, altAgyR2.bStat hd Q ε h p x w η j.rev ^ 2 =
        ∑ j : Fin x.t, altAgyR2.bStat hd Q ε h p x w η j ^ 2 :=
      Equiv.sum_comp Fin.revPerm (fun j => altAgyR2.bStat hd Q ε h p x w η j ^ 2)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev1, hrev2]
    have hE1 := altNamed.envelope_paid hd Q ε h p x ht1 w hbr η a
    have hE2 := (altAgyR2.bStat_paid1 hd Q ε h p x ht1 w hbr η a).2
    change 2 * (_ + _) ≤ _
    linarith only [hE1, hE2]
  have hE0 : 0 ≤ P16K.scoreE hd Q ε h p x w η a :=
    zero_le_one.trans (SCB25.scoreB26_ge_one (D6.Grid (plan hd Q ε h) p x) x.P (D6.hidden x (plan hd Q ε h) p)
      (Predict.pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x))
      (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) hobs w η a)
  have hcs_sq : (∑ j : Fin x.t, (∑ o : Fin (x.t + 1), M j o * P_ind o) * W_vec j) ^ 2 ≤
      (discKernelConst hd ε h * D0.tube hd ε h *
        Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1)) *
        P16K.scoreE hd Q ε h p x w η a) ^ 2 := by
    have h1 := sum_mul_sq_le_sq_mul_sq univ
      (fun j : Fin x.t => ∑ o : Fin (x.t + 1), M j o * P_ind o) W_vec
    have h2 : ∑ j : Fin x.t, (∑ o : Fin (x.t + 1), M j o * P_ind o) ^ 2 ≤
        (discKernelConst hd ε h * D0.tube hd ε h) ^ 2 *
          (SCB25.cPiB25 d * P16K.scoreE hd Q ε h p x w η a) := by
      have := hschur.trans (mul_le_mul_of_nonneg_left hP_sq
        (mul_nonneg (mul_nonneg (discKernelConst_nonneg hd ε h) (D0.tube_pos hd ε h).le)
          (mul_nonneg (discKernelConst_nonneg hd ε h) (D0.tube_pos hd ε h).le)))
      rwa [← sq] at this
    refine h1.trans ((mul_le_mul h2 hW_sq (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (mul_nonneg (altAgyR2.cPiB25_pos d).le hE0))).trans (le_of_eq ?_))
    have hsq_nn : 0 ≤ 2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (altAgyR2.cPiB25_pos d).le)
        (by linarith only [D0.envelope_pos hd ε h])
    have hrhs : (discKernelConst hd ε h * D0.tube hd ε h *
        Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1))) ^ 2 =
        discKernelConst hd ε h ^ 2 * D0.tube hd ε h ^ 2 *
          (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hsq_nn]
    rw [show (discKernelConst hd ε h * D0.tube hd ε h *
        Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1)) *
        P16K.scoreE hd Q ε h p x w η a) ^ 2 =
        (discKernelConst hd ε h * D0.tube hd ε h *
          Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1))) ^ 2 *
        P16K.scoreE hd Q ε h p x w η a ^ 2 by ring, hrhs]
    ring
  have hcs : ∑ j : Fin x.t, (∑ o : Fin (x.t + 1), M j o * P_ind o) * W_vec j ≤
      discKernelConst hd ε h * D0.tube hd ε h *
        Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1)) *
        P16K.scoreE hd Q ε h p x w η a :=
    le_of_sq_le_sq hcs_sq (mul_nonneg (mul_nonneg (mul_nonneg (discKernelConst_nonneg hd ε h)
      (D0.tube_pos hd ε h).le) (Real.sqrt_nonneg _)) hE0)
  calc |(∑ xI ∈ Sbad, rawExact hd Q ε h p x w η a u zv v θ [xI.2]).re|
      ≤ ∑ xI ∈ Sbad, ((d : ℝ) - 1) * ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := hstep1
    _ = ((d : ℝ) - 1) * ∑ xI ∈ Sbad, ‖rawExactNoMul hd Q ε h p x w η a u zv xI.2‖ := by
        rw [← Finset.mul_sum]
    _ ≤ ((d : ℝ) - 1) * ((d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
          ∑ j : Fin x.t, (∑ o : Fin (x.t + 1), M j o * P_ind o) * W_vec j) :=
        mul_le_mul_of_nonneg_left hkernel_dom (by linarith only [hd'])
    _ ≤ ((d : ℝ) - 1) * ((d : ℝ) * optPref hd ε h * n16ASumConst hd ε h *
          (discKernelConst hd ε h * D0.tube hd ε h *
            Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1)) *
            P16K.scoreE hd Q ε h p x w η a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (optPref_pos hd ε h).le)
            (n16ASumConst_nonneg hd ε h))) (by linarith only [hd'])
    _ = C_disc hd ε h * (plan hd Q ε h).K.ρu * P16K.scoreE hd Q ε h p x w η a := by
        unfold C_disc; change _ = _ * D0.tube hd ε h * _; ring

end PermDiscrepancy

end CritFPTAS.CA1V2J.P16.altAgy
end
