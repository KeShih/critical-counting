import CritFPTAS.SCTransportBDefs
import CritFPTAS.SCTransportFinal
import CritFPTAS.sngenN_nbJoin_decomp
import CritFPTAS.scclkrowsN_rdn_term
import CritFPTAS.WalksCycleA

/-!
# TRANSPORT-B node [Q7-ATT] (`q7_att_proof`, proof/transport.md:107)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCTransportB

open Finset Walks

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma wtW_const_inv (d : ℕ) :
    ∀ L : List V, SCGen.wtW (fun _ _ => (d : ℝ)⁻¹) L = ((d : ℝ)⁻¹) ^ (L.length - 1)
  | [] => by simp [SCGen.wtW]
  | [_] => by simp [SCGen.wtW]
  | _ :: b :: t => by
      simp only [SCGen.wtW, wtW_const_inv d (b :: t), List.length_cons, Nat.add_sub_cancel]
      rw [← pow_succ']

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private lemma attLen_nonneg (l : ℕ) (z y : V) : 0 ≤ attLen G d l z y :=
  Finset.sum_nonneg fun p _ => SCGen.wtW_nonneg _ (SCPos0.posR_nonneg G d) p.1.support

private lemma attLen_le_greenLen (l : ℕ) (z y : V) :
    attLen G d l z y ≤ greenLen G d l z y := by
  unfold attLen greenLen
  refine Finset.sum_le_sum fun p _ => ?_
  calc SCGen.wtW (SCPos0.posR G d) p.1.support
      ≤ SCGen.wtW (fun _ _ => (d : ℝ)⁻¹) p.1.support :=
        SCPositive.wtW_mono (SCPos0.posR_nonneg G d) (SCPos0.posR_le G d) p.1.support
    _ = ((d : ℝ)⁻¹) ^ (p.1.support.length - 1) := wtW_const_inv d p.1.support
    _ = ((d : ℝ)⁻¹) ^ p.1.length := by simp [SimpleGraph.Walk.length_support]

private lemma attLen_le_posUl (l : ℕ) (z y : V) :
    attLen G d l z y ≤ SCPositive.posUl G d 0 l z y := by
  have hS : SCPositive.posS G d 0 = SCPos0.posR G d := by
    funext x w
    simp [SCPositive.posS]
  unfold attLen SCPositive.posUl
  rw [hS]
  refine Walks.sum_le_of_inj (fun p : G.Path z y => p.1.support)
    (fun w _ => SCGen.wtW_nonneg _ (SCPos0.posR_nonneg G d) w) ?_ ?_ (fun _ _ => le_rfl)
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [SCGen.N.nbJoin_decomp_mem_nbw]
      refine ⟨by rw [SimpleGraph.Walk.length_support, hp.2], ?_⟩
      exact IntersectionBound.isNBW_of_spath
        ⟨p.1.support_ne_nil, p.2.support_nodup, p.1.isChain_adj_support⟩
    · rw [List.head?_eq_some_head p.1.support_ne_nil, SimpleGraph.Walk.head_support]
    · rw [List.getLast?_eq_some_getLast p.1.support_ne_nil, SimpleGraph.Walk.getLast_support]
  · intro p _ q _ h
    exact Subtype.ext (SimpleGraph.Walk.support_injective h)

private lemma inv_pow_mul_prod_posA_le_wtW :
    ∀ (x : V) (t : List V),
      ((d : ℝ)⁻¹) ^ t.length * ((x :: t).map (SCPos0.posA G d)).prod ≤
        SCGen.wtW (SCPos0.posR G d) (x :: t) * Real.sqrt (SCPos0.posA G d x)
  | x, [] => by
      have ha := (SCPos0.posA_pos G d x).le
      have hs0 : 0 ≤ Real.sqrt (SCPos0.posA G d x) := Real.sqrt_nonneg _
      have hs1 : Real.sqrt (SCPos0.posA G d x) ≤ 1 :=
        Real.sqrt_le_one.mpr (SCPos0.posA_le_one G d x)
      simp only [List.length_nil, pow_zero, one_mul, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, SCGen.wtW]
      calc SCPos0.posA G d x
          = Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d x) :=
            (Real.mul_self_sqrt ha).symm
        _ ≤ Real.sqrt (SCPos0.posA G d x) * 1 := mul_le_mul_of_nonneg_left hs1 hs0
        _ = Real.sqrt (SCPos0.posA G d x) := mul_one _
  | x, y :: t => by
      have ih := inv_pow_mul_prod_posA_le_wtW y t
      have hax := (SCPos0.posA_pos G d x).le
      have hsq : Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d x) =
          SCPos0.posA G d x := Real.mul_self_sqrt hax
      have hmul : (d : ℝ)⁻¹ * SCPos0.posA G d x * Real.sqrt (SCPos0.posA G d y) =
          SCPos0.posR G d x y * Real.sqrt (SCPos0.posA G d x) := by
        unfold SCPos0.posR
        rw [Real.sqrt_mul hax]
        calc (d : ℝ)⁻¹ * SCPos0.posA G d x * Real.sqrt (SCPos0.posA G d y)
            = (d : ℝ)⁻¹ * (Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d x)) *
                Real.sqrt (SCPos0.posA G d y) := by rw [hsq]
          _ = (d : ℝ)⁻¹ * (Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d y)) *
                Real.sqrt (SCPos0.posA G d x) := by ring
      calc ((d : ℝ)⁻¹) ^ (y :: t).length * ((x :: y :: t).map (SCPos0.posA G d)).prod
          = ((d : ℝ)⁻¹ * SCPos0.posA G d x) *
              (((d : ℝ)⁻¹) ^ t.length * ((y :: t).map (SCPos0.posA G d)).prod) := by
            simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]; ring
        _ ≤ ((d : ℝ)⁻¹ * SCPos0.posA G d x) *
              (SCGen.wtW (SCPos0.posR G d) (y :: t) * Real.sqrt (SCPos0.posA G d y)) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hax)
        _ = SCGen.wtW (SCPos0.posR G d) (y :: t) *
              ((d : ℝ)⁻¹ * SCPos0.posA G d x * Real.sqrt (SCPos0.posA G d y)) := by ring
        _ = SCGen.wtW (SCPos0.posR G d) (x :: y :: t) * Real.sqrt (SCPos0.posA G d x) := by
            rw [hmul]; simp only [SCGen.wtW]; ring

private lemma path_prod_posA_le_wtW {z y : V} (p : G.Path z y) :
    ((d : ℝ)⁻¹) ^ p.1.length * (p.1.support.map (SCPos0.posA G d)).prod ≤
      SCGen.wtW (SCPos0.posR G d) p.1.support := by
  obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil p.1.support_ne_nil
  have hlen : t.length = p.1.length := by
    have := p.1.length_support
    rw [hx, List.length_cons] at this
    omega
  rw [hx, ← hlen]
  have h1 := inv_pow_mul_prod_posA_le_wtW G d x t
  have hs1 : Real.sqrt (SCPos0.posA G d x) ≤ 1 :=
    Real.sqrt_le_one.mpr (SCPos0.posA_le_one G d x)
  have hw0 := SCGen.wtW_nonneg _ (SCPos0.posR_nonneg G d) (x :: t)
  exact h1.trans (mul_le_of_le_one_right hw0 hs1)

private lemma prod_posA_le_one : ∀ L : List V, (L.map (SCPos0.posA G d)).prod ≤ 1
  | [] => by simp
  | x :: t => by
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_one₀ (SCPos0.posA_le_one G d x)
        (List.prod_nonneg fun a ha => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
          exact (SCPos0.posA_pos G d v).le)
        (prod_posA_le_one t)

private lemma one_sub_prod_posA_le_sum_posE :
    ∀ L : List V, 1 - (L.map (SCPos0.posA G d)).prod ≤ (L.map (SCPos0.posE G d)).sum
  | [] => by simp
  | x :: t => by
      have ih := one_sub_prod_posA_le_sum_posE t
      have hax1 := SCPos0.posA_le_one G d x
      have h1 : 1 - SCPos0.posA G d x ≤ SCPos0.posE G d x := by
        rw [SCPos0.one_sub_posA]
        exact mul_le_of_le_one_right (SCPos0.posE_nonneg G d x) hax1
      have h2 : 0 ≤ 1 - (t.map (SCPos0.posA G d)).prod := sub_nonneg.2 (prod_posA_le_one G d t)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      nlinarith [mul_nonneg (sub_nonneg.2 hax1) h2]

private lemma path_loss_le {z y : V} (p : G.Path z y) :
    ((d : ℝ)⁻¹) ^ p.1.length - SCGen.wtW (SCPos0.posR G d) p.1.support ≤
      ((d : ℝ)⁻¹) ^ p.1.length * (p.1.support.map (SCPos0.posE G d)).sum := by
  have h1 := path_prod_posA_le_wtW G d p
  have h2 := one_sub_prod_posA_le_sum_posE G d p.1.support
  have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ p.1.length := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  calc ((d : ℝ)⁻¹) ^ p.1.length - SCGen.wtW (SCPos0.posR G d) p.1.support
      ≤ ((d : ℝ)⁻¹) ^ p.1.length -
          ((d : ℝ)⁻¹) ^ p.1.length * (p.1.support.map (SCPos0.posA G d)).prod := by linarith
    _ = ((d : ℝ)⁻¹) ^ p.1.length * (1 - (p.1.support.map (SCPos0.posA G d)).prod) := by ring
    _ ≤ ((d : ℝ)⁻¹) ^ p.1.length * (p.1.support.map (SCPos0.posE G d)).sum :=
        mul_le_mul_of_nonneg_left h2 h3

private lemma sum_path_mem_split (l : ℕ) (z y u : V) :
    ∑ p ∈ (univ : Finset (G.Path z y)).filter (fun p => p.1.length = l ∧ u ∈ p.1.support),
      ((d : ℝ)⁻¹) ^ p.1.length ≤
    ∑ j ∈ range (l + 1), greenLen G d j z u * greenLen G d (l - j) u y := by
  classical
  set s := (univ : Finset (G.Path z y)).filter (fun p => p.1.length = l ∧ u ∈ p.1.support)
  set T := Walks.dp (range (l + 1)) fun j =>
    (univ : Finset (G.Path z u)).filter (fun p => p.1.length = j) ×ˢ
    (univ : Finset (G.Path u y)).filter (fun p => p.1.length = l - j)
  let φ : {p // p ∈ s} → ℕ × (G.Path z u × G.Path u y) := fun a =>
    let hu : u ∈ a.1.1.support := (Finset.mem_filter.1 a.2).2.2
    let p₁ : G.Path z u := ⟨a.1.1.takeUntil u hu, a.1.2.takeUntil hu⟩
    let p₂ : G.Path u y := ⟨a.1.1.dropUntil u hu, a.1.2.dropUntil hu⟩
    (p₁.1.length, (p₁, p₂))
  have h1 : ∑ p ∈ s, ((d : ℝ)⁻¹) ^ p.1.length = ∑ a ∈ s.attach, ((d : ℝ)⁻¹) ^ a.1.1.length :=
    (Finset.sum_attach s (fun p => ((d : ℝ)⁻¹) ^ p.1.length)).symm
  have h2 : ∑ a ∈ s.attach, ((d : ℝ)⁻¹) ^ a.1.1.length ≤
      ∑ q ∈ T, ((d : ℝ)⁻¹) ^ q.2.1.1.length * ((d : ℝ)⁻¹) ^ q.2.2.1.length := by
    refine Walks.sum_le_of_inj φ ?_ ?_ ?_ ?_
    · intro q _
      exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
        (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    · intro a _
      have hl : a.1.1.length = l := (Finset.mem_filter.1 a.2).2.1
      have hlen : (φ a).2.1.1.length + (φ a).2.2.1.length = l := by
        have hspec := congrArg SimpleGraph.Walk.length
          (SimpleGraph.Walk.take_spec a.1.1 (Finset.mem_filter.1 a.2).2.2)
        rw [SimpleGraph.Walk.length_append] at hspec
        exact hspec.trans hl
      have hφ1 : (φ a).1 = (φ a).2.1.1.length := rfl
      rw [Walks.mem_dp, Finset.mem_range, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨by omega, ⟨Finset.mem_univ _, rfl⟩, ⟨Finset.mem_univ _, by omega⟩⟩
    · intro a _ a' _ he
      have hp1 : (φ a).2.1 = (φ a').2.1 := congrArg (fun q => q.2.1) he
      have hp2 : (φ a).2.2 = (φ a').2.2 := congrArg (fun q => q.2.2) he
      have ha : a.1.1 = (φ a).2.1.1.append (φ a).2.2.1 :=
        (SimpleGraph.Walk.take_spec a.1.1 (Finset.mem_filter.1 a.2).2.2).symm
      have ha' : a'.1.1 = (φ a').2.1.1.append (φ a').2.2.1 :=
        (SimpleGraph.Walk.take_spec a'.1.1 (Finset.mem_filter.1 a'.2).2.2).symm
      apply Subtype.ext; apply Subtype.ext
      rw [ha, ha', hp1, hp2]
    · intro a _
      have hlen : (φ a).2.1.1.length + (φ a).2.2.1.length = a.1.1.length := by
        have := congrArg SimpleGraph.Walk.length
          (SimpleGraph.Walk.take_spec a.1.1 (Finset.mem_filter.1 a.2).2.2)
        rw [SimpleGraph.Walk.length_append] at this
        exact this
      rw [← hlen, pow_add]
  have h3 : ∑ q ∈ T, ((d : ℝ)⁻¹) ^ q.2.1.1.length * ((d : ℝ)⁻¹) ^ q.2.2.1.length =
      ∑ j ∈ range (l + 1), greenLen G d j z u * greenLen G d (l - j) u y := by
    rw [Walks.sum_dp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product]
    unfold greenLen
    rw [Finset.sum_mul_sum]
  rw [h1]
  exact h2.trans_eq h3

private lemma sum_sub_attLen_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (z : V) (l : ℕ) :
    ∑ y, (greenLen G d l z y - attLen G d l z y) ≤
      2 * ∑ j ∈ range (l + 1), ∑ u, greenLen G d j z u * SCPos0.posE G d u := by
  have hpt : ∀ y, greenLen G d l z y - attLen G d l z y ≤
      ∑ u, SCPos0.posE G d u *
        ∑ j ∈ range (l + 1), greenLen G d j z u * greenLen G d (l - j) u y := by
    intro y
    unfold greenLen attLen
    rw [← Finset.sum_sub_distrib]
    calc ∑ p ∈ (univ : Finset (G.Path z y)).filter (fun p => p.1.length = l),
            (((d : ℝ)⁻¹) ^ p.1.length - SCGen.wtW (SCPos0.posR G d) p.1.support)
        ≤ ∑ p ∈ (univ : Finset (G.Path z y)).filter (fun p => p.1.length = l),
            ((d : ℝ)⁻¹) ^ p.1.length * (p.1.support.map (SCPos0.posE G d)).sum :=
          Finset.sum_le_sum fun p _ => path_loss_le G d p
      _ = ∑ p ∈ (univ : Finset (G.Path z y)).filter (fun p => p.1.length = l),
            ∑ u, if u ∈ p.1.support then ((d : ℝ)⁻¹) ^ p.1.length * SCPos0.posE G d u else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hsup : (p.1.support.map (SCPos0.posE G d)).sum =
              ∑ u, if u ∈ p.1.support then SCPos0.posE G d u else 0 := by
            rw [← List.sum_toFinset (SCPos0.posE G d) p.2.support_nodup, ← Finset.sum_filter]
            congr 1; ext u; simp
          rw [hsup, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
      _ = ∑ u, SCPos0.posE G d u *
            ∑ p ∈ (univ : Finset (G.Path z y)).filter
              (fun p => p.1.length = l ∧ u ∈ p.1.support), ((d : ℝ)⁻¹) ^ p.1.length := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p.1.length = l <;> by_cases h2 : u ∈ p.1.support <;>
            simp [h1, h2, mul_comm]
      _ ≤ ∑ u, SCPos0.posE G d u *
            ∑ j ∈ range (l + 1), greenLen G d j z u * greenLen G d (l - j) u y :=
          Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (sum_path_mem_split G d l z y u) (SCPos0.posE_nonneg G d u)
  calc ∑ y, (greenLen G d l z y - attLen G d l z y)
      ≤ ∑ y, ∑ u, SCPos0.posE G d u *
          ∑ j ∈ range (l + 1), greenLen G d j z u * greenLen G d (l - j) u y :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ j ∈ range (l + 1), ∑ u,
          (greenLen G d j z u * SCPos0.posE G d u) * ∑ y, greenLen G d (l - j) u y := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        trans ∑ u, ∑ j ∈ range (l + 1), ∑ y,
            (greenLen G d j z u * SCPos0.posE G d u) * greenLen G d (l - j) u y
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
        · rw [Finset.sum_comm]
    _ ≤ ∑ j ∈ range (l + 1), ∑ u, (greenLen G d j z u * SCPos0.posE G d u) * 2 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => ?_
        exact mul_le_mul_of_nonneg_left
          (SCClkRows.NP.rdn_term_rowsum_greenLen G d (by omega) hdeg (l - j) u)
          (mul_nonneg (SCPos0.greenLen_nonneg G d j z u) (SCPos0.posE_nonneg G d u))
    _ = 2 * ∑ j ∈ range (l + 1), ∑ u, greenLen G d j z u * SCPos0.posE G d u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring

end helpers

/-- **[Q7-ATT]** Attenuation of simple paths in `G_l` (proof/transport.md:107). -/
theorem q7_att_proof {d : ℕ} (hd : 2 ≤ d) : TrBAttStmt d := by
  intro Ch _
  obtain ⟨C₀, hC₀, Hv0⟩ := SCTransport.v0_bundle hd Ch
  refine ⟨2 * C₀ ^ 2, by positivity, fun V _ _ G _ hdeg h hh hGh z l => ?_⟩
  refine ⟨fun y => ⟨attLen_nonneg G d l z y, attLen_le_greenLen G d l z y,
    attLen_le_posUl G d l z y⟩, ?_⟩
  obtain ⟨hv0_bd, hv0_e, -, hv0_G, -⟩ := Hv0 V G hdeg h hh hGh
  have hV0z : 0 ≤ SCTransport.V0 G d h z :=
    le_trans (inv_nonneg.2 (Nat.cast_nonneg _)) (hv0_bd z).1
  have hC₀0 : 0 ≤ C₀ := by linarith
  calc ∑ y, (greenLen G d l z y - attLen G d l z y)
      ≤ 2 * ∑ j ∈ range (l + 1), ∑ u, greenLen G d j z u * SCPos0.posE G d u :=
        sum_sub_attLen_le G hd hdeg z l
    _ ≤ 2 * ∑ j ∈ range (l + 1), ∑ u, greenLen G d j z u * (C₀ * SCTransport.V0 G d h u) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hv0_e u).1 (SCPos0.greenLen_nonneg G d j z u)) (by norm_num)
    _ = 2 * C₀ * ∑ j ∈ range (l + 1), ∑ u, greenLen G d j z u * SCTransport.V0 G d h u := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ 2 * C₀ * ∑ j ∈ range (l + 1), (C₀ * (1 + (j : ℝ)) ^ 5 * SCTransport.V0 G d h z) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hv0_G j z) (by positivity)
    _ ≤ 2 * C₀ * ∑ j ∈ range (l + 1), (C₀ * (1 + (l : ℝ)) ^ 5 * SCTransport.V0 G d h z) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
        have hjl : (j : ℝ) ≤ (l : ℝ) :=
          Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 5) hC₀0) hV0z
    _ = 2 * C₀ ^ 2 * (1 + (l : ℝ)) ^ 6 * SCTransport.V0 G d h z := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end CritFPTAS.SCTransportB
