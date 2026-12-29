import CritFPTAS.SCTransportN_v0_bundle_node
import CritFPTAS.SCCutsPreN_cut_raw
import CritFPTAS.CA1V2_D6

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Reciprocal
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words
open Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable (x : Instc 2)

/-! ## Triangle at the two side roots

Keep both orientations in the cycle sum. The discount in posE uses an
additional power of two, so we need the one-step paths to *both* of the
other vertices in addition to the length-zero path.
-/
section Triangle
open Walks SCTransport
local notation "G₂" => x.P.GS
variable {X Y Z : x.V}

lemma via (hxy : (G₂).Adj X Y) (hyz : (G₂).Adj Y Z) (hxz : (G₂).Adj X Z) :
    1/4 ≤ greenTail G₂ 2 2 X Z := by
  let p : (G₂).Path X Z := ⟨.cons hxy (.cons hyz .nil), by
    simp [SimpleGraph.Walk.isPath_def,hxy.ne,hyz.ne,hxz.ne]⟩
  have hm : p ∈ (univ : Finset ((G₂).Path X Z)).filter (fun p => 2 ≤ p.1.length) :=
    mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  unfold greenTail
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) hm)
  norm_num [show p.1.length = 2 by rfl]

theorem triangle_charge (hxy : (G₂).Adj X Y) (hyz : (G₂).Adj Y Z) (hxz : (G₂).Adj X Z) :
    1/8 ≤ cycleSum G₂ 2 X := by
  have hsub : ({Y,Z} : Finset x.V) ⊆ univ.filter ((G₂).Adj X) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_filter.mpr ⟨mem_univ _,hxy⟩
    · rw [mem_singleton.mp hv]
      exact mem_filter.mpr ⟨mem_univ _,hxz⟩
  unfold cycleSum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
    (fun v _ _ => mul_nonneg (by positivity) (greenTail_nonneg G₂ 2 2 v X))) (by norm_num))
  rw [sum_pair hyz.ne]
  norm_num
  linarith only [via x hyz hxz.symm hxy.symm,via x hyz.symm hxy.symm hxz.symm]

lemma triangle_posE (hxy : (G₂).Adj X Y) (hyz : (G₂).Adj Y Z) (hxz : (G₂).Adj X Z) :
    3/8 ≤ SCPos0.posE G₂ 2 X := by
  let g (l : ℕ) (U : x.V) :=
    (((2:ℕ) : ℝ)⁻¹)^l * greenLen G₂ 2 l X U * cycleSum G₂ 2 U
  have gn (l : ℕ) (U : x.V) : 0 ≤ g l U :=
    mul_nonneg (mul_nonneg (by positivity) (SCPos0.greenLen_nonneg G₂ 2 _ _ _))
      (SCPos0.cycleSum_nonneg G₂ 2 _)
  have hsize : 1 < Fintype.card x.V :=
    Fintype.one_lt_card_iff.mpr ⟨X,Y,hxy.ne⟩
  have hl : ({0,1} : Finset ℕ) ⊆ range (Fintype.card x.V) := by
    intro i hi
    simp at hi
    exact mem_range.mpr (by omega)
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun l => ∑ U, g l U) hl
    (fun l _ _ => sum_nonneg fun U _ => gn l U)
  rw [sum_pair (by decide : (0:ℕ) ≠ 1)] at hsum
  have h0 : 1/8 ≤ ∑ U, g 0 U := by
    refine le_trans ?_ (single_le_sum (f := g 0) (fun U _ => gn 0 U) (mem_univ X))
    simpa [g,v0b_greenLen_zero_self] using triangle_charge x hxy hyz hxz
  have h1 (U : x.V) (ha : (G₂).Adj X U) (hc : 1/8 ≤ cycleSum G₂ 2 U) : 1/32 ≤ g 1 U := by
    unfold g
    refine le_trans ?_ (mul_le_mul
      (mul_le_mul_of_nonneg_left (v0b_inv_le_greenLen_one G₂ 2 ha) (by positivity)) hc
      (by norm_num) (by have := SCPos0.greenLen_nonneg G₂ 2 1 X U; positivity))
    norm_num
  have hpair := sum_le_sum_of_subset_of_nonneg (f := g 1)
    (subset_univ ({Y,Z} : Finset x.V)) (fun U _ _ => gn 1 U)
  rw [sum_pair hyz.ne] at hpair
  change 3/8 ≤ 2 * ∑ l ∈ range (Fintype.card x.V), ∑ U, g l U
  linarith only [hsum,h0,hpair,h1 Y hxy (triangle_charge x hxy.symm hxz hyz),
    h1 Z hxz (triangle_charge x hxz.symm hxy hyz.symm)]

theorem triangle_lower (hxy : (G₂).Adj X Y) (hyz : (G₂).Adj Y Z) (hxz : (G₂).Adj X Z) :
    1/2 ≤ D6.originalWeight x X := by
  have hc (U : x.V) := SCCutsPre.N.cut_raw_aux.cycleSum_le_cutCharge G₂
    (le_refl 2) x.P.GS_degree_le U
  unfold D6.originalWeight SCCutsPre.V0c V0
  apply le_min (by norm_num)
  refine le_trans ?_ (v0b_le_Sop G₂ 2 _ (fun U =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G₂ 2 U) (by positivity))
      ((SCPos0.cycleSum_nonneg G₂ 2 U).trans (hc U))) X)
  linarith only [triangle_posE x hxy hyz hxz,triangle_charge x hxy hyz hxz,hc X,
    show 0 ≤ (Fintype.card x.V : ℝ)⁻¹ by positivity]


/-- Tail of the fourth-power kernel. Keep the first two terms exact
and telescope the rest against the integral of the decreasing kernel. -/
lemma fourth_tail (n : ℕ) :
    ∑ j ∈ range n, ((1 + ((j+1 : ℕ) : ℝ)) ^ 4)⁻¹ ≤ 9/100 := by
  have h (k : ℕ) (hk : 2 ≤ k) :
      ∑ j ∈ range k, ((1 + ((j+1 : ℕ) : ℝ)) ^ 4)⁻¹ ≤
        9/100 - 1 / (3 * ((k:ℝ) + 1)^3) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [sum_range_succ]
    | succ k _ ih =>
      rw [sum_range_succ]
      have he : (1 + ((k+1 : ℕ) : ℝ)) = k + (2 : ℝ) := by push_cast; ring
      have ht : ((k + (2 : ℝ)) ^ 4)⁻¹ ≤
          1 / (3 * ((k : ℝ) + 1)^3) - 1 / (3 * ((k : ℝ) + 2)^3) := by
        field_simp
        ring_nf
        linarith [Nat.cast_nonneg (α := ℝ) k,sq_nonneg (k:ℝ)]
      rw [he,show ((k+1 : ℕ) : ℝ) + 1 = k + (2:ℝ) by push_cast; ring]
      linarith only [ih,ht]
  by_cases hn : 2 ≤ n
  · exact (h n hn).trans (sub_le_self _ (by positivity))
  · have : n < 2 := by omega
    interval_cases n <;> norm_num [sum_range_succ]

lemma failure_bound (X : x.V) :
    (∑' j : ℕ, ((1 + (j:ℝ)) ^ 6)⁻¹ * failProb G₂ 2 j X) ≤ 9/400 := by
  refine Real.tsum_le_of_sum_range_le
    (fun j => mul_nonneg (by positivity) (failProb_nonneg (by decide) x.P.GS_degree_le j X)) ?_
  rintro (_|n)
  · norm_num
  rw [sum_range_succ',failProb_eq (r := 0),survLen_one,sub_self,mul_zero,add_zero]
  refine le_trans ?_ (show 1/4 * (9/100 : ℝ) ≤ 9/400 by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth_tail n) (by norm_num : (0:ℝ) ≤ 1/4))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_of_le_one_right (by positivity)
    (SCCutsPre.N.p4_charge_aux.failProb_le_one G₂ 2 (j+1) X)).trans ?_
  rw [show 6 = 2 + 4 from rfl,pow_add,mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma origin (X : x.V) (f : x.V → ℝ) :
    ∑ Y, greenLen G₂ 2 0 X Y * f Y = f X := by
  rw [sum_eq_single_of_mem X (mem_univ _),v0b_greenLen_zero_self,one_mul]
  intro Y _ hne
  have hz : greenLen G₂ 2 0 X Y = 0 := by
    unfold greenLen
    apply sum_eq_zero
    intro q hq
    exact (hne (SimpleGraph.Walk.eq_of_length_eq_zero (mem_filter.mp hq).2).symm).elim
  rw [hz,zero_mul]

lemma green_bound (X : x.V) (l : ℕ) (f : x.V → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ Y, greenLen G₂ 2 l X Y ≠ 0 → f Y ≤ c) :
    ∑ Y, greenLen G₂ 2 l X Y * f Y ≤ 3/2 * c := by
  have hrow : ∑ Y, greenLen G₂ 2 l X Y ≤ 3/2 := by
    convert v0b_rowSum G₂ (by decide : 1 ≤ 2) x.P.GS_degree_le l X using 1
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hrow hc)
  rw [sum_mul]
  refine sum_le_sum fun Y _ => ?_
  by_cases h : greenLen G₂ 2 l X Y = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (hf Y h) (SCPos0.greenLen_nonneg G₂ 2 l X Y)

lemma positive_upper (hc : ∀ U, cycleSum G₂ 2 U ≤ 127/1000) (X : x.V) :
    SCPos0.posE G₂ 2 X ≤ 5 * (127/1000) := by
  unfold SCPos0.posE
  simp_rw [mul_assoc (((2:ℕ):ℝ)⁻¹ ^ _) (greenLen _ _ _ _ _) _, ← mul_sum]
  cases Fintype.card x.V with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ',pow_zero,one_mul,origin]
    have htail : ∑ l ∈ range n, (((2:ℕ):ℝ)⁻¹)^(l+1) *
        (∑ Y, greenLen G₂ 2 (l+1) X Y * cycleSum G₂ 2 Y) ≤ 3/2 * (127/1000) := by
      have hg : ∑ l ∈ range n, (((2:ℕ):ℝ)⁻¹)^(l+1) ≤ 1 := by
        simp_rw [pow_succ]
        rw [← sum_mul,geom_sum_eq (by norm_num : (((2:ℕ):ℝ)⁻¹) ≠ 1)]
        norm_num
        linarith [show (0:ℝ) ≤ (2⁻¹:ℝ)^n by positivity]
      refine le_trans ?_ (mul_le_of_le_one_left (by norm_num) hg)
      rw [sum_mul]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (green_bound x X (l+1) _ (by norm_num) (fun Y _ => hc Y)) (by positivity)
    linarith only [hc X,htail]


def source (Y : x.V) :=
  SCPos0.posE G₂ 2 Y + (Fintype.card x.V : ℝ)⁻¹ + SCCutsPre.cutCharge G₂ 2 Y

lemma source_bound (hc : ∀ U, cycleSum G₂ 2 U ≤ 127/1000)
    (hn : 100 ≤ Fintype.card x.V) (Y : x.V) :
    source x Y ≤ 159/200 + SCGen.degDefect G₂ 2 Y := by
  have hc' : (100 : ℝ) ≤ Fintype.card x.V := by exact_mod_cast hn
  have hi := inv_anti₀ (by norm_num : (0:ℝ) < 100) hc'
  unfold source SCCutsPre.cutCharge
  linarith only [hi,positive_upper x hc Y,hc Y,failure_bound x Y]

/-- Even allowing degree defects away from the root, the original
weight stays strictly below one on a large graph whose largest cycle
sum is at most 0.127, just above the mass 1/8 of a single triangle. -/
theorem triangle_upper (hc : ∀ U, cycleSum G₂ 2 U ≤ 127/1000)
    (hn : 100 ≤ Fintype.card x.V) (X : x.V) (hx : (G₂).degree X = 3) :
    D6.originalWeight x X ≤ 199/200 := by
  have hx0 := source_bound x hc hn X
  have hz : SCGen.degDefect G₂ 2 X = 0 := by norm_num [SCGen.degDefect,hx]
  rw [hz,add_zero] at hx0
  have hs (l : ℕ) (Y : x.V) (hy : greenLen G₂ 2 (l+1) X Y ≠ 0) :
      source x Y ≤ 159/200 + 2/3 := by
    have hd : 1 ≤ (G₂).degree Y := by
      by_cases he : X = Y
      · rw [← he,hx]; decide
      unfold greenLen at hy
      obtain ⟨p,_,_⟩ := exists_ne_zero_of_sum_ne_zero hy
      exact p.1.reachable.degree_pos_right he
    have hd' : (1:ℝ) ≤ (G₂).degree Y := by exact_mod_cast hd
    refine (source_bound x hc hn Y).trans (add_le_add le_rfl ?_)
    unfold SCGen.degDefect
    push_cast
    linarith
  refine (min_le_right (1:ℝ) (Sop G₂ 2 (source x) X)).trans ?_
  unfold Sop
  cases Fintype.card x.V with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ',origin,Nat.cast_zero,add_zero,one_pow,inv_one,one_mul]
    refine le_trans (add_le_add ?_ hx0) (show (9/100 : ℝ) * (3/2 * (159/200 + 2/3)) + 159/200 ≤ 199/200 by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (fourth_tail n) (by norm_num))
    rw [sum_mul]
    exact sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (green_bound x X (l+1) (source x) (by norm_num) (hs l)) (by positivity)

theorem marked_lt (hc : ∀ U, cycleSum G₂ 2 U ≤ 127/1000)
    (hn : 100 ≤ Fintype.card x.V) (X : x.V) (hx : (G₂).degree X = 3)
    (w : Word 2 x.t) (i : D6.Window 2 x.t) (j : ℕ) (s : Fin 2)
    (hr : D4.slotRoot x w j s = some X) (hm : D6.markSum x w (.inl i) (j,s) < 1/200) :
    D6.weight x w (.inl i) (some (j,s)) < 1 := by
  simp only [D6.weight,hr]
  exact (min_le_right _ _).trans_lt (by linarith only [triangle_upper x hc hn X hx,hm])

end Triangle

end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Reciprocal
end
