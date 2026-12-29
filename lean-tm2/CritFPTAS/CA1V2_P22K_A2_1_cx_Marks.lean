import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P15_Window
import CritFPTAS.SCCutsPreN_cut_raw
import CritFPTAS.CA1V2_P22K_A2_1_cx_Rows
import CritFPTAS.CA1V2_P7K_S4_c_OtherRows

/-!
# A saturated side window has a shallow comparison

At each depth the interior count is bounded by the forward branching
estimate. At a fixed vertex each counterpart has at most d+2 matching
vertices by injectivity of its interior labels.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCCutsPre
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {i : D6.Index d x.t}
  {a : D6.Label d} {z : x.V}

theorem comparisons_bound (hd : 2 ≤ d) (hw : x.P.live w) (ht : 1 ≤ x.t)
    (i : D6.Index d x.t) (a : D6.Label d) (γ : Wd d) :
    D6.comparisons x w i a γ ≤ i.len * d * (d+2) + 1 := by
  classical
  let cs := D6.counterparts x w i a
  have hn : cs.card ≤ i.len * d := by
    unfold cs D6.counterparts
    refine le_trans (card_le_card (erase_subset _ _)) (le_trans (card_filter_le _ _) ?_)
    simp [Nat.card_Ico]
  unfold D6.comparisons
  apply Nat.add_le_add _ (by split <;> omega)
  refine le_trans (sum_le_card_nsmul _ _ (d+2) ?_) ?_
  · intro c hc
    have hh := (mem_filter.mp (mem_erase.mp hc).2).2
    obtain ⟨v,hv,_⟩ := (mem_filter.mp hh).2.2.2
    have hU := (P15.Contact.side_tree x w (x.P.sdl_bareLive_of_live w hw) ht
      (a := c) hh hv hd).1
    let u := (D6.tree x w a).lab γ
    refine le_trans ?_ ((card_insert_le u (x.P.GS.neighborFinset u)).trans ?_)
    · apply card_le_card_of_injOn (D6.tree x w c).lab
      · intro δ hδ
        exact mem_insert.mpr ((mem_filter.mp hδ).2.2.imp Eq.symm
          (x.P.GS.mem_neighborFinset _ _).mpr)
      · intro δ hδ δ' hδ' he
        exact hU.inj (by simpa only [mem_coe,insert_eq_of_mem hU.root_mem] using (mem_filter.mp hδ).1)
          (by simpa only [mem_coe,insert_eq_of_mem hU.root_mem] using (mem_filter.mp hδ').1) he
    · rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.add_le_add_right (x.P.GS_degree_le _) 1
  · simpa only [smul_eq_mul] using Nat.mul_le_mul_right (d+2) hn

theorem mark_level (hd : 2 ≤ d) (hw : x.P.live w) (ht : 1 ≤ x.t)
    (i : D6.Index d x.t) (hT : IsCut x.P.GS d z (some (bbOf x.P w a.1)) (D6.tree x w a))
    (n : ℕ) (hn : 1 ≤ n) :
    ∑ γ ∈ (D6.tree x w a).S.filter (fun γ => γ.length = n),
      (D6.comparisons x w i a γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
        (i.len * (d : ℝ) * (d+2) + 1) * 2 * ((d : ℝ)⁻¹) ^ n := by
  let T := D6.tree x w a
  let S := T.S.filter (fun γ => γ.length = n)
  let C := (i.len * (d : ℝ) * (d+2) + 1)
  have hc : S.card ≤ 2 * d ^ n := by
    have h := SCCutsPre.N.cut_raw_aux.card_level_le x.P.GS_degree_le hT (n-1)
    rw [Nat.sub_add_cancel hn] at h
    refine (card_le_card (show S ⊆ _ from ?_)).trans (h.trans ?_)
    · intro γ hγ
      exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hγ).1,(mem_filter.mp hγ).2⟩
    · conv_rhs => rw [← Nat.sub_add_cancel hn,pow_succ]
      rw [mul_comm (d^(n-1)) d, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr : (S.card : ℝ) ≤ 2 * (d : ℝ)^n := by exact_mod_cast hc
  calc
    _ ≤ ∑ _γ ∈ S, C * ((d:ℝ)⁻¹)^(2*n) := by
      refine sum_le_sum fun γ hγ => ?_
      rw [(mem_filter.mp hγ).2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold C
      exact_mod_cast comparisons_bound hd hw ht i a γ
    _ = S.card * (C * ((d:ℝ)⁻¹)^(2*n)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2 * (d : ℝ)^n) * (C * ((d:ℝ)⁻¹)^(2*n)) :=
      mul_le_mul_of_nonneg_right hr (by unfold C; positivity)
    _ = _ := by
      change _ = C * 2 * _
      rw [two_mul n,pow_add,inv_pow]
      field_simp

theorem mark_tail (hd : 2 ≤ d) (n : ℕ) :
    (n * (d : ℝ) * (d+2) + 1) * 2 * ((d:ℝ)⁻¹) ^ (n+10) ≤ 1/8 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hn : (n:ℝ) + 1 ≤ (d:ℝ)^n := by
    exact_mod_cast (show n+1 ≤ d^n from
      (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left hd n))
  have he : (n * (d : ℝ) * (d+2) + 1) ≤ (d:ℝ)^n * (2 * d^2) := by
    have h₁ : (d:ℝ) * (d+2) ≤ 2 * d^2 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)
    have h₃ := mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ 2 * d^2)
    nlinarith
  have h₄ : (32:ℝ) ≤ (d:ℝ)^8 :=
    (by norm_num : (32:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) hd' _)
  rw [inv_pow,mul_inv_le_iff₀ (by positivity)]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : (0:ℝ) ≤ (d:ℝ)^n * d^2)
  rw [pow_add,show (d:ℝ)^10 = d^2 * d^8 by ring]
  linarith

theorem small_marks (hd : 2 ≤ d) (hw : x.P.live w) (ht : 1 ≤ x.t)
    (i : D6.Index d x.t) (hT : IsCut x.P.GS d z (some (bbOf x.P w a.1)) (D6.tree x w a))
    (hsmall : ∀ γ ∈ (D6.tree x w a).S, γ.length < i.len + 10 → D6.comparisons x w i a γ = 0) :
    D6.markSum x w i a ≤ 1/4 := by
  classical
  let T := D6.tree x w a
  let f := fun γ => (D6.comparisons x w i a γ : ℝ) * ((d:ℝ)⁻¹) ^ (2 * γ.length)
  let K := i.len + 10
  let s := T.S.filter (fun γ => K ≤ γ.length)
  let N := T.S.sup List.length + 1
  have hsum : D6.markSum x w i a = ∑ γ ∈ s, f γ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro γ hγ hn
    have hlt : γ.length < i.len + 10 := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hγ,h⟩)
    simp [f,hsmall γ hγ hlt]
  have maps : ∀ γ ∈ s, γ.length ∈ Ico K N := fun γ hγ =>
    mem_Ico.mpr ⟨(mem_filter.mp hγ).2,Nat.lt_succ_of_le
      (le_sup (f := List.length) (mem_filter.mp hγ).1)⟩
  rw [hsum,← sum_fiberwise_of_maps_to (g := List.length) maps]
  let C := (i.len * (d : ℝ) * (d+2) + 1) * 2
  refine le_trans (b := ∑ n ∈ Ico K N, C * ((d:ℝ)⁻¹)^n) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    have h := (mem_Ico.mp hn).1
    have he : s.filter (fun γ => γ.length = n) = T.S.filter (fun γ => γ.length = n) := by
      ext γ
      simp only [s,mem_filter]
      exact ⟨fun ⟨⟨hm,_⟩,he⟩ => ⟨hm,he⟩,fun ⟨hm,he⟩ => ⟨⟨hm,he.symm ▸ h⟩,he⟩⟩
    rw [he]
    exact mark_level hd hw ht i hT n (by unfold K at h; omega)
  · rw [sum_Ico_eq_sum_range]
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hinv : (d:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
    have hq : ∀ m : ℕ, ∑ n ∈ range m, (1/2:ℝ)^n ≤ 2 := by
      intro m
      rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
      rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]
      linarith [show 0 ≤ (1/2:ℝ)^m by positivity]
    calc
      _ ≤ ∑ n ∈ range (N-K), (1/8:ℝ) * (1/2:ℝ)^n := by
        refine sum_le_sum fun n _ => ?_
        rw [pow_add,← mul_assoc]
        exact mul_le_mul (mark_tail hd i.len)
          (pow_le_pow_left₀ (by positivity) hinv n) (by positivity) (by norm_num)
      _ ≤ 1/4 := by rw [← mul_sum]; linarith [hq (N-K)]

theorem shallow_comparison (hd : 2 ≤ d) (hw : x.P.live w) (ht : 1 ≤ x.t)
    (ha : a.2 ∈ D6.sides x w a.1) (hz : D4.slotRoot x w a.1 a.2 = some z)
    (hs : 1 ≤ D6.originalWeight x z + D6.markSum x w i a)
    (hl : 1 < D4.depth x w a.1 a.2) :
    ∃ γ ∈ (D6.tree x w a).S, γ.length < i.len + 10 ∧ D6.comparisons x w i a γ ≠ 0 := by
  have hwt : D6.originalWeight x z < 1/2 := by
    by_contra! hge
    have hp : 0 < D6.originalWeight x z := by linarith
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    rw [D4.depth,hz] at hl
    refine (not_le.mpr hl) (show SCTransport.rIdx d (D6.originalWeight x z) ≤ 1 from ?_)
    apply Nat.ceil_le.mpr
    rw [Nat.cast_one,Real.logb_le_iff_le_rpow (by linarith : 1 < (d:ℝ)) (by positivity),
      Real.rpow_one,div_le_iff₀ hp]
    nlinarith
  by_contra! hno
  have hT := (P15.Contact.side_tree x w (x.P.sdl_bareLive_of_live w hw) ht (a := a) ha hz hd).1
  have hm := small_marks hd hw ht i hT hno
  linarith

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
