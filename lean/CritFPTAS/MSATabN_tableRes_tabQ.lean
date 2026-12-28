import CritFPTAS.MSATabDefs
import CritFPTAS.MSATabN_kOf_le

/-! Node `tableRes_tabQ` (`MSATabNodes.lean:115`), proof (`AHReadTable.lean:232`, `UADATAssemble.lean:55`). -/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset
open CritFPTAS.MSA (TabParams)

/-! ## Ports, simple paths, and `revTableC` -/

section PortsPaths

variable {V : Type} [DecidableEq V] {d : ℕ}

private theorem gsAdj_of_mem_portsC (P : DirectedProblem V d) {q : Option V} {x y : V}
    (hy : y ∈ portsC P q x) : P.GS.Adj x y := by
  unfold portsC at hy
  rcases List.mem_append.1 hy with hr | hs
  · unfold revPort at hr
    rcases q with _ | z
    · simp at hr
    · dsimp only at hr
      split_ifs at hr with h
      · rw [List.mem_singleton.1 hr]
        exact ⟨h.2.2, h.1, h.2.1⟩
      · simp at hr
  · unfold slotPorts at hs
    split_ifs at hs with hxS
    · rw [List.mem_flatMap] at hs
      obtain ⟨j, -, hj⟩ := hs
      rcases hsl : P.slots x q j with _ | z
      · rw [hsl] at hj; simp at hj
      · rw [hsl] at hj
        dsimp only at hj
        split_ifs at hj with hzS
        · rw [List.mem_singleton.1 hj]
          exact ⟨(P.slot_adj x q j z hsl).1, hxS, hzS⟩
        · simp at hj
    · simp at hs

private theorem pathsIter_sound (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ (b : ℕ) (e : List V × (Option V × V)), e ∈ pathsIter P p u b →
      e.1.length = b + 1 ∧ e.1.head? = some e.2.2 ∧ e.1.getLast? = some u ∧
        e.1.IsChain P.GS.Adj ∧ e.1.Nodup
  | 0, e, h => by
    simp only [pathsIter, List.mem_singleton] at h
    subst h
    exact ⟨rfl, rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩
  | b + 1, e, h => by
    simp only [pathsIter, pathStep, List.mem_flatMap] at h
    obtain ⟨e', he', y, hy, hmem⟩ := h
    split_ifs at hmem with hye
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      obtain ⟨hlen, hhead, hlast, hch, hnd⟩ := pathsIter_sound P p u b e' he'
      have hadj : P.GS.Adj y e'.2.2 := (gsAdj_of_mem_portsC P hy).symm
      refine ⟨by simp [hlen], rfl, ?_, ?_, List.nodup_cons.2 ⟨hye, hnd⟩⟩
      · rcases hlist : e'.1 with _ | ⟨a, l⟩
        · simp [hlist] at hlen
        · simpa [hlist] using hlast
      · refine List.isChain_cons.2 ⟨fun z hz => ?_, hch⟩
        rw [hhead] at hz
        cases hz
        exact hadj

variable [Fintype V]

private theorem pathsC_subset_simplePathsFrom (P : DirectedProblem V d) (p : Option V) (u : V)
    (b : ℕ) : pathsC P p u b ⊆ AH.simplePathsFrom P u b := by
  intro L hL
  rw [pathsC, List.mem_toFinset] at hL
  simp only [simplePathsC, List.mem_map] at hL
  obtain ⟨e, he, rfl⟩ := hL
  obtain ⟨hlen, -, hlast, hch, hnd⟩ := pathsIter_sound P p u b e he
  rw [AH.mem_simplePathsFrom]
  refine ⟨by simp [hlen], by rw [List.head?_reverse, hlast], ?_, List.nodup_reverse.2 hnd⟩
  rw [List.isChain_reverse]
  exact hch.imp fun _ _ h => h.symm

private theorem revSuppG_subset_revSupp (P : DirectedProblem V d) (H : ℕ) (p : Option V) (u : V) :
    revSuppG (pathsC P) H p u ⊆ AH.revSupp P H u := by
  intro T hT
  rcases Finset.mem_insert.1 hT with rfl | h
  · exact Finset.mem_insert_self _ _
  · obtain ⟨b, hb, hTb⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨b, hb, pathsC_subset_simplePathsFrom P p u b hTb⟩)

private theorem revLawC_intMul (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (p : Option V) (u : V)
    (T : List V) : AH.RevIntMul (revLawG d (pathsC P) H κ c p u T) (AH.revDen d H κ c) := by
  unfold revLawG
  split_ifs with hg hT hS hT'
  · have h1 : AH.RevIntMul 1 (AH.revDen d H κ c) := ⟨AH.revDen d H κ c, by simp⟩
    have hm : AH.RevIntMul (revMassG d (pathsC P) H κ c p u) (AH.revDen d H κ c) := by
      unfold revMassG
      refine AH.RevIntMul.sum _ _ _ fun b hb => ?_
      obtain ⟨n, hn⟩ := AH.pathMass_intMul d H κ c (Finset.mem_Icc.1 hb).2
      exact ⟨(pathsC P p u b).card * n, by rw [mul_assoc, hn]; push_cast; ring⟩
    obtain ⟨n₁, h₁⟩ := h1
    obtain ⟨n₂, h₂⟩ := hm
    exact ⟨n₁ - n₂, by rw [sub_mul, h₁, h₂]; push_cast; ring⟩
  · apply AH.pathMass_intMul
    unfold revSuppG at hS
    rcases Finset.mem_insert.1 hS with h | h
    · exact absurd h hT
    · obtain ⟨b, hb, hTb⟩ := Finset.mem_biUnion.1 h
      rw [pathsC_len P p u b T hTb]
      have := (Finset.mem_Icc.1 hb).2
      omega
  · exact ⟨0, by simp⟩
  · exact ⟨AH.revDen d H κ c, by simp⟩
  · exact ⟨0, by simp⟩

end PortsPaths

private theorem revTableC_res (d : ℕ) (κ c : ℚ) :
    ∃ B₀ : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (P : DirectedProblem W d) (H : ℕ),
      (revTableC P H κ c).k = 1 ∧ (revTableC P H κ c).TupleLenLE (H + 1) ∧
      (revTableC P H κ c).SuppCardLE ((d + 2) ^ (H + 1)) ∧
      (revTableC P H κ c).LawBitsLE (B₀ * (H + 1)) := by
  obtain ⟨_, hAH⟩ := AH.revTable_res (d := d) κ c
  refine ⟨c.den + κ.den * max d 1, fun {W} _ _ P H => ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro i t p u ℓ T hT
    change T ∈ revSuppG (pathsC P) H p u at hT
    rcases Finset.mem_insert.1 hT with rfl | h
    · simp
    · obtain ⟨b, hb, hTb⟩ := Finset.mem_biUnion.1 h
      rw [pathsC_len P p u b T hTb]
      have := (Finset.mem_Icc.1 hb).2
      omega
  · intro i t p u ℓ
    exact (Finset.card_le_card (revSuppG_subset_revSupp P H p u)).trans
      ((hAH P H).2.2.1 i t p u ℓ)
  · intro i t p u ℓ T
    change (revLawG d (pathsC P) H κ c p u T).num.natAbs ≤ _ ∧
      (revLawG d (pathsC P) H κ c p u T).den ≤ _
    have hn : 0 ≤ revLawG d (pathsC P) H κ c p u T := (revTableC P H κ c).law_nonneg i t p u ℓ T
    have hle1 : revLawG d (pathsC P) H κ c p u T ≤ 1 := by
      have hs : ∑ T' ∈ revSuppG (pathsC P) H p u, revLawG d (pathsC P) H κ c p u T' = 1 :=
        (revTableC P H κ c).law_sum i t p u ℓ
      have hnn : ∀ T', 0 ≤ revLawG d (pathsC P) H κ c p u T' :=
        (revTableC P H κ c).law_nonneg i t p u ℓ
      have hz : T ∉ revSuppG (pathsC P) H p u → revLawG d (pathsC P) H κ c p u T = 0 :=
        (revTableC P H κ c).law_supp i t p u ℓ T
      by_cases hT : T ∈ revSuppG (pathsC P) H p u
      · rw [← hs]; exact Finset.single_le_sum (fun T' _ => hnn T') hT
      · rw [hz hT]; exact zero_le_one
    obtain ⟨h1, h2⟩ := AH.rev_bits_of_intMul (AH.revDen_pos d H κ c)
      (revLawC_intMul P H κ c p u T) hn hle1
    have h3 := AH.revDen_le d H κ c
    exact ⟨h1.trans h3, h2.trans h3⟩

private theorem revTableC_A2 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 0 < d)
    {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (P : DirectedProblem V d) (H : ℕ) {a : ℝ} (hκa : (κ : ℝ) * Real.exp a < 1) :
    (revTableC P H κ c).A2 a (AH.revJ P κ c a) ∧
      RowColBounded (AH.revJ P κ c a)
        ((c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 / (1 - κ * Real.exp a) ^ 2) := by
  by_cases hd2 : 2 ≤ d
  · obtain ⟨hA, hB⟩ := AH.revTable_A2 hd2 hκ hc P H hκa
    refine ⟨fun t p u ℓ v => ?_, hB⟩
    have hA' := hA t p u ℓ v
    change ∑ _i : Fin 1, ∑ T ∈ AH.revSupp P H u, ((AH.revLaw P H κ c u T : ℚ) : ℝ) *
      Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) ≤ AH.revJ P κ c a u v at hA'
    show ∑ _i : Fin 1, ∑ T ∈ revSuppG (pathsC P) H p u,
      ((revLawG d (pathsC P) H κ c p u T : ℚ) : ℝ) *
      Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) ≤ AH.revJ P κ c a u v
    rw [Fin.sum_univ_one] at hA' ⊢
    refine le_trans ?_ hA'
    calc ∑ T ∈ revSuppG (pathsC P) H p u, ((revLawG d (pathsC P) H κ c p u T : ℚ) : ℝ) *
          Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0)
        ≤ ∑ T ∈ revSuppG (pathsC P) H p u, ((AH.revLaw P H κ c u T : ℚ) : ℝ) *
          Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun T hT => ?_
            by_cases hnil : T = []
            · subst hnil; simp
            · rcases Finset.mem_insert.1 hT with h | h
              · exact absurd h hnil
              · obtain ⟨b, hb, hTpath⟩ := Finset.mem_biUnion.1 h
                have hTsimple := pathsC_subset_simplePathsFrom P p u b hTpath
                have hlen := pathsC_len P p u b T hTpath
                have hlawAH : AH.revLaw P H κ c u T = c * κ ^ b / (d : ℚ) ^ b :=
                  AH.revTable_law_path hd2 hκ hc P H (Finset.mem_Icc.1 hb).1 (Finset.mem_Icc.1 hb).2
                    hTsimple ⟨0, one_pos⟩ t p ℓ
                have hlawC_le : revLawG d (pathsC P) H κ c p u T ≤ AH.revLaw P H κ c u T := by
                  rw [hlawAH]
                  by_cases hg : revGuardG d (pathsC P) H κ c p u
                  · simp [revLawG, hg, hnil, hT, hlen]
                  · simp only [revLawG, hg, if_false, hnil]
                    have hc0 := hc.1.le; have hκ0 := hκ.1.le
                    positivity
                have hlawC_le' : (revLawG d (pathsC P) H κ c p u T : ℝ) ≤
                    (AH.revLaw P H κ c u T : ℝ) := by exact_mod_cast hlawC_le
                have hmul : 0 ≤ Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) := by
                  split_ifs <;> positivity
                rw [mul_assoc, mul_assoc]
                exact mul_le_mul_of_nonneg_right hlawC_le' hmul
      _ ≤ ∑ T ∈ AH.revSupp P H u, ((AH.revLaw P H κ c u T : ℚ) : ℝ) *
          Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (revSuppG_subset_revSupp P H p u)
              fun T _ _ => ?_
            have hnn : (0 : ℝ) ≤ (AH.revLaw P H κ c u T : ℝ) := by
              exact_mod_cast (AH.revTable P H κ c).law_nonneg ⟨0, one_pos⟩ t p u ℓ T
            split_ifs <;> positivity
  · obtain rfl : d = 1 := by omega
    have hκ0 : (0 : ℝ) ≤ κ := by exact_mod_cast hκ.1.le
    have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast hc.1.le
    have hE : 0 < Real.exp a := Real.exp_pos a
    set r : ℝ := (κ : ℝ) * Real.exp a with hr
    have hr0 : 0 ≤ r := mul_nonneg hκ0 hE.le
    have h1r : 0 < 1 - r := by linarith
    set N : V → V → ℕ → ℕ := fun u v j =>
      ((AH.simplePathsFrom P u j).filter (fun L => L.getLast? = some v)).card with hN
    set C₁ : ℝ := (c : ℝ) * Real.exp a * (((1 : ℝ) + 1) / 1) with hC₁
    have hC₁0 : 0 ≤ C₁ := by positivity
    have hJ : ∀ u v, AH.revJ P κ c a u v =
        C₁ / (1 - r) * ∑ j ∈ Finset.range (Fintype.card V + 1), r ^ j * (N u v j : ℝ) := by
      intro u v
      simp [AH.revJ, hC₁, hr, hN]
    have hJ0 : ∀ u v, 0 ≤ AH.revJ P κ c a u v := by
      intro u v
      rw [hJ]
      exact mul_nonneg (div_nonneg hC₁0 h1r.le)
        (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hr0 j) (Nat.cast_nonneg _))
    have hNz : ∀ u v j, Fintype.card V ≤ j → N u v j = 0 := by
      intro u v j hj
      simp only [hN, AH.simplePathsFrom_eq_empty P u hj, Finset.filter_empty, Finset.card_empty]
    have hrow : ∀ u, ∑ v, AH.revJ P κ c a u v ≤
        (c : ℝ) * Real.exp a * (((1 : ℕ) : ℝ) + 1) ^ 2 / (1 - r) ^ 2 := by
      intro u
      simp_rw [hJ]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hs : ∀ j, ∑ v, (N u v j : ℝ) = ((AH.simplePathsFrom P u j).card : ℝ) := by
        intro j; exact_mod_cast AH.sum_card_last P u j
      simp_rw [hs]
      have hb : ∀ j, r ^ j * ((AH.simplePathsFrom P u j).card : ℝ) ≤ 2 * r ^ j := by
        intro j
        have h' : ((AH.simplePathsFrom P u j).card : ℝ) ≤ 2 := by
          have := AH.card_simplePathsFrom_le P u j
          simp only [one_mul, one_pow, mul_one] at this
          exact_mod_cast this
        calc r ^ j * ((AH.simplePathsFrom P u j).card : ℝ) ≤ r ^ j * 2 :=
              mul_le_mul_of_nonneg_left h' (pow_nonneg hr0 j)
          _ = 2 * r ^ j := mul_comm _ _
      calc C₁ / (1 - r) * ∑ j ∈ Finset.range (Fintype.card V + 1),
            r ^ j * ((AH.simplePathsFrom P u j).card : ℝ)
          ≤ C₁ / (1 - r) * ∑ j ∈ Finset.range (Fintype.card V + 1), 2 * r ^ j :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hb j) (div_nonneg hC₁0 h1r.le)
        _ = C₁ / (1 - r) * (2 * ∑ j ∈ Finset.range (Fintype.card V + 1), r ^ j) := by
            rw [← Finset.mul_sum]
        _ ≤ C₁ / (1 - r) * (2 * (1 / (1 - r))) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC₁0 h1r.le)
            exact mul_le_mul_of_nonneg_left (AH.geom_sum_le_inv_one_sub hr0 (by linarith) _)
              (by norm_num)
        _ = (c : ℝ) * Real.exp a * (((1 : ℕ) : ℝ) + 1) ^ 2 / (1 - r) ^ 2 := by
            rw [hC₁]; field_simp; ring
    have hrow' : ∀ u, ∑ v, AH.revJ P κ c a u v ≤
        (c : ℝ) * Real.exp a * ((((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ)) ^ 2 /
          (1 - (κ : ℝ) * Real.exp a) ^ 2 := by
      intro u
      simpa [hr] using hrow u
    refine ⟨fun t p u ℓ v => ?_, hJ0, hrow', fun v => ?_⟩
    · show ∑ _i : Fin 1, ∑ T ∈ revSuppG (pathsC P) H p u,
        ((revLawG 1 (pathsC P) H κ c p u T : ℚ) : ℝ) *
        Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) ≤ AH.revJ P κ c a u v
      rw [Fin.sum_univ_one]
      unfold revSuppG
      rw [Finset.sum_insert (nil_not_mem_biUnionG (pathsC_len P) H p u)]
      simp only [List.not_mem_nil, if_false, mul_zero, zero_add]
      rw [Finset.sum_biUnion]
      · have hterm : ∀ b ∈ Finset.Icc 1 H, ∑ T ∈ pathsC P p u b,
            ((revLawG 1 (pathsC P) H κ c p u T : ℚ) : ℝ) *
            Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) ≤
            C₁ * ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * (r ^ j * r ^ (b - j)) := by
          intro b hb
          set K : ℝ := (c : ℝ) * (κ : ℝ) ^ b * Real.exp (a * ((b : ℝ) + 1)) with hK
          have hK0 : 0 ≤ K := by positivity
          have hle : ∀ T ∈ pathsC P p u b, ((revLawG 1 (pathsC P) H κ c p u T : ℚ) : ℝ) *
              Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0) ≤
              K * (if v ∈ T then (1 : ℝ) else 0) := by
            intro T hT
            have hlen := pathsC_len P p u b T hT
            have hne : T ≠ [] := by intro h; simp [h] at hlen
            have hmem : T ∈ revSuppG (pathsC P) H p u :=
              Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, hb, hT⟩)
            have hlaw : revLawG 1 (pathsC P) H κ c p u T ≤ c * κ ^ b := by
              by_cases hg : revGuardG 1 (pathsC P) H κ c p u
              · simp [revLawG, hg, hne, hmem, hlen]
              · simp only [revLawG, hg, if_false, hne]
                have hc0q := hc.1.le; have hκ0q := hκ.1.le
                positivity
            have hlaw' : (revLawG 1 (pathsC P) H κ c p u T : ℝ) ≤ (c : ℝ) * (κ : ℝ) ^ b := by
              exact_mod_cast hlaw
            rw [hlen, hK]
            push_cast
            have hmul : 0 ≤ Real.exp (a * ((b : ℝ) + 1)) * (if v ∈ T then (1 : ℝ) else 0) := by
              split_ifs <;> positivity
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right hlaw' hmul
          have hsub : ∑ T ∈ pathsC P p u b, (if v ∈ T then (1 : ℝ) else 0) ≤
              (((AH.simplePathsFrom P u b).filter (fun L => v ∈ L)).card : ℝ) := by
            rw [← Finset.sum_boole]
            exact Finset.sum_le_sum_of_subset_of_nonneg (pathsC_subset_simplePathsFrom P p u b)
              fun _ _ _ => by split_ifs <;> norm_num
          have hcount : ((((AH.simplePathsFrom P u b).filter (fun L => v ∈ L)).card : ℕ) : ℝ) ≤
              ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * 2 := by
            have := AH.card_paths_mem_le P u v b
            simp only [one_mul, one_pow, mul_one] at this
            exact_mod_cast this
          calc ∑ T ∈ pathsC P p u b, ((revLawG 1 (pathsC P) H κ c p u T : ℚ) : ℝ) *
                Real.exp (a * (T.length : ℝ)) * (if v ∈ T then (1 : ℝ) else 0)
              ≤ ∑ T ∈ pathsC P p u b, K * (if v ∈ T then (1 : ℝ) else 0) :=
                Finset.sum_le_sum hle
            _ = K * ∑ T ∈ pathsC P p u b, (if v ∈ T then (1 : ℝ) else 0) := by
                rw [← Finset.mul_sum]
            _ ≤ K * ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * 2 :=
                mul_le_mul_of_nonneg_left (hsub.trans hcount) hK0
            _ = C₁ * ∑ j ∈ Finset.range (b + 1), (N u v j : ℝ) * (r ^ j * r ^ (b - j)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                obtain ⟨m, rfl⟩ : ∃ m, b = j + m :=
                  ⟨b - j, by have := Finset.mem_range.1 hj; omega⟩
                rw [Nat.add_sub_cancel_left, hK, hC₁, hr]
                have hexp : Real.exp (a * (((j + m : ℕ) : ℝ) + 1)) =
                    Real.exp a * Real.exp a ^ j * Real.exp a ^ m := by
                  rw [mul_add, mul_one, Real.exp_add, mul_comm a, Real.exp_nat_mul, pow_add]; ring
                rw [hexp, mul_pow, mul_pow, pow_add]
                norm_num; ring
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        have hnn : ∀ b j, 0 ≤ (N u v j : ℝ) * (r ^ j * r ^ (b - j)) := fun b j =>
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hr0 j) (pow_nonneg hr0 _))
        have hsub : ∑ b ∈ Finset.Icc 1 H, ∑ j ∈ Finset.range (b + 1),
              (N u v j : ℝ) * (r ^ j * r ^ (b - j)) ≤
            ∑ b ∈ Finset.range (H + 1), ∑ j ∈ Finset.range (b + 1),
              (N u v j : ℝ) * (r ^ j * r ^ (b - j)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ =>
            Finset.sum_nonneg fun j _ => hnn b j
          intro b hb
          exact Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hb).2; omega)
        rw [Finset.sum_range_diag_flip (H + 1)
          (fun j k => (N u v j : ℝ) * (r ^ j * r ^ k))] at hsub
        have hgeo : ∀ j, ∑ k ∈ Finset.range (H + 1 - j), (N u v j : ℝ) * (r ^ j * r ^ k) ≤
            r ^ j * (N u v j : ℝ) / (1 - r) := by
          intro j
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum]
          have := AH.geom_sum_le_inv_one_sub hr0 (by linarith) (H + 1 - j)
          have h0 : 0 ≤ (N u v j : ℝ) * r ^ j := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 j)
          calc (N u v j : ℝ) * r ^ j * ∑ k ∈ Finset.range (H + 1 - j), r ^ k
              ≤ (N u v j : ℝ) * r ^ j * (1 / (1 - r)) := mul_le_mul_of_nonneg_left this h0
            _ = r ^ j * (N u v j : ℝ) / (1 - r) := by ring
        have hext : ∑ j ∈ Finset.range (H + 1), r ^ j * (N u v j : ℝ) / (1 - r) ≤
            ∑ j ∈ Finset.range (Fintype.card V + 1), r ^ j * (N u v j : ℝ) / (1 - r) := by
          refine AH.sum_range_le_sum_range_card (V := V)
            (fun j => div_nonneg (mul_nonneg (pow_nonneg hr0 j) (Nat.cast_nonneg _)) h1r.le)
            (fun j hj => by rw [hNz u v j hj]; simp) _
        rw [hJ]
        calc C₁ * ∑ b ∈ Finset.Icc 1 H, ∑ j ∈ Finset.range (b + 1),
              (N u v j : ℝ) * (r ^ j * r ^ (b - j))
            ≤ C₁ * ∑ j ∈ Finset.range (H + 1), r ^ j * (N u v j : ℝ) / (1 - r) :=
              mul_le_mul_of_nonneg_left (hsub.trans (Finset.sum_le_sum fun j _ => hgeo j)) hC₁0
          _ ≤ C₁ * ∑ j ∈ Finset.range (Fintype.card V + 1), r ^ j * (N u v j : ℝ) / (1 - r) :=
              mul_le_mul_of_nonneg_left hext hC₁0
          _ = C₁ / (1 - r) * ∑ j ∈ Finset.range (Fintype.card V + 1), r ^ j * (N u v j : ℝ) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      · intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.2 fun T h₁ h₂ => hne ?_
        have e₁ := pathsC_len P p u b₁ T h₁
        have e₂ := pathsC_len P p u b₂ T h₂
        omega
    · refine le_trans (Finset.sum_le_sum fun u _ => ?_) (hrow' v)
      rw [hJ, hJ]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (div_nonneg hC₁0 h1r.le)
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 j)
      exact_mod_cast AH.card_paths_last_le P u v j

/-! ## `reqTableC` resources and (A2) -/

section ReqC

variable {V : Type} [DecidableEq V] {d : ℕ}

private theorem decodeC_length_le (P : DirectedProblem V d) (p : Option V) (u : V)
    (σ : List (Fin (d + 2))) : (decodeC P p u σ).length ≤ σ.length + 1 := by
  have h : ∀ (σ : List (Fin (d + 2))) (q : Option V) (x : V),
      (decodeFromC P u p q x σ).length ≤ σ.length := by
    intro σ
    induction σ with
    | nil => intro q x; simp [decodeFromC]
    | cons j σ ih =>
      intro q x
      simp only [decodeFromC, List.length_cons]
      split_ifs
      · exact (ih p u).trans (Nat.le_succ _)
      · cases (portsC P q x)[(j : ℕ)]? with
        | none => exact (ih q x).trans (Nat.le_succ _)
        | some y => simpa using ih (some x) y
  simpa [decodeC] using h σ p u

variable [Fintype V]

private theorem decodeC_mem_gsBall (P : DirectedProblem V d) (p : Option V) (u : V)
    (σ : List (Fin (d + 2))) {v : V} (hv : v ∈ decodeC P p u σ) : v ∈ P.gsBall σ.length u := by
  have h : ∀ (σ : List (Fin (d + 2))) (q : Option V) (x : V) (r : ℕ), x ∈ P.gsBall r u →
      ∀ v ∈ decodeFromC P u p q x σ, v ∈ P.gsBall (r + σ.length) u := by
    intro σ
    induction σ with
    | nil => intro q x r _ v hv; simp [decodeFromC] at hv
    | cons j σ ih =>
      intro q x r hx v hv
      simp only [decodeFromC] at hv
      split_ifs at hv
      · have := ih p u (r + 1) (P.mem_gsBall_self (r + 1) u) v hv
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      · cases hj : (portsC P q x)[(j : ℕ)]? with
        | none =>
          rw [hj] at hv
          have := ih q x (r + 1) (P.gsBall_mono (Nat.le_succ r) u hx) v hv
          simpa [Nat.add_assoc, Nat.add_comm 1] using this
        | some y =>
          rw [hj] at hv
          have hyadj : P.GS.Adj x y := gsAdj_of_mem_portsC P (List.mem_of_getElem? hj)
          have hyB : y ∈ P.gsBall (r + 1) u := P.mem_gsBall_succ_of_adj hx hyadj
          rcases List.mem_cons.1 hv with rfl | hv
          · exact P.gsBall_mono (by simp) u hyB
          · have := ih (some x) y (r + 1) hyB v hv
            simpa [Nat.add_assoc, Nat.add_comm 1] using this
  simp only [decodeC, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact P.mem_gsBall_self _ _
  · simpa using h σ p u 0 (P.mem_gsBall_self 0 u) v hv

private theorem reqTableC_res (P : DirectedProblem V d) (B Q : ℕ) :
    (reqTableC P B Q).k = 1 ∧ (reqTableC P B Q).TupleLenLE (Q + 1) ∧
      (reqTableC P B Q).SuppCardLE ((d + 2) ^ (Q + 1)) ∧
      (reqTableC P B Q).LawBitsLE ((Q + 1) * (Nat.log2 B + 1)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i t p c ℓ T hT
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hT
    change (if (x.1 : ℕ) = 0 then [] else decodeC P p c (List.ofFn x.2)).length ≤ Q + 1
    split_ifs
    · simp
    · have := decodeC_length_le P p c (List.ofFn x.2)
      rw [List.length_ofFn] at this
      have := x.1.isLt
      omega
  · intro i t p c ℓ
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    change Fintype.card (AH.ReqLab Q d) ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun q => (d + 2) ^ q) (Q + 1)]
    have : ∀ m : ℕ, ∑ q ∈ Finset.range m, (d + 2) ^ q ≤ (d + 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have := Nat.mul_le_mul_left ((d + 2) ^ m) (show 2 ≤ d + 2 by omega)
        omega
    exact this (Q + 1)
  · intro i t p c ℓ T
    have hlaw : (reqTableC P B Q).law i t p c ℓ T =
        ∑ x ∈ Finset.univ.filter (fun x : AH.ReqLab Q d =>
          (if (x.1 : ℕ) = 0 then [] else decodeC P p c (List.ofFn x.2)) = T),
          AH.reqLabLaw d B Q x := rfl
    have hint : AH.IsIntMul ((reqTableC P B Q).law i t p c ℓ T) (AH.reqDen B Q) := by
      rw [hlaw]
      exact AH.IsIntMul.sum _ _ _ fun x _ => AH.reqLabLaw_isIntMul d B Q x
    have h0 : 0 ≤ (reqTableC P B Q).law i t p c ℓ T := (reqTableC P B Q).law_nonneg i t p c ℓ T
    have h1 : (reqTableC P B Q).law i t p c ℓ T ≤ 1 := by
      rw [hlaw, ← AH.reqLabLaw_sum d B Q]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => AH.reqLabLaw_nonneg d B Q x
    obtain ⟨hn, hd⟩ := AH.bits_of_isIntMul (AH.reqDen_pos B Q) hint h0 h1
    exact ⟨hn.trans (AH.reqDen_le B Q), hd.trans (AH.reqDen_le B Q)⟩

private theorem reqTableC_A2 (P : DirectedProblem V d) (B Q : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hB : ((d : ℝ) + 2) ^ 2 * Real.exp a < B) :
    (reqTableC P B Q).A2 a (AH.reqJ P B Q a) ∧ RowColBounded (AH.reqJ P B Q a) (AH.Creq d B a) := by
  have hBnat : 2 * (d + 2) ≤ B := by
    have h1 : ((d : ℝ) + 2) ^ 2 ≤ ((d : ℝ) + 2) ^ 2 * Real.exp a :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp ha)
    have h2 : 2 * ((d : ℝ) + 2) ≤ ((d : ℝ) + 2) ^ 2 := by nlinarith
    have : ((2 * (d + 2) : ℕ) : ℝ) < B := by push_cast; linarith
    exact_mod_cast this.le
  refine ⟨?_, (AH.reqTable_A2 P B Q ha hB).2⟩
  unfold reqTableC
  rw [AH.LabeledTable.A2_iff]
  intro t p u ℓ v
  change ∑ _i : Fin 1, ∑ y : AH.ReqLab Q d, (AH.reqLabLaw d B Q y : ℝ) *
    Real.exp (a * ((if (y.1 : ℕ) = 0 then [] else decodeC P p u (List.ofFn y.2)) : List V).length) *
    (if v ∈ (if (y.1 : ℕ) = 0 then [] else decodeC P p u (List.ofFn y.2)) then 1 else 0) ≤ _
  rw [Fin.sum_univ_one]
  have hterm : ∀ y : AH.ReqLab Q d, (AH.reqLabLaw d B Q y : ℝ) *
      Real.exp (a * ((if (y.1 : ℕ) = 0 then [] else decodeC P p u (List.ofFn y.2)) : List V).length) *
      (if v ∈ (if (y.1 : ℕ) = 0 then [] else decodeC P p u (List.ofFn y.2)) then 1 else 0) ≤
      AH.reqBound P B a u v (y.1 : ℕ) := by
    intro y
    unfold AH.reqBound
    by_cases h0 : (y.1 : ℕ) = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, AH.reqLabLaw_eq hBnat Q y (by omega)]
      have hlen : ((decodeC P p u (List.ofFn y.2)).length : ℝ) ≤ ((y.1 : ℕ) : ℝ) + 1 := by
        have := decodeC_length_le P p u (List.ofFn y.2)
        rw [List.length_ofFn] at this
        exact_mod_cast this
      have hexp : Real.exp (a * (decodeC P p u (List.ofFn y.2)).length) ≤
          Real.exp (a * (((y.1 : ℕ) : ℝ) + 1)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlen ha)
      by_cases hv : v ∈ decodeC P p u (List.ofFn y.2)
      · have hb : v ∈ P.gsBall (y.1 : ℕ) u := by
          have := decodeC_mem_gsBall P p u (List.ofFn y.2) hv
          rwa [List.length_ofFn] at this
        rw [if_pos hv, if_pos hb]
        push_cast
        rw [mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      · rw [if_neg hv, mul_zero]
        split_ifs <;> positivity
  refine (Finset.sum_le_sum fun y _ => hterm y).trans (le_of_eq ?_)
  rw [AH.sum_reqLab (d := d) (AH.reqBound P B a u v)]
  rw [show Finset.range (Q + 1) = insert 0 (Finset.Icc 1 Q) by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  simp only [AH.reqBound, if_true, mul_zero, zero_add]
  unfold AH.reqJ
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [if_neg (by have := (Finset.mem_Icc.1 hq).1; omega)]
  rw [div_pow]
  field_simp

end ReqC

/-! ## `shiftTableC`, `readTableC`, `uadaTableC` resources -/

section Blocks

variable {V : Type} [DecidableEq V] {d : ℕ}

private theorem shiftTableC_k (P : DirectedProblem V d) (𝔗 : PublicTable V d) :
    (shiftTableC P 𝔗).k = nL d * 𝔗.k := rfl

private theorem shiftTableC_TupleLenLE (P : DirectedProblem V d) (𝔗 : PublicTable V d) {m : ℕ}
    (h : 𝔗.TupleLenLE m) : (shiftTableC P 𝔗).TupleLenLE m := by
  intro i τ p c ℓ T hT
  simp only [shiftTableC] at hT
  split at hT
  · exact h _ _ _ _ _ _ hT
  · simp only [Finset.mem_singleton] at hT
    simp [hT]

private theorem shiftTableC_SuppCardLE (P : DirectedProblem V d) (𝔗 : PublicTable V d) {N : ℕ}
    (h : 𝔗.SuppCardLE N) (hN : 1 ≤ N) : (shiftTableC P 𝔗).SuppCardLE N := by
  intro i τ p c ℓ
  simp only [shiftTableC]
  split
  · exact h _ _ _ _ _
  · simpa using hN

private theorem shiftTableC_LawBitsLE (P : DirectedProblem V d) (𝔗 : PublicTable V d) {B : ℕ}
    (h : 𝔗.LawBitsLE B) : (shiftTableC P 𝔗).LawBitsLE B := by
  intro i τ p c ℓ T
  simp only [shiftTableC]
  split
  · exact h _ _ _ _ _ _
  · have h1 : (1 : ℕ) ≤ 2 ^ B := Nat.one_le_two_pow
    split_ifs <;> simp [h1]

variable [Fintype V]

private theorem shiftTableC_A2 (P : DirectedProblem V d) (𝔗 : PublicTable V d) {a CJ : ℝ}
    {J : V → V → ℝ} (hJ : RowColBounded J CJ) (h : 𝔗.A2 a J) :
    ∃ J' : V → V → ℝ, RowColBounded J' (nL d * (d + 1) * CJ) ∧ (shiftTableC P 𝔗).A2 a J' := by
  have hL0 : (0 : ℝ) ≤ nL d := Nat.cast_nonneg _
  have hdJ := AH.dummyJ_rowColBounded P hJ
  refine ⟨fun c v => (nL d : ℝ) * AH.dummyJ P J c v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c v; exact mul_nonneg hL0 (hdJ.1 c v)
  · intro c
    rw [← Finset.mul_sum]
    calc (nL d : ℝ) * ∑ v, AH.dummyJ P J c v ≤ (nL d : ℝ) * (((d : ℝ) + 1) * CJ) :=
          mul_le_mul_of_nonneg_left (hdJ.2.1 c) hL0
      _ = (nL d : ℝ) * ((d : ℝ) + 1) * CJ := by ring
  · intro v
    rw [← Finset.mul_sum]
    calc (nL d : ℝ) * ∑ c, AH.dummyJ P J c v ≤ (nL d : ℝ) * (((d : ℝ) + 1) * CJ) :=
          mul_le_mul_of_nonneg_left (hdJ.2.2 v) hL0
      _ = (nL d : ℝ) * ((d : ℝ) + 1) * CJ := by ring
  · intro τ p c ℓ v
    simp only [shiftTableC]
    rcases hst : P.shiftTarget p c ℓ with _ | u
    · simp only
      have : ∀ i : Fin (nL d * 𝔗.k), ∑ T ∈ ({[]} : Finset (List V)),
          ((if T = [] then 1 else 0 : ℚ) : ℝ) * Real.exp (a * T.length) *
            (if v ∈ T then 1 else 0) = 0 := fun i => by simp
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const_zero]
      exact mul_nonneg hL0 (hdJ.1 c v)
    · simp only
      have hadj := P.shiftTarget_adj hst
      set F : Fin (nL d) × Fin 𝔗.k → ℝ := fun x => ∑ T ∈ 𝔗.supp x.2 (τ + 1) (some c) u
        (letterOfC d x.1), (𝔗.law x.2 (τ + 1) (some c) u (letterOfC d x.1) T : ℝ) *
          Real.exp (a * T.length) * (if v ∈ T then 1 else 0) with hF
      have hre : ∑ i : Fin (nL d * 𝔗.k), F (finProdFinEquiv.symm i) = ∑ x, F x :=
        Equiv.sum_comp finProdFinEquiv.symm F
      calc ∑ i : Fin (nL d * 𝔗.k), F (finProdFinEquiv.symm i)
          = ∑ l : Fin (nL d), ∑ j : Fin 𝔗.k, F (l, j) := by
            rw [hre, Fintype.sum_prod_type]
        _ ≤ ∑ _l : Fin (nL d), J u v := Finset.sum_le_sum fun l _ => by
            simpa [hF] using h (τ + 1) (some c) u (letterOfC d l) v
        _ = (nL d : ℝ) * J u v := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (nL d : ℝ) * AH.dummyJ P J c v := by
            refine mul_le_mul_of_nonneg_left ?_ hL0
            exact Finset.single_le_sum (fun u' _ => hJ.1 u' v)
              ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj)

private theorem readTableC_A2 (hd : 0 < d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) {B : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hκa : (κ : ℝ) * Real.exp a < 1) (hB : ((d : ℝ) + 2) ^ 2 * Real.exp a < B)
    (P : DirectedProblem V d) (H Q r₁ : ℕ) :
    (readTableC P H κ c B Q r₁).A2 a (AH.readJ P κ c B Q r₁ a) ∧
      RowColBounded (AH.readJ P κ c B Q r₁ a) (AH.CJread d κ c B r₁ a) := by
  obtain ⟨hrevA, hrevB⟩ := revTableC_A2 hd hκ hc P H hκa
  obtain ⟨hreqA, hreqB⟩ := reqTableC_A2 P B Q ha hB
  have hballA := ContactAsm.ballReadQ_A2 P r₁ ha (ContactAsm.ballL_sub_final P r₁)
  have hballB := PublicTable.ballReadJ_rowColBounded P r₁ a
  have h5 := PublicTable.A2_append _ _ (PublicTable.A2_append _ _ (PublicTable.A2_append _ _
    (PublicTable.A2_append _ _ (PublicTable.A2_append _ _ hrevA hreqA) hreqA) hreqA) hreqA) hballA
  have hbase : (readBaseC P H κ c B Q r₁).A2 a (AH.readBaseJ P κ c B Q r₁ a) :=
    AH.A2_mono' h5 fun u v => le_of_eq (by simp only [AH.readBaseJ]; ring)
  set Cb : ℝ := (c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 / (1 - κ * Real.exp a) ^ 2 +
    4 * AH.Creq d B a + Real.exp (a * ((d + 2) ^ r₁ : ℕ)) * ((d + 2) ^ r₁ : ℕ) with hCb
  have hbaseB : RowColBounded (AH.readBaseJ P κ c B Q r₁ a) Cb := by
    refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
    · unfold AH.readBaseJ
      have := hrevB.1 u v; have := hreqB.1 u v; have := hballB.1 u v
      positivity
    · unfold AH.readBaseJ
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have := hrevB.2.1 u; have := hreqB.2.1 u; have := hballB.2.1 u
      rw [hCb]; linarith
    · unfold AH.readBaseJ
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have := hrevB.2.2 v; have := hreqB.2.2 v; have := hballB.2.2 v
      rw [hCb]; linarith
  have hdum := AH.dummyTable_A2 P (readBaseC P H κ c B Q r₁) hbase hbaseB.1
  have hdumB := AH.dummyJ_rowColBounded P hbaseB
  refine ⟨PublicTable.A2_append _ _ hbase hdum, ?_⟩
  refine AH.RowColBounded_mono' (RowColBounded_add hbaseB hdumB) (le_of_eq ?_)
  rw [AH.CJread, hCb]
  ring

private theorem uadaTableC_res (P : DirectedProblem V d) (𝔄 : ℕ → PublicTable V d) (R : ℕ)
    {CA aA CJA : ℝ} {mA NA BA : ℕ} (hk : ∀ t, ((𝔄 t).k : ℝ) ≤ CA)
    (hm : ∀ t, (𝔄 t).TupleLenLE mA) (hN : ∀ t, (𝔄 t).SuppCardLE NA) (hN1 : 1 ≤ NA)
    (hB : ∀ t, (𝔄 t).LawBitsLE BA) (haA : 0 ≤ aA)
    (hJ : ∀ t, ∃ J : V → V → ℝ, RowColBounded J CJA ∧ (𝔄 t).A2 aA J) (t : ℕ) :
    ((uadaTableC P 𝔄 R t).k : ℝ) ≤ (2 + nL d) * CA + 3 ∧
      (uadaTableC P 𝔄 R t).TupleLenLE (max mA ((d + 2) ^ (R + 1))) ∧
      (uadaTableC P 𝔄 R t).SuppCardLE NA ∧ (uadaTableC P 𝔄 R t).LawBitsLE BA ∧
      ∃ J : V → V → ℝ, RowColBounded J (uadaCJ d R aA CJA) ∧ (uadaTableC P 𝔄 R t).A2 aA J := by
  set β := ContactAsm.ballReadQ P (R + 1) with hβ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hk t
    have h2 := hk (t + 1)
    have hL : (0 : ℝ) ≤ nL d := Nat.cast_nonneg _
    simp only [uadaTableC, PublicTable.append_k, shiftTableC_k, ContactAsm.N.ballReadQ_k,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left h2 hL]
  · have hβm : β.TupleLenLE (max mA ((d + 2) ^ (R + 1))) :=
      (ContactAsm.N.ballReadQ_TupleLenLE (@ContactAsm.ballL_sub_final d) P (R + 1)).mono
        (le_max_right _ _)
    have hAm : ∀ t, (𝔄 t).TupleLenLE (max mA ((d + 2) ^ (R + 1))) :=
      fun t => (hm t).mono (le_max_left _ _)
    have hsh := shiftTableC_TupleLenLE P (𝔄 (t + 1)) (hAm (t + 1))
    have h1 := AH.TupleLenLE_append_same (hAm t) hβm
    have h2 := AH.TupleLenLE_append_same
      (AH.TupleLenLE_append_same (AH.TupleLenLE_append_same (hAm (t + 1)) hsh) hβm) hβm
    exact AH.TupleLenLE_append_same h1 h2
  · have hβN : β.SuppCardLE NA := (ContactAsm.N.ballReadQ_SuppCardLE P (R + 1)).mono hN1
    have hsh := shiftTableC_SuppCardLE P (𝔄 (t + 1)) (hN (t + 1)) hN1
    have h1 := AH.SuppCardLE_append_same (hN t) hβN
    have h2 := AH.SuppCardLE_append_same
      (AH.SuppCardLE_append_same (AH.SuppCardLE_append_same (hN (t + 1)) hsh) hβN) hβN
    exact AH.SuppCardLE_append_same h1 h2
  · have hβB : β.LawBitsLE BA := (ContactAsm.N.ballReadQ_LawBitsLE P (R + 1)).mono (Nat.zero_le _)
    have hsh := shiftTableC_LawBitsLE P (𝔄 (t + 1)) (hB (t + 1))
    have h1 := AH.LawBitsLE_append_same (hB t) hβB
    have h2 := AH.LawBitsLE_append_same
      (AH.LawBitsLE_append_same (AH.LawBitsLE_append_same (hB (t + 1)) hsh) hβB) hβB
    exact AH.LawBitsLE_append_same h1 h2
  · obtain ⟨J₀, hJ₀, hA₀⟩ := hJ t
    obtain ⟨J₁, hJ₁, hA₁⟩ := hJ (t + 1)
    obtain ⟨J₂, hJ₂, hA₂⟩ := shiftTableC_A2 P (𝔄 (t + 1)) hJ₁ hA₁
    have hβJ := PublicTable.ballReadJ_rowColBounded P (R + 1) aA
    have hβA := ContactAsm.ballReadQ_A2 P (R + 1) haA (ContactAsm.ballL_sub_final P (R + 1))
    refine ⟨_, RowColBounded_add (RowColBounded_add hJ₀ hβJ)
      (RowColBounded_add (RowColBounded_add (RowColBounded_add hJ₁ hJ₂) hβJ) hβJ),
      PublicTable.A2_append _ _ (PublicTable.A2_append _ _ hA₀ hβA)
        (PublicTable.A2_append _ _ (PublicTable.A2_append _ _ (PublicTable.A2_append _ _ hA₁ hA₂) hβA)
          hβA)⟩

end Blocks

/-! ## Node `tableRes_tabQ` -/

theorem tableRes_tabQ_proof {d : ℕ} (tp : TabParams) (a : ℝ) (hP : ParamOK d tp a) :
    ∃ C CJ : ℝ, 0 ≤ CJ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (Dp : V → ℚ) (q : ℚ), 0 < q → q < 1 / 2 → ∀ t : ℕ,
        TableRes C a CJ (Fintype.card V) (q : ℝ) (tabQT tp V P Dp (Fintype.card V) q t) := by
  obtain ⟨hκ, hc, ha, hκa, hB⟩ := hP
  have hd0 : 0 < d := by
    by_contra h0
    have hd : d = 0 := by omega
    subst hd
    have hpos : (0 : ℚ) < tp.c * ((0 : ℚ) + 1) * tp.κ := by
      have := hc.1; have := hκ.1; positivity
    have hle := hc.2
    simp only [Nat.cast_zero, zero_mul] at hle
    linarith only [hpos, hle]
  obtain ⟨B₀, hB₀⟩ := revTableC_res d tp.κ tp.c
  set K₀ : ℝ := ((5 * tp.X + tp.Cv : ℕ) : ℝ) with hK₀
  set MH : ℝ := (tp.CH : ℝ) * K₀ + 1 with hMH
  set MQ : ℝ := (tp.CQ : ℝ) * K₀ + 1 with hMQ
  have hMH0 : 0 ≤ MH := by positivity
  have hMQ0 : 0 ≤ MQ := by positivity
  have hlog : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith only [this])
  set Ck : ℝ := (2 + (nL d : ℝ)) * 12 + 3 with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  have er1 : (0 : ℝ) ≤ (((d + 2) ^ tp.r₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have eR1 : (0 : ℝ) ≤ (((d + 2) ^ (tp.R + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have eHlog : 0 ≤ MH * Real.log ((d : ℝ) + 2) := mul_nonneg hMH0 hlog
  have eQlog : 0 ≤ MQ * Real.log ((d : ℝ) + 2) := mul_nonneg hMQ0 hlog
  have eHB : 0 ≤ (B₀ : ℝ) * MH := mul_nonneg (Nat.cast_nonneg _) hMH0
  have eQB : 0 ≤ MQ * ((Nat.log2 tp.B : ℝ) + 1) := by positivity
  set C : ℝ := Ck + MH + MQ + (((d + 2) ^ tp.r₁ : ℕ) : ℝ) + (((d + 2) ^ (tp.R + 1) : ℕ) : ℝ) +
    MH * Real.log ((d : ℝ) + 2) + MQ * Real.log ((d : ℝ) + 2) +
    (B₀ : ℝ) * MH + MQ * ((Nat.log2 tp.B : ℝ) + 1) with hCdef
  have hC0 : 0 ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCCk : Ck ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCMH : MH ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCMQ : MQ ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCr1 : (((d + 2) ^ tp.r₁ : ℕ) : ℝ) ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCR1 : (((d + 2) ^ (tp.R + 1) : ℕ) : ℝ) ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCHlog : MH * Real.log ((d : ℝ) + 2) ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCQlog : MQ * Real.log ((d : ℝ) + 2) ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCHB : (B₀ : ℝ) * MH ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  have hCQB : MQ * ((Nat.log2 tp.B : ℝ) + 1) ≤ C := by
    linarith only [hCdef, hCk0, hMH0, hMQ0, er1, eR1, eHlog, eQlog, eHB, eQB]
  set CJA : ℝ := AH.CJread d tp.κ tp.c tp.B tp.r₁ a with hCJAdef
  have hBpos : (0 : ℝ) < tp.B := lt_of_le_of_lt (by positivity) hB
  have hCJA0 : 0 ≤ CJA := by
    rw [hCJAdef]
    unfold AH.CJread AH.Creq
    have hc0 : (0 : ℝ) ≤ tp.c := by exact_mod_cast hc.1.le
    have hx : ((d : ℝ) + 2) ^ 2 * Real.exp a / tp.B < 1 := (div_lt_one hBpos).2 hB
    have hx0 : 0 ≤ ((d : ℝ) + 2) ^ 2 * Real.exp a / tp.B := by positivity
    have t1 : 0 ≤ (tp.c : ℝ) * Real.exp a * (((d : ℝ) + 1) / d) ^ 2 /
        (1 - tp.κ * Real.exp a) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hc0 (Real.exp_pos a).le) (sq_nonneg _)) (sq_nonneg _)
    have t2 : 0 ≤ Real.exp a * ((((d : ℝ) + 2) ^ 2 * Real.exp a / tp.B) /
        (1 - ((d : ℝ) + 2) ^ 2 * Real.exp a / tp.B)) :=
      mul_nonneg (Real.exp_pos a).le (div_nonneg hx0 (by linarith only [hx]))
    have t3 : 0 ≤ Real.exp (a * ((d + 2) ^ tp.r₁ : ℕ)) * ((d + 2) ^ tp.r₁ : ℕ) :=
      mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
    exact mul_nonneg (by positivity)
      (add_nonneg (add_nonneg t1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) t2)) t3)
  set CJ : ℝ := uadaCJ d tp.R a CJA with hCJdef
  have hCJ0 : 0 ≤ CJ := by
    rw [hCJdef]
    unfold uadaCJ uadaBβ
    have : (0 : ℝ) ≤ nL d := Nat.cast_nonneg _
    positivity
  refine ⟨C, CJ, hCJ0, fun V _ _ P Dp q hq hq2 t => ?_⟩
  set n : ℕ := Fintype.card V
  set L : ℝ := scaleL n (q : ℝ)
  set k : ℕ := kOf tp n q
  set H : ℕ := tp.CH * k
  set Q : ℕ := tp.CQ * k
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq2' : (q : ℝ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq2
  have hL1 : 1 ≤ L := AH.one_le_scaleL hq' hq2'
  have hL0 : 0 ≤ L := by linarith only [hL1]
  have hkL : (k : ℝ) ≤ K₀ * L := kOf_le_proof tp n hq hq2
  have hHL : (H : ℝ) + 1 ≤ MH * L := by
    have h1 : (tp.CH : ℝ) * (k : ℝ) ≤ (tp.CH : ℝ) * (K₀ * L) :=
      mul_le_mul_of_nonneg_left hkL (Nat.cast_nonneg _)
    have h2 : (H : ℝ) = (tp.CH : ℝ) * (k : ℝ) := by simp [H]
    rw [h2, hMH]
    linarith only [h1, hL1]
  have hQL : (Q : ℝ) + 1 ≤ MQ * L := by
    have h1 : (tp.CQ : ℝ) * (k : ℝ) ≤ (tp.CQ : ℝ) * (K₀ * L) :=
      mul_le_mul_of_nonneg_left hkL (Nat.cast_nonneg _)
    have h2 : (Q : ℝ) = (tp.CQ : ℝ) * (k : ℝ) := by simp [Q]
    rw [h2, hMQ]
    linarith only [h1, hL1]
  have hCL : C ≤ C * L := le_mul_of_one_le_right hC0 hL1
  have hCL0 : 0 ≤ C * L := mul_nonneg hC0 hL0
  have hexpCL : C * L ≤ Real.exp (C * L) := by linarith only [Real.add_one_le_exp (C * L)]
  have hTle : ∀ m : ℕ, (m : ℝ) ≤ C * L → m ≤ ⌊C * L⌋₊ := fun m h => Nat.le_floor h
  have hSle : ∀ m : ℕ, (m : ℝ) ≤ Real.exp (C * L) → m ≤ ⌊gaugeExp C n (q : ℝ)⌋₊ :=
    fun m h => Nat.le_floor (by unfold gaugeExp; exact h)
  have hpowexp : ∀ m : ℕ, (m : ℝ) * Real.log ((d : ℝ) + 2) ≤ C * L →
      (((d + 2) ^ m : ℕ) : ℝ) ≤ Real.exp (C * L) := by
    intro m hm
    have e : (((d + 2) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log ((d : ℝ) + 2)) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
      push_cast; ring
    rw [e, Real.exp_le_exp]
    exact hm
  have hS1 : 1 ≤ ⌊gaugeExp C n (q : ℝ)⌋₊ := hSle 1 (by simpa using Real.one_le_exp hCL0)
  obtain ⟨-, hrevT, hrevS, hrevB⟩ := hB₀ P H
  obtain ⟨-, hreqT, hreqS, hreqB⟩ := reqTableC_res P tp.B Q
  have hballT := ContactAsm.N.ballReadQ_TupleLenLE (@ContactAsm.ballL_sub_final d) P tp.r₁
  have hballS := ContactAsm.N.ballReadQ_SuppCardLE P tp.r₁
  have hballB := ContactAsm.N.ballReadQ_LawBitsLE P tp.r₁
  -- tuple lengths of `readBaseC`
  have T1 : (revTableC P H tp.κ tp.c).TupleLenLE ⌊C * L⌋₊ :=
    AH.TupleLenLE_mono' hrevT (hTle _ (by
      push_cast; exact hHL.trans (mul_le_mul_of_nonneg_right hCMH hL0)))
  have T2 : (reqTableC P tp.B Q).TupleLenLE ⌊C * L⌋₊ :=
    AH.TupleLenLE_mono' hreqT (hTle _ (by
      push_cast; exact hQL.trans (mul_le_mul_of_nonneg_right hCMQ hL0)))
  have T3 : (ContactAsm.ballReadQ P tp.r₁).TupleLenLE ⌊C * L⌋₊ :=
    AH.TupleLenLE_mono' hballT (hTle _ (hCr1.trans hCL))
  have Tb : (readBaseC P H tp.κ tp.c tp.B Q tp.r₁).TupleLenLE ⌊C * L⌋₊ :=
    AH.TupleLenLE_append_same (AH.TupleLenLE_append_same (AH.TupleLenLE_append_same
      (AH.TupleLenLE_append_same (AH.TupleLenLE_append_same T1 T2) T2) T2) T2) T3
  -- support sizes of `readBaseC`
  have S1 : (revTableC P H tp.κ tp.c).SuppCardLE ⌊gaugeExp C n (q : ℝ)⌋₊ := by
    refine AH.SuppCardLE_mono' hrevS (hSle _ (hpowexp _ ?_))
    push_cast
    calc ((H : ℝ) + 1) * Real.log ((d : ℝ) + 2)
        ≤ MH * L * Real.log ((d : ℝ) + 2) := mul_le_mul_of_nonneg_right hHL hlog
      _ = MH * Real.log ((d : ℝ) + 2) * L := by ring
      _ ≤ C * L := mul_le_mul_of_nonneg_right hCHlog hL0
  have S2 : (reqTableC P tp.B Q).SuppCardLE ⌊gaugeExp C n (q : ℝ)⌋₊ := by
    refine AH.SuppCardLE_mono' hreqS (hSle _ (hpowexp _ ?_))
    push_cast
    calc ((Q : ℝ) + 1) * Real.log ((d : ℝ) + 2)
        ≤ MQ * L * Real.log ((d : ℝ) + 2) := mul_le_mul_of_nonneg_right hQL hlog
      _ = MQ * Real.log ((d : ℝ) + 2) * L := by ring
      _ ≤ C * L := mul_le_mul_of_nonneg_right hCQlog hL0
  have S3 : (ContactAsm.ballReadQ P tp.r₁).SuppCardLE ⌊gaugeExp C n (q : ℝ)⌋₊ :=
    AH.SuppCardLE_mono' hballS hS1
  have Sb : (readBaseC P H tp.κ tp.c tp.B Q tp.r₁).SuppCardLE ⌊gaugeExp C n (q : ℝ)⌋₊ :=
    AH.SuppCardLE_append_same (AH.SuppCardLE_append_same (AH.SuppCardLE_append_same
      (AH.SuppCardLE_append_same (AH.SuppCardLE_append_same S1 S2) S2) S2) S2) S3
  -- law bits of `readBaseC`
  have B1 : (revTableC P H tp.κ tp.c).LawBitsLE ⌊gaugeExp C n (q : ℝ)⌋₊ := by
    refine AH.LawBitsLE_mono' hrevB (hSle _ ?_)
    push_cast
    calc (B₀ : ℝ) * ((H : ℝ) + 1) ≤ (B₀ : ℝ) * (MH * L) :=
          mul_le_mul_of_nonneg_left hHL (Nat.cast_nonneg _)
      _ = (B₀ : ℝ) * MH * L := by ring
      _ ≤ C * L := mul_le_mul_of_nonneg_right hCHB hL0
      _ ≤ Real.exp (C * L) := hexpCL
  have B2 : (reqTableC P tp.B Q).LawBitsLE ⌊gaugeExp C n (q : ℝ)⌋₊ := by
    refine AH.LawBitsLE_mono' hreqB (hSle _ ?_)
    push_cast
    have hl : (0 : ℝ) ≤ (Nat.log2 tp.B : ℝ) + 1 := by positivity
    calc ((Q : ℝ) + 1) * ((Nat.log2 tp.B : ℝ) + 1)
        ≤ (MQ * L) * ((Nat.log2 tp.B : ℝ) + 1) := mul_le_mul_of_nonneg_right hQL hl
      _ = MQ * ((Nat.log2 tp.B : ℝ) + 1) * L := by ring
      _ ≤ C * L := mul_le_mul_of_nonneg_right hCQB hL0
      _ ≤ Real.exp (C * L) := hexpCL
  have B3 : (ContactAsm.ballReadQ P tp.r₁).LawBitsLE ⌊gaugeExp C n (q : ℝ)⌋₊ :=
    AH.LawBitsLE_mono' hballB (Nat.zero_le _)
  have Bb : (readBaseC P H tp.κ tp.c tp.B Q tp.r₁).LawBitsLE ⌊gaugeExp C n (q : ℝ)⌋₊ :=
    AH.LawBitsLE_append_same (AH.LawBitsLE_append_same (AH.LawBitsLE_append_same
      (AH.LawBitsLE_append_same (AH.LawBitsLE_append_same B1 B2) B2) B2) B2) B3
  -- dummy block + `readTableC`
  obtain ⟨-, Td, Sd, Bd⟩ := AH.dummyTable_res P (readBaseC P H tp.κ tp.c tp.B Q tp.r₁) Tb Sb Bb
  rw [max_eq_left hS1] at Sd
  have hreadT : (readTableC P H tp.κ tp.c tp.B Q tp.r₁).TupleLenLE ⌊C * L⌋₊ :=
    AH.TupleLenLE_append_same Tb Td
  have hreadS : (readTableC P H tp.κ tp.c tp.B Q tp.r₁).SuppCardLE ⌊gaugeExp C n (q : ℝ)⌋₊ :=
    AH.SuppCardLE_append_same Sb Sd
  have hreadB : (readTableC P H tp.κ tp.c tp.B Q tp.r₁).LawBitsLE ⌊gaugeExp C n (q : ℝ)⌋₊ :=
    AH.LawBitsLE_append_same Bb Bd
  have hreadA2 := readTableC_A2 hd0 hκ hc ha.le hκa hB P H Q tp.r₁
  -- `uadaTableC`
  have huada := uadaTableC_res P (fun _ => readTableC P H tp.κ tp.c tp.B Q tp.r₁) tp.R
    (CA := 12) (aA := a) (CJA := CJA) (mA := ⌊C * L⌋₊)
    (NA := ⌊gaugeExp C n (q : ℝ)⌋₊) (BA := ⌊gaugeExp C n (q : ℝ)⌋₊)
    (fun _ => by show ((12 : ℕ) : ℝ) ≤ 12; norm_num)
    (fun _ => hreadT) (fun _ => hreadS) hS1 (fun _ => hreadB) ha.le
    (fun _ => ⟨AH.readJ P tp.κ tp.c tp.B Q tp.r₁ a, hreadA2.2, hreadA2.1⟩) t
  obtain ⟨huk, hum, huS, huB, huJ⟩ := huada
  have hRmax : max ⌊C * L⌋₊ ((d + 2) ^ (tp.R + 1)) = ⌊C * L⌋₊ :=
    max_eq_left (hTle _ (hCR1.trans hCL))
  rw [hRmax] at hum
  change TableRes C a CJ n (q : ℝ)
    (uadaTableC P (fun _ => readTableC P H tp.κ tp.c tp.B Q tp.r₁) tp.R t)
  exact ⟨huk.trans hCCk, hum, huS, huB, huJ⟩

end CritFPTAS.MSATab
