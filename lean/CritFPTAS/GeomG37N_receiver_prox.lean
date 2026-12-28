import CritFPTAS.GeomG37Defs

/-!
# F7a node `receiver_prox` (`COMP-OWNERS.md` row C11; `geometry.md:44`)

Proves `CritFPTAS.GeomG37.N.receiver_prox_proof : ReceiverProxStmt d` (sorry-free), matching
`GeomG37Nodes.lean:39` verbatim. Never imports `GeomG37Nodes`.

For every arriving pivot `i ≤ N` and every good receiver `j ≤ N` (`j ∉ badT(6a)`), splitting an
arriving arm `A` of length `r` at `r - a` gives a prefix `P ∈ SCLevels.arms G v i (r - a)` ending
at `u` and a suffix `E = A.drop (r - a)` of `a` edges from `u` to `w₁` inside `ballLv (v j) (6a)`.
Hence `j` lies among at most `12a + 1` good receivers within `3a` of `u`, `w₁` lies in the
`D0`-ball around `w₂ y` (`≤ 3 d^{D0}` choices), and by `GeomG2.list_eq_of_acyclic_induce` the
suffix `E` (hence `A`) is uniquely determined by `(P, j, w₁)`. Summing via `HExt`, `HPiv`, and
`card_arms_mul_le` yields the `(1 + a) d^{-a}` good-receiver row bound.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37
open CritFPTAS.SC.Phi.Filter (FGeom)

private lemma take_mem_arms {V : Type} [Fintype V] [DecidableEq V]
    (X : FGeom V) [DecidableRel X.G.Adj] {i r a : ℕ} {A : List V}
    (har : a ≤ r) (hA : SC.Hrel.IsArm X i A) (hlen : A.length = r + 1) :
    A.take (r - a + 1) ∈ SCLevels.arms X.G X.v i (r - a) := by
  rw [SCLevels.mem_arms]
  have hlenP : (A.take (r - a + 1)).length = r - a + 1 := by
    rw [List.length_take]; omega
  refine ⟨⟨?_, hA.2.1.take, hA.2.2.1.take _, ?_⟩, hlenP⟩
  · cases hA_eq : A with
    | nil => simp [hA_eq] at hlen
    | cons x xs =>
      have hhead := hA.1
      rw [hA_eq] at hhead
      simpa using hhead
  · intro hi
    by_cases h1 : 1 < r - a + 1
    · rw [List.getElem?_take_of_lt h1]
      exact hA.2.2.2 hi
    · have hge : (A.take (r - a + 1)).length ≤ 1 := by omega
      rw [List.getElem?_eq_none hge]
      simp

private lemma drop_head_eq_take_last {V : Type} {A : List V} {r a : ℕ}
    (har : a ≤ r) (hlen : A.length = r + 1) :
    (A.drop (r - a)).head? = (A.take (r - a + 1)).getLast? := by
  have hlt : r - a < A.length := by omega
  have hne : A.take (r - a + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take] at this
    simp only [List.length_nil] at this
    omega
  rw [List.head?_drop, List.getLast?_eq_getElem?]
  have hlenP : (A.take (r - a + 1)).length = r - a + 1 := by
    rw [List.length_take]; omega
  rw [hlenP, Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega)]

private lemma drop_getLast_eq {V : Type} {A : List V} {r a : ℕ}
    (har : a ≤ r) (hlen : A.length = r + 1) :
    (A.drop (r - a)).getLast? = A.getLast? := by
  have hne : A.drop (r - a) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_drop] at this
    simp only [List.length_nil] at this
    omega
  conv_rhs => rw [← List.take_append_drop (r - a) A]
  rw [List.getLast?_append_of_ne_nil _ hne]

/-- **Node `receiver_prox`** (`GeomG37Nodes.lean:39`, verbatim type). -/
theorem receiver_prox_proof {d : ℕ} (hd : 2 ≤ d) : ReceiverProxStmt d := by
  classical
  intro V _ _ X _ hdeg hbb Λ₁ Λ₂ _ _ _ _ r a s D0 Csup Cext Cpiv hCsup hCext hCpiv har hsa haD
    ipos₁ arm₁ μ₁ j₂ w₂ μ₂ Aker hμ₁ hμ₂ hA0 hAsup harm₁ hext₁ hpiv₂ hw₂ hsupp i hiN
  have ha1 : 1 ≤ a := by omega
  have h6a1 : 1 ≤ 6 * a := by omega
  set S₁ := univ.filter (fun x : Λ₁ => ipos₁ x = i) with hS₁
  set S₂ := univ.filter (fun y : Λ₂ =>
    j₂ y ≤ X.N ∧ j₂ y ∉ GeomG2.badT X.G X.v X.N (6 * a)) with hS₂
  set prefA : Λ₁ → List V := fun x => (arm₁ x).take (r - a + 1) with hprefA
  set lastV : List V → V := fun P => P.getLastD (X.v i) with hlastV
  set Ggood : V → Finset ℕ := fun u =>
    (range (X.N + 1)).filter (fun j =>
      j ∉ GeomG2.badT X.G X.v X.N (6 * a) ∧ X.G.edist u (X.v j) ≤ ((3 * a : ℕ) : ℕ∞)) with hGgood
  have hmapsP : ∀ x ∈ S₁, prefA x ∈ SCLevels.arms X.G X.v i (r - a) := by
    intro x hx
    have hi : ipos₁ x = i := (mem_filter.1 hx).2
    have hA := (harm₁ x).1
    rw [hi] at hA
    exact take_mem_arms X har hA (harm₁ x).2
  -- Suffix inclusion in `ballLv (v j) (6a)` and proximity of `lastV P` to `v j`.
  have hdrop_in_ball : ∀ (x : Λ₁) (j : ℕ) (w₁ : V),
      (arm₁ x).getLast? = some w₁ → X.G.edist (X.v j) w₁ ≤ ((s + D0 : ℕ) : ℕ∞) →
      ∀ t ∈ (arm₁ x).drop (r - a), t ∈ SC.Phi.Geo3.ballLv X.G (X.v j) (6 * a) ∧
        X.G.edist (X.v j) t ≤ ((3 * a : ℕ) : ℕ∞) := by
    intro x j w₁ hw₁ hdw t ht
    have hchainE : ((arm₁ x).drop (r - a)).IsChain X.G.Adj := (harm₁ x).1.2.2.1.drop _
    have hlastE : ((arm₁ x).drop (r - a)).getLast? = some w₁ := by
      rw [drop_getLast_eq har (harm₁ x).2, hw₁]
    have hdt : X.G.edist t w₁ ≤ (a : ℕ∞) := by
      have h1 := edist_mem_last_le_of_isChain hchainE hlastE ht
      have hlen : ((arm₁ x).drop (r - a)).length - 1 = a := by
        rw [List.length_drop, (harm₁ x).2]; omega
      rwa [hlen] at h1
    have htri : X.G.edist (X.v j) t ≤ X.G.edist (X.v j) w₁ + X.G.edist w₁ t :=
      SimpleGraph.edist_triangle
    rw [SimpleGraph.edist_comm (u := w₁) (v := t)] at htri
    have h3 : X.G.edist (X.v j) t ≤ ((3 * a : ℕ) : ℕ∞) := by
      calc X.G.edist (X.v j) t ≤ ((s + D0 : ℕ) : ℕ∞) + (a : ℕ∞) :=
            htri.trans (add_le_add hdw hdt)
        _ = ((s + D0 + a : ℕ) : ℕ∞) := by norm_cast
        _ ≤ ((3 * a : ℕ) : ℕ∞) := by exact_mod_cast (by omega : s + D0 + a ≤ 3 * a)
    refine ⟨?_, h3⟩
    exact h3.trans (by exact_mod_cast (by omega : 3 * a ≤ 6 * a))
  -- Uniqueness of `arm₁ x` given `(P, j, w₁)` when `j ∉ badT(6a)` and `edist (v j) w₁ ≤ s + D0`.
  have huniq_fiber : ∀ (P : List V), P ∈ SCLevels.arms X.G X.v i (r - a) →
      ∀ (j : ℕ), j ≤ X.N → j ∉ GeomG2.badT X.G X.v X.N (6 * a) →
      ∀ (w₁ : V), X.G.edist (X.v j) w₁ ≤ ((s + D0 : ℕ) : ℕ∞) →
      ∑ x ∈ S₁.filter (fun x => prefA x = P ∧ (arm₁ x).getLast? = some w₁), μ₁ x ≤
        Cext * ((d : ℝ)⁻¹) ^ r := by
    intro P hP j hjN hjgood w₁ hdw
    set F := S₁.filter (fun x => prefA x = P ∧ (arm₁ x).getLast? = some w₁) with hF
    by_cases hemp : F.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hemp
      have hacyc : (X.G.induce (SC.Phi.Geo3.ballLv X.G (X.v j) (6 * a))).IsAcyclic := by
        have hnot := not_capTestP_of_good X.G X.v hjN h6a1 hjgood
        by_contra hnc
        exact hnot (Or.inl hnc)
      have hPne : P ≠ [] := by
        intro h; have := ((SCLevels.mem_arms X.G).1 hP).2; rw [h] at this; simp at this
      have hPlast : P.getLast? = some (lastV P) := by
        dsimp only [lastV]
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPne]
        rfl
      have hsub : F ⊆ univ.filter (fun x => arm₁ x = arm₁ x₀) := by
        intro x hx
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have hxP : prefA x = P := (mem_filter.1 hx).2.1
        have hx0P : prefA x₀ = P := (mem_filter.1 hx₀).2.1
        have hxw : (arm₁ x).getLast? = some w₁ := (mem_filter.1 hx).2.2
        have hx0w : (arm₁ x₀).getLast? = some w₁ := (mem_filter.1 hx₀).2.2
        have hEeq : (arm₁ x).drop (r - a) = (arm₁ x₀).drop (r - a) := by
          apply GeomG2.list_eq_of_acyclic_induce hacyc
            (harm₁ x).1.2.1.drop ((harm₁ x).1.2.2.1.drop _)
            (by rw [drop_head_eq_take_last har (harm₁ x).2]; exact (congrArg List.getLast? hxP).trans hPlast)
            (by rw [drop_getLast_eq har (harm₁ x).2, hxw])
            (harm₁ x₀).1.2.1.drop ((harm₁ x₀).1.2.2.1.drop _)
            (by rw [drop_head_eq_take_last har (harm₁ x₀).2]; exact (congrArg List.getLast? hx0P).trans hPlast)
            (by rw [drop_getLast_eq har (harm₁ x₀).2, hx0w])
            (fun t ht => (hdrop_in_ball x j w₁ hxw hdw t ht).1)
            (fun t ht => (hdrop_in_ball x₀ j w₁ hx0w hdw t ht).1)
        have hTeq : (arm₁ x).take (r - a) = (arm₁ x₀).take (r - a) := by
          have h1 : (arm₁ x).take (r - a) = P.take (r - a) := by
            rw [← hxP, hprefA, List.take_take, min_eq_left (Nat.le_succ _)]
          have h2 : (arm₁ x₀).take (r - a) = P.take (r - a) := by
            rw [← hx0P, hprefA, List.take_take, min_eq_left (Nat.le_succ _)]
          rw [h1, h2]
        rw [← List.take_append_drop (r - a) (arm₁ x), ← List.take_append_drop (r - a) (arm₁ x₀),
          hTeq, hEeq]
      exact (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hμ₁ x).trans
        (fiber_mass_le_of_hext hCext r hμ₁ (fun x => (harm₁ x).2) hext₁ (arm₁ x₀))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hemp, sum_empty]
      positivity
  -- Per-prefix bound: for fixed `P ∈ arms i (r - a)`, sum over `x` with `prefA x = P` and `y ∈ S₂`.
  have hperP : ∀ P ∈ SCLevels.arms X.G X.v i (r - a),
      ∑ x ∈ S₁.filter (fun x => prefA x = P), ∑ y ∈ S₂, μ₁ x * μ₂ y * Aker x y ≤
        Csup * Cext * Cpiv * (12 * (a : ℝ) + 1) * (3 * (d : ℝ) ^ D0) * ((d : ℝ)⁻¹) ^ r := by
    intro P hP
    have hPne : P ≠ [] := by
      intro h; have := ((SCLevels.mem_arms X.G).1 hP).2; rw [h] at this; simp at this
    have hPlast : P.getLast? = some (lastV P) := by
      dsimp only [lastV]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPne]
      rfl
    rw [Finset.sum_comm]
    -- Restrict `y ∈ S₂` to those with `j₂ y ∈ Ggood (lastV P)`.
    have hS2_sub : ∑ y ∈ S₂, ∑ x ∈ S₁.filter (fun x => prefA x = P), μ₁ x * μ₂ y * Aker x y =
        ∑ y ∈ S₂.filter (fun y => j₂ y ∈ Ggood (lastV P)),
          ∑ x ∈ S₁.filter (fun x => prefA x = P), μ₁ x * μ₂ y * Aker x y := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun y hyS2 hynot => ?_
      refine sum_eq_zero fun x hx => ?_
      by_cases hA : Aker x y = 0
      · rw [hA, mul_zero]
      · exfalso
        apply hynot
        rw [mem_filter]
        refine ⟨hyS2, ?_⟩
        obtain ⟨hjN, w₁, hxw₁, hdw₁⟩ := hsupp x y hA
        have hdw₂ : X.G.edist (X.v (j₂ y)) (w₂ y) ≤ (s : ℕ∞) := hw₂ y hjN
        have hdw : X.G.edist (X.v (j₂ y)) w₁ ≤ ((s + D0 : ℕ) : ℕ∞) := by
          have htri := SimpleGraph.edist_triangle (G := X.G) (u := X.v (j₂ y)) (v := w₂ y) (w := w₁)
          rw [SimpleGraph.edist_comm (u := w₂ y) (v := w₁)] at htri
          have hadd : ((s + D0 : ℕ) : ℕ∞) = (s : ℕ∞) + (D0 : ℕ∞) := by norm_cast
          rw [hadd]
          exact htri.trans (add_le_add hdw₂ hdw₁)
        have hheadE : ((arm₁ x).drop (r - a)).head? = some (lastV P) := by
          rw [drop_head_eq_take_last har (harm₁ x).2]
          exact (congrArg List.getLast? (mem_filter.1 hx).2).trans hPlast
        have hu_mem : lastV P ∈ (arm₁ x).drop (r - a) := List.mem_of_head? hheadE
        have hdu := (hdrop_in_ball x (j₂ y) w₁ hxw₁ hdw (lastV P) hu_mem).2
        rw [SimpleGraph.edist_comm] at hdu
        rw [hGgood, mem_filter, mem_range]
        exact ⟨Nat.lt_succ_of_le hjN, (mem_filter.1 hyS2).2.2, hdu⟩
    rw [hS2_sub]
    -- Group `y` by `j ∈ Ggood (lastV P)`.
    rw [← Finset.sum_fiberwise_of_maps_to (g := j₂) (t := Ggood (lastV P))
      (fun y hy => (mem_filter.1 hy).2)]
    -- Bound each `(j, y)` inner `x`-sum.
    have hperY : ∀ j ∈ Ggood (lastV P),
        ∀ y ∈ (S₂.filter (fun y => j₂ y ∈ Ggood (lastV P))).filter (fun y => j₂ y = j),
          ∑ x ∈ S₁.filter (fun x => prefA x = P), μ₁ x * μ₂ y * Aker x y ≤
            μ₂ y * (Csup * (3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r)) := by
      intro j hjG y hy
      have hjN : j ≤ X.N := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hjG).1)
      have hjgood : j ∉ GeomG2.badT X.G X.v X.N (6 * a) := (mem_filter.1 hjG).2.1
      have hjy : j₂ y = j := (mem_filter.1 hy).2
      set Bw := univ.filter (fun w : V => X.G.edist w (w₂ y) ≤ (D0 : ℕ∞)) with hBw
      have hBcard : (Bw.card : ℝ) ≤ 3 * (d : ℝ) ^ D0 := by
        exact_mod_cast GeomG2.card_ball_le X.G hd hdeg (w₂ y) D0
      have hstep : ∑ x ∈ S₁.filter (fun x => prefA x = P), μ₁ x * μ₂ y * Aker x y ≤
          μ₂ y * Csup * ∑ w₁ ∈ Bw,
            ∑ x ∈ S₁.filter (fun x => prefA x = P ∧ (arm₁ x).getLast? = some w₁), μ₁ x := by
        have hrew : ∑ x ∈ S₁.filter (fun x => prefA x = P), μ₁ x * μ₂ y * Aker x y =
            μ₂ y * ∑ x ∈ S₁.filter (fun x => prefA x = P), μ₁ x * Aker x y := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun x _ => by ring
        rw [hrew, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hμ₂ y)
        set Fx := (S₁.filter (fun x => prefA x = P)).filter
          (fun x => (arm₁ x).getLastD (X.v i) ∈ Bw) with hFx
        have hpt : ∑ x ∈ S₁.filter (fun x => prefA x = P), μ₁ x * Aker x y ≤
            Csup * ∑ x ∈ Fx, μ₁ x := by
          conv_rhs => rw [Finset.mul_sum, hFx, Finset.sum_filter]
          refine sum_le_sum fun x _ => ?_
          by_cases hA : Aker x y = 0
          · rw [hA, mul_zero]; split_ifs <;> [exact mul_nonneg hCsup (hμ₁ x); exact le_rfl]
          · obtain ⟨-, w₁, hxw₁, hdw₁⟩ := hsupp x y hA
            have hlastD : (arm₁ x).getLastD (X.v i) = w₁ := by
              rw [List.getLastD_eq_getLast?, hxw₁]; rfl
            have hmem : (arm₁ x).getLastD (X.v i) ∈ Bw := by
              rw [hlastD, hBw, mem_filter]; exact ⟨mem_univ _, hdw₁⟩
            rw [if_pos hmem, mul_comm Csup]
            exact mul_le_mul_of_nonneg_left (hAsup x y) (hμ₁ x)
        refine hpt.trans (mul_le_mul_of_nonneg_left ?_ hCsup)
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => (arm₁ x).getLastD (X.v i)) (t := Bw)
          (fun x hx => (mem_filter.1 hx).2)]
        refine sum_le_sum fun w₁ _ => sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hμ₁ x
        rw [mem_filter] at hx ⊢
        have hx1 := mem_filter.1 hx.1
        have hx2 := mem_filter.1 hx1.1
        have hne : arm₁ x ≠ [] := by
          intro h; have := (harm₁ x).2; rw [h] at this; simp at this
        have hlastEq : (arm₁ x).getLast? = some w₁ := by
          rw [List.getLast?_eq_some_getLast hne]
          have hD := hx.2
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] at hD
          simpa using hD
        exact ⟨hx2.1, hx2.2, hlastEq⟩
      refine hstep.trans ?_
      have hsumw : ∑ w₁ ∈ Bw,
          ∑ x ∈ S₁.filter (fun x => prefA x = P ∧ (arm₁ x).getLast? = some w₁), μ₁ x ≤
          (3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r) := by
        calc _ ≤ ∑ _w₁ ∈ Bw, Cext * ((d : ℝ)⁻¹) ^ r := by
              refine sum_le_sum fun w₁ hw₁ => huniq_fiber P hP j hjN hjgood w₁ ?_
              have hdw₁ : X.G.edist w₁ (w₂ y) ≤ (D0 : ℕ∞) := (mem_filter.1 hw₁).2
              have hdw₂ : X.G.edist (X.v j) (w₂ y) ≤ (s : ℕ∞) := hjy ▸ hw₂ y (hjy.symm ▸ hjN)
              have htri := SimpleGraph.edist_triangle (G := X.G) (u := X.v j) (v := w₂ y) (w := w₁)
              rw [SimpleGraph.edist_comm (u := w₂ y) (v := w₁)] at htri
              have hadd : ((s + D0 : ℕ) : ℕ∞) = (s : ℕ∞) + (D0 : ℕ∞) := by norm_cast
              rw [hadd]
              exact htri.trans (add_le_add hdw₂ hdw₁)
          _ = (Bw.card : ℝ) * (Cext * ((d : ℝ)⁻¹) ^ r) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r) :=
              mul_le_mul_of_nonneg_right hBcard (by positivity)
      calc μ₂ y * Csup * _ ≤ μ₂ y * Csup * ((3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r)) :=
            mul_le_mul_of_nonneg_left hsumw (mul_nonneg (hμ₂ y) hCsup)
        _ = _ := by ring
    -- Sum over `y` (using `hpiv₂ j`) and `j ∈ Ggood (lastV P)` (using `card_good_near_6a`).
    have hK0 : 0 ≤ Csup * (3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r) := by positivity
    calc ∑ j ∈ Ggood (lastV P),
          ∑ y ∈ (S₂.filter (fun y => j₂ y ∈ Ggood (lastV P))).filter (fun y => j₂ y = j),
            ∑ x ∈ S₁.filter (fun x => prefA x = P), μ₁ x * μ₂ y * Aker x y
        ≤ ∑ j ∈ Ggood (lastV P),
            ∑ y ∈ (S₂.filter (fun y => j₂ y ∈ Ggood (lastV P))).filter (fun y => j₂ y = j),
              μ₂ y * (Csup * (3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r)) :=
          sum_le_sum fun j hjG => sum_le_sum fun y hy => hperY j hjG y hy
      _ ≤ ∑ j ∈ Ggood (lastV P), Cpiv * (Csup * (3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r)) := by
          refine sum_le_sum fun j _ => ?_
          rw [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ hK0
          refine le_trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hμ₂ y)
            (hpiv₂ j)
          rw [mem_filter] at hy ⊢
          exact ⟨mem_univ _, hy.2⟩
      _ = ((Ggood (lastV P)).card : ℝ) *
            (Cpiv * (Csup * (3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (12 * (a : ℝ) + 1) *
            (Cpiv * (Csup * (3 * (d : ℝ) ^ D0) * (Cext * ((d : ℝ)⁻¹) ^ r))) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hCpiv hK0)
          exact_mod_cast card_good_near_6a X.G X.v ha1 (lastV P)
      _ = Csup * Cext * Cpiv * (12 * (a : ℝ) + 1) * (3 * (d : ℝ) ^ D0) * ((d : ℝ)⁻¹) ^ r := by ring
  -- Sum over `P ∈ SCLevels.arms X.G X.v i (r - a)` and absorb `d^{-(r - a)}` via `card_arms_mul_le`.
  rw [← Finset.sum_fiberwise_of_maps_to hmapsP]
  have hpow : ((d : ℝ)⁻¹) ^ r = ((d : ℝ)⁻¹) ^ (r - a) * ((d : ℝ)⁻¹) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel har]
  calc ∑ P ∈ SCLevels.arms X.G X.v i (r - a),
        ∑ x ∈ S₁.filter (fun x => prefA x = P), ∑ y ∈ S₂, μ₁ x * μ₂ y * Aker x y
      ≤ ∑ _P ∈ SCLevels.arms X.G X.v i (r - a),
          Csup * Cext * Cpiv * (12 * (a : ℝ) + 1) * (3 * (d : ℝ) ^ D0) * ((d : ℝ)⁻¹) ^ r :=
        sum_le_sum fun P hP => hperP P hP
    _ = Csup * Cext * Cpiv * (12 * (a : ℝ) + 1) * (3 * (d : ℝ) ^ D0) *
          (((SCLevels.arms X.G X.v i (r - a)).card : ℝ) * ((d : ℝ)⁻¹) ^ (r - a)) *
          ((d : ℝ)⁻¹) ^ a := by
        rw [sum_const, nsmul_eq_mul, hpow]; ring
    _ ≤ Csup * Cext * Cpiv * (12 * (a : ℝ) + 1) * (3 * (d : ℝ) ^ D0) *
          (((d : ℝ) + 1) / d) * ((d : ℝ)⁻¹) ^ a := by
        have hM := card_arms_mul_le hd X.G hdeg X.v i (r - a)
        have hL0 : 0 ≤ Csup * Cext * Cpiv * (12 * (a : ℝ) + 1) * (3 * (d : ℝ) ^ D0) := by
          positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hL0) (by positivity)
    _ = Csup * Cext * Cpiv * (((d : ℝ) + 1) / d) * (12 * (a : ℝ) + 1) *
          (3 * (d : ℝ) ^ D0) * ((d : ℝ)⁻¹) ^ a := by ring

end CritFPTAS.GeomG37.N
