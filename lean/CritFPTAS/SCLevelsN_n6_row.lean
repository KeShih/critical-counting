import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCCutsPreN_p5

noncomputable section

open Finset

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels

/-- Forward enumeration after the first step; `SCCutsPreN_p5.lean:243`. -/
private lemma card_arms_succ_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) (v : ℕ → V) (i r : ℕ) :
    (arms G v i (r + 1)).card ≤ (d + 1) * d ^ r := by
  induction r with
  | zero =>
      have hsub : arms G v i 1 ⊆
          (G.neighborFinset (v i)).image (fun w => [v i, w]) := by
        intro A hA
        obtain ⟨⟨hhead, -, hchain, -⟩, hlen⟩ := (mem_arms G).1 hA
        match A, hlen with
        | [a, b], _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst a
          have hab : G.Adj (v i) b := by simpa using hchain
          exact mem_image.2 ⟨b, (SimpleGraph.mem_neighborFinset G (v i) b).2 hab, rfl⟩
      calc (arms G v i 1).card
          ≤ ((G.neighborFinset (v i)).image (fun w => [v i, w])).card := card_le_card hsub
        _ ≤ (G.neighborFinset (v i)).card := card_image_le
        _ = G.degree (v i) := by rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ (d + 1) * d ^ 0 := by simpa using hdeg (v i)
  | succ r ih =>
      set S1 := arms G v i (r + 2)
      set S0 := arms G v i (r + 1)
      have hmaps : ∀ A ∈ S1, A.dropLast ∈ S0 := by
        intro A hA
        obtain ⟨⟨hhead, hnd, hchain, havoid⟩, hlen⟩ := (mem_arms G).1 hA
        have hne : A ≠ [] := by intro h; subst h; simp at hlen
        have hdl_ne : A.dropLast ≠ [] := by
          intro h
          have := A.length_dropLast
          rw [h] at this
          simp at this
          omega
        apply (mem_arms G).2
        refine ⟨⟨?_, hnd.sublist A.dropLast_sublist,
          SCCutsPre.N.p5_aux.isChain_of_prefix A.dropLast_prefix hchain, ?_⟩, ?_⟩
        · rw [SCCutsPre.N.p5_aux.head?_of_prefix A.dropLast_prefix hdl_ne, hhead]
        · intro hi
          rw [List.getElem?_dropLast, if_pos (by simp only [List.length_dropLast, hlen]; omega)]
          exact havoid hi
        · simp only [List.length_dropLast, hlen]
          omega
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ B ∈ S0, (S1.filter (fun A => A.dropLast = B)).card ≤ d := by
        intro B hB
        obtain ⟨⟨-, -, hchain, -⟩, hlen⟩ := (mem_arms G).1 hB
        obtain ⟨p, u, hp_mem, hu_last, hpu⟩ :=
          SCCutsPre.N.p5_aux.last_two_adj (by omega) hchain
        have hsub : S1.filter (fun A => A.dropLast = B) ⊆
            ((G.neighborFinset u).erase p).image (fun w => B ++ [w]) := by
          intro A hA
          obtain ⟨hAS, hdrop⟩ := mem_filter.1 hA
          obtain ⟨⟨-, hnd, hAchain, -⟩, hAlen⟩ := (mem_arms G).1 hAS
          have hne : A ≠ [] := by intro h; subst h; simp at hAlen
          set w := A.getLast hne
          have hA_eq : A = B ++ [w] := by
            have := List.dropLast_append_getLast hne
            rw [hdrop] at this
            exact this.symm
          have hw_notin : w ∉ B := by
            rw [hA_eq, List.nodup_append] at hnd
            intro hw
            exact hnd.2.2 w hw w (by simp) rfl
          have huw : G.Adj u w := by
            rw [hA_eq] at hAchain
            exact (List.isChain_append.1 hAchain).2.2 u hu_last w rfl
          have hwp : w ≠ p := fun h => hw_notin (h ▸ hp_mem)
          exact mem_image.2 ⟨w, mem_erase.2 ⟨hwp,
            (SimpleGraph.mem_neighborFinset G u w).2 huw⟩, hA_eq.symm⟩
        calc (S1.filter (fun A => A.dropLast = B)).card
            ≤ (((G.neighborFinset u).erase p).image (fun w => B ++ [w])).card :=
              card_le_card hsub
          _ ≤ ((G.neighborFinset u).erase p).card := card_image_le
          _ = G.degree u - 1 := by
              rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u p).2 hpu.symm),
                SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ d := by have := hdeg u; omega
      calc ∑ B ∈ S0, (S1.filter (fun A => A.dropLast = B)).card
          ≤ ∑ _B ∈ S0, d := Finset.sum_le_sum hfib
        _ = S0.card * d := by simp
        _ ≤ ((d + 1) * d ^ r) * d := Nat.mul_le_mul_right d ih
        _ = (d + 1) * d ^ (r + 1) := by rw [pow_succ]; ring

/-- **[N6-ROW]** (`levels.md:59`; `N6RowStmt`). -/
theorem n6_row_proof {d : ℕ} (hd : 2 ≤ d) : N6RowStmt d := by
  intro V _ _ G _ hdeg v i r
  classical
  have hsum : ∑ z, armT G d v i r z =
      ((arms G v i r).card : ℝ) * ((d : ℝ)⁻¹) ^ r := by
    simp only [armT, ← Finset.sum_mul]
    congr 1
    norm_cast
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun A : List V => A.getLastD (v i)) (t := (univ : Finset V))
      (fun A hA => mem_univ _)]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    apply Finset.filter_congr
    intro A hA
    have hlen := ((mem_arms G).1 hA).2
    have hne : A ≠ [] := by intro h; subst h; simp at hlen
    simp [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  rw [hsum]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  cases r with
  | zero =>
      have hsub : arms G v i 0 ⊆ {[v i]} := by
        intro A hA
        obtain ⟨⟨hhead, -, -, -⟩, hlen⟩ := (mem_arms G).1 hA
        match A, hlen with
        | [a], _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simpa [hhead]
      have hcard : (arms G v i 0).card ≤ 1 := by
        exact (card_le_card hsub).trans (by simp)
      have hcardR : ((arms G v i 0).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simp only [pow_zero, mul_one]
      exact hcardR.trans (by rw [le_div_iff₀ hd0]; linarith)
  | succ r =>
      have hcard := card_arms_succ_le G hdeg v i r
      have hcardR : ((arms G v i (r + 1)).card : ℝ) ≤
          ((d : ℝ) + 1) * (d : ℝ) ^ r := by exact_mod_cast hcard
      calc ((arms G v i (r + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (r + 1)
          ≤ (((d : ℝ) + 1) * (d : ℝ) ^ r) * ((d : ℝ)⁻¹) ^ (r + 1) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = ((d : ℝ) + 1) * ((d : ℝ) * (d : ℝ)⁻¹) ^ r * (d : ℝ)⁻¹ := by
            rw [mul_pow]
            ring
        _ = ((d : ℝ) + 1) / d := by
            rw [mul_inv_cancel₀ hd0.ne', one_pow]
            simp [div_eq_mul_inv]

end CritFPTAS.SCLevels.N
