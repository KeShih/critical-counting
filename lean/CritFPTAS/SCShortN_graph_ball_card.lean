import CritFPTAS.SCShortDefs

/-!
# Proof of `graph_ball_card` (`SCShortN_graph_ball_card`, sorry-free)

Source: `proof/shortening.md:162`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset

private lemma card_sphere_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hdeg : ∀ u, G.degree u ≤ D)
    (z : V) :
    ∀ k : ℕ, (univ.filter (fun u : V => G.edist z u = (k : ℕ∞))).card ≤
      match k with
      | 0 => 1
      | k' + 1 => D * (D - 1) ^ k' := by
  classical
  intro k
  induction k with
  | zero =>
      have hsub : univ.filter (fun u : V => G.edist z u = (0 : ℕ∞)) ⊆ {z} := by
        intro u hu
        have hed : G.edist z u = 0 := (Finset.mem_filter.mp hu).2
        exact Finset.mem_singleton.mpr (SimpleGraph.edist_eq_zero_iff.mp hed).symm
      exact (Finset.card_le_card hsub).trans (by simp)
  | succ k' ih =>
      cases k' with
      | zero =>
          have hsub : univ.filter (fun u : V => G.edist z u = (1 : ℕ∞)) ⊆ G.neighborFinset z := by
            intro u hu
            have hed : G.edist z u = 1 := (Finset.mem_filter.mp hu).2
            have hadj : G.Adj z u := SimpleGraph.edist_eq_one_iff_adj.mp hed
            exact (SimpleGraph.mem_neighborFinset G z u).mpr hadj
          calc (univ.filter (fun u : V => G.edist z u = (1 : ℕ∞))).card
              ≤ (G.neighborFinset z).card := Finset.card_le_card hsub
            _ = G.degree z := G.card_neighborFinset_eq_degree z
            _ ≤ D := hdeg z
            _ = D * (D - 1) ^ 0 := by simp
      | succ m =>
          set Sprev := univ.filter (fun w : V => G.edist z w = ((m + 1 : ℕ) : ℕ∞))
          set Scurr := univ.filter (fun u : V => G.edist z u = ((m + 2 : ℕ) : ℕ∞))
          have hstep : Scurr ⊆ Sprev.biUnion (fun w =>
              (G.neighborFinset w).filter (fun u => G.edist z u = ((m + 2 : ℕ) : ℕ∞))) := by
            intro u hu
            have hed : G.edist z u = ((m + 2 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hu).2
            obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hed
            have hplen : p.length = m + 2 := hp
            have hne : ¬ p.Nil := by
              intro hnil
              have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
              omega
            set w := p.penultimate
            have hadj_wu : G.Adj w u := p.adj_penultimate hne
            have hdrop_len : (p.dropLast).length = m + 1 := by
              have := SimpleGraph.Walk.length_dropLast p
              omega
            have hed_le : G.edist z w ≤ ((m + 1 : ℕ) : ℕ∞) := by
              rw [← hdrop_len]
              exact SimpleGraph.edist_le (p.dropLast)
            have hed_ge : ((m + 2 : ℕ) : ℕ∞) ≤ G.edist z w + 1 := by
              rw [← hed]
              have h1 : G.edist w u = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj_wu
              rw [← h1]
              exact SimpleGraph.edist_triangle
            have hed_w : G.edist z w = ((m + 1 : ℕ) : ℕ∞) := by
              apply le_antisymm hed_le
              have hne_top : G.edist z w ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed_le
              lift G.edist z w to ℕ using hne_top with dw hdw
              norm_cast at hed_le hed_ge ⊢
              omega
            refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hed_w⟩,
              Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u).mpr hadj_wu, hed⟩⟩
          have hbranch : ∀ w ∈ Sprev,
              ((G.neighborFinset w).filter (fun u => G.edist z u = ((m + 2 : ℕ) : ℕ∞))).card ≤
                D - 1 := by
            intro w hw
            have hed_w : G.edist z w = ((m + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hw).2
            obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hed_w
            have hne : ¬ p.Nil := by
              intro hnil
              have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
              omega
            set w' := p.penultimate
            have hadj_w'w : G.Adj w' w := p.adj_penultimate hne
            have hw'_mem : w' ∈ G.neighborFinset w :=
              (SimpleGraph.mem_neighborFinset G w w').mpr hadj_w'w.symm
            have hw'_le : G.edist z w' ≤ (m : ℕ∞) := by
              have hdrop := SimpleGraph.Walk.length_dropLast p
              have : (p.dropLast).length = m := by omega
              rw [← this]
              exact SimpleGraph.edist_le p.dropLast
            have hw'_not : w' ∉ (G.neighborFinset w).filter
                (fun u => G.edist z u = ((m + 2 : ℕ) : ℕ∞)) := by
              intro hmem
              have h2 : G.edist z w' = ((m + 2 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hmem).2
              rw [h2] at hw'_le
              norm_cast at hw'_le
              omega
            have hsub_er : (G.neighborFinset w).filter
                (fun u => G.edist z u = ((m + 2 : ℕ) : ℕ∞)) ⊆ (G.neighborFinset w).erase w' := by
              intro u hu
              refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hu).1⟩
              rintro rfl
              exact hw'_not hu
            calc ((G.neighborFinset w).filter
                  (fun u => G.edist z u = ((m + 2 : ℕ) : ℕ∞))).card
                ≤ ((G.neighborFinset w).erase w').card := Finset.card_le_card hsub_er
              _ = (G.neighborFinset w).card - 1 := Finset.card_erase_of_mem hw'_mem
              _ = G.degree w - 1 := by rw [G.card_neighborFinset_eq_degree]
              _ ≤ D - 1 := Nat.sub_le_sub_right (hdeg w) 1
          calc Scurr.card
              ≤ (Sprev.biUnion (fun w =>
                  (G.neighborFinset w).filter (fun u => G.edist z u = ((m + 2 : ℕ) : ℕ∞)))).card :=
                Finset.card_le_card hstep
            _ ≤ ∑ w ∈ Sprev, ((G.neighborFinset w).filter
                  (fun u => G.edist z u = ((m + 2 : ℕ) : ℕ∞))).card := Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ Sprev, (D - 1) := Finset.sum_le_sum hbranch
            _ = Sprev.card * (D - 1) := by simp
            _ ≤ (D * (D - 1) ^ m) * (D - 1) := Nat.mul_le_mul_right (D - 1) ih
            _ = D * (D - 1) ^ (m + 1) := by rw [pow_succ]; ring

private lemma nat_geom_bound {D : ℕ} (hD : 2 ≤ D) :
    ∀ rad : ℕ, 1 + ∑ k ∈ range rad, D * (D - 1) ^ k ≤ D ^ (rad + 1) := by
  intro rad
  induction rad with
  | zero => simp; omega
  | succ r ih =>
      rw [Finset.sum_range_succ]
      by_cases hD2 : D = 2
      · subst hD2
        simp only [Nat.reduceSub, one_pow, mul_one] at ih ⊢
        have h2pow : 2 ≤ 2 ^ (r + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        have : 2 ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [pow_succ]; ring
        omega
      · have hD3 : 3 ≤ D := by omega
        have hle : D * (D - 1) ^ r ≤ D ^ (r + 1) := by
          rw [pow_succ, mul_comm (D ^ r) D]
          exact Nat.mul_le_mul_left D (Nat.pow_le_pow_left (by omega) r)
        have hstep : D ^ (r + 1) + D ^ (r + 1) ≤ D ^ (r + 1 + 1) := by
          calc D ^ (r + 1) + D ^ (r + 1)
              = 2 * D ^ (r + 1) := by ring
            _ ≤ D * D ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = D ^ (r + 1 + 1) := by rw [pow_succ]; ring
        omega

/-- Proof of node `graph_ball_card` (`proof/shortening.md:162`). -/
theorem graph_ball_card_proof (n : ℕ) : GraphBallCardStmt n := by
  classical
  intro V _ _ G _ hdeg z rad
  set D := (n + 1) + 1
  have hD : 2 ≤ D := by omega
  have hsub : univ.filter (fun u : V => G.edist z u ≤ (rad : ℕ∞)) ⊆
      (range (rad + 1)).biUnion (fun k => univ.filter (fun u : V => G.edist z u = (k : ℕ∞))) := by
    intro u hu
    have hle : G.edist z u ≤ (rad : ℕ∞) := (Finset.mem_filter.mp hu).2
    have hne : G.edist z u ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    lift G.edist z u to ℕ using hne with k hk
    norm_cast at hle
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩
  have hcard_nat : (univ.filter (fun u : V => G.edist z u ≤ (rad : ℕ∞))).card ≤ D ^ (rad + 1) := by
    calc (univ.filter (fun u : V => G.edist z u ≤ (rad : ℕ∞))).card
        ≤ ((range (rad + 1)).biUnion
            (fun k => univ.filter (fun u : V => G.edist z u = (k : ℕ∞)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ range (rad + 1), (univ.filter (fun u : V => G.edist z u = (k : ℕ∞))).card :=
          Finset.card_biUnion_le
      _ = (univ.filter (fun u : V => G.edist z u = (0 : ℕ∞))).card +
            ∑ k ∈ range rad, (univ.filter (fun u : V => G.edist z u = ((k + 1 : ℕ) : ℕ∞))).card := by
          rw [Finset.sum_range_succ', add_comm]; simp
      _ ≤ 1 + ∑ k ∈ range rad, D * (D - 1) ^ k :=
          Nat.add_le_add (card_sphere_le G hdeg z 0)
            (Finset.sum_le_sum fun k _ => card_sphere_le G hdeg z (k + 1))
      _ ≤ D ^ (rad + 1) := nat_geom_bound hD rad
  exact_mod_cast hcard_nat

end CritFPTAS.SCShort
