import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `occ_lower`

Proves the frozen node `SCN10Nodes.occ_lower` (`proof/levels.md:131`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section ClockN10

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma Z_le_pow_sdiff_aux {lam : ℝ} (hl : 0 ≤ lam) {T T' : Finset V} (h : T' ⊆ T) :
    Z G lam T ≤ (1 + lam) ^ (T \ T').card * Z G lam T' := by
  induction hn : (T \ T').card generalizing T with
  | zero =>
    have h0 : T \ T' = ∅ := card_eq_zero.mp hn
    have hTT : T = T' := le_antisymm (sdiff_eq_empty_iff_subset.mp h0) h
    subst hTT; simp
  | succ n ih =>
    obtain ⟨v, hv⟩ : (T \ T').Nonempty := card_pos.mp (by omega)
    rw [mem_sdiff] at hv
    have hT'v : T' ⊆ T.erase v := fun y hy => mem_erase.mpr ⟨fun e => hv.2 (e ▸ hy), h hy⟩
    have hcard : ((T.erase v) \ T').card = n := by
      have e : (T.erase v) \ T' = (T \ T').erase v := by
        ext y; simp only [mem_sdiff, mem_erase]; tauto
      rw [e, card_erase_of_mem (mem_sdiff.mpr hv), hn]; rfl
    have h1 := ih hT'v hcard
    have hdel := Z_delete (G := G) lam hv.1
    have hmono : Z G lam (delN G T v) ≤ Z G lam (T.erase v) := Z_mono hl (filter_subset _ _)
    calc Z G lam T = Z G lam (T.erase v) + lam * Z G lam (delN G T v) := hdel
      _ ≤ (1 + lam) * Z G lam (T.erase v) := by nlinarith [mul_le_mul_of_nonneg_left hmono hl]
      _ ≤ (1 + lam) * ((1 + lam) ^ n * Z G lam T') := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (1 + lam) ^ (n + 1) * Z G lam T' := by ring

private lemma hcOcc_lower_aux {d : ℕ} [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1) {lam Λ : ℝ}
    (hl : 0 < lam) (hlΛ : lam ≤ Λ) {T : Finset V} {z : V} (hz : z ∈ T) :
    lam / (1 + Λ) ^ (d + 2) ≤ hcOcc G (fun _ => lam) T z := by
  have hΛ : 0 < Λ := lt_of_lt_of_le hl hlΛ
  have hsub : delN G T z ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
  have hsdiff : T \ delN G T z ⊆ insert z (G.neighborFinset z) := by
    intro u hu
    rw [mem_sdiff] at hu
    by_cases huz : u = z
    · exact mem_insert.mpr (Or.inl huz)
    · refine mem_insert.mpr (Or.inr ?_)
      rw [SimpleGraph.mem_neighborFinset]
      by_contra hna
      exact hu.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨huz, hu.1⟩, hna⟩)
  have hcard : (T \ delN G T z).card ≤ d + 2 := by
    calc (T \ delN G T z).card
        ≤ (insert z (G.neighborFinset z)).card := card_le_card hsdiff
      _ ≤ (G.neighborFinset z).card + 1 := card_insert_le _ _
      _ = G.degree z + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ d + 2 := by have := hdeg z; omega
  have hZle : Z G lam T ≤ (1 + Λ) ^ (d + 2) * Z G lam (delN G T z) := by
    have h1 := Z_le_pow_sdiff_aux (G := G) hl.le hsub
    have h2 : (1 + lam) ^ (T \ delN G T z).card ≤ (1 + lam) ^ (d + 2) :=
      pow_le_pow_right₀ (by linarith) hcard
    have h3 : (1 + lam) ^ (d + 2) ≤ (1 + Λ) ^ (d + 2) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hZd : 0 ≤ Z G lam (delN G T z) := (Z_pos (G := G) hl.le _).le
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) hZd)
  rw [hcOcc_eq (fun _ => hl.le) hz, Zw_const, Zw_const,
    div_le_div_iff₀ (by positivity) (Z_pos (G := G) hl.le T)]
  nlinarith [mul_le_mul_of_nonneg_left hZle hl.le]

/-- `proof/levels.md:131`: at uniform activity `0 < λ ≤ Λ` on a graph of maximum degree `≤ d+1`,
every independent `N ⊆ T` is occupied with probability at least `(λ/(1+Λ)^{d+2})^{|N|}`. -/
theorem occ_lower_proof {d : ℕ} [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1) {lam Λ : ℝ}
    (hl : 0 < lam) (hlΛ : lam ≤ Λ) (T : Finset V) {N : Finset V} (hN : N ∈ indepSets G T) :
    (lam / (1 + Λ) ^ (d + 2)) ^ N.card ≤ hcE G (fun _ => lam) T (setInd N) := by
  induction N using Finset.induction_on generalizing T with
  | empty =>
    have h1 : setInd (∅ : Finset V) = fun _ => (1 : ℝ) := by
      funext J; simp [setInd]
    rw [card_empty, pow_zero, h1, hcE_const (fun _ => hl.le)]
  | insert z N' hzN' ih =>
    have hmem := mem_indepSets.mp hN
    have hzT : z ∈ T := hmem.1 (mem_insert_self z N')
    have hN' : N' ∈ indepSets G (delN G T z) := by
      rw [mem_indepSets]
      refine ⟨fun u hu => ?_, fun x hx y hy =>
        hmem.2 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)⟩
      have huz : u ≠ z := fun e => hzN' (e ▸ hu)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨huz, hmem.1 (mem_insert_of_mem hu)⟩,
        hmem.2 z (mem_insert_self z N') u (mem_insert_of_mem hu)⟩
    have hset : setInd (insert z N') = fun J => occ z J * setInd N' J := by
      funext J
      unfold setInd occ
      by_cases hzJ : z ∈ J <;> by_cases hNJ : N' ⊆ J <;>
        simp [hzJ, hNJ, insert_subset_iff]
    have hshift : (fun J => setInd N' (insert z J)) = setInd N' := by
      funext J
      unfold setInd
      have hiff : N' ⊆ insert z J ↔ N' ⊆ J := by
        constructor
        · intro h u hu
          rcases mem_insert.mp (h hu) with rfl | huJ
          · exact absurd hu hzN'
          · exact huJ
        · exact fun h => h.trans (subset_insert z J)
      simp [hiff]
    rw [hset, hcE_occ_mul (fun _ => hl.le) hzT (setInd N'), hshift,
      card_insert_of_notMem hzN', pow_succ']
    have hΛ : 0 < Λ := lt_of_lt_of_le hl hlΛ
    have hbase : 0 ≤ lam / (1 + Λ) ^ (d + 2) := by positivity
    have hocc : lam / (1 + Λ) ^ (d + 2) ≤ hcOcc G (fun _ => lam) T z :=
      hcOcc_lower_aux hdeg hl hlΛ hzT
    exact mul_le_mul hocc (ih (delN G T z) hN') (pow_nonneg hbase _) (hbase.trans hocc)

end ClockN10

end CritFPTAS.SCN10
