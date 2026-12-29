import CritFPTAS.SCClkSibMajN_bad_ll_r1

/-!
# BAD-L helper (private split of `bad_ll`): the bounded remainder and the large side

* `badll_R0s_walk`: on bounded main scales and short prefixes, a nonzero pair term gives a walk of
  bounded length from `i` to `i'` in the exterior (pathpairs.tex: "All remaining nonzero products
  require a walk of bounded length in `H` from `i` to `i'`").
* `badll_IY_eq`: the integrated squared large-row arm is the left side of `badll_c13`.
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

section bdd

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d j : ℕ}

theorem badll_armChain_pieces (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ) :
    ∀ q ∈ armChain G T b δ j σ r m, q.1.T ⊆ T ∧ SCGen.IsSlotOrder G q.1.ord := by
  intro q hq
  unfold armChain at hq
  rcases List.mem_append.mp hq with h | h
  · unfold rdnLCh at h
    obtain ⟨q', -, rfl⟩ := List.mem_map.mp h
    exact ⟨rdn_lls_kappa_sub _, rdOrd_isSlotOrder G⟩
  · rw [List.mem_singleton] at h; subst h
    exact ⟨rdn_lls_kappa_sub _, rdOrd_isSlotOrder G⟩

theorem badll_armChain_len (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ) :
    ((armChain G T b δ j σ r m).map Prod.snd).sum = (σ.map Prod.snd).sum + m := by
  unfold armChain rdnLCh
  simp [List.map_map, Function.comp_def]

theorem badll_armSumK_le (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ)
    (P : List (List (Finset V × V)) → Prop) (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ)
    (x z : V) :
    armSumK G d P (armChain G T b δ j σ r m) x z ≤
      rdChainK G d (armChain G T b δ j σ r m) x z := by
  classical
  rw [sib_chainK_eq]
  unfold armSumK
  rw [badll_filter_map_sum]
  refine List.sum_le_sum fun ps _ => ?_
  split_ifs
  · exact le_rfl
  · refine armWt_nonneg G d _ (fun q hq v => ?_) ps
    unfold armChain at hq
    rcases List.mem_append.mp hq with h | h
    · exact ((rdn_lls_ch_good hb hδ r σ q h).1 v).1
    · rw [List.mem_singleton] at h; subst h; exact (hb v).1

theorem badll_Uform_le (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (σ : List (ℕ × ℕ))
    (r : List (Finset V)) (m : ℕ) (x z : V) (keep : V → Prop) [DecidablePred keep] :
    ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) x w *
        (if keep w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
      rdChainK G d (armChain G T b δ j σ r m) x z := by
  unfold armChain
  rw [rdn_lls_chainK_append_single, Matrix.mul_apply]
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ ?_
  · split_ifs
    · exact le_rfl
    · exact rdn_lls_rdIntRowT_nonneg (fun v => (hb v).1) _ rfl m w z
  · exact rdn_lls_chain_nonneg _ (fun q hq => rdn_lls_ch_good hb hδ r σ q hq) x w

/-- **The bounded remainder gives a bounded walk.** -/
theorem badll_R0s_walk {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z) {x₁ x₂ : V}
    (hle₁ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      f₁ k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) x₁ z)
    (hle₂ : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      f₂ k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) x₂ z)
    (Q₁ Q₂ L : ℕ)
    (h : badllRw G T b α δ d j f₁ f₂ (fun _ σ₁ q₁ σ₂ q₂ =>
      if q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ ∧ badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L then 1 else 0) ≠ 0) :
    ∃ p : (restr G T).Walk x₁ x₂, p.length ≤ 2 * L + 2 ^ (Q₁ + 1) + 2 ^ (Q₂ + 1) := by
  unfold badllRw at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := right_ne_zero_of_mul (right_ne_zero_of_mul hk)
  obtain ⟨σ₁, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨σ₂, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  have h4 := right_ne_zero_of_mul h3
  obtain ⟨q₁, -, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
  obtain ⟨q₂, -, h6⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
  have hω := left_ne_zero_of_mul h6
  have hτ := right_ne_zero_of_mul h6
  have hc : q₁ ≤ Q₁ ∧ q₂ ≤ Q₂ ∧ badllPi σ₁ ≤ L ∧ badllPi σ₂ ≤ L := by
    by_contra hn; exact hω (if_neg hn)
  unfold badllTau at hτ
  obtain ⟨r, hr, h7⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
  obtain ⟨z, -, h8⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h7)
  obtain ⟨m₁, hm₁, h9⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h8)
  obtain ⟨m₂, hm₂, h10⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h8)
  have hK₁ : rdChainK G d (armChain G T b δ j σ₁ r m₁) x₁ z ≠ 0 := by
    intro h0
    have := hle₁ k r hr σ₁ m₁ z
    rw [h0] at this
    exact h9 (le_antisymm this (h₁ _ _ _ _ _))
  have hK₂ : rdChainK G d (armChain G T b δ j σ₂ r m₂) x₂ z ≠ 0 := by
    intro h0
    have := hle₂ k r hr σ₂ m₂ z
    rw [h0] at this
    exact h10 (le_antisymm this (h₂ _ _ _ _ _))
  obtain ⟨p₁, hp₁⟩ := sib_chainK_walk T d _ (badll_armChain_pieces r σ₁ m₁) x₁ z hK₁
  obtain ⟨p₂, hp₂⟩ := sib_chainK_walk T d _ (badll_armChain_pieces r σ₂ m₂) x₂ z hK₂
  refine ⟨p₁.append p₂.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hp₁, hp₂,
    badll_armChain_len, badll_armChain_len]
  have hL : ∀ σ : List (ℕ × ℕ), badllPi σ ≤ L → (σ.map Prod.snd).sum ≤ L := by
    intro σ hσ
    have h0 := badll_len_le σ
    have : (((σ.map Prod.snd).sum : ℕ) : ℝ) ≤ L := by
      have : (0 : ℝ) ≤ σ.length := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have hm₁' : m₁ < 2 ^ (Q₁ + 1) :=
    lt_of_lt_of_le (badll_blk_lt hm₁) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm₂' : m₂ < 2 ^ (Q₂ + 1) :=
    lt_of_lt_of_le (badll_blk_lt hm₂) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := hL σ₁ hc.2.2.1
  have := hL σ₂ hc.2.2.2
  omega

/-- The aggregated large-row arm is `B̃_r F^L_r`. -/
theorem badll_aggL_eq (x : V) (A M' : ℝ) {k : ℕ} {r : List (Finset V)}
    (hr : r ∈ (rdM G T b δ j).recs k) (hk : k ≤ j) (z : V) :
    badllAgg G T b α δ d j (fun _ r σ m z => ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) x w *
      (if cutL α δ (j + 1) r.length < m ∧ IsLargeRow G d A M' (Nat.log 2 m) w then
        rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0)) k r z =
      ∑ w, sibBt G T b α δ d j r x w * badllFL G T b α δ d A M' j r w z := by
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have hBt := rdn_lls_Bt_eq (G := G) (T := T) (b := b) (δ := δ) (j := j) (α := α) (d := d) r (by omega)
  have hBy : ∀ w, sibBt G T b α δ d j r x w = ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ.length * rdChainK G d (rdnLCh G T b δ j r σ) x w := by
    intro w
    change rdB (rdM G T b δ j) (rdAt G T b α δ d j) r x w = _
    rw [hBt, Matrix.sum_apply, ← hlen]
    rfl
  unfold badllAgg badllFL
  simp_rw [hBy, sum_mul, mul_sum]
  refine (sum_congr rfl fun σ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact sum_congr rfl fun w _ => sum_congr rfl fun σ _ => sum_congr rfl fun m _ => by ring

end bdd

end SM
end SCClkSib
end CritFPTAS
