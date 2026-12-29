import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCHrelN_counts
import CritFPTAS.SCObsN_obs_O3_sum

noncomputable section

open Finset

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels

private lemma bbList_getElem? {V : Type} (v : ℕ → V) (N i : ℕ) (hi : i ≤ N) :
    (bbList v N)[i]? = some (v i) := by
  unfold bbList
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

private lemma bbList_natRoute_length {V : Type} (v : ℕ → V) (N i j : ℕ)
    (hi : i ≤ N) (hj : j ≤ N) :
    (SCPathCount.natRoute (bbList v N) (i, none) (j, none)).length =
      Int.natAbs ((i : ℤ) - j) + 1 := by
  unfold SCPathCount.natRoute SCPathCount.seg
  simp only [Option.toList_none, List.nil_append, List.append_nil]
  split_ifs with hij
  · simp only [bbList, List.length_take, List.length_drop, List.length_map, List.length_range]
    rw [min_eq_left (by omega)]
    have e : Int.natAbs ((i : ℤ) - j) = j - i := by omega
    rw [e]
    omega
  · simp only [bbList, List.length_reverse, List.length_take, List.length_drop, List.length_map,
      List.length_range]
    rw [min_eq_left (by omega)]
    have e : Int.natAbs ((i : ℤ) - j) = i - j := by omega
    rw [e]
    omega

/-- **[N5-LAG]** Proof of the frozen statement; see `proof/levels.md:57`. -/
theorem n5_lag_proof {d : ℕ} (hd : 2 ≤ d) : N5LagStmt d := by
  classical
  refine ⟨1, zero_le_one, ?_⟩
  intro V _ _ G _ hdeg v N hbb h
  let Bad : ℕ → Prop := fun i => ∃ h', 1 ≤ h' ∧ h' ≤ h ∧ ∃ j, j ≤ N ∧
    (j + h' < i ∨ i + h' < j) ∧ v j ∈ SC.Phi.Geo3.ballLv G (v i) h'
  let B : Finset ℕ := (range (N + 1)).filter (fun i => Bad i)
  have hbad : ∀ i ∈ B, Bad i := fun i hi => (mem_filter.1 hi).2
  have hiN : ∀ i ∈ B, i ≤ N := fun i hi => by
    have := mem_range.1 (mem_filter.1 hi).1
    omega
  have hex : ∀ i, Bad i → ∃ j, j ≤ N ∧ i ≠ j ∧ G.Reachable (v i) (v j) ∧
      G.dist (v i) (v j) ≤ h ∧
      G.dist (v i) (v j) < Int.natAbs ((i : ℤ) - j) := by
    intro i hi
    obtain ⟨h', hh'1, hh'h, j, hjN, hlag, hball⟩ := hi
    have hdist : G.edist (v i) (v j) ≤ (h' : ℕ∞) := hball
    have hr : G.Reachable (v i) (v j) := SimpleGraph.reachable_of_edist_ne_top (by
      intro htop
      rw [htop] at hdist
      simp at hdist)
    have hij : i ≠ j := by
      intro e
      subst j
      omega
    have hlag' : h' < Int.natAbs ((i : ℤ) - j) := by omega
    have hle : G.dist (v i) (v j) ≤ h := by
      have e : (G.dist (v i) (v j) : ℕ∞) ≤ (h : ℕ∞) := by
        rw [hr.coe_dist_eq_edist]
        exact hdist.trans (by exact_mod_cast hh'h)
      exact_mod_cast e
    have hlt : G.dist (v i) (v j) < Int.natAbs ((i : ℤ) - j) := by
      have e : (G.dist (v i) (v j) : ℕ∞) < (Int.natAbs ((i : ℤ) - j) : ℕ∞) := by
        rw [hr.coe_dist_eq_edist]
        exact hdist.trans_lt (by exact_mod_cast hlag')
      exact_mod_cast e
    exact ⟨j, hjN, hij, hr, hle, hlt⟩
  let j : ℕ → ℕ := fun i => if hi : Bad i then Classical.choose (hex i hi) else 0
  have hj (i : ℕ) (hi : Bad i) : j i ≤ N ∧ i ≠ j i ∧ G.Reachable (v i) (v (j i)) ∧
      G.dist (v i) (v (j i)) ≤ h ∧
      G.dist (v i) (v (j i)) < Int.natAbs ((i : ℤ) - j i) := by
    simp only [j, dif_pos hi]
    exact Classical.choose_spec (hex i hi)
  have hexpath : ∀ i, i ∈ B → ∃ π, π ∈ Walks.pl G (v i) (v (j i)) ∧
      π.length = G.dist (v i) (v (j i)) + 1 ∧
      π ≠ SCPathCount.natRoute (bbList v N) (i, none) (j i, none) := by
    intro i hiB
    have hi := hbad i hiB
    obtain ⟨hjN, hij, hr, hle, hlt⟩ := hj i hi
    obtain ⟨π, hπ, hπlen⟩ := SCObs.N.o3sum_exists_short hr
    refine ⟨π, hπ, hπlen, ?_⟩
    intro heq
    have e := congrArg List.length heq
    rw [hπlen, bbList_natRoute_length v N i (j i) (hiN i hiB) hjN] at e
    omega
  let π : ℕ → List V := fun i => if hi : i ∈ B then Classical.choose (hexpath i hi) else []
  have hπ (i : ℕ) (hi : i ∈ B) : π i ∈ Walks.pl G (v i) (v (j i)) ∧
      (π i).length = G.dist (v i) (v (j i)) + 1 ∧
      π i ≠ SCPathCount.natRoute (bbList v N) (i, none) (j i, none) := by
    simp only [π, dif_pos hi]
    exact Classical.choose_spec (hexpath i hi)
  have hcore (k : ℕ) (hk : k ≤ N) : ((k, none) : SCPathCount.Label V) ∈
      SCPathCount.labels G (bbList v N) := by
    apply mem_union_left
    apply mem_image.2
    exact ⟨k, mem_range.2 (by simp [bbList]; omega), rfl⟩
  have himg (k : ℕ) (hk : k ≤ N) :
      SCPathCount.img (bbList v N) ((k, none) : SCPathCount.Label V) = some (v k) := by
    unfold SCPathCount.img
    exact bbList_getElem? v N k hk
  have hfixed (l : ℕ) :
      ∑ i ∈ B.filter (fun i => G.dist (v i) (v (j i)) = l), Walks.wd d (π i) ≤
        SCPathCount.pairLen G d (bbList v N) l := by
    let φ : ℕ → Σ _ : SCPathCount.Label V, SCPathCount.Label V :=
      fun i => ⟨(i, none), (j i, none)⟩
    calc
      ∑ i ∈ B.filter (fun i => G.dist (v i) (v (j i)) = l), Walks.wd d (π i)
          ≤ ∑ q ∈ SC.Hrel.N.cntPairs G (bbList v N),
              SCPathCount.Tlen G d (bbList v N) q.1 q.2 l := by
        apply Walks.sum_le_of_inj φ
        · intro q hq
          exact SCPathCount.Tlen_nonneg _ _ _ _
        · intro i hi
          have hiB := (mem_filter.1 hi).1
          have hiBad := hbad i hiB
          obtain ⟨hjN, hij, hr, hle, hlt⟩ := hj i hiBad
          simp only [SC.Hrel.N.cntPairs, mem_sigma]
          exact ⟨hcore i (hiN i hiB), mem_erase.2 ⟨by
            intro heq
            have e := congrArg Prod.fst heq
            exact hij (by simpa using e.symm), hcore (j i) hjN⟩⟩
        · intro a ha b hb hab
          have e := congrArg (fun q : Σ _ : SCPathCount.Label V, SCPathCount.Label V => q.1.1) hab
          simpa [φ] using e
        · intro i hi
          obtain ⟨hiB, hli⟩ := mem_filter.1 hi
          have hiBad := hbad i hiB
          obtain ⟨hjN, hij, hr, hle, hlt⟩ := hj i hiBad
          obtain ⟨hπpl, hπlen, hπnat⟩ := hπ i hiB
          dsimp [φ]
          unfold SCPathCount.Tlen
          rw [himg i (hiN i hiB), himg (j i) hjN]
          apply Finset.single_le_sum (fun σ _ => Walks.wd_nonneg d σ)
          exact mem_filter.2 ⟨hπpl, by rw [hπlen, hli], hπnat⟩
      _ = SCPathCount.pairLen G d (bbList v N) l := by
        unfold SC.Hrel.N.cntPairs SCPathCount.pairLen SCPathCount.pairLenOn
        rw [sum_sigma]
  have hmapslen : ∀ i ∈ B, G.dist (v i) (v (j i)) ∈ range (h + 1) := by
    intro i hi
    exact mem_range.2 (by have := (hj i (hbad i hi)).2.2.2.1; omega)
  have hsum : ∑ i ∈ B, Walks.wd d (π i) ≤
      ∑ l ∈ range (h + 1), SCPathCount.pairLen G d (bbList v N) l := by
    rw [← Finset.sum_fiberwise_of_maps_to hmapslen]
    exact sum_le_sum fun l hl => hfixed l
  have hZ : 0 ≤ SCPathCount.pcN1a d V G (bbList v N) :=
    SC.Hrel.N.pcN1a_nonneg hd G (bbList v N)
  have hsumN1 : ∑ l ∈ range (h + 1), SCPathCount.pairLen G d (bbList v N) l ≤
      (1 + (h : ℝ)) ^ 3 * SCPathCount.pcN1a d V G (bbList v N) := by
    calc
      ∑ l ∈ range (h + 1), SCPathCount.pairLen G d (bbList v N) l
          ≤ ∑ _l ∈ range (h + 1),
              (1 + (h : ℝ)) ^ 2 * SCPathCount.pcN1a d V G (bbList v N) := by
        apply sum_le_sum
        intro l hl
        have hl' : l ≤ h := by have := mem_range.1 hl; omega
        have h1 := (SCPathCount.n1a_path hd).2 V G (bbList v N) l
        have hp : (1 + (l : ℝ)) ^ 2 ≤ (1 + (h : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          have e : (l : ℝ) ≤ (h : ℝ) := by exact_mod_cast hl'
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hp hZ)
      _ = (1 + (h : ℝ)) ^ 3 * SCPathCount.pcN1a d V G (bbList v N) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hcard : (B.card : ℝ) ≤ (d : ℝ) ^ h *
      ((1 + (h : ℝ)) ^ 3 * SCPathCount.pcN1a d V G (bbList v N)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    calc
      ∑ i ∈ B, (1 : ℝ) ≤ ∑ i ∈ B, (d : ℝ) ^ h * Walks.wd d (π i) := by
        apply sum_le_sum
        intro i hi
        have hiBad := hbad i hi
        have hle := (hj i hiBad).2.2.2.1
        have hπlen := (hπ i hi).2.1
        have hw : (d : ℝ) ^ G.dist (v i) (v (j i)) * Walks.wd d (π i) = 1 := by
          unfold Walks.wd
          rw [hπlen]
          simp only [Nat.add_sub_cancel, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
        calc
          (1 : ℝ) = (d : ℝ) ^ G.dist (v i) (v (j i)) * Walks.wd d (π i) := hw.symm
          _ ≤ (d : ℝ) ^ h * Walks.wd d (π i) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 hle) (Walks.wd_nonneg d _)
      _ = (d : ℝ) ^ h * ∑ i ∈ B, Walks.wd d (π i) := by rw [Finset.mul_sum]
      _ ≤ (d : ℝ) ^ h * ∑ l ∈ range (h + 1), SCPathCount.pairLen G d (bbList v N) l :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (d : ℝ) ^ h *
          ((1 + (h : ℝ)) ^ 3 * SCPathCount.pcN1a d V G (bbList v N)) :=
        mul_le_mul_of_nonneg_left hsumN1 (by positivity)
  change (B.card : ℝ) ≤ 1 * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
    SCPathCount.pcN1a d V G (bbList v N)
  have hA : (1 + (h : ℝ)) ^ 3 ≤ (1 + (h : ℝ)) ^ 6 := by
    apply pow_le_pow_right₀ (by
      have e : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      linarith : (1 : ℝ) ≤ 1 + (h : ℝ))
    omega
  have hD : (d : ℝ) ^ h ≤ (d : ℝ) ^ (2 * h + 1) := pow_le_pow_right₀ hd1 (by omega)
  have hprod : (d : ℝ) ^ h * (1 + (h : ℝ)) ^ 3 ≤
      (d : ℝ) ^ (2 * h + 1) * (1 + (h : ℝ)) ^ 6 :=
    mul_le_mul hD hA (by positivity) (by positivity)
  calc
    (B.card : ℝ) ≤ ((d : ℝ) ^ h * (1 + (h : ℝ)) ^ 3) *
        SCPathCount.pcN1a d V G (bbList v N) := by
      convert hcard using 1
      all_goals ring
    _ ≤ ((d : ℝ) ^ (2 * h + 1) * (1 + (h : ℝ)) ^ 6) *
        SCPathCount.pcN1a d V G (bbList v N) := mul_le_mul_of_nonneg_right hprod hZ
    _ = 1 * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) *
        SCPathCount.pcN1a d V G (bbList v N) := by ring

end CritFPTAS.SCLevels.N
