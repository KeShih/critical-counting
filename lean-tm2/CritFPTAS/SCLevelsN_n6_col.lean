import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCPathCountN_n1_core_len

noncomputable section

open Finset

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels

/-- A failed cap test at radius `n` forces `aMinus ≤ n`. -/
private lemma not_capTest_of_aMinus {V : Type} (G : SimpleGraph V) (v : ℕ → V) (i n : ℕ)
    (hn : 1 ≤ n) (hlt : (n : ℕ∞) < SC.Phi.Geo3.aMinus G v i) :
    ¬ SC.Phi.Geo3.capTestM G v i n := by
  classical
  intro hp
  have hex : ∃ r, 1 ≤ r ∧ SC.Phi.Geo3.capTestM G v i r := ⟨n, hn, hp⟩
  unfold SC.Phi.Geo3.aMinus SC.Phi.Geo3.aOf at hlt
  rw [dif_pos hex] at hlt
  have hfind : (Nat.find hex : ℕ∞) ≤ n := by
    exact_mod_cast Nat.find_le (h := hex) ⟨hn, hp⟩
  exact (not_le_of_gt hlt) hfind

/-- The length-`h` prefix of a length-`r` arm is an arm. -/
private lemma take_mem_arms {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) {i h r : ℕ} {A : List V}
    (hA : A ∈ arms G v i r) (hr : h ≤ r) : A.take (h + 1) ∈ arms G v i h := by
  obtain ⟨⟨hhead, hnd, hchain, havoid⟩, hlen⟩ := (mem_arms G).1 hA
  apply (mem_arms G).2
  refine ⟨⟨?_, hnd.take, hchain.take _, ?_⟩, ?_⟩
  · rw [List.head?_take, if_neg (by omega)]
    exact hhead
  · intro hi
    by_cases hh : h = 0
    · subst h
      simp
    · rw [List.getElem?_take_of_lt (by omega)]
      exact havoid hi
  · simp only [List.length_take, hlen]
    omega

/-- The last vertex of the length-`h` prefix is the first vertex of the suffix. -/
private lemma getLast_take {V : Type} {A : List V} {h : ℕ} (hlt : h < A.length) :
    (A.take (h + 1)).getLast? = (A.drop h).head? := by
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega),
    Nat.add_sub_cancel, List.getElem?_take_of_lt (Nat.lt_succ_self h), List.head?_drop]

/-- Two simple paths with the same endpoints inside an acyclic induced subgraph coincide. -/
private lemma eq_of_nodup_chain_in_acyclic {V : Type} {G : SimpleGraph V} {s : Set V}
    (hacyc : (G.induce s).IsAcyclic) {A B : List V} (hA0 : A ≠ []) (hB0 : B ≠ [])
    (hAnd : A.Nodup) (hBnd : B.Nodup) (hAch : A.IsChain G.Adj) (hBch : B.IsChain G.Adj)
    (hmemA : ∀ x ∈ A, x ∈ s) (hmemB : ∀ x ∈ B, x ∈ s)
    (hhead : A.head? = B.head?) (hlast : A.getLast? = B.getLast?) : A = B := by
  let a0 := SimpleGraph.Walk.ofSupport A hA0 hAch
  let b0 := SimpleGraph.Walk.ofSupport B hB0 hBch
  have haMem : ∀ x ∈ a0.support, x ∈ s := by simpa [a0] using hmemA
  have hbMem : ∀ x ∈ b0.support, x ∈ s := by simpa [b0] using hmemB
  let a := a0.induce s haMem
  let b := b0.induce s hbMem
  have haNd : a.support.Nodup := by
    dsimp [a]
    rw [SimpleGraph.Walk.support_induce]
    apply List.Nodup.of_map Subtype.val
    simpa [a0] using hAnd
  have hbNd : b.support.Nodup := by
    dsimp [b]
    rw [SimpleGraph.Walk.support_induce]
    apply List.Nodup.of_map Subtype.val
    simpa [b0] using hBnd
  have hstart : B.head hB0 = A.head hA0 := by
    rw [List.head?_eq_some_head hA0, List.head?_eq_some_head hB0] at hhead
    exact (Option.some.inj hhead).symm
  have hend : B.getLast hB0 = A.getLast hA0 := by
    rw [List.getLast?_eq_some_getLast hA0, List.getLast?_eq_some_getLast hB0] at hlast
    exact (Option.some.inj hlast).symm
  let bcopy : (G.induce s).Walk
      ⟨A.head hA0, haMem _ a0.start_mem_support⟩
      ⟨A.getLast hA0, haMem _ a0.end_mem_support⟩ :=
    b.copy (Subtype.ext hstart) (Subtype.ext hend)
  have hbCopyNd : bcopy.support.Nodup := by
    dsimp [bcopy]
    rw [SimpleGraph.Walk.support_copy]
    exact hbNd
  have hp : (⟨a, (SimpleGraph.Walk.isPath_def a).2 haNd⟩ : (G.induce s).Path _ _) =
      ⟨bcopy, (SimpleGraph.Walk.isPath_def bcopy).2 hbCopyNd⟩ :=
    (hacyc.subsingleton_path _ _).elim _ _
  have hs := congrArg (fun p => p.1.support.map Subtype.val) hp
  simpa [a, b, bcopy, a0, b0, SimpleGraph.Walk.support_map] using hs

/-- At a pivot passing the cap test, an arm of length `h` is determined by its endpoint. -/
private lemma arm_unique_of_aMinus {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) {i h : ℕ}
    (ham : ((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v i)
    {A B : List V} (hA : A ∈ arms G v i h) (hB : B ∈ arms G v i h)
    (hlast : A.getLast? = B.getLast?) : A = B := by
  obtain ⟨⟨hAhead, hAnd, hAch, -⟩, hAlen⟩ := (mem_arms G).1 hA
  obtain ⟨⟨hBhead, hBnd, hBch, -⟩, hBlen⟩ := (mem_arms G).1 hB
  by_cases hh : h = 0
  · subst h
    rcases A with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hAlen
    rcases B with _ | ⟨c, _ | ⟨d, u⟩⟩ <;> simp at hBlen
    simp only [List.head?_cons, Option.some.injEq] at hAhead hBhead
    subst a
    subst c
    rfl
  have hlt : ((2 * h : ℕ) : ℕ∞) < SC.Phi.Geo3.aMinus G v i :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * h < 2 * h + 1)) ham
  have hnot := not_capTest_of_aMinus G v i (2 * h) (by omega) hlt
  have hacyc : (G.induce (SC.Phi.Geo3.ballLv G (v i) (2 * h))).IsAcyclic := by
    by_contra hc
    exact hnot (Or.inl hc)
  have hA0 : A ≠ [] := by intro h; subst h; simp at hAlen
  have hB0 : B ≠ [] := by intro h; subst h; simp at hBlen
  apply eq_of_nodup_chain_in_acyclic hacyc hA0 hB0 hAnd hBnd hAch hBch
  · intro u hu
    let w := SimpleGraph.Walk.ofSupport A hA0 hAch
    have hu' : u ∈ w.support := by simpa [w] using hu
    have hstart : A.head hA0 = v i := by
      rw [List.head?_eq_some_head hA0] at hAhead
      exact Option.some.inj hAhead
    change G.edist (v i) u ≤ ((2 * h : ℕ) : ℕ∞)
    calc G.edist (v i) u = G.edist (A.head hA0) u := by rw [hstart]
      _ ≤ ((w.takeUntil u hu').length : ℕ∞) := SimpleGraph.edist_le _
      _ ≤ (w.length : ℕ∞) := by exact_mod_cast w.length_takeUntil_le_length hu'
      _ ≤ ((2 * h : ℕ) : ℕ∞) := by
        rw [show w.length = A.length - 1 from SimpleGraph.Walk.length_ofSupport hA0 hAch]
        exact_mod_cast (by omega : A.length - 1 ≤ 2 * h)
  · intro u hu
    let w := SimpleGraph.Walk.ofSupport B hB0 hBch
    have hu' : u ∈ w.support := by simpa [w] using hu
    have hstart : B.head hB0 = v i := by
      rw [List.head?_eq_some_head hB0] at hBhead
      exact Option.some.inj hBhead
    change G.edist (v i) u ≤ ((2 * h : ℕ) : ℕ∞)
    calc G.edist (v i) u = G.edist (B.head hB0) u := by rw [hstart]
      _ ≤ ((w.takeUntil u hu').length : ℕ∞) := SimpleGraph.edist_le _
      _ ≤ (w.length : ℕ∞) := by exact_mod_cast w.length_takeUntil_le_length hu'
      _ ≤ ((2 * h : ℕ) : ℕ∞) := by
        rw [show w.length = B.length - 1 from SimpleGraph.Walk.length_ofSupport hB0 hBch]
        exact_mod_cast (by omega : B.length - 1 ≤ 2 * h)
  · exact hAhead.trans hBhead.symm
  · exact hlast

/-- **[N6-COL]** (`levels.md:62`; `N6ColStmt`). -/
theorem n6_col_proof {d : ℕ} (hd : 2 ≤ d) (hNce : N6NceStmt d) : N6ColStmt d := by
  classical
  intro V _ _ G _ hdeg v N hbb h J hJ r hr z
  let S : Finset (Σ _ : ℕ, List V) := J.sigma fun i =>
    (arms G v i r).filter (fun A => A.getLast? = some z)
  let T : Finset (List V) := (Walks.pfrom G z).filter (fun A => A.length = (r - h) + 1)
  let φ : (Σ _ : ℕ, List V) → List V := fun x => (x.2.drop h).reverse
  have hmap : ∀ x ∈ S, φ x ∈ T := by
    rintro ⟨i, A⟩ hx
    simp only [S, mem_sigma, mem_filter] at hx
    obtain ⟨hi, hA, hz⟩ := hx
    obtain ⟨⟨hhead, hnd, hchain, -⟩, hlen⟩ := (mem_arms G).1 hA
    apply mem_filter.2
    constructor
    · apply Walks.mem_pfrom.2
      refine ⟨?_, List.nodup_reverse.2 hnd.drop,
        List.isChain_reverse.2 ((hchain.drop h).imp fun _ _ hadj => hadj.symm)⟩
      change ((A.drop h).reverse).head? = some z
      rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega)]
      exact hz
    · simp only [φ, List.length_reverse, List.length_drop, hlen]
      omega
  have hinj : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y := by
    rintro ⟨i, A⟩ hx ⟨j, B⟩ hy heq
    simp only [S, mem_sigma, mem_filter] at hx hy
    obtain ⟨hi, hA, hzA⟩ := hx
    obtain ⟨hj, hB, hzB⟩ := hy
    have hAlen := ((mem_arms G).1 hA).2
    have hBlen := ((mem_arms G).1 hB).2
    have hdrop : A.drop h = B.drop h := List.reverse_injective heq
    have hprefA := take_mem_arms G v hA hr
    have hprefB := take_mem_arms G v hB hr
    have hlast : (A.take (h + 1)).getLast? = (B.take (h + 1)).getLast? := by
      rw [getLast_take (by omega), getLast_take (by omega), hdrop]
    have hij : i = j := by
      by_contra hne
      have hcommon := hNce V G hdeg v N hbb h i j (hJ i hi).1 (hJ j hj).1 hne
        (hJ i hi).2 (hJ j hj).2 (A.take (h + 1)) hprefA (B.take (h + 1)) hprefB
      exact hcommon hlast
    subst j
    have hpref : A.take (h + 1) = B.take (h + 1) :=
      arm_unique_of_aMinus G v (hJ i hi).2 hprefA hprefB hlast
    have htake : A.take h = B.take h := by
      have ht := congrArg (List.take h) hpref
      simpa [List.take_take] using ht
    have hAB : A = B := by
      calc A = A.take h ++ A.drop h := (List.take_append_drop h A).symm
        _ = B.take h ++ B.drop h := by rw [htake, hdrop]
        _ = B := List.take_append_drop h B
    subst B
    rfl
  have hsum : ∑ x ∈ S, ((d : ℝ)⁻¹) ^ r ≤
      ∑ A ∈ T, ((d : ℝ)⁻¹) ^ h * Walks.wd d A := by
    apply Walks.sum_le_of_inj φ (fun A _ => mul_nonneg (by positivity) (Walks.wd_nonneg d A))
      hmap hinj
    rintro ⟨i, A⟩ hx
    simp only [S, mem_sigma, mem_filter] at hx
    have hlen := ((mem_arms G).1 hx.2.1).2
    simp only [φ, Walks.wd, List.length_reverse, List.length_drop, hlen]
    rw [← pow_add, show h + (r + 1 - h - 1) = r by omega]
  calc ∑ i ∈ J, armT G d v i r z = ∑ x ∈ S, ((d : ℝ)⁻¹) ^ r := by
        simp only [S, Finset.sum_sigma]
        simp [armT]
    _ ≤ ∑ A ∈ T, ((d : ℝ)⁻¹) ^ h * Walks.wd d A := hsum
    _ = ((d : ℝ)⁻¹) ^ h * ∑ A ∈ T, Walks.wd d A := by rw [Finset.mul_sum]
    _ ≤ ((d : ℝ)⁻¹) ^ h * (((d : ℝ) + 1) / d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact SCPathCount.N1CAAux.sum_pfrom_len_le (V := V) (G := G) (d := d)
        (by omega) hdeg z (r - h)
    _ = ((d : ℝ) + 1) / d * ((d : ℝ)⁻¹) ^ h := by ring

end CritFPTAS.SCLevels.N
