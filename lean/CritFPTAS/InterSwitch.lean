import CritFPTAS.InterWalk

/-!
# Lemma 3 of `intersection.md` (`lem:switch`): the switch sum

`Σ_{P,Q} w(P) w(Q) 2^{s} = Σ_{(P,Q,S) ∈ 𝒯} w(P) w(Q) 2^{-a}` (`N(M)` single-circuit switch sets,
`Skel.numCircuits_switch_eq_one_iff`), and grouping by the output `O = Φ(P,Q,S) = (A,B,ε)`:
all preimages have the same `a` and there are at most `2^a` of them (Proposition R, `propR`),
`w(P) w(Q) = d^{-|A|-|B|}` (`output_length`), and `A`, `B` are nonbacktracking walks
(`isNBW_output_fst/snd`, the turn argument (R0) of `C1-intersection.md`). The total mass of pairs
of nonbacktracking walks of length `≤ 2n` is polynomial (`sum_nbw_le`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.IntersectionBound

open CritFPTAS.Intersection Finset

section Chains

variable {V : Type*}

theorem isChain_adj_of_edges (G : SimpleGraph V) :
    ∀ {l : List V}, (∀ e ∈ edgesL l, e ∈ G.edgeSet) → l.IsChain G.Adj
  | [], _ => List.IsChain.nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons]
    rw [edgesL_cons_cons] at h
    exact ⟨h _ List.mem_cons_self,
      isChain_adj_of_edges G (fun e he => h e (List.mem_cons_of_mem _ he))⟩

theorem edges_of_isChain_adj (G : SimpleGraph V) :
    ∀ {l : List V}, l.IsChain G.Adj → ∀ e ∈ edgesL l, e ∈ G.edgeSet
  | [], _ => by simp [edgesL_nil]
  | [_], _ => by simp [edgesL_single]
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    intro e he
    rw [edgesL_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact edges_of_isChain_adj G h.2 e he

theorem isNBW_of_chains (G : SimpleGraph V) :
    ∀ {l : List V}, l ≠ [] → l.IsChain G.Adj → (edgesL l).IsChain (· ≠ ·) → IsNBW G l
  | [], h, _, _ => absurd rfl h
  | [_], _, _, _ => trivial
  | [_, _], _, h, _ => List.isChain_pair.1 h
  | a :: b :: c :: l, _, h, he => by
    rw [List.isChain_cons_cons] at h
    rw [edgesL_cons_cons, edgesL_cons_cons, List.isChain_cons_cons] at he
    have hbc := (List.isChain_cons_cons.1 h.2).1
    refine ⟨h.1, ?_, ?_⟩
    · intro hac
      subst hac
      exact he.1 (Sym2.eq_swap)
    · apply isNBW_of_chains G (by simp) h.2
      rw [edgesL_cons_cons]
      exact he.2

/-- The edges of a glued run decomposition with simple segments have no immediate repetition. -/
theorem RunDec.edges_chain_ne {D : Sym2 V → Prop} {ws : List (List V)} (h : RunDec D ws)
    (hw : ∀ w ∈ ws, w.Nodup) : (edgesL (glue ws)).IsChain (· ≠ ·) := by
  induction h with
  | single w _ _ =>
    rw [glue_single]
    exact List.Pairwise.isChain (edgesL_nodup (hw w List.mem_cons_self))
  | cons w m ws hw0 hwD hm hmD hj1 hj2 hint hr ih =>
    rw [glue_cons_cons_edges w m ws hw0 hm hj1 hj2 hr.ne_nil]
    have hmne : edgesL m ≠ [] := by
      intro h; have := length_edgesL m; rw [h] at this; simp at this; omega
    have hcw : (edgesL w).IsChain (· ≠ ·) :=
      List.Pairwise.isChain (edgesL_nodup (hw w List.mem_cons_self))
    have hcm : (edgesL m).IsChain (· ≠ ·) :=
      List.Pairwise.isChain (edgesL_nodup (hw m (by simp)))
    have hcg := ih (fun u hu => hw u (by simp [hu]))
    apply List.IsChain.append hcw
    · apply List.IsChain.append hcm hcg
      intro x hx y hy he
      subst he
      exact hr.edges_head hint x hy (hmD x (List.mem_of_getLast? hx))
    · intro x hx y hy he
      subst he
      rw [List.head?_append_of_ne_nil _ hmne] at hy
      exact hwD x (List.mem_of_getLast? hx) (hmD x (List.mem_of_mem_head? hy))

theorem splitAtLink_mem : ∀ (T : List (List V × Conn V)),
    (∀ w ∈ (splitAtLink T).1, ∃ t ∈ T, w = t.1 ∨ t.2 = .mark w) ∧
      ∀ t ∈ (splitAtLink T).2.2, t ∈ T
  | [] => by simp [splitAtLink]
  | (w, c) :: T => by
    have ih := splitAtLink_mem T
    cases c with
    | mark m =>
      simp only [splitAtLink]
      refine ⟨?_, fun t ht => List.mem_cons_of_mem _ (ih.2 t ht)⟩
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact ⟨(u, .mark m), List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨(w, .mark u), List.mem_cons_self, Or.inr rfl⟩
      · obtain ⟨t, ht, h⟩ := ih.1 u hu
        exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    | link2 b =>
      simp only [splitAtLink]
      refine ⟨fun u hu => ?_, fun t ht => List.mem_cons_of_mem _ ht⟩
      simp only [List.mem_singleton] at hu
      exact ⟨_, List.mem_cons_self, Or.inl hu⟩
    | link1 =>
      simp only [splitAtLink]
      refine ⟨fun u hu => ?_, fun t ht => List.mem_cons_of_mem _ ht⟩
      simp only [List.mem_singleton] at hu
      exact ⟨_, List.mem_cons_self, Or.inl hu⟩

end Chains

section Tokens

variable {V : Type*} [DecidableEq V]

theorem tokens_nodup {dp : DPair V} (S : Finset (Fin dp.k)) (hv : dp.Valid) :
    ∀ t ∈ dp.tokens S, t.1.Nodup ∧ ∀ m, t.2 = .mark m → m.Nodup := by
  intro t ht
  obtain ⟨s, rfl⟩ := List.mem_ofFn.1 ht
  refine ⟨?_, fun m hm => ?_⟩
  · obtain ⟨c, n, hn⟩ := dp.sk.trace (switchT S) s
    simp only
    have hpc : (dp.pc c ⟨n / 2, by omega⟩).Nodup := by
      apply glue_mem_nodup _ (hv.segs_ne_nil c) (hv.segs_consec c) (hv.nodup c)
      have := dp.seg_even c (n / 2) (by omega)
      rw [← this]
      exact List.mem_ofFn.2 ⟨_, rfl⟩
    rw [DPair.pieceAt_eq]
    split_ifs
    · exact hpc
    · exact List.nodup_reverse.2 hpc
  · obtain ⟨i, e, c, -, rfl⟩ := DPair.connAt_mark hm
    unfold DPair.markFrom
    split_ifs
    · exact List.nodup_reverse.2 (hv.mrk_nodup i)
    · exact hv.mrk_nodup i

/-- **(R0)**: the outputs `A`, `B` of a good triple of `G`-paths are nonbacktracking walks. -/
theorem isNBW_output (G : SimpleGraph V) (x : SwitchTriple V) (hx : x.Good)
    (hP : x.1.1.IsChain G.Adj) (hQ : x.1.2.IsChain G.Adj) :
    IsNBW G x.Φ.1 ∧ IsNBW G x.Φ.2.1 := by
  obtain ⟨⟨hv, hjP, hjQ⟩, h1⟩ := hx
  set dp := decomp x.1.1 x.1.2 with hdp
  set T := dp.tokens x.2 with hT
  have hok : TokOK dp.markEdge T := hv.tokens_tokOK x.2 h1
  have hb : TwoBlocks T := DPair.tokens_twoBlocks x.2 h1
  have hTne : T ≠ [] := by
    intro h; have := DPair.tokens_length (dp := dp) x.2; rw [← hT, h] at this; simp at this
  have hΦ : x.Φ = outOf T := rfl
  obtain ⟨hr1, -, -, htl1, -⟩ := splitAtLink_spec T hok hTne
  have hR := hb.2.1
  obtain ⟨hr2, -, -, -, -⟩ := splitAtLink_spec _ (htl1 hR) hR
  have hnd := tokens_nodup x.2 hv
  have hseg1 : ∀ w ∈ (splitAtLink T).1, w.Nodup := by
    intro w hw
    obtain ⟨t, ht, h⟩ := (splitAtLink_mem T).1 w hw
    rcases h with rfl | h
    · exact (hnd t ht).1
    · exact (hnd t ht).2 w h
  have hseg2 : ∀ w ∈ (splitAtLink (splitAtLink T).2.2).1, w.Nodup := by
    intro w hw
    obtain ⟨t, ht, h⟩ := (splitAtLink_mem _).1 w hw
    have ht' := (splitAtLink_mem T).2 t ht
    rcases h with rfl | h
    · exact (hnd t ht').1
    · exact (hnd t ht').2 w h
  -- every output edge is an edge of `P` or `Q`
  have hedge : ∀ e ∈ edgesL x.Φ.1 ++ edgesL x.Φ.2.1, e ∈ G.edgeSet := by
    intro e he
    have := (output_edges_perm x ⟨⟨hv, hjP, hjQ⟩, h1⟩).subset he
    rcases List.mem_append.1 this with h | h
    · exact edges_of_isChain_adj G hP e h
    · exact edges_of_isChain_adj G hQ e h
  refine ⟨?_, ?_⟩
  · apply isNBW_of_chains G
    · rw [hΦ]; exact hr1.ne_nil
    · exact isChain_adj_of_edges G (fun e he => hedge e (List.mem_append_left _ he))
    · rw [hΦ]; exact RunDec.edges_chain_ne hr1 hseg1
  · apply isNBW_of_chains G
    · rw [hΦ]; exact hr2.ne_nil
    · exact isChain_adj_of_edges G (fun e he => hedge e (List.mem_append_right _ he))
    · rw [hΦ]; exact RunDec.edges_chain_ne hr2 hseg2

end Tokens

section Sum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The switch sets of `(P, Q)` with a single circuit (`det M[S,S] = 1`). -/
noncomputable def goodS (P Q : List V) : Finset (Finset (Fin (decomp P Q).k)) :=
  univ.filter (fun S : Finset (Fin (decomp P Q).k) =>
    Matrix.det ((decomp P Q).sk.M.submatrix (Subtype.val : S → Fin _) (Subtype.val : S → Fin _)) = 1)

theorem finite_nbw (L : ℕ) : {A : List V | IsNBW G A ∧ plen A ≤ L}.Finite := by
  apply (List.finite_length_le V (L + 1)).subset
  intro A hA
  simp only [Set.mem_ofPred_eq] at hA ⊢
  unfold plen at hA
  omega

/-- **Lemma 3**, explicit form: `Σ_{P,Q} w(P) w(Q) 2^s ≤ 2 (n + n² (2n+1))²`. -/
theorem lemma3_core {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q * twoPowS P Q ≤
      2 * ((Fintype.card V : ℝ) + (Fintype.card V : ℝ) ^ 2 * (2 * Fintype.card V + 1)) ^ 2 := by
  set n := Fintype.card V with hn
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  let X : Finset (SwitchTriple V) := Finset.sigma (spaths G ×ˢ spaths G) (fun pq => goodS pq.1 pq.2)
  let f : SwitchTriple V → ℝ := fun x => wt d x.1.1 * wt d x.1.2 / 2 ^ x.a
  have step1 : ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q * twoPowS P Q = ∑ x ∈ X, f x := by
    rw [show ∑ x ∈ X, f x = ∑ pq ∈ spaths G ×ˢ spaths G, ∑ S ∈ goodS pq.1 pq.2, f ⟨pq, S⟩ from
      Finset.sum_sigma _ _ _, sum_product]
    refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
    simp only [f, sum_const, nsmul_eq_mul, twoPowS, Nm, goodS, SwitchTriple.a]
    ring
  have hgood : ∀ x ∈ X, x.Good ∧ IsSPath G x.1.1 ∧ IsSPath G x.1.2 := by
    rintro ⟨⟨P, Q⟩, S⟩ hx
    obtain ⟨hpq, hS⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hP, hQ⟩ := mem_product.1 hpq
    rw [mem_spaths] at hP hQ
    have hdet := (mem_filter.1 hS).2
    refine ⟨(good_iff _).2 ⟨hP.1, hQ.1, hP.2.1, hQ.2.1, ?_⟩, hP, hQ⟩
    exact ((decomp P Q).sk.numCircuits_switch_eq_one_iff S).2 hdet
  set W := (finite_nbw G (2 * n)).toFinset with hW
  have hmaps : ∀ x ∈ X, x.Φ ∈ W ×ˢ (W ×ˢ (univ : Finset Bool)) := by
    intro x hx
    obtain ⟨hg, hP, hQ⟩ := hgood x hx
    obtain ⟨hA, hB⟩ := isNBW_output G x hg hP.2.2 hQ.2.2
    have hlen := output_length x hg
    have h1 := hP.2.1.length_le_card
    have h2 := hQ.2.1.length_le_card
    simp only [mem_product, hW, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_univ, and_true]
    unfold plen
    refine ⟨⟨hA, ?_⟩, hB, ?_⟩ <;> omega
  have step2 : ∑ x ∈ X, f x ≤ ∑ O ∈ X.image SwitchTriple.Φ,
      ((d : ℝ)⁻¹) ^ (plen O.1 + plen O.2.1) := by
    rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem SwitchTriple.Φ hx)]
    refine sum_le_sum fun O hO => ?_
    obtain ⟨a₀, ha, hfin, hcard⟩ := propR O
    have hf : ∀ x ∈ X.filter (fun x => x.Φ = O),
        f x = ((d : ℝ)⁻¹) ^ (plen O.1 + plen O.2.1) / 2 ^ a₀ := by
      intro x hx
      obtain ⟨hxX, hxO⟩ := mem_filter.1 hx
      have hg := (hgood x hxX).1
      simp only [f, wt, ← pow_add, ha x hg hxO]
      have hlen := output_length x hg
      rw [hxO] at hlen
      unfold plen
      rw [hlen]
    rw [sum_congr rfl hf, sum_const, nsmul_eq_mul]
    have hc : (X.filter (fun x => x.Φ = O)).card ≤ 2 ^ a₀ := by
      refine le_trans ?_ hcard
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ hfin
      intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      exact ⟨(hgood x hx.1).1, hx.2⟩
    have hc' : ((X.filter (fun x => x.Φ = O)).card : ℝ) ≤ 2 ^ a₀ := by exact_mod_cast hc
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hc' (by positivity)
  have step3 : ∑ O ∈ X.image SwitchTriple.Φ, ((d : ℝ)⁻¹) ^ (plen O.1 + plen O.2.1) ≤
      ∑ O ∈ W ×ˢ (W ×ˢ (univ : Finset Bool)), ((d : ℝ)⁻¹) ^ (plen O.1 + plen O.2.1) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro O hO
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hO
      exact hmaps x hx
    · intro O _ _; positivity
  have step4 : ∑ O ∈ W ×ˢ (W ×ˢ (univ : Finset Bool)), ((d : ℝ)⁻¹) ^ (plen O.1 + plen O.2.1) =
      2 * (∑ A ∈ W, ((d : ℝ)⁻¹) ^ plen A) ^ 2 := by
    calc ∑ O ∈ W ×ˢ (W ×ˢ (univ : Finset Bool)), ((d : ℝ)⁻¹) ^ (plen O.1 + plen O.2.1)
        = ∑ A ∈ W, ∑ B ∈ W, 2 * (((d : ℝ)⁻¹) ^ plen A * ((d : ℝ)⁻¹) ^ plen B) := by
          rw [sum_product]
          refine sum_congr rfl fun A _ => ?_
          rw [sum_product]
          refine sum_congr rfl fun B _ => ?_
          simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, pow_add]
          push_cast; ring
      _ = 2 * (∑ A ∈ W, ((d : ℝ)⁻¹) ^ plen A) ^ 2 := by
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun A _ => by rw [mul_sum]
  have step5 := sum_nbw_le (G := G) hd hdeg W (2 * n) (fun A hA => by
    simpa [hW] using hA)
  have hS0 : 0 ≤ ∑ A ∈ W, ((d : ℝ)⁻¹) ^ plen A := sum_nonneg fun A _ => by positivity
  rw [step1]
  refine le_trans step2 (le_trans step3 (le_of_eq_of_le step4 ?_))
  have : ((2 * n : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [this] at step5
  gcongr

end Sum

theorem lemma3_poly (n : ℝ) (hn : 0 ≤ n) :
    2 * (n + n ^ 2 * (2 * n + 1)) ^ 2 ≤ 18 * (n + 1) ^ (18 : ℝ) := by
  have h1 : n + n ^ 2 * (2 * n + 1) ≤ 3 * (n + 1) ^ 3 := by nlinarith [sq_nonneg n, mul_nonneg hn (sq_nonneg n)]
  have h0 : 0 ≤ n + n ^ 2 * (2 * n + 1) := by positivity
  have h2 : (n + n ^ 2 * (2 * n + 1)) ^ 2 ≤ (3 * (n + 1) ^ 3) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (n + 1) ^ 6 ≤ (n + 1) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : (n + 1) ^ (18 : ℝ) = (n + 1) ^ (18 : ℕ) := by exact_mod_cast Real.rpow_natCast (n + 1) 18
  have h5 : (3 * (n + 1) ^ 3) ^ 2 = 9 * (n + 1) ^ 6 := by ring
  rw [h4]
  nlinarith

/-- **Lemma 3** (`lem:switch`) with `C = 18`. -/
theorem lemma3_gen (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q * twoPowS P Q ≤
        C * ((Fintype.card V : ℝ) + 1) ^ C :=
  ⟨18, by norm_num, fun V _ _ G _ hdeg =>
    (lemma3_core G (by omega) hdeg).trans (lemma3_poly _ (Nat.cast_nonneg _))⟩

end CritFPTAS.IntersectionBound
