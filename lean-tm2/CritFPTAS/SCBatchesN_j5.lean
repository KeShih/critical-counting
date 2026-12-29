import CritFPTAS.SCBatchesStmts

/-!
# SC-BATCHES node [J5] `j5`: proof (the frozen type `J5Stmt`)

Source: `proof/batches.md:62-66`. Inputs: `[J3]` (`J3Stmt d`).
Iterates (J3) over the full injective forward tree of a live batch using tree-region
induction (`retInt`/`bInt`) and prefix-determinedness of `bInt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Section 1: Batch partition and `batAt` / `batOf` arithmetic -/

private def BatChain : ℕ → ℕ → List Bat → Prop
  | a, b, [] => a = b
  | a, b, B :: rest => B.start = a ∧ 1 ≤ B.len ∧ BatChain (a + B.len) b rest

private lemma batChain_append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h₁ : BatChain a b L₁) (h₂ : BatChain b c L₂) : BatChain a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simpa [BatChain] using h₁ ▸ h₂
  | cons B rest ih =>
    obtain ⟨hs, hl, hr⟩ := h₁
    exact ⟨hs, hl, ih hr⟩

private lemma batChain_mem_start_ge {a b : ℕ} {L : List Bat} (h : BatChain a b L) :
    ∀ B ∈ L, a ≤ B.start := by
  induction L generalizing a with
  | nil => simp
  | cons B rest ih =>
    obtain ⟨hs, hl, hr⟩ := h
    intro B' hB'
    rcases List.mem_cons.1 hB' with rfl | hmem
    · omega
    · have := ih hr B' hmem; omega

private lemma batChain_get_len_pos {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) {k : ℕ} (hk : k < L.length) : 1 ≤ (L.getD k dB).len := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons B rest ih =>
    obtain ⟨_, hl, hr⟩ := h
    cases k with
    | zero => simpa using hl
    | succ k' => exact ih hr (by simpa using hk)

private lemma batChain_get_start_zero {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) (hpos : 0 < L.length) : (L.getD 0 dB).start = a := by
  cases L with
  | nil => simp at hpos
  | cons B rest => simpa using h.1

private lemma batChain_get_start_succ {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) {k : ℕ} (hk : k + 1 < L.length) :
    (L.getD k dB).start + (L.getD k dB).len = (L.getD (k + 1) dB).start := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons B rest ih =>
    obtain ⟨hs, _, hr⟩ := h
    cases k with
    | zero =>
      cases rest with
      | nil => simp at hk
      | cons B' rest' => simpa [hs] using hr.1.symm
    | succ k' => exact ih hr (by simpa using hk)

private lemma batChain_get_start_le {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ < L.length) :
    (L.getD k₁ dB).start ≤ (L.getD k₂ dB).start := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hstep := batChain_get_start_succ h dB hk₂
      omega

private lemma batChain_get_end_le {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ < L.length) :
    (L.getD k₁ dB).start + (L.getD k₁ dB).len ≤ (L.getD k₂ dB).start := by
  have h1 := batChain_get_start_succ h dB (by omega : k₁ + 1 < L.length)
  have h2 := batChain_get_start_le h dB (by omega : k₁ + 1 ≤ k₂) hk₂
  omega

private lemma batChain_filter_len {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) {k s : ℕ} (hk : k < L.length)
    (hs1 : (L.getD k dB).start ≤ s) (hs2 : s < (L.getD k dB).start + (L.getD k dB).len) :
    (L.filter (fun B => decide (B.start ≤ s))).length = k + 1 := by
  induction L generalizing a k with
  | nil => simp at hk
  | cons B rest ih =>
    obtain ⟨hs, hl, hr⟩ := h
    cases k with
    | zero =>
      simp only [List.getD_cons_zero] at hs1 hs2
      have hnil : rest.filter (fun B' => decide (B'.start ≤ s)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro B' hB'
        have := batChain_mem_start_ge hr B' hB'
        simp only [decide_eq_true_eq]; omega
      simp [hs1, hnil]
    | succ k' =>
      simp only [List.getD_cons_succ] at hs1 hs2
      have hge : a + B.len ≤ (rest.getD k' dB).start := by
        have hmem : rest.getD k' dB ∈ rest := by
          have hk' : k' < rest.length := by simpa using hk
          rw [List.getD_eq_getElem _ _ hk']
          exact List.getElem_mem hk'
        exact batChain_mem_start_ge hr _ hmem
      have hBs : B.start ≤ s := by omega
      have hrec := ih hr (by simpa using hk) hs1 hs2
      simp [hBs, hrec]

private lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  simp [blkStart]

private lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have e : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then θ.1 h' else 0) =
        (if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases h1 : h'.1 < h.1
    · have hne : h' ≠ h := fun he => by subst he; omega
      have h2 : h'.1 < h.1 + 1 := by omega
      simp [h1, h2, hne]
    · by_cases h2 : h' = h
      · subst h2; simp
      · have h3 : ¬ h'.1 < h.1 + 1 := by
          have : h'.1 ≠ h.1 := fun he => h2 (Fin.ext he)
          omega
        simp [h1, h2, h3]
  calc ∑ h' : Fin K, (if h'.1 < h.1 + 1 then θ.1 h' else 0)
      = ∑ h' : Fin K, ((if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0)) :=
        Finset.sum_congr rfl fun h' _ => e h'
    _ = ∑ h' : Fin K, (if h'.1 < h.1 then θ.1 h' else 0) +
          ∑ h' : Fin K, (if h' = h then θ.1 h' else 0) := Finset.sum_add_distrib
    _ = _ := by simp

private lemma batChain_range_aux {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) (h : Fin K) :
    ∀ (n b0 rem : ℕ), rem = θ.1 h - b0 * R → n = nbIn R rem →
      BatChain (blkStart θ h + b0 * R) (blkStart θ h + b0 * R + rem)
        ((List.range n).map (fun j =>
          ⟨h, blkStart θ h + (b0 + j) * R, min R (θ.1 h - (b0 + j) * R),
            depAt θ R h (b0 + j), decide (b0 + j + 1 = nbIn R (θ.1 h))⟩))
  | 0, b0, rem, hrem, hn => by
    have hrem0 : rem = 0 := by
      by_contra hne
      have hpos : 1 ≤ rem := Nat.pos_of_ne_zero hne
      have : 1 ≤ nbIn R rem := by
        unfold nbIn
        exact Nat.div_pos (by omega) (by omega)
      omega
    simp [BatChain, hrem0]
  | n' + 1, b0, rem, hrem, hn => by
    have hrem_pos : 1 ≤ rem := by
      by_contra hle
      have h0 : rem = 0 := by omega
      have : nbIn R rem = 0 := by unfold nbIn; rw [h0]; exact Nat.div_eq_of_lt (by omega)
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨by simp, by simpa [← hrem] using le_min hR hrem_pos, ?_⟩
    by_cases hle : rem ≤ R
    · have hn0 : n' = 0 := by
        have h1 : nbIn R rem = 1 := by
          unfold nbIn
          have hdecomp : rem + R - 1 = R * 1 + (rem - 1) := by omega
          rw [hdecomp, Nat.mul_add_div (by omega : 0 < R), Nat.div_eq_of_lt (by omega)]
        omega
      subst hn0
      have hmin : min R (θ.1 h - b0 * R) = rem := by
        rw [← hrem]; exact min_eq_right hle
      simp [BatChain, hmin]
    · have hmin : min R (θ.1 h - (b0 + 0) * R) = R := by
        have : R ≤ rem := by omega
        simpa [← hrem] using min_eq_left this
      have hrem' : rem - R = θ.1 h - (b0 + 1) * R := by
        rw [Nat.add_mul, one_mul, ← Nat.sub_sub, ← hrem]
      have hn' : n' = nbIn R (rem - R) := by
        have hdiv : nbIn R rem = nbIn R (rem - R) + 1 := by
          unfold nbIn
          have e : rem + R - 1 = (rem - R + R - 1) + R := by omega
          rw [e, Nat.add_div_right _ (by omega : 0 < R)]
        omega
      have hrec := batChain_range_aux R hR θ h n' (b0 + 1) (rem - R) hrem' hn'
      have hs1 : blkStart θ h + b0 * R + min R (θ.1 h - (b0 + 0) * R) =
          blkStart θ h + (b0 + 1) * R := by
        rw [hmin]; ring
      have hs2 : blkStart θ h + (b0 + 1) * R + (rem - R) =
          blkStart θ h + b0 * R + rem := by omega
      rw [hs1, ← hs2]
      convert hrec using 2
      funext j
      dsimp
      rw [show b0 + j.succ = b0 + 1 + j by omega]

private lemma batChain_batches {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) :
    BatChain 0 (totLen θ) (batches R θ) := by
  have htake : ∀ m ≤ K, BatChain 0 (blkStart θ m)
      (((List.finRange K).take m).flatMap (fun h => (List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩))) := by
    intro m hm
    induction m with
    | zero => simp [BatChain, blkStart_zero]
    | succ m ih =>
      have hmK : m < K := by omega
      have htake_eq : (List.finRange K).take (m + 1) =
          (List.finRange K).take m ++ [⟨m, hmK⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hmK)]
        simp
      rw [htake_eq, List.flatMap_append, List.flatMap_singleton]
      refine batChain_append (ih (by omega)) ?_
      have hb := batChain_range_aux R hR θ ⟨m, hmK⟩ (nbIn R (θ.1 ⟨m, hmK⟩)) 0 (θ.1 ⟨m, hmK⟩)
        (by simp) rfl
      rw [blkStart_succ θ ⟨m, hmK⟩]
      simpa using hb
  have hK := htake K le_rfl
  rwa [List.take_of_length_le (by simp), ← totLen] at hK

private lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hbc := batChain_batches R hR θ
  have hpos : 1 ≤ (batAt R θ k).len := batChain_get_len_pos hbc _ hk
  have hmem : batAt R θ k ∈ batches R θ := by
    unfold batAt nBat at *
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  simp only [batches, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  obtain ⟨h, _, b, _, hB⟩ := hmem
  rw [← hB]
  refine ⟨by rw [hB]; exact hpos, min_le_left _ _, ?_⟩
  unfold depAt
  split_ifs with hb
  · simp only [parSet, mem_product, Fintype.mem_piFinset, depSet, mem_Icc] at hθ
    exact hθ.2 h ⟨b, hb⟩
  · dsimp; omega

private lemma batAt_start_zero {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (hpos : 0 < nBat R θ) : (batAt R θ 0).start = 0 :=
  batChain_get_start_zero (batChain_batches R hR θ) _ hpos

private lemma batAt_start_succ {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k : ℕ} (hk : k + 1 < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start :=
  batChain_get_start_succ (batChain_batches R hR θ) _ hk

private lemma batAt_start_le {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ < nBat R θ) :
    (batAt R θ k₁).start ≤ (batAt R θ k₂).start :=
  batChain_get_start_le (batChain_batches R hR θ) _ h12 hk₂

private lemma batAt_end_le {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ < nBat R θ) :
    (batAt R θ k₁).start + (batAt R θ k₁).len ≤ (batAt R θ k₂).start :=
  batChain_get_end_le (batChain_batches R hR θ) _ h12 hk₂

private lemma batOf_eq_of_mem {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k s : ℕ} (hk : k < nBat R θ)
    (hs1 : (batAt R θ k).start ≤ s) (hs2 : s < (batAt R θ k).start + (batAt R θ k).len) :
    batOf R θ s = k := by
  unfold batOf
  rw [batChain_filter_len (batChain_batches R hR θ) _ hk hs1 hs2]
  omega

/-! ## Section 2: Prefix-determinedness of `vtx`, `prd`, `retInt`, `bInt` -/

section prefix_det

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma getD_of_prefix {u u' : List V} (hpre : u <+: u') {s : ℕ} (hs : s < u.length)
    (dv : V) : u'.getD s dv = u.getD s dv := by
  obtain ⟨t, rfl⟩ := hpre
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hs,
    List.getElem_append_left hs]

private lemma vtx_of_prefix {x : V} {u u' : List V} (hpre : u <+: u') {s : ℕ}
    (hs : s < u.length) : vtx x u' s = vtx x u s :=
  getD_of_prefix hpre hs x

private lemma prd_of_prefix {a₀ : V} {u u' : List V} (hpre : u <+: u') {s : ℕ}
    (hs : s ≤ u.length) : prd a₀ u' s = prd a₀ u s := by
  unfold prd
  split_ifs with h0
  · rfl
  · exact getD_of_prefix hpre (by omega) a₀

private lemma retInt_of_prefix {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {k : ℕ} (hk : k < nBat R θ)
    (hpre : u <+: u') (hulen : (batAt R θ k).start < u.length) :
    retInt G R θ a₀ x u' k = retInt G R θ a₀ x u k := by
  unfold retInt
  refine Finset.biUnion_congr rfl fun k' hk' => ?_
  have hk'lt : k' < k := mem_range.1 hk'
  have hs_le : (batAt R θ k').start ≤ (batAt R θ k).start :=
    batAt_start_le R hR θ (le_of_lt hk'lt) hk
  have he_le : (batAt R θ k').start + (batAt R θ k').len ≤ (batAt R θ k).start :=
    batAt_end_le R hR θ hk'lt hk
  rw [prd_of_prefix hpre (by omega), vtx_of_prefix hpre (by omega),
    prd_of_prefix hpre (by omega), vtx_of_prefix hpre (by omega)]

private lemma bInt_of_prefix {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {k : ℕ} (hk : k < nBat R θ)
    (hpre : u <+: u') (hulen : (batAt R θ k).start < u.length) :
    bInt G R θ a₀ x u' k = bInt G R θ a₀ x u k := by
  unfold bInt
  rw [retInt_of_prefix G R hR θ hk hpre hulen,
    prd_of_prefix hpre (by omega), vtx_of_prefix hpre hulen]

end prefix_det

/-! ## Section 3: Path, `fwdPaths`, and tree-region lemmas -/

section tree_geom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma list_first_mem (S : Finset V) :
    ∀ {l : List V}, (∃ z ∈ l, z ∈ S) →
      ∃ A z B, l = A ++ z :: B ∧ z ∈ S ∧ ∀ w ∈ A, w ∉ S
  | [], ⟨_, hz, _⟩ => absurd hz (by simp)
  | b :: rest, h => by
    by_cases hb : b ∈ S
    · exact ⟨[], b, rest, rfl, hb, by simp⟩
    · obtain ⟨z, hz, hzS⟩ := h
      have hz' : z ∈ rest := by
        rcases List.mem_cons.1 hz with rfl | h1
        · exact absurd hzS hb
        · exact h1
      obtain ⟨A, z', B, h1, h2, h3⟩ := list_first_mem S ⟨z, hz', hzS⟩
      refine ⟨b :: A, z', B, by simp [h1], h2, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw'
      · exact hb
      · exact h3 w hw'

private lemma isChain_take {R : V → V → Prop} :
    ∀ {l : List V} (n : ℕ), l.IsChain R → (l.take n).IsChain R
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | [_], _ + 1, _ => by simp
  | a :: b :: rest, n + 1, h => by
    cases n with
    | zero => simp
    | succ m =>
      rw [List.isChain_cons_cons] at h
      simp only [List.take_succ_cons, List.isChain_cons_cons]
      exact ⟨h.1, isChain_take (m + 1) h.2⟩

private lemma isChain_drop {R : V → V → Prop} :
    ∀ {l : List V} (n : ℕ), l.IsChain R → (l.drop n).IsChain R
  | [], _, _ => by simp
  | l, 0, h => by simpa using h
  | _ :: rest, n + 1, h => isChain_drop n h.tail

private lemma isChain_adj_getElem {l : List V} (h : l.IsChain G.Adj) {i : ℕ}
    (hi : i + 1 < l.length) : G.Adj l[i] l[i + 1] := by
  exact List.isChain_iff_getElem.1 h i hi

private lemma getLastD_eq_getElem {l : List V} (hne : l ≠ []) (dv : V) :
    l.getLastD dv = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
  rw [List.getLastD_eq_getLast? , List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem]

private lemma mem_fwdPaths_iff {p v : V} {j : ℕ} {q : List V} :
    q ∈ SCLarge.fwdPaths G p v j ↔
      q.head? = some p ∧ q.Nodup ∧ q.IsChain G.Adj ∧ q.length = j + 2 ∧ q[1]? = some v := by
  unfold SCLarge.fwdPaths
  rw [mem_filter, Walks.mem_pfrom]
  tauto

private lemma fwdPaths_zero {p v : V} (hadj : G.Adj p v) : [p, v] ∈ SCLarge.fwdPaths G p v 0 := by
  rw [mem_fwdPaths_iff]
  exact ⟨rfl, List.nodup_cons.2 ⟨by simp [hadj.ne], List.nodup_singleton _⟩,
    List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩, rfl, rfl⟩

private lemma fwdPaths_ne_nil {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) : q ≠ [] :=
  Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq).1

private lemma fwdPaths_getLast_ne_head {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) : q.getLastD p ≠ p := by
  obtain ⟨hh, hnd, _, hlen, _⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  rw [getLastD_eq_getElem hne]
  have h0 : q[0]'(by omega) = p := by
    cases q with
    | nil => exact absurd rfl hne
    | cons a rest => simp at hh; exact hh
  intro heq
  rw [← h0] at heq
  have := (List.Nodup.getElem_inj_iff hnd).1 heq
  omega

private lemma fwdPaths_take {p v : V} {j i : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hi : i ≤ j) :
    q.take (i + 2) ∈ SCLarge.fwdPaths G p v i := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  rw [mem_fwdPaths_iff]
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), isChain_take (i + 2) hch,
    by rw [List.length_take]; omega, ?_⟩
  · cases q with
    | nil => simp at hh
    | cons a rest => simpa using hh
  · rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simpa using h1

private lemma fwdPaths_append {p v z : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hadj : G.Adj (q.getLastD p) z) (hz : z ∉ q) :
    q ++ [z] ∈ SCLarge.fwdPaths G p v (j + 1) := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  rw [mem_fwdPaths_iff]
  refine ⟨by rw [List.head?_append_of_ne_nil _ hne]; exact hh,
    List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun w hw w' hw' => by
      simp at hw'; subst hw'; exact fun he => hz (he ▸ hw)⟩,
    List.isChain_append.2 ⟨hch, List.isChain_singleton _, fun a ha b hb => by
      simp at hb; subst hb
      have hlast : a = q.getLastD p := ((Walks.getLastD_eq_iff hne).2 ha).symm
      rwa [hlast]⟩,
    by simp [hlen],
    by rw [List.getElem?_append_left (by omega : 1 < q.length)]; exact h1⟩

/-- Cycle-reversal contradiction under injectivity of `fwdPaths` up to depth `Dmax`. -/
private lemma fwdPaths_no_back_edge {p v z : V} {j i Dmax : ℕ} {q : List V}
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂)
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hjD : j ≤ Dmax)
    (hadj : G.Adj (q.getLastD p) z)
    (hi1 : 1 ≤ i) (hij : i < j)
    (hz : z = q[i]'(by have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; omega)) : False := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  -- `γ₁ = q.take (i + 2)` has depth `i` and ends at `q[i + 1]`.
  have hγ1 : q.take (i + 2) ∈ SCLarge.fwdPaths G p v i := fwdPaths_take G hq (le_of_lt hij)
  -- `γ₂ = q.take (i + 1) ++ (q.drop (i + 1)).reverse` has depth `j` and also ends at `q[i + 1]`.
  set A := q.take (i + 1) with hA
  set B := q.drop (i + 1) with hB
  have hqAB : A ++ B = q := List.take_append_drop (i + 1) q
  have hAlen : A.length = i + 1 := by rw [hA, List.length_take, hlen]; omega
  have hBlen : B.length = j + 1 - i := by rw [hB, List.length_drop, hlen]; omega
  have hAne : A ≠ [] := by intro he; rw [he] at hAlen; simp at hAlen
  have hBne : B ≠ [] := by intro he; rw [he] at hBlen; simp at hBlen; omega
  have hndAB : A.Nodup ∧ B.Nodup ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rw [← List.nodup_append, hqAB]; exact hnd
  have hγ2_nd : (A ++ B.reverse).Nodup := by
    rw [List.nodup_append]
    refine ⟨hndAB.1, List.nodup_reverse.2 hndAB.2.1, fun a ha b hb => ?_⟩
    exact hndAB.2.2 a ha b (List.mem_reverse.1 hb)
  have hAlast : A.getLast? = some z := by
    rw [List.getLast?_eq_some_getLast hAne, List.getLast_eq_getElem]
    congr 1
    trans A[i]'(by omega)
    · congr 1; omega
    · simp [hA, hz]
  have hBrev_head : B.reverse.head? = some (q.getLastD p) := by
    rw [List.head?_reverse]
    have : B.getLast? = q.getLast? := by
      rw [← hqAB, List.getLast?_append_of_ne_nil _ hBne]
    rw [this, (Walks.getLastD_eq_iff hne).1 rfl]
  have hγ2_ch : (A ++ B.reverse).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨isChain_take (i + 1) hch,
      List.isChain_reverse.2 ((isChain_drop (i + 1) hch).imp fun _ _ h => h.symm),
      fun a ha b hb => ?_⟩
    rw [hAlast] at ha; rw [hBrev_head] at hb
    injection ha with ha'; injection hb with hb'
    subst ha'; subst hb'
    exact hadj.symm
  have hγ2_head : (A ++ B.reverse).head? = some p := by
    rw [List.head?_append_of_ne_nil _ hAne]
    rcases q with _ | ⟨a, rest⟩
    · exact absurd rfl hne
    · simpa [hA] using hh
  have hγ2_idx1 : (A ++ B.reverse)[1]? = some v := by
    rw [List.getElem?_append_left (by omega : 1 < A.length)]
    rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have : 2 ≤ i + 1 := by omega
      have htake2 : (a :: b :: rest).take (i + 1) = a :: b :: rest.take (i - 1) := by
        cases i with
        | zero => omega
        | succ m => simp
      rw [hA, htake2]; simpa using h1
  have hγ2 : A ++ B.reverse ∈ SCLarge.fwdPaths G p v j :=
    (mem_fwdPaths_iff G).2 ⟨hγ2_head, hγ2_nd, hγ2_ch, by simp [hAlen, hBlen]; omega, hγ2_idx1⟩
  have hlast1 : (q.take (i + 2)).getLastD p = q[i + 1]'(by omega) := by
    have hne1 : q.take (i + 2) ≠ [] := by intro he; have := congrArg List.length he; simp [hlen] at this
    rw [getLastD_eq_getElem hne1]
    simp [List.getElem_take, List.length_take, hlen, show min (i + 2) (j + 2) = i + 2 by omega]
  have hlast2 : (A ++ B.reverse).getLastD p = q[i + 1]'(by omega) := by
    have hne2 : A ++ B.reverse ≠ [] := by simp [hAne]
    rw [Walks.getLastD_eq_iff hne2, List.getLast?_append_of_ne_nil _ (by simp [hBne]),
      List.getLast?_reverse]
    have hBh : B.head? = some (q[i + 1]'(by omega)) := by
      rw [hB, List.head?_drop, List.getElem?_eq_getElem (by omega)]
    exact hBh
  have heq := hinj i (by omega) j hjD _ hγ1 _ hγ2 (by rw [hlast1, hlast2])
  have hlen_eq := congrArg List.length heq
  simp [hAlen, hBlen, hlen] at hlen_eq
  omega

/-- Under `chkFwd` with `p ∈ Inc`, any forward neighbour `z` of `q.getLastD p` other than its
predecessor `q[j]` does not appear anywhere in `q`. -/
private lemma fwdPaths_child_not_mem {d : ℕ} {O Inc : Finset V} {p v z : V} {j Dmax : ℕ}
    {q : List V} (hfwd : chkFwd G d O Inc p v Dmax) (hp : p ∈ Inc)
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hjD : j ≤ Dmax)
    (hadj : G.Adj (q.getLastD p) z)
    (hne_pred : z ≠ q[j]'(by have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; omega)) : z ∉ q := by
  obtain ⟨hh, hnd, _, hlen, _⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  intro hz
  rw [List.mem_iff_getElem] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  by_cases hi0 : i = 0
  · subst hi0
    have hq0 : q[0]'hi = p := by
      cases q with
      | nil => exact absurd rfl hne
      | cons a rest => simp at hh; exact hh
    have hzp : z = p := by rw [← hzi, hq0]
    by_cases hj0 : j = 0
    · subst hj0; exact hne_pred hzi.symm
    · exact (hfwd.2.2 j (by omega) hjD q hq).2.2 p hp (hzp ▸ hadj)
  · by_cases hij : i < j
    · exact fwdPaths_no_back_edge G hfwd.2.1 hq hjD hadj (by omega) hij hzi.symm
    · by_cases hijeq : i = j
      · subst hijeq; exact hne_pred hzi.symm
      · have hi_last : i = j + 1 := by omega
        subst hi_last
        have hqlast : q.getLastD p = q[j + 1]'hi := by
          rw [getLastD_eq_getElem hne]; congr 1; omega
        rw [hqlast, hzi] at hadj
        exact G.loopless.irrefl z hadj

/-- Exact edge classification on `fwdSet G p v D` under injectivity up to `Dmax ≥ D`. -/
private lemma fwdSet_adj_classify {p v : V} {D Dmax : ℕ} (hDD : D ≤ Dmax)
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < D) (hj₂ : j₂ < D)
    {q₁ q₂ : List V} (hq₁ : q₁ ∈ SCLarge.fwdPaths G p v j₁) (hq₂ : q₂ ∈ SCLarge.fwdPaths G p v j₂)
    (hadj : G.Adj (q₁.getLastD p) (q₂.getLastD p)) :
    q₂ = q₁ ++ [q₂.getLastD p] ∨ q₁ = q₂ ++ [q₁.getLastD p] := by
  by_cases hmem : q₂.getLastD p ∈ q₁
  · right
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, hqi⟩ := hmem
    have hlen₁ : q₁.length = j₁ + 2 := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1
    have hne₁ : q₁ ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq₁).1
    have hi0 : i ≠ 0 := by
      intro h0; subst h0
      have hq10 : q₁[0]'hi = p := by
        cases q₁ with
        | nil => exact absurd rfl hne₁
        | cons a rest =>
          have := ((mem_fwdPaths_iff G).1 hq₁).1; simp at this; exact this
      exact fwdPaths_getLast_ne_head G hq₂ (by rw [← hqi, hq10])
    have hi_lt : i < j₁ + 1 := by
      by_contra hge
      have hieq : i = j₁ + 1 := by omega
      subst hieq
      have hlast1 : q₁.getLastD p = q₁[j₁ + 1]'hi := by
        rw [getLastD_eq_getElem hne₁]; congr 1; omega
      rw [hlast1, hqi] at hadj
      exact G.loopless.irrefl _ hadj
    have htake : q₁.take (i + 1) ∈ SCLarge.fwdPaths G p v (i - 1) := by
      have e : i - 1 + 2 = i + 1 := by omega
      rw [← e]
      exact fwdPaths_take G hq₁ (by omega)
    have htake_last : (q₁.take (i + 1)).getLastD p = q₂.getLastD p := by
      have hnet : q₁.take (i + 1) ≠ [] := by
        intro he; have := congrArg List.length he; rw [List.length_take, hlen₁, List.length_nil] at this; omega
      rw [getLastD_eq_getElem hnet]
      simp [List.getElem_take, List.length_take, hlen₁,
        show min (i + 1) (j₁ + 2) = i + 1 by omega, hqi]
    have hq2eq : q₂ = q₁.take (i + 1) :=
      hinj j₂ (by omega) (i - 1) (by omega) q₂ hq₂ _ htake htake_last.symm
    have hnotmem : q₁.getLastD p ∉ q₂ := by
      rw [hq2eq, List.mem_iff_getElem]
      rintro ⟨r, hr, hqr⟩
      have hlen_t : (q₁.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      rw [List.getElem_take] at hqr
      rw [getLastD_eq_getElem hne₁] at hqr
      have hnd₁ := ((mem_fwdPaths_iff G).1 hq₁).2.1
      have := (List.Nodup.getElem_inj_iff hnd₁).1 hqr
      omega
    have hj2_eq : j₂ = i - 1 := by
      have h1 := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1
      have h2 := ((mem_fwdPaths_iff G).1 htake).2.2.2.1
      rw [hq2eq] at h1; omega
    have happ : q₂ ++ [q₁.getLastD p] ∈ SCLarge.fwdPaths G p v (j₂ + 1) :=
      fwdPaths_append G hq₂ hadj.symm hnotmem
    have happ_last : (q₂ ++ [q₁.getLastD p]).getLastD p = q₁.getLastD p := by simp
    exact hinj j₁ (by omega) (j₂ + 1) (by omega) q₁ hq₁ _ happ happ_last.symm
  · left
    have happ : q₁ ++ [q₂.getLastD p] ∈ SCLarge.fwdPaths G p v (j₁ + 1) :=
      fwdPaths_append G hq₁ hadj hmem
    have happ_last : (q₁ ++ [q₂.getLastD p]).getLastD p = q₂.getLastD p := by simp
    exact hinj j₂ (by omega) (j₁ + 1) (by omega) q₂ hq₂ _ happ happ_last.symm

/-- Graph-theoretic tree predicate for `(I, r)`. -/
private def IsTree (I : Finset V) (r : V) : Prop :=
  r ∈ I ∧
  (∀ y ∈ I, ∃ γ ∈ ipath G I r, γ.getLastD r = y) ∧
  (∀ γ ∈ ipath G I r, ∀ γ' ∈ ipath G I r, γ.getLastD r = γ'.getLastD r → γ = γ')

private lemma mem_ipath_iff {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔ γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj ∧ ∀ y ∈ γ, y ∈ I := by
  unfold ipath
  rw [mem_filter, Walks.mem_pfrom]
  tauto

/-- Every forward tree `fwdSet G p v D` (`1 ≤ D ≤ Dmax`) is a tree rooted at `v`, and every
path in `ipath G (fwdSet G p v D) v` prepended with `p` is in `fwdPaths G p v _`. -/
private lemma isTree_fwdSet {p v : V} {D Dmax : ℕ} (hadj : G.Adj p v)
    (hD1 : 1 ≤ D) (hDD : D ≤ Dmax)
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂) :
    IsTree G (fwdSet G p v D) v ∧
      ∀ γ ∈ ipath G (fwdSet G p v D) v, ∃ j < D, p :: γ ∈ SCLarge.fwdPaths G p v j := by
  have hv_mem : v ∈ fwdSet G p v D := by
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨0, hD1, [p, v], fwdPaths_zero G hadj, rfl⟩
  have hpath_eq : ∀ γ ∈ ipath G (fwdSet G p v D) v,
      ∃ j < D, p :: γ ∈ SCLarge.fwdPaths G p v j := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    have hne : γ ≠ [] := Walks.ne_nil_of_head hh
    have hstep : ∀ i (hi : i < γ.length),
        ∃ j < D, p :: γ.take (i + 1) ∈ SCLarge.fwdPaths G p v j := by
      intro i
      induction i with
      | zero =>
        intro hi
        refine ⟨0, hD1, ?_⟩
        cases γ with
        | nil => exact absurd rfl hne
        | cons a rest =>
          simp at hh; subst hh
          simpa using fwdPaths_zero G hadj
      | succ m ih =>
        intro hi
        obtain ⟨jm, hjmD, hqm⟩ := ih (by omega)
        have hm1_mem : γ[m + 1]'hi ∈ fwdSet G p v D := hsub _ (List.getElem_mem hi)
        simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hm1_mem
        obtain ⟨j', hj'D, q', hq', hq'last⟩ := hm1_mem
        have hqm_last : (p :: γ.take (m + 1)).getLastD p = γ[m]'(by omega) := by
          have hne_m : p :: γ.take (m + 1) ≠ [] := List.cons_ne_nil _ _
          rw [getLastD_eq_getElem hne_m]
          have hlt : (γ.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
          simp [hlt, List.getElem_take]
        have hadj_m : G.Adj ((p :: γ.take (m + 1)).getLastD p) (q'.getLastD p) := by
          rw [hqm_last, hq'last]
          exact isChain_adj_getElem G hch hi
        rcases fwdSet_adj_classify G hDD hinj hjmD hj'D hqm hq' hadj_m with hcase | hcase
        · refine ⟨j', hj'D, ?_⟩
          have htake_eq : p :: γ.take (m + 2) = (p :: γ.take (m + 1)) ++ [q'.getLastD p] := by
            rw [hq'last, List.take_succ_eq_append_getElem hi]; simp
          rw [htake_eq, ← hcase]
          exact hq'
        · exfalso
          cases m with
          | zero =>
            have h1 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
            have h2 := congrArg List.length hcase
            simp at h2; omega
          | succ m' =>
            have hlen_m : (p :: γ.take (m' + 2)).length = m' + 3 := by
              simp [List.length_take]; omega
            have hq'_eq : q' = p :: γ.take (m' + 1) := by
              have hdrop := congrArg List.dropLast hcase
              rw [List.dropLast_concat] at hdrop
              have hdl : (p :: γ.take (m' + 2)).dropLast = p :: γ.take (m' + 1) := by
                have e : γ.take (m' + 2) = γ.take (m' + 1) ++ [γ[m' + 1]'(by omega)] :=
                  List.take_succ_eq_append_getElem (by omega)
                rw [e, ← List.cons_append, List.dropLast_concat]
              rw [hdl] at hdrop
              exact hdrop.symm
            have hq'_last : q'.getLastD p = γ[m']'(by omega) := by
              rw [hq'_eq, getLastD_eq_getElem (List.cons_ne_nil _ _)]
              have hlt : (γ.take (m' + 1)).length = m' + 1 := by rw [List.length_take]; omega
              simp [hlt, List.getElem_take]
            have hcoll : γ[m']'(by omega) = γ[m' + 2]'hi := by rw [← hq'_last, hq'last]
            have := (List.Nodup.getElem_inj_iff hnd).1 hcoll
            omega
    obtain ⟨j, hjD, hq⟩ := hstep (γ.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    have htake_all : γ.take (γ.length - 1 + 1) = γ := by
      rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil hne), List.take_length]
    rw [htake_all] at hq
    exact ⟨j, hjD, hq⟩
  refine ⟨⟨hv_mem, ?_, ?_⟩, hpath_eq⟩
  · intro y hy
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy
    obtain ⟨j, hjD, q, hq, hqlast⟩ := hy
    obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
    rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      subst hh; subst h1
      refine ⟨b :: rest, (mem_ipath_iff G).2 ⟨rfl, hnd.of_cons, hch.tail, ?_⟩, ?_⟩
      · intro w hw
        rw [List.mem_iff_getElem] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        have hidx_le : idx ≤ j := by simp only [List.length_cons] at hlen hidx; omega
        simp only [fwdSet, mem_biUnion, mem_range, mem_image]
        refine ⟨idx, by omega, (a :: b :: rest).take (idx + 2),
          fwdPaths_take G hq hidx_le, ?_⟩
        have hnet : (a :: b :: rest).take (idx + 2) ≠ [] := by simp
        rw [getLastD_eq_getElem hnet]
        have hlt : ((a :: b :: rest).take (idx + 2)).length = idx + 2 := by
          rw [List.length_take, hlen]; omega
        trans ((a :: b :: rest).take (idx + 2))[idx + 1]'(by omega)
        · congr 1; omega
        · rw [List.getElem_take]; rfl
      · rw [← hqlast, Walks.getLastD_eq_iff (List.cons_ne_nil b rest),
          ← List.getLast?_cons_of_ne_nil (x := a) (List.cons_ne_nil b rest),
          ← Walks.getLastD_eq_iff (List.cons_ne_nil a _)]
  · intro γ hγ γ' hγ' hlast
    obtain ⟨j, hjD, hq⟩ := hpath_eq γ hγ
    obtain ⟨j', hj'D, hq'⟩ := hpath_eq γ' hγ'
    have hne : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
    have hne' : γ' ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ').1
    have hl1 : (p :: γ).getLastD p = γ.getLastD v := by
      rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hne,
        ← Walks.getLastD_eq_iff hne]
    have hl2 : (p :: γ').getLastD p = γ'.getLastD v := by
      rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hne',
        ← Walks.getLastD_eq_iff hne']
    have heq := hinj j (by omega) j' (by omega) (p :: γ) hq (p :: γ') hq' (by rw [hl1, hl2, hlast])
    exact List.cons.inj heq |>.2

/-- Pruning a prefix-closed subset of a tree preserves `IsTree`. -/
private lemma isTree_prune {I I' : Finset V} {r : V} (hT : IsTree G I r)
    (hsub : I' ⊆ I) (hr : r ∈ I')
    (hclosed : ∀ γ ∈ ipath G I r, γ.getLastD r ∈ I' → ∀ w ∈ γ, w ∈ I') :
    IsTree G I' r := by
  refine ⟨hr, ?_, ?_⟩
  · intro y hy
    obtain ⟨γ, hγ, hlast⟩ := hT.2.1 y (hsub hy)
    refine ⟨γ, ?_, hlast⟩
    have h1 := (mem_ipath_iff G).1 hγ
    exact (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, hclosed γ hγ (hlast.symm ▸ hy)⟩
  · intro γ hγ γ' hγ' hlast
    have lift : ∀ l ∈ ipath G I' r, l ∈ ipath G I r := fun l hl => by
      have h1 := (mem_ipath_iff G).1 hl
      exact (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw => hsub (h1.2.2.2 w hw)⟩
    exact hT.2.2 γ (lift γ hγ) γ' (lift γ' hγ') hlast

/-- Gluing two disjoint trees along a unique bridge edge preserves `IsTree` and classifies all
paths from the root. -/
private lemma isTree_glue {T₁ T₂ : Finset V} {r₁ p₂ v₂ : V}
    (hT1 : IsTree G T₁ r₁) (hT2 : IsTree G T₂ v₂) (hdisj : Disjoint T₁ T₂)
    (hp2 : p₂ ∈ T₁) (hadj : G.Adj p₂ v₂)
    (hbridge : ∀ y₁ ∈ T₁, ∀ y₂ ∈ T₂, G.Adj y₁ y₂ → y₁ = p₂ ∧ y₂ = v₂) :
    IsTree G (T₁ ∪ T₂) r₁ ∧
      ∀ γ ∈ ipath G (T₁ ∪ T₂) r₁,
        (γ ∈ ipath G T₁ r₁) ∨
        (∃ γ₁ γ₂, γ = γ₁ ++ γ₂ ∧ γ₁ ∈ ipath G T₁ r₁ ∧ γ₁.getLastD r₁ = p₂ ∧
          γ₂ ∈ ipath G T₂ v₂) := by
  have hclass : ∀ γ ∈ ipath G (T₁ ∪ T₂) r₁,
      (γ ∈ ipath G T₁ r₁) ∨
      (∃ γ₁ γ₂, γ = γ₁ ++ γ₂ ∧ γ₁ ∈ ipath G T₁ r₁ ∧ γ₁.getLastD r₁ = p₂ ∧
        γ₂ ∈ ipath G T₂ v₂) := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    by_cases hall : ∀ w ∈ γ, w ∈ T₁
    · left; exact (mem_ipath_iff G).2 ⟨hh, hnd, hch, hall⟩
    · right
      push Not at hall
      obtain ⟨w0, hw0, hw0_not⟩ := hall
      have hw0_T2 : w0 ∈ T₂ := by
        rcases mem_union.1 (hsub w0 hw0) with h1 | h2
        · exact absurd h1 hw0_not
        · exact h2
      obtain ⟨A, z, B, hγeq, hzT2, hA_notT2⟩ := list_first_mem T₂ ⟨w0, hw0, hw0_T2⟩
      have hA_T1 : ∀ w ∈ A, w ∈ T₁ := fun w hw => by
        have hwU := hsub w (by rw [hγeq]; exact List.mem_append_left _ hw)
        rcases mem_union.1 hwU with h1 | h2
        · exact h1
        · exact absurd h2 (hA_notT2 w hw)
      have hAne : A ≠ [] := by
        intro hAnil
        rw [hAnil, List.nil_append] at hγeq
        rw [hγeq] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact Finset.disjoint_left.1 hdisj hT1.1 hzT2
      have hA_head : A.head? = some r₁ := by
        rwa [hγeq, List.head?_append_of_ne_nil _ hAne] at hh
      have hch_split := List.isChain_append.1 (hγeq ▸ hch)
      have hnd_split := List.nodup_append.1 (hγeq ▸ hnd)
      have hAlast_mem : A.getLastD r₁ ∈ A :=
        List.mem_of_getLast? ((Walks.getLastD_eq_iff hAne).1 rfl)
      have hAlast_adj : G.Adj (A.getLastD r₁) z :=
        hch_split.2.2 (A.getLastD r₁) ((Walks.getLastD_eq_iff hAne).1 rfl) z (by simp)
      obtain ⟨hAp2, hzv2⟩ := hbridge (A.getLastD r₁) (hA_T1 _ hAlast_mem) z hzT2 hAlast_adj
      have hB_T2 : ∀ w ∈ z :: B, w ∈ T₂ := by
        intro w hw
        by_contra hw_notT2
        have hw_T1 : w ∈ T₁ := by
          rcases mem_union.1 (hsub w (by rw [hγeq]; exact List.mem_append_right _ hw)) with h1 | h2
          · exact h1
          · exact absurd h2 hw_notT2
        obtain ⟨C, u, D, hzBeq, huT1, hC_notT1⟩ := list_first_mem T₁ ⟨w, hw, hw_T1⟩
        have hC_T2 : ∀ y ∈ C, y ∈ T₂ := fun y hy => by
          have hyU := hsub y (by rw [hγeq, hzBeq]; exact List.mem_append_right _ (List.mem_append_left _ hy))
          rcases mem_union.1 hyU with h1 | h2
          · exact absurd h1 (hC_notT1 y hy)
          · exact h2
        have hCne : C ≠ [] := by
          intro hCnil
          rw [hCnil, List.nil_append] at hzBeq
          have : z = u := List.cons.inj hzBeq |>.1
          exact Finset.disjoint_left.1 hdisj (this ▸ huT1) hzT2
        have hchC := List.isChain_append.1 (hzBeq ▸ hch_split.2.1)
        have hClast_mem : C.getLastD z ∈ C :=
          List.mem_of_getLast? ((Walks.getLastD_eq_iff hCne).1 rfl)
        have hClast_adj : G.Adj (C.getLastD z) u :=
          hchC.2.2 (C.getLastD z) ((Walks.getLastD_eq_iff hCne).1 rfl) u (by simp)
        obtain ⟨hup2, _⟩ := hbridge u huT1 (C.getLastD z) (hC_T2 _ hClast_mem) hClast_adj.symm
        have hu_in_zB : u ∈ z :: B := by rw [hzBeq]; exact List.mem_append_right _ (List.mem_cons_self)
        exact hnd_split.2.2 (A.getLastD r₁) hAlast_mem u hu_in_zB (by rw [hAp2, hup2])
      refine ⟨A, z :: B, hγeq, (mem_ipath_iff G).2 ⟨hA_head, hnd_split.1, hch_split.1, hA_T1⟩,
        hAp2, (mem_ipath_iff G).2 ⟨by simp [hzv2], hnd_split.2.1, hch_split.2.1, hB_T2⟩⟩
  refine ⟨⟨mem_union_left _ hT1.1, ?_, ?_⟩, hclass⟩
  · intro y hy
    rcases mem_union.1 hy with hy1 | hy2
    · obtain ⟨γ, hγ, hlast⟩ := hT1.2.1 y hy1
      have h1 := (mem_ipath_iff G).1 hγ
      exact ⟨γ, (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1,
        fun w hw => mem_union_left _ (h1.2.2.2 w hw)⟩, hlast⟩
    · obtain ⟨γ₁, hγ1, hlast1⟩ := hT1.2.1 p₂ hp2
      obtain ⟨γ₂, hγ2, hlast2⟩ := hT2.2.1 y hy2
      obtain ⟨hh1, hnd1, hch1, hsub1⟩ := (mem_ipath_iff G).1 hγ1
      obtain ⟨hh2, hnd2, hch2, hsub2⟩ := (mem_ipath_iff G).1 hγ2
      have hne1 : γ₁ ≠ [] := Walks.ne_nil_of_head hh1
      have hne2 : γ₂ ≠ [] := Walks.ne_nil_of_head hh2
      refine ⟨γ₁ ++ γ₂, (mem_ipath_iff G).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hne1]
      · exact List.nodup_append.2 ⟨hnd1, hnd2, fun a ha b hb he =>
          Finset.disjoint_left.1 hdisj (hsub1 a ha) (he ▸ hsub2 b hb)⟩
      · refine List.isChain_append.2 ⟨hch1, hch2, fun a ha b hb => ?_⟩
        have ha' : a = p₂ := by rw [← hlast1]; exact ((Walks.getLastD_eq_iff hne1).2 ha).symm
        have hb' : b = v₂ := by rw [hh2] at hb; exact Option.some.inj hb.symm
        rw [ha', hb']; exact hadj
      · intro w hw
        rcases List.mem_append.1 hw with hw1 | hw2
        · exact mem_union_left _ (hsub1 w hw1)
        · exact mem_union_right _ (hsub2 w hw2)
      · rw [Walks.getLastD_eq_iff (by simp [hne1]), List.getLast?_append_of_ne_nil _ hne2,
          ← Walks.getLastD_eq_iff hne2]
        exact hlast2
  · intro γ hγ γ' hγ' hlast
    have hlast_mem_T1 : ∀ l ∈ ipath G T₁ r₁, l.getLastD r₁ ∈ T₁ := fun l hl => by
      have h1 := (mem_ipath_iff G).1 hl
      exact h1.2.2.2 _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff (Walks.ne_nil_of_head h1.1)).1 rfl))
    have hlast_mem_T2 : ∀ l₁ l₂, l₁ ∈ ipath G T₁ r₁ → l₂ ∈ ipath G T₂ v₂ →
        (l₁ ++ l₂).getLastD r₁ = l₂.getLastD v₂ ∧ l₂.getLastD v₂ ∈ T₂ := fun l₁ l₂ hl1 hl2 => by
      have h1 := (mem_ipath_iff G).1 hl1
      have h2 := (mem_ipath_iff G).1 hl2
      have hne1 : l₁ ≠ [] := Walks.ne_nil_of_head h1.1
      have hne2 : l₂ ≠ [] := Walks.ne_nil_of_head h2.1
      refine ⟨?_, h2.2.2.2 _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff hne2).1 rfl))⟩
      rw [Walks.getLastD_eq_iff (by simp [hne1]), List.getLast?_append_of_ne_nil _ hne2,
        ← Walks.getLastD_eq_iff hne2]
    rcases hclass γ hγ with h1 | ⟨γ₁, γ₂, rfl, h1, hl1, h2⟩ <;>
    rcases hclass γ' hγ' with h1' | ⟨γ₁', γ₂', rfl, h1', hl1', h2'⟩
    · exact hT1.2.2 γ h1 γ' h1' hlast
    · obtain ⟨hl', hm'⟩ := hlast_mem_T2 γ₁' γ₂' h1' h2'
      exfalso; exact Finset.disjoint_left.1 hdisj (hlast_mem_T1 γ h1) (by rw [hlast, hl']; exact hm')
    · obtain ⟨hl, hm⟩ := hlast_mem_T2 γ₁ γ₂ h1 h2
      exfalso; exact Finset.disjoint_left.1 hdisj (hlast_mem_T1 γ' h1') (by rw [← hlast, hl]; exact hm)
    · obtain ⟨hl, _⟩ := hlast_mem_T2 γ₁ γ₂ h1 h2
      obtain ⟨hl', _⟩ := hlast_mem_T2 γ₁' γ₂' h1' h2'
      rw [hT1.2.2 γ₁ h1 γ₁' h1' (by rw [hl1, hl1']),
        hT2.2.2 γ₂ h2 γ₂' h2' (by rw [← hl, ← hl', hlast])]

end tree_geom

/-! ## Section 4: Tree induction on `retInt` and `bInt` along a live prefix -/

section batch_tree

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private lemma mem_rtPre_iff {a₀ x : V} {t : ℕ} {u : List V} :
    u ∈ rtPre G a₀ x t ↔
      u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = t + 1 ∧ a₀ ∉ u := by
  unfold rtPre
  rw [mem_filter, Walks.mem_pfrom]
  tauto

private lemma vtx_eq_getElem {x : V} {u : List V} {s : ℕ} (hs : s < u.length) :
    vtx x u s = u[s]'hs := by
  unfold vtx; exact List.getD_eq_getElem u x hs

private lemma prd_eq_getElem {a₀ : V} {u : List V} {s : ℕ} (hs0 : 0 < s) (hs : s ≤ u.length) :
    prd a₀ u s = u[s - 1]'(by omega) := by
  unfold prd
  simp only [show s ≠ 0 by omega, ↓reduceIte]
  exact List.getD_eq_getElem u a₀ (by omega)

private lemma prd_adj_vtx_of_rtPre {a₀ x : V} {t s : ℕ} {u : List V}
    (hadj0 : G.Adj a₀ x) (hu : u ∈ rtPre G a₀ x t) (hs : s ≤ t) :
    G.Adj (prd a₀ u s) (vtx x u s) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := (mem_rtPre_iff G).1 hu
  cases s with
  | zero =>
    unfold prd vtx
    simp only [↓reduceIte]
    cases u with
    | nil => simp at hh
    | cons a rest => simp at hh; subst hh; simpa using hadj0
  | succ s' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact isChain_adj_getElem G hch (by omega)

/-- The slice of `u` from `t₀` to `t₀ + len` prepended with `prd a₀ u t₀` lies in `fwdPaths`. -/
private lemma spine_mem_fwdPaths {a₀ x : V} {t t₀ len : ℕ} {u : List V}
    (hadj0 : G.Adj a₀ x) (hu : u ∈ rtPre G a₀ x t) (hbound : t₀ + len ≤ t) :
    prd a₀ u t₀ :: (u.drop t₀).take (len + 1) ∈
      SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) len := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := (mem_rtPre_iff G).1 hu
  set seg := (u.drop t₀).take (len + 1) with hseg
  have hseglen : seg.length = len + 1 := by
    simp [hseg, List.length_take, List.length_drop, hlen]; omega
  have hseg_head : seg.head? = some (vtx x u t₀) := by
    have hne : seg ≠ [] := by intro he; simp [he] at hseglen
    rw [List.head?_eq_some_head hne, List.head_eq_getElem]
    simp only [hseg, List.getElem_take, List.getElem_drop, Nat.add_zero]
    rw [vtx_eq_getElem (by omega)]
  have hp_not_seg : prd a₀ u t₀ ∉ seg := by
    intro hmem
    cases t₀ with
    | zero =>
      simp only [prd, ↓reduceIte] at hmem
      exact ha0 (List.mem_of_mem_take (by simpa [hseg] using hmem))
    | succ t₀' =>
      rw [prd_eq_getElem (by omega) (by omega)] at hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨r, hr, hreq⟩ := hmem
      simp only [hseg, List.getElem_take, List.getElem_drop] at hreq
      have := (List.Nodup.getElem_inj_iff hnd).1 hreq
      omega
  have hseg_nd : seg.Nodup :=
    (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hseg_ch : seg.IsChain G.Adj := isChain_take (len + 1) (isChain_drop t₀ hch)
  rw [mem_fwdPaths_iff]
  refine ⟨rfl, List.nodup_cons.2 ⟨hp_not_seg, hseg_nd⟩, ?_, by simp [hseglen],
    by rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]; exact hseg_head⟩
  rcases seg with _ | ⟨b, rest⟩
  · simp at hseglen
  · simp only [List.head?_cons, Option.some.injEq] at hseg_head
    rw [List.isChain_cons_cons]
    exact ⟨hseg_head ▸ prd_adj_vtx_of_rtPre G hadj0 hu (by omega), hseg_ch⟩

/-- Subtree embedding: under `chkFwd`, every forward path `r` from the end of a spine `α`
extends `α` inside `fwdPaths` of the batch root. -/
private lemma fwdPaths_subtree_embed {O Inc : Finset V} {p' v' p_end v_end : V}
    {l' Dmax : ℕ} {α : List V}
    (hfwd : chkFwd G d O Inc p' v' Dmax) (hp' : p' ∈ Inc)
    (hα : α ∈ SCLarge.fwdPaths G p' v' l') (hl1 : 1 ≤ l')
    (hpend : p_end = α[l']'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    (hvend : v_end = α[l' + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) :
    ∀ j, l' + j ≤ Dmax → ∀ r ∈ SCLarge.fwdPaths G p_end v_end j,
      α ++ r.drop 2 ∈ SCLarge.fwdPaths G p' v' (l' + j) ∧
        (α ++ r.drop 2).getLastD p' = r.getLastD p_end := by
  have hαlen : α.length = l' + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  have hαne : α ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
  have hαlast : α.getLastD p' = v_end := by
    rw [getLastD_eq_getElem hαne, hvend]; congr 1; omega
  intro j
  induction j with
  | zero =>
    intro hj r hr
    obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hr
    have hdrop : r.drop 2 = [] := List.drop_eq_nil_of_le (by omega)
    have hr_eq : r = [p_end, v_end] := by
      rcases r with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hh h1 hlen; subst hh; subst h1; simp [hlen]
    rw [hdrop, List.append_nil]
    exact ⟨hα, by rw [hαlast, hr_eq]; rfl⟩
  | succ j ih =>
    intro hj r hr
    obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hr
    have hrne : r ≠ [] := Walks.ne_nil_of_head hh
    set r₀ := r.dropLast with hr0_def
    set z := r.getLast hrne with hz_def
    have hr_eq : r = r₀ ++ [z] := (List.dropLast_append_getLast hrne).symm
    have hr0_mem : r₀ ∈ SCLarge.fwdPaths G p_end v_end j := by
      have : r₀ = r.take (j + 2) := by
        rw [hr0_def, List.dropLast_eq_take, hlen]; rfl
      rw [this]
      exact fwdPaths_take G hr (Nat.le_succ j)
    have hr0_len : r₀.length = j + 2 := ((mem_fwdPaths_iff G).1 hr0_mem).2.2.2.1
    have hr0_ne : r₀ ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hr0_mem).1
    have hch_s := List.isChain_append.1 (hr_eq ▸ hch)
    have hadj_z : G.Adj (r₀.getLastD p_end) z :=
      hch_s.2.2 (r₀.getLastD p_end) ((Walks.getLastD_eq_iff hr0_ne).1 rfl) z (by simp)
    have hz_not_r0 : z ∉ r₀ := by
      have hnd_s := List.nodup_append.1 (hr_eq ▸ hnd)
      intro hmem; exact hnd_s.2.2 z hmem z (by simp) rfl
    obtain ⟨hβ, hβlast⟩ := ih (by omega) r₀ hr0_mem
    set β := α ++ r₀.drop 2 with hβ_def
    have hβ_len : β.length = l' + j + 2 := ((mem_fwdPaths_iff G).1 hβ).2.2.2.1
    have hβ_pred_in_r0 : β[l' + j]'(by omega) ∈ r₀ := by
      cases j with
      | zero =>
        have hd0 : r₀.drop 2 = [] := List.drop_eq_nil_of_le (by omega)
        have hβ_eq : β = α := by simp [hβ_def, hd0]
        have : β[l' + 0]'(by omega) = p_end := by
          simp only [Nat.add_zero, hpend]; congr 1
        rw [this]
        exact List.mem_of_mem_head? ((mem_fwdPaths_iff G).1 hr0_mem).1
      | succ j' =>
        by_cases hj'0 : j' = 0
        · subst hj'0
          have : β[l' + 1]'(by omega) = v_end := by
            simp only [hβ_def, List.getElem_append_left (by omega : l' + 1 < α.length), hvend]
          rw [this]
          have h1' := ((mem_fwdPaths_iff G).1 hr0_mem).2.2.2.2
          have : r₀[1]'(by omega) = v_end := by
            rw [List.getElem?_eq_getElem (by omega)] at h1'; exact Option.some.inj h1'
          rw [← this]; exact List.getElem_mem (by omega)
        · have hge : α.length ≤ l' + (j' + 1) := by omega
          have heq : β[l' + (j' + 1)]'(by omega) = r₀[j' + 1]'(by omega) := by
            simp only [hβ_def, List.getElem_append_right hge, List.getElem_drop]
            congr 1; omega
          rw [heq]; exact List.getElem_mem (by omega)
    have hne_pred : z ≠ β[l' + j]'(by omega) := fun he => hz_not_r0 (he ▸ hβ_pred_in_r0)
    have hz_not_β : z ∉ β :=
      fwdPaths_child_not_mem G hfwd hp' hβ (by omega) (hβlast.symm ▸ hadj_z) hne_pred
    have hdrop_eq : r.drop 2 = r₀.drop 2 ++ [z] := by
      rw [hr_eq, List.drop_append_of_le_length (by omega)]
    have hβz_eq : α ++ r.drop 2 = β ++ [z] := by rw [hdrop_eq, ← List.append_assoc]
    rw [hβz_eq]
    refine ⟨fwdPaths_append G hβ (hβlast.symm ▸ hadj_z) hz_not_β, ?_⟩
    rw [List.getLastD_concat, hr_eq, List.getLastD_concat]

/-- Exact membership in the dropped subtree `D'` inside `F'`: `y ∈ D' ↔ α <+: q_y`. -/
private lemma mem_dropSub_iff {O Inc : Finset V} {p' v' p_end v_end : V}
    {l' T' Dmax : ℕ} {α q : List V}
    (hfwd : chkFwd G d O Inc p' v' Dmax) (hp' : p' ∈ Inc)
    (hl1 : 1 ≤ l') (hlT : l' < T') (hTD : T' ≤ Dmax)
    (hα : α ∈ SCLarge.fwdPaths G p' v' l')
    (hpend : p_end = α[l']'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    (hvend : v_end = α[l' + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    {m : ℕ} (hmT : m < T') (hq : q ∈ SCLarge.fwdPaths G p' v' m) :
    q.getLastD p' ∈ fwdSet G p_end v_end (T' - l') ↔ α <+: q := by
  have hαlen : α.length = l' + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  have hqlen : q.length = m + 2 := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
  constructor
  · intro hy
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy
    obtain ⟨j, hj, r, hr, hrlast⟩ := hy
    obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G d hfwd hp' hα hl1 hpend hvend j (by omega) r hr
    have hq_eq : q = α ++ r.drop 2 :=
      hfwd.2.1 m (by omega) (l' + j) (by omega) q hq _ hmem (by rw [hlast, hrlast])
    exact ⟨r.drop 2, hq_eq.symm⟩
  · rintro ⟨tail, hqeq⟩
    have hm_ge : l' ≤ m := by
      have := congrArg List.length hqeq; simp [hαlen, hqlen] at this; omega
    have htaillen : tail.length = m - l' := by
      have := congrArg List.length hqeq; simp [hαlen, hqlen] at this; omega
    set r := q.drop l' with hr_def
    have hr_len : r.length = (m - l') + 2 := by
      simp [hr_def, List.length_drop, hqlen]; omega
    obtain ⟨_, hnd, hch, _, _⟩ := (mem_fwdPaths_iff G).1 hq
    have hr_head : r.head? = some p_end := by
      rw [hr_def, List.head?_drop, ← hqeq,
        List.getElem?_append_left (by omega : l' < α.length),
        List.getElem?_eq_getElem (by omega), hpend]
    have hr_idx1 : r[1]? = some v_end := by
      rw [hr_def, List.getElem?_drop, ← hqeq,
        List.getElem?_append_left (by omega : l' + 1 < α.length),
        List.getElem?_eq_getElem (by omega), hvend]
    have hr_mem : r ∈ SCLarge.fwdPaths G p_end v_end (m - l') :=
      (mem_fwdPaths_iff G).2 ⟨hr_head, hnd.sublist (List.drop_sublist _ _),
        isChain_drop l' hch, hr_len, hr_idx1⟩
    have hr_last : r.getLastD p_end = q.getLastD p' := by
      have hne_r : r ≠ [] := Walks.ne_nil_of_head hr_head
      have hne_q : q ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq).1
      rw [getLastD_eq_getElem hne_r, getLastD_eq_getElem hne_q]
      trans r[m - l' + 1]'(by omega)
      · congr 1; omega
      · simp only [hr_def, List.getElem_drop]; congr 1; omega
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨m - l', by omega, r, hr_mem, hr_last⟩

/-- Tree invariant along all batches `0 ≤ k' ≤ k` of a live prefix `u`. -/
private lemma retInt_bInt_tree_ind {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) :
    ∀ k' ≤ k,
      (0 < k' →
        IsTree G (retInt G R θ a₀ x u k') x ∧
        (∀ s < (batAt R θ k').start, vtx x u s ∈ retInt G R θ a₀ x u k') ∧
        vtx x u (batAt R θ k').start ∉ retInt G R θ a₀ x u k' ∧
        (∀ y ∈ retInt G R θ a₀ x u k',
          G.Adj (vtx x u (batAt R θ k').start) y → y = prd a₀ u (batAt R θ k').start)) ∧
      IsTree G (bInt G R θ a₀ x u k') x := by
  intro k' hk'
  induction k' with
  | zero =>
    refine ⟨fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
    have h0lt : 0 < nBat R θ := by omega
    have hb0 := batAt_bounds hR hθ h0lt
    have hs0 : (batAt R θ 0).start = 0 := batAt_start_zero R hR θ h0lt
    have hchk0 := (hlive 0 (Nat.zero_le k)).2.2
    have hret0 : retInt G R θ a₀ x u 0 = ∅ := by simp [retInt]
    have hv0 : vtx x u 0 = x := by
      have hh := ((mem_rtPre_iff G).1 hu).1
      cases u with
      | nil => simp at hh
      | cons a rest => simp at hh; subst hh; simp [vtx]
    have hp0 : prd a₀ u 0 = a₀ := by simp [prd]
    have hbInt0 : bInt G R θ a₀ x u 0 = fwdSet G a₀ x (batAt R θ 0).dep := by
      simp [bInt, hret0, hs0, hv0, hp0]
    rw [hbInt0]
    rw [hs0, hv0, hp0] at hchk0
    exact (isTree_fwdSet G hadj0 (by omega) hb0.2.2.2 hchk0.2.1).1
  | succ m ih =>
    obtain ⟨hIHm, hBm⟩ := ih (by omega)
    have hmlt : m < nBat R θ := by omega
    have hm1lt : m + 1 < nBat R θ := by omega
    have hbm := batAt_bounds hR hθ hmlt
    have hbm1 := batAt_bounds hR hθ hm1lt
    set tm := (batAt R θ m).start with htm
    set lm := (batAt R θ m).len with hlm
    set Tm := (batAt R θ m).dep with hTm
    set pm := prd a₀ u tm with hpm
    set vm := vtx x u tm with hvm
    set p_end := prd a₀ u (tm + lm) with hpend_def
    set v_end := vtx x u (tm + lm) with hvend_def
    set Fm := fwdSet G pm vm Tm with hFm
    set Dm := fwdSet G p_end v_end (Tm - lm) with hDm
    set Retm := retInt G R θ a₀ x u m with hRetm
    have hsucc_start : tm + lm = (batAt R θ (m + 1)).start := batAt_start_succ R hR θ hm1lt
    have htm_le : tm + lm ≤ (batAt R θ k).start := by
      rw [hsucc_start]; exact batAt_start_le R hR θ (by omega) hk
    have hchkm := (hlive m (by omega)).2.2
    have hchkm1 := (hlive (m + 1) hk').2.2
    have hpm_inc : pm ∈ insert a₀ Retm := by
      cases m with
      | zero =>
        have hs0 : tm = 0 := batAt_start_zero R hR θ (by omega)
        simp [hpm, hs0, prd]
      | succ m' =>
        have hpos_tm : 0 < tm := by
          have := batAt_end_le R hR θ (by omega : 0 < m' + 1) hmlt
          have := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
          omega
        have hpm_vtx : pm = vtx x u (tm - 1) := by
          rw [hpm, prd_eq_getElem hpos_tm (by have := ((mem_rtPre_iff G).1 hu).2.2.2.1; omega),
            vtx_eq_getElem (by have := ((mem_rtPre_iff G).1 hu).2.2.2.1; omega)]
        exact mem_insert_of_mem (hpm_vtx ▸ (hIHm (Nat.succ_pos m')).2.1 (tm - 1) (by omega))
    -- Spine of batch `m`
    set α := pm :: (u.drop tm).take (lm + 1) with hα_def
    have hα : α ∈ SCLarge.fwdPaths G pm vm lm := spine_mem_fwdPaths G hadj0 hu htm_le
    have hulen : u.length = (batAt R θ k).start + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
    have hpend_eq : p_end = α[lm]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega) := by
      have hpos : 0 < tm + lm := by omega
      rw [hpend_def, prd_eq_getElem hpos (by omega)]
      have hlpos : 1 ≤ lm := hbm.1
      trans α[(lm - 1) + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)
      · simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
        congr 1; omega
      · congr 1; omega
    have hvend_eq : v_end = α[lm + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega) := by
      rw [hvend_def, vtx_eq_getElem (by omega)]
      simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
    have hDm_sub_Fm : Dm ⊆ Fm := by
      intro y hy
      simp only [hDm, fwdSet, mem_biUnion, mem_range, mem_image] at hy
      obtain ⟨j, hj, r, hr, hrlast⟩ := hy
      obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G d hchkm hpm_inc hα hbm.1
        hpend_eq hvend_eq j (by omega) r hr
      simp only [hFm, fwdSet, mem_biUnion, mem_range, mem_image]
      exact ⟨lm + j, by omega, α ++ r.drop 2, hmem, by rw [hlast, hrlast]⟩
    have hDm_disj_Retm : Disjoint Dm Retm := by
      rw [Finset.disjoint_left]
      intro y hyD hyR
      simp only [hDm, fwdSet, mem_biUnion, mem_range, mem_image] at hyD
      obtain ⟨j, hj, r, hr, hrlast⟩ := hyD
      obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G d hchkm hpm_inc hα hbm.1
        hpend_eq hvend_eq j (by omega) r hr
      have hnot := (hchkm.2.2 (lm + j) (by omega) (by omega) _ hmem).2.1
      rw [hlast, hrlast] at hnot
      exact hnot (mem_insert_of_mem hyR)
    have hRetm1_eq : retInt G R θ a₀ x u (m + 1) = bInt G R θ a₀ x u m \ Dm := by
      have hstep : retInt G R θ a₀ x u (m + 1) = Retm ∪ (Fm \ Dm) := by
        unfold retInt
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        rfl
      rw [hstep, bInt]
      ext y
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (hyR | ⟨hyF, hyD⟩)
        · exact ⟨Or.inl hyR, fun h => Finset.disjoint_left.1 hDm_disj_Retm h hyR⟩
        · exact ⟨Or.inr hyF, hyD⟩
      · rintro ⟨hyR | hyF, hyD⟩
        · exact Or.inl hyR
        · exact Or.inr ⟨hyF, hyD⟩
    have hadj_m : G.Adj pm vm := prd_adj_vtx_of_rtPre G hadj0 hu (by omega)
    have hFm_tree := isTree_fwdSet G hadj_m (by omega) hbm.2.2.2 hchkm.2.1
    -- Decomposition of paths in `bInt m`
    have hpath_bInt_m : ∀ γ ∈ ipath G (bInt G R θ a₀ x u m) x,
        (γ ∈ ipath G Retm x) ∨
        (∃ γ₂, γ₂ <:+ γ ∧ γ₂ ∈ ipath G Fm vm ∧ (∀ w ∈ γ, w ∈ Dm → w ∈ γ₂)) := by
      intro γ hγ
      cases m with
      | zero =>
        right
        have hs0 : tm = 0 := batAt_start_zero R hR θ (by omega)
        have hv0 : vm = x := by
          have hh := ((mem_rtPre_iff G).1 hu).1
          cases u with
          | nil => simp at hh
          | cons a rest => simp at hh; subst hh; simp [hvm, hs0, vtx]
        have hret0 : Retm = ∅ := by simp [hRetm, retInt]
        have hb0 : bInt G R θ a₀ x u 0 = Fm := by
          unfold bInt; rw [← hRetm, hret0, empty_union]
        rw [hb0, ← hv0] at hγ
        exact ⟨γ, List.suffix_refl γ, hγ, fun w hw _ => hw⟩
      | succ m' =>
        have hIHm' := hIHm (Nat.succ_pos m')
        have hdisj : Disjoint Retm Fm := by
          rw [Finset.disjoint_left]
          intro y hyR hyF
          simp only [hFm, fwdSet, mem_biUnion, mem_range, mem_image] at hyF
          obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
          cases j with
          | zero =>
            obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
            have hy_eq : y = vm := by
              rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
              · simp at hlen
              · simp at hlen
              · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
            exact hIHm'.2.2.1 (hy_eq ▸ hyR)
          | succ j' =>
            have hnot := (hchkm.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
            rw [hqlast] at hnot
            exact hnot (mem_insert_of_mem hyR)
        have hbridge : ∀ y₁ ∈ Retm, ∀ y₂ ∈ Fm, G.Adj y₁ y₂ → y₁ = pm ∧ y₂ = vm := by
          intro y₁ hy₁ y₂ hy₂ hadj12
          simp only [hFm, fwdSet, mem_biUnion, mem_range, mem_image] at hy₂
          obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
          cases j with
          | zero =>
            obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
            have hy2eq : y₂ = vm := by
              rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
              · simp at hlen
              · simp at hlen
              · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
            exact ⟨hIHm'.2.2.2 y₁ hy₁ (hy2eq ▸ hadj12.symm), hy2eq⟩
          | succ j' =>
            exfalso
            have hno := (hchkm.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁ (mem_insert_of_mem hy₁)
            exact hno (hqlast.symm ▸ hadj12.symm)
        have hpm_ret : pm ∈ Retm := by
          have hpos_tm : 0 < tm := by
            have := batAt_end_le R hR θ (by omega : 0 < m' + 1) hmlt
            have := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
            omega
          have hpm_vtx : pm = vtx x u (tm - 1) := by
            rw [hpm, prd_eq_getElem hpos_tm (by omega), vtx_eq_getElem (by omega)]
          exact hpm_vtx ▸ hIHm'.2.1 (tm - 1) (by omega)
        have hglue := (isTree_glue G hIHm'.1 hFm_tree.1 hdisj hpm_ret hadj_m hbridge).2 γ hγ
        rcases hglue with h1 | ⟨γ₁, γ₂, hγeq, h1, _, h2⟩
        · exact Or.inl h1
        · right
          refine ⟨γ₂, ⟨γ₁, hγeq.symm⟩, h2, fun w hw hwD => ?_⟩
          rw [hγeq] at hw
          rcases List.mem_append.1 hw with hw1 | hw2
          · exact absurd (((mem_ipath_iff G).1 h1).2.2.2 w hw1)
              (Finset.disjoint_left.1 hDm_disj_Retm hwD)
          · exact hw2
    -- Prove the 4 properties for `retInt (m + 1)`
    have hx_not_Dm : x ∉ Dm := by
      cases m with
      | zero =>
        have hs0 : tm = 0 := batAt_start_zero R hR θ (by omega)
        have hv0 : vm = x := by
          have hh := ((mem_rtPre_iff G).1 hu).1
          cases u with
          | nil => simp at hh
          | cons a rest => simp at hh; subst hh; simp [hvm, hs0, vtx]
        have h0 : [pm, vm] ∈ SCLarge.fwdPaths G pm vm 0 := fwdPaths_zero G hadj_m
        have heq := mem_dropSub_iff G d hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
          hpend_eq hvend_eq (by omega : 0 < Tm) h0
        have hx_last : ([pm, vm] : List V).getLastD pm = x := by simp [hv0]
        rw [hx_last] at heq
        rw [heq]
        rintro ⟨t, ht⟩
        have := congrArg List.length ht
        have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
        simp [hαlen] at this; omega
      | succ m' =>
        have hxR : x ∈ Retm := (hIHm (Nat.succ_pos m')).1.1
        exact fun hxD => Finset.disjoint_left.1 hDm_disj_Retm hxD hxR
    have hRetm1_tree : IsTree G (retInt G R θ a₀ x u (m + 1)) x := by
      rw [hRetm1_eq]
      refine isTree_prune G hBm Finset.sdiff_subset (mem_sdiff.2 ⟨hBm.1, hx_not_Dm⟩) ?_
      intro γ hγ hlast_mem w hw
      have hsub_Bm := ((mem_ipath_iff G).1 hγ).2.2.2 w hw
      refine mem_sdiff.2 ⟨hsub_Bm, fun hwD => ?_⟩
      have hlast_notD : γ.getLastD x ∉ Dm := (mem_sdiff.1 hlast_mem).2
      rcases hpath_bInt_m γ hγ with h1 | ⟨γ₂, ⟨γ₁, hγeq⟩, hγ2, hw_in⟩
      · exact Finset.disjoint_left.1 hDm_disj_Retm hwD (((mem_ipath_iff G).1 h1).2.2.2 w hw)
      · have hw2 : w ∈ γ₂ := hw_in w hw hwD
        obtain ⟨j₂, hj2T, hq2⟩ := hFm_tree.2 γ₂ hγ2
        have hγ2_ne : γ₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ2).1
        have hlast_eq : (pm :: γ₂).getLastD pm = γ.getLastD x := by
          have hne_γ : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
          rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hγ2_ne,
            ← List.getLast?_append_of_ne_nil γ₁ hγ2_ne, hγeq, ← Walks.getLastD_eq_iff hne_γ]
        rw [List.mem_iff_getElem] at hw2
        obtain ⟨idx, hidx, rfl⟩ := hw2
        have hq2len : (pm :: γ₂).length = j₂ + 2 := ((mem_fwdPaths_iff G).1 hq2).2.2.2.1
        have hpre_q : (pm :: γ₂).take (idx + 2) ∈ SCLarge.fwdPaths G pm vm idx :=
          fwdPaths_take G hq2 (by simp at hq2len; omega)
        have hpre_last : ((pm :: γ₂).take (idx + 2)).getLastD pm = γ₂[idx]'hidx := by
          have hnet : (pm :: γ₂).take (idx + 2) ≠ [] := by simp
          rw [getLastD_eq_getElem hnet]
          have hlt : ((pm :: γ₂).take (idx + 2)).length = idx + 2 := by
            rw [List.length_take]; simp; omega
          trans ((pm :: γ₂).take (idx + 2))[idx + 1]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take]; rfl
        have hα_pre_w : α <+: (pm :: γ₂).take (idx + 2) :=
          (mem_dropSub_iff G d hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq (by simp at hq2len; omega) hpre_q).1 (hpre_last.symm ▸ hwD)
        have hα_pre_end : α <+: pm :: γ₂ := hα_pre_w.trans (List.take_prefix _ _)
        have hend_D : (pm :: γ₂).getLastD pm ∈ Dm :=
          (mem_dropSub_iff G d hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq hj2T hq2).2 hα_pre_end
        exact hlast_notD (hlast_eq ▸ hend_D)
    have hRetm1_vtx : ∀ s < (batAt R θ (m + 1)).start, vtx x u s ∈ retInt G R θ a₀ x u (m + 1) := by
      intro s hs
      rw [← hsucc_start] at hs
      by_cases hsm : s < tm
      · have hmpos : 0 < m := by
          cases m with
          | zero => rw [htm, batAt_start_zero R hR θ (by omega)] at hsm; omega
          | succ m' => exact Nat.succ_pos m'
        have hmem := (hIHm hmpos).2.1 s hsm
        rw [hRetm1_eq]
        exact mem_sdiff.2 ⟨mem_union_left _ hmem,
          fun hD => Finset.disjoint_left.1 hDm_disj_Retm hD hmem⟩
      · have hq_s : α.take (s - tm + 2) ∈ SCLarge.fwdPaths G pm vm (s - tm) :=
          fwdPaths_take G hα (by omega)
        have hq_last : (α.take (s - tm + 2)).getLastD pm = vtx x u s := by
          have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
          have hnet : α.take (s - tm + 2) ≠ [] := by
            intro he; have := congrArg List.length he
            rw [List.length_take, hαlen, List.length_nil] at this; omega
          rw [getLastD_eq_getElem hnet]
          have hlt : (α.take (s - tm + 2)).length = s - tm + 2 := by
            rw [List.length_take, hαlen]; omega
          trans (α.take (s - tm + 2))[s - tm + 1]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take]
            simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop,
              vtx_eq_getElem (by omega : s < u.length)]
            congr 1; omega
        have hmemF : vtx x u s ∈ Fm := by
          simp only [hFm, fwdSet, mem_biUnion, mem_range, mem_image]
          exact ⟨s - tm, by omega, α.take (s - tm + 2), hq_s, hq_last⟩
        have hnotD : vtx x u s ∉ Dm := by
          rw [← hq_last, mem_dropSub_iff G d hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
            hpend_eq hvend_eq (by omega) hq_s]
          rintro ⟨t, ht⟩
          have h1 := congrArg List.length ht
          have h2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
          have h3 := ((mem_fwdPaths_iff G).1 hq_s).2.2.2.1
          simp [h2, h3] at h1; omega
        rw [hRetm1_eq]
        exact mem_sdiff.2 ⟨mem_union_right _ hmemF, hnotD⟩
    have hv_end_in_Dm : v_end ∈ Dm := by
      have hαlast : α.getLastD pm = v_end := by
        have hαne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
        have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
        rw [getLastD_eq_getElem hαne, hvend_eq]; congr 1; omega
      rw [← hαlast]
      exact (mem_dropSub_iff G d hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
        hpend_eq hvend_eq (by omega) hα).2 (List.prefix_refl α)
    have hRetm1_not_vend : vtx x u (batAt R θ (m + 1)).start ∉ retInt G R θ a₀ x u (m + 1) := by
      rw [← hsucc_start, hRetm1_eq, mem_sdiff]
      exact fun h => h.2 hv_end_in_Dm
    have hRetm1_adj : ∀ y ∈ retInt G R θ a₀ x u (m + 1),
        G.Adj (vtx x u (batAt R θ (m + 1)).start) y → y = prd a₀ u (batAt R θ (m + 1)).start := by
      intro y hy hadj_y
      rw [← hsucc_start] at hadj_y ⊢
      rw [hRetm1_eq, mem_sdiff, bInt, mem_union] at hy
      have hαlast : α.getLastD pm = v_end := by
        have hαne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
        have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
        rw [getLastD_eq_getElem hαne, hvend_eq]; congr 1; omega
      rcases hy.1 with hyR | hyF
      · exfalso
        have hno := (hchkm.2.2 lm hbm.1 (by omega) α hα).2.2 y (mem_insert_of_mem hyR)
        exact hno (hαlast.symm ▸ hadj_y)
      · simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hyF
        obtain ⟨jy, hjyT, qy, hqy, hqylast⟩ := hyF
        rcases fwdSet_adj_classify G hbm.2.2.2 hchkm.2.1 (by omega) hjyT hα hqy
          (by rw [hαlast, hqylast]; exact hadj_y) with hcase | hcase
        · exfalso
          have hyD : y ∈ Dm := by
            rw [← hqylast, mem_dropSub_iff G d hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2 hα
              hpend_eq hvend_eq hjyT hqy]
            exact ⟨[qy.getLastD pm], hcase.symm⟩
          exact hy.2 hyD
        · have hqylen := ((mem_fwdPaths_iff G).1 hqy).2.2.2.1
          have hαlen := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
          have hlen_c := congrArg List.length hcase
          simp [hqylen, hαlen] at hlen_c
          have hqyne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hqy).1
          have hqy_eq : qy = α.take (lm + 1) := by
            have := congrArg List.dropLast hcase
            rw [List.dropLast_concat, List.dropLast_eq_take, hαlen] at this
            exact this.symm
          rw [← hqylast, getLastD_eq_getElem hqyne, ← hpend_def, hpend_eq]
          trans qy[lm]'(by omega)
          · congr 1; omega
          · simp only [hqy_eq, List.getElem_take]
    -- Now glue `retInt (m + 1)` and `fwdSet` of batch `m + 1` to get `IsTree (bInt (m + 1)) x`
    have hadj_m1 : G.Adj p_end v_end := prd_adj_vtx_of_rtPre G hadj0 hu htm_le
    have hFm1_tree := isTree_fwdSet G (hsucc_start ▸ hadj_m1) (by omega) hbm1.2.2.2 hchkm1.2.1
    have hdisj1 : Disjoint (retInt G R θ a₀ x u (m + 1))
        (fwdSet G (prd a₀ u (batAt R θ (m + 1)).start) (vtx x u (batAt R θ (m + 1)).start)
          (batAt R θ (m + 1)).dep) := by
      rw [Finset.disjoint_left]
      intro y hyR hyF
      simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hyF
      obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
      cases j with
      | zero =>
        obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
        have hy_eq : y = vtx x u (batAt R θ (m + 1)).start := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
        exact hRetm1_not_vend (hy_eq ▸ hyR)
      | succ j' =>
        have hnot := (hchkm1.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
        rw [hqlast] at hnot
        exact hnot (mem_insert_of_mem hyR)
    have hpend_ret : prd a₀ u (batAt R θ (m + 1)).start ∈ retInt G R θ a₀ x u (m + 1) := by
      have hpos : 0 < (batAt R θ (m + 1)).start := by rw [← hsucc_start]; omega
      have heq : prd a₀ u (batAt R θ (m + 1)).start = vtx x u ((batAt R θ (m + 1)).start - 1) := by
        rw [prd_eq_getElem hpos (by omega), vtx_eq_getElem (by omega)]
      exact heq ▸ hRetm1_vtx _ (by omega)
    have hbridge1 : ∀ y₁ ∈ retInt G R θ a₀ x u (m + 1),
        ∀ y₂ ∈ fwdSet G (prd a₀ u (batAt R θ (m + 1)).start) (vtx x u (batAt R θ (m + 1)).start)
          (batAt R θ (m + 1)).dep,
        G.Adj y₁ y₂ → y₁ = prd a₀ u (batAt R θ (m + 1)).start ∧
          y₂ = vtx x u (batAt R θ (m + 1)).start := by
      intro y₁ hy₁ y₂ hy₂ hadj12
      simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy₂
      obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
      cases j with
      | zero =>
        obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
        have hy2eq : y₂ = vtx x u (batAt R θ (m + 1)).start := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
        exact ⟨hRetm1_adj y₁ hy₁ (hy2eq ▸ hadj12.symm), hy2eq⟩
      | succ j' =>
        exfalso
        have hno := (hchkm1.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁ (mem_insert_of_mem hy₁)
        exact hno (hqlast.symm ▸ hadj12.symm)
    refine ⟨fun _ => ⟨hRetm1_tree, hRetm1_vtx, hRetm1_not_vend, hRetm1_adj⟩, ?_⟩
    exact (isTree_glue G hRetm1_tree hFm1_tree.1 hdisj1 hpend_ret (hsucc_start ▸ hadj_m1) hbridge1).1

end batch_tree

/-! ## Section 5: `extSet` step bijection and the [J5] induction -/

section j5_step

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private lemma mem_extSet_iff {a₀ x : V} {u u' : List V} {j : ℕ} :
    u' ∈ extSet G a₀ x u j ↔ u' ∈ rtPre G a₀ x (u.length - 1 + j) ∧ u <+: u' := by
  unfold extSet; rw [mem_filter]

private lemma extSet_zero {a₀ x : V} {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    extSet G a₀ x u 0 = {u} := by
  have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
  ext u'
  rw [mem_extSet_iff, mem_singleton]
  constructor
  · rintro ⟨hu', ⟨tail, rfl⟩⟩
    have hlen' := ((mem_rtPre_iff G).1 hu').2.2.2.1
    simp only [List.length_append] at hlen'
    have htnil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [htnil]
  · rintro rfl
    exact ⟨by simpa [hulen] using hu, List.prefix_refl _⟩

private lemma extSet_step_props {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    (hret_u : ∀ s < (batAt R θ k).start, vtx x u s ∈ retInt G R θ a₀ x u k)
    (hp0_inc : prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k))
    {m : ℕ} (hm : m < (batAt R θ k).len)
    {u'' : List V} (hu'' : u'' ∈ extSet G a₀ x u m) :
    G.Adj (prd a₀ u'' ((batAt R θ k).start + m)) (vtx x u'' ((batAt R θ k).start + m)) ∧
    vtx x u'' ((batAt R θ k).start + m) ∈ bInt G R θ a₀ x u k ∧
    ∀ v ∈ kidsF G (prd a₀ u'' ((batAt R θ k).start + m)) (vtx x u'' ((batAt R θ k).start + m)),
      u'' ++ [v] ∈ extSet G a₀ x u (m + 1) ∧ v ∈ bInt G R θ a₀ x u k := by
  set t := (batAt R θ k).start with ht
  set p₀ := prd a₀ u t with hp0
  set v₀ := vtx x u t with hv0
  have hbk := batAt_bounds hR hθ hk
  have hulen : u.length = t + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  obtain ⟨hu''_rt, hpre⟩ := (mem_extSet_iff G).1 hu''
  have hu''_rt' : u'' ∈ rtPre G a₀ x (t + m) := by simpa [hulen] using hu''_rt
  have hu''len : u''.length = t + m + 1 := ((mem_rtPre_iff G).1 hu''_rt').2.2.2.1
  have hadj_m : G.Adj (prd a₀ u'' (t + m)) (vtx x u'' (t + m)) :=
    prd_adj_vtx_of_rtPre G hadj0 hu''_rt' le_rfl
  -- Forward path `q` of `u''` inside batch `k`
  have hp0_eq : prd a₀ u'' t = p₀ := prd_of_prefix hpre (by omega)
  have hv0_eq : vtx x u'' t = v₀ := vtx_of_prefix hpre (by omega)
  set q := p₀ :: (u''.drop t).take (m + 1) with hq_def
  have hq : q ∈ SCLarge.fwdPaths G p₀ v₀ m := by
    have := spine_mem_fwdPaths G hadj0 hu''_rt' (t₀ := t) (len := m) le_rfl
    rwa [hp0_eq, hv0_eq] at this
  have hqlen : q.length = m + 2 := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
  have hqne : q ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq).1
  have hqlast : q.getLastD p₀ = vtx x u'' (t + m) := by
    rw [getLastD_eq_getElem hqne]
    trans q[m + 1]'(by omega)
    · congr 1; omega
    · simp only [hq_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop,
        vtx_eq_getElem (by omega : t + m < u''.length)]
  have hz_mem : vtx x u'' (t + m) ∈ bInt G R θ a₀ x u k := by
    refine mem_union_right _ ?_
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨m, by omega, q, hq, hqlast⟩
  refine ⟨hadj_m, hz_mem, ?_⟩
  intro v hv
  simp only [kidsF, mem_erase, SimpleGraph.mem_neighborFinset] at hv
  obtain ⟨hv_ne_a, hv_adj⟩ := hv
  have hq_pred : q[m]'(by omega) = prd a₀ u'' (t + m) := by
    cases m with
    | zero =>
      simpa [hq_def] using hp0_eq.symm
    | succ m' =>
      rw [prd_eq_getElem (by omega) (by omega)]
      simp only [hq_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      rfl
  have hchkk := (hlive k le_rfl).2.2
  have hv_not_q : v ∉ q :=
    fwdPaths_child_not_mem G hchkk hp0_inc hq (by omega) (hqlast.symm ▸ hv_adj)
      (hq_pred.symm ▸ hv_ne_a)
  have hqv : q ++ [v] ∈ SCLarge.fwdPaths G p₀ v₀ (m + 1) :=
    fwdPaths_append G hq (hqlast.symm ▸ hv_adj) hv_not_q
  have hv_not_inc : v ∉ insert a₀ (retInt G R θ a₀ x u k) := by
    have hnot := (hchkk.2.2 (m + 1) (by omega) (by omega) _ hqv).2.1
    simpa using hnot
  have hv_ne_a0 : v ≠ a₀ := fun h => hv_not_inc (h ▸ mem_insert_self _ _)
  have hv_not_ret : v ∉ retInt G R θ a₀ x u k := fun h => hv_not_inc (mem_insert_of_mem h)
  have hv_not_u'' : v ∉ u'' := by
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨idx, hidx, rfl⟩ := hmem
    by_cases hidx_t : idx < t
    · have h1 : u''[idx]'hidx = vtx x u idx := by
        rw [← vtx_eq_getElem hidx, vtx_of_prefix hpre (by omega)]
      exact hv_not_ret (h1 ▸ hret_u idx hidx_t)
    · have h2 : u''[idx]'hidx = q[idx - t + 1]'(by omega) := by
        simp only [hq_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
        congr 1; omega
      exact hv_not_q (h2 ▸ List.getElem_mem (by omega))
  have hv_mem_bInt : v ∈ bInt G R θ a₀ x u k := by
    refine mem_union_right _ ?_
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨m + 1, by omega, q ++ [v], hqv, by simp⟩
  refine ⟨?_, hv_mem_bInt⟩
  obtain ⟨hh'', hnd'', hch'', _, ha0''⟩ := (mem_rtPre_iff G).1 hu''_rt'
  have hu''ne : u'' ≠ [] := Walks.ne_nil_of_head hh''
  rw [mem_extSet_iff, mem_rtPre_iff]
  refine ⟨⟨?_, ?_, ?_, by simp [hu''len, hulen]; omega, ?_⟩, hpre.trans (List.prefix_append u'' [v])⟩
  · rwa [List.head?_append_of_ne_nil _ hu''ne]
  · exact List.nodup_append.2 ⟨hnd'', List.nodup_singleton _, fun w hw w' hw' => by
      simp at hw'; subst hw'; exact fun he => hv_not_u'' (he ▸ hw)⟩
  · refine List.isChain_append.2 ⟨hch'', List.isChain_singleton _, fun a ha b hb => ?_⟩
    simp at hb; subst hb
    have ha_eq : a = vtx x u'' (t + m) := by
      have := ((Walks.getLastD_eq_iff (a := x) hu''ne).2 ha).symm
      rw [this, getLastD_eq_getElem hu''ne, vtx_eq_getElem (by omega)]
      congr 1; omega
    rwa [ha_eq]
  · simp [ha0'', hv_ne_a0.symm]

private lemma extSet_succ_eq_biUnion {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    (hret_u : ∀ s < (batAt R θ k).start, vtx x u s ∈ retInt G R θ a₀ x u k)
    (hp0_inc : prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k))
    {m : ℕ} (hm : m < (batAt R θ k).len) :
    extSet G a₀ x u (m + 1) =
      (extSet G a₀ x u m).biUnion (fun u'' =>
        (kidsF G (prd a₀ u'' ((batAt R θ k).start + m))
          (vtx x u'' ((batAt R θ k).start + m))).image (fun v => u'' ++ [v])) := by
  set t := (batAt R θ k).start with ht
  have hulen : u.length = t + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  ext u'
  simp only [mem_biUnion, mem_image]
  constructor
  · intro hu'
    obtain ⟨hu'_rt, hpre⟩ := (mem_extSet_iff G).1 hu'
    obtain ⟨hh', hnd', hch', hlen', ha0'⟩ := (mem_rtPre_iff G).1 hu'_rt
    have hne' : u' ≠ [] := Walks.ne_nil_of_head hh'
    set u'' := u'.dropLast with hu''_def
    set v := u'.getLast hne' with hv_def
    have hu'_eq : u' = u'' ++ [v] := (List.dropLast_append_getLast hne').symm
    have hu''len : u''.length = t + m + 1 := by
      simp [hu''_def, hlen', hulen]; omega
    have hu''ne : u'' ≠ [] := by intro he; simp [he] at hu''len
    have hu''_pre : u <+: u'' := by
      obtain ⟨tail, htail⟩ := hpre
      have htnil : tail ≠ [] := by
        intro h0; subst h0; simp at htail
        have := congrArg List.length htail; omega
      refine ⟨tail.dropLast, ?_⟩
      rw [hu''_def, ← htail, List.dropLast_append_of_ne_nil htnil]
    have hnd_s := List.nodup_append.1 (hu'_eq ▸ hnd')
    have hch_s := List.isChain_append.1 (hu'_eq ▸ hch')
    have hu''_mem : u'' ∈ extSet G a₀ x u m := by
      rw [mem_extSet_iff, mem_rtPre_iff]
      refine ⟨⟨?_, hnd_s.1, hch_s.1, by omega, fun h => ha0' (by rw [hu'_eq]; exact List.mem_append_left _ h)⟩,
        hu''_pre⟩
      rwa [hu'_eq, List.head?_append_of_ne_nil _ hu''ne] at hh'
    refine ⟨u'', hu''_mem, v, ?_, hu'_eq.symm⟩
    simp only [kidsF, mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · intro heq
      cases htm0 : t + m with
      | zero =>
        simp only [htm0, prd, ↓reduceIte] at heq
        exact ha0' (by rw [hu'_eq, heq]; exact List.mem_append_right _ (by simp))
      | succ s' =>
        rw [htm0, prd_eq_getElem (by omega) (by omega)] at heq
        have hv_in_u'' : v ∈ u'' := heq ▸ List.getElem_mem (by omega)
        exact hnd_s.2.2 v hv_in_u'' v (by simp) rfl
    · have hlast_eq : u''.getLastD x = vtx x u'' (t + m) := by
        rw [getLastD_eq_getElem hu''ne, vtx_eq_getElem (by omega)]; congr 1; omega
      rw [← hlast_eq]
      exact hch_s.2.2 _ ((Walks.getLastD_eq_iff hu''ne).1 rfl) v (by simp)
  · rintro ⟨u'', hu'', v, hv, rfl⟩
    exact (extSet_step_props G d hR hθ hadj0 hk hu hlive hret_u hp0_inc hm hu'').2.2 v hv |>.1

private lemma extSet_succ_sum {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    (hret_u : ∀ s < (batAt R θ k).start, vtx x u s ∈ retInt G R θ a₀ x u k)
    (hp0_inc : prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k))
    {m : ℕ} (hm : m < (batAt R θ k).len) (F : List V → ℝ) :
    ∑ u' ∈ extSet G a₀ x u (m + 1), F u' =
      ∑ u'' ∈ extSet G a₀ x u m,
        ∑ v ∈ kidsF G (prd a₀ u'' ((batAt R θ k).start + m))
          (vtx x u'' ((batAt R θ k).start + m)), F (u'' ++ [v]) := by
  rw [extSet_succ_eq_biUnion G d hR hθ hadj0 hk hu hlive hret_u hp0_inc hm, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u'' _ => ?_
    rw [Finset.sum_image]
    intro v₁ _ v₂ _ heq
    exact List.cons.inj (List.append_cancel_left heq) |>.1
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [mem_image] at hw1 hw2
    obtain ⟨v₁, _, rfl⟩ := hw1
    obtain ⟨v₂, _, heq⟩ := hw2
    have hdl := congrArg List.dropLast heq
    simp only [List.dropLast_concat] at hdl
    exact hne hdl.symm

end j5_step

/-! ## Main theorem [J5] -/

private lemma partP_append_step {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {K NB : ℕ}
    (lam : V → ℝ) (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) (a₀ x : V)
    {k m : ℕ} (hk : k < nBat R θ) (hm : m < (batAt R θ k).len)
    {u u'' : List V} (hulen : u.length = (batAt R θ k).start + 1)
    (hu''len : u''.length = (batAt R θ k).start + m + 1)
    (hpre_u : u <+: u'') (v : V) (σ : V → Bool) :
    partP G d lam R θ a₀ x (u'' ++ [v]) (batAt R θ k).start ((batAt R θ k).start + (m + 1)) σ =
      partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + m) σ *
        (-dAStep G d lam (bInt G R θ a₀ x u k)
          (prd a₀ u'' ((batAt R θ k).start + m)) (vtx x u'' ((batAt R θ k).start + m)) v σ) := by
  set t := (batAt R θ k).start
  have hpre_v : u'' <+: u'' ++ [v] := List.prefix_append u'' [v]
  have hvtx_succ : vtx x (u'' ++ [v]) (t + m + 1) = v := by
    rw [vtx_eq_getElem (by simp [hu''len])]
    simp [hu''len]
  unfold partP
  rw [show t + (m + 1) = (t + m) + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
  refine congrArg₂ (fun a b : ℝ => a * b) ?_ ?_
  · refine Finset.prod_congr rfl fun s hs => ?_
    have hst : t ≤ s ∧ s < t + m := Finset.mem_Ico.1 hs
    have hbat : batOf R θ s = k := batOf_eq_of_mem R hR θ hk hst.1 (by omega)
    unfold stepF
    rw [hbat, bInt_of_prefix G R hR θ hk (hpre_u.trans hpre_v) (by omega),
      bInt_of_prefix G R hR θ hk hpre_u (by omega),
      prd_of_prefix hpre_v (by omega),
      vtx_of_prefix hpre_v (by omega),
      vtx_of_prefix hpre_v (by omega)]
  · unfold stepF
    have hbat : batOf R θ (t + m) = k := batOf_eq_of_mem R hR θ hk (by omega) (by omega)
    rw [hbat, bInt_of_prefix G R hR θ hk (hpre_u.trans hpre_v) (by omega),
      prd_of_prefix hpre_v (by omega),
      vtx_of_prefix hpre_v (by omega),
      hvtx_succ]

/-- **[J5]** (`proof/batches.md:62-66`). -/
theorem j5_proof {d : ℕ} (hd : 2 ≤ d) (hJ3 : J3Stmt d) : J5Stmt d := by
  intro lamLo Cb c0 K hlo V _ _ G _ hdeg lam O W a₀ x hrow R hR θ hθ k hk u hu hlive σ hσ
  have hlam_nn : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hulen : u.length = (batAt R θ k).start + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  -- Tree structure of `bInt` and incoming-prefix membership from Section 4
  have htree_ind := retInt_bInt_tree_ind G d hR hθ hrow.dart hk hu hlive k le_rfl
  have hTreg : TreeReg G d lamLo lam (bInt G R θ a₀ x u k) x :=
    ⟨htree_ind.2.1, htree_ind.2.2.1, htree_ind.2.2.2, fun y _ => hrow.lam_ok y⟩
  have hret_u : ∀ s < (batAt R θ k).start, vtx x u s ∈ retInt G R θ a₀ x u k := by
    intro s hs
    cases k with
    | zero => rw [batAt_start_zero R hR θ hk] at hs; omega
    | succ k' => exact (htree_ind.1 (Nat.succ_pos k')).2.1 s hs
  have hp0_inc : prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k) := by
    cases k with
    | zero =>
      rw [batAt_start_zero R hR θ hk]; simp [prd]
    | succ k' =>
      have hpos : 0 < (batAt R θ (k' + 1)).start := by
        have h1 := batAt_end_le R hR θ (by omega : 0 < k' + 1) hk
        have h2 := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
        omega
      have heq : prd a₀ u (batAt R θ (k' + 1)).start = vtx x u ((batAt R θ (k' + 1)).start - 1) := by
        rw [prd_eq_getElem hpos (by omega), vtx_eq_getElem (by omega)]
      exact mem_insert_of_mem (heq ▸ hret_u _ (by omega))
  -- Core iteration of (J3) for `0 ≤ m ≤ (batAt R θ k).len`
  have hiter : ∀ m ≤ (batAt R θ k).len,
      piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
        (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
          (vtx x u (batAt R θ k).start)) σ =
        (∑ u' ∈ extSet G a₀ x u m, ((d : ℝ)⁻¹) ^ m *
          partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + m) σ *
          piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
            (SCCutsPre.Yrow (SCProb.hcMu G lam)
              (prd a₀ u' ((batAt R θ k).start + m)) (vtx x u' ((batAt R θ k).start + m))) σ) +
        ∑ j ∈ range m, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
          partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + j) σ *
          eStep G lam (prd a₀ u'' ((batAt R θ k).start + j))
            (vtx x u'' ((batAt R θ k).start + j)) *
          piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
            (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' ((batAt R θ k).start + j)) τ -
              SCCutsPre.occB (vtx x u'' ((batAt R θ k).start + j)) τ) σ := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [extSet_zero G hu]
      simp [partP]
    | succ m ih =>
      intro hm
      have hml : m < (batAt R θ k).len := by omega
      have hstep :
          ∑ u'' ∈ extSet G a₀ x u m, ((d : ℝ)⁻¹) ^ m *
            partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + m) σ *
            piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
              (SCCutsPre.Yrow (SCProb.hcMu G lam)
                (prd a₀ u'' ((batAt R θ k).start + m)) (vtx x u'' ((batAt R θ k).start + m))) σ =
          (∑ u' ∈ extSet G a₀ x u (m + 1), ((d : ℝ)⁻¹) ^ (m + 1) *
            partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + (m + 1)) σ *
            piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
              (SCCutsPre.Yrow (SCProb.hcMu G lam)
                (prd a₀ u' ((batAt R θ k).start + (m + 1)))
                (vtx x u' ((batAt R θ k).start + (m + 1)))) σ) +
          ∑ u'' ∈ extSet G a₀ x u m, ((d : ℝ)⁻¹) ^ m *
            partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + m) σ *
            eStep G lam (prd a₀ u'' ((batAt R θ k).start + m))
              (vtx x u'' ((batAt R θ k).start + m)) *
            piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
              (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' ((batAt R θ k).start + m)) τ -
                SCCutsPre.occB (vtx x u'' ((batAt R θ k).start + m)) τ) σ := by
        rw [extSet_succ_sum G d hR hθ hrow.dart hk hu hlive hret_u hp0_inc hml,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u'' hu'' => ?_
        have hprops := extSet_step_props G d hR hθ hrow.dart hk hu hlive hret_u hp0_inc hml hu''
        obtain ⟨hadj_m, hz_mem, hkids⟩ := hprops
        have hnbrs : ∀ y, G.Adj (vtx x u'' ((batAt R θ k).start + m)) y →
            y = prd a₀ u'' ((batAt R θ k).start + m) ∨ y ∈ bInt G R θ a₀ x u k := by
          intro y hy
          by_cases hya : y = prd a₀ u'' ((batAt R θ k).start + m)
          · exact Or.inl hya
          · refine Or.inr (hkids y ?_).2
            simp only [kidsF, mem_erase, SimpleGraph.mem_neighborFinset]
            exact ⟨hya, hy⟩
        have hj3 := hJ3 lamLo V G hdeg lam hlam_nn (bInt G R θ a₀ x u k) x
          (prd a₀ u'' ((batAt R θ k).start + m)) (vtx x u'' ((batAt R θ k).start + m))
          hTreg hz_mem hadj_m hnbrs σ hσ
        rw [hj3, mul_add, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun v hv => ?_
          obtain ⟨hu''_rt, hpre_u⟩ := (mem_extSet_iff G).1 hu''
          have hu''len : u''.length = (batAt R θ k).start + m + 1 := by
            have := ((mem_rtPre_iff G).1 hu''_rt).2.2.2.1; omega
          have hprd_succ : prd a₀ (u'' ++ [v]) ((batAt R θ k).start + (m + 1)) =
              vtx x u'' ((batAt R θ k).start + m) := by
            rw [prd_eq_getElem (by omega) (by simp [hu''len]; omega), vtx_eq_getElem (by omega)]
            trans (u'' ++ [v])[(batAt R θ k).start + m]'(by simp [hu''len])
            · rfl
            · rw [List.getElem_append_left (by omega)]
          have hvtx_succ : vtx x (u'' ++ [v]) ((batAt R θ k).start + (m + 1)) = v := by
            rw [vtx_eq_getElem (by simp [hu''len]; omega)]
            trans (u'' ++ [v])[u''.length]'(by simp)
            · congr 1; omega
            · simp
          have hpart := partP_append_step G d lam R hR θ a₀ x hk hml hulen hu''len hpre_u v σ
          rw [hprd_succ, hvtx_succ, hpart, pow_succ]
          have halg : ∀ A B C D E : ℝ, -(A * B * (C * D * E)) = A * C * (B * -D) * E :=
            fun _ _ _ _ _ => by ring
          exact halg _ _ _ _ _
        · exact (mul_assoc _ _ _).symm
      rw [ih (by omega), Finset.sum_range_succ, hstep]
      have hadd : ∀ A B C : ℝ, A + C + B = A + (B + C) := fun _ _ _ => by ring
      exact hadd _ _ _
  -- Conclude (J5) from `hiter (batAt R θ k).len le_rfl`
  have hmain := hiter (batAt R θ k).len le_rfl
  have hcancel :
      (∑ u' ∈ extSet G a₀ x u (batAt R θ k).len, ((d : ℝ)⁻¹) ^ (batAt R θ k).len *
        partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len) σ *
        SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
          (vtx x u' ((batAt R θ k).start + (batAt R θ k).len)) σ) -
      (∑ u' ∈ extSet G a₀ x u (batAt R θ k).len, ((d : ℝ)⁻¹) ^ (batAt R θ k).len *
        partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len) σ *
        (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
            (vtx x u' ((batAt R θ k).start + (batAt R θ k).len)) σ -
          piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
            (SCCutsPre.Yrow (SCProb.hcMu G lam)
              (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
              (vtx x u' ((batAt R θ k).start + (batAt R θ k).len))) σ)) =
      ∑ u' ∈ extSet G a₀ x u (batAt R θ k).len, ((d : ℝ)⁻¹) ^ (batAt R θ k).len *
        partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len) σ *
        piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
          (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
            (vtx x u' ((batAt R θ k).start + (batAt R θ k).len))) σ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have halg : ∀ A B C : ℝ, A * B - A * (B - C) = A * C := fun _ _ _ => by ring
    exact halg _ _ _
  have hfin : ∀ Y P S₁ S₂ S₃ E : ℝ, P = S₃ + E → S₁ - S₂ = S₃ →
      Y = (Y - P) + S₁ - S₂ + E := fun _ _ _ _ _ _ h1 h2 => by linarith
  exact hfin _ _ _ _ _ _ hmain hcancel

end CritFPTAS.SCBatches.N
