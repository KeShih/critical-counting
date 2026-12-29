import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCBatchesStmtsHb
import CritFPTAS.SCPositiveN_nl_red
import CritFPTAS.SCPositiveN_nl_step

/-!
# SC-BATCHES node [COEF-OMIT] `coef_omit`: proof (the frozen type `CoefOmitStmt`)

Source: `proof/cuts.md:126`, `proof/batches.md:75`, `proof/batches.md:184-186`.
Inputs: [HB-BRIDGE] (`HbBridgePosStmt d`). Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Section 0: Small list `getLastD` helpers -/

private lemma getLastD_eq_getLast {α : Type*} :
    ∀ {l : List α} (hne : l ≠ []) (dv : α), l.getLastD dv = l.getLast hne
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => rfl
  | _ :: b :: t, _, dv => getLastD_eq_getLast (List.cons_ne_nil b t) dv

private lemma getLastD_mem {α : Type*} {l : List α} (hne : l ≠ []) (dv : α) :
    l.getLastD dv ∈ l := by
  rw [getLastD_eq_getLast hne]; exact List.getLast_mem hne

private lemma getLastD_congr {α : Type*} {l : List α} (hne : l ≠ []) (d₁ d₂ : α) :
    l.getLastD d₁ = l.getLastD d₂ := by
  rw [getLastD_eq_getLast hne, getLastD_eq_getLast hne]

private lemma getLastD_cons_of_ne_nil {α : Type*} (a : α) {t : List α} (hne : t ≠ []) (dv : α) :
    (a :: t).getLastD dv = t.getLastD a := by
  cases t with | nil => exact absurd rfl hne | cons _ _ => rfl

private lemma getLastD_append_right {α : Type*} {l₁ l₂ : List α} (hne : l₂ ≠ []) (d₁ d₂ : α) :
    (l₁ ++ l₂).getLastD d₁ = l₂.getLastD d₂ := by
  induction l₁ generalizing d₁ with
  | nil => exact getLastD_congr hne d₁ d₂
  | cons a t ih =>
    rw [List.cons_append, getLastD_cons_of_ne_nil a (List.append_ne_nil_of_right_ne_nil t hne)]
    exact ih a

private lemma getElem_cons_of_pos {α : Type*} (a : α) (t : List α) {i : ℕ}
    (hi0 : 0 < i) (hi : i < (a :: t).length) :
    (a :: t)[i]'hi = t[i - 1]'(by simp at hi; omega) := by
  cases i with | zero => omega | succ n => rfl

private lemma getLastD_append_tail {α : Type*} {l₁ l₂ : List α} (hne : l₂.tail ≠ []) (d₁ d₂ : α) :
    (l₁ ++ l₂.tail).getLastD d₁ = l₂.getLastD d₂ := by
  cases l₂ with
  | nil => simp at hne
  | cons a t =>
    simp only [List.tail_cons] at hne ⊢
    rw [getLastD_append_right hne d₁ a, getLastD_eq_getLast hne,
      getLastD_eq_getLast (List.cons_ne_nil a t), List.getLast_cons hne]

private lemma getLastD_append_tail_dropLast {α : Type*} {l₁ l₂ : List α}
    (htne : l₂.tail ≠ []) (htdl : l₂.tail.dropLast ≠ []) (d₁ d₂ : α) :
    (l₁ ++ l₂.tail.dropLast).getLastD d₁ = l₂.dropLast.getLastD d₂ := by
  cases l₂ with
  | nil => simp at htne
  | cons a t =>
    simp only [List.tail_cons] at htne htdl ⊢
    rw [List.dropLast_cons_of_ne_nil htne, getLastD_append_right htdl d₁ a,
      getLastD_eq_getLast htdl, getLastD_eq_getLast (List.cons_ne_nil a _), List.getLast_cons htdl]

/-! ## Section 1: Batch-list arithmetic and prefix-determinedness -/

section batches

private lemma blkStart_mono {K NB : ℕ} (θ : RPar K NB) {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) :
    blkStart θ h₁ ≤ blkStart θ h₂ := by
  unfold blkStart
  refine Finset.sum_le_sum fun h' _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

private lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  simp [blkStart]

private lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ ((h : ℕ) + 1) = blkStart θ h + θ.1 h := by
  unfold blkStart
  have hsplit : ∀ h' : Fin K,
      (if (h' : ℕ) < (h : ℕ) + 1 then θ.1 h' else 0) =
        (if (h' : ℕ) < (h : ℕ) then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : (h' : ℕ) ≠ (h : ℕ) := fun e => heq (Fin.ext e)
      by_cases hlt : (h' : ℕ) < (h : ℕ)
      · have hlt1 : (h' : ℕ) < (h : ℕ) + 1 := by omega
        simp [heq, hlt, hlt1]
      · have hnot : ¬ (h' : ℕ) < (h : ℕ) + 1 := by omega
        simp [heq, hlt, hnot]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Contiguous positive-length batch chain spanning `[a, b)`. -/
private structure BatChain (L : List Bat) (a b : ℕ) : Prop where
  len_pos : ∀ i (hi : i < L.length), 1 ≤ L[i].len
  start_zero : ∀ hne : L ≠ [], (L[0]'(List.length_pos_iff.2 hne)).start = a
  step : ∀ i (hi : i + 1 < L.length), (L[i]'(by omega)).start + (L[i]'(by omega)).len = L[i + 1].start
  end_eq : ∀ hne : L ≠ [],
    (L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hne) one_pos)).start +
      (L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hne) one_pos)).len = b
  nil_eq : L = [] → a = b

private lemma batChain_nil (a : ℕ) : BatChain [] a a :=
  ⟨fun _ hi => absurd hi (by simp), fun h => absurd rfl h, fun _ hi => absurd hi (by simp),
    fun h => absurd rfl h, fun _ => rfl⟩

private lemma batChain_append {L₁ L₂ : List Bat} {a b c : ℕ}
    (h₁ : BatChain L₁ a b) (h₂ : BatChain L₂ b c) : BatChain (L₁ ++ L₂) a c := by
  constructor
  · intro i hi
    rw [List.length_append] at hi
    by_cases h1 : i < L₁.length
    · rw [List.getElem_append_left h1]; exact h₁.len_pos i h1
    · rw [List.getElem_append_right (by omega)]; exact h₂.len_pos (i - L₁.length) (by omega)
  · intro hne
    by_cases h1 : L₁ = []
    · subst h1
      have h2 : L₂ ≠ [] := by simpa using hne
      have hab : a = b := h₁.nil_eq rfl
      simpa [hab] using h₂.start_zero h2
    · have h0 : 0 < L₁.length := List.length_pos_iff.2 h1
      rw [List.getElem_append_left h0]
      exact h₁.start_zero h1
  · intro i hi
    rw [List.length_append] at hi
    by_cases h1 : i + 1 < L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact h₁.step i h1
    · by_cases h1eq : i + 1 = L₁.length
      · have hne1 : L₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hne2 : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hL1 : L₁[i]'(by omega) =
            L₁[L₁.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hne1) one_pos) := by
          congr 1; omega
        have hL2 : L₂[i + 1 - L₁.length]'(by omega) = L₂[0]'(List.length_pos_iff.2 hne2) := by
          congr 1; omega
        rw [hL1, hL2, h₁.end_eq hne1, h₂.start_zero hne2]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have e : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
        simp only [e]
        exact h₂.step (i - L₁.length) (by omega)
  · intro hne
    by_cases h2 : L₂ = []
    · subst h2
      have h1 : L₁ ≠ [] := by simpa using hne
      have hbc : b = c := h₂.nil_eq rfl
      simpa [hbc] using h₁.end_eq h1
    · have hlen2 : 0 < L₂.length := List.length_pos_iff.2 h2
      have hge : L₁.length ≤ (L₁ ++ L₂).length - 1 := by rw [List.length_append]; omega
      rw [List.getElem_append_right hge]
      have e : (L₁ ++ L₂).length - 1 - L₁.length = L₂.length - 1 := by rw [List.length_append]; omega
      simp only [e]
      exact h₂.end_eq h2
  · intro hnil
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hnil
    exact (h₁.nil_eq rfl).trans (h₂.nil_eq rfl)

private lemma batChain_block {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) (h : Fin K) :
    BatChain ((List.range (nbIn R (θ.1 h))).map (fun b =>
      ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩))
      (blkStart θ h) (blkStart θ h + θ.1 h) := by
  set ℓ := θ.1 h
  set m := nbIn R ℓ
  have hm_lt : ∀ b < m, b * R < ℓ := by
    intro b hb
    have hdiv : b + 1 ≤ (ℓ + R - 1) / R := hb
    have hmul : (b + 1) * R ≤ ℓ + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 hdiv
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hge_ℓ : ℓ ≤ m * R := by
    have h1 := Nat.lt_div_mul_add (a := ℓ + R - 1) (by omega : 0 < R)
    dsimp only [m, nbIn]
    omega
  constructor
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    have := hm_lt i hi
    omega
  · intro hne
    have hm0 : 0 < m := by
      have := List.length_pos_iff.2 hne
      simpa using this
    simp
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    have hlt : (i + 1) * R < ℓ := hm_lt (i + 1) hi
    rw [Nat.add_mul, one_mul] at hlt
    have hmin : min R (ℓ - i * R) = R := min_eq_left (by omega)
    rw [hmin]; ring
  · intro hne
    have hm0 : 0 < m := by
      have := List.length_pos_iff.2 hne
      simpa using this
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have hlt : (m - 1) * R < ℓ := hm_lt (m - 1) (by omega)
    have hle : ℓ - (m - 1) * R ≤ R := by
      have hmR : m * R = (m - 1) * R + R := by
        calc m * R = (m - 1 + 1) * R := by rw [Nat.sub_add_cancel hm0]
          _ = (m - 1) * R + R := by rw [Nat.add_mul, one_mul]
      rw [hmR] at hge_ℓ
      omega
    rw [min_eq_right hle]; omega
  · intro hnil
    have hm0 : m = 0 := by
      have := congrArg List.length hnil
      simpa using this
    have hℓ0 : ℓ = 0 := by
      have := hge_ℓ; rw [hm0] at this; omega
    omega

private lemma batChain_batches {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) :
    BatChain (batches R θ) 0 (totLen θ) := by
  have htake : ∀ n ≤ K,
      BatChain (((List.finRange K).take n).flatMap (fun h =>
        (List.range (nbIn R (θ.1 h))).map (fun b =>
          ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
            decide (b + 1 = nbIn R (θ.1 h))⟩))) 0 (blkStart θ n) := by
    intro n
    induction n with
    | zero =>
      intro _; simp [blkStart]; exact batChain_nil 0
    | succ m ih =>
      intro hmK
      have htake_eq : (List.finRange K).take (m + 1) =
          (List.finRange K).take m ++ [⟨m, hmK⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake_eq, List.flatMap_append, List.flatMap_singleton]
      refine batChain_append (ih (by omega)) ?_
      rw [blkStart_succ θ ⟨m, hmK⟩]
      exact batChain_block R hR θ ⟨m, hmK⟩
  have hK := htake K le_rfl
  rwa [List.take_of_length_le (by simp), ← totLen] at hK

private lemma batChain_start_strictMono {L : List Bat} {a b : ℕ} (h : BatChain L a b)
    {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    (L[i]'(by omega)).start + (L[i]'(by omega)).len ≤ L[j].start := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases heq : i = m
    · subst heq; exact le_of_eq (h.step i hj)
    · have h1 := ih (by omega) (by omega)
      have h2 := h.step m hj
      have hpos := h.len_pos m (by omega)
      omega

private lemma batChain_start_le {L : List Bat} {a b : ℕ} (h : BatChain L a b)
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    (L[i]'(by omega)).start ≤ L[j].start := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have := batChain_start_strictMono h hlt hj
    have := h.len_pos i (by omega)
    omega

private lemma batChain_filter_len {L : List Bat} {a b : ℕ} (h : BatChain L a b)
    {k s : ℕ} (hk : k < L.length) (hs1 : L[k].start ≤ s) (hs2 : s < L[k].start + L[k].len) :
    (L.filter (fun B => decide (B.start ≤ s))).length = k + 1 := by
  have hsplit : L = L.take (k + 1) ++ L.drop (k + 1) := (List.take_append_drop (k + 1) L).symm
  conv_lhs => rw [hsplit, List.filter_append, List.length_append]
  have htake : (L.take (k + 1)).filter (fun B => decide (B.start ≤ s)) = L.take (k + 1) := by
    rw [List.filter_eq_self]
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨i, hi, rfl⟩ := hB
    rw [List.length_take] at hi
    rw [List.getElem_take]
    have hle : (L[i]'(by omega)).start ≤ L[k].start := batChain_start_le h (by omega) hk
    simp only [decide_eq_true_eq]; omega
  have hdrop : (L.drop (k + 1)).filter (fun B => decide (B.start ≤ s)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨i, hi, rfl⟩ := hB
    rw [List.length_drop] at hi
    rw [List.getElem_drop]
    have hge : L[k].start + L[k].len ≤ (L[k + 1 + i]'(by omega)).start :=
      batChain_start_strictMono h (by omega) (by omega)
    simp only [decide_eq_true_eq]; omega
  rw [htake, hdrop, List.length_nil, add_zero, List.length_take]
  omega

private lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k]'hk :=
  List.getD_eq_getElem _ _ hk

private lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hbc := batChain_batches R hR θ
  have hpos : 1 ≤ (batAt R θ k).len := by
    rw [batAt_eq_getElem R θ hk]; exact hbc.len_pos k hk
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  simp only [batches, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  obtain ⟨h, _, b, _, hB⟩ := hmem
  rw [← hB]
  refine ⟨by rw [hB]; exact hpos, min_le_left _ _, ?_⟩
  unfold depAt
  split_ifs with hb
  · simp only [parSet, mem_product, Fintype.mem_piFinset, depSet, mem_Icc] at hθ
    exact hθ.2 h ⟨b, hb⟩
  · dsimp; omega

private lemma batAt_blk_start_le {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    blkStart θ (batAt R θ k).blk ≤ (batAt R θ k).start := by
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  simp only [batches, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  obtain ⟨h, _, b, _, hB⟩ := hmem
  rw [← hB]; dsimp; omega

private lemma batAt_start_zero {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (hpos : 0 < nBat R θ) : (batAt R θ 0).start = 0 := by
  rw [batAt_eq_getElem R θ hpos]
  exact (batChain_batches R hR θ).start_zero (List.ne_nil_of_length_pos hpos)

private lemma batAt_start_succ {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k : ℕ} (hk : k + 1 < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start := by
  rw [batAt_eq_getElem R θ (by omega), batAt_eq_getElem R θ hk]
  exact (batChain_batches R hR θ).step k hk

private lemma batAt_start_le {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ < nBat R θ) :
    (batAt R θ k₁).start ≤ (batAt R θ k₂).start := by
  rw [batAt_eq_getElem R θ (by omega), batAt_eq_getElem R θ hk₂]
  exact batChain_start_le (batChain_batches R hR θ) h12 hk₂

private lemma batAt_end_le {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ < nBat R θ) :
    (batAt R θ k₁).start + (batAt R θ k₁).len ≤ (batAt R θ k₂).start := by
  rw [batAt_eq_getElem R θ (by omega), batAt_eq_getElem R θ hk₂]
  exact batChain_start_strictMono (batChain_batches R hR θ) h12 hk₂

private lemma batAt_last_end {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (hpos : 0 < nBat R θ) :
    (batAt R θ (nBat R θ - 1)).start + (batAt R θ (nBat R θ - 1)).len = totLen θ := by
  rw [batAt_eq_getElem R θ (Nat.sub_lt hpos one_pos)]
  exact (batChain_batches R hR θ).end_eq (List.ne_nil_of_length_pos hpos)

private lemma batAt_end_le_totLen {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len ≤ totLen θ := by
  have hpos : 0 < nBat R θ := by omega
  by_cases hlast : k = nBat R θ - 1
  · subst hlast; exact le_of_eq (batAt_last_end R hR θ hpos)
  · have h1 := batAt_end_le R hR θ (by omega : k < nBat R θ - 1) (Nat.sub_lt hpos one_pos)
    have h2 := batAt_last_end R hR θ hpos
    omega

private lemma batOf_eq_of_mem {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k s : ℕ} (hk : k < nBat R θ)
    (hs1 : (batAt R θ k).start ≤ s) (hs2 : s < (batAt R θ k).start + (batAt R θ k).len) :
    batOf R θ s = k := by
  unfold batOf
  rw [batAt_eq_getElem R θ hk] at hs1 hs2
  rw [batChain_filter_len (batChain_batches R hR θ) hk hs1 hs2]
  omega

private lemma exists_bat_of_lt_totLen {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {s : ℕ} (hs : s < totLen θ) :
    ∃ k < nBat R θ, (batAt R θ k).start ≤ s ∧ s < (batAt R θ k).start + (batAt R θ k).len := by
  have hbc := batChain_batches R hR θ
  have hpos : 0 < nBat R θ := by
    by_contra h0
    have hnil : batches R θ = [] := List.eq_nil_of_length_eq_zero (by unfold nBat at h0; omega)
    have := hbc.nil_eq hnil
    omega
  have hex : ∃ k, k < nBat R θ ∧ s < (batAt R θ k).start + (batAt R θ k).len :=
    ⟨nBat R θ - 1, Nat.sub_lt hpos one_pos, by rw [batAt_last_end R hR θ hpos]; exact hs⟩
  classical
  let k := Nat.find hex
  have hk_spec : k < nBat R θ ∧ s < (batAt R θ k).start + (batAt R θ k).len := Nat.find_spec hex
  refine ⟨k, hk_spec.1, ?_, hk_spec.2⟩
  cases hk_eq : k with
  | zero => rw [batAt_start_zero R hR θ hpos]; exact Nat.zero_le _
  | succ m =>
    have hnot := Nat.find_min hex (show m < Nat.find hex by change m < k; omega)
    have hmlt : m < nBat R θ := by omega
    have hge : (batAt R θ m).start + (batAt R θ m).len ≤ s := by
      by_contra hlt; push Not at hlt; exact hnot ⟨hmlt, hlt⟩
    rw [hk_eq] at hk_spec
    rwa [batAt_start_succ R hR θ hk_spec.1] at hge

private lemma batOf_lt_of_lt_start {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k s : ℕ} (hk : k < nBat R θ) (hs : s < (batAt R θ k).start) :
    batOf R θ s < k ∧ (batAt R θ (batOf R θ s)).start ≤ s ∧
      s < (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len := by
  have hst_le : (batAt R θ k).start ≤ totLen θ := by
    have := batAt_end_le_totLen R hR θ hk; omega
  obtain ⟨k', hk'lt, hs1, hs2⟩ := exists_bat_of_lt_totLen R hR θ (lt_of_lt_of_le hs hst_le)
  have hbo : batOf R θ s = k' := batOf_eq_of_mem R hR θ hk'lt hs1 hs2
  rw [hbo]
  refine ⟨?_, hs1, hs2⟩
  by_contra hge
  have := batAt_start_le R hR θ (by omega : k ≤ k') hk'lt
  omega

private lemma getD_of_prefix {V : Type} {u u' : List V} (hpre : u <+: u') {s : ℕ}
    (hs : s < u.length) (dv : V) : u'.getD s dv = u.getD s dv := by
  obtain ⟨t, rfl⟩ := hpre
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hs,
    List.getElem_append_left hs]

private lemma vtx_of_prefix {V : Type} {x : V} {u u' : List V} (hpre : u <+: u') {s : ℕ}
    (hs : s < u.length) : vtx x u' s = vtx x u s :=
  getD_of_prefix hpre hs x

private lemma prd_of_prefix {V : Type} {a₀ : V} {u u' : List V} (hpre : u <+: u') {s : ℕ}
    (hs : s ≤ u.length) : prd a₀ u' s = prd a₀ u s := by
  unfold prd
  split_ifs with h0
  · rfl
  · exact getD_of_prefix hpre (by omega) a₀

private lemma retInt_of_prefix {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {k : ℕ} (hk : k < nBat R θ)
    (hpre : u <+: u') (hulen : (batAt R θ k).start < u.length) :
    retInt G R θ a₀ x u' k = retInt G R θ a₀ x u k := by
  unfold retInt
  refine Finset.biUnion_congr rfl fun k' hk' => ?_
  have hk'lt : k' < k := mem_range.1 hk'
  have hs_le := batAt_start_le R hR θ (le_of_lt hk'lt) hk
  have he_le := batAt_end_le R hR θ hk'lt hk
  rw [prd_of_prefix hpre (by omega), vtx_of_prefix hpre (by omega),
    prd_of_prefix hpre (by omega), vtx_of_prefix hpre (by omega)]

private lemma bInt_of_prefix {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {k : ℕ} (hk : k < nBat R θ)
    (hpre : u <+: u') (hulen : (batAt R θ k).start < u.length) :
    bInt G R θ a₀ x u' k = bInt G R θ a₀ x u k := by
  unfold bInt
  rw [retInt_of_prefix G R hR θ hk hpre hulen,
    prd_of_prefix hpre (by omega), vtx_of_prefix hpre hulen]

end batches

/-! ## Section 2: `hbField` outside `I` and `sRow` bounds -/

section hbfield_srow

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma slotStep_slot {d : ℕ} (sl : Walks.SlotLabel G d) {y v : V} (hadj : G.Adj y v) :
    slotStep G d sl y (sl.slot y v) = v := by
  unfold slotStep
  have hex : ∃ u, G.Adj y u ∧ sl.slot y u = sl.slot y v := ⟨v, hadj, rfl⟩
  rw [dif_pos hex]
  exact sl.inj hex.choose_spec.1 hadj hex.choose_spec.2

private lemma wlab_pword {d : ℕ} (sl : Walks.SlotLabel G d) :
    ∀ (a : V) (l : List V), (a :: l).IsChain G.Adj →
      wlab G d sl a (pword G d sl (a :: l)) = (a :: l).getLastD a
  | a, [], _ => by simp [wlab, pword]
  | a, b :: rest, hch => by
    have hab : G.Adj a b := (List.isChain_cons_cons.1 hch).1
    have hrest : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.1 hch).2
    have hpw : pword G d sl (a :: b :: rest) = sl.slot a b :: pword G d sl (b :: rest) := by
      simp [pword]
    rw [hpw, wlab, List.foldl_cons, slotStep_slot G sl hab]
    exact wlab_pword sl b rest hrest

private lemma hbField_eq_zero_of_not_mem {d : ℕ} (sl : Walks.SlotLabel G d) (P : HBProv d)
    (lam : V → ℝ) (I : Finset V) (r : V) (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) {ζ : V}
    (hζ : ζ ∉ I) :
    hbField G d sl P lam I r a0 wv σ ζ = 0 := by
  unfold hbField
  refine Finset.sum_eq_zero fun z hz => ?_
  exfalso
  simp only [mem_filter, freeS, mem_image, ipath, Walks.mem_pfrom] at hz
  obtain ⟨⟨γ, ⟨⟨⟨hh, _, hch⟩, hsub⟩, _⟩, rfl⟩, hlab⟩ := hz
  cases γ with
  | nil => simp at hh
  | cons a rest =>
    simp at hh; subst hh
    have hw : wlab G d sl a (pword G d sl (a :: rest)) = (a :: rest).getLastD a :=
      wlab_pword G sl a rest hch
    rw [hw] at hlab
    have hmem : (a :: rest).getLastD a ∈ a :: rest :=
      getLastD_mem (List.cons_ne_nil _ _) a
    exact hζ (hlab ▸ hsub _ hmem)

private lemma sRow_bounds {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a x : V} (hadj : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a x ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a x ≤ 1 := by
  set μ := SCProb.hcMu G lam
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G hlam
  have hμ1 : ∑ τ, μ τ = 1 := SCPositive.hcMu_sum_one G hlam
  have hocc : ∀ (z : V) (τ : V → Bool), 0 ≤ SCCutsPre.occB z τ ∧ SCCutsPre.occB z τ ≤ 1 :=
    fun z τ => by unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hsub : 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) =
      ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := by
    calc 1 - SCCutsPre.Ex μ (SCCutsPre.occB a)
        = (∑ τ, μ τ) - ∑ τ, μ τ * SCCutsPre.occB a τ := by rw [hμ1]; rfl
      _ = ∑ τ, (μ τ - μ τ * SCCutsPre.occB a τ) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := Finset.sum_congr rfl fun τ _ => by ring
  have hnum_nn : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (hocc x τ).1
  have hnum_le : SCCutsPre.Ex μ (SCCutsPre.occB x) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hsub]
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases hx : τ x = true
    · by_cases ha : τ a = true
      · have hnot : ¬ IsIndep G (SCProb.occSet τ) := fun hind =>
          hind a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hadj
        have hμz : μ τ = 0 := by
          change SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ' = 0
          simp [SCProb.hcWeight, hnot]
        simp [hμz]
      · have haf : τ a = false := Bool.eq_false_iff.2 ha
        simp [SCCutsPre.occB, hx, haf]
    · have hxf : τ x = false := Bool.eq_false_iff.2 hx
      have h0 : SCCutsPre.occB x τ = 0 := by simp [SCCutsPre.occB, hxf]
      rw [h0, mul_zero]
      exact mul_nonneg (hμ0 τ) (by linarith [(hocc a τ).2])
  have hden_nn : 0 ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := hnum_nn.trans hnum_le
  exact ⟨div_nonneg hnum_nn hden_nn, div_le_one_of_le₀ hnum_le hden_nn⟩

end hbfield_srow

/-! ## Section 3: Spatial Markov property for `condE` and `pst` -/

section markov

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma hcMu_pos_update_false {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) (z : V) :
    0 < SCProb.hcMu G lam (Function.update σ z false) := by
  have hw := SCPositive.nlstep_hcWeight_pos G hlam hσ
  have hw' : 0 < SCProb.hcWeight G lam (Function.update σ z false) :=
    SCPositive.hcWeight_pos_of_le G hlam hw fun x hx => by
      by_cases hxz : x = z
      · subst hxz; simp at hx
      · rwa [Function.update_of_ne hxz] at hx
  exact SCPositive.nlstep_hcMu_pos G hlam hw'

private lemma condE_congr_on_B {μ : (V → Bool) → ℝ} {B : Finset V} {f : (V → Bool) → ℝ}
    {τ₁ τ₂ : V → Bool} (h : ∀ y ∈ B, τ₁ y = τ₂ y) :
    SCCutsPre.condE μ B f τ₁ = SCCutsPre.condE μ B f τ₂ := by
  unfold SCCutsPre.condE
  have heq : ∀ τ : V → Bool, (∀ z ∈ B, τ z = τ₁ z) ↔ (∀ z ∈ B, τ z = τ₂ z) :=
    fun τ => ⟨fun h1 z hz => (h1 z hz).trans (h z hz),
      fun h2 z hz => (h2 z hz).trans (h z hz).symm⟩
  simp_rw [heq]

private lemma condE_occB_of_mem {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) {B : Finset V}
    {q : V} (hq : q ∈ B) {τ : V → Bool} (hτ : 0 < μ τ) :
    SCCutsPre.condE μ B (SCCutsPre.occB q) τ = SCCutsPre.occB q τ := by
  unfold SCCutsPre.condE
  have hden : 0 < ∑ σ, if (∀ z ∈ B, σ z = τ z) then μ σ else 0 := by
    refine lt_of_lt_of_le (by simpa using hτ : 0 < (if (∀ z ∈ B, τ z = τ z) then μ τ else 0)) ?_
    exact Finset.single_le_sum (f := fun σ => if (∀ z ∈ B, σ z = τ z) then μ σ else 0)
      (fun σ _ => by split_ifs; exact hμ σ; exact le_rfl) (mem_univ τ)
  have hnum : (∑ σ, if (∀ z ∈ B, σ z = τ z) then μ σ * SCCutsPre.occB q σ else 0) =
      (∑ σ, if (∀ z ∈ B, σ z = τ z) then μ σ else 0) * SCCutsPre.occB q τ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [show SCCutsPre.occB q σ = SCCutsPre.occB q τ by unfold SCCutsPre.occB; rw [h q hq]]
    · simp
  rw [hnum, mul_div_cancel_left₀ _ hden.ne']

/-- Spatial Markov factorization: if `U₁, U₂, B` partition `V` with no edges between `U₁` and `U₂`,
and `τ₁, τ₂` are feasible configurations agreeing on `B ∩ N(U₁)`, then any function `f` depending
only on `U₁` has the same `condE` under `hcMu G lam` given `B` at `τ₁` and `τ₂`. -/
private lemma condE_markov_sep {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (B U₁ U₂ : Finset V) (h12 : Disjoint U₁ U₂) (h1B : Disjoint U₁ B) (h2B : Disjoint U₂ B)
    (hcov : ∀ v : V, v ∈ U₁ ∨ v ∈ U₂ ∨ v ∈ B)
    (hsep : ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ G.Adj a b)
    {τ₁ τ₂ : V → Bool} (h1 : 0 < SCProb.hcMu G lam τ₁) (h2 : 0 < SCProb.hcMu G lam τ₂)
    (hagree : ∀ y ∈ B, (∃ a ∈ U₁, G.Adj y a) → τ₁ y = τ₂ y)
    {f : (V → Bool) → ℝ} (hf : ∀ σ σ', (∀ a ∈ U₁, σ a = σ' a) → f σ = f σ') :
    SCCutsPre.condE (SCProb.hcMu G lam) B f τ₁ = SCCutsPre.condE (SCProb.hcMu G lam) B f τ₂ := by
  classical
  let join : (V → Bool) → (U₁ → Bool) → (U₂ → Bool) → (V → Bool) := fun τ α β v =>
    if h1 : v ∈ U₁ then α ⟨v, h1⟩ else if h2 : v ∈ U₂ then β ⟨v, h2⟩ else τ v
  let P₁ : (V → Bool) → (U₁ → Bool) → Prop := fun τ α =>
    (∀ a b : U₁, α a = true → α b = true → ¬ G.Adj a.1 b.1) ∧
    (∀ a : U₁, ∀ y ∈ B, α a = true → τ y = true → ¬ G.Adj a.1 y)
  let P₂ : (V → Bool) → (U₂ → Bool) → Prop := fun τ β =>
    (∀ a b : U₂, β a = true → β b = true → ¬ G.Adj a.1 b.1) ∧
    (∀ b : U₂, ∀ y ∈ B, β b = true → τ y = true → ¬ G.Adj b.1 y)
  let W₁ : (V → Bool) → (U₁ → Bool) → ℝ := fun τ α =>
    if P₁ τ α then ∏ a : U₁, (if α a then lam a.1 else 1) else 0
  let W₂ : (V → Bool) → (U₂ → Bool) → ℝ := fun τ β =>
    if P₂ τ β then ∏ b : U₂, (if β b then lam b.1 else 1) else 0
  let WB : (V → Bool) → ℝ := fun τ => ∏ y ∈ B, (if τ y then lam y else 1)
  let f₁ : (U₁ → Bool) → ℝ := fun α => f (join τ₁ α (fun _ => false))
  have hW1_eq : ∀ α, W₁ τ₁ α = W₁ τ₂ α := by
    intro α
    have hP1' : P₁ τ₁ α ↔ P₁ τ₂ α := by
      constructor
      · rintro ⟨ha, hb⟩; refine ⟨ha, fun a y hy hα hτ2 hadj => ?_⟩
        exact hb a y hy hα (by rwa [hagree y hy ⟨a.1, a.2, hadj.symm⟩]) hadj
      · rintro ⟨ha, hb⟩; refine ⟨ha, fun a y hy hα hτ1 hadj => ?_⟩
        exact hb a y hy hα (by rwa [← hagree y hy ⟨a.1, a.2, hadj.symm⟩]) hadj
    simp only [W₁, hP1']
  -- Helper: compute `condE` at any feasible `τ` in terms of `W₁ τ`
  have hcond : ∀ τ : V → Bool, 0 < SCProb.hcMu G lam τ →
      SCCutsPre.condE (SCProb.hcMu G lam) B f τ =
        (∑ α : U₁ → Bool, W₁ τ α * f₁ α) / (∑ α : U₁ → Bool, W₁ τ α) := by
    intro τ hτ
    have hwτ : 0 < SCProb.hcWeight G lam τ := SCPositive.nlstep_hcWeight_pos G hlam hτ
    have hIτ : IsIndep G (SCProb.occSet τ) := fun u hu v hv hadj => by
      have hu1 := (mem_filter.1 hu).2
      have hv1 := (mem_filter.1 hv).2
      have := SCPositive.nlstep_hcMu_indep G τ hτ.ne' u v hadj hu1
      simp [this] at hv1
    have hZpos : 0 < ∑ σ, SCProb.hcWeight G lam σ := by
      refine lt_of_lt_of_le hwτ (Finset.single_le_sum (fun σ _ => ?_) (mem_univ τ))
      unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun v _ => hlam v
      · exact le_rfl
    have hjoin_wt : ∀ (α : U₁ → Bool) (β : U₂ → Bool),
        SCProb.hcWeight G lam (join τ α β) = WB τ * W₁ τ α * W₂ τ β := by
      intro α β
      have hind_iff : IsIndep G (SCProb.occSet (join τ α β)) ↔ P₁ τ α ∧ P₂ τ β := by
        constructor
        · intro hind
          refine ⟨⟨fun a b ha hb => ?_, fun a y hy ha hty => ?_⟩,
            ⟨fun a b ha hb => ?_, fun b y hy hb hty => ?_⟩⟩
          · exact hind a.1 (by simp [SCProb.occSet, join, a.2, ha])
              b.1 (by simp [SCProb.occSet, join, b.2, hb])
          · have hy1 : y ∉ U₁ := Finset.disjoint_right.1 h1B hy
            have hy2 : y ∉ U₂ := Finset.disjoint_right.1 h2B hy
            exact hind a.1 (by simp [SCProb.occSet, join, a.2, ha])
              y (by simp [SCProb.occSet, join, hy1, hy2, hty])
          · have ha1 : a.1 ∉ U₁ := Finset.disjoint_right.1 h12 a.2
            have hb1 : b.1 ∉ U₁ := Finset.disjoint_right.1 h12 b.2
            exact hind a.1 (by simp [SCProb.occSet, join, ha1, a.2, ha])
              b.1 (by simp [SCProb.occSet, join, hb1, b.2, hb])
          · have hb1 : b.1 ∉ U₁ := Finset.disjoint_right.1 h12 b.2
            have hy1 : y ∉ U₁ := Finset.disjoint_right.1 h1B hy
            have hy2 : y ∉ U₂ := Finset.disjoint_right.1 h2B hy
            exact hind b.1 (by simp [SCProb.occSet, join, hb1, b.2, hb])
              y (by simp [SCProb.occSet, join, hy1, hy2, hty])
        · rintro ⟨⟨h11, h1b⟩, ⟨h22, h2b⟩⟩ u hu v hv
          simp only [SCProb.occSet, mem_filter, mem_univ, true_and] at hu hv
          rcases hcov u with hu1 | hu2 | huB <;> rcases hcov v with hv1 | hv2 | hvB
          · simp only [join, dif_pos hu1] at hu; simp only [join, dif_pos hv1] at hv
            exact h11 ⟨u, hu1⟩ ⟨v, hv1⟩ hu hv
          · exact hsep u hu1 v hv2
          · simp only [join, dif_pos hu1] at hu
            have hv1' : v ∉ U₁ := Finset.disjoint_right.1 h1B hvB
            have hv2' : v ∉ U₂ := Finset.disjoint_right.1 h2B hvB
            simp only [join, dif_neg hv1', dif_neg hv2'] at hv
            exact h1b ⟨u, hu1⟩ v hvB hu hv
          · exact fun hadj => hsep v hv1 u hu2 hadj.symm
          · have hu1' : u ∉ U₁ := Finset.disjoint_right.1 h12 hu2
            have hv1' : v ∉ U₁ := Finset.disjoint_right.1 h12 hv2
            simp only [join, dif_neg hu1', dif_pos hu2] at hu
            simp only [join, dif_neg hv1', dif_pos hv2] at hv
            exact h22 ⟨u, hu2⟩ ⟨v, hv2⟩ hu hv
          · have hu1' : u ∉ U₁ := Finset.disjoint_right.1 h12 hu2
            have hv1' : v ∉ U₁ := Finset.disjoint_right.1 h1B hvB
            have hv2' : v ∉ U₂ := Finset.disjoint_right.1 h2B hvB
            simp only [join, dif_neg hu1', dif_pos hu2] at hu
            simp only [join, dif_neg hv1', dif_neg hv2'] at hv
            exact h2b ⟨u, hu2⟩ v hvB hu hv
          · have hu1' : u ∉ U₁ := Finset.disjoint_right.1 h1B huB
            have hu2' : u ∉ U₂ := Finset.disjoint_right.1 h2B huB
            simp only [join, dif_neg hu1', dif_neg hu2'] at hu
            simp only [join, dif_pos hv1] at hv
            exact fun hadj => h1b ⟨v, hv1⟩ u huB hv hu hadj.symm
          · have hu1' : u ∉ U₁ := Finset.disjoint_right.1 h1B huB
            have hu2' : u ∉ U₂ := Finset.disjoint_right.1 h2B huB
            have hv1' : v ∉ U₁ := Finset.disjoint_right.1 h12 hv2
            simp only [join, dif_neg hu1', dif_neg hu2'] at hu
            simp only [join, dif_neg hv1', dif_pos hv2] at hv
            exact fun hadj => h2b ⟨v, hv2⟩ u huB hv hu hadj.symm
          · have hu1' : u ∉ U₁ := Finset.disjoint_right.1 h1B huB
            have hu2' : u ∉ U₂ := Finset.disjoint_right.1 h2B huB
            have hv1' : v ∉ U₁ := Finset.disjoint_right.1 h1B hvB
            have hv2' : v ∉ U₂ := Finset.disjoint_right.1 h2B hvB
            simp only [join, dif_neg hu1', dif_neg hu2'] at hu
            simp only [join, dif_neg hv1', dif_neg hv2'] at hv
            exact hIτ u (by simp [SCProb.occSet, hu]) v (by simp [SCProb.occSet, hv])
      have hprod : ∏ v ∈ SCProb.occSet (join τ α β), lam v =
          WB τ * (∏ a : U₁, if α a then lam a.1 else 1) *
            (∏ b : U₂, if β b then lam b.1 else 1) := by
        have hfull : ∏ v ∈ SCProb.occSet (join τ α β), lam v =
            ∏ v : V, if join τ α β v then lam v else 1 := by
          unfold SCProb.occSet; rw [Finset.prod_filter]
        rw [hfull]
        have huniv : (univ : Finset V) = B ∪ (U₁ ∪ U₂) := by
          ext v; simp only [mem_univ, mem_union, true_iff]
          rcases hcov v with h | h | h <;> tauto
        have hdisjB : Disjoint B (U₁ ∪ U₂) :=
          Finset.disjoint_union_right.2 ⟨h1B.symm, h2B.symm⟩
        rw [huniv, Finset.prod_union hdisjB, Finset.prod_union h12, ← mul_assoc]
        congr 1
        · congr 1
          · refine Finset.prod_congr rfl fun y hy => ?_
            have hy1 : y ∉ U₁ := Finset.disjoint_right.1 h1B hy
            have hy2 : y ∉ U₂ := Finset.disjoint_right.1 h2B hy
            simp [join, hy1, hy2]
          · rw [← Finset.prod_attach U₁]
            refine Finset.prod_congr rfl fun a _ => ?_
            simp [join, a.2]
        · rw [← Finset.prod_attach U₂]
          refine Finset.prod_congr rfl fun b _ => ?_
          have hb1 : b.1 ∉ U₁ := Finset.disjoint_right.1 h12 b.2
          simp [join, hb1, b.2]
      unfold SCProb.hcWeight
      rw [if_congr hind_iff rfl rfl]
      by_cases hp1 : P₁ τ α
      · by_cases hp2 : P₂ τ β
        · simp [W₁, W₂, hp1, hp2, hprod]
        · simp [W₁, W₂, hp1, hp2]
      · simp [W₁, W₂, hp1]
    have hjoin_f : ∀ (α : U₁ → Bool) (β : U₂ → Bool), f (join τ α β) = f₁ α := fun α β =>
      hf _ _ fun a ha => by simp [join, ha]
    have hbij : ∀ g : (V → Bool) → ℝ,
        (∑ σ, if (∀ z ∈ B, σ z = τ z) then g σ else 0) =
          ∑ p : (U₁ → Bool) × (U₂ → Bool), g (join τ p.1 p.2) := by
      intro g
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij (fun p => join τ p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p _
        simp only [mem_filter, mem_univ, true_and]
        intro y hy
        have hy1 : y ∉ U₁ := Finset.disjoint_right.1 h1B hy
        have hy2 : y ∉ U₂ := Finset.disjoint_right.1 h2B hy
        simp [join, hy1, hy2]
      · intro p₁ _ p₂ _ heq
        ext a
        · have := congrFun heq a.1; simpa [join, a.2] using this
        · have := congrFun heq a.1
          have ha1 : a.1 ∉ U₁ := Finset.disjoint_right.1 h12 a.2
          simpa [join, ha1, a.2] using this
      · intro σ hσ
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ
        refine ⟨(fun a => σ a.1, fun b => σ b.1), mem_coe.2 (mem_univ _), ?_⟩
        funext v
        rcases hcov v with hv1 | hv2 | hvB
        · simp [join, hv1]
        · have hv1 : v ∉ U₁ := Finset.disjoint_right.1 h12 hv2
          simp [join, hv1, hv2]
        · have hv1 : v ∉ U₁ := Finset.disjoint_right.1 h1B hvB
          have hv2 : v ∉ U₂ := Finset.disjoint_right.1 h2B hvB
          simp [join, hv1, hv2, hσ v hvB]
    have hden_eq : (∑ σ, if (∀ z ∈ B, σ z = τ z) then SCProb.hcWeight G lam σ else 0) =
        WB τ * (∑ α : U₁ → Bool, W₁ τ α) * (∑ β : U₂ → Bool, W₂ τ β) := by
      rw [hbij, Fintype.sum_prod_type]
      simp_rw [hjoin_wt, ← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
    have hnum_eq : (∑ σ, if (∀ z ∈ B, σ z = τ z) then SCProb.hcWeight G lam σ * f σ else 0) =
        WB τ * (∑ α : U₁ → Bool, W₁ τ α * f₁ α) * (∑ β : U₂ → Bool, W₂ τ β) := by
      rw [hbij, Fintype.sum_prod_type]
      simp_rw [hjoin_wt, hjoin_f]
      have hre : ∀ (α : U₁ → Bool) (β : U₂ → Bool),
          WB τ * W₁ τ α * W₂ τ β * f₁ α = (WB τ * (W₁ τ α * f₁ α)) * W₂ τ β :=
        fun _ _ => by ring
      simp_rw [hre, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    have hden_pos : 0 < WB τ * (∑ α : U₁ → Bool, W₁ τ α) * (∑ β : U₂ → Bool, W₂ τ β) := by
      rw [← hden_eq]
      refine lt_of_lt_of_le (by simpa using hwτ : 0 < if (∀ z ∈ B, τ z = τ z) then SCProb.hcWeight G lam τ else 0) ?_
      exact Finset.single_le_sum (f := fun σ => if (∀ z ∈ B, σ z = τ z) then SCProb.hcWeight G lam σ else 0)
        (fun σ _ => by
          split_ifs
          · unfold SCProb.hcWeight; split_ifs
            · exact Finset.prod_nonneg fun v _ => hlam v
            · exact le_rfl
          · exact le_rfl) (mem_univ τ)
    have hWB_ne : WB τ ≠ 0 := by intro h0; simp [h0] at hden_pos
    have hW2_ne : (∑ β : U₂ → Bool, W₂ τ β) ≠ 0 := by intro h0; simp [h0] at hden_pos
    unfold SCCutsPre.condE SCProb.hcMu
    have hdiv_num : (∑ σ, if (∀ z ∈ B, σ z = τ z) then
        (SCProb.hcWeight G lam σ / ∑ σ', SCProb.hcWeight G lam σ') * f σ else 0) =
        (∑ σ, if (∀ z ∈ B, σ z = τ z) then SCProb.hcWeight G lam σ * f σ else 0) /
          (∑ σ', SCProb.hcWeight G lam σ') := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
    have hdiv_den : (∑ σ, if (∀ z ∈ B, σ z = τ z) then
        SCProb.hcWeight G lam σ / ∑ σ', SCProb.hcWeight G lam σ' else 0) =
        (∑ σ, if (∀ z ∈ B, σ z = τ z) then SCProb.hcWeight G lam σ else 0) /
          (∑ σ', SCProb.hcWeight G lam σ') := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
    rw [hdiv_num, hdiv_den, div_div_div_cancel_right₀ hZpos.ne', hnum_eq, hden_eq]
    have e1 : WB τ * (∑ α : U₁ → Bool, W₁ τ α * f₁ α) * (∑ β : U₂ → Bool, W₂ τ β) =
        (WB τ * (∑ β : U₂ → Bool, W₂ τ β)) * (∑ α : U₁ → Bool, W₁ τ α * f₁ α) := by ring
    have e2 : WB τ * (∑ α : U₁ → Bool, W₁ τ α) * (∑ β : U₂ → Bool, W₂ τ β) =
        (WB τ * (∑ β : U₂ → Bool, W₂ τ β)) * (∑ α : U₁ → Bool, W₁ τ α) := by ring
    rw [e1, e2, mul_div_mul_left _ _ (mul_ne_zero hWB_ne hW2_ne)]
  rw [hcond τ₁ h1, hcond τ₂ h2]
  simp_rw [hW1_eq]

private lemma pst_eq_of_mem {μ : (V → Bool) → ℝ} {I : Finset V} {z q ζ : V} (hζ : ζ ∈ I)
    (σ : V → Bool) :
    pst μ I z q (Function.update σ ζ true) = pst μ I z q (Function.update σ ζ false) := by
  unfold pst
  refine condE_congr_on_B fun y hy => ?_
  simp only [mem_insert, mem_sdiff, mem_univ, true_and] at hy
  rcases hy with rfl | hyI
  · simp
  · have hyζ : y ≠ ζ := fun e => hyI (e ▸ hζ)
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [Function.update_of_ne hyz, Function.update_of_ne hyζ]

private lemma pst_eq_of_sep {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I U₁ U₂ : Finset V} {z q ζ : V} {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true))
    (h12 : Disjoint U₁ U₂) (hpart : U₁ ∪ U₂ = I.erase z)
    (hsep : ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ G.Adj a b)
    (hζU1 : ∀ a ∈ U₁, ¬ G.Adj ζ a)
    (hqU2 : q ∉ U₂) (hqζ : q ≠ ζ) :
    pst (SCProb.hcMu G lam) I z q (Function.update σ ζ true) =
      pst (SCProb.hcMu G lam) I z q (Function.update σ ζ false) := by
  set B := insert z (univ \ I)
  set τ₁ := Function.update (Function.update σ ζ true) z false
  set τ₂ := Function.update (Function.update σ ζ false) z false
  have hσ0 : 0 < SCProb.hcMu G lam (Function.update σ ζ false) := by
    have hup : Function.update σ ζ false = Function.update (Function.update σ ζ true) ζ false := by
      simp
    rw [hup]
    exact hcMu_pos_update_false G hlam hσ1 ζ
  have hτ1 : 0 < SCProb.hcMu G lam τ₁ := hcMu_pos_update_false G hlam hσ1 z
  have hτ2 : 0 < SCProb.hcMu G lam τ₂ := hcMu_pos_update_false G hlam hσ0 z
  unfold pst
  by_cases hqB : q ∈ B
  · rw [condE_occB_of_mem (SCPositive.hcMu_nonneg G hlam) hqB hτ1,
        condE_occB_of_mem (SCPositive.hcMu_nonneg G hlam) hqB hτ2]
    unfold SCCutsPre.occB
    by_cases hqz : q = z
    · subst hqz; simp [τ₁, τ₂]
    · simp [τ₁, τ₂, Function.update_of_ne hqz, Function.update_of_ne hqζ]
  · have hqI : q ∈ I.erase z := by
      simp only [B, mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not] at hqB
      exact mem_erase.2 ⟨hqB.1, hqB.2⟩
    have hqU1 : q ∈ U₁ := by
      rw [← hpart, mem_union] at hqI
      exact hqI.resolve_right hqU2
    have h1B : Disjoint U₁ B := by
      rw [Finset.disjoint_left]
      intro v hv hvB
      have hvI : v ∈ I.erase z := hpart ▸ mem_union_left U₂ hv
      simp only [mem_erase] at hvI
      simp only [B, mem_insert, mem_sdiff, mem_univ, true_and] at hvB
      rcases hvB with rfl | h
      · exact hvI.1 rfl
      · exact h hvI.2
    have h2B : Disjoint U₂ B := by
      rw [Finset.disjoint_left]
      intro v hv hvB
      have hvI : v ∈ I.erase z := hpart ▸ mem_union_right U₁ hv
      simp only [mem_erase] at hvI
      simp only [B, mem_insert, mem_sdiff, mem_univ, true_and] at hvB
      rcases hvB with rfl | h
      · exact hvI.1 rfl
      · exact h hvI.2
    have hcov : ∀ v : V, v ∈ U₁ ∨ v ∈ U₂ ∨ v ∈ B := by
      intro v
      by_cases hvB : v ∈ B
      · exact Or.inr (Or.inr hvB)
      · have hvI : v ∈ I.erase z := by
          simp only [B, mem_insert, mem_sdiff, mem_univ, true_and, not_or, not_not] at hvB
          exact mem_erase.2 ⟨hvB.1, hvB.2⟩
        rw [← hpart, mem_union] at hvI
        rcases hvI with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    refine condE_markov_sep G hlam B U₁ U₂ h12 h1B h2B hcov hsep hτ1 hτ2 ?_ ?_
    · intro y _ ⟨a, ha, hay⟩
      have hyζ : y ≠ ζ := fun e => hζU1 a ha (e ▸ hay)
      by_cases hyz : y = z
      · subst hyz; simp [τ₁, τ₂]
      · simp [τ₁, τ₂, Function.update_of_ne hyz, Function.update_of_ne hyζ]
    · intro ρ₁ ρ₂ hρ
      unfold SCCutsPre.occB; rw [hρ q hqU1]

end markov

/-! ## Section 4: Tree predicates, rerooting, gluing, and pruning -/

section tree_ops

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def IsTree (I : Finset V) (r : V) : Prop :=
  r ∈ I ∧
  (∀ y ∈ I, ∃ γ ∈ ipath G I r, γ.getLastD r = y) ∧
  (∀ γ ∈ ipath G I r, ∀ γ' ∈ ipath G I r, γ.getLastD r = γ'.getLastD r → γ = γ')

private lemma mem_ipath_iff {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔ γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj ∧ ∀ y ∈ γ, y ∈ I := by
  unfold ipath; rw [mem_filter, Walks.mem_pfrom]; tauto

private lemma isChain_take {R : V → V → Prop} :
    ∀ {l : List V} (n : ℕ), l.IsChain R → (l.take n).IsChain R
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | [a], _ + 1, _ => by simp
  | a :: b :: t, n + 1, h => by
    cases n with
    | zero => simp
    | succ m =>
      have ⟨hab, ht⟩ := List.isChain_cons_cons.1 h
      exact List.isChain_cons_cons.2 ⟨hab, isChain_take (m + 1) ht⟩

private lemma isChain_drop {R : V → V → Prop} :
    ∀ {l : List V} (n : ℕ), l.IsChain R → (l.drop n).IsChain R
  | [], _, _ => by simp
  | l, 0, h => h
  | _ :: t, n + 1, h => isChain_drop n h.tail

private lemma isChain_adj_getElem {l : List V} (h : l.IsChain G.Adj) {i : ℕ}
    (hi : i + 1 < l.length) : G.Adj (l[i]'(by omega)) l[i + 1] := by
  have hd : (l.drop i).IsChain G.Adj := isChain_drop i h
  have hlen : 2 ≤ (l.drop i).length := by simp; omega
  match hdl : l.drop i with
  | [] => simp [hdl] at hlen
  | [_] => simp [hdl] at hlen
  | a :: b :: rest =>
    rw [hdl] at hd
    have hab := (List.isChain_cons_cons.1 hd).1
    have ha : a = l[i]'(by omega) := by
      have := congrArg (fun m => m[0]?) hdl
      simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : i < l.length)] at this
      exact this.symm
    have hb : b = l[i + 1] := by
      have := congrArg (fun m => m[1]?) hdl
      simp [List.getElem?_drop, List.getElem?_eq_getElem hi] at this
      exact this.symm
    rwa [← ha, ← hb]

private lemma isChain_append_of_adj {l₁ l₂ : List V} (h₁ : l₁.IsChain G.Adj) (h₂ : l₂.IsChain G.Adj)
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
    (hadj : G.Adj (l₁.getLast hne₁) (l₂.head hne₂)) :
    (l₁ ++ l₂).IsChain G.Adj := by
  induction l₁ with
  | nil => exact absurd rfl hne₁
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl hne₂
      | cons b rest =>
        simp only [List.getLast_singleton, List.head_cons] at hadj
        exact List.isChain_cons_cons.2 ⟨hadj, h₂⟩
    | cons b rest =>
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.1 h₁
      simp only [List.cons_append]
      exact List.isChain_cons_cons.2 ⟨hab, ih hrest (List.cons_ne_nil _ _) (by simpa using hadj)⟩

private lemma getLastD_eq_getElem {l : List V} (hne : l ≠ []) (d : V) :
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hne) one_pos) := by
  rw [getLastD_eq_getLast hne, List.getLast_eq_getElem]

private lemma ipath_take {I : Finset V} {r : V} {γ : List V} (hγ : γ ∈ ipath G I r)
    {n : ℕ} (hn : 1 ≤ n) : γ.take n ∈ ipath G I r := by
  obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
  rw [mem_ipath_iff]
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), isChain_take n hch,
    fun y hy => hsub y (List.mem_of_mem_take hy)⟩
  cases γ with
  | nil => simp at hh
  | cons a rest =>
    cases n with
    | zero => omega
    | succ m => simpa using hh

private lemma list_first_idx {l : List V} (P : V → Prop) [DecidablePred P]
    (hex : ∃ y ∈ l, P y) :
    ∃ (i : ℕ) (hi : i < l.length), P l[i] ∧ ∀ j (hj : j < i), ¬ P (l[j]'(by omega)) := by
  have h1 : ∃ i, ∃ hi : i < l.length, P l[i] := by
    obtain ⟨y, hy, hPy⟩ := hex
    rw [List.mem_iff_getElem] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨i, hi, hPy⟩
  classical
  let i := Nat.find h1
  obtain ⟨hi, hPi⟩ := Nat.find_spec h1
  exact ⟨i, hi, hPi, fun j hj hPj => Nat.find_min h1 hj ⟨by omega, hPj⟩⟩

/-- One-step rerooting of `IsTree` along an edge `r₁ ∼ r₂`. -/
private lemma isTree_reroot_adj {I : Finset V} {r₁ r₂ : V} (hT : IsTree G I r₁)
    (hr₂ : r₂ ∈ I) (hadj : G.Adj r₁ r₂) : IsTree G I r₂ := by
  have h12 : [r₁, r₂] ∈ ipath G I r₁ := by
    rw [mem_ipath_iff]
    refine ⟨rfl, by simp [hadj.ne], List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩, ?_⟩
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl; exact hT.1; exact hr₂
  have hclass : ∀ α ∈ ipath G I r₂,
      (r₁ ∉ α ∧ r₁ :: α ∈ ipath G I r₁) ∨
      (∃ β ∈ ipath G I r₁, r₂ ∉ β ∧ α = r₂ :: β) := by
    intro α hα
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hα
    by_cases hmem : r₁ ∈ α
    · right
      cases α with
      | nil => simp at hh
      | cons a t =>
        simp at hh; subst a
        have hr1t : r₁ ∈ t := by
          rcases List.mem_cons.1 hmem with heq | ht
          · exact absurd heq hadj.ne
          · exact ht
        rw [List.mem_iff_getElem] at hr1t
        obtain ⟨k, hk, htk⟩ := hr1t
        have hk0 : k = 0 := by
          by_contra hkpos
          -- `r₁ :: (r₂ :: t.take k)` and `[r₁, t[k-1]]` are two paths from `r₁` to `t[k-1]`
          have hpre_sub : ∀ y ∈ r₂ :: t.take k, y ∈ I := by
            intro y hy
            rcases List.mem_cons.1 hy with rfl | hyt
            · exact hr₂
            · exact hsub y (List.mem_cons_of_mem _ (List.mem_of_mem_take hyt))
          have hr1_not_pre : r₁ ∉ r₂ :: t.take k := by
            intro h1
            rcases List.mem_cons.1 h1 with heq | hyt
            · exact hadj.ne heq
            · rw [List.mem_iff_getElem] at hyt
              obtain ⟨m, hm, htm⟩ := hyt
              rw [List.length_take] at hm
              rw [List.getElem_take] at htm
              have hndt := (List.nodup_cons.1 hnd).2
              have := (List.Nodup.getElem_inj_iff hndt).1 (htm.trans htk.symm)
              omega
          have hpath1 : r₁ :: r₂ :: t.take k ∈ ipath G I r₁ := by
            rw [mem_ipath_iff]
            refine ⟨rfl, List.nodup_cons.2 ⟨hr1_not_pre, ?_⟩, ?_, ?_⟩
            · exact hnd.sublist (List.cons_sublist_cons.2 (List.take_sublist _ _))
            · exact List.isChain_cons_cons.2 ⟨hadj, isChain_take (k + 1) hch⟩
            · intro y hy; rcases List.mem_cons.1 hy with rfl | hy'
              · exact hT.1
              · exact hpre_sub y hy'
          have hcht : t.IsChain G.Adj := hch.tail
          have htk1_adj : G.Adj (t[k - 1]'(by omega)) r₁ := by
            have h1 := isChain_adj_getElem G hcht (i := k - 1) (by omega)
            have e : k - 1 + 1 = k := by omega
            simp only [e] at h1
            rwa [htk] at h1
          have htk1_mem : t[k - 1]'(by omega) ∈ I :=
            hsub _ (List.mem_cons_of_mem _ (List.getElem_mem (by omega)))
          have hpath2 : [r₁, t[k - 1]'(by omega)] ∈ ipath G I r₁ := by
            rw [mem_ipath_iff]
            refine ⟨rfl, by simp [htk1_adj.ne.symm],
              List.isChain_cons_cons.2 ⟨htk1_adj.symm, List.isChain_singleton _⟩, ?_⟩
            intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl; exact hT.1; exact htk1_mem
          have hlast1 : (r₁ :: r₂ :: t.take k).getLastD r₁ = t[k - 1]'(by omega) := by
            have hne : r₁ :: r₂ :: t.take k ≠ [] := List.cons_ne_nil _ _
            rw [getLastD_eq_getElem hne]
            have hlt : (t.take k).length = k := List.length_take_of_le (by omega)
            have hlen : (r₁ :: r₂ :: t.take k).length = k + 2 := by simp [hlt]
            have e : (r₁ :: r₂ :: t.take k).length - 1 = (k - 1) + 2 := by omega
            simp only [e, List.getElem_cons_succ, List.getElem_take]
          have heq := hT.2.2 _ hpath1 _ hpath2 (by simpa using hlast1)
          have hlen_eq := congrArg List.length heq
          simp [List.length_take_of_le (by omega : k ≤ t.length)] at hlen_eq
          omega
        subst hk0
        cases t with
        | nil => simp at hk
        | cons b rest =>
          simp at htk; subst b
          refine ⟨r₁ :: rest, ?_, (List.nodup_cons.1 hnd).1, rfl⟩
          rw [mem_ipath_iff]
          exact ⟨rfl, (List.nodup_cons.1 hnd).2, hch.tail,
            fun y hy => hsub y (List.mem_cons_of_mem _ hy)⟩
    · left
      refine ⟨hmem, ?_⟩
      rw [mem_ipath_iff]
      cases α with
      | nil => simp at hh
      | cons a rest =>
        simp at hh; subst a
        exact ⟨rfl, List.nodup_cons.2 ⟨hmem, hnd⟩, List.isChain_cons_cons.2 ⟨hadj, hch⟩,
          fun y hy => by rcases List.mem_cons.1 hy with rfl | hy'; exact hT.1; exact hsub y hy'⟩
  refine ⟨hr₂, ?_, ?_⟩
  · intro y hy
    obtain ⟨γ, hγ, hlast⟩ := hT.2.1 y hy
    by_cases h2 : r₂ ∈ γ
    · obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
      rw [List.mem_iff_getElem] at h2
      obtain ⟨k, hk, hgk⟩ := h2
      have htake : γ.take (k + 1) ∈ ipath G I r₁ := ipath_take G hγ (by omega)
      have htlast : (γ.take (k + 1)).getLastD r₁ = r₂ := by
        have hne : γ.take (k + 1) ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take_of_le (Nat.succ_le_of_lt hk), List.length_nil] at this; omega
        rw [getLastD_eq_getElem hne]
        have hlt : (γ.take (k + 1)).length = k + 1 := List.length_take_of_le (Nat.succ_le_of_lt hk)
        simp [hlt, List.getElem_take, hgk]
      have hteq : γ.take (k + 1) = [r₁, r₂] := hT.2.2 _ htake _ h12 (by simpa using htlast)
      have hk1 : k = 1 := by
        have := congrArg List.length hteq
        rw [List.length_take_of_le (Nat.succ_le_of_lt hk)] at this
        simpa using this
      subst hk1
      cases γ with
      | nil => simp at hh
      | cons a t =>
        cases t with
        | nil => simp at hk
        | cons b rest =>
          simp at hgk; subst b
          refine ⟨r₂ :: rest, ?_, ?_⟩
          · rw [mem_ipath_iff]
            exact ⟨rfl, (List.nodup_cons.1 hnd).2, hch.tail,
              fun z hz => hsub z (List.mem_cons_of_mem _ hz)⟩
          · rw [getLastD_congr (List.cons_ne_nil r₂ rest) r₂ r₁]; exact hlast
    · obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
      cases γ with
      | nil => simp at hh
      | cons a rest =>
        simp at hh; subst a
        refine ⟨r₂ :: r₁ :: rest, ?_, ?_⟩
        · rw [mem_ipath_iff]
          exact ⟨rfl, List.nodup_cons.2 ⟨h2, hnd⟩, List.isChain_cons_cons.2 ⟨hadj.symm, hch⟩,
            fun z hz => by rcases List.mem_cons.1 hz with rfl | hz'; exact hr₂; exact hsub z hz'⟩
        · rw [show (r₂ :: r₁ :: rest).getLastD r₂ = (r₁ :: rest).getLastD r₂ from rfl,
            getLastD_congr (List.cons_ne_nil r₁ rest) r₂ r₁]
          exact hlast
  · intro α hα α' hα' hlast
    rcases hclass α hα with ⟨h1, hp1⟩ | ⟨β, hβ, hr2β, rfl⟩ <;>
      rcases hclass α' hα' with ⟨h1', hp1'⟩ | ⟨β', hβ', hr2β', rfl⟩
    · have hne1 : α ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hα).1
      have hne2 : α' ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hα').1
      have e1 : (r₁ :: α).getLastD r₁ = α.getLastD r₂ := by
        cases α with | nil => exact absurd rfl hne1 | cons _ _ => rfl
      have e2 : (r₁ :: α').getLastD r₁ = α'.getLastD r₂ := by
        cases α' with | nil => exact absurd rfl hne2 | cons _ _ => rfl
      exact List.cons.inj (hT.2.2 _ hp1 _ hp1' (by rw [e1, e2, hlast])) |>.2
    · exfalso
      have hne1 : α ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hα).1
      have hneβ : β' ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hβ').1
      have e1 : (r₁ :: α).getLastD r₁ = α.getLastD r₂ := by
        cases α with | nil => exact absurd rfl hne1 | cons _ _ => rfl
      have e2 : β'.getLastD r₁ = (r₂ :: β').getLastD r₂ := by
        cases β' with | nil => exact absurd rfl hneβ | cons _ _ => rfl
      have heq : r₁ :: α = β' := hT.2.2 _ hp1 _ hβ' (by rw [e1, e2, hlast])
      have hr2α : r₂ ∈ α := by
        have hh := ((mem_ipath_iff G).1 hα).1
        cases α with | nil => simp at hh | cons a t => simp at hh; subst hh; simp
      exact hr2β' (heq ▸ List.mem_cons_of_mem _ hr2α)
    · exfalso
      have hne2 : α' ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hα').1
      have hneβ : β ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hβ).1
      have e1 : β.getLastD r₁ = (r₂ :: β).getLastD r₂ := by
        cases β with | nil => exact absurd rfl hneβ | cons _ _ => rfl
      have e2 : (r₁ :: α').getLastD r₁ = α'.getLastD r₂ := by
        cases α' with | nil => exact absurd rfl hne2 | cons _ _ => rfl
      have heq : β = r₁ :: α' := hT.2.2 _ hβ _ hp1' (by rw [e1, e2, hlast])
      have hr2α' : r₂ ∈ α' := by
        have hh := ((mem_ipath_iff G).1 hα').1
        cases α' with | nil => simp at hh | cons a t => simp at hh; subst hh; simp
      exact hr2β (heq.symm ▸ List.mem_cons_of_mem _ hr2α')
    · have hne1 : β ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hβ).1
      have hne2 : β' ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hβ').1
      have e1 : β.getLastD r₁ = (r₂ :: β).getLastD r₂ := by
        cases β with | nil => exact absurd rfl hne1 | cons _ _ => rfl
      have e2 : β'.getLastD r₁ = (r₂ :: β').getLastD r₂ := by
        cases β' with | nil => exact absurd rfl hne2 | cons _ _ => rfl
      rw [hT.2.2 _ hβ _ hβ' (by rw [e1, e2, hlast])]

/-- Rerooting `IsTree` to any vertex `r₂ ∈ I`. -/
private lemma isTree_reroot {I : Finset V} {r₁ : V} (hT : IsTree G I r₁) :
    ∀ r₂ ∈ I, IsTree G I r₂ := by
  intro r₂ hr₂
  obtain ⟨γ, hγ, hlast⟩ := hT.2.1 r₂ hr₂
  obtain ⟨hh, _, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
  have hgo : ∀ (a : V) (l : List V), IsTree G I a → (a :: l).IsChain G.Adj →
      (∀ y ∈ a :: l, y ∈ I) → IsTree G I ((a :: l).getLastD a) := by
    intro a l
    induction l generalizing a with
    | nil => intro hTa _ _; simpa using hTa
    | cons b rest ih =>
      intro hTa hch' hsub'
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.1 hch'
      have hTb := isTree_reroot_adj G hTa (hsub' b (by simp)) hab
      exact ih b hTb hrest (fun y hy => hsub' y (List.mem_cons_of_mem _ hy))
  cases γ with
  | nil => simp at hh
  | cons a rest =>
    simp at hh; subst hh
    rw [← hlast]
    exact hgo a rest hT hch hsub

/-- Gluing two disjoint trees `A` (rooted at `x`) and `F` (rooted at `v`) along a unique bridge
edge `(p, v)` with `p ∈ A`. -/
private lemma isTree_union_bridge {A F : Finset V} {x p v : V}
    (hA : IsTree G A x) (hF : IsTree G F v) (hdisj : Disjoint A F)
    (hp : p ∈ A) (hadj : G.Adj p v)
    (hbridge : ∀ a ∈ A, ∀ b ∈ F, G.Adj a b → a = p ∧ b = v) :
    IsTree G (A ∪ F) x := by
  have hsplit : ∀ γ ∈ ipath G (A ∪ F) x,
      (γ ∈ ipath G A x) ∨
      (∃ α ∈ ipath G A x, α.getLastD x = p ∧ ∃ β ∈ ipath G F v, γ = α ++ β) := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    by_cases hall : ∀ y ∈ γ, y ∈ A
    · left; exact (mem_ipath_iff G).2 ⟨hh, hnd, hch, hall⟩
    · right
      push Not at hall
      obtain ⟨i, hi, hgiA, hmin⟩ := list_first_idx (fun y => y ∉ A) hall
      have hi0 : 0 < i := by
        by_contra h0
        have hi0' : i = 0 := by omega
        subst hi0'
        cases γ with
        | nil => simp at hi
        | cons a rest => simp at hh; subst hh; exact hgiA hA.1
      set α := γ.take i
      set β := γ.drop i
      have hγeq : γ = α ++ β := (List.take_append_drop i γ).symm
      have hα_sub : ∀ y ∈ α, y ∈ A := by
        intro y hy
        rw [List.mem_iff_getElem] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        rw [List.length_take] at hj
        rw [List.getElem_take]
        have := hmin j (by omega)
        exact not_not.1 this
      have hα_len : α.length = i := List.length_take_of_le (by omega)
      have hα_ne : α ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hβ_ne : β ≠ [] := List.ne_nil_of_length_pos (by simp [β]; omega)
      have hα_last_A : γ[i - 1]'(by omega) ∈ A := not_not.1 (hmin (i - 1) (by omega))
      have hgiF : γ[i] ∈ F := (mem_union.1 (hsub _ (List.getElem_mem hi))).resolve_left hgiA
      have hstep_adj : G.Adj (γ[i - 1]'(by omega)) γ[i] := by
        have := isChain_adj_getElem G hch (i := i - 1) (by omega)
        have e : i - 1 + 1 = i := by omega
        simpa [e] using this
      obtain ⟨hp_eq, hv_eq⟩ := hbridge _ hα_last_A _ hgiF hstep_adj
      have hβ_sub : ∀ y ∈ β, y ∈ F := by
        by_contra hnot
        push Not at hnot
        obtain ⟨j, hj, hbjF, hjmin⟩ := list_first_idx (fun y => y ∉ F) hnot
        have hj0 : 0 < j := by
          by_contra h0
          have hj0' : j = 0 := by omega
          subst hj0'
          have : β[0]'hj = γ[i] := by simp [β]
          exact hbjF (this ▸ hgiF)
        have hbj1F : β[j - 1]'(by omega) ∈ F := not_not.1 (hjmin (j - 1) (by omega))
        have hbjA : β[j] ∈ A :=
          (mem_union.1 (hsub _ (List.mem_of_mem_drop (List.getElem_mem hj)))).resolve_right hbjF
        have hβch : β.IsChain G.Adj := isChain_drop i hch
        have hadjβ : G.Adj (β[j - 1]'(by omega)) β[j] := by
          have := isChain_adj_getElem G hβch (i := j - 1) (by omega)
          have e : j - 1 + 1 = j := by omega
          simpa [e] using this
        have hbj_p : β[j] = p := (hbridge _ hbjA _ hbj1F hadjβ.symm).1
        have hmem_α : p ∈ α := by
          rw [← hp_eq]
          have : γ[i - 1]'(by omega) = α[i - 1]'(by omega) := by simp [α]
          rw [this]; exact List.getElem_mem (by omega)
        have hmem_β : p ∈ β := hbj_p ▸ List.getElem_mem hj
        rw [hγeq, List.nodup_append] at hnd
        exact hnd.2.2 p hmem_α p hmem_β rfl
      refine ⟨α, ?_, ?_, β, ?_, hγeq⟩
      · rw [mem_ipath_iff]
        refine ⟨?_, hnd.sublist (List.take_sublist _ _), isChain_take i hch, hα_sub⟩
        cases γ with
        | nil => simp at hh
        | cons a rest =>
          cases i with
          | zero => omega
          | succ m => simpa [α] using hh
      · rw [getLastD_eq_getElem hα_ne]
        simp only [α, List.getElem_take, hα_len]
        exact hp_eq
      · rw [mem_ipath_iff]
        refine ⟨?_, hnd.sublist (List.drop_sublist _ _), isChain_drop i hch, hβ_sub⟩
        have hβ0 : β[0]'(List.length_pos_iff.2 hβ_ne) = v := by simp [β, hv_eq]
        cases hβ : β with
        | nil => exact absurd hβ hβ_ne
        | cons b rest =>
          simp only [hβ, List.getElem_cons_zero] at hβ0
          simp [hβ0]
  refine ⟨mem_union_left F hA.1, ?_, ?_⟩
  · intro y hy
    rcases mem_union.1 hy with hyA | hyF
    · obtain ⟨α, hα, hlast⟩ := hA.2.1 y hyA
      refine ⟨α, ?_, hlast⟩
      obtain ⟨h1, h2, h3, h4⟩ := (mem_ipath_iff G).1 hα
      exact (mem_ipath_iff G).2 ⟨h1, h2, h3, fun z hz => mem_union_left F (h4 z hz)⟩
    · obtain ⟨α, hα, hαlast⟩ := hA.2.1 p hp
      obtain ⟨β, hβ, hβlast⟩ := hF.2.1 y hyF
      obtain ⟨hαh, hαnd, hαch, hαsub⟩ := (mem_ipath_iff G).1 hα
      obtain ⟨hβh, hβnd, hβch, hβsub⟩ := (mem_ipath_iff G).1 hβ
      have hαne : α ≠ [] := Walks.ne_nil_of_head hαh
      have hβne : β ≠ [] := Walks.ne_nil_of_head hβh
      refine ⟨α ++ β, ?_, ?_⟩
      · rw [mem_ipath_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ hαne]; exact hαh
        · rw [List.nodup_append]
          refine ⟨hαnd, hβnd, fun a ha b hb hab => ?_⟩
          exact Finset.disjoint_left.1 hdisj (hαsub a ha) (hab ▸ hβsub b hb)
        · refine isChain_append_of_adj G hαch hβch hαne hβne ?_
          rw [← getLastD_eq_getLast hαne x, hαlast]
          have hβhead : β.head hβne = v := by
            cases β with
            | nil => exact absurd rfl hβne
            | cons b rest => simp at hβh; exact hβh
          rw [hβhead]; exact hadj
        · intro z hz
          rcases List.mem_append.1 hz with hzA | hzF
          · exact mem_union_left F (hαsub z hzA)
          · exact mem_union_right A (hβsub z hzF)
      · rw [getLastD_append_right hβne x v, hβlast]
  · intro γ₁ hγ₁ γ₂ hγ₂ hlast
    rcases hsplit γ₁ hγ₁ with h1A | ⟨α₁, hα₁, hα₁p, β₁, hβ₁, rfl⟩ <;>
      rcases hsplit γ₂ hγ₂ with h2A | ⟨α₂, hα₂, hα₂p, β₂, hβ₂, rfl⟩
    · exact hA.2.2 γ₁ h1A γ₂ h2A hlast
    · exfalso
      have hne1 : γ₁ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 h1A).1
      have hneβ : β₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hβ₂).1
      have h1inA : γ₁.getLastD x ∈ A :=
        ((mem_ipath_iff G).1 h1A).2.2.2 _ (getLastD_mem hne1 x)
      have h2inF : (α₂ ++ β₂).getLastD x ∈ F := by
        rw [getLastD_append_right hneβ x v]
        exact ((mem_ipath_iff G).1 hβ₂).2.2.2 _ (getLastD_mem hneβ v)
      exact Finset.disjoint_left.1 hdisj h1inA (hlast ▸ h2inF)
    · exfalso
      have hne2 : γ₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 h2A).1
      have hneβ : β₁ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hβ₁).1
      have h2inA : γ₂.getLastD x ∈ A :=
        ((mem_ipath_iff G).1 h2A).2.2.2 _ (getLastD_mem hne2 x)
      have h1inF : (α₁ ++ β₁).getLastD x ∈ F := by
        rw [getLastD_append_right hneβ x v]
        exact ((mem_ipath_iff G).1 hβ₁).2.2.2 _ (getLastD_mem hneβ v)
      exact Finset.disjoint_left.1 hdisj h2inA (hlast.symm ▸ h1inF)
    · have hαeq : α₁ = α₂ := hA.2.2 α₁ hα₁ α₂ hα₂ (hα₁p.trans hα₂p.symm)
      have hneβ1 : β₁ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hβ₁).1
      have hneβ2 : β₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hβ₂).1
      have hβlast : β₁.getLastD v = β₂.getLastD v := by
        rwa [getLastD_append_right hneβ1 x v, getLastD_append_right hneβ2 x v] at hlast
      rw [hαeq, hF.2.2 β₁ hβ₁ β₂ hβ₂ hβlast]

/-- Pruning a subset `D ⊆ I` separated from `I \ D` by a unique bridge edge `(p, v)` preserves
`IsTree`. -/
private lemma isTree_sdiff_bridge {I D : Finset V} {x p v : V}
    (hI : IsTree G I x) (hDI : D ⊆ I) (hxD : x ∉ D)
    (hbridge : ∀ a ∈ I \ D, ∀ b ∈ D, G.Adj a b → a = p ∧ b = v) :
    IsTree G (I \ D) x := by
  refine ⟨mem_sdiff.2 ⟨hI.1, hxD⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨hyI, hyD⟩ := mem_sdiff.1 hy
    obtain ⟨γ, hγ, hlast⟩ := hI.2.1 y hyI
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    refine ⟨γ, (mem_ipath_iff G).2 ⟨hh, hnd, hch, fun z hz => mem_sdiff.2 ⟨hsub z hz, ?_⟩⟩, hlast⟩
    by_contra hzD
    have hexD : ∃ w ∈ γ, w ∈ D := ⟨z, hz, hzD⟩
    obtain ⟨i, hi, hgiD, himin⟩ := list_first_idx (fun w => w ∈ D) hexD
    have hi0 : 0 < i := by
      by_contra h0
      have hi0' : i = 0 := by omega
      subst hi0'
      cases γ with
      | nil => simp at hi
      | cons a rest => simp at hh; subst hh; exact hxD hgiD
    have hgi1 : γ[i - 1]'(by omega) ∈ I \ D :=
      mem_sdiff.2 ⟨hsub _ (List.getElem_mem (by omega)), himin (i - 1) (by omega)⟩
    have hadj1 : G.Adj (γ[i - 1]'(by omega)) γ[i] := by
      have := isChain_adj_getElem G hch (i := i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      simpa [e] using this
    have hp1 : γ[i - 1]'(by omega) = p := (hbridge _ hgi1 _ hgiD hadj1).1
    set β := γ.drop i
    have hβne : β ≠ [] := List.ne_nil_of_length_pos (by simp [β]; omega)
    have hneγ : γ ≠ [] := Walks.ne_nil_of_head hh
    have hyβ : y ∈ β := by
      have hy_last : γ[γ.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hneγ) one_pos) = y := by
        rw [← getLastD_eq_getElem hneγ x, hlast]
      have hidx : γ.length - 1 - i < β.length := by simp [β]; omega
      have : β[γ.length - 1 - i]'hidx = y := by
        simp only [β, List.getElem_drop]
        have e : i + (γ.length - 1 - i) = γ.length - 1 := by omega
        simpa [e] using hy_last
      exact this ▸ List.getElem_mem hidx
    obtain ⟨j, hj, hbjD, hjmin⟩ := list_first_idx (fun w => w ∉ D) ⟨y, hyβ, hyD⟩
    have hj0 : 0 < j := by
      by_contra h0
      have hj0' : j = 0 := by omega
      subst hj0'
      have : β[0]'hj = γ[i] := by simp [β]
      exact hbjD (this ▸ hgiD)
    have hbj1D : β[j - 1]'(by omega) ∈ D := not_not.1 (hjmin (j - 1) (by omega))
    have hbjID : β[j] ∈ I \ D :=
      mem_sdiff.2 ⟨hsub _ (List.mem_of_mem_drop (List.getElem_mem hj)), hbjD⟩
    have hβch : β.IsChain G.Adj := isChain_drop i hch
    have hadj2 : G.Adj (β[j - 1]'(by omega)) β[j] := by
      have := isChain_adj_getElem G hβch (i := j - 1) (by omega)
      have e : j - 1 + 1 = j := by omega
      simpa [e] using this
    have hp2 : β[j] = p := (hbridge _ hbjID _ hbj1D hadj2.symm).1
    have hbij : γ[i + j]'(by simp [β] at hj; omega) = p := by
      simpa [β, List.getElem_drop] using hp2
    have := (List.Nodup.getElem_inj_iff hnd).1 (hp1.trans hbij.symm)
    omega
  · intro γ₁ hγ₁ γ₂ hγ₂ hlast
    have hsub : ∀ γ ∈ ipath G (I \ D) x, γ ∈ ipath G I x := fun γ hγ => by
      obtain ⟨h1, h2, h3, h4⟩ := (mem_ipath_iff G).1 hγ
      exact (mem_ipath_iff G).2 ⟨h1, h2, h3, fun z hz => (mem_sdiff.1 (h4 z hz)).1⟩
    exact hI.2.2 γ₁ (hsub γ₁ hγ₁) γ₂ (hsub γ₂ hγ₂) hlast

end tree_ops

/-! ## Section 5: `fwdPaths`, `fwdSet`, subtree embeddings, and `bInt` tree structure -/

section fwd_geom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma mem_fwdPaths_iff {p v : V} {j : ℕ} {q : List V} :
    q ∈ SCLarge.fwdPaths G p v j ↔
      q.head? = some p ∧ q.Nodup ∧ q.IsChain G.Adj ∧ q.length = j + 2 ∧ q[1]? = some v := by
  unfold SCLarge.fwdPaths
  rw [mem_filter, Walks.mem_pfrom]
  tauto

private lemma fwdPaths_zero {p v : V} (hadj : G.Adj p v) :
    [p, v] ∈ SCLarge.fwdPaths G p v 0 := by
  rw [mem_fwdPaths_iff]
  exact ⟨rfl, by simp [hadj.ne], List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩, rfl, rfl⟩

private lemma fwdPaths_zero_eq {p v : V} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v 0) :
    q = [p, v] := by
  obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  match q with
  | [a, b] =>
    simp at hh h1; subst hh; subst h1; rfl
  | [] => simp at hlen
  | [_] => simp at hlen
  | _ :: _ :: _ :: _ => simp at hlen

private lemma fwdPaths_getLast_ne_head {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) : q.getLastD p ≠ p := by
  obtain ⟨hh, hnd, _, hlen, _⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  rw [getLastD_eq_getElem hne]
  have hq0 : q[0]'(by omega) = p := by
    cases q with | nil => exact absurd rfl hne | cons a rest => simp at hh; exact hh
  intro heq
  have := (List.Nodup.getElem_inj_iff hnd).1 (heq.trans hq0.symm)
  omega

private lemma head_not_mem_fwdSet (p v : V) (D : ℕ) : p ∉ fwdSet G p v D := by
  simp only [fwdSet, mem_biUnion, mem_range, mem_image, not_exists, not_and]
  intro j _ q hq heq
  exact fwdPaths_getLast_ne_head G hq heq

private lemma fwdPaths_take {p v : V} {j m : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hm : m ≤ j) :
    q.take (m + 2) ∈ SCLarge.fwdPaths G p v m := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  rw [mem_fwdPaths_iff]
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), isChain_take (m + 2) hch,
    by rw [List.length_take]; omega, ?_⟩
  · cases q with | nil => simp at hh | cons a rest => simpa using hh
  · rw [List.getElem?_take_of_lt (by omega)]; exact h1

private lemma fwdPaths_append {p v : V} {j : ℕ} {q : List V} {w : V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hadj : G.Adj (q.getLastD p) w) (hw : w ∉ q) :
    q ++ [w] ∈ SCLarge.fwdPaths G p v (j + 1) := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  rw [mem_fwdPaths_iff]
  refine ⟨by rw [List.head?_append_of_ne_nil _ hne]; exact hh,
    List.nodup_append.2 ⟨hnd, List.nodup_singleton w, fun a ha b hb hab => by
      simp at hb; subst hb; exact hw (hab ▸ ha)⟩,
    isChain_append_of_adj G hch (List.isChain_singleton w) hne (List.cons_ne_nil _ _)
      (by rwa [← getLastD_eq_getLast hne p, List.head_cons]),
    by simp [hlen],
    by rw [List.getElem?_append_left (by omega)]; exact h1⟩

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
        intro he; have := congrArg List.length he
        rw [List.length_take, hlen₁, List.length_nil] at this; omega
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

private lemma isTree_fwdSet {p v : V} {D Dmax : ℕ} (hadj : G.Adj p v)
    (hD1 : 1 ≤ D) (hDD : D ≤ Dmax)
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂) :
    IsTree G (fwdSet G p v D) v := by
  have hv_mem : v ∈ fwdSet G p v D := by
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨0, hD1, [p, v], fwdPaths_zero G hadj, rfl⟩
  have hpath_mem : ∀ γ ∈ ipath G (fwdSet G p v D) v,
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
        intro hm
        obtain ⟨jm, hjm, hqm⟩ := ih (by omega)
        have hmem_m1 : γ[m + 1] ∈ fwdSet G p v D := hsub _ (List.getElem_mem hm)
        simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hmem_m1
        obtain ⟨j₂, hj₂, q₂, hq₂, hq2_last⟩ := hmem_m1
        have hlast_qm : (p :: γ.take (m + 1)).getLastD p = γ[m]'(by omega) := by
          rw [getLastD_eq_getElem (List.cons_ne_nil _ _)]
          have hlt : (γ.take (m + 1)).length = m + 1 := List.length_take_of_le (by omega)
          simp [hlt, List.getElem_take]
        have hadj_m : G.Adj ((p :: γ.take (m + 1)).getLastD p) (q₂.getLastD p) := by
          rw [hlast_qm, hq2_last]; exact isChain_adj_getElem G hch hm
        have htake_eq : p :: γ.take (m + 2) = (p :: γ.take (m + 1)) ++ [γ[m + 1]] := by
          rw [List.take_succ_eq_append_getElem hm]; simp
        rcases fwdSet_adj_classify G hDD hinj hjm hj₂ hqm hq₂ hadj_m with heq | heq
        · refine ⟨j₂, hj₂, ?_⟩
          rw [htake_eq, ← hq2_last, ← heq]; exact hq₂
        · exfalso
          have hq2_sub : q₂.getLastD p ∈ p :: γ.take (m + 1) := by
            rw [heq]; simp only [List.mem_append, List.mem_singleton]
            left
            exact getLastD_mem (Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq₂).1) p
          rw [hq2_last] at hq2_sub
          rcases List.mem_cons.1 hq2_sub with hp_eq | hmem_t
          · exact head_not_mem_fwdSet G p v D (hp_eq ▸ hsub _ (List.getElem_mem hm))
          · rw [List.mem_iff_getElem] at hmem_t
            obtain ⟨r, hr, hgr⟩ := hmem_t
            rw [List.length_take] at hr
            rw [List.getElem_take] at hgr
            have := (List.Nodup.getElem_inj_iff hnd).1 hgr
            omega
    have hfin := hstep (γ.length - 1) (Nat.sub_lt (List.length_pos_iff.2 hne) one_pos)
    have e : γ.length - 1 + 1 = γ.length := by
      have := List.length_pos_iff.2 hne; omega
    rwa [e, List.take_length] at hfin
  refine ⟨hv_mem, ?_, ?_⟩
  · intro y hy
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy
    obtain ⟨j, hj, q, hq, hlast⟩ := hy
    obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
    match q with
    | [] => simp at hlen
    | [_] => simp at hlen
    | a :: b :: rest =>
      simp at hh h1; subst a; subst b
      refine ⟨v :: rest, ?_, ?_⟩
      · rw [mem_ipath_iff]
        refine ⟨rfl, (List.nodup_cons.1 hnd).2, hch.tail, ?_⟩
        intro z hz
        rw [List.mem_iff_getElem] at hz
        obtain ⟨r, hr, rfl⟩ := hz
        simp only [List.length_cons] at hlen hr
        have htake := fwdPaths_take G hq (m := r) (by omega)
        simp only [fwdSet, mem_biUnion, mem_range, mem_image]
        refine ⟨r, by omega, (p :: v :: rest).take (r + 2), htake, ?_⟩
        have hne_t : (p :: v :: rest).take (r + 2) ≠ [] := by simp
        rw [getLastD_eq_getElem hne_t]
        have hlt : ((p :: v :: rest).take (r + 2)).length = r + 2 :=
          List.length_take_of_le (by simp; omega)
        simp only [hlt, List.getElem_take]
        have e : r + 2 - 1 = r + 1 := by omega
        simp only [e, List.getElem_cons_succ]
      · rw [getLastD_congr (List.cons_ne_nil v rest) v p]; exact hlast
  · intro γ₁ hγ₁ γ₂ hγ₂ hlast
    obtain ⟨j₁, hj₁, hq₁⟩ := hpath_mem γ₁ hγ₁
    obtain ⟨j₂, hj₂, hq₂⟩ := hpath_mem γ₂ hγ₂
    have hne1 : γ₁ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ₁).1
    have hne2 : γ₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ₂).1
    have e1 : (p :: γ₁).getLastD p = γ₁.getLastD v := by
      cases γ₁ with | nil => exact absurd rfl hne1 | cons _ _ => rfl
    have e2 : (p :: γ₂).getLastD p = γ₂.getLastD v := by
      cases γ₂ with | nil => exact absurd rfl hne2 | cons _ _ => rfl
    exact List.cons.inj (hinj j₁ (by omega) j₂ (by omega) _ hq₁ _ hq₂ (by rw [e1, e2, hlast])) |>.2

/-- Embedding a forward subtree rooted at an interior dart `(α[i], α[i+1])` into the parent
forward tree under `chkFwd` (Claim 1). -/
private lemma fwdPaths_subtree {d : ℕ} {O Inc : Finset V} {p v : V} {Dmax i D' : ℕ}
    (hchk : chkFwd G d O Inc p v Dmax) (hpInc : p ∈ Inc)
    {α : List V} (hα : α ∈ SCLarge.fwdPaths G p v i)
    (hi1 : 1 ≤ i) (hsum : i + D' ≤ Dmax) :
    ∀ m ≤ D', ∀ r ∈ SCLarge.fwdPaths G
        (α[i]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
        (α[i + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) m,
      α.dropLast ++ r.tail ∈ SCLarge.fwdPaths G p v (i + m) := by
  have hαlen : α.length = i + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  set pw := α[i]'(by omega)
  set vw := α[i + 1]'(by omega)
  intro m
  induction m with
  | zero =>
    intro _ r hr
    rw [fwdPaths_zero_eq G hr]
    simp only [List.tail_cons]
    have hne : α ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
    have hlast : α.getLast hne = vw := by
      rw [List.getLast_eq_getElem]; simp only [vw]; congr 1; omega
    have hdrop : α.dropLast ++ [vw] = α := by rw [← hlast, List.dropLast_append_getLast hne]
    simpa [hdrop] using hα
  | succ m ih =>
    intro hm1 r hr
    obtain ⟨hrh, hrnd, hrch, hrlen, hr1⟩ := (mem_fwdPaths_iff G).1 hr
    have hrne : r ≠ [] := Walks.ne_nil_of_head hrh
    set r0 := r.dropLast
    set y := r.getLastD pw
    have hr_eq : r = r0 ++ [y] := by
      rw [show y = r.getLastD pw from rfl, getLastD_eq_getLast hrne]
      exact (List.dropLast_append_getLast hrne).symm
    have hr0_take : r0 = r.take (m + 2) := by
      rw [show r0 = r.dropLast from rfl, List.dropLast_eq_take, hrlen]; congr 1
    have hr0_mem : r0 ∈ SCLarge.fwdPaths G pw vw m := by
      rw [hr0_take]; exact fwdPaths_take G hr (Nat.le_succ m)
    have hq0 : α.dropLast ++ r0.tail ∈ SCLarge.fwdPaths G p v (i + m) := ih (by omega) r0 hr0_mem
    have hr0_tail_ne : r0.tail ≠ [] := by
      have hlen0 : r0.length = m + 2 := ((mem_fwdPaths_iff G).1 hr0_mem).2.2.2.1
      intro h; have := congrArg List.length h; simp [hlen0] at this
    have hr_tail_eq : r.tail = r0.tail ++ [y] := by
      have hr0_ne : r0 ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hr0_mem).1
      rw [hr_eq, List.tail_append_of_ne_nil hr0_ne]
    have hq0_last : (α.dropLast ++ r0.tail).getLastD p = r0.getLastD pw :=
      getLastD_append_tail hr0_tail_ne p pw
    have hadj_y : G.Adj ((α.dropLast ++ r0.tail).getLastD p) y := by
      rw [hq0_last]
      have h1 := isChain_adj_getElem G hrch (i := m + 1) (by omega)
      have hlast0 : r0.getLastD pw = r[m + 1]'(by omega) := by
        rw [hr0_take, getLastD_eq_getElem (by rw [← hr0_take]; exact Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hr0_mem).1)]
        have hlt : (r.take (m + 2)).length = m + 2 := List.length_take_of_le (by omega)
        simp [hlt, List.getElem_take]
      have hlasty : y = r[m + 2]'(by omega) := by
        rw [show y = r.getLastD pw from rfl, getLastD_eq_getElem hrne]; congr 1; omega
      rwa [hlast0, hlasty]
    have hy_not_r0 : y ∉ r0 := by
      rw [hr_eq, List.nodup_append] at hrnd
      intro hmem; exact hrnd.2.2 y hmem y (List.mem_singleton_self y) rfl
    have hy_not_q0 : y ∉ α.dropLast ++ r0.tail := by
      intro hmem
      rcases List.mem_append.1 hmem with hmemα | hmemr
      · rw [List.mem_iff_getElem] at hmemα
        obtain ⟨idx, hidx, hαidx⟩ := hmemα
        have hidx_lt : idx < i + 1 := by rw [List.length_dropLast, hαlen] at hidx; omega
        rw [List.getElem_dropLast] at hαidx
        have hidx_ne_i : idx ≠ i := by
          intro heq; subst heq
          have hpwr0 : pw ∈ r0 := by
            have hh0 := ((mem_fwdPaths_iff G).1 hr0_mem).1
            cases hr0c : r0 with
            | nil => simp [hr0c] at hh0
            | cons a t => simp [hr0c] at hh0; simp [hh0]
          exact hy_not_r0 (hαidx ▸ hpwr0)
        by_cases hidx0 : idx = 0
        · subst hidx0
          have hp_eq : α[0]'(by omega) = p := by
            have hhα := ((mem_fwdPaths_iff G).1 hα).1
            have h0 := List.getElem?_eq_getElem (by omega : 0 < α.length)
            rw [← List.head?_eq_getElem?, hhα] at h0
            exact Option.some.inj h0.symm
          rw [hp_eq] at hαidx
          exact (hchk.2.2 (i + m) (by omega) (by omega) _ hq0).2.2 p hpInc (hαidx ▸ hadj_y)
        · have hα_take : α.take (idx + 1) ∈ SCLarge.fwdPaths G p v (idx - 1) := by
            have e : idx - 1 + 2 = idx + 1 := by omega
            rw [← e]; exact fwdPaths_take G hα (by omega)
          have hα_take_last : (α.take (idx + 1)).getLastD p = y := by
            have hnet : α.take (idx + 1) ≠ [] := by
              intro h; have := congrArg List.length h
              rw [List.length_take, hαlen, List.length_nil] at this; omega
            rw [getLastD_eq_getElem hnet]
            have hlt : (α.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
            simp [hlt, List.getElem_take, hαidx]
          have hq0_last_not : (α.dropLast ++ r0.tail).getLastD p ∉ α.take (idx + 1) := by
            intro hmem_last
            have hmem_drop : (α.dropLast ++ r0.tail).getLastD p ∈ α.dropLast := by
              rw [List.mem_iff_getElem] at hmem_last
              obtain ⟨k, hk, hkeq⟩ := hmem_last
              rw [List.length_take] at hk; rw [List.getElem_take] at hkeq
              have hk' : k < α.dropLast.length := by rw [List.length_dropLast, hαlen]; omega
              have : α.dropLast[k]'hk' = (α.dropLast ++ r0.tail).getLastD p := by
                rw [List.getElem_dropLast]; exact hkeq
              exact this ▸ List.getElem_mem hk'
            have hmem_rt : (α.dropLast ++ r0.tail).getLastD p ∈ r0.tail := by
              rw [getLastD_append_right hr0_tail_ne p p]
              exact getLastD_mem hr0_tail_ne p
            have hq0_nd := ((mem_fwdPaths_iff G).1 hq0).2.1
            rw [List.nodup_append] at hq0_nd
            exact hq0_nd.2.2 _ hmem_drop _ hmem_rt rfl
          have hshort0 : α.take (idx + 1) ++ [(α.dropLast ++ r0.tail).getLastD p] ∈
              SCLarge.fwdPaths G p v (idx - 1 + 1) :=
            fwdPaths_append G hα_take (by rw [hα_take_last]; exact hadj_y.symm) hq0_last_not
          have hshort : α.take (idx + 1) ++ [(α.dropLast ++ r0.tail).getLastD p] ∈
              SCLarge.fwdPaths G p v idx := by
            rwa [show idx - 1 + 1 = idx by omega] at hshort0
          have heq := hchk.2.1 idx (by omega) (i + m) (by omega) _ hshort _ hq0 (by simp)
          have hlen_eq := congrArg List.length heq
          have hlen1 := ((mem_fwdPaths_iff G).1 hshort).2.2.2.1
          have hlen2 := ((mem_fwdPaths_iff G).1 hq0).2.2.2.1
          omega
      · exact hy_not_r0 (List.mem_of_mem_tail hmemr)
    rw [hr_tail_eq, ← List.append_assoc]
    have e : i + (m + 1) = i + m + 1 := by omega
    rw [e]
    exact fwdPaths_append G hq0 hadj_y hy_not_q0

private lemma fwdSet_subtree_subset {d : ℕ} {O Inc : Finset V} {p v : V} {Dmax i D' : ℕ}
    (hchk : chkFwd G d O Inc p v Dmax) (hpInc : p ∈ Inc)
    {α : List V} (hα : α ∈ SCLarge.fwdPaths G p v i)
    (hi1 : 1 ≤ i) (hsum : i + D' ≤ Dmax) :
    fwdSet G (α[i]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
      (α[i + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) D' ⊆
      fwdSet G p v (i + D') := by
  intro y hy
  simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hy ⊢
  obtain ⟨m, hm, r, hr, rfl⟩ := hy
  have hmem := fwdPaths_subtree G hchk hpInc hα hi1 hsum m (by omega) r hr
  have hrtne : r.tail ≠ [] := by
    have hlen := ((mem_fwdPaths_iff G).1 hr).2.2.2.1
    intro h; have := congrArg List.length h; simp [hlen] at this
  exact ⟨i + m, by omega, α.dropLast ++ r.tail, hmem, getLastD_append_tail hrtne p _⟩

private lemma fwdPaths_subtree_inj {d : ℕ} {O Inc : Finset V} {p v : V} {Dmax i D' : ℕ}
    (hchk : chkFwd G d O Inc p v Dmax) (hpInc : p ∈ Inc)
    {α : List V} (hα : α ∈ SCLarge.fwdPaths G p v i)
    (hi1 : 1 ≤ i) (hsum : i + D' ≤ Dmax) :
    ∀ m₁ ≤ D', ∀ m₂ ≤ D',
      ∀ r₁ ∈ SCLarge.fwdPaths G
          (α[i]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
          (α[i + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) m₁,
      ∀ r₂ ∈ SCLarge.fwdPaths G
          (α[i]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
          (α[i + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) m₂,
      r₁.getLastD (α[i]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) =
        r₂.getLastD (α[i]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) → r₁ = r₂ := by
  intro m₁ hm₁ m₂ hm₂ r₁ hr₁ r₂ hr₂ hlast
  have h1 := fwdPaths_subtree G hchk hpInc hα hi1 hsum m₁ hm₁ r₁ hr₁
  have h2 := fwdPaths_subtree G hchk hpInc hα hi1 hsum m₂ hm₂ r₂ hr₂
  have hrtne1 : r₁.tail ≠ [] := by
    have hlen := ((mem_fwdPaths_iff G).1 hr₁).2.2.2.1
    intro h; have := congrArg List.length h; simp [hlen] at this
  have hrtne2 : r₂.tail ≠ [] := by
    have hlen := ((mem_fwdPaths_iff G).1 hr₂).2.2.2.1
    intro h; have := congrArg List.length h; simp [hlen] at this
  have heq := hchk.2.1 (i + m₁) (by omega) (i + m₂) (by omega) _ h1 _ h2
    (by rw [getLastD_append_tail hrtne1 p _, getLastD_append_tail hrtne2 p _, hlast])
  have hteq : r₁.tail = r₂.tail := List.append_cancel_left heq
  have hh1 := ((mem_fwdPaths_iff G).1 hr₁).1
  have hh2 := ((mem_fwdPaths_iff G).1 hr₂).1
  cases r₁ with
  | nil => simp at hh1
  | cons a₁ t₁ =>
    cases r₂ with
    | nil => simp at hh2
    | cons a₂ t₂ =>
      simp at hh1 hh2 hteq; subst hh1; subst hh2; subst hteq; rfl

/-! ### Route spines and `bInt`/`retInt` tree structure -/

private lemma mem_rtPre_iff {a₀ x : V} {t : ℕ} {u : List V} :
    u ∈ rtPre G a₀ x t ↔
      u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = t + 1 ∧ a₀ ∉ u := by
  unfold rtPre; rw [mem_filter, Walks.mem_pfrom]; tauto

private lemma vtx_eq_getElem {x : V} {u : List V} {s : ℕ} (hs : s < u.length) :
    vtx x u s = u[s]'hs := List.getD_eq_getElem u x hs

private lemma prd_eq_getElem {a₀ : V} {u : List V} {s : ℕ} (hs0 : 0 < s) (hs : s - 1 < u.length) :
    prd a₀ u s = u[s - 1]'hs := by
  unfold prd; rw [if_neg (by omega)]; exact List.getD_eq_getElem u a₀ hs

private lemma adj_prd_vtx {a₀ x : V} {t s : ℕ} {u : List V}
    (hadj0 : G.Adj a₀ x) (hu : u ∈ rtPre G a₀ x t) (hs : s ≤ t) :
    G.Adj (prd a₀ u s) (vtx x u s) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := (mem_rtPre_iff G).1 hu
  cases s with
  | zero =>
    have hv0 : vtx x u 0 = x := by
      cases u with | nil => simp at hh | cons a rest => simp at hh; subst hh; simp [vtx]
    rw [hv0]; simpa [prd] using hadj0
  | succ m =>
    rw [prd_eq_getElem (Nat.succ_pos m) (by omega), vtx_eq_getElem (by omega)]
    exact isChain_adj_getElem G hch (i := m) (by omega)

private lemma spine_mem_fwdPaths {a₀ x : V} {t t₀ len : ℕ} {u : List V}
    (hadj0 : G.Adj a₀ x) (hu : u ∈ rtPre G a₀ x t) (hbound : t₀ + len ≤ t) :
    prd a₀ u t₀ :: (u.drop t₀).take (len + 1) ∈
      SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) len := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := (mem_rtPre_iff G).1 hu
  set seg := (u.drop t₀).take (len + 1)
  have hseg_len : seg.length = len + 1 := by
    simp only [seg, List.length_take, List.length_drop, hlen]; omega
  have hseg0 : seg[0]'(by omega) = vtx x u t₀ := by
    rw [vtx_eq_getElem (by omega)]
    simp only [seg, List.getElem_take, List.getElem_drop, add_zero]
  have hseg_ch : seg.IsChain G.Adj := isChain_take (len + 1) (isChain_drop t₀ hch)
  have hseg_nd : seg.Nodup :=
    (hnd.sublist (List.drop_sublist t₀ u)).sublist (List.take_sublist _ _)
  have hprd_not : prd a₀ u t₀ ∉ seg := by
    cases t₀ with
    | zero =>
      simp only [prd, ↓reduceIte]
      intro hmem; exact ha0 (List.mem_of_mem_drop (List.mem_of_mem_take hmem))
    | succ m =>
      rw [prd_eq_getElem (Nat.succ_pos m) (by omega)]
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨r, hr, hreq⟩ := hmem
      simp only [seg, List.getElem_take, List.getElem_drop] at hreq
      have := (List.Nodup.getElem_inj_iff hnd).1 hreq
      omega
  have hseg_head : seg.head? = some (vtx x u t₀) := by
    cases h : seg with
    | nil => simp [h] at hseg_len
    | cons a rest =>
      have : a = vtx x u t₀ := by simpa [h] using hseg0
      simp [this]
  rw [mem_fwdPaths_iff]
  refine ⟨rfl, List.nodup_cons.2 ⟨hprd_not, hseg_nd⟩, ?_, by simp [hseg_len], ?_⟩
  · cases h : seg with
    | nil => simp [h] at hseg_len
    | cons a rest =>
      rw [h] at hseg_ch hseg_head
      simp at hseg_head; subst hseg_head
      exact List.isChain_cons_cons.2 ⟨adj_prd_vtx G hadj0 hu (by omega), hseg_ch⟩
  · simpa [← List.head?_eq_getElem?] using hseg_head

private lemma prd_mem_inc {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hadj0 : G.Adj a₀ x) {t k : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) (hk : k < nBat R θ) (hkt : (batAt R θ k).start ≤ t) :
    prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k) := by
  cases k with
  | zero =>
    rw [batAt_start_zero R hR θ hk]; simp [prd]
  | succ m =>
    apply mem_insert_of_mem
    have hmlt : m < nBat R θ := by omega
    have hbm := batAt_bounds hR hθ hmlt
    have hsucc := batAt_start_succ R hR θ hk
    set tm := (batAt R θ m).start
    set lm := (batAt R θ m).len
    set Tm := (batAt R θ m).dep
    have hmem_fwd : prd a₀ u (tm + lm) ∈ fwdSet G (prd a₀ u tm) (vtx x u tm) Tm := by
      have hsp := spine_mem_fwdPaths G hadj0 hu (t₀ := tm) (len := lm - 1) (by omega)
      simp only [fwdSet, mem_biUnion, mem_range, mem_image]
      refine ⟨lm - 1, by omega, _, hsp, ?_⟩
      have hne : prd a₀ u tm :: (u.drop tm).take (lm - 1 + 1) ≠ [] := List.cons_ne_nil _ _
      rw [getLastD_eq_getElem hne]
      have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
      have hlt : ((u.drop tm).take (lm - 1 + 1)).length = lm := by
        rw [List.length_take, List.length_drop, hulen]; omega
      have hlen_sp : (prd a₀ u tm :: (u.drop tm).take (lm - 1 + 1)).length = lm + 1 := by simp [hlt]
      rw [prd_eq_getElem (s := tm + lm) (by omega) (by omega)]
      have hidx_eq : (prd a₀ u tm :: (u.drop tm).take (lm - 1 + 1)).length - 1 = lm := by omega
      simp only [hidx_eq]
      rw [getElem_cons_of_pos _ _ hbm.1]
      simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hnot_D : prd a₀ u (tm + lm) ∉
        fwdSet G (prd a₀ u (tm + lm)) (vtx x u (tm + lm)) (Tm - lm) :=
      head_not_mem_fwdSet G _ _ _
    simp only [retInt, mem_biUnion, mem_range, mem_sdiff]
    exact ⟨m, Nat.lt_succ_self m, by rw [← hsucc]; exact hmem_fwd, by rw [← hsucc]; exact hnot_D⟩

private lemma retInt_mono {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    retInt G R θ a₀ x u k₁ ⊆ retInt G R θ a₀ x u k₂ := by
  intro y hy
  simp only [retInt, mem_biUnion, mem_range] at hy ⊢
  obtain ⟨m, hm, hym⟩ := hy
  exact ⟨m, by omega, hym⟩

private lemma retInt_succ {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (k : ℕ) :
    retInt G R θ a₀ x u (k + 1) = retInt G R θ a₀ x u k ∪
      (fwdSet G (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start) (batAt R θ k).dep \
        fwdSet G (prd a₀ u ((batAt R θ k).start + (batAt R θ k).len))
          (vtx x u ((batAt R θ k).start + (batAt R θ k).len))
          ((batAt R θ k).dep - (batAt R θ k).len)) := by
  unfold retInt
  rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

/-- Tree invariant for `retInt` and `bInt` along a live prefix `u`. -/
private lemma retInt_bInt_isTree {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) :
    ∀ k' ≤ k,
      (0 < k' →
        IsTree G (retInt G R θ a₀ x u k') x ∧
        vtx x u (batAt R θ k').start ∉ retInt G R θ a₀ x u k' ∧
        (∀ y ∈ retInt G R θ a₀ x u k',
          G.Adj (vtx x u (batAt R θ k').start) y → y = prd a₀ u (batAt R θ k').start)) ∧
      IsTree G (bInt G R θ a₀ x u k') x := by
  intro k' hk'
  have hulen : u.length = (batAt R θ k).start + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  induction k' with
  | zero =>
    refine ⟨fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
    have h0lt : 0 < nBat R θ := by omega
    have hb0 := batAt_bounds hR hθ h0lt
    have hs0 : (batAt R θ 0).start = 0 := batAt_start_zero R hR θ h0lt
    have hchk0 := (hlive 0 (Nat.zero_le k)).2.2
    have hv0 : vtx x u 0 = x := by
      have hh := ((mem_rtPre_iff G).1 hu).1
      cases u with | nil => simp at hh | cons a rest => simp at hh; subst hh; simp [vtx]
    have hbInt0 : bInt G R θ a₀ x u 0 = fwdSet G a₀ x (batAt R θ 0).dep := by
      simp [bInt, retInt, hs0, hv0, prd]
    rw [hbInt0]
    rw [hs0, hv0] at hchk0
    simp only [prd, ↓reduceIte] at hchk0
    exact isTree_fwdSet G hadj0 (by omega) hb0.2.2.2 hchk0.2.1
  | succ m ih =>
    obtain ⟨hIHm, hBm⟩ := ih (by omega)
    have hmlt : m < nBat R θ := by omega
    have hm1lt : m + 1 < nBat R θ := by omega
    have hbm := batAt_bounds hR hθ hmlt
    have hbm1 := batAt_bounds hR hθ hm1lt
    set tm := (batAt R θ m).start
    set lm := (batAt R θ m).len
    set Tm := (batAt R θ m).dep
    set pm := prd a₀ u tm
    set vm := vtx x u tm
    set p_end := prd a₀ u (tm + lm)
    set v_end := vtx x u (tm + lm)
    set Fm := fwdSet G pm vm Tm
    set Dm := fwdSet G p_end v_end (Tm - lm)
    set Retm := retInt G R θ a₀ x u m
    have hsucc : tm + lm = (batAt R θ (m + 1)).start := batAt_start_succ R hR θ hm1lt
    have htm_le : tm + lm ≤ (batAt R θ k).start := by
      rw [hsucc]; exact batAt_start_le R hR θ hk' hk
    have hchkm : chkFwd G d O (insert a₀ Retm) pm vm (3 * R) := (hlive m (by omega)).2.2
    have hchkm1 : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u (m + 1))) p_end v_end (3 * R) := by
      have := (hlive (m + 1) hk').2.2
      rwa [← hsucc] at this
    have hpm_inc : pm ∈ insert a₀ Retm :=
      prd_mem_inc G hR hθ hadj0 hu hmlt (by omega)
    set α := pm :: (u.drop tm).take (lm + 1)
    have hα : α ∈ SCLarge.fwdPaths G pm vm lm := spine_mem_fwdPaths G hadj0 hu htm_le
    have hαlen : α.length = lm + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
    have hpend_eq : p_end = α[lm]'(by omega) := by
      rw [show p_end = prd a₀ u (tm + lm) from rfl, prd_eq_getElem (by omega) (by omega)]
      rw [show α[lm]'(by omega) = ((u.drop tm).take (lm + 1))[lm - 1]'(by simp [hulen]; omega) from
        getElem_cons_of_pos pm _ hbm.1 _]
      simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hvend_eq : v_end = α[lm + 1]'(by omega) := by
      rw [show v_end = vtx x u (tm + lm) from rfl, vtx_eq_getElem (by omega)]
      simp only [α, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
    have hDm_sub_Fm : Dm ⊆ Fm := by
      have h := fwdSet_subtree_subset G hchkm hpm_inc hα hbm.1 (D' := Tm - lm) (by omega)
      have e1 : lm + (Tm - lm) = Tm := by omega
      rwa [← hpend_eq, ← hvend_eq, e1] at h
    have hDm_disj_Retm : Disjoint Retm Dm := by
      rw [Finset.disjoint_left]
      intro y hyR hyD
      simp only [Dm, fwdSet, mem_biUnion, mem_range, mem_image] at hyD
      obtain ⟨r, hr, q, hq, rfl⟩ := hyD
      have hq' := fwdPaths_subtree G hchkm hpm_inc hα hbm.1 (D' := Tm - lm) (by omega) r (by omega)
        q (by rwa [← hpend_eq, ← hvend_eq])
      have hqtne : q.tail ≠ [] := by
        have hl := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
        intro h; have := congrArg List.length h; simp [hl] at this
      have hlast_eq : (α.dropLast ++ q.tail).getLastD pm = q.getLastD p_end :=
        getLastD_append_tail hqtne pm p_end
      exact (hchkm.2.2 (lm + r) (by omega) (by omega) _ hq').2.1
        (hlast_eq.symm ▸ mem_insert_of_mem hyR)
    have hRetm1_eq : retInt G R θ a₀ x u (m + 1) = bInt G R θ a₀ x u m \ Dm := by
      rw [retInt_succ, bInt, Finset.union_sdiff_distrib,
        Finset.sdiff_eq_self_of_disjoint hDm_disj_Retm]
    -- Unique bridge between `bInt m \ Dm` and `Dm` is `(p_end, v_end)`
    have hbridge_D : ∀ a ∈ bInt G R θ a₀ x u m \ Dm, ∀ b ∈ Dm,
        G.Adj a b → a = p_end ∧ b = v_end := by
      intro a ha b hb hadj
      obtain ⟨haB, haD⟩ := mem_sdiff.1 ha
      simp only [Dm, fwdSet, mem_biUnion, mem_range, mem_image] at hb
      obtain ⟨r, hr, q, hq, rfl⟩ := hb
      have hq' := fwdPaths_subtree G hchkm hpm_inc hα hbm.1 (D' := Tm - lm) (by omega) r (by omega)
        q (by rwa [← hpend_eq, ← hvend_eq])
      have hqne : q ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq).1
      have hqtne : q.tail ≠ [] := by
        have hl := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
        intro h; have := congrArg List.length h; simp [hl] at this
      have hlast_eq : (α.dropLast ++ q.tail).getLastD pm = q.getLastD p_end :=
        getLastD_append_tail hqtne pm p_end
      have haFm : a ∈ Fm := by
        rcases mem_union.1 haB with haR | haF
        · exfalso
          exact (hchkm.2.2 (lm + r) (by omega) (by omega) _ hq').2.2 a (mem_insert_of_mem haR)
            (by rw [hlast_eq]; exact hadj.symm)
        · exact haF
      simp only [Fm, fwdSet, mem_biUnion, mem_range, mem_image] at haFm
      obtain ⟨ja, hja, qa, hqa, hqa_last⟩ := haFm
      rcases fwdSet_adj_classify G hbm.2.2.2 hchkm.2.1 hja (by omega) hqa hq'
          (by rw [hqa_last, hlast_eq]; exact hadj) with heq | heq
      · -- `α.dropLast ++ q.tail = qa ++ [q.getLastD p_end]`
        have hlen_eq := congrArg List.length heq
        have hlen1 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
        have hlen2 := ((mem_fwdPaths_iff G).1 hqa).2.2.2.1
        have hr0 : r = 0 := by
          by_contra hrpos
          -- `q.dropLast ∈ fwdPaths p_end v_end (r - 1)` ends at `a`, so `a ∈ Dm`, contradiction!
          have hqdl : q.take (r - 1 + 2) ∈ SCLarge.fwdPaths G p_end v_end (r - 1) :=
            fwdPaths_take G hq (by omega)
          have hqdl_eq : q.dropLast = q.take (r - 1 + 2) := by
            rw [List.dropLast_eq_take, ((mem_fwdPaths_iff G).1 hq).2.2.2.1]
            congr 1; omega
          have ha_in_Dm : a ∈ Dm := by
            simp only [Dm, fwdSet, mem_biUnion, mem_range, mem_image]
            refine ⟨r - 1, by omega, q.dropLast, hqdl_eq ▸ hqdl, ?_⟩
            have hq_tail_dl : (α.dropLast ++ q.tail).dropLast = qa := by
              rw [heq, List.dropLast_concat]
            have hq_tail_dl2 : (α.dropLast ++ q.tail).dropLast = α.dropLast ++ q.tail.dropLast :=
              List.dropLast_append_of_ne_nil hqtne
            have hqa_eq : qa = α.dropLast ++ q.tail.dropLast := by
              rw [← hq_tail_dl, hq_tail_dl2]
            have hqtdl_ne : q.tail.dropLast ≠ [] := by
              have hl := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
              intro h; have := congrArg List.length h; simp [hl] at this; omega
            rw [← hqa_last, hqa_eq]
            exact (getLastD_append_tail_dropLast hqtne hqtdl_ne pm p_end).symm
          exact haD ha_in_Dm
        subst hr0
        rw [fwdPaths_zero_eq G hq] at heq ⊢
        simp only [List.tail_cons] at heq
        have hqa_eq : qa = α.dropLast := by
          have := congrArg List.dropLast heq
          simpa using this.symm
        refine ⟨?_, rfl⟩
        rw [← hqa_last, hqa_eq]
        have hαdl_ne : α.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp [hαlen] at this
        rw [getLastD_eq_getElem hαdl_ne]
        have hlen_dl : α.dropLast.length = lm + 1 := by simp [hαlen]
        simp only [hlen_dl, Nat.add_sub_cancel, List.getElem_dropLast, hpend_eq]
      · -- `qa = (α.dropLast ++ q.tail) ++ [a]`, so `q ++ [a] ∈ fwdPaths p_end v_end (r + 1)` → `a ∈ Dm`!
        exfalso
        have hlen_eq := congrArg List.length heq
        rw [List.length_append, List.length_singleton] at hlen_eq
        have hlen1 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
        have hlen2 := ((mem_fwdPaths_iff G).1 hqa).2.2.2.1
        have hr_lt : r + 1 < Tm - lm := by omega
        have ha_not_q : a ∉ q := by
          intro ham
          have hqand := ((mem_fwdPaths_iff G).1 hqa).2.1
          rw [heq, hqa_last, List.nodup_append] at hqand
          cases hq_c : q with
          | nil => exact absurd hq_c hqne
          | cons u0 t =>
            rw [hq_c] at ham
            rcases List.mem_cons.1 ham with hau0 | hat
            · have hp_in_αdl : u0 ∈ α.dropLast := by
                have hh0 := ((mem_fwdPaths_iff G).1 hq).1
                rw [hq_c] at hh0; simp at hh0; subst hh0
                have hidx : lm < α.dropLast.length := by rw [List.length_dropLast, hαlen]; omega
                have : α.dropLast[lm]'hidx = p_end := by rw [List.getElem_dropLast]; exact hpend_eq.symm
                exact this ▸ List.getElem_mem hidx
              exact hqand.2.2 u0 (List.mem_append_left _ hp_in_αdl) a (List.mem_singleton_self _) hau0.symm
            · exact hqand.2.2 a (List.mem_append_right _ (by simpa [hq_c] using hat)) a
                (List.mem_singleton_self _) rfl
        have hqa_Dm : a ∈ Dm := by
          simp only [Dm, fwdSet, mem_biUnion, mem_range, mem_image]
          exact ⟨r + 1, hr_lt, q ++ [a], fwdPaths_append G hq hadj.symm ha_not_q, by simp⟩
        exact haD hqa_Dm
    have hx_not_Dm : x ∉ Dm := by
      cases m with
      | zero =>
        intro hxD
        simp only [Dm, fwdSet, mem_biUnion, mem_range, mem_image] at hxD
        obtain ⟨r, hr, q, hq, hql⟩ := hxD
        have hq' := fwdPaths_subtree G hchkm hpm_inc hα hbm.1 (D' := Tm - lm) (by omega) r (by omega)
          q (by rwa [← hpend_eq, ← hvend_eq])
        have hqtne : q.tail ≠ [] := by
          have hl := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
          intro h; have := congrArg List.length h; simp [hl] at this
        have hlast_eq : (α.dropLast ++ q.tail).getLastD pm = x := by
          rw [getLastD_append_tail hqtne pm p_end, hql]
        have hs0 : tm = 0 := batAt_start_zero R hR θ hmlt
        have hpm0 : pm = a₀ := by simp [pm, hs0, prd]
        have hvm0 : vm = x := by
          have hh := ((mem_rtPre_iff G).1 hu).1
          cases u with | nil => simp at hh | cons a rest => simp at hh; subst hh; simp [vm, hs0, vtx]
        have h0mem : [pm, vm] ∈ SCLarge.fwdPaths G pm vm 0 :=
          fwdPaths_zero G (by rw [hpm0, hvm0]; exact hadj0)
        have heq := hchkm.2.1 (lm + r) (by omega) 0 (by omega) _ hq' _ h0mem
          (by rw [hlast_eq, ← hvm0]; rfl)
        have hlen1 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
        rw [heq] at hlen1; simp at hlen1; omega
      | succ m' =>
        have hxR : x ∈ Retm := (hIHm (Nat.succ_pos m')).1.1
        exact Finset.disjoint_left.1 hDm_disj_Retm hxR
    have hTree_Retm1 : IsTree G (retInt G R θ a₀ x u (m + 1)) x := by
      rw [hRetm1_eq]
      exact isTree_sdiff_bridge G hBm (hDm_sub_Fm.trans Finset.subset_union_right) hx_not_Dm hbridge_D
    have hvend_in_Dm : v_end ∈ Dm := by
      simp only [Dm, fwdSet, mem_biUnion, mem_range, mem_image]
      exact ⟨0, by omega, [p_end, v_end], fwdPaths_zero G (adj_prd_vtx G hadj0 hu htm_le), rfl⟩
    have hvend_not_Retm1 : v_end ∉ retInt G R θ a₀ x u (m + 1) := by
      rw [hRetm1_eq, mem_sdiff]; exact fun h => h.2 hvend_in_Dm
    have hvend_adj : ∀ y ∈ retInt G R θ a₀ x u (m + 1), G.Adj v_end y → y = p_end := by
      intro y hy hadj
      rw [hRetm1_eq] at hy
      exact (hbridge_D y hy v_end hvend_in_Dm hadj.symm).1
    have hFm1_tree : IsTree G (fwdSet G p_end v_end (batAt R θ (m + 1)).dep) v_end :=
      isTree_fwdSet G (adj_prd_vtx G hadj0 hu htm_le) (by omega) hbm1.2.2.2 hchkm1.2.1
    have hdisj_m1 : Disjoint (retInt G R θ a₀ x u (m + 1))
        (fwdSet G p_end v_end (batAt R θ (m + 1)).dep) := by
      rw [Finset.disjoint_left]
      intro y hyR hyF
      simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hyF
      obtain ⟨j, hj, q, hq, rfl⟩ := hyF
      cases j with
      | zero =>
        rw [fwdPaths_zero_eq G hq] at hyR
        exact hvend_not_Retm1 (by simpa using hyR)
      | succ j' =>
        exact (hchkm1.2.2 (j' + 1) (by omega) (by omega) q hq).2.1 (mem_insert_of_mem hyR)
    have hpend_in_Retm1 : p_end ∈ retInt G R θ a₀ x u (m + 1) := by
      have hp_inc := prd_mem_inc G hR hθ hadj0 hu hm1lt (by omega)
      rw [← hsucc] at hp_inc
      rcases mem_insert.1 hp_inc with hp_a0 | hp_r
      · exfalso
        have hulen' := ((mem_rtPre_iff G).1 hu).2.2.2.1
        have ha0_not := ((mem_rtPre_iff G).1 hu).2.2.2.2
        have hp_mem : p_end ∈ u := by
          rw [show p_end = prd a₀ u (tm + lm) from rfl, prd_eq_getElem (by omega) (by omega)]
          exact List.getElem_mem (by omega)
        exact ha0_not (hp_a0 ▸ hp_mem)
      · exact hp_r
    have hbridge_m1 : ∀ a ∈ retInt G R θ a₀ x u (m + 1),
        ∀ b ∈ fwdSet G p_end v_end (batAt R θ (m + 1)).dep, G.Adj a b → a = p_end ∧ b = v_end := by
      intro a ha b hb hadj
      simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hb
      obtain ⟨j, hj, q, hq, rfl⟩ := hb
      cases j with
      | zero =>
        rw [fwdPaths_zero_eq G hq] at hadj ⊢
        exact ⟨hvend_adj a ha hadj.symm, rfl⟩
      | succ j' =>
        exfalso
        exact (hchkm1.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 a (mem_insert_of_mem ha) hadj.symm
    have hTree_Bm1 : IsTree G (bInt G R θ a₀ x u (m + 1)) x := by
      unfold bInt
      rw [← hsucc]
      exact isTree_union_bridge G hTree_Retm1 hFm1_tree hdisj_m1 hpend_in_Retm1
        (adj_prd_vtx G hadj0 hu htm_le) hbridge_m1
    exact ⟨fun _ => ⟨hTree_Retm1, by rwa [← hsucc], by intro y hy; rw [← hsucc]; exact hvend_adj y hy⟩,
      hTree_Bm1⟩

private lemma treeReg_of_isTree {d : ℕ} {lamLo : ℝ} {lam : V → ℝ}
    (hlam : SCCutsPre.LamOK d lamLo lam) {I : Finset V} {r : V} (hT : IsTree G I r) :
    TreeReg G d lamLo lam I r :=
  ⟨hT.1, hT.2.1, hT.2.2, fun y _ => hlam y⟩

end fwd_geom

/-! ## Section 6: Omission of `stepF`, `multB`, `Jm`, `cEnd`, `dW`, `dRoot` -/

section mult_omit

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma dAStep_congr_pst {d : ℕ} {lam : V → ℝ} {I : Finset V} {p z v : V}
    {σ₁ σ₂ : V → Bool}
    (hp : pst (SCProb.hcMu G lam) I z p σ₁ = pst (SCProb.hcMu G lam) I z p σ₂)
    (hw : ∀ w ∈ (kidsF G p z).erase v,
      pst (SCProb.hcMu G lam) I z w σ₁ = pst (SCProb.hcMu G lam) I z w σ₂) :
    dAStep G d lam I p z v σ₁ = dAStep G d lam I p z v σ₂ := by
  unfold dAStep
  rw [hp]
  have hint :
      (∫ t in (0 : ℝ)..1, ∏ w ∈ (kidsF G p z).erase v,
        (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) z w - pst (SCProb.hcMu G lam) I z w σ₁) /
          (1 - SCCutsPre.sRow (SCProb.hcMu G lam) z w)))) =
      (∫ t in (0 : ℝ)..1, ∏ w ∈ (kidsF G p z).erase v,
        (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) z w - pst (SCProb.hcMu G lam) I z w σ₂) /
          (1 - SCCutsPre.sRow (SCProb.hcMu G lam) z w)))) :=
    intervalIntegral.integral_congr fun t _ =>
      Finset.prod_congr rfl fun w hwm => by rw [hw w hwm]
  rw [hint]

/-- Core omission for `stepF` at a step `s` inside batch `k'`, assuming `ζ` is either inside
`bInt k'` or outside `Inc_{k'+1}` and not adjacent to `Inc_{k'+1}`. -/
private lemma stepF_omit_core {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {t k' s : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hk' : k' < nBat R θ) (hbound : (batAt R θ k').start + (batAt R θ k').len ≤ t)
    (hlive : liveAt G d c0 W O R θ a₀ x u k')
    (hs1 : (batAt R θ k').start ≤ s) (hs2 : s < (batAt R θ k').start + (batAt R θ k').len)
    {ζ : V} {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true))
    (hζ : ζ ∈ bInt G R θ a₀ x u k' ∨
      (ζ ∉ insert a₀ (retInt G R θ a₀ x u (k' + 1)) ∧
       ∀ y ∈ insert a₀ (retInt G R θ a₀ x u (k' + 1)), ¬ G.Adj ζ y)) :
    stepF G d lam R θ a₀ x u s (Function.update σ ζ true) =
      stepF G d lam R θ a₀ x u s (Function.update σ ζ false) := by
  have hbo : batOf R θ s = k' := batOf_eq_of_mem R hR θ hk' hs1 hs2
  unfold stepF
  rw [hbo]
  set I' := bInt G R θ a₀ x u k'
  set p := prd a₀ u s
  set z := vtx x u s
  set v := vtx x u (s + 1)
  suffices hpst : ∀ q ∈ insert p ((kidsF G p z).erase v),
      pst (SCProb.hcMu G lam) I' z q (Function.update σ ζ true) =
        pst (SCProb.hcMu G lam) I' z q (Function.update σ ζ false) by
    exact congrArg Neg.neg (dAStep_congr_pst G (hpst p (mem_insert_self _ _))
      (fun w hw => hpst w (mem_insert_of_mem hw)))
  intro q hq
  rcases hζ with hζI | ⟨hζInc, hζAdj⟩
  · exact pst_eq_of_mem hζI σ
  · -- Case `ζ ∉ I'`: partition `I'.erase z` into `U₁` and `U₂ = fwdSet G z v (T' - j - 1)`
    have hbk' := batAt_bounds hR hθ hk'
    set t' := (batAt R θ k').start
    set l' := (batAt R θ k').len
    set T' := (batAt R θ k').dep
    set j := s - t'
    set p' := prd a₀ u t'
    set v' := vtx x u t'
    set U₂ := fwdSet G z v (T' - j - 1)
    set U₁ := (I'.erase z) \ U₂
    have hchk : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k')) p' v' (3 * R) :=
      (hlive k' le_rfl).2.2
    have hp'Inc : p' ∈ insert a₀ (retInt G R θ a₀ x u k') :=
      prd_mem_inc G hR hθ hadj0 hu hk' (by omega)
    set αv := p' :: (u.drop t').take (j + 2)
    have hαv : αv ∈ SCLarge.fwdPaths G p' v' (j + 1) :=
      spine_mem_fwdPaths G hadj0 hu (t₀ := t') (len := j + 1) (by omega)
    have hαv_len : αv.length = j + 3 := ((mem_fwdPaths_iff G).1 hαv).2.2.2.1
    have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
    have hz_eq : z = αv[j + 1]'(by omega) := by
      rw [show z = vtx x u s from rfl, vtx_eq_getElem (by omega)]
      simp only [αv, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hv_eq : v = αv[j + 2]'(by omega) := by
      rw [show v = vtx x u (s + 1) from rfl, vtx_eq_getElem (by omega)]
      simp only [αv, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      congr 1; omega
    -- `U₂ ⊆ I'.erase z`
    have hU2_sub : U₂ ⊆ I'.erase z := by
      intro y hy
      have hy_ne_z : y ≠ z := fun e => head_not_mem_fwdSet G z v (T' - j - 1) (e ▸ hy : z ∈ U₂)
      have hy_F : y ∈ fwdSet G p' v' T' := by
        have hsub := fwdSet_subtree_subset G hchk hp'Inc hαv (by omega) (D' := T' - j - 1) (by omega)
        have e1 : j + 1 + (T' - j - 1) = T' := by omega
        rw [← hz_eq, ← hv_eq, e1] at hsub
        exact hsub hy
      exact mem_erase.2 ⟨hy_ne_z, mem_union_right _ hy_F⟩
    have h12 : Disjoint U₁ U₂ := Finset.sdiff_disjoint
    have hpart : U₁ ∪ U₂ = I'.erase z := Finset.sdiff_union_of_subset hU2_sub
    -- `D_{k'} ⊆ U₂`, hence `U₁ ⊆ retInt (k' + 1) ⊆ Inc_{k'+1}`
    have hD_sub_U2 : fwdSet G (prd a₀ u (t' + l')) (vtx x u (t' + l')) (T' - l') ⊆ U₂ := by
      set αe := p' :: (u.drop t').take (l' + 1)
      have hαe : αe ∈ SCLarge.fwdPaths G p' v' l' :=
        spine_mem_fwdPaths G hadj0 hu (t₀ := t') (len := l') (by omega)
      have hαe_len : αe.length = l' + 2 := ((mem_fwdPaths_iff G).1 hαe).2.2.2.1
      have hpe : prd a₀ u (t' + l') = αe[l']'(by omega) := by
        rw [prd_eq_getElem (by omega) (by omega)]
        rw [show αe[l']'(by omega) = ((u.drop t').take (l' + 1))[l' - 1]'(by simp [hulen]; omega) from
          getElem_cons_of_pos p' _ hbk'.1 _]
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hve : vtx x u (t' + l') = αe[l' + 1]'(by omega) := by
        rw [vtx_eq_getElem (by omega)]
        simp only [αe, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      intro y hy
      simp only [U₂, fwdSet, mem_biUnion, mem_range, mem_image] at hy ⊢
      obtain ⟨m, hm, r, hr, rfl⟩ := hy
      have hq := fwdPaths_subtree G hchk hp'Inc hαe hbk'.1 (D' := T' - l') (by omega)
        m (by omega) r (by rwa [← hpe, ← hve])
      have hqlen := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
      have hqnd := ((mem_fwdPaths_iff G).1 hq).2.1
      have hqch := ((mem_fwdPaths_iff G).1 hq).2.2.1
      have hrne : r ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hr).1
      have hrtne : r.tail ≠ [] := by
        have hl := ((mem_fwdPaths_iff G).1 hr).2.2.2.1
        intro h; have := congrArg List.length h; simp [hl] at this
      set q' := (αe.dropLast ++ r.tail).drop (j + 1)
      have hq'_len : q'.length = (l' - j - 1 + m) + 2 := by
        simp only [q', List.length_drop, hqlen]; omega
      have hq'_0 : q'[0]'(by omega) = z := by
        simp only [q', List.getElem_drop, add_zero]
        have hlt_dl : j + 1 < αe.dropLast.length := by rw [List.length_dropLast, hαe_len]; omega
        rw [List.getElem_append_left hlt_dl, List.getElem_dropLast]
        rw [show z = vtx x u s from rfl, vtx_eq_getElem (by omega)]
        simp only [αe, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hq'_1 : q'[1]'(by omega) = v := by
        simp only [q', List.getElem_drop]
        by_cases hjlast : j + 1 = l'
        · have hdl_len : αe.dropLast.length = l' + 1 := by rw [List.length_dropLast, hαe_len]; omega
          rw [List.getElem_append_right (by omega)]
          have e0 : j + 1 + 1 - αe.dropLast.length = 0 := by omega
          simp only [e0]
          have hrlen := ((mem_fwdPaths_iff G).1 hr).2.2.2.1
          have hr1 := ((mem_fwdPaths_iff G).1 hr).2.2.2.2
          have h1 := List.getElem?_eq_getElem (by omega : 1 < r.length)
          rw [hr1] at h1
          have hr_1 : r[1]'(by omega) = vtx x u (t' + l') := Option.some.inj h1.symm
          rw [List.getElem_tail, hr_1, show v = vtx x u (s + 1) from rfl]
          congr 1; omega
        · have hlt_dl : j + 1 + 1 < αe.dropLast.length := by
            rw [List.length_dropLast, hαe_len]; omega
          rw [List.getElem_append_left hlt_dl, List.getElem_dropLast]
          rw [show v = vtx x u (s + 1) from rfl, vtx_eq_getElem (by omega)]
          simp only [αe, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
          congr 1; omega
      have hq'_mem : q' ∈ SCLarge.fwdPaths G z v (l' - j - 1 + m) := by
        rw [mem_fwdPaths_iff]
        refine ⟨?_, hqnd.sublist (List.drop_sublist _ _), isChain_drop _ hqch, hq'_len, ?_⟩
        · cases hq'c : q' with
          | nil => simp [hq'c] at hq'_len
          | cons a t =>
            have : a = z := by simpa [hq'c] using hq'_0
            simp [this]
        · rw [List.getElem?_eq_getElem (by omega), hq'_1]
      refine ⟨l' - j - 1 + m, by omega, q', hq'_mem, ?_⟩
      have hq'_ne : q' ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq'_mem).1
      have hq_ne : αe.dropLast ++ r.tail ≠ [] := List.append_ne_nil_of_right_ne_nil _ hrtne
      have hlast_q' : q'.getLastD z = (αe.dropLast ++ r.tail).getLastD p' := by
        rw [getLastD_eq_getElem hq'_ne, getLastD_eq_getElem hq_ne]
        simp only [q', List.getElem_drop]
        congr 1
        rw [List.length_drop, hqlen]; omega
      rw [hlast_q']
      exact getLastD_append_tail hrtne p' _
    have hU1_sub_Inc : U₁ ⊆ insert a₀ (retInt G R θ a₀ x u (k' + 1)) := by
      intro a ha
      apply mem_insert_of_mem
      rw [retInt_succ]
      obtain ⟨haI, haU2⟩ := mem_sdiff.1 ha
      have haB := (mem_erase.1 haI).2
      rcases mem_union.1 haB with haR | haF
      · exact mem_union_left _ haR
      · exact mem_union_right _ (mem_sdiff.2 ⟨haF, fun hD => haU2 (hD_sub_U2 hD)⟩)
    -- No edge between `U₁` and `U₂`
    have hsep : ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ G.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨haI, haU2⟩ := mem_sdiff.1 ha
      obtain ⟨ha_ne_z, haB⟩ := mem_erase.1 haI
      simp only [U₂, fwdSet, mem_biUnion, mem_range, mem_image] at hb
      obtain ⟨mb, hmb, rb, hrb, rfl⟩ := hb
      have hqb := fwdPaths_subtree G hchk hp'Inc hαv (by omega) (D' := T' - j - 1) (by omega)
        mb (by omega) rb (by rwa [← hz_eq, ← hv_eq])
      have hrb_ne : rb ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hrb).1
      have hrbt_ne : rb.tail ≠ [] := by
        have hl := ((mem_fwdPaths_iff G).1 hrb).2.2.2.1
        intro h; have := congrArg List.length h; simp [hl] at this
      have hqb_last : (αv.dropLast ++ rb.tail).getLastD p' = rb.getLastD z :=
        getLastD_append_tail hrbt_ne p' z
      have haF : a ∈ fwdSet G p' v' T' := by
        rcases mem_union.1 haB with haR | haF
        · exfalso
          exact (hchk.2.2 (j + 1 + mb) (by omega) (by omega) _ hqb).2.2 a (mem_insert_of_mem haR)
            (by rw [hqb_last]; exact hadj.symm)
        · exact haF
      simp only [fwdSet, mem_biUnion, mem_range, mem_image] at haF
      obtain ⟨ja, hja, qa, hqa, hqa_last⟩ := haF
      rcases fwdSet_adj_classify G hbk'.2.2.2 hchk.2.1 hja (by omega) hqa hqb
          (by rw [hqa_last, hqb_last]; exact hadj) with heq | heq
      · -- `αv.dropLast ++ rb.tail = qa ++ [rb.getLastD z]`
        cases mb with
        | zero =>
          rw [fwdPaths_zero_eq G hrb] at heq
          simp only [List.tail_cons] at heq
          have hqa_eq : qa = αv.dropLast := by
            have := congrArg List.dropLast heq
            simpa using this.symm
          have hαv_dl_ne : αv.dropLast ≠ [] := by
            intro h; have := congrArg List.length h; simp [hαv_len] at this
          have ha_eq_z : a = z := by
            rw [← hqa_last, hqa_eq, getLastD_eq_getElem hαv_dl_ne]
            have hdl : αv.dropLast.length = j + 2 := by simp [hαv_len]
            simp only [hdl, List.getElem_dropLast, hz_eq]
            congr 1
          exact ha_ne_z ha_eq_z
        | succ m' =>
          have hrb_dl : rb.take (m' + 2) ∈ SCLarge.fwdPaths G z v m' :=
            fwdPaths_take G hrb (Nat.le_succ m')
          have hrb_dl_eq : rb.dropLast = rb.take (m' + 2) := by
            rw [List.dropLast_eq_take, ((mem_fwdPaths_iff G).1 hrb).2.2.2.1]; congr 1
          have ha_in_U2 : a ∈ U₂ := by
            simp only [U₂, fwdSet, mem_biUnion, mem_range, mem_image]
            refine ⟨m', by omega, rb.dropLast, hrb_dl_eq ▸ hrb_dl, ?_⟩
            have hqa_eq : qa = αv.dropLast ++ rb.tail.dropLast := by
              have h1 := congrArg List.dropLast heq
              rw [List.dropLast_append_of_ne_nil hrbt_ne, List.dropLast_concat] at h1
              exact h1.symm
            have htdl_ne : rb.tail.dropLast ≠ [] := by
              have hl := ((mem_fwdPaths_iff G).1 hrb).2.2.2.1
              intro h; have := congrArg List.length h; simp [hl] at this
            rw [← hqa_last, hqa_eq]
            exact (getLastD_append_tail_dropLast hrbt_ne htdl_ne p' z).symm
          exact haU2 ha_in_U2
      · -- `qa = (αv.dropLast ++ rb.tail) ++ [a]` → `rb ++ [a] ∈ fwdPaths z v (mb + 1)` → `a ∈ U₂`
        have hlen_eq := congrArg List.length heq
        rw [List.length_append, List.length_singleton] at hlen_eq
        have hlen1 := ((mem_fwdPaths_iff G).1 hqb).2.2.2.1
        have hlen2 := ((mem_fwdPaths_iff G).1 hqa).2.2.2.1
        have hmb_lt : mb + 1 < T' - j - 1 := by omega
        have ha_not_rb : a ∉ rb := by
          intro ham
          have hqand := ((mem_fwdPaths_iff G).1 hqa).2.1
          rw [heq, hqa_last, List.nodup_append] at hqand
          cases h : rb with
          | nil => exact absurd h hrb_ne
          | cons u0 t =>
            rw [h] at ham
            rcases List.mem_cons.1 ham with hau0 | hat
            · have hz_in_dl : u0 ∈ αv.dropLast := by
                have hh0 := ((mem_fwdPaths_iff G).1 hrb).1
                rw [h] at hh0; simp at hh0; subst hh0
                have hidx : j + 1 < αv.dropLast.length := by rw [List.length_dropLast, hαv_len]; omega
                have : αv.dropLast[j + 1]'hidx = z := by rw [List.getElem_dropLast]; exact hz_eq.symm
                exact this ▸ List.getElem_mem hidx
              exact hqand.2.2 u0 (List.mem_append_left _ hz_in_dl) a (List.mem_singleton_self _) hau0.symm
            · exact hqand.2.2 a (List.mem_append_right _ (by simpa [h] using hat)) a
                (List.mem_singleton_self _) rfl
        have ha_in_U2 : a ∈ U₂ := by
          simp only [U₂, fwdSet, mem_biUnion, mem_range, mem_image]
          exact ⟨mb + 1, hmb_lt, rb ++ [a], fwdPaths_append G hrb hadj.symm ha_not_rb, by simp⟩
        exact haU2 ha_in_U2
    -- `q ∉ U₂` and `q ≠ ζ`
    have hqU2 : q ∉ U₂ := by
      intro hq_mem
      simp only [U₂, fwdSet, mem_biUnion, mem_range, mem_image] at hq_mem
      obtain ⟨mq, hmq, rq, hrq, hq_last⟩ := hq_mem
      have hqq := fwdPaths_subtree G hchk hp'Inc hαv (by omega) (D' := T' - j - 1) (by omega)
        mq (by omega) rq (by rwa [← hz_eq, ← hv_eq])
      have hrq_ne : rq ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hrq).1
      have hrqt_ne : rq.tail ≠ [] := by
        have hl := ((mem_fwdPaths_iff G).1 hrq).2.2.2.1
        intro h; have := congrArg List.length h; simp [hl] at this
      have hqq_last : (αv.dropLast ++ rq.tail).getLastD p' = q := by
        rw [getLastD_append_tail hrqt_ne p' z, hq_last]
      rcases mem_insert.1 hq with hqp | hq_kid
      · -- `q = p`
        by_cases hj0 : j = 0
        · have hs_eq : s = t' := by omega
          have hp_eq : p = p' := by simp [p, p', hs_eq]
          have h1 : (αv.dropLast ++ rq.tail).getLastD p' = p' := hqq_last.trans (hqp.trans hp_eq)
          exact (hchk.2.2 (j + 1 + mq) (by omega) (by omega) _ hqq).2.1 (h1.symm ▸ hp'Inc)
        · have htake : αv.take (j + 1) ∈ SCLarge.fwdPaths G p' v' (j - 1) := by
            have e : j - 1 + 2 = j + 1 := by omega
            rw [← e]; exact fwdPaths_take G hαv (by omega)
          have ht_last : (αv.take (j + 1)).getLastD p' = p := by
            have hnet : αv.take (j + 1) ≠ [] := by
              intro h; have := congrArg List.length h; rw [List.length_take, hαv_len, List.length_nil] at this; omega
            rw [getLastD_eq_getElem hnet]
            have hlt : (αv.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
            rw [show p = prd a₀ u s from rfl, prd_eq_getElem (by omega) (by omega)]
            simp only [hlt, Nat.add_sub_cancel, List.getElem_take]
            rw [getElem_cons_of_pos p' _ (by omega)]
            simp only [List.getElem_take, List.getElem_drop]
            congr 1; omega
          have heq := hchk.2.1 (j + 1 + mq) (by omega) (j - 1) (by omega) _ hqq _ htake
            (by rw [hqq_last, hqp, ht_last])
          have h1 := ((mem_fwdPaths_iff G).1 hqq).2.2.2.1
          have h2 := ((mem_fwdPaths_iff G).1 htake).2.2.2.1
          rw [heq] at h1; omega
      · -- `q ∈ (kidsF G p z).erase v`
        obtain ⟨hq_ne_v, hq_kids⟩ := mem_erase.1 hq_kid
        obtain ⟨hq_ne_p, hq_nbr⟩ := mem_erase.1 hq_kids
        have hadj_zq : G.Adj z q := (SimpleGraph.mem_neighborFinset G z q).1 hq_nbr
        -- `αv.dropLast ∈ fwdPaths G p' v' j` ends at `z`
        have hαz : αv.dropLast ∈ SCLarge.fwdPaths G p' v' j := by
          have : αv.dropLast = αv.take (j + 2) := by rw [List.dropLast_eq_take, hαv_len]; congr 1
          rw [this]; exact fwdPaths_take G hαv (Nat.le_succ j)
        have hαz_last : αv.dropLast.getLastD p' = z := by
          have hne : αv.dropLast ≠ [] := by
            intro h; have := congrArg List.length h; simp [hαv_len] at this
          rw [getLastD_eq_getElem hne]
          have hdl : αv.dropLast.length = j + 2 := by simp [hαv_len]
          simp only [hdl, List.getElem_dropLast, hz_eq]
          congr 1
        rcases fwdSet_adj_classify G hbk'.2.2.2 hchk.2.1 (by omega) (by omega) hαz hqq
            (by rw [hαz_last, hqq_last]; exact hadj_zq) with heq | heq
        · -- `αv.dropLast ++ rq.tail = αv.dropLast ++ [q]`, so `rq.tail = [q]`, hence `v = q`
          rw [hqq_last] at heq
          have hteq : rq.tail = [q] := List.append_cancel_left heq
          have hrq1 := ((mem_fwdPaths_iff G).1 hrq).2.2.2.2
          cases h : rq with
          | nil => exact absurd h hrq_ne
          | cons u0 t =>
            rw [h] at hteq hrq1; simp at hteq; subst hteq; simp at hrq1
            exact hq_ne_v hrq1
        · -- `αv.dropLast = (αv.dropLast ++ rq.tail) ++ [z]`, impossible by length
          have hlen_eq := congrArg List.length heq
          simp only [List.length_append, List.length_singleton] at hlen_eq
          have h1 := ((mem_fwdPaths_iff G).1 hαz).2.2.2.1
          have h2 := ((mem_fwdPaths_iff G).1 hqq).2.2.2.1
          omega
    have hqζ : q ≠ ζ := by
      intro heq; subst q
      rcases mem_insert.1 hq with hζp | hq_kid
      · by_cases hs0 : s = 0
        · have hζa0 : ζ = a₀ := by simpa [p, hs0, prd] using hζp
          exact hζInc (hζa0 ▸ mem_insert_self _ _)
        · have hp_in_I' : p ∈ I' := by
            by_cases hj0 : j = 0
            · have hs_eq : s = t' := by omega
              have hp_eq : p = p' := by simp [p, p', hs_eq]
              have hp_inc := hp_eq ▸ hp'Inc
              rcases mem_insert.1 hp_inc with hp_a0 | hp_r
              · exfalso
                have ha0 := ((mem_rtPre_iff G).1 hu).2.2.2.2
                have hp_u : p ∈ u := by
                  rw [show p = prd a₀ u s from rfl, prd_eq_getElem (by omega) (by omega)]
                  exact List.getElem_mem (by omega)
                exact ha0 (hp_a0 ▸ hp_u)
              · exact mem_union_left _ hp_r
            · have htake : αv.take (j + 1) ∈ SCLarge.fwdPaths G p' v' (j - 1) := by
                have e : j - 1 + 2 = j + 1 := by omega
                rw [← e]; exact fwdPaths_take G hαv (by omega)
              have ht_last : (αv.take (j + 1)).getLastD p' = p := by
                have hnet : αv.take (j + 1) ≠ [] := by
                  intro h; have := congrArg List.length h; rw [List.length_take, hαv_len, List.length_nil] at this; omega
                rw [getLastD_eq_getElem hnet]
                have hlt : (αv.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
                rw [show p = prd a₀ u s from rfl, prd_eq_getElem (by omega) (by omega)]
                simp only [hlt, Nat.add_sub_cancel, List.getElem_take]
                rw [getElem_cons_of_pos p' _ (by omega)]
                simp only [List.getElem_take, List.getElem_drop]
                congr 1; omega
              apply mem_union_right
              simp only [fwdSet, mem_biUnion, mem_range, mem_image]
              exact ⟨j - 1, by omega, _, htake, ht_last⟩
          have hp_ne_z : p ≠ z := (adj_prd_vtx G hadj0 hu (by omega)).ne
          exact hζInc (hU1_sub_Inc (mem_sdiff.2 ⟨mem_erase.2 ⟨hζp.symm ▸ hp_ne_z, hζp.symm ▸ hp_in_I'⟩, hqU2⟩))
      · obtain ⟨_, hq_kids⟩ := mem_erase.1 hq_kid
        obtain ⟨_, hq_nbr⟩ := mem_erase.1 hq_kids
        have hadj_zq : G.Adj z ζ := (SimpleGraph.mem_neighborFinset G z ζ).1 hq_nbr
        have hz_in_Inc : z ∈ insert a₀ (retInt G R θ a₀ x u (k' + 1)) := by
          apply mem_insert_of_mem
          rw [retInt_succ]
          apply mem_union_right
          refine mem_sdiff.2 ⟨?_, ?_⟩
          · have hαz : αv.dropLast ∈ SCLarge.fwdPaths G p' v' j := by
              have : αv.dropLast = αv.take (j + 2) := by rw [List.dropLast_eq_take, hαv_len]; congr 1
              rw [this]; exact fwdPaths_take G hαv (Nat.le_succ j)
            have hαz_last : αv.dropLast.getLastD p' = z := by
              have hne : αv.dropLast ≠ [] := by
                intro h; have := congrArg List.length h; simp [hαv_len] at this
              rw [getLastD_eq_getElem hne]
              have hdl : αv.dropLast.length = j + 2 := by simp [hαv_len]
              simp only [hdl, List.getElem_dropLast, hz_eq]
              congr 1
            simp only [fwdSet, mem_biUnion, mem_range, mem_image]
            exact ⟨j, by omega, _, hαz, hαz_last⟩
          · intro hzD
            exact head_not_mem_fwdSet G z v (T' - j - 1) (hD_sub_U2 hzD)
        exact hζAdj z hz_in_Inc hadj_zq.symm
    exact pst_eq_of_sep G hlam hσ1 h12 hpart hsep
      (fun a ha => hζAdj a (hU1_sub_Inc ha)) hqU2 hqζ

/-- Claim 2.1 (Part A): for a live batch `k`, any `ζ ∈ bInt k` and earlier batch `k' < k`,
either `ζ ∈ bInt k'` or `ζ` avoids `Inc_{k'+1}` and its neighbourhood. -/
private lemma zeta_disj_of_bInt {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k k' : ℕ} (hk : k < nBat R θ) (hkk : k' < k)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {ζ : V} (hζ : ζ ∈ bInt G R θ a₀ x u k) :
    ζ ∈ bInt G R θ a₀ x u k' ∨
      (ζ ∉ insert a₀ (retInt G R θ a₀ x u (k' + 1)) ∧
       ∀ y ∈ insert a₀ (retInt G R θ a₀ x u (k' + 1)), ¬ G.Adj ζ y) := by
  by_cases hmem : ζ ∈ bInt G R θ a₀ x u k'
  · exact Or.inl hmem
  · right
    have hRet_sub : retInt G R θ a₀ x u (k' + 1) ⊆ bInt G R θ a₀ x u k' := by
      rw [retInt_succ, bInt]
      exact Finset.union_subset_union_right Finset.sdiff_subset
    have hζ_not_ret : ζ ∉ retInt G R θ a₀ x u (k' + 1) := fun h => hmem (hRet_sub h)
    -- `ζ` lies in `fwdSet m` for some `m` with `k' < m ≤ k`
    have hex : ∃ m, k' < m ∧ m ≤ k ∧
        ζ ∈ fwdSet G (prd a₀ u (batAt R θ m).start) (vtx x u (batAt R θ m).start)
          (batAt R θ m).dep := by
      rcases mem_union.1 hζ with hζR | hζF
      · simp only [retInt, mem_biUnion, mem_range, mem_sdiff] at hζR
        obtain ⟨m, hmk, hmF, hmD⟩ := hζR
        by_cases hle : m ≤ k'
        · exfalso
          apply hζ_not_ret
          simp only [retInt, mem_biUnion, mem_range, mem_sdiff]
          exact ⟨m, by omega, hmF, hmD⟩
        · exact ⟨m, by omega, by omega, hmF⟩
      · exact ⟨k, hkk, le_rfl, hζF⟩
    classical
    set m := Nat.find hex
    have hm_spec : k' < m ∧ m ≤ k ∧
        ζ ∈ fwdSet G (prd a₀ u (batAt R θ m).start) (vtx x u (batAt R θ m).start)
          (batAt R θ m).dep := Nat.find_spec hex
    obtain ⟨hm_gt, hm_le, hζm⟩ := hm_spec
    simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hζm
    obtain ⟨j, hj, q, hq, hql⟩ := hζm
    have hmlt : m < nBat R θ := by omega
    have hbm := batAt_bounds hR hθ hmlt
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      rw [fwdPaths_zero_eq G hq] at hql
      have hζ_eq : vtx x u (batAt R θ m).start = ζ := by simpa using hql
      -- `vtx x u (batAt m).start` lies in `fwdSet (m - 1)`!
      have hm1lt : m - 1 < nBat R θ := by omega
      have hbm1 := batAt_bounds hR hθ hm1lt
      have hsucc : (batAt R θ (m - 1)).start + (batAt R θ (m - 1)).len = (batAt R θ m).start := by
        have e : m - 1 + 1 = m := by omega
        have := batAt_start_succ R hR θ (k := m - 1) (by omega)
        rwa [e] at this
      have htm_le : (batAt R θ (m - 1)).start + (batAt R θ (m - 1)).len ≤ (batAt R θ k).start := by
        rw [hsucc]; exact batAt_start_le R hR θ hm_le hk
      have hsp := spine_mem_fwdPaths G hadj0 hu htm_le
      have hv_in_prev : ζ ∈
          fwdSet G (prd a₀ u (batAt R θ (m - 1)).start) (vtx x u (batAt R θ (m - 1)).start)
            (batAt R θ (m - 1)).dep := by
        rw [← hζ_eq]
        simp only [fwdSet, mem_biUnion, mem_range, mem_image]
        refine ⟨(batAt R θ (m - 1)).len, by omega, _, hsp, ?_⟩
        have hne : prd a₀ u (batAt R θ (m - 1)).start ::
            (u.drop (batAt R θ (m - 1)).start).take ((batAt R θ (m - 1)).len + 1) ≠ [] :=
          List.cons_ne_nil _ _
        rw [getLastD_eq_getElem hne]
        have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
        have hlt : ((u.drop (batAt R θ (m - 1)).start).take ((batAt R θ (m - 1)).len + 1)).length =
            (batAt R θ (m - 1)).len + 1 := by
          rw [List.length_take, List.length_drop, hulen]; omega
        rw [vtx_eq_getElem (by omega)]
        simp only [List.length_cons, hlt, Nat.add_sub_cancel, List.getElem_cons_succ,
          List.getElem_take, List.getElem_drop, hsucc]
      by_cases hprev : k' < m - 1
      · exact Nat.find_min hex (by omega : m - 1 < m) ⟨hprev, by omega, hv_in_prev⟩
      · have heq : m - 1 = k' := by omega
        rw [heq] at hv_in_prev
        exact hmem (mem_union_right _ hv_in_prev)
    have hchkm := (hlive m hm_le).2.2
    have hsub_inc : insert a₀ (retInt G R θ a₀ x u (k' + 1)) ⊆
        insert a₀ (retInt G R θ a₀ x u m) :=
      Finset.insert_subset_insert a₀ (retInt_mono G R θ a₀ x u (by omega))
    have hres := hchkm.2.2 j hj_pos (by omega) q hq
    rw [hql] at hres
    exact ⟨fun h => hres.2.1 (hsub_inc h), fun y hy => hres.2.2 y (hsub_inc hy)⟩

/-- Claim 2.1 (Part B): for the last ball `finInt`, any `ζ ∈ finInt` and batch `k' < nBat`,
either `ζ ∈ bInt k'` or `ζ` avoids `Inc_{k'+1}` and its neighbourhood. -/
private lemma zeta_disj_of_finInt {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k' : ℕ} (hk' : k' < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hok : okBef G d c0 W O R θ a₀ x u (nBat R θ))
    (hfin : chkFin G d c0 W O R θ a₀ x u)
    {ζ : V} (hζ : ζ ∈ finInt G R θ a₀ x u) :
    ζ ∈ bInt G R θ a₀ x u k' ∨
      (ζ ∉ insert a₀ (retInt G R θ a₀ x u (k' + 1)) ∧
       ∀ y ∈ insert a₀ (retInt G R θ a₀ x u (k' + 1)), ¬ G.Adj ζ y) := by
  by_cases hmem : ζ ∈ bInt G R θ a₀ x u k'
  · exact Or.inl hmem
  · right
    simp only [finInt, fwdSet, mem_biUnion, mem_range, mem_image] at hζ
    obtain ⟨j, hj, q, hq, hql⟩ := hζ
    by_cases hj0 : j = 0
    · subst hj0
      rw [fwdPaths_zero_eq G hq] at hql
      have hζ_eq : vtx x u (totLen θ) = ζ := by simpa using hql
      set m := nBat R θ - 1
      have hmlt : m < nBat R θ := by omega
      have hbm := batAt_bounds hR hθ hmlt
      have hlast_end : (batAt R θ m).start + (batAt R θ m).len = totLen θ :=
        batAt_last_end R hR θ (by omega)
      have hsp := spine_mem_fwdPaths G hadj0 hu (t₀ := (batAt R θ m).start)
        (len := (batAt R θ m).len) (le_of_eq hlast_end)
      have hsp_last : (prd a₀ u (batAt R θ m).start ::
          (u.drop (batAt R θ m).start).take ((batAt R θ m).len + 1)).getLastD
            (prd a₀ u (batAt R θ m).start) = ζ := by
        rw [← hζ_eq]
        have hne : prd a₀ u (batAt R θ m).start ::
            (u.drop (batAt R θ m).start).take ((batAt R θ m).len + 1) ≠ [] := List.cons_ne_nil _ _
        rw [getLastD_eq_getElem hne]
        have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
        have hlt : ((u.drop (batAt R θ m).start).take ((batAt R θ m).len + 1)).length =
            (batAt R θ m).len + 1 := by
          rw [List.length_take, List.length_drop, hulen]; omega
        rw [vtx_eq_getElem (by omega)]
        simp only [List.length_cons, hlt, Nat.add_sub_cancel, List.getElem_cons_succ,
          List.getElem_take, List.getElem_drop, hlast_end]
      by_cases hmk' : m = k'
      · exfalso
        apply hmem
        apply mem_union_right
        rw [← hmk']
        simp only [fwdSet, mem_biUnion, mem_range, mem_image]
        exact ⟨(batAt R θ m).len, by omega, _, hsp, hsp_last⟩
      · have hchkm := (hok m hmlt).2.2
        have hsub_inc : insert a₀ (retInt G R θ a₀ x u (k' + 1)) ⊆
            insert a₀ (retInt G R θ a₀ x u m) :=
          Finset.insert_subset_insert a₀ (retInt_mono G R θ a₀ x u (by omega))
        have hres := hchkm.2.2 (batAt R θ m).len hbm.1 (by omega) _ hsp
        rw [hsp_last] at hres
        exact ⟨fun h => hres.2.1 (hsub_inc h), fun y hy => hres.2.2 y (hsub_inc hy)⟩
    · have hsub_inc : insert a₀ (retInt G R θ a₀ x u (k' + 1)) ⊆
          insert a₀ (retInt G R θ a₀ x u (nBat R θ)) :=
        Finset.insert_subset_insert a₀ (retInt_mono G R θ a₀ x u (by omega))
      have hres := hfin.2.2.2.2 j (by omega) (by omega) q hq
      rw [hql] at hres
      exact ⟨fun h => hres.2.1 (hsub_inc h), fun y hy => hres.2.2 y (hsub_inc hy)⟩

private lemma multB_omit {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {ζ : V} (hζ : ζ ∈ bInt G R θ a₀ x u k) {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true)) :
    multB G d lam R θ a₀ x u k (Function.update σ ζ true) =
      multB G d lam R θ a₀ x u k (Function.update σ ζ false) := by
  have hstep : ∀ s < (batAt R θ k).start,
      stepF G d lam R θ a₀ x u s (Function.update σ ζ true) =
        stepF G d lam R θ a₀ x u s (Function.update σ ζ false) := by
    intro s hs
    obtain ⟨hk'lt, hs1, hs2⟩ := batOf_lt_of_lt_start R hR θ hk hs
    set k' := batOf R θ s
    have hdisj := zeta_disj_of_bInt G hR hθ hadj0 hk hk'lt hu hlive hζ
    exact stepF_omit_core G hR hθ hlam hadj0 hu (by omega)
      (batAt_end_le R hR θ hk'lt hk) (fun m hm => hlive m (by omega)) hs1 hs2 hσ1 hdisj
  unfold multB Jm blkW partP
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
  · refine Finset.prod_congr rfl fun h' hh' => ?_
    refine congrArg (fun a : ℝ => a - 1) ?_
    refine Finset.prod_congr rfl fun s hs => ?_
    have hh'lt : h' < (batAt R θ k).blk := mem_range.1 hh'
    have h1 := blkStart_mono θ (show h' + 1 ≤ (batAt R θ k).blk by omega)
    have h2 := batAt_blk_start_le R θ hk
    exact hstep s (by have := (mem_Ico.1 hs).2; omega)
  · refine Finset.prod_congr rfl fun s hs => hstep s (mem_Ico.1 hs).2

private lemma Jm_fin_omit {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hok : okBef G d c0 W O R θ a₀ x u (nBat R θ))
    (hfin : chkFin G d c0 W O R θ a₀ x u)
    {ζ : V} (hζ : ζ ∈ finInt G R θ a₀ x u) {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true)) :
    Jm G d lam R θ a₀ x u K (Function.update σ ζ true) =
      Jm G d lam R θ a₀ x u K (Function.update σ ζ false) := by
  unfold Jm blkW partP
  refine Finset.prod_congr rfl fun h' hh' => ?_
  refine congrArg (fun a : ℝ => a - 1) ?_
  refine Finset.prod_congr rfl fun s hs => ?_
  have hh'lt : h' < K := mem_range.1 hh'
  have hs_lt : s < totLen θ := by
    have h1 := (mem_Ico.1 hs).2
    have h2 := blkStart_mono θ (show h' + 1 ≤ K by omega)
    unfold totLen; omega
  obtain ⟨k', hk'lt, hs1, hs2⟩ := exists_bat_of_lt_totLen R hR θ hs_lt
  have hdisj := zeta_disj_of_finInt G hR hθ hadj0 hk'lt hu hok hfin hζ
  exact stepF_omit_core G hR hθ hlam hadj0 hu hk'lt (batAt_end_le_totLen R hR θ hk'lt)
    (fun m hm => hok m (by omega)) hs1 hs2 hσ1 hdisj

private lemma cEnd_omit {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u u' : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hu' : u' ∈ extSet G a₀ x u (batAt R θ k).len)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {ζ : V} (hζ : ζ ∈ bInt G R θ a₀ x u k) {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true)) :
    cEnd G d lam R θ a₀ x u u' k (Function.update σ ζ true) =
      cEnd G d lam R θ a₀ x u u' k (Function.update σ ζ false) := by
  unfold cEnd
  rw [multB_omit G hR hθ hlam hadj0 hk hu hlive hζ hσ1]
  refine congrArg (fun a : ℝ => -(((d : ℝ)⁻¹) ^ (batAt R θ k).len) *
    multB G d lam R θ a₀ x u k (Function.update σ ζ false) * a) ?_
  unfold partP
  refine Finset.prod_congr rfl fun s hs => ?_
  obtain ⟨hs1, hs2⟩ := mem_Ico.1 hs
  have hbo : batOf R θ s = k := batOf_eq_of_mem R hR θ hk hs1 hs2
  have hpre : u <+: u' := (mem_filter.1 hu').2
  have hulen : (batAt R θ k).start < u.length := by
    rw [((mem_rtPre_iff G).1 hu).2.2.2.1]; omega
  have hbInt_eq : bInt G R θ a₀ x u' k = bInt G R θ a₀ x u k :=
    bInt_of_prefix G R hR θ hk hpre hulen
  unfold stepF
  rw [hbo, hbInt_eq]
  exact congrArg Neg.neg (dAStep_congr_pst G (pst_eq_of_mem hζ σ) (fun _ _ => pst_eq_of_mem hζ σ))

private lemma zCoef_omit {lam : V → ℝ} {I : Finset V} {a₀ x : V} {u' : List V} {t l i : ℕ}
    {ζ : V} (hζ : ζ ∈ I) (σ : V → Bool) :
    zCoef G lam I a₀ x u' t l i (Function.update σ ζ true) =
      zCoef G lam I a₀ x u' t l i (Function.update σ ζ false) := by
  unfold zCoef
  by_cases hil : i = l
  · simp [hil]
  · simp only [hil, ↓reduceIte]
    rw [pst_eq_of_mem hζ σ]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun m _ => ?_)
    rw [pst_eq_of_mem hζ σ]

private lemma dW_omit {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u w : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {ζ : V} (hζ : ζ ∈ bInt G R θ a₀ x u k) {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true)) :
    dW G d lam R θ a₀ x u w k (Function.update σ ζ true) =
      dW G d lam R θ a₀ x u w k (Function.update σ ζ false) := by
  unfold dW
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [cEnd_omit G hR hθ hlam hadj0 hk hu (mem_filter.1 hu').1 hlive hζ hσ1,
    zCoef_omit G hζ σ]

private lemma dRoot_omit {d : ℕ} {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {ζ : V} (hζ : ζ ∈ bInt G R θ a₀ x u k) {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true)) :
    dRoot G d lam R θ a₀ x u k (Function.update σ ζ true) =
      dRoot G d lam R θ a₀ x u k (Function.update σ ζ false) := by
  unfold dRoot
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [cEnd_omit G hR hθ hlam hadj0 hk hu hu' hlive hζ hσ1, zCoef_omit G hζ σ]

end mult_omit

/-! ## Section 7: Omission of `fieldBat`, `fieldFin`, `rowCoefPar`, `rowCoef`, and `coef_omit_proof` -/

section main

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma fieldBat_omit {d : ℕ} (hB : HbBridgePosStmt d)
    {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo) (hR : 1 ≤ R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {ζ : V} (hζ : ζ ∈ bInt G R θ a₀ x u k) {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true)) :
    fieldBat G d sl P lam R θ a₀ x u k (Function.update σ ζ true) ζ =
      fieldBat G d sl P lam R θ a₀ x u k (Function.update σ ζ false) ζ := by
  have hlam : ∀ v, 0 ≤ lam v := fun v => by
    rcases hRow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hbk := batAt_bounds hR hθ hk
  set tk := (batAt R θ k).start
  set lk := (batAt R θ k).len
  set Tk := (batAt R θ k).dep
  set pk := prd a₀ u tk
  set vk := vtx x u tk
  have hadj_k : G.Adj pk vk := adj_prd_vtx G hRow.dart hu le_rfl
  have hvk_mem : vk ∈ bInt G R θ a₀ x u k := by
    apply mem_union_right
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨0, by omega, [pk, vk], fwdPaths_zero G hadj_k, rfl⟩
  have hTree_bInt_x : IsTree G (bInt G R θ a₀ x u k) x :=
    (retInt_bInt_isTree G hR hθ hRow.dart hk hu hlive k le_rfl).2
  have hTree_bInt_vk : TreeReg G d lamLo lam (bInt G R θ a₀ x u k) vk :=
    treeReg_of_isTree G hRow.lam_ok (isTree_reroot G hTree_bInt_x vk hvk_mem)
  -- Term 1: `hbField` omission on `bInt k` for start observable
  set wv1 : V → ℝ := fun y =>
    if y = pk then SCCutsPre.sRow (SCProb.hcMu G lam) pk vk / 2 else 0
  have hwv1_supp : ∀ y, wv1 y ≠ 0 → G.Adj vk y := by
    intro y hy
    by_cases heq : y = pk
    · subst heq; exact hadj_k.symm
    · simp [wv1, heq] at hy
  have hwv1_sum : |(1 / 2 : ℝ)| + ∑ y, |wv1 y| ≤ 1 := by
    have hs := sRow_bounds G hlam hadj_k
    have hsum : ∑ y, |wv1 y| = |SCCutsPre.sRow (SCProb.hcMu G lam) pk vk / 2| := by
      have : ∀ y, |wv1 y| = if y = pk then |SCCutsPre.sRow (SCProb.hcMu G lam) pk vk / 2| else 0 := by
        intro y; unfold wv1; split_ifs <;> simp
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (div_nonneg hs.1 (by norm_num))]
    linarith
  have hT1_hb := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam
    (bInt G R θ a₀ x u k) vk hTree_bInt_vk (1 / 2) wv1 hwv1_supp hwv1_sum).2.1 σ ζ hζ
  -- Term 3: `hbField` omission on `bInt k` for kept root spin
  have hT3_hb := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam
    (bInt G R θ a₀ x u k) vk hTree_bInt_vk 1 (fun _ => 0)
    (fun _ h => absurd rfl h) (by simp)).2.1 σ ζ hζ
  have hT2_sum :
      (∑ i ∈ Icc 1 (batAt R θ k).len, ∑ w ∈ extSet G a₀ x u i,
        dW G d lam R θ a₀ x u w k (Function.update σ ζ true) *
          (-(1 - SCCutsPre.occB (vtx x w ((batAt R θ k).start + i - 1)) (Function.update σ ζ true))) *
          hbField G d sl P lam
            (fwdSet G (vtx x w ((batAt R θ k).start + i - 1)) (vtx x w ((batAt R θ k).start + i))
              ((batAt R θ k).dep - i))
            (vtx x w ((batAt R θ k).start + i)) 1 (fun _ => 0) (Function.update σ ζ true) ζ) =
      (∑ i ∈ Icc 1 (batAt R θ k).len, ∑ w ∈ extSet G a₀ x u i,
        dW G d lam R θ a₀ x u w k (Function.update σ ζ false) *
          (-(1 - SCCutsPre.occB (vtx x w ((batAt R θ k).start + i - 1)) (Function.update σ ζ false))) *
          hbField G d sl P lam
            (fwdSet G (vtx x w ((batAt R θ k).start + i - 1)) (vtx x w ((batAt R θ k).start + i))
              ((batAt R θ k).dep - i))
            (vtx x w ((batAt R θ k).start + i)) 1 (fun _ => 0) (Function.update σ ζ false) ζ) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨hi1, hilk⟩ := mem_Icc.1 hi
    set pw := vtx x w (tk + i - 1)
    set vw := vtx x w (tk + i)
    set Sw := fwdSet G pw vw (Tk - i)
    by_cases hζS : ζ ∈ Sw
    · have hdw := dW_omit G hR hθ hlam hRow.dart hk hu hlive (w := w) hζ hσ1
      have hpw_ne : pw ≠ ζ := fun e => head_not_mem_fwdSet G pw vw (Tk - i) (e.symm ▸ hζS : pw ∈ Sw)
      have hocc : SCCutsPre.occB pw (Function.update σ ζ true) =
          SCCutsPre.occB pw (Function.update σ ζ false) := by
        unfold SCCutsPre.occB
        rw [Function.update_of_ne hpw_ne, Function.update_of_ne hpw_ne]
      obtain ⟨hw_rt, hw_pre⟩ := mem_filter.1 hw
      have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
      have hw_rt' : w ∈ rtPre G a₀ x (tk + i) := by
        simpa [hulen, tk] using hw_rt
      have hpk_w : prd a₀ w tk = pk := prd_of_prefix hw_pre (by omega)
      have hvk_w : vtx x w tk = vk := vtx_of_prefix hw_pre (by omega)
      have hαw : prd a₀ w tk :: (w.drop tk).take (i + 1) ∈ SCLarge.fwdPaths G pk vk i := by
        rw [← hpk_w, ← hvk_w]
        exact spine_mem_fwdPaths G hRow.dart hw_rt' le_rfl
      have hαw_len : (prd a₀ w tk :: (w.drop tk).take (i + 1)).length = i + 2 :=
        ((mem_fwdPaths_iff G).1 hαw).2.2.2.1
      have hwlen := ((mem_rtPre_iff G).1 hw_rt').2.2.2.1
      have hpw_eq : pw = (prd a₀ w tk :: (w.drop tk).take (i + 1))[i]'(by omega) := by
        rw [show pw = vtx x w (tk + i - 1) from rfl, vtx_eq_getElem (by omega)]
        rw [getElem_cons_of_pos (prd a₀ w tk) _ hi1]
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hvw_eq : vw = (prd a₀ w tk :: (w.drop tk).take (i + 1))[i + 1]'(by omega) := by
        rw [show vw = vtx x w (tk + i) from rfl, vtx_eq_getElem (by omega)]
        simp only [List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      have hchk := (hlive k le_rfl).2.2
      have hpk_inc : pk ∈ insert a₀ (retInt G R θ a₀ x u k) :=
        prd_mem_inc G hR hθ hRow.dart hu hk le_rfl
      have hinj_Sw := fwdPaths_subtree_inj G hchk hpk_inc hαw hi1 (D' := Tk - i) (by omega)
      rw [← hpw_eq, ← hvw_eq] at hinj_Sw
      have hadj_w : G.Adj pw vw := by
        have := adj_prd_vtx G hRow.dart hw_rt' (s := tk + i) le_rfl
        have hpr : prd a₀ w (tk + i) = pw := by
          rw [prd_eq_getElem (by omega) (by omega), show pw = vtx x w (tk + i - 1) from rfl,
            vtx_eq_getElem (by omega)]
        rwa [hpr] at this
      have hTree_Sw : TreeReg G d lamLo lam Sw vw :=
        treeReg_of_isTree G hRow.lam_ok (isTree_fwdSet G hadj_w (by omega) le_rfl hinj_Sw)
      have hSw_hb := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam
        Sw vw hTree_Sw 1 (fun _ => 0) (fun _ h => absurd rfl h) (by simp)).2.1 σ ζ hζS
      rw [hdw, hocc, hSw_hb]
    · rw [hbField_eq_zero_of_not_mem G sl P lam Sw vw 1 (fun _ => 0) _ hζS,
        hbField_eq_zero_of_not_mem G sl P lam Sw vw 1 (fun _ => 0) _ hζS]
      simp
  unfold fieldBat
  rw [multB_omit G hR hθ hlam hRow.dart hk hu hlive hζ hσ1, hT1_hb, hT2_sum,
    dRoot_omit G hR hθ hlam hRow.dart hk hu hlive hζ hσ1, hT3_hb]

private lemma fieldFin_omit {d : ℕ} (hB : HbBridgePosStmt d)
    {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo) (hR : 1 ≤ R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hok : okBef G d c0 W O R θ a₀ x u (nBat R θ))
    (hfin : chkFin G d c0 W O R θ a₀ x u)
    {ζ : V} {σ : V → Bool}
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ ζ true)) :
    fieldFin G d sl P lam R θ a₀ x u (Function.update σ ζ true) ζ =
      fieldFin G d sl P lam R θ a₀ x u (Function.update σ ζ false) ζ := by
  unfold fieldFin
  by_cases hζ : ζ ∈ finInt G R θ a₀ x u
  · have hlam : ∀ v, 0 ≤ lam v := fun v => by
      rcases hRow.lam_ok v with h | h
      · rw [h]
      · exact hlo.le.trans h.1
    have hJm := Jm_fin_omit G hR hθ hlam hRow.dart hu hok hfin hζ hσ1
    have hTree_fin : TreeReg G d lamLo lam (finInt G R θ a₀ x u) (vtx x u (totLen θ)) :=
      treeReg_of_isTree G hRow.lam_ok
        (isTree_fwdSet G (adj_prd_vtx G hRow.dart hu le_rfl) hR (by omega) hfin.2.2.2.1)
    have hhb := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam
      (finInt G R θ a₀ x u) (vtx x u (totLen θ)) hTree_fin 1 (fun _ => 0)
      (fun _ h => absurd rfl h) (by simp)).2.1 σ ζ hζ
    rw [hJm, hhb]
  · rw [hbField_eq_zero_of_not_mem G sl P lam _ _ 1 (fun _ => 0) _ hζ,
      hbField_eq_zero_of_not_mem G sl P lam _ _ 1 (fun _ => 0) _ hζ]
    simp

private lemma rowCoefPar_omit {d : ℕ} (hB : HbBridgePosStmt d)
    {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo) (hR : 1 ≤ R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (γ : List V) (σ : V → Bool)
    (hσ1 : 0 < SCProb.hcMu G lam (Function.update σ (γ.getLastD x) true)) :
    rowCoefPar G d sl P lam c0 W O R θ a₀ x γ (Function.update σ (γ.getLastD x) true) =
      rowCoefPar G d sl P lam c0 W O R θ a₀ x γ (Function.update σ (γ.getLastD x) false) := by
  unfold rowCoefPar
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun u hu => ?_
    refine congrArg (_ * ·) ?_
    split_ifs with hlive
    · unfold liftG
      split_ifs with hγ
      · have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pfrom.1 hγ.1).1
        have hζ : γ.getLastD x ∈ bInt G R θ a₀ x u k :=
          hγ.2 _ (getLastD_mem hne x)
        exact fieldBat_omit G hB hlo hR hdeg sl P hP hRow hθ (mem_range.1 hk) hu hlive hζ hσ1
      · rfl
    · rfl
  · refine Finset.sum_congr rfl fun u hu => ?_
    refine congrArg (_ * ·) ?_
    split_ifs with hok
    · unfold liftG
      split_ifs with hγ
      · exact fieldFin_omit G hB hlo hR hdeg sl P hP hRow hθ hu hok.1 hok.2 hσ1
      · rfl
    · rfl

/-- **[COEF-OMIT]**: every batches coefficient omits its tested spin at every feasible flip. -/
theorem coef_omit_proof {d : ℕ} (hd : 2 ≤ d) (hB : HbBridgePosStmt d) : CoefOmitStmt d := by
  intro b CH lamLo Cb c0 K R0 hlo V _ _ G _ hdeg sl P hP lam O W a₀ x hRow γ σ hσ1
  unfold rowCoef
  split_ifs with hR0
  · rfl
  · unfold avgPar
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun θ hθ => ?_)
    have hR1 : 1 ≤ Rsc G d c0 W x := Nat.one_le_two_pow
    exact rowCoefPar_omit G hB hlo hR1 hdeg sl P hP hRow hθ γ σ hσ1

end main

end CritFPTAS.SCBatches.N

