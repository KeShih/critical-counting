import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCBatchesStmtsHb
import CritFPTAS.snprobFinal

/-!
# SC-BATCHES node [DECOMP] `decomp`: proof (the frozen type `DecompStmt`)

Source: `proof/batches.md:62-75`, §5. Inputs: `[J5]` (`J5Stmt d`), `[HB-BRIDGE]` (`HbBridgePosStmt d`).
Proves the per-parameter telescoping decomposition over batches, block ends `(J6)`, and the last
forward ball, converting centered differences via `(H1)` and `(J11)` descendant unrolling.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Section 1: Parameter space nonemptiness, batch chain, and block arithmetic -/

private lemma lenSet_nonempty {c0 : ℝ} {R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 1 ≤ R) :
    (lenSet c0 R).Nonempty := by
  set a := ⌈5 * (R : ℝ) / c0⌉₊
  set b := ⌊10 * (R : ℝ) / c0⌋₊
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h5pos : 0 ≤ 5 * (R : ℝ) / c0 := by positivity
  have h5ge : (10 : ℝ) ≤ 5 * (R : ℝ) / c0 := by
    rw [le_div_iff₀ hc0]; nlinarith
  have ha_lt : (a : ℝ) < 5 * (R : ℝ) / c0 + 1 := Nat.ceil_lt_add_one h5pos
  have hb_gt : 10 * (R : ℝ) / c0 - 1 < (b : ℝ) := by
    have := Nat.lt_floor_add_one (10 * (R : ℝ) / c0)
    linarith
  have hab_real : (a : ℝ) + 1 < (b : ℝ) := by
    have hdiff : 10 * (R : ℝ) / c0 = 2 * (5 * (R : ℝ) / c0) := by ring
    linarith
  have hab : a + 1 ≤ b := by
    have : ((a + 1 : ℕ) : ℝ) < (b : ℝ) := by push_cast; linarith
    exact le_of_lt (Nat.cast_lt.1 this)
  by_cases he : Even a
  · refine ⟨a, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, he⟩⟩
  · have he1 : Even (a + 1) := by
      rcases Nat.even_or_odd a with h | ⟨m, hm⟩
      · exact absurd h he
      · exact ⟨m + 1, by omega⟩
    refine ⟨a + 1, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hab⟩, he1⟩⟩

private lemma lenSet_mem_pos {c0 : ℝ} {R ℓ : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 1 ≤ R)
    (hℓ : ℓ ∈ lenSet c0 R) : 1 ≤ ℓ := by
  have h1 : ⌈5 * (R : ℝ) / c0⌉₊ ≤ ℓ := (mem_Icc.1 (mem_filter.1 hℓ).1).1
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h5ge : (1 : ℝ) ≤ 5 * (R : ℝ) / c0 := by
    rw [le_div_iff₀ hc0]; nlinarith
  have hceil : 1 ≤ ⌈5 * (R : ℝ) / c0⌉₊ := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := Nat.ceil_eq_zero.1 h0; linarith
  omega

private lemma parSet_nonempty {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 1 ≤ R) :
    (parSet c0 K R).Nonempty := by
  obtain ⟨ℓ₀, hℓ₀⟩ := lenSet_nonempty hc0 hc0h hR
  have hdep : 2 * R ∈ depSet R := mem_Icc.2 ⟨le_rfl, by omega⟩
  refine ⟨(fun _ => ℓ₀, fun _ _ => 2 * R), ?_⟩
  simp only [parSet, mem_product, Fintype.mem_piFinset]
  exact ⟨fun _ => hℓ₀, fun _ _ => hdep⟩

private lemma nbIn_pos_of_mem_parSet {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    1 ≤ nbIn R (θ.1 h) := by
  simp only [parSet, mem_product, Fintype.mem_piFinset] at hθ
  have hℓ : 1 ≤ θ.1 h := lenSet_mem_pos hc0 hc0h hR (hθ.1 h)
  unfold nbIn
  exact Nat.div_pos (by omega) (by omega)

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

private lemma batChain_last_end {a b : ℕ} {L : List Bat} (h : BatChain a b L)
    (dB : Bat) (hpos : 0 < L.length) :
    (L.getD (L.length - 1) dB).start + (L.getD (L.length - 1) dB).len = b := by
  induction L generalizing a with
  | nil => simp at hpos
  | cons B rest ih =>
    obtain ⟨hs, _, hr⟩ := h
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero]
      have : a + B.len = b := hr
      omega
    | cons B' rest' =>
      have hpos' : 0 < (B' :: rest').length := Nat.succ_pos _
      have hrec := ih hr hpos'
      simpa using hrec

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

private lemma blkStart_mono {K NB : ℕ} (θ : RPar K NB) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    blkStart θ m₁ ≤ blkStart θ m₂ := by
  unfold blkStart
  exact Finset.sum_le_sum fun h' _ => by split_ifs <;> omega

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
      have : 1 ≤ nbIn R rem := by unfold nbIn; exact Nat.div_pos (by omega) (by omega)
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
      have hmin : min R (θ.1 h - b0 * R) = rem := by rw [← hrem]; exact min_eq_right hle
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
          blkStart θ h + (b0 + 1) * R := by rw [hmin]; ring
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
        rw [List.take_succ_eq_append_getElem (by simpa using hmK)]; simp
      rw [htake_eq, List.flatMap_append, List.flatMap_singleton]
      refine batChain_append (ih (by omega)) ?_
      have hb := batChain_range_aux R hR θ ⟨m, hmK⟩ (nbIn R (θ.1 ⟨m, hmK⟩)) 0 (θ.1 ⟨m, hmK⟩)
        (by simp) rfl
      rw [blkStart_succ θ ⟨m, hmK⟩]
      simpa using hb
  have hK := htake K le_rfl
  rwa [List.take_of_length_le (by simp), ← totLen] at hK

private lemma batAt_nBat {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    batAt R θ (nBat R θ) = ⟨K, totLen θ, 0, R, true⟩ := by
  unfold batAt nBat
  exact List.getD_eq_default _ _ le_rfl

private lemma batAt_start_zero {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) :
    (batAt R θ 0).start = 0 := by
  by_cases hpos : 0 < nBat R θ
  · exact batChain_get_start_zero (batChain_batches R hR θ) _ hpos
  · have h0 : nBat R θ = 0 := by omega
    have hnil : batches R θ = [] := List.eq_nil_of_length_eq_zero h0
    have hbc := batChain_batches R hR θ
    rw [hnil] at hbc
    have htot : totLen θ = 0 := hbc.symm
    have hbat : batAt R θ 0 = batAt R θ (nBat R θ) := by rw [h0]
    rw [hbat, batAt_nBat, htot]

private lemma batAt_start_add_len {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start := by
  by_cases hk1 : k + 1 < nBat R θ
  · exact batChain_get_start_succ (batChain_batches R hR θ) _ hk1
  · have hkeq : k = nBat R θ - 1 := by omega
    have hk1eq : k + 1 = nBat R θ := by omega
    have hpos : 0 < (batches R θ).length := by change 0 < nBat R θ; omega
    rw [hk1eq, batAt_nBat, hkeq]
    exact batChain_last_end (batChain_batches R hR θ) _ hpos

private lemma batAt_start_le {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ nBat R θ) :
    (batAt R θ k₁).start ≤ (batAt R θ k₂).start := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hstep := batAt_start_add_len R hR θ (k := m) (by omega)
      omega

private lemma batAt_end_le {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ ≤ nBat R θ) :
    (batAt R θ k₁).start + (batAt R θ k₁).len ≤ (batAt R θ k₂).start := by
  have h1 := batAt_start_add_len R hR θ (k := k₁) (by omega)
  have h2 := batAt_start_le R hR θ (by omega : k₁ + 1 ≤ k₂) hk₂
  omega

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

private lemma batOf_eq_of_mem {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k s : ℕ} (hk : k < nBat R θ)
    (hs1 : (batAt R θ k).start ≤ s) (hs2 : s < (batAt R θ k).start + (batAt R θ k).len) :
    batOf R θ s = k := by
  unfold batOf
  rw [batChain_filter_len (batChain_batches R hR θ) _ hk hs1 hs2]
  omega

/-- Every step `s < (batAt R θ k).start` (`k ≤ nBat R θ`) lies in a unique earlier batch `k' < k`. -/
private lemma exists_bat_of_lt_start {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k s : ℕ} (hk : k ≤ nBat R θ) (hs : s < (batAt R θ k).start) :
    ∃ k' < k, (batAt R θ k').start ≤ s ∧ s < (batAt R θ k').start + (batAt R θ k').len := by
  induction k with
  | zero =>
    rw [batAt_start_zero R hR θ] at hs; omega
  | succ m ih =>
    have hstep := batAt_start_add_len R hR θ (k := m) (by omega)
    by_cases hsm : s < (batAt R θ m).start
    · obtain ⟨k', hk', h1, h2⟩ := ih (by omega) hsm
      exact ⟨k', by omega, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, by omega, by omega⟩

private lemma batOf_lt_of_lt_start {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {k s : ℕ} (hk : k ≤ nBat R θ) (hs : s < (batAt R θ k).start) :
    batOf R θ s < k ∧ (batAt R θ (batOf R θ s)).start ≤ s := by
  obtain ⟨k', hk', h1, h2⟩ := exists_bat_of_lt_start R hR θ hk hs
  have hbo : batOf R θ s = k' := batOf_eq_of_mem R hR θ (by omega) h1 h2
  rw [hbo]
  exact ⟨hk', h1⟩

/-- Cumulative number of batches strictly before block `m`. -/
private def batBefore {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (m : ℕ) : ℕ :=
  ∑ h' : Fin K, if (h' : ℕ) < m then nbIn R (θ.1 h') else 0

private lemma batBefore_zero {K NB : ℕ} (R : ℕ) (θ : RPar K NB) : batBefore R θ 0 = 0 := by
  simp [batBefore]

private lemma batBefore_succ {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (h : Fin K) :
    batBefore R θ (h.1 + 1) = batBefore R θ h.1 + nbIn R (θ.1 h) := by
  unfold batBefore
  have e : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then nbIn R (θ.1 h') else 0) =
        (if h'.1 < h.1 then nbIn R (θ.1 h') else 0) + (if h' = h then nbIn R (θ.1 h') else 0) := by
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
  calc ∑ h' : Fin K, (if h'.1 < h.1 + 1 then nbIn R (θ.1 h') else 0)
      = ∑ h' : Fin K, ((if h'.1 < h.1 then nbIn R (θ.1 h') else 0) +
          (if h' = h then nbIn R (θ.1 h') else 0)) := Finset.sum_congr rfl fun h' _ => e h'
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private lemma batBefore_mono {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    batBefore R θ m₁ ≤ batBefore R θ m₂ := by
  unfold batBefore
  exact Finset.sum_le_sum fun h' _ => by split_ifs <;> omega

private lemma batches_take_spec {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    ∀ m ≤ K,
      let L := ((List.finRange K).take m).flatMap (fun h =>
        (List.range (nbIn R (θ.1 h))).map (fun b =>
          (⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
            decide (b + 1 = nbIn R (θ.1 h))⟩ : Bat)))
      L.length = batBefore R θ m ∧
        ∀ (h : Fin K), h.1 < m → ∀ b < nbIn R (θ.1 h),
          L.getD (batBefore R θ h.1 + b) ⟨K, totLen θ, 0, R, true⟩ =
            ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
              decide (b + 1 = nbIn R (θ.1 h))⟩ := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨by simp [batBefore_zero], fun h hh => by omega⟩
  | succ m ih =>
    have hmK : m < K := by omega
    obtain ⟨hlen, hget⟩ := ih (by omega)
    have htake_eq : (List.finRange K).take (m + 1) =
        (List.finRange K).take m ++ [⟨m, hmK⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hmK)]; simp
    set f : Fin K → List Bat := fun h => (List.range (nbIn R (θ.1 h))).map (fun b =>
      ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩)
    set L₁ := ((List.finRange K).take m).flatMap f
    set L₂ := f ⟨m, hmK⟩
    have hL_eq : ((List.finRange K).take (m + 1)).flatMap f = L₁ ++ L₂ := by
      rw [htake_eq, List.flatMap_append, List.flatMap_singleton]
    have hL2_len : L₂.length = nbIn R (θ.1 ⟨m, hmK⟩) := by simp [L₂, f]
    rw [hL_eq]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, hlen, hL2_len, ← batBefore_succ R θ ⟨m, hmK⟩]
    · intro h hh b hb
      by_cases hlt : h.1 < m
      · have hidx : batBefore R θ h.1 + b < L₁.length := by
          rw [hlen]
          have h1 := batBefore_succ R θ h
          have h2 := batBefore_mono R θ (by omega : h.1 + 1 ≤ m)
          omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hidx, ← List.getD_eq_getElem _ _ hidx]
        exact hget h hlt b hb
      · have hheq : h = ⟨m, hmK⟩ := Fin.ext (by dsimp; omega)
        subst hheq
        have hidx : L₁.length + b < (L₁ ++ L₂).length := by
          rw [List.length_append, hL2_len]; omega
        rw [← hlen, List.getD_eq_getElem _ _ hidx,
          List.getElem_append_right (by omega : L₁.length ≤ L₁.length + b)]
        simp [L₂, f]

private lemma batBefore_K {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    batBefore R θ K = nBat R θ := by
  have h := (batches_take_spec R θ K le_rfl).1
  rw [List.take_of_length_le (by simp)] at h
  exact h.symm

private lemma batAt_eq_of_block {K NB : ℕ} (R : ℕ) (θ : RPar K NB)
    (h : Fin K) {b : ℕ} (hb : b < nbIn R (θ.1 h)) :
    batAt R θ (batBefore R θ h.1 + b) =
      ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩ := by
  have hspec := (batches_take_spec R θ K le_rfl).2 h h.2 b hb
  rw [List.take_of_length_le (by simp)] at hspec
  exact hspec

private lemma exists_block_of_lt_nBat {K NB : ℕ} (R : ℕ) (θ : RPar K NB)
    {k : ℕ} (hk : k < nBat R θ) :
    ∃ (h : Fin K) (b : ℕ), b < nbIn R (θ.1 h) ∧ k = batBefore R θ h.1 + b := by
  have haux : ∀ m ≤ K, k < batBefore R θ m →
      ∃ (h : Fin K) (b : ℕ), h.1 < m ∧ b < nbIn R (θ.1 h) ∧ k = batBefore R θ h.1 + b := by
    intro m hm
    induction m with
    | zero => intro h; rw [batBefore_zero] at h; omega
    | succ m ih =>
      intro hlt
      by_cases h1 : k < batBefore R θ m
      · obtain ⟨h, b, hhm, hb, hkEq⟩ := ih (by omega) h1
        exact ⟨h, b, by omega, hb, hkEq⟩
      · have hmK : m < K := by omega
        have hsucc := batBefore_succ R θ ⟨m, hmK⟩
        dsimp only at hsucc
        exact ⟨⟨m, hmK⟩, k - batBefore R θ m, Nat.lt_succ_self m, by omega, by dsimp; omega⟩
  obtain ⟨h, b, _, hb, hkEq⟩ := haux K le_rfl (by rwa [batBefore_K])
  exact ⟨h, b, hb, hkEq⟩

private lemma batAt_blk_lt {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).blk < K := by
  obtain ⟨h, b, hb, rfl⟩ := exists_block_of_lt_nBat R θ hk
  rw [batAt_eq_of_block R θ h hb]; exact h.2

private lemma batAt_blkStart_le {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    blkStart θ (batAt R θ k).blk ≤ (batAt R θ k).start := by
  obtain ⟨h, b, hb, rfl⟩ := exists_block_of_lt_nBat R θ hk
  rw [batAt_eq_of_block R θ h hb]; dsimp; omega

private lemma batAt_succ_blk_of_not_last {K NB : ℕ} (R : ℕ) (θ : RPar K NB)
    {k : ℕ} (hk : k < nBat R θ) (hnot : (batAt R θ k).lastInBlk = false) :
    (batAt R θ (k + 1)).blk = (batAt R θ k).blk := by
  obtain ⟨h, b, hb, rfl⟩ := exists_block_of_lt_nBat R θ hk
  rw [batAt_eq_of_block R θ h hb] at hnot ⊢
  simp only [decide_eq_false_iff_not] at hnot
  have hb1 : b + 1 < nbIn R (θ.1 h) := by omega
  rw [show batBefore R θ h.1 + b + 1 = batBefore R θ h.1 + (b + 1) by omega,
    batAt_eq_of_block R θ h hb1]

private lemma batAt_succ_of_last {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) (hlast : (batAt R θ k).lastInBlk = true) :
    (batAt R θ (k + 1)).blk = (batAt R θ k).blk + 1 ∧
    (batAt R θ (k + 1)).start = blkStart θ ((batAt R θ k).blk + 1) ∧
    (∀ k' < nBat R θ, (batAt R θ k').blk ≤ (batAt R θ k).blk ↔ k' < k + 1) := by
  obtain ⟨h, b, hb, rfl⟩ := exists_block_of_lt_nBat R θ hk
  rw [batAt_eq_of_block R θ h hb] at hlast ⊢
  simp only [decide_eq_true_eq] at hlast
  have hk1 : batBefore R θ h.1 + b + 1 = batBefore R θ (h.1 + 1) := by
    rw [batBefore_succ R θ h]; omega
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · by_cases hh1 : h.1 + 1 < K
    · have hnb := nbIn_pos_of_mem_parSet hc0 hc0h hR hθ ⟨h.1 + 1, hh1⟩
      rw [hk1, show batBefore R θ (h.1 + 1) = batBefore R θ (h.1 + 1) + 0 by omega,
        batAt_eq_of_block R θ ⟨h.1 + 1, hh1⟩ hnb]
    · have hKeq : h.1 + 1 = K := by omega
      rw [hk1, hKeq, batBefore_K, batAt_nBat]
  · by_cases hh1 : h.1 + 1 < K
    · have hnb := nbIn_pos_of_mem_parSet hc0 hc0h hR hθ ⟨h.1 + 1, hh1⟩
      rw [hk1, show batBefore R θ (h.1 + 1) = batBefore R θ (h.1 + 1) + 0 by omega,
        batAt_eq_of_block R θ ⟨h.1 + 1, hh1⟩ hnb]
      simp
    · have hKeq : h.1 + 1 = K := by omega
      rw [hk1, hKeq, batBefore_K, batAt_nBat, totLen]
  · intro k' hk'
    obtain ⟨h', b', hb', rfl⟩ := exists_block_of_lt_nBat R θ hk'
    rw [batAt_eq_of_block R θ h' hb']
    dsimp only
    rw [hk1]
    constructor
    · intro hle
      have h1 := batBefore_succ R θ h'
      have h2 := batBefore_mono R θ (by omega : h'.1 + 1 ≤ h.1 + 1)
      omega
    · intro hlt
      by_contra hgt
      have h1 := batBefore_mono R θ (by omega : h.1 + 1 ≤ h'.1)
      omega

private lemma lastInBlk_sum_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (F : ℕ → ℝ) :
    ∑ k ∈ range (nBat R θ), (if (batAt R θ k).lastInBlk = true then F (batAt R θ k).blk else 0) =
      ∑ h ∈ range K, F h := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun k => (batAt R θ k).blk)
    (fun h => batBefore R θ (h + 1) - 1)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_range.2 (batAt_blk_lt R θ (mem_range.1 (mem_filter.1 hk).1))
  · intro h hh
    have hhK : h < K := mem_range.1 hh
    have hnb := nbIn_pos_of_mem_parSet hc0 hc0h hR hθ ⟨h, hhK⟩
    have hsucc := batBefore_succ R θ ⟨h, hhK⟩
    dsimp only at hsucc
    have hmono := batBefore_mono R θ (by omega : h + 1 ≤ K)
    rw [batBefore_K] at hmono
    have hidx : batBefore R θ (h + 1) - 1 = batBefore R θ h + (nbIn R (θ.1 ⟨h, hhK⟩) - 1) := by omega
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [hidx, batAt_eq_of_block R θ ⟨h, hhK⟩ (by omega)]
    simp [Nat.sub_add_cancel hnb]
  · intro k hk
    rw [mem_filter, mem_range] at hk
    obtain ⟨h, b, hb, rfl⟩ := exists_block_of_lt_nBat R θ hk.1
    have hlast := hk.2
    rw [batAt_eq_of_block R θ h hb] at hlast ⊢
    simp only [decide_eq_true_eq] at hlast
    have hsucc := batBefore_succ R θ h
    dsimp only; omega
  · intro h hh
    have hhK : h < K := mem_range.1 hh
    have hnb := nbIn_pos_of_mem_parSet hc0 hc0h hR hθ ⟨h, hhK⟩
    have hsucc := batBefore_succ R θ ⟨h, hhK⟩
    dsimp only at hsucc
    have hidx : batBefore R θ (h + 1) - 1 = batBefore R θ h + (nbIn R (θ.1 ⟨h, hhK⟩) - 1) := by omega
    rw [hidx, batAt_eq_of_block R θ ⟨h, hhK⟩ (by omega)]
  · intro _ _; rfl

/-! ## Section 2: Prefix-determinedness and multiplier algebra -/

section prefix_det

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private lemma mem_rtPre_iff {a₀ x : V} {t : ℕ} {u : List V} :
    u ∈ rtPre G a₀ x t ↔
      u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = t + 1 ∧ a₀ ∉ u := by
  unfold rtPre; rw [mem_filter, Walks.mem_pfrom]; tauto

private lemma mem_extSet_iff {a₀ x : V} {u u' : List V} {j : ℕ} :
    u' ∈ extSet G a₀ x u j ↔ u' ∈ rtPre G a₀ x (u.length - 1 + j) ∧ u <+: u' := by
  unfold extSet; rw [mem_filter]

private lemma rtPre_zero {a₀ x : V} (hadj : G.Adj a₀ x) : rtPre G a₀ x 0 = {[x]} := by
  ext u
  rw [mem_rtPre_iff, mem_singleton]
  constructor
  · rintro ⟨hh, _, _, hlen, _⟩
    rcases u with _ | ⟨a, rest⟩
    · simp at hh
    · simp at hh hlen; subst hh; simp [hlen]
  · rintro rfl
    exact ⟨rfl, List.nodup_singleton x, List.isChain_singleton x, rfl, by simp [hadj.ne]⟩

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

private lemma vtx_eq_getElem {x : V} {u : List V} {s : ℕ} (hs : s < u.length) :
    vtx x u s = u[s]'hs := by
  unfold vtx; exact List.getD_eq_getElem u x hs

private lemma prd_eq_getElem {a₀ : V} {u : List V} {s : ℕ} (hs0 : 0 < s) (hs : s ≤ u.length) :
    prd a₀ u s = u[s - 1]'(by omega) := by
  unfold prd
  simp only [show s ≠ 0 by omega, ↓reduceIte]
  exact List.getD_eq_getElem u a₀ (by omega)

private lemma prd_eq_vtx_sub_one {a₀ x : V} {u : List V} {s : ℕ}
    (hs0 : 0 < s) (hs : s ≤ u.length) : prd a₀ u s = vtx x u (s - 1) := by
  rw [prd_eq_getElem hs0 hs, vtx_eq_getElem (by omega)]

private lemma retInt_of_prefix {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {k : ℕ} (hk : k ≤ nBat R θ)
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
  rw [retInt_of_prefix G R hR θ (le_of_lt hk) hpre hulen,
    prd_of_prefix hpre (by omega), vtx_of_prefix hpre hulen]

private lemma chkAt_of_prefix {K NB : ℕ} (c0 : ℝ) (W : V → ℝ) (O : Finset V)
    (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) {a₀ x : V} {u u' : List V} {k : ℕ}
    (hk : k < nBat R θ) (hpre : u <+: u') (hulen : (batAt R θ k).start < u.length) :
    chkAt G d c0 W O R θ a₀ x u' k ↔ chkAt G d c0 W O R θ a₀ x u k := by
  obtain ⟨tail, rfl⟩ := hpre
  have htake : (u ++ tail).take ((batAt R θ k).start + 1) = u.take ((batAt R θ k).start + 1) :=
    List.take_append_of_le_length (by omega)
  have hpre' : u <+: u ++ tail := List.prefix_append u tail
  unfold chkAt chkPre
  rw [htake, prd_of_prefix hpre' (by omega), vtx_of_prefix hpre' hulen,
    retInt_of_prefix G R hR θ (le_of_lt hk) hpre' hulen]

private lemma liveAt_iff_okBef_succ {K NB : ℕ} (c0 : ℝ) (W : V → ℝ) (O : Finset V)
    (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB) {a₀ x : V} {u u' : List V} {k : ℕ}
    (hk : k < nBat R θ) (hpre : u <+: u') (hulen : (batAt R θ k).start < u.length) :
    liveAt G d c0 W O R θ a₀ x u k ↔ okBef G d c0 W O R θ a₀ x u' (k + 1) := by
  unfold liveAt okBef
  constructor
  · intro h k' hk'
    have hk'le : k' ≤ k := Nat.lt_succ_iff.1 hk'
    have hs : (batAt R θ k').start ≤ (batAt R θ k).start :=
      batAt_start_le R hR θ hk'le (le_of_lt hk)
    exact (chkAt_of_prefix G d c0 W O R hR θ (by omega) hpre (by omega)).2 (h k' hk'le)
  · intro h k' hk'
    have hs : (batAt R θ k').start ≤ (batAt R θ k).start :=
      batAt_start_le R hR θ hk' (le_of_lt hk)
    exact (chkAt_of_prefix G d c0 W O R hR θ (by omega) hpre (by omega)).1 (h k' (by omega))

private lemma stepF_of_prefix {K NB : ℕ} (lam : V → ℝ) (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {t s : ℕ}
    (ht : t ≤ totLen θ) (hs : s < t) (hpre : u <+: u') (hulen : t < u.length) (σ : V → Bool) :
    stepF G d lam R θ a₀ x u' s σ = stepF G d lam R θ a₀ x u s σ := by
  have hlt_end : s < (batAt R θ (nBat R θ)).start := by rw [batAt_nBat]; exact lt_of_lt_of_le hs ht
  obtain ⟨hk', hstart⟩ := batOf_lt_of_lt_start R hR θ le_rfl hlt_end
  unfold stepF
  rw [bInt_of_prefix G R hR θ hk' hpre (by omega),
    prd_of_prefix hpre (by omega),
    vtx_of_prefix hpre (by omega),
    vtx_of_prefix hpre (by omega)]

private lemma partP_of_prefix {K NB : ℕ} (lam : V → ℝ) (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {t t₀ t₁ : ℕ}
    (ht : t ≤ totLen θ) (ht₁ : t₁ ≤ t) (hpre : u <+: u') (hulen : t < u.length) (σ : V → Bool) :
    partP G d lam R θ a₀ x u' t₀ t₁ σ = partP G d lam R θ a₀ x u t₀ t₁ σ := by
  unfold partP
  refine Finset.prod_congr rfl fun s hs => ?_
  have := (mem_Ico.1 hs).2
  exact stepF_of_prefix G d lam R hR θ ht (by omega) hpre hulen σ

private lemma Jm_of_prefix {K NB : ℕ} (lam : V → ℝ) (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {t h : ℕ}
    (ht : t ≤ totLen θ) (hh : blkStart θ h ≤ t) (hpre : u <+: u') (hulen : t < u.length)
    (σ : V → Bool) :
    Jm G d lam R θ a₀ x u' h σ = Jm G d lam R θ a₀ x u h σ := by
  unfold Jm blkW
  refine Finset.prod_congr rfl fun h' hh' => ?_
  have hle : blkStart θ (h' + 1) ≤ t :=
    (blkStart_mono θ (Nat.succ_le_of_lt (mem_range.1 hh'))).trans hh
  rw [partP_of_prefix G d lam R hR θ ht hle hpre hulen σ]

private lemma prod_Ico_mul_prod_Ico {M : Type*} [CommMonoid M] (f : ℕ → M) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ s ∈ Ico a b, f s) * (∏ s ∈ Ico b c, f s) = ∏ s ∈ Ico a c, f s := by
  rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

private lemma multB_zero {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (lam : V → ℝ) (a₀ x : V) (u : List V) (σ : V → Bool) :
    multB G d lam R θ a₀ x u 0 σ = 1 := by
  unfold multB
  cases K with
  | zero =>
    have hnb0 : nBat R θ = 0 := by simp [nBat, batches]
    have htot0 : totLen θ = 0 := by simp [totLen, blkStart]
    have hbat : batAt R θ 0 = ⟨0, totLen θ, 0, R, true⟩ := by
      have h := batAt_nBat R θ; rwa [hnb0] at h
    rw [hbat]
    simp [Jm, partP, blkStart_zero, htot0]
  | succ K' =>
    have hnb := nbIn_pos_of_mem_parSet hc0 hc0h hR hθ ⟨0, Nat.succ_pos K'⟩
    have hbat := batAt_eq_of_block R θ ⟨0, Nat.succ_pos K'⟩ (by omega : 0 < nbIn R (θ.1 ⟨0, Nat.succ_pos K'⟩))
    have hbat0 : batAt R θ 0 =
        ⟨0, blkStart θ 0 + 0 * R, min R (θ.1 ⟨0, Nat.succ_pos K'⟩ - 0 * R),
          depAt θ R ⟨0, Nat.succ_pos K'⟩ 0, decide (0 + 1 = nbIn R (θ.1 ⟨0, Nat.succ_pos K'⟩))⟩ := by
      simpa [batBefore_zero] using hbat
    rw [hbat0]
    simp [Jm, partP, blkStart_zero]

private lemma multB_nBat {K NB : ℕ} (lam : V → ℝ) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (u : List V) (σ : V → Bool) :
    multB G d lam R θ a₀ x u (nBat R θ) σ = Jm G d lam R θ a₀ x u K σ := by
  unfold multB
  rw [batAt_nBat]
  simp [partP, totLen]

private lemma multB_of_prefix {K NB : ℕ} (lam : V → ℝ) (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u u' : List V} {k : ℕ} (hk : k < nBat R θ)
    (hpre : u <+: u') (hulen : (batAt R θ k).start < u.length) (σ : V → Bool) :
    multB G d lam R θ a₀ x u' k σ = multB G d lam R θ a₀ x u k σ := by
  have ht : (batAt R θ k).start ≤ totLen θ := by
    have := batAt_start_le R hR θ (le_of_lt hk) le_rfl
    rwa [batAt_nBat] at this
  have hblk : blkStart θ (batAt R θ k).blk ≤ (batAt R θ k).start := batAt_blkStart_le R θ hk
  unfold multB
  rw [Jm_of_prefix G d lam R hR θ ht hblk hpre hulen σ,
    partP_of_prefix G d lam R hR θ ht le_rfl hpre hulen σ]

private lemma multB_step_not_last {K NB : ℕ} (lam : V → ℝ) (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    {a₀ x : V} {u' : List V} {k : ℕ} (hk : k < nBat R θ)
    (hnot : (batAt R θ k).lastInBlk = false) (σ : V → Bool) :
    multB G d lam R θ a₀ x u' k σ *
        partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len) σ =
      multB G d lam R θ a₀ x u' (k + 1) σ := by
  unfold multB
  rw [batAt_succ_blk_of_not_last R θ hk hnot, ← batAt_start_add_len R hR θ hk, mul_assoc]
  congr 1
  exact prod_Ico_mul_prod_Ico (fun s => stepF G d lam R θ a₀ x u' s σ)
    (batAt_blkStart_le R θ hk) (Nat.le_add_right _ _)

private lemma multB_step_last {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (lam : V → ℝ) {a₀ x : V} {u' : List V}
    {k : ℕ} (hk : k < nBat R θ) (hlast : (batAt R θ k).lastInBlk = true) (σ : V → Bool) :
    multB G d lam R θ a₀ x u' k σ *
        partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len) σ =
      multB G d lam R θ a₀ x u' (k + 1) σ + Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ := by
  obtain ⟨hblk1, hst1, _⟩ := batAt_succ_of_last hc0 hc0h hR hθ hk hlast
  have hend : (batAt R θ k).start + (batAt R θ k).len = blkStart θ ((batAt R θ k).blk + 1) := by
    rw [batAt_start_add_len R hR θ hk, hst1]
  have hprod : partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk) (batAt R θ k).start σ *
      partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len) σ =
      blkW G d lam R θ a₀ x u' (batAt R θ k).blk σ := by
    rw [hend]
    exact prod_Ico_mul_prod_Ico (fun s => stepF G d lam R θ a₀ x u' s σ)
      (batAt_blkStart_le R θ hk) (by omega)
  have hmult1 : multB G d lam R θ a₀ x u' (k + 1) σ =
      Jm G d lam R θ a₀ x u' ((batAt R θ k).blk + 1) σ := by
    unfold multB
    rw [hblk1, hst1]
    simp [partP]
  have hJm_succ : Jm G d lam R θ a₀ x u' ((batAt R θ k).blk + 1) σ =
      Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
        (blkW G d lam R θ a₀ x u' (batAt R θ k).blk σ - 1) := by
    unfold Jm
    rw [Finset.prod_range_succ]
  rw [hmult1, hJm_succ]
  unfold multB
  rw [mul_assoc, hprod]
  ring

private lemma liveAt_iff_okBef_and_chkAt {K NB : ℕ} (c0 : ℝ) (W : V → ℝ) (O : Finset V)
    (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (k : ℕ) :
    liveAt G d c0 W O R θ a₀ x u k ↔
      okBef G d c0 W O R θ a₀ x u k ∧ chkAt G d c0 W O R θ a₀ x u k := by
  unfold liveAt okBef
  constructor
  · intro h; exact ⟨fun k' hk' => h k' (le_of_lt hk'), h k le_rfl⟩
  · rintro ⟨h1, h2⟩ k' hk'
    rcases eq_or_lt_of_le hk' with rfl | hlt
    · exact h2
    · exact h1 k' hlt

private lemma okBef_succ_iff_liveBlk_of_last {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (W : V → ℝ) (O : Finset V)
    (a₀ x : V) (u' : List V) {k : ℕ} (hk : k < nBat R θ)
    (hlast : (batAt R θ k).lastInBlk = true) :
    okBef G d c0 W O R θ a₀ x u' (k + 1) ↔
      liveBlk G d c0 W O R θ a₀ x u' (batAt R θ k).blk := by
  have hiff := (batAt_succ_of_last hc0 hc0h hR hθ hk hlast).2.2
  unfold okBef liveBlk
  constructor
  · intro h k' hk' hle
    exact h k' ((hiff k' hk').1 hle)
  · intro h k' hk'
    exact h k' (by omega) ((hiff k' (by omega)).2 hk')

private lemma isChain_take_aux {R : V → V → Prop} :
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
      exact ⟨h.1, isChain_take_aux (m + 1) h.2⟩

private lemma rtPre_take_mem {a₀ x : V} {t l : ℕ} {u' : List V}
    (hu' : u' ∈ rtPre G a₀ x (t + l)) :
    u'.take (t + 1) ∈ rtPre G a₀ x t ∧ u' ∈ extSet G a₀ x (u'.take (t + 1)) l := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := (mem_rtPre_iff G).1 hu'
  have htake_len : (u'.take (t + 1)).length = t + 1 := by rw [List.length_take, hlen]; omega
  have htake_mem : u'.take (t + 1) ∈ rtPre G a₀ x t := by
    rw [mem_rtPre_iff]
    refine ⟨?_, hnd.sublist (List.take_sublist _ _), isChain_take_aux (t + 1) hch, htake_len,
      fun h => ha0 (List.mem_of_mem_take h)⟩
    cases u' with
    | nil => simp at hh
    | cons a rest => simpa using hh
  refine ⟨htake_mem, ?_⟩
  rw [mem_extSet_iff]
  exact ⟨by simpa [htake_len] using hu', List.take_prefix _ _⟩

private lemma eq_take_of_prefix_length {u u' : List V} {n : ℕ}
    (hpre : u <+: u') (hlen : u.length = n) : u = u'.take n := by
  obtain ⟨tail, rfl⟩ := hpre
  rw [← hlen, List.take_left]

private lemma sum_rtPre_extSet {a₀ x : V} (t l : ℕ) (F : List V → List V → ℝ) :
    ∑ u ∈ rtPre G a₀ x t, ∑ u' ∈ extSet G a₀ x u l, F u u' =
      ∑ u' ∈ rtPre G a₀ x (t + l), F (u'.take (t + 1)) u' := by
  have hbiU : (rtPre G a₀ x t).biUnion (fun u => extSet G a₀ x u l) = rtPre G a₀ x (t + l) := by
    ext u'
    simp only [mem_biUnion]
    constructor
    · rintro ⟨u, hu, hu'⟩
      have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
      have hrt := ((mem_extSet_iff G).1 hu').1
      simpa [hulen] using hrt
    · intro hu'
      obtain ⟨h1, h2⟩ := rtPre_take_mem G hu'
      exact ⟨u'.take (t + 1), h1, h2⟩
  have hdisj : Set.PairwiseDisjoint (rtPre G a₀ x t : Set (List V))
      (fun u => extSet G a₀ x u l) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u' h1 h2
    have hl1 := ((mem_rtPre_iff G).1 hu₁).2.2.2.1
    have hl2 := ((mem_rtPre_iff G).1 hu₂).2.2.2.1
    have e1 := eq_take_of_prefix_length ((mem_extSet_iff G).1 h1).2 hl1
    have e2 := eq_take_of_prefix_length ((mem_extSet_iff G).1 h2).2 hl2
    exact hne (e1.trans e2.symm)
  calc ∑ u ∈ rtPre G a₀ x t, ∑ u' ∈ extSet G a₀ x u l, F u u'
      = ∑ u ∈ rtPre G a₀ x t, ∑ u' ∈ extSet G a₀ x u l, F (u'.take (t + 1)) u' := by
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun u' hu' => ?_
        have hl := ((mem_rtPre_iff G).1 hu).2.2.2.1
        rw [eq_take_of_prefix_length ((mem_extSet_iff G).1 hu').2 hl]
    _ = ∑ u' ∈ (rtPre G a₀ x t).biUnion (fun u => extSet G a₀ x u l), F (u'.take (t + 1)) u' :=
        (Finset.sum_biUnion hdisj).symm
    _ = _ := by rw [hbiU]

private lemma extSet_prefix_filter_eq_singleton {a₀ x : V} {t l i : ℕ} {u u' : List V}
    (hu : u ∈ rtPre G a₀ x t) (hil : i ≤ l) (hu' : u' ∈ extSet G a₀ x u l) :
    (extSet G a₀ x u i).filter (fun w => w <+: u') = {u'.take (t + i + 1)} := by
  have hulen : u.length = t + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  obtain ⟨hu'_rt, hpre_u⟩ := (mem_extSet_iff G).1 hu'
  have hu'_rt' : u' ∈ rtPre G a₀ x (t + l) := by simpa [hulen] using hu'_rt
  have hu'_rt_split : u' ∈ rtPre G a₀ x ((t + i) + (l - i)) := by
    rwa [show t + i + (l - i) = t + l by omega]
  have htake_rt : u'.take (t + i + 1) ∈ rtPre G a₀ x (t + i) :=
    (rtPre_take_mem G hu'_rt_split).1
  have hu_pre_take : u <+: u'.take (t + i + 1) := by
    obtain ⟨tail, rfl⟩ := hpre_u
    refine ⟨tail.take i, ?_⟩
    rw [List.take_append, List.take_of_length_le (by omega : u.length ≤ t + i + 1)]
    congr 2; omega
  ext w
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hw, hwpre⟩
    have hwlen : w.length = t + i + 1 := by
      have := ((mem_rtPre_iff G).1 ((mem_extSet_iff G).1 hw).1).2.2.2.1
      omega
    exact eq_take_of_prefix_length hwpre hwlen
  · rintro rfl
    exact ⟨(mem_extSet_iff G).2 ⟨by simpa [hulen] using htake_rt, hu_pre_take⟩,
      List.take_prefix _ _⟩

private lemma sum_extSet_prefix_swap {a₀ x : V} {t l i : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) (hil : i ≤ l) (g : List V → ℝ) (h : List V → ℝ) :
    ∑ w ∈ extSet G a₀ x u i,
      (∑ u' ∈ (extSet G a₀ x u l).filter (fun u' => w <+: u'), g u') * h w =
    ∑ u' ∈ extSet G a₀ x u l, g u' * h (u'.take (t + i + 1)) := by
  calc ∑ w ∈ extSet G a₀ x u i,
        (∑ u' ∈ (extSet G a₀ x u l).filter (fun u' => w <+: u'), g u') * h w
      = ∑ w ∈ extSet G a₀ x u i, ∑ u' ∈ extSet G a₀ x u l,
          if w <+: u' then g u' * h w else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ = ∑ u' ∈ extSet G a₀ x u l, ∑ w ∈ extSet G a₀ x u i,
          if w <+: u' then g u' * h w else 0 := Finset.sum_comm
    _ = ∑ u' ∈ extSet G a₀ x u l,
          ∑ w ∈ (extSet G a₀ x u i).filter (fun w => w <+: u'), g u' * h w :=
        Finset.sum_congr rfl fun u' _ => (Finset.sum_filter _ _).symm
    _ = ∑ u' ∈ extSet G a₀ x u l, g u' * h (u'.take (t + i + 1)) := by
        refine Finset.sum_congr rfl fun u' hu' => ?_
        rw [extSet_prefix_filter_eq_singleton G hu hil hu', Finset.sum_singleton]

end prefix_det

/-! ## Section 3: Tree geometry, rerooting, and batch/last-ball trees -/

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

private lemma isChain_drop_aux {R : V → V → Prop} :
    ∀ {l : List V} (n : ℕ), l.IsChain R → (l.drop n).IsChain R
  | [], _, _ => by simp
  | l, 0, h => by simpa using h
  | _ :: rest, n + 1, h => isChain_drop_aux n h.tail

private lemma isChain_adj_getElem {l : List V} (h : l.IsChain G.Adj) {i : ℕ}
    (hi : i + 1 < l.length) : G.Adj l[i] l[i + 1] :=
  List.isChain_iff_getElem.1 h i hi

private lemma getLastD_eq_getElem {l : List V} (hne : l ≠ []) (dv : V) :
    l.getLastD dv = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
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
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), isChain_take_aux (i + 2) hch,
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

private lemma fwdPaths_no_back_edge {p v z : V} {j i Dmax : ℕ} {q : List V}
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂)
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hjD : j ≤ Dmax)
    (hadj : G.Adj (q.getLastD p) z)
    (hi1 : 1 ≤ i) (hij : i < j)
    (hz : z = q[i]'(by have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; omega)) : False := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  have hγ1 : q.take (i + 2) ∈ SCLarge.fwdPaths G p v i := fwdPaths_take G hq (le_of_lt hij)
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
    refine ⟨isChain_take_aux (i + 1) hch,
      List.isChain_reverse.2 ((isChain_drop_aux (i + 1) hch).imp fun _ _ h => h.symm),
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
    · have htake2 : (a :: b :: rest).take (i + 1) = a :: b :: rest.take (i - 1) := by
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
    rw [hB, List.head?_drop, List.getElem?_eq_getElem (by omega)]
  have heq := hinj i (by omega) j hjD _ hγ1 _ hγ2 (by rw [hlast1, hlast2])
  have hlen_eq := congrArg List.length heq
  simp [hAlen, hBlen, hlen] at hlen_eq
  omega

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

private def IsTree (I : Finset V) (r : V) : Prop :=
  r ∈ I ∧
  (∀ y ∈ I, ∃ γ ∈ ipath G I r, γ.getLastD r = y) ∧
  (∀ γ ∈ ipath G I r, ∀ γ' ∈ ipath G I r, γ.getLastD r = γ'.getLastD r → γ = γ')

private lemma mem_ipath_iff {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔ γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj ∧ ∀ y ∈ γ, y ∈ I := by
  unfold ipath
  rw [mem_filter, Walks.mem_pfrom]
  tauto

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

/-- Rerooting a tree across a single edge. -/
private lemma isTree_reroot_adj {I : Finset V} {r₁ r₂ : V}
    (hT : IsTree G I r₁) (hr₂ : r₂ ∈ I) (hadj : G.Adj r₁ r₂) : IsTree G I r₂ := by
  have h12 : [r₁, r₂] ∈ ipath G I r₁ :=
    (mem_ipath_iff G).2 ⟨rfl, List.nodup_cons.2 ⟨by simp [hadj.ne], List.nodup_singleton _⟩,
      List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩, by simp [hT.1, hr₂]⟩
  have hclass : ∀ γ ∈ ipath G I r₂,
      (r₁ ∉ γ ∧ r₁ :: γ ∈ ipath G I r₁ ∧ (r₁ :: γ).getLastD r₁ = γ.getLastD r₂) ∨
      (∃ γ₁, γ = r₂ :: γ₁ ∧ γ₁ ∈ ipath G I r₁ ∧ r₂ ∉ γ₁ ∧ γ₁.getLastD r₁ = γ.getLastD r₂) := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    have hne : γ ≠ [] := Walks.ne_nil_of_head hh
    by_cases hmem : r₁ ∈ γ
    · right
      obtain ⟨A, z, B, hγeq, hz, hAnot⟩ := list_first_mem ({r₁} : Finset V) ⟨r₁, hmem, mem_singleton_self r₁⟩
      have hzr1 : z = r₁ := mem_singleton.1 hz
      subst z
      have hAne : A ≠ [] := by
        intro h0; subst h0; simp at hγeq; rw [hγeq] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact hadj.ne hh
      set γ₀ := A ++ [r₁] with hγ0
      have hγ0_pre : γ₀ <+: γ := ⟨B, by rw [hγeq, hγ0, List.append_assoc]; rfl⟩
      have hγ0_nd : γ₀.Nodup := hnd.sublist hγ0_pre.sublist
      have hγ0_ch : γ₀.IsChain G.Adj := by
        have h1 := List.isChain_append.1 (hγeq ▸ hch)
        refine List.isChain_append.2 ⟨h1.1, List.isChain_singleton _, fun a ha b hb => ?_⟩
        simp at hb; subst hb
        exact h1.2.2 a ha r₁ (by simp)
      have hγ0_head : γ₀.head? = some r₂ := by
        rw [hγeq, List.head?_append_of_ne_nil _ hAne] at hh
        rw [hγ0, List.head?_append_of_ne_nil _ hAne]
        exact hh
      have hγ0_rev : γ₀.reverse ∈ ipath G I r₁ := by
        rw [mem_ipath_iff]
        refine ⟨by rw [List.head?_reverse, hγ0, List.getLast?_concat],
          List.nodup_reverse.2 hγ0_nd,
          List.isChain_reverse.2 (hγ0_ch.imp fun _ _ h => h.symm),
          fun w hw => hsub w (hγ0_pre.subset (List.mem_reverse.1 hw))⟩
      have hγ0_rev_last : γ₀.reverse.getLastD r₁ = r₂ := by
        rw [Walks.getLastD_eq_iff (by simp [hγ0]), List.getLast?_reverse, hγ0_head]
      have heq := hT.2.2 γ₀.reverse hγ0_rev [r₁, r₂] h12 (by rw [hγ0_rev_last]; rfl)
      have hγ0_eq : γ₀ = [r₂, r₁] := by
        have := congrArg List.reverse heq
        simpa using this
      have hA_eq : A = [r₂] := by
        have := congrArg List.dropLast hγ0_eq
        simpa [hγ0] using this
      rw [hA_eq, List.singleton_append] at hγeq
      refine ⟨r₁ :: B, hγeq, ?_, ?_, ?_⟩
      · rw [hγeq] at hnd hch hsub
        exact (mem_ipath_iff G).2 ⟨rfl, hnd.of_cons, hch.tail,
          fun w hw => hsub w (List.mem_cons_of_mem _ hw)⟩
      · rw [hγeq] at hnd
        exact (List.nodup_cons.1 hnd).1
      · rw [hγeq, Walks.getLastD_eq_iff (List.cons_ne_nil r₁ B),
          ← List.getLast?_cons_of_ne_nil (x := r₂) (List.cons_ne_nil r₁ B),
          ← Walks.getLastD_eq_iff (List.cons_ne_nil r₂ _)]
    · left
      refine ⟨hmem, (mem_ipath_iff G).2 ⟨rfl, List.nodup_cons.2 ⟨hmem, hnd⟩, ?_, ?_⟩, ?_⟩
      · cases γ with
        | nil => exact absurd rfl hne
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hT.1
        · exact hsub w hw'
      · rw [Walks.getLastD_eq_iff (List.cons_ne_nil r₁ γ), List.getLast?_cons_of_ne_nil hne,
          ← Walks.getLastD_eq_iff hne]
  refine ⟨hr₂, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, hplast⟩ := hT.2.1 y hy
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hp
    have hne : p ≠ [] := Walks.ne_nil_of_head hh
    by_cases hmem : r₂ ∈ p
    · obtain ⟨A, z, B, hpeq, hz, _⟩ := list_first_mem ({r₂} : Finset V) ⟨r₂, hmem, mem_singleton_self r₂⟩
      have hzr2 : z = r₂ := mem_singleton.1 hz; subst z
      have hAne : A ≠ [] := by
        intro h0; subst h0; simp at hpeq; rw [hpeq] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact hadj.ne hh.symm
      set p₀ := A ++ [r₂] with hp0
      have hp0_pre : p₀ <+: p := ⟨B, by rw [hpeq, hp0, List.append_assoc]; rfl⟩
      have hp0_mem : p₀ ∈ ipath G I r₁ := by
        rw [mem_ipath_iff]
        refine ⟨?_, hnd.sublist hp0_pre.sublist, ?_, fun w hw => hsub w (hp0_pre.subset hw)⟩
        · rw [hpeq, List.head?_append_of_ne_nil _ hAne] at hh
          rw [hp0, List.head?_append_of_ne_nil _ hAne]
          exact hh
        · have h1 := List.isChain_append.1 (hpeq ▸ hch)
          refine List.isChain_append.2 ⟨h1.1, List.isChain_singleton _, fun a ha b hb => ?_⟩
          simp at hb; subst hb; exact h1.2.2 a ha r₂ (by simp)
      have hp0_eq : p₀ = [r₁, r₂] := hT.2.2 p₀ hp0_mem [r₁, r₂] h12 (by simp [hp0])
      have hA_eq : A = [r₁] := by
        have := congrArg List.dropLast hp0_eq
        simpa [hp0] using this
      rw [hA_eq, List.singleton_append] at hpeq
      refine ⟨r₂ :: B, ?_, ?_⟩
      · rw [hpeq] at hnd hch hsub
        exact (mem_ipath_iff G).2 ⟨rfl, hnd.of_cons, hch.tail,
          fun w hw => hsub w (List.mem_cons_of_mem _ hw)⟩
      · rw [← hplast, hpeq, Walks.getLastD_eq_iff (List.cons_ne_nil r₂ B),
          ← List.getLast?_cons_of_ne_nil (x := r₁) (List.cons_ne_nil r₂ B),
          ← Walks.getLastD_eq_iff (List.cons_ne_nil r₁ _)]
    · refine ⟨r₂ :: p, (mem_ipath_iff G).2 ⟨rfl, List.nodup_cons.2 ⟨hmem, hnd⟩, ?_, ?_⟩, ?_⟩
      · cases p with
        | nil => exact absurd rfl hne
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          exact List.isChain_cons_cons.2 ⟨hadj.symm, hch⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hr₂
        · exact hsub w hw'
      · rw [← hplast, Walks.getLastD_eq_iff (List.cons_ne_nil r₂ p), List.getLast?_cons_of_ne_nil hne,
          ← Walks.getLastD_eq_iff hne]
  · intro γ hγ γ' hγ' hlast
    rcases hclass γ hγ with ⟨_, h1, hl1⟩ | ⟨γ₁, rfl, h1, hnr2, hl1⟩ <;>
    rcases hclass γ' hγ' with ⟨_, h2, hl2⟩ | ⟨γ₁', rfl, h2, hnr2', hl2⟩
    · exact List.cons.inj (hT.2.2 (r₁ :: γ) h1 (r₁ :: γ') h2 (by rw [hl1, hl2, hlast])) |>.2
    · exfalso
      have heq := hT.2.2 (r₁ :: γ) h1 γ₁' h2 (by rw [hl1, hl2, hlast])
      have hr2_in : r₂ ∈ r₁ :: γ := List.mem_cons_of_mem _ (List.mem_of_mem_head? ((mem_ipath_iff G).1 hγ).1)
      exact hnr2' (heq ▸ hr2_in)
    · exfalso
      have heq := hT.2.2 γ₁ h1 (r₁ :: γ') h2 (by rw [hl1, hl2, hlast])
      have hr2_in : r₂ ∈ r₁ :: γ' := List.mem_cons_of_mem _ (List.mem_of_mem_head? ((mem_ipath_iff G).1 hγ').1)
      exact hnr2 (heq.symm ▸ hr2_in)
    · rw [hT.2.2 γ₁ h1 γ₁' h2 (by rw [hl1, hl2, hlast])]

/-- Rerooting a tree at any vertex in `I`. -/
private lemma isTree_reroot {I : Finset V} {r₁ r₂ : V}
    (hT : IsTree G I r₁) (hr₂ : r₂ ∈ I) : IsTree G I r₂ := by
  obtain ⟨p, hp, hplast⟩ := hT.2.1 r₂ hr₂
  obtain ⟨hh, _, hch, hsub⟩ := (mem_ipath_iff G).1 hp
  have haux : ∀ (l : List V) (a : V), l.head? = some a → l.IsChain G.Adj →
      (∀ w ∈ l, w ∈ I) → IsTree G I a → IsTree G I (l.getLastD a) := by
    intro l
    induction l with
    | nil => intro a hh; simp at hh
    | cons a rest ih =>
      intro a' hh hch' hsub' hTa
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases rest with
      | nil => simpa using hTa
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hch'
        have hbI : b ∈ I := hsub' b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hTb := isTree_reroot_adj G hTa hbI hch'.1
        have hlast_eq : (a :: b :: rest').getLastD a = (b :: rest').getLastD b := by
          rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _),
            List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
            ← Walks.getLastD_eq_iff (List.cons_ne_nil _ _)]
        rw [hlast_eq]
        exact ih b rfl hch'.2 (fun w hw => hsub' w (List.mem_cons_of_mem _ hw)) hTb
  rw [← hplast]
  exact haux p r₁ hh hch hsub hT

end tree_geom

section batch_tree

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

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
  have hseg_ch : seg.IsChain G.Adj := isChain_take_aux (len + 1) (isChain_drop_aux t₀ hch)
  rw [mem_fwdPaths_iff]
  refine ⟨rfl, List.nodup_cons.2 ⟨hp_not_seg, hseg_nd⟩, ?_, by simp [hseglen],
    by rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]; exact hseg_head⟩
  rcases seg with _ | ⟨b, rest⟩
  · simp at hseglen
  · simp only [List.head?_cons, Option.some.injEq] at hseg_head
    rw [List.isChain_cons_cons]
    exact ⟨hseg_head ▸ prd_adj_vtx_of_rtPre G hadj0 hu (by omega), hseg_ch⟩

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
      have : r₀ = r.take (j + 2) := by rw [hr0_def, List.dropLast_eq_take, hlen]; rfl
      rw [this]; exact fwdPaths_take G hr (Nat.le_succ j)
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
        have : β[l' + 0]'(by omega) = p_end := by simp only [Nat.add_zero, hpend]; congr 1
        rw [this]; exact List.mem_of_mem_head? ((mem_fwdPaths_iff G).1 hr0_mem).1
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
        isChain_drop_aux l' hch, hr_len, hr_idx1⟩
    have hr_last : r.getLastD p_end = q.getLastD p' := by
      have hne_r : r ≠ [] := Walks.ne_nil_of_head hr_head
      have hne_q : q ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq).1
      rw [getLastD_eq_getElem hne_r, getLastD_eq_getElem hne_q]
      trans r[m - l' + 1]'(by omega)
      · congr 1; omega
      · simp only [hr_def, List.getElem_drop]; congr 1; omega
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨m - l', by omega, r, hr_mem, hr_last⟩

/-- The retained-tree invariant at batch index `k' ≤ nBat R θ`. -/
private def RetInv {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (k' : ℕ) : Prop :=
  0 < k' →
    IsTree G (retInt G R θ a₀ x u k') x ∧
    (∀ s < (batAt R θ k').start, vtx x u s ∈ retInt G R θ a₀ x u k') ∧
    vtx x u (batAt R θ k').start ∉ retInt G R θ a₀ x u k' ∧
    (∀ y ∈ retInt G R θ a₀ x u k',
      G.Adj (vtx x u (batAt R θ k').start) y → y = prd a₀ u (batAt R θ k').start)

/-- Gluing `retInt m` with batch `m`'s forward tree yields `IsTree (bInt m) x`. -/
private lemma isTree_bInt_of_retInv {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {t m : ℕ} (hm : m < nBat R θ) (htm : (batAt R θ m).start ≤ t)
    {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hret : RetInv G R θ a₀ x u m)
    (hchk : chkAt G d c0 W O R θ a₀ x u m) :
    IsTree G (bInt G R θ a₀ x u m) x := by
  have hbm := batAt_bounds hR hθ hm
  have hulen : u.length = t + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  have hadj_m : G.Adj (prd a₀ u (batAt R θ m).start) (vtx x u (batAt R θ m).start) :=
    prd_adj_vtx_of_rtPre G hadj0 hu htm
  have hFm_tree := isTree_fwdSet G hadj_m (by omega) hbm.2.2.2 hchk.2.2.2.1
  cases m with
  | zero =>
    have hs0 : (batAt R θ 0).start = 0 := batAt_start_zero R hR θ
    have hv0 : vtx x u 0 = x := by
      have hh := ((mem_rtPre_iff G).1 hu).1
      cases u with
      | nil => simp at hh
      | cons a rest => simp at hh; subst hh; simp [vtx]
    have hret0 : retInt G R θ a₀ x u 0 = ∅ := by simp [retInt]
    have hb0 : bInt G R θ a₀ x u 0 =
        fwdSet G (prd a₀ u (batAt R θ 0).start) (vtx x u (batAt R θ 0).start) (batAt R θ 0).dep := by
      simp [bInt, hret0]
    rw [hb0]
    have hxv : vtx x u (batAt R θ 0).start = x := by rw [hs0, hv0]
    exact (congrArg (IsTree G _) hxv).mp hFm_tree.1
  | succ m' =>
    have hIHm := hret (Nat.succ_pos m')
    set tm := (batAt R θ (m' + 1)).start
    set pm := prd a₀ u tm
    set vm := vtx x u tm
    set Fm := fwdSet G pm vm (batAt R θ (m' + 1)).dep
    set Retm := retInt G R θ a₀ x u (m' + 1)
    have hdisj : Disjoint Retm Fm := by
      rw [Finset.disjoint_left]
      intro y hyR hyF
      simp only [Fm, fwdSet, mem_biUnion, mem_range, mem_image] at hyF
      obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
      cases j with
      | zero =>
        obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
        have hy_eq : y = vm := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
        exact hIHm.2.2.1 (hy_eq ▸ hyR)
      | succ j' =>
        have hnot := (hchk.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
        rw [hqlast] at hnot
        exact hnot (mem_insert_of_mem hyR)
    have hpos_tm : 0 < tm := by
      have h1 := batAt_end_le R hR θ (by omega : 0 < m' + 1) (le_of_lt hm)
      have h2 := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
      omega
    have hpm_ret : pm ∈ Retm := by
      have heq : pm = vtx x u (tm - 1) := prd_eq_vtx_sub_one hpos_tm (by omega)
      exact heq ▸ hIHm.2.1 (tm - 1) (by omega)
    have hbridge : ∀ y₁ ∈ Retm, ∀ y₂ ∈ Fm, G.Adj y₁ y₂ → y₁ = pm ∧ y₂ = vm := by
      intro y₁ hy₁ y₂ hy₂ hadj12
      simp only [Fm, fwdSet, mem_biUnion, mem_range, mem_image] at hy₂
      obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
      cases j with
      | zero =>
        obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
        have hy2eq : y₂ = vm := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp at hlen
          · simp at hh h1 hlen; subst hh; subst h1; simpa [hlen] using hqlast.symm
        exact ⟨hIHm.2.2.2 y₁ hy₁ (hy2eq ▸ hadj12.symm), hy2eq⟩
      | succ j' =>
        exfalso
        have hno := (hchk.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁ (mem_insert_of_mem hy₁)
        exact hno (hqlast.symm ▸ hadj12.symm)
    exact (isTree_glue G hIHm.1 hFm_tree.1 hdisj hpm_ret hadj_m hbridge).1

/-- Retained-tree induction along `okBef` up to any `k ≤ nBat R θ` (including `k = nBat R θ`). -/
private lemma okBef_retInv_ind {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {t k : ℕ} (hk : k ≤ nBat R θ) (ht : (batAt R θ k).start ≤ t)
    {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hok : okBef G d c0 W O R θ a₀ x u k) :
    ∀ k' ≤ k, RetInv G R θ a₀ x u k' := by
  intro k' hk'
  induction k' with
  | zero => intro h0; exact absurd h0 (Nat.lt_irrefl 0)
  | succ m ih =>
    have hIHm := ih (by omega)
    have hmlt : m < nBat R θ := by omega
    have hbm := batAt_bounds hR hθ hmlt
    have hulen : u.length = t + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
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
    have hsucc_start : tm + lm = (batAt R θ (m + 1)).start := batAt_start_add_len R hR θ hmlt
    have htm_le : tm + lm ≤ t := by
      have := batAt_start_le R hR θ hk' hk
      omega
    have hchkm_all := hok m (by omega)
    have hchkm := hchkm_all.2.2
    have hBm : IsTree G (bInt G R θ a₀ x u m) x :=
      isTree_bInt_of_retInv G d hR hθ hadj0 hmlt (by omega) hu hIHm hchkm_all
    have hpm_inc : pm ∈ insert a₀ Retm := by
      cases m with
      | zero =>
        have hs0 : tm = 0 := batAt_start_zero R hR θ
        simp [hpm, hs0, prd]
      | succ m' =>
        have hpos_tm : 0 < tm := by
          have h1 := batAt_end_le R hR θ (by omega : 0 < m' + 1) (le_of_lt hmlt)
          have h2 := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
          omega
        have hpm_vtx : pm = vtx x u (tm - 1) := prd_eq_vtx_sub_one hpos_tm (by omega)
        exact mem_insert_of_mem (hpm_vtx ▸ (hIHm (Nat.succ_pos m')).2.1 (tm - 1) (by omega))
    set α := pm :: (u.drop tm).take (lm + 1) with hα_def
    have hα : α ∈ SCLarge.fwdPaths G pm vm lm := spine_mem_fwdPaths G hadj0 hu htm_le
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
    have hpath_bInt_m : ∀ γ ∈ ipath G (bInt G R θ a₀ x u m) x,
        (γ ∈ ipath G Retm x) ∨
        (∃ γ₂, γ₂ <:+ γ ∧ γ₂ ∈ ipath G Fm vm ∧ (∀ w ∈ γ, w ∈ Dm → w ∈ γ₂)) := by
      intro γ hγ
      cases m with
      | zero =>
        right
        have hs0 : tm = 0 := batAt_start_zero R hR θ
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
            exact hIHm'.2.2.1 (by rw [← htm, ← hvm, ← hy_eq]; exact hyR)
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
            exact ⟨hIHm'.2.2.2 y₁ hy₁ (by rw [← htm, ← hvm, ← hy2eq]; exact hadj12.symm), hy2eq⟩
          | succ j' =>
            exfalso
            have hno := (hchkm.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁ (mem_insert_of_mem hy₁)
            exact hno (hqlast.symm ▸ hadj12.symm)
        have hpos_tm : 0 < tm := by
          have h1 := batAt_end_le R hR θ (by omega : 0 < m' + 1) (le_of_lt hmlt)
          have h2 := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
          omega
        have hpm_ret : pm ∈ Retm := by
          have hpm_vtx : pm = vtx x u (tm - 1) := prd_eq_vtx_sub_one hpos_tm (by omega)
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
    have hx_not_Dm : x ∉ Dm := by
      cases m with
      | zero =>
        have hs0 : tm = 0 := batAt_start_zero R hR θ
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
        rintro ⟨tl, htl⟩
        have := congrArg List.length htl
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
          | zero => rw [htm, batAt_start_zero R hR θ] at hsm; omega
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
          rintro ⟨tl, htl⟩
          have h1 := congrArg List.length htl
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
    intro _
    exact ⟨hRetm1_tree, hRetm1_vtx, hRetm1_not_vend, hRetm1_adj⟩

/-- Tree structure for the union of the route and the final forward ball. -/
private lemma isTree_last_ball {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hok : okBef G d c0 W O R θ a₀ x u (nBat R θ))
    (hfin : chkFin G d c0 W O R θ a₀ x u) :
    IsTree G (finInt G R θ a₀ x u) (vtx x u (totLen θ)) ∧
    IsTree G (u.toFinset ∪ finInt G R θ a₀ x u) x ∧
    prd a₀ u (totLen θ) ∉ finInt G R θ a₀ x u := by
  set p := prd a₀ u (totLen θ) with hp_def
  set v := vtx x u (totLen θ) with hv_def
  set F := finInt G R θ a₀ x u with hF_def
  have hadj : G.Adj p v := prd_adj_vtx_of_rtPre G hadj0 hu le_rfl
  have hF_tree : IsTree G F v :=
    (isTree_fwdSet G hadj hR (by omega : R ≤ 3 * R) hfin.2.2.2.1).1
  have hp_not_F : p ∉ F := by
    intro hmem
    simp only [hF_def, finInt, fwdSet, mem_biUnion, mem_range, mem_image] at hmem
    obtain ⟨j, _, q, hq, hqlast⟩ := hmem
    exact fwdPaths_getLast_ne_head G hq hqlast
  refine ⟨hF_tree, ?_, hp_not_F⟩
  by_cases hN0 : nBat R θ = 0
  · have htot0 : totLen θ = 0 := by
      have hbc := batChain_batches R hR θ
      rw [List.eq_nil_of_length_eq_zero hN0] at hbc
      exact hbc.symm
    have hu_eq : u = [x] := by
      rw [htot0, rtPre_zero G hadj0, mem_singleton] at hu; exact hu
    have hvx : v = x := by simp [hv_def, htot0, hu_eq, vtx]
    have hUeq : u.toFinset ∪ F = F := by
      rw [hu_eq]; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      exact Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 (hvx ▸ hF_tree.1))
    rw [hUeq, ← hvx]; exact hF_tree
  · have hNpos : 0 < nBat R θ := Nat.pos_of_ne_zero hN0
    have hRetN := okBef_retInv_ind G d hR hθ hadj0 le_rfl (by rw [batAt_nBat]) hu hok (nBat R θ) le_rfl hNpos
    rw [batAt_nBat] at hRetN
    dsimp only at hRetN
    have htot_pos : 0 < totLen θ := by
      have h1 := batAt_end_le R hR θ (by omega : 0 < nBat R θ) le_rfl
      have h2 := (batAt_bounds hR hθ hNpos).1
      rw [batAt_nBat] at h1; dsimp only at h1; omega
    obtain ⟨hh, hnd, hch, hlen, _⟩ := (mem_rtPre_iff G).1 hu
    have hne : u ≠ [] := Walks.ne_nil_of_head hh
    set U' := u.dropLast.toFinset with hU'_def
    have hU'_sub : U' ⊆ retInt G R θ a₀ x u (nBat R θ) := by
      intro y hy
      rw [hU'_def, List.mem_toFinset, List.mem_iff_getElem] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      have hslt : s < totLen θ := by simp [hlen] at hs; omega
      rw [List.getElem_dropLast, ← vtx_eq_getElem (by omega : s < u.length)]
      exact hRetN.2.1 s hslt
    have hx_U' : x ∈ U' := by
      rw [hU'_def, List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨0, by simp [hlen]; omega, ?_⟩
      rw [List.getElem_dropLast]
      cases u with
      | nil => exact absurd rfl hne
      | cons a rest => simp at hh; exact hh
    have hU'_tree : IsTree G U' x := by
      refine isTree_prune G hRetN.1 hU'_sub hx_U' ?_
      intro γ hγ hlast w hw
      rw [hU'_def, List.mem_toFinset, List.mem_iff_getElem] at hlast
      obtain ⟨s, hs, hslast⟩ := hlast
      have hslt : s < totLen θ := by simp [hlen] at hs; omega
      have htake_mem : u.take (s + 1) ∈ ipath G (retInt G R θ a₀ x u (nBat R θ)) x := by
        rw [mem_ipath_iff]
        refine ⟨?_, hnd.sublist (List.take_sublist _ _), isChain_take_aux (s + 1) hch, ?_⟩
        · cases u with
          | nil => exact absurd rfl hne
          | cons a rest => simpa using hh
        · intro z hz
          rw [List.mem_iff_getElem] at hz
          obtain ⟨r, hr, rfl⟩ := hz
          have hrlt : r < s + 1 := by rw [List.length_take] at hr; omega
          rw [List.getElem_take, ← vtx_eq_getElem (by omega : r < u.length)]
          exact hRetN.2.1 r (by omega)
      have htake_last : (u.take (s + 1)).getLastD x = u.dropLast[s]'hs := by
        have hnet : u.take (s + 1) ≠ [] := by
          intro he; have := congrArg List.length he; rw [List.length_take, hlen] at this; simp at this
        rw [getLastD_eq_getElem hnet, List.getElem_dropLast]
        have hlt : (u.take (s + 1)).length = s + 1 := by rw [List.length_take, hlen]; omega
        trans (u.take (s + 1))[s]'(by omega)
        · congr 1; omega
        · rw [List.getElem_take]
      have hγ_eq : γ = u.take (s + 1) := hRetN.1.2.2 γ hγ _ htake_mem (by rw [htake_last, hslast])
      rw [hγ_eq, List.mem_iff_getElem] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      have hrlt : r < s + 1 := by rw [List.length_take] at hr; omega
      rw [List.getElem_take, hU'_def, List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨r, by simp [hlen]; omega, by rw [List.getElem_dropLast]⟩
    have hdisj : Disjoint U' F := by
      rw [Finset.disjoint_left]
      intro y hyU hyF
      have hyR := hU'_sub hyU
      simp only [hF_def, finInt, fwdSet, mem_biUnion, mem_range, mem_image] at hyF
      obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
      cases j with
      | zero =>
        obtain ⟨hhq, _, _, hlenq, h1q⟩ := (mem_fwdPaths_iff G).1 hq
        have hy_eq : y = v := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlenq
          · simp at hlenq
          · simp at hhq h1q hlenq; subst hhq; subst h1q; simpa [hlenq] using hqlast.symm
        exact hRetN.2.2.1 (by rw [← hv_def, ← hy_eq]; exact hyR)
      | succ j' =>
        have hnot := (hfin.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
        rw [hqlast] at hnot
        exact hnot (mem_insert_of_mem hyR)
    have hp_U' : p ∈ U' := by
      rw [hp_def, prd_eq_getElem htot_pos (by omega), hU'_def, List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨totLen θ - 1, by simp [hlen]; omega, by rw [List.getElem_dropLast]⟩
    have hbridge : ∀ y₁ ∈ U', ∀ y₂ ∈ F, G.Adj y₁ y₂ → y₁ = p ∧ y₂ = v := by
      intro y₁ hy₁ y₂ hy₂ hadj12
      have hy₁R := hU'_sub hy₁
      simp only [hF_def, finInt, fwdSet, mem_biUnion, mem_range, mem_image] at hy₂
      obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
      cases j with
      | zero =>
        obtain ⟨hhq, _, _, hlenq, h1q⟩ := (mem_fwdPaths_iff G).1 hq
        have hy2eq : y₂ = v := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlenq
          · simp at hlenq
          · simp at hhq h1q hlenq; subst hhq; subst h1q; simpa [hlenq] using hqlast.symm
        exact ⟨hRetN.2.2.2 y₁ hy₁R (by rw [← hv_def, ← hy2eq]; exact hadj12.symm), hy2eq⟩
      | succ j' =>
        exfalso
        have hno := (hfin.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁ (mem_insert_of_mem hy₁R)
        exact hno (hqlast.symm ▸ hadj12.symm)
    have hUeq : u.toFinset ∪ F = U' ∪ F := by
      have hu_split : u = u.dropLast ++ [v] := by
        have := (List.dropLast_append_getLast hne).symm
        have hgl : u.getLast hne = v := by
          rw [List.getLast_eq_getElem, hv_def, vtx_eq_getElem (by omega)]
          congr 1; omega
        rwa [hgl] at this
      ext y
      simp only [mem_union, List.mem_toFinset, hU'_def]
      constructor
      · rintro (hyu | hyF)
        · rw [hu_split, List.mem_append, List.mem_singleton] at hyu
          rcases hyu with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr hF_tree.1
        · exact Or.inr hyF
      · rintro (hyU' | hyF)
        · exact Or.inl (by rw [hu_split]; exact List.mem_append_left _ hyU')
        · exact Or.inr hyF
    rw [hUeq]
    exact (isTree_glue G hU'_tree hF_tree hdisj hp_U' hadj hbridge).1

/-- Subtree properties for a forward descendant `w ∈ extSet u i` (`1 ≤ i ≤ l`) in a live batch. -/
private lemma desc_subtree_props {c0 : ℝ} {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ (batAt R θ k).len)
    {w : List V} (hw : w ∈ extSet G a₀ x u i) :
    let t := (batAt R θ k).start
    let par := vtx x w (t + i - 1)
    let cur := vtx x w (t + i)
    let S := fwdSet G par cur ((batAt R θ k).dep - i)
    let I := bInt G R θ a₀ x u k
    G.Adj par cur ∧ S ⊆ I ∧ par ∈ I ∧ par ∉ S ∧ cur ∈ S ∧ IsTree G S cur ∧
      (∀ y ∈ S, ∀ z ∈ I, z ∉ S → z ≠ par → ¬ G.Adj y z) := by
  intro t par cur S I
  have hbk := batAt_bounds hR hθ hk
  have hulen : u.length = t + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  obtain ⟨hw_rt, hpre_u⟩ := (mem_extSet_iff G).1 hw
  have hw_rt' : w ∈ rtPre G a₀ x (t + i) := by simpa [hulen] using hw_rt
  have hwlen : w.length = t + i + 1 := ((mem_rtPre_iff G).1 hw_rt').2.2.2.1
  have hpar_eq : par = prd a₀ w (t + i) := (prd_eq_vtx_sub_one (by omega) (by omega)).symm
  have hadj : G.Adj par cur := hpar_eq ▸ prd_adj_vtx_of_rtPre G hadj0 hw_rt' le_rfl
  set p₀ := prd a₀ u t with hp0_def
  set v₀ := vtx x u t with hv0_def
  have hp0_w : prd a₀ w t = p₀ := prd_of_prefix hpre_u (by omega)
  have hv0_w : vtx x w t = v₀ := vtx_of_prefix hpre_u (by omega)
  have hchkk := (hlive k le_rfl).2.2
  have hret_k := okBef_retInv_ind G d hR hθ hadj0 (le_of_lt hk) le_rfl hu
    ((liveAt_iff_okBef_and_chkAt G d c0 W O R θ a₀ x u k).1 hlive).1 k le_rfl
  have hp0_inc : p₀ ∈ insert a₀ (retInt G R θ a₀ x u k) := by
    cases k with
    | zero =>
      have hs0 : t = 0 := batAt_start_zero R hR θ
      simp [hp0_def, hs0, prd]
    | succ k' =>
      have hpos_t : 0 < t := by
        have h1 := batAt_end_le R hR θ (by omega : 0 < k' + 1) (le_of_lt hk)
        have h2 := (batAt_bounds hR hθ (by omega : 0 < nBat R θ)).1
        omega
      have heq : p₀ = vtx x u (t - 1) := prd_eq_vtx_sub_one hpos_t (by omega)
      exact mem_insert_of_mem (heq ▸ (hret_k (Nat.succ_pos k')).2.1 (t - 1) (by omega))
  set α := p₀ :: (w.drop t).take (i + 1) with hα_def
  have hα : α ∈ SCLarge.fwdPaths G p₀ v₀ i := by
    have := spine_mem_fwdPaths G hadj0 hw_rt' (t₀ := t) (len := i) le_rfl
    rwa [hp0_w, hv0_w] at this
  have hαlen : α.length = i + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  have hpar_α : par = α[i]'(by omega) := by
    rw [show par = w[t + i - 1]'(by omega) from vtx_eq_getElem (by omega)]
    trans α[(i - 1) + 1]'(by omega)
    · simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      congr 1; omega
    · congr 1; omega
  have hcur_α : cur = α[i + 1]'(by omega) := by
    rw [show cur = w[t + i]'(by omega) from vtx_eq_getElem (by omega)]
    simp only [hα_def, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
  have hS_sub_F : S ⊆ fwdSet G p₀ v₀ (batAt R θ k).dep := by
    intro y hy
    simp only [S, fwdSet, mem_biUnion, mem_range, mem_image] at hy
    obtain ⟨j, hj, r, hr, hrlast⟩ := hy
    obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G d hchkk hp0_inc hα hi1 hpar_α hcur_α j (by omega) r hr
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨i + j, by omega, α ++ r.drop 2, hmem, by rw [hlast, hrlast]⟩
  have hS_sub_I : S ⊆ I := hS_sub_F.trans Finset.subset_union_right
  have hα_prev : α.take (i + 1) ∈ SCLarge.fwdPaths G p₀ v₀ (i - 1) := by
    have e : (i - 1) + 2 = i + 1 := by omega
    rw [← e]; exact fwdPaths_take G hα (by omega)
  have hα_prev_last : (α.take (i + 1)).getLastD p₀ = par := by
    have hnet : α.take (i + 1) ≠ [] := by
      intro he; have := congrArg List.length he; rw [List.length_take, hαlen] at this; simp at this
    rw [getLastD_eq_getElem hnet, hpar_α]
    have hlt : (α.take (i + 1)).length = i + 1 := by rw [List.length_take, hαlen]; omega
    trans (α.take (i + 1))[i]'(by omega)
    · congr 1; omega
    · rw [List.getElem_take]
  have hpar_I : par ∈ I := by
    refine mem_union_right _ ?_
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨i - 1, by omega, α.take (i + 1), hα_prev, hα_prev_last⟩
  have hpar_not_S : par ∉ S := by
    rw [← hα_prev_last, mem_dropSub_iff G d hchkk hp0_inc hi1 (by omega) hbk.2.2.2 hα hpar_α hcur_α
      (by omega) hα_prev]
    rintro ⟨tl, htl⟩
    have h1 := congrArg List.length htl
    have h2 := ((mem_fwdPaths_iff G).1 hα_prev).2.2.2.1
    simp [hαlen, h2] at h1; omega
  have hcur_S : cur ∈ S := by
    simp only [S, fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨0, by omega, [par, cur], fwdPaths_zero G hadj, rfl⟩
  have hinj_S : ∀ j₁ ≤ 3 * R - i, ∀ j₂ ≤ 3 * R - i,
      ∀ q₁ ∈ SCLarge.fwdPaths G par cur j₁, ∀ q₂ ∈ SCLarge.fwdPaths G par cur j₂,
      q₁.getLastD par = q₂.getLastD par → q₁ = q₂ := by
    intro j₁ hj₁ j₂ hj₂ q₁ hq₁ q₂ hq₂ hlast
    obtain ⟨hm1, hl1⟩ := fwdPaths_subtree_embed G d hchkk hp0_inc hα hi1 hpar_α hcur_α j₁ (by omega) q₁ hq₁
    obtain ⟨hm2, hl2⟩ := fwdPaths_subtree_embed G d hchkk hp0_inc hα hi1 hpar_α hcur_α j₂ (by omega) q₂ hq₂
    have heq := hchkk.2.1 (i + j₁) (by omega) (i + j₂) (by omega) _ hm1 _ hm2 (by rw [hl1, hl2, hlast])
    have hdrop : q₁.drop 2 = q₂.drop 2 := List.append_cancel_left heq
    obtain ⟨hh1, _, _, hlen1, hi1'⟩ := (mem_fwdPaths_iff G).1 hq₁
    obtain ⟨hh2, _, _, hlen2, hi2'⟩ := (mem_fwdPaths_iff G).1 hq₂
    rcases q₁ with _ | ⟨a1, _ | ⟨b1, r1⟩⟩ <;> rcases q₂ with _ | ⟨a2, _ | ⟨b2, r2⟩⟩
    all_goals simp at hlen1 hlen2 hh1 hh2 hi1' hi2' hdrop
    subst hh1; subst hh2; subst hi1'; subst hi2'; simp [hdrop]
  have hS_tree : IsTree G S cur := (isTree_fwdSet G hadj (by omega) (by omega : (batAt R θ k).dep - i ≤ 3 * R - i) hinj_S).1
  refine ⟨hadj, hS_sub_I, hpar_I, hpar_not_S, hcur_S, hS_tree, ?_⟩
  intro y hyS z hzI hznotS hzne hadj_yz
  have hyF := hS_sub_F hyS
  simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hyF
  obtain ⟨my, hmyT, qy, hqy, hqylast⟩ := hyF
  have hα_pre_qy : α <+: qy :=
    (mem_dropSub_iff G d hchkk hp0_inc hi1 (by omega) hbk.2.2.2 hα hpar_α hcur_α hmyT hqy).1 (hqylast.symm ▸ hyS)
  have hmy_ge : i ≤ my := by
    obtain ⟨tl, htl⟩ := hα_pre_qy
    have h1 := congrArg List.length htl
    have h2 := ((mem_fwdPaths_iff G).1 hqy).2.2.2.1
    simp [hαlen, h2] at h1; omega
  rcases mem_union.1 hzI with hzR | hzF
  · exact (hchkk.2.2 my (by omega) (by omega) qy hqy).2.2 z (mem_insert_of_mem hzR) (hqylast.symm ▸ hadj_yz)
  · simp only [fwdSet, mem_biUnion, mem_range, mem_image] at hzF
    obtain ⟨mz, hmzT, qz, hqz, hqzlast⟩ := hzF
    rcases fwdSet_adj_classify G hbk.2.2.2 hchkk.2.1 hmyT hmzT hqy hqz
        (by rw [hqylast, hqzlast]; exact hadj_yz) with hcase | hcase
    · have hzS : z ∈ S := by
        rw [← hqzlast, mem_dropSub_iff G d hchkk hp0_inc hi1 (by omega) hbk.2.2.2 hα hpar_α hcur_α hmzT hqz]
        exact hα_pre_qy.trans ⟨[qz.getLastD p₀], hcase.symm⟩
      exact hznotS hzS
    · have hqzlen := ((mem_fwdPaths_iff G).1 hqz).2.2.2.1
      have hqylen := ((mem_fwdPaths_iff G).1 hqy).2.2.2.1
      have hmy_eq : my = mz + 1 := by
        have := congrArg List.length hcase; simp [hqzlen, hqylen] at this; omega
      by_cases hi_le : i ≤ mz
      · have hα_pre_qz : α <+: qz := by
          obtain ⟨tl, htl⟩ := hα_pre_qy
          rw [hcase] at htl
          have htake := congrArg (List.take (i + 2)) htl
          rw [List.take_append_of_le_length (by omega : i + 2 ≤ α.length),
            List.take_of_length_le (by omega : α.length ≤ i + 2),
            List.take_append_of_le_length (by omega : i + 2 ≤ qz.length)] at htake
          exact htake ▸ List.take_prefix (i + 2) qz
        have hzS : z ∈ S := by
          rw [← hqzlast, mem_dropSub_iff G d hchkk hp0_inc hi1 (by omega) hbk.2.2.2 hα hpar_α hcur_α hmzT hqz]
          exact hα_pre_qz
        exact hznotS hzS
      · have hmy_i : my = i := by omega
        have hqy_eq_α : qy = α := by
          obtain ⟨tl, htl⟩ := hα_pre_qy
          have htl0 : tl = [] := List.eq_nil_of_length_eq_zero (by
            have h1 := congrArg List.length htl
            rw [List.length_append, hαlen, hqylen, hmy_i] at h1
            omega)
          simpa [htl0] using htl.symm
        have hqz_eq : qz = α.take (i + 1) := by
          have := congrArg List.dropLast hcase
          rw [List.dropLast_concat, hqy_eq_α, List.dropLast_eq_take, hαlen] at this
          exact this.symm
        exact hzne (by rw [← hqzlast, hqz_eq, hα_prev_last])

end batch_tree

/-! ## Section 4: Slot words, `hbField` support, and `liftG` collapse -/

section hb_lift

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private lemma slotStep_slot (sl : Walks.SlotLabel G d) {y u : V} (hadj : G.Adj y u) :
    slotStep G d sl y (sl.slot y u) = u := by
  unfold slotStep
  have h : ∃ w, G.Adj y w ∧ sl.slot y w = sl.slot y u := ⟨u, hadj, rfl⟩
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  exact sl.inj hs.1 hadj hs.2

private lemma wlab_pword (sl : Walks.SlotLabel G d) :
    ∀ (γ : List V) (a : V), γ.head? = some a → γ.IsChain G.Adj →
      wlab G d sl a (pword G d sl γ) = γ.getLastD a
  | [], _, hh, _ => by simp at hh
  | [x], a, hh, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    simp [wlab, pword]
  | x :: y :: rest, a, hh, hch => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst x
    rw [List.isChain_cons_cons] at hch
    have hp : pword G d sl (a :: y :: rest) = sl.slot a y :: pword G d sl (y :: rest) := by
      simp [pword]
    have hlast : (a :: y :: rest).getLastD a = (y :: rest).getLastD y := by
      rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _),
        List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
        ← Walks.getLastD_eq_iff (List.cons_ne_nil _ _)]
    rw [hp, wlab, List.foldl_cons, slotStep_slot G d sl hch.1, ← wlab,
      wlab_pword sl (y :: rest) y rfl hch.2, hlast]

private lemma wlab_mem_of_mem_freeS (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V)
    (r : V) (σ : V → Bool) {z : Wd d} (hz : z ∈ freeS G d sl lam I r σ) :
    wlab G d sl r z ∈ I := by
  simp only [freeS, mem_image, mem_filter] at hz
  obtain ⟨γ, ⟨hγ, _⟩, rfl⟩ := hz
  obtain ⟨hh, _, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
  rw [wlab_pword G d sl γ r hh hch]
  exact hsub _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff (Walks.ne_nil_of_head hh)).1 rfl))

private lemma hbField_eq_zero_of_not_mem (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ)
    (I : Finset V) (r : V) (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) {ζ : V} (hζ : ζ ∉ I) :
    hbField G d sl P lam I r a0 wv σ ζ = 0 := by
  unfold hbField
  refine Finset.sum_eq_zero fun z hz => ?_
  rw [mem_filter] at hz
  exact absurd (hz.2 ▸ wlab_mem_of_mem_freeS G d sl lam I r σ hz.1) hζ

private lemma sum_pfrom_liftG_eq_sum {J : Finset V} {x : V} (hT : IsTree G J x)
    (f g : V → ℝ) :
    ∑ γ ∈ Walks.pfrom G x, liftG G J x f γ * g (γ.getLastD x) = ∑ ζ ∈ J, f ζ * g ζ := by
  have hfilter : ∑ γ ∈ Walks.pfrom G x, liftG G J x f γ * g (γ.getLastD x) =
      ∑ γ ∈ ipath G J x, f (γ.getLastD x) * g (γ.getLastD x) := by
    unfold ipath
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    unfold liftG
    simp [hγ]
  rw [hfilter]
  refine Finset.sum_nbij (fun γ => γ.getLastD x) ?_ ?_ ?_ ?_
  · intro γ hγ
    obtain ⟨hh, _, _, hsub⟩ := (mem_ipath_iff G).1 hγ
    exact hsub _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff (Walks.ne_nil_of_head hh)).1 rfl))
  · intro γ₁ hγ₁ γ₂ hγ₂ hlast
    exact hT.2.2 γ₁ hγ₁ γ₂ hγ₂ hlast
  · intro ζ hζ
    obtain ⟨γ, hγ, hlast⟩ := hT.2.1 ζ hζ
    exact ⟨γ, hγ, hlast⟩
  · intro _ _; rfl

private lemma sum_hbField_subset {I J : Finset V} (hIJ : I ⊆ J) (sl : Walks.SlotLabel G d)
    (P : HBProv d) (lam : V → ℝ) (r : V) (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) (g : V → ℝ) :
    ∑ ζ ∈ J, hbField G d sl P lam I r a0 wv σ ζ * g ζ =
      ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * g ζ := by
  symm
  refine Finset.sum_subset hIJ fun ζ _ hζI => ?_
  rw [hbField_eq_zero_of_not_mem G d sl P lam I r a0 wv σ hζI, zero_mul]

end hb_lift

/-! ## Section 5: Hard-core conditional expectation and spatial Markov property -/

section hc_markov

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma hcWeight_nonneg {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (τ : V → Bool) :
    0 ≤ SCProb.hcWeight G lam τ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun z _ => hlam z
  · exact le_rfl

private lemma hcWeight_empty (lam : V → ℝ) :
    SCProb.hcWeight G lam (fun _ => false) = 1 := by
  have hemp : SCProb.occSet (fun _ : V => false) = ∅ := by
    ext z; simp [SCProb.occSet]
  unfold SCProb.hcWeight
  rw [hemp]
  simp [IsIndep]

private lemma hcWeight_sum_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ τ, SCProb.hcWeight G lam τ := by
  calc (0 : ℝ) < 1 := zero_lt_one
    _ = SCProb.hcWeight G lam (fun _ => false) := (hcWeight_empty G lam).symm
    _ ≤ ∑ τ, SCProb.hcWeight G lam τ :=
      Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) (mem_univ _)

private lemma hcWeight_pos_of_hcMu_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) : 0 < SCProb.hcWeight G lam σ := by
  unfold SCProb.hcMu at hσ
  rwa [div_pos_iff_of_pos_right (hcWeight_sum_pos G hlam)] at hσ

private lemma isIndep_of_hcWeight_pos {lam : V → ℝ} {σ : V → Bool}
    (hσ : 0 < SCProb.hcWeight G lam σ) : IsIndep G (SCProb.occSet σ) := by
  unfold SCProb.hcWeight at hσ
  split_ifs at hσ with h
  · exact h
  · exact absurd hσ (lt_irrefl 0)

private lemma hcMu_update_false_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) (p : V) :
    0 < SCProb.hcMu G lam (Function.update σ p false) := by
  have hW : 0 < SCProb.hcWeight G lam σ := hcWeight_pos_of_hcMu_pos G hlam hσ
  have hind : IsIndep G (SCProb.occSet σ) := isIndep_of_hcWeight_pos G hW
  have hprod_pos : 0 < ∏ z ∈ SCProb.occSet σ, lam z := by
    unfold SCProb.hcWeight at hW; simpa [hind] using hW
  have hocc : SCProb.occSet (Function.update σ p false) = (SCProb.occSet σ).erase p := by
    ext z; by_cases hz : z = p <;> simp [SCProb.occSet, hz]
  have hind' : IsIndep G (SCProb.occSet (Function.update σ p false)) := by
    intro u hu v hv
    rw [hocc] at hu hv
    exact hind u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
  have hlam_pos : ∀ z ∈ SCProb.occSet σ, 0 < lam z := by
    intro z hz
    rcases (hlam z).lt_or_eq with hp | h0
    · exact hp
    · exfalso
      have := Finset.prod_eq_zero hz h0.symm
      linarith
  have hW' : 0 < SCProb.hcWeight G lam (Function.update σ p false) := by
    unfold SCProb.hcWeight
    rw [if_pos hind']
    exact Finset.prod_pos fun z hz => hlam_pos z (mem_of_mem_erase (hocc ▸ hz))
  unfold SCProb.hcMu
  exact div_pos hW' (hcWeight_sum_pos G hlam)

private lemma hcMu_eq_zero_of_adj {lam : V → ℝ} {a b : V} (hadj : G.Adj a b)
    {τ : V → Bool} (ha : τ a = true) (hb : τ b = true) : SCProb.hcMu G lam τ = 0 := by
  have hnot : ¬ IsIndep G (SCProb.occSet τ) := fun hind =>
    hind a (by simp [SCProb.occSet, ha]) b (by simp [SCProb.occSet, hb]) hadj
  unfold SCProb.hcMu SCProb.hcWeight
  simp [hnot]

private lemma sRow_mem {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a b : V} (hadj : G.Adj a b) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a b ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a b ≤ 1 := by
  set μ := SCProb.hcMu G lam
  obtain ⟨hμ0, hμ1⟩ := SCProb.hcMu_prob G lam hlam
  have hnum0 : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB b) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
  have hden_eq : 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) =
      ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := by
    unfold SCCutsPre.Ex
    have : ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) = ∑ τ, μ τ - ∑ τ, μ τ * SCCutsPre.occB a τ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [this, hμ1]
  have hden_pos : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hden_eq]
    have hemp_pos : 0 < μ (fun _ => false) := by
      unfold μ SCProb.hcMu
      rw [hcWeight_empty]
      exact div_pos zero_lt_one (hcWeight_sum_pos G hlam)
    have hnn : ∀ τ ∈ (univ : Finset (V → Bool)), 0 ≤ μ τ * (1 - SCCutsPre.occB a τ) := fun τ _ =>
      mul_nonneg (hμ0 τ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
    calc (0 : ℝ) < μ (fun _ => false) * (1 - SCCutsPre.occB a (fun _ => false)) := by
          simpa [SCCutsPre.occB] using hemp_pos
      _ ≤ ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := Finset.single_le_sum hnn (mem_univ _)
  have hnum_le : SCCutsPre.Ex μ (SCCutsPre.occB b) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hden_eq]
    refine Finset.sum_le_sum fun τ _ => ?_
    cases ha : τ a <;> cases hb : τ b
    · simp only [SCCutsPre.occB, ha, hb, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, mul_one]
      exact hμ0 τ
    · simp [SCCutsPre.occB, ha, hb]
    · simp [SCCutsPre.occB, ha, hb]
    · have hz : μ τ = 0 := hcMu_eq_zero_of_adj G hadj ha hb
      simp [hz]
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum0 hden_pos.le, (div_le_one hden_pos).2 hnum_le⟩

private lemma condE_denom_pos {μ : (V → Bool) → ℝ} (hμ0 : ∀ τ, 0 ≤ μ τ) (B : Finset V)
    {σ : V → Bool} (hσ : 0 < μ σ) :
    0 < ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0 := by
  have hnn : ∀ τ ∈ (univ : Finset (V → Bool)),
      0 ≤ (if (∀ z ∈ B, τ z = σ z) then μ τ else 0) := fun τ _ => by
    split_ifs <;> [exact hμ0 τ; exact le_rfl]
  calc (0 : ℝ) < if (∀ z ∈ B, σ z = σ z) then μ σ else 0 := by simpa using hσ
    _ ≤ ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0 := Finset.single_le_sum hnn (mem_univ σ)

private lemma piB_const {μ : (V → Bool) → ℝ} (hμ0 : ∀ τ, 0 ≤ μ τ) (I : Finset V) (c : ℝ)
    {σ : V → Bool} (hσ : 0 < μ σ) : piB μ I (fun _ => c) σ = c := by
  unfold piB SCCutsPre.condE
  have hpos := condE_denom_pos hμ0 (univ \ I) hσ
  have hnum : (∑ τ, if (∀ z ∈ univ \ I, τ z = σ z) then μ τ * c else 0) =
      (∑ τ, if (∀ z ∈ univ \ I, τ z = σ z) then μ τ else 0) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [hnum, mul_div_cancel_left₀ c hpos.ne']

private lemma piB_add (μ : (V → Bool) → ℝ) (I : Finset V) (f g : (V → Bool) → ℝ) (σ : V → Bool) :
    piB μ I (fun τ => f τ + g τ) σ = piB μ I f σ + piB μ I g σ := by
  unfold piB SCCutsPre.condE
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring

private lemma piB_sub (μ : (V → Bool) → ℝ) (I : Finset V) (f g : (V → Bool) → ℝ) (σ : V → Bool) :
    piB μ I (fun τ => f τ - g τ) σ = piB μ I f σ - piB μ I g σ := by
  unfold piB SCCutsPre.condE
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring

private lemma piB_const_mul (μ : (V → Bool) → ℝ) (I : Finset V) (c : ℝ) (f : (V → Bool) → ℝ)
    (σ : V → Bool) :
    piB μ I (fun τ => c * f τ) σ = c * piB μ I f σ := by
  unfold piB SCCutsPre.condE
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring

/-- Case A (`p ∈ I`): `π σ_z = p*_z (1 − π σ_p)` when `G.Adj p z`. -/
private lemma piB_occB_adj_mem {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (I : Finset V)
    {p z : V} (hadj : G.Adj p z) (hpI : p ∈ I) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    piB (SCProb.hcMu G lam) I (SCCutsPre.occB z) σ =
      pst (SCProb.hcMu G lam) I p z σ * (1 - piB (SCProb.hcMu G lam) I (SCCutsPre.occB p) σ) := by
  set μ := SCProb.hcMu G lam
  set B := univ \ I
  have hμ0 : ∀ τ, 0 ≤ μ τ := (SCProb.hcMu_prob G lam hlam).1
  have hpB : p ∉ B := by simp [B, hpI]
  set D := ∑ τ, if (∀ y ∈ B, τ y = σ y) then μ τ else 0
  set D0 := ∑ τ, if (∀ y ∈ insert p B, τ y = Function.update σ p false y) then μ τ else 0
  set N0 := ∑ τ, if (∀ y ∈ insert p B, τ y = Function.update σ p false y) then μ τ * SCCutsPre.occB z τ else 0
  have hDpos : 0 < D := condE_denom_pos hμ0 B hσ
  have hσ0 : 0 < μ (Function.update σ p false) := hcMu_update_false_pos G hlam hσ p
  have hD0pos : 0 < D0 := condE_denom_pos hμ0 (insert p B) hσ0
  have hcond_iff : ∀ τ : V → Bool,
      (∀ y ∈ insert p B, τ y = Function.update σ p false y) ↔
        ((∀ y ∈ B, τ y = σ y) ∧ τ p = false) := by
    intro τ
    constructor
    · intro h
      refine ⟨fun y hy => ?_, by simpa using h p (mem_insert_self _ _)⟩
      have hne : y ≠ p := fun he => hpB (he ▸ hy)
      simpa [hne] using h y (mem_insert_of_mem hy)
    · rintro ⟨hB, hp⟩ y hy
      rcases mem_insert.1 hy with rfl | hyB
      · simpa using hp
      · have hne : y ≠ p := fun he => hpB (he ▸ hyB)
        simpa [hne] using hB y hyB
  have h1sub : 1 - piB μ I (SCCutsPre.occB p) σ = D0 / D := by
    have hpi : 1 - piB μ I (SCCutsPre.occB p) σ = piB μ I (fun τ => 1 - SCCutsPre.occB p τ) σ := by
      rw [piB_sub, piB_const hμ0 I 1 hσ]
    rw [hpi]
    unfold piB SCCutsPre.condE
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hcond_iff τ]
    cases hτp : τ p
    · simp [SCCutsPre.occB, hτp, B]
    · simp [SCCutsPre.occB, hτp, B]
  have hnum_eq : (∑ τ, if (∀ y ∈ B, τ y = σ y) then μ τ * SCCutsPre.occB z τ else 0) = N0 := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hcond_iff τ]
    by_cases hB : ∀ y ∈ B, τ y = σ y
    · cases hτp : τ p
      · simp
      · simp only [Bool.true_eq_false, and_false, ↓reduceIte]
        cases hτz : τ z
        · simp [SCCutsPre.occB, hτz]
        · have hz : μ τ = 0 := hcMu_eq_zero_of_adj G hadj hτp hτz
          simp [hz]
    · simp [hB]
  rw [h1sub]
  change (∑ τ, if (∀ y ∈ B, τ y = σ y) then μ τ * SCCutsPre.occB z τ else 0) / D = (N0 / D0) * (D0 / D)
  rw [hnum_eq, div_mul_div_cancel₀ hD0pos.ne']

/-- Case B (`p ∉ I`): `π σ_z = (1 − σ_p) p*_z` when `G.Adj p z`. -/
private lemma piB_occB_adj_not_mem {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (I : Finset V)
    {p z : V} (hadj : G.Adj p z) (hpI : p ∉ I) (σ : V → Bool) :
    piB (SCProb.hcMu G lam) I (SCCutsPre.occB z) σ =
      (1 - SCCutsPre.occB p σ) * pst (SCProb.hcMu G lam) I p z σ := by
  have hins : insert p (univ \ I) = univ \ I := Finset.insert_eq_of_mem (by simp [hpI])
  cases hσp : σ p
  · have hupd : Function.update σ p false = σ := by
      rw [← hσp]; exact Function.update_eq_self p σ
    simp [piB, pst, SCCutsPre.occB, hσp, hins, hupd]
  · simp only [SCCutsPre.occB, hσp, ↓reduceIte, sub_self, zero_mul]
    unfold piB SCCutsPre.condE
    have hzero : (∑ τ, if (∀ y ∈ univ \ I, τ y = σ y) then
        SCProb.hcMu G lam τ * SCCutsPre.occB z τ else 0) = 0 := by
      refine Finset.sum_eq_zero fun τ _ => ?_
      unfold SCCutsPre.occB
      split_ifs with hB hτz
      · have hτp : τ p = true := by rw [hB p (by simp [hpI]), hσp]
        rw [hcMu_eq_zero_of_adj G hadj hτp hτz, zero_mul]
      · simp
      · rfl
    rw [hzero, zero_div]

/-- Spatial Markov property for a separated subset `S ⊆ I` when the unique bridge `p ∈ I \ S` is
vacant (`σ p = false`). -/
private lemma piB_eq_pst_of_sep {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {I S : Finset V}
    (hSI : S ⊆ I) {p cur : V} (hpI : p ∈ I) (hpS : p ∉ S) (hcur : cur ∈ S)
    (hsep : ∀ y ∈ S, ∀ z ∈ I, z ∉ S → z ≠ p → ¬ G.Adj y z)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (hσp : σ p = false) :
    piB (SCProb.hcMu G lam) S (SCCutsPre.occB cur) σ =
      pst (SCProb.hcMu G lam) I p cur σ := by
  set B₁ : Finset V := insert p (univ \ I) with hB1_def
  set R : Finset V := univ \ (S ∪ B₁) with hR_def
  have hupd : Function.update σ p false = σ := by
    rw [← hσp]; exact Function.update_eq_self p σ
  have hWpos : 0 < SCProb.hcWeight G lam σ := hcWeight_pos_of_hcMu_pos G hlam hσ
  have hindσ : IsIndep G (SCProb.occSet σ) := isIndep_of_hcWeight_pos G hWpos
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := hcWeight_sum_pos G hlam
  -- Disjointness and partition of `univ = S ⊔ R ⊔ B₁`
  have hSB_disj : Disjoint S B₁ := by
    rw [Finset.disjoint_left]
    intro y hyS hyB
    rcases mem_insert.1 hyB with rfl | hyI
    · exact hpS hyS
    · exact (mem_sdiff.1 hyI).2 (hSI hyS)
  have hSR_disj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro y hyS hyR
    exact (mem_sdiff.1 hyR).2 (mem_union_left _ hyS)
  have hRB_disj : Disjoint R B₁ := by
    rw [Finset.disjoint_left]
    intro y hyR hyB
    exact (mem_sdiff.1 hyR).2 (mem_union_right _ hyB)
  have hno_edge : ∀ y ∈ S, ∀ z ∈ R, ¬ G.Adj y z := by
    intro y hyS z hzR
    have hz_not : z ∉ S ∪ B₁ := (mem_sdiff.1 hzR).2
    have hzS : z ∉ S := fun h => hz_not (mem_union_left _ h)
    have hzB : z ∉ B₁ := fun h => hz_not (mem_union_right _ h)
    have hzp : z ≠ p := fun h => hzB (h ▸ mem_insert_self _ _)
    have hzI : z ∈ I := by
      by_contra h
      exact hzB (mem_insert_of_mem (mem_sdiff.2 ⟨mem_univ z, h⟩))
    exact hsep y hyS z hzI hzS hzp
  -- Rewrite `condE (hcMu G lam)` in terms of `hcWeight G lam`
  have hcondE_wt : ∀ (B : Finset V) (f : (V → Bool) → ℝ),
      SCCutsPre.condE (SCProb.hcMu G lam) B f σ =
        (∑ τ ∈ univ.filter (fun τ => ∀ z ∈ B, τ z = σ z), SCProb.hcWeight G lam τ * f τ) /
          (∑ τ ∈ univ.filter (fun τ => ∀ z ∈ B, τ z = σ z), SCProb.hcWeight G lam τ) := by
    intro B f
    set Z := ∑ τ, SCProb.hcWeight G lam τ
    unfold SCCutsPre.condE SCProb.hcMu
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have h1 : (∑ τ ∈ univ.filter (fun τ => ∀ z ∈ B, τ z = σ z), (SCProb.hcWeight G lam τ / Z) * f τ) =
        (∑ τ ∈ univ.filter (fun τ => ∀ z ∈ B, τ z = σ z), SCProb.hcWeight G lam τ * f τ) / Z := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun τ _ => by ring
    have h2 : (∑ τ ∈ univ.filter (fun τ => ∀ z ∈ B, τ z = σ z), SCProb.hcWeight G lam τ / Z) =
        (∑ τ ∈ univ.filter (fun τ => ∀ z ∈ B, τ z = σ z), SCProb.hcWeight G lam τ) / Z :=
      (Finset.sum_div _ _ _).symm
    rw [h1, h2, div_div_div_cancel_right₀ hZpos.ne']
  -- Three fibres: `F_S`, `F_R`, `F_B`
  set FS := (univ : Finset (V → Bool)).filter (fun τ => ∀ z ∈ univ \ S, τ z = σ z)
  set FR := (univ : Finset (V → Bool)).filter (fun τ => ∀ z ∈ univ \ R, τ z = σ z)
  set FB := (univ : Finset (V → Bool)).filter (fun τ => ∀ z ∈ B₁, τ z = σ z)
  let combine : (V → Bool) → (V → Bool) → (V → Bool) :=
    fun τ₁ τ₂ v => if v ∈ S then τ₁ v else τ₂ v
  -- Weight factorization: `W (combine τ₁ τ₂) * W σ = W τ₁ * W τ₂`
  have hWfac : ∀ τ₁ ∈ FS, ∀ τ₂ ∈ FR,
      SCProb.hcWeight G lam (combine τ₁ τ₂) * SCProb.hcWeight G lam σ =
        SCProb.hcWeight G lam τ₁ * SCProb.hcWeight G lam τ₂ := by
    intro τ₁ hτ1 τ₂ hτ2
    have h1 : ∀ z, z ∉ S → τ₁ z = σ z := fun z hz => (mem_filter.1 hτ1).2 z (mem_sdiff.2 ⟨mem_univ z, hz⟩)
    have h2 : ∀ z, z ∉ R → τ₂ z = σ z := fun z hz => (mem_filter.1 hτ2).2 z (mem_sdiff.2 ⟨mem_univ z, hz⟩)
    set τ := combine τ₁ τ₂
    have hτ_S : ∀ z ∈ S, τ z = τ₁ z := fun z hz => if_pos hz
    have hτ_R : ∀ z ∈ R, τ z = τ₂ z := fun z hz => if_neg (Finset.disjoint_right.1 hSR_disj hz)
    have hτ_B : ∀ z ∈ B₁, τ z = σ z := fun z hz => by
      have hzS : z ∉ S := Finset.disjoint_right.1 hSB_disj hz
      have hzR : z ∉ R := Finset.disjoint_right.1 hRB_disj hz
      simp only [τ, combine, if_neg hzS, h2 z hzR]
    have hpart : ∀ z : V, z ∈ S ∨ z ∈ R ∨ z ∈ B₁ := fun z => by
      by_cases hS : z ∈ S
      · exact Or.inl hS
      · by_cases hB : z ∈ B₁
        · exact Or.inr (Or.inr hB)
        · exact Or.inr (Or.inl (mem_sdiff.2 ⟨mem_univ z, fun h => by
            rcases mem_union.1 h with h1' | h2'
            · exact hS h1'
            · exact hB h2'⟩))
    have hind_iff : IsIndep G (SCProb.occSet τ) ↔
        IsIndep G (SCProb.occSet τ₁) ∧ IsIndep G (SCProb.occSet τ₂) := by
      constructor
      · intro hτi
        refine ⟨fun u hu v hv hadj => ?_, fun u hu v hv hadj => ?_⟩
        · simp only [SCProb.occSet, mem_filter, mem_univ, true_and] at hu hv
          by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
          · exact hτi u (by simp [SCProb.occSet, hτ_S u huS, hu])
              v (by simp [SCProb.occSet, hτ_S v hvS, hv]) hadj
          · rcases hpart v with hvS' | hvR | hvB
            · exact absurd hvS' hvS
            · exact hno_edge u huS v hvR hadj
            · exact hτi u (by simp [SCProb.occSet, hτ_S u huS, hu])
                v (by simp [SCProb.occSet, hτ_B v hvB, ← h1 v hvS, hv]) hadj
          · rcases hpart u with huS' | huR | huB
            · exact absurd huS' huS
            · exact hno_edge v hvS u huR hadj.symm
            · exact hτi u (by simp [SCProb.occSet, hτ_B u huB, ← h1 u huS, hu])
                v (by simp [SCProb.occSet, hτ_S v hvS, hv]) hadj
          · exact hindσ u (by simp [SCProb.occSet, ← h1 u huS, hu])
              v (by simp [SCProb.occSet, ← h1 v hvS, hv]) hadj
        · simp only [SCProb.occSet, mem_filter, mem_univ, true_and] at hu hv
          by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R
          · exact hτi u (by simp [SCProb.occSet, hτ_R u huR, hu])
              v (by simp [SCProb.occSet, hτ_R v hvR, hv]) hadj
          · rcases hpart v with hvS | hvR' | hvB
            · exact hno_edge v hvS u huR hadj.symm
            · exact absurd hvR' hvR
            · exact hτi u (by simp [SCProb.occSet, hτ_R u huR, hu])
                v (by simp [SCProb.occSet, hτ_B v hvB, ← h2 v hvR, hv]) hadj
          · rcases hpart u with huS | huR' | huB
            · exact hno_edge u huS v hvR hadj
            · exact absurd huR' huR
            · exact hτi u (by simp [SCProb.occSet, hτ_B u huB, ← h2 u huR, hu])
                v (by simp [SCProb.occSet, hτ_R v hvR, hv]) hadj
          · exact hindσ u (by simp [SCProb.occSet, ← h2 u huR, hu])
              v (by simp [SCProb.occSet, ← h2 v hvR, hv]) hadj
      · rintro ⟨hi1, hi2⟩ u hu v hv hadj
        simp only [SCProb.occSet, mem_filter, mem_univ, true_and] at hu hv
        rcases hpart u with huS | huR | huB <;> rcases hpart v with hvS | hvR | hvB
        · exact hi1 u (by simp [SCProb.occSet, ← hτ_S u huS, hu])
            v (by simp [SCProb.occSet, ← hτ_S v hvS, hv]) hadj
        · exact hno_edge u huS v hvR hadj
        · exact hi1 u (by simp [SCProb.occSet, ← hτ_S u huS, hu])
            v (by simp [SCProb.occSet, h1 v (Finset.disjoint_right.1 hSB_disj hvB), ← hτ_B v hvB, hv]) hadj
        · exact hno_edge v hvS u huR hadj.symm
        · exact hi2 u (by simp [SCProb.occSet, ← hτ_R u huR, hu])
            v (by simp [SCProb.occSet, ← hτ_R v hvR, hv]) hadj
        · exact hi2 u (by simp [SCProb.occSet, ← hτ_R u huR, hu])
            v (by simp [SCProb.occSet, h2 v (Finset.disjoint_right.1 hRB_disj hvB), ← hτ_B v hvB, hv]) hadj
        · exact hi1 u (by simp [SCProb.occSet, h1 u (Finset.disjoint_right.1 hSB_disj huB), ← hτ_B u huB, hu])
            v (by simp [SCProb.occSet, ← hτ_S v hvS, hv]) hadj
        · exact hi2 u (by simp [SCProb.occSet, h2 u (Finset.disjoint_right.1 hRB_disj huB), ← hτ_B u huB, hu])
            v (by simp [SCProb.occSet, ← hτ_R v hvR, hv]) hadj
        · exact hindσ u (by simp [SCProb.occSet, ← hτ_B u huB, hu])
            v (by simp [SCProb.occSet, ← hτ_B v hvB, hv]) hadj
    -- Factor `∏ v ∈ occSet φ, lam v` across `S`, `R`, `B₁`
    have hprod_split : ∀ φ : V → Bool, ∏ z ∈ SCProb.occSet φ, lam z =
        (∏ z ∈ S, if φ z then lam z else 1) *
        (∏ z ∈ R, if φ z then lam z else 1) *
        (∏ z ∈ B₁, if φ z then lam z else 1) := by
      intro φ
      have h1' : ∏ z ∈ SCProb.occSet φ, lam z = ∏ z : V, if φ z then lam z else 1 := by
        rw [← Finset.prod_filter]; rfl
      have hU : S ∪ R ∪ B₁ = univ := by
        ext z; simp only [mem_union, mem_univ, iff_true]
        rcases hpart z with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      rw [h1', ← hU, Finset.prod_union (Finset.disjoint_union_left.2 ⟨hSB_disj, hRB_disj⟩),
        Finset.prod_union hSR_disj]
    have hS1 : (∏ z ∈ S, if τ z then lam z else 1) = ∏ z ∈ S, if τ₁ z then lam z else 1 :=
      Finset.prod_congr rfl fun z hz => by rw [hτ_S z hz]
    have hR2 : (∏ z ∈ R, if τ z then lam z else 1) = ∏ z ∈ R, if τ₂ z then lam z else 1 :=
      Finset.prod_congr rfl fun z hz => by rw [hτ_R z hz]
    have hBσ : (∏ z ∈ B₁, if τ z then lam z else 1) = ∏ z ∈ B₁, if σ z then lam z else 1 :=
      Finset.prod_congr rfl fun z hz => by rw [hτ_B z hz]
    have hR1 : (∏ z ∈ R, if τ₁ z then lam z else 1) = ∏ z ∈ R, if σ z then lam z else 1 :=
      Finset.prod_congr rfl fun z hz => by rw [h1 z (Finset.disjoint_right.1 hSR_disj hz)]
    have hB1' : (∏ z ∈ B₁, if τ₁ z then lam z else 1) = ∏ z ∈ B₁, if σ z then lam z else 1 :=
      Finset.prod_congr rfl fun z hz => by rw [h1 z (Finset.disjoint_right.1 hSB_disj hz)]
    have hS2 : (∏ z ∈ S, if τ₂ z then lam z else 1) = ∏ z ∈ S, if σ z then lam z else 1 :=
      Finset.prod_congr rfl fun z hz => by rw [h2 z (Finset.disjoint_left.1 hSR_disj hz)]
    have hB2' : (∏ z ∈ B₁, if τ₂ z then lam z else 1) = ∏ z ∈ B₁, if σ z then lam z else 1 :=
      Finset.prod_congr rfl fun z hz => by rw [h2 z (Finset.disjoint_right.1 hRB_disj hz)]
    unfold SCProb.hcWeight
    by_cases hτi : IsIndep G (SCProb.occSet τ)
    · obtain ⟨hi1, hi2⟩ := hind_iff.1 hτi
      simp only [hτi, hindσ, hi1, hi2, ↓reduceIte, hprod_split]
      rw [hS1, hR2, hBσ, hR1, hB1', hS2, hB2']
      ring
    · have hnot : ¬ (IsIndep G (SCProb.occSet τ₁) ∧ IsIndep G (SCProb.occSet τ₂)) :=
        fun h => hτi (hind_iff.2 h)
      simp only [hτi, ↓reduceIte, zero_mul]
      by_cases hi1 : IsIndep G (SCProb.occSet τ₁)
      · have hi2 : ¬ IsIndep G (SCProb.occSet τ₂) := fun h => hnot ⟨hi1, h⟩
        simp [hi1, hi2]
      · simp [hi1]
  -- Bijection `FS ×ˢ FR ≃ FB` via `combine`
  have hsum_FB : ∀ g : (V → Bool) → ℝ,
      ∑ τ ∈ FB, g τ = ∑ τ₁ ∈ FS, ∑ τ₂ ∈ FR, g (combine τ₁ τ₂) := by
    intro g
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun p => combine p.1 p.2)
      (fun τ => (fun v => if v ∈ S then τ v else σ v, fun v => if v ∈ R then τ v else σ v))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨τ₁, τ₂⟩ hp
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      rw [mem_filter]
      refine ⟨mem_univ _, fun z hz => ?_⟩
      have hzS : z ∉ S := Finset.disjoint_right.1 hSB_disj hz
      have hzR : z ∉ R := Finset.disjoint_right.1 hRB_disj hz
      simp only [combine, if_neg hzS]
      exact (mem_filter.1 h2).2 z (mem_sdiff.2 ⟨mem_univ z, hzR⟩)
    · intro τ hτ
      rw [mem_product, mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, fun z hz => by simp [(mem_sdiff.1 hz).2]⟩,
        ⟨mem_univ _, fun z hz => by simp [(mem_sdiff.1 hz).2]⟩⟩
    · rintro ⟨τ₁, τ₂⟩ hp
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      ext v
      · by_cases hv : v ∈ S
        · simp [combine, hv]
        · simp only [combine, hv, ↓reduceIte]
          exact ((mem_filter.1 h1).2 v (mem_sdiff.2 ⟨mem_univ v, hv⟩)).symm
      · by_cases hv : v ∈ R
        · have hvS : v ∉ S := Finset.disjoint_right.1 hSR_disj hv
          simp [combine, hv, hvS]
        · simp only [combine, hv, ↓reduceIte]
          exact ((mem_filter.1 h2).2 v (mem_sdiff.2 ⟨mem_univ v, hv⟩)).symm
    · intro τ hτ
      funext v
      by_cases hvS : v ∈ S
      · simp [combine, hvS]
      · by_cases hvR : v ∈ R
        · simp [combine, hvS, hvR]
        · have hvB : v ∈ B₁ := by
            by_contra h
            exact hvR (mem_sdiff.2 ⟨mem_univ v, fun hu => by
              rcases mem_union.1 hu with h1 | h2
              · exact hvS h1
              · exact h h2⟩)
          simp [combine, hvS, hvR, (mem_filter.1 hτ).2 v hvB]
    · intro _ _; rfl
  -- Compute `piB` and `pst`
  unfold piB pst
  rw [hupd, hcondE_wt (univ \ S) (SCCutsPre.occB cur), hcondE_wt B₁ (SCCutsPre.occB cur)]
  set Wσ := SCProb.hcWeight G lam σ
  set SR := ∑ τ₂ ∈ FR, SCProb.hcWeight G lam τ₂
  have hSR_pos : 0 < SR := by
    have hσFR : σ ∈ FR := mem_filter.2 ⟨mem_univ _, fun _ _ => rfl⟩
    calc (0 : ℝ) < Wσ := hWpos
      _ ≤ SR := Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) hσFR
  have hnumB : (∑ τ ∈ FB, SCProb.hcWeight G lam τ * SCCutsPre.occB cur τ) * Wσ =
      (∑ τ₁ ∈ FS, SCProb.hcWeight G lam τ₁ * SCCutsPre.occB cur τ₁) * SR := by
    rw [Finset.sum_mul, hsum_FB]
    calc ∑ τ₁ ∈ FS, ∑ τ₂ ∈ FR, SCProb.hcWeight G lam (combine τ₁ τ₂) * SCCutsPre.occB cur (combine τ₁ τ₂) * Wσ
        = ∑ τ₁ ∈ FS, ∑ τ₂ ∈ FR, (SCProb.hcWeight G lam τ₁ * SCCutsPre.occB cur τ₁) * SCProb.hcWeight G lam τ₂ := by
          refine Finset.sum_congr rfl fun τ₁ hτ1 => Finset.sum_congr rfl fun τ₂ hτ2 => ?_
          have hocc : SCCutsPre.occB cur (combine τ₁ τ₂) = SCCutsPre.occB cur τ₁ := by
            simp [SCCutsPre.occB, combine, hcur]
          rw [hocc]
          calc SCProb.hcWeight G lam (combine τ₁ τ₂) * SCCutsPre.occB cur τ₁ * Wσ
              = (SCProb.hcWeight G lam (combine τ₁ τ₂) * Wσ) * SCCutsPre.occB cur τ₁ := by ring
            _ = (SCProb.hcWeight G lam τ₁ * SCProb.hcWeight G lam τ₂) * SCCutsPre.occB cur τ₁ := by
                rw [hWfac τ₁ hτ1 τ₂ hτ2]
            _ = _ := by ring
      _ = (∑ τ₁ ∈ FS, SCProb.hcWeight G lam τ₁ * SCCutsPre.occB cur τ₁) * SR := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun τ₁ _ => (Finset.mul_sum _ _ _).symm
  have hdenB : (∑ τ ∈ FB, SCProb.hcWeight G lam τ) * Wσ =
      (∑ τ₁ ∈ FS, SCProb.hcWeight G lam τ₁) * SR := by
    rw [Finset.sum_mul, hsum_FB]
    calc ∑ τ₁ ∈ FS, ∑ τ₂ ∈ FR, SCProb.hcWeight G lam (combine τ₁ τ₂) * Wσ
        = ∑ τ₁ ∈ FS, ∑ τ₂ ∈ FR, SCProb.hcWeight G lam τ₁ * SCProb.hcWeight G lam τ₂ :=
          Finset.sum_congr rfl fun τ₁ hτ1 => Finset.sum_congr rfl fun τ₂ hτ2 => hWfac τ₁ hτ1 τ₂ hτ2
      _ = (∑ τ₁ ∈ FS, SCProb.hcWeight G lam τ₁) * SR := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun τ₁ _ => (Finset.mul_sum _ _ _).symm
  have hdenS_pos : 0 < ∑ τ₁ ∈ FS, SCProb.hcWeight G lam τ₁ := by
    have hσFS : σ ∈ FS := mem_filter.2 ⟨mem_univ _, fun _ _ => rfl⟩
    calc (0 : ℝ) < Wσ := hWpos
      _ ≤ ∑ τ₁ ∈ FS, SCProb.hcWeight G lam τ₁ :=
        Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) hσFS
  have hdenB_pos : 0 < ∑ τ ∈ FB, SCProb.hcWeight G lam τ := by
    have hσFB : σ ∈ FB := mem_filter.2 ⟨mem_univ _, fun _ _ => rfl⟩
    calc (0 : ℝ) < Wσ := hWpos
      _ ≤ ∑ τ ∈ FB, SCProb.hcWeight G lam τ :=
        Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) hσFB
  rw [div_eq_div_iff hdenS_pos.ne' hdenB_pos.ne']
  have hmul : (∑ τ₁ ∈ FS, SCProb.hcWeight G lam τ₁ * SCCutsPre.occB cur τ₁) *
      ((∑ τ ∈ FB, SCProb.hcWeight G lam τ) * Wσ) =
      ((∑ τ ∈ FB, SCProb.hcWeight G lam τ * SCCutsPre.occB cur τ) * Wσ) *
        (∑ τ₁ ∈ FS, SCProb.hcWeight G lam τ₁) := by
    rw [hdenB, hnumB]; ring
  exact mul_right_cancel₀ hWpos.ne' (by linarith)

end hc_markov

/-! ## Section 6: Batch-level `(H1)`/`(J11)` unrolling and last-ball identity -/

section batch_identities

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Pure algebraic unrolling for `batches.md:180`. -/
private lemma zCoef_unroll_alg {l : ℕ} (hl : 1 ≤ l) (s : ℝ) (p Z δ : ℕ → ℝ)
    (hrec : ∀ i, 1 ≤ i → i < l → δ i = -Z i - p i * δ (i - 1)) :
    Z l - (s - p l) * δ (l - 1) =
      (∑ i ∈ Icc 1 l, (if i = l then (1 : ℝ) else
        (if i = 0 then -1 else 1) * (s - p l) * ∏ r ∈ Ioo i l, (-p r)) * Z i) +
      ((-1 : ℝ) * (s - p l) * ∏ r ∈ Ioo 0 l, (-p r)) * δ 0 := by
  have hstep : ∀ m ≤ l - 1,
      -δ (l - 1) = (∑ i ∈ Icc (l - m) (l - 1), (∏ r ∈ Ioo i l, (-p r)) * Z i) -
        (∏ r ∈ Ioo (l - 1 - m) l, (-p r)) * δ (l - 1 - m) := by
    intro m hm
    induction m with
    | zero =>
      have h1 : Icc (l - 0) (l - 1) = ∅ := by
        ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
      have h2 : Ioo (l - 1 - 0) l = ∅ := by
        ext x; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [h1, h2]
      simp
    | succ m ih =>
      have hih := ih (by omega)
      set j := l - 1 - m with hj_def
      have hj1 : 1 ≤ j := by omega
      have hjl : j < l := by omega
      have hlm1 : l - (m + 1) = j := by omega
      have hlm0 : l - m = j + 1 := by omega
      have hjm1 : l - 1 - (m + 1) = j - 1 := by omega
      have hIcc : Icc j (l - 1) = insert j (Icc (j + 1) (l - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hj_not_Icc : j ∉ Icc (j + 1) (l - 1) := by simp only [mem_Icc]; omega
      have hIoo : Ioo (j - 1) l = insert j (Ioo j l) := by
        ext x; simp only [mem_Ioo, mem_insert]; omega
      have hj_not_Ioo : j ∉ Ioo j l := by simp only [mem_Ioo]; omega
      rw [hlm1, hjm1, hIcc, Finset.sum_insert hj_not_Icc, hIoo, Finset.prod_insert hj_not_Ioo]
      rw [hlm0] at hih
      rw [hih, hrec j hj1 hjl]
      ring
  have hfull := hstep (l - 1) le_rfl
  rw [show l - (l - 1) = 1 by omega, show l - 1 - (l - 1) = 0 by omega] at hfull
  have hIcc_top : Icc 1 l = insert l (Icc 1 (l - 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hl_not : l ∉ Icc 1 (l - 1) := by simp only [mem_Icc]; omega
  rw [hIcc_top, Finset.sum_insert hl_not]
  simp only [↓reduceIte, one_mul]
  have hsum_congr : ∑ i ∈ Icc 1 (l - 1),
        (if i = l then (1 : ℝ) else
          (if i = 0 then -1 else 1) * (s - p l) * ∏ r ∈ Ioo i l, (-p r)) * Z i =
      (s - p l) * ∑ i ∈ Icc 1 (l - 1), (∏ r ∈ Ioo i l, (-p r)) * Z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_Icc.1 hi
    have hne_l : i ≠ l := by omega
    have hne_0 : i ≠ 0 := by omega
    simp only [hne_l, hne_0, ↓reduceIte]
    ring
  rw [hsum_congr]
  have hmul : (s - p l) * (-δ (l - 1)) =
      (s - p l) * (∑ i ∈ Icc 1 (l - 1), (∏ r ∈ Ioo i l, (-p r)) * Z i) -
      (s - p l) * ((∏ r ∈ Ioo 0 l, (-p r)) * δ 0) := by
    rw [hfull]; ring
  linarith

/-- Endpoint centered difference `Y_{u'} − π Y_{u'}` expressed via `zCoef`, `Z_i`, and `δ_0`. -/
private lemma end_diff_eq_zCoef_sum {lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo) (hR : 1 ≤ R)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {u' : List V} (hu' : u' ∈ extSet G a₀ x u (batAt R θ k).len)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    let t := (batAt R θ k).start
    let l := (batAt R θ k).len
    let I := bInt G R θ a₀ x u k
    let μ := SCProb.hcMu G lam
    SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ -
      piB μ I (SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l))) σ =
    (∑ i ∈ Icc 1 l, zCoef G lam I a₀ x u' t l i σ *
      (pst μ I (vtx x u' (t + i - 1)) (vtx x u' (t + i)) σ *
          (1 - SCCutsPre.occB (vtx x u' (t + i - 1)) σ) -
        SCCutsPre.occB (vtx x u' (t + i)) σ)) +
    zCoef G lam I a₀ x u' t l 0 σ *
      (SCCutsPre.occB (vtx x u t) σ - piB μ I (SCCutsPre.occB (vtx x u t)) σ) := by
  intro t l I μ
  have hlam : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hμ0 : ∀ τ, 0 ≤ μ τ := (SCProb.hcMu_prob G lam hlam).1
  have hbk := batAt_bounds hR hθ hk
  have hl1 : 1 ≤ l := hbk.1
  have hulen : u.length = t + 1 := ((mem_rtPre_iff G).1 hu).2.2.2.1
  obtain ⟨hu'_rt, hpre_u⟩ := (mem_extSet_iff G).1 hu'
  have hu'_rt' : u' ∈ rtPre G a₀ x (t + l) := by simpa [hulen] using hu'_rt
  have hu'len : u'.length = t + l + 1 := ((mem_rtPre_iff G).1 hu'_rt').2.2.2.1
  have hprd_end : prd a₀ u' (t + l) = vtx x u' (t + l - 1) :=
    prd_eq_vtx_sub_one (by omega) (by omega)
  -- Define sequences `p`, `Z`, `δ` along `u'`
  let p : ℕ → ℝ := fun i => pst μ I (vtx x u' (t + i - 1)) (vtx x u' (t + i)) σ
  let Z : ℕ → ℝ := fun i =>
    p i * (1 - SCCutsPre.occB (vtx x u' (t + i - 1)) σ) - SCCutsPre.occB (vtx x u' (t + i)) σ
  let δ : ℕ → ℝ := fun i =>
    SCCutsPre.occB (vtx x u' (t + i)) σ - piB μ I (SCCutsPre.occB (vtx x u' (t + i))) σ
  -- For every `1 ≤ i ≤ l`, `π σ_{w_i} = p_i * (1 - π σ_{w_{i-1}})`
  have hpi_step : ∀ i, 1 ≤ i → i ≤ l →
      piB μ I (SCCutsPre.occB (vtx x u' (t + i))) σ =
        p i * (1 - piB μ I (SCCutsPre.occB (vtx x u' (t + i - 1))) σ) := by
    intro i hi1 hil
    have htake_mem : u'.take (t + i + 1) ∈ extSet G a₀ x u i := by
      have hs := extSet_prefix_filter_eq_singleton G hu hil hu'
      have hmem : u'.take (t + i + 1) ∈ (extSet G a₀ x u i).filter (fun w => w <+: u') := by
        rw [hs]; exact mem_singleton_self _
      exact (mem_filter.1 hmem).1
    have hsub := desc_subtree_props G d hR hθ hrow.dart hk hu hlive hi1 hil htake_mem
    have htlen : (u'.take (t + i + 1)).length = t + i + 1 := by
      rw [List.length_take, hu'len]; omega
    have hpar_eq : vtx x (u'.take (t + i + 1)) (t + i - 1) = vtx x u' (t + i - 1) :=
      (vtx_of_prefix (List.take_prefix _ _) (by omega)).symm
    have hcur_eq : vtx x (u'.take (t + i + 1)) (t + i) = vtx x u' (t + i) :=
      (vtx_of_prefix (List.take_prefix _ _) (by omega)).symm
    have hadj_i : G.Adj (vtx x u' (t + i - 1)) (vtx x u' (t + i)) := by
      rw [← hpar_eq, ← hcur_eq]; exact hsub.1
    have hpar_I : vtx x u' (t + i - 1) ∈ I := by
      rw [← hpar_eq]; exact hsub.2.2.1
    exact piB_occB_adj_mem G hlam I hadj_i hpar_I hσ
  -- Step 1: `Y_{u'} - π Y_{u'} = Z l - (s - p l) * δ (l - 1)`
  set s := SCCutsPre.sRow μ (vtx x u' (t + l - 1)) (vtx x u' (t + l))
  have hYdiff : SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ -
      piB μ I (SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l))) σ =
      Z l - (s - p l) * δ (l - 1) := by
    rw [hprd_end]
    have hpiY : piB μ I (SCCutsPre.Yrow μ (vtx x u' (t + l - 1)) (vtx x u' (t + l))) σ =
        s * (1 - piB μ I (SCCutsPre.occB (vtx x u' (t + l - 1))) σ) -
        piB μ I (SCCutsPre.occB (vtx x u' (t + l))) σ := by
      unfold SCCutsPre.Yrow
      rw [piB_sub, piB_const_mul, piB_sub, piB_const hμ0 I 1 hσ]
    rw [hpiY, hpi_step l hl1 le_rfl]
    unfold SCCutsPre.Yrow
    have hidx : t + (l - 1) = t + l - 1 := by omega
    simp only [Z, δ, s, hidx]
    ring
  -- Step 2: recursion for `δ i` (`1 ≤ i < l`)
  have hrec : ∀ i, 1 ≤ i → i < l → δ i = -Z i - p i * δ (i - 1) := by
    intro i hi1 hil
    have hpi := hpi_step i hi1 (le_of_lt hil)
    have hidx : t + (i - 1) = t + i - 1 := by omega
    simp only [δ, Z, hidx]
    rw [hpi]
    ring
  -- Step 3: apply `zCoef_unroll_alg`
  have halg := zCoef_unroll_alg hl1 s p Z δ hrec
  rw [hYdiff, halg]
  have hv0 : vtx x u' (t + 0) = vtx x u t := by
    rw [Nat.add_zero]; exact vtx_of_prefix hpre_u (by omega)
  have hδ0 : δ 0 = SCCutsPre.occB (vtx x u t) σ - piB μ I (SCCutsPre.occB (vtx x u t)) σ := by
    simp only [δ, hv0]
  have hz0 : zCoef G lam I a₀ x u' t l 0 σ =
      (-1 : ℝ) * (s - p l) * ∏ r ∈ Ioo 0 l, (-p r) := by
    unfold zCoef
    have h0l : (0 : ℕ) ≠ l := by omega
    simp only [h0l, ↓reduceIte, s, p, μ]
  rw [hδ0, hz0]
  congr 1

/-- Summing `liftG (bInt k) x (fieldBat k) * hbRes` over all simple paths from `x` reproduces
the two centered-difference terms of `(J5)` multiplied by `multB`. -/
private lemma sum_liftG_fieldBat {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo) (hR : 1 ≤ R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) (hB : HbBridgePosStmt d)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    ∑ γ ∈ Walks.pfrom G x,
      liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ *
        SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ =
    multB G d lam R θ a₀ x u k σ *
      (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
          (vtx x u (batAt R θ k).start) σ -
        piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
          (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
            (vtx x u (batAt R θ k).start)) σ) +
    ∑ u' ∈ extSet G a₀ x u (batAt R θ k).len,
      cEnd G d lam R θ a₀ x u u' k σ *
        (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
            (vtx x u' ((batAt R θ k).start + (batAt R θ k).len)) σ -
          piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
            (SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u' ((batAt R θ k).start + (batAt R θ k).len))
              (vtx x u' ((batAt R θ k).start + (batAt R θ k).len))) σ) := by
  set t := (batAt R θ k).start
  set l := (batAt R θ k).len
  set T := (batAt R θ k).dep
  set p₀ := prd a₀ u t
  set v₀ := vtx x u t
  set I := bInt G R θ a₀ x u k
  set M := multB G d lam R θ a₀ x u k σ
  set μ := SCProb.hcMu G lam
  have hlam : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hμ0 : ∀ τ, 0 ≤ μ τ := (SCProb.hcMu_prob G lam hlam).1
  have hbk := batAt_bounds hR hθ hk
  have hadj0 : G.Adj p₀ v₀ := prd_adj_vtx_of_rtPre G hrow.dart hu le_rfl
  -- Tree structure of `I` rooted at `x` and rerooted at `v₀`
  have hok_chk := (liveAt_iff_okBef_and_chkAt G d c0 W O R θ a₀ x u k).1 hlive
  have hret_k := okBef_retInv_ind G d hR hθ hrow.dart (le_of_lt hk) le_rfl hu hok_chk.1 k le_rfl
  have hI_tree_x : IsTree G I x :=
    isTree_bInt_of_retInv G d hR hθ hrow.dart hk le_rfl hu hret_k hok_chk.2
  have hv0_I : v₀ ∈ I := by
    refine mem_union_right _ ?_
    simp only [fwdSet, mem_biUnion, mem_range, mem_image]
    exact ⟨0, by omega, [p₀, v₀], fwdPaths_zero G hadj0, rfl⟩
  have hI_tree_v0 : IsTree G I v₀ := isTree_reroot G hI_tree_x hv0_I
  have hI_reg : TreeReg G d lamLo lam I v₀ :=
    ⟨hI_tree_v0.1, hI_tree_v0.2.1, hI_tree_v0.2.2, fun y _ => hrow.lam_ok y⟩
  -- Collapse `pfrom` sum to `ζ ∈ I`
  rw [sum_pfrom_liftG_eq_sum G hI_tree_x _ (fun ζ => SCProb.hbRes μ ζ σ)]
  -- Split `fieldBat` into its three summands
  have hsplit : ∑ ζ ∈ I, fieldBat G d sl P lam R θ a₀ x u k σ ζ * SCProb.hbRes μ ζ σ =
      (-M * 2 * ∑ ζ ∈ I, hbField G d sl P lam I v₀ (1 / 2)
          (fun y => if y = p₀ then SCCutsPre.sRow μ p₀ v₀ / 2 else 0) σ ζ * SCProb.hbRes μ ζ σ) +
      (∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i,
        dW G d lam R θ a₀ x u w k σ *
          (-(1 - SCCutsPre.occB (vtx x w (t + i - 1)) σ)) *
          ∑ ζ ∈ I, hbField G d sl P lam
            (fwdSet G (vtx x w (t + i - 1)) (vtx x w (t + i)) (T - i))
            (vtx x w (t + i)) 1 (fun _ => 0) σ ζ * SCProb.hbRes μ ζ σ) +
      (dRoot G d lam R θ a₀ x u k σ *
        ∑ ζ ∈ I, hbField G d sl P lam I v₀ 1 (fun _ => 0) σ ζ * SCProb.hbRes μ ζ σ) := by
    unfold fieldBat
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ζ _ => by ring
      · simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ζ _ => by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ζ _ => by ring
  rw [hsplit]
  -- Part 1: starting difference via `hB` on `(I, v₀)`
  have hpart1 : -M * 2 * ∑ ζ ∈ I, hbField G d sl P lam I v₀ (1 / 2)
        (fun y => if y = p₀ then SCCutsPre.sRow μ p₀ v₀ / 2 else 0) σ ζ * SCProb.hbRes μ ζ σ =
      M * (SCCutsPre.Yrow μ p₀ v₀ σ - piB μ I (SCCutsPre.Yrow μ p₀ v₀) σ) := by
    set wv : V → ℝ := fun y => if y = p₀ then SCCutsPre.sRow μ p₀ v₀ / 2 else 0
    have hwv_adj : ∀ y, wv y ≠ 0 → G.Adj v₀ y := by
      intro y hy
      by_cases h : y = p₀
      · subst h; exact hadj0.symm
      · exact absurd (by simp [wv, h]) hy
    have hs_mem := sRow_mem G hlam hadj0
    have hwv_norm : |(1 : ℝ) / 2| + ∑ y, |wv y| ≤ 1 := by
      have hsum_wv : ∑ y, |wv y| = |SCCutsPre.sRow μ p₀ v₀ / 2| := by
        simp only [wv, apply_ite abs, abs_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      rw [hsum_wv, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (by linarith [hs_mem.1] : (0 : ℝ) ≤ SCCutsPre.sRow μ p₀ v₀ / 2)]
      linarith [hs_mem.2]
    have hrep := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam I v₀ hI_reg (1 / 2) wv hwv_adj hwv_norm).1 σ hσ
    rw [← hrep]
    have hobs : ∀ τ, (1 / 2 : ℝ) * SCCutsPre.occB v₀ τ + ∑ y, wv y * SCCutsPre.occB y τ =
        (SCCutsPre.sRow μ p₀ v₀ - SCCutsPre.Yrow μ p₀ v₀ τ) / 2 := by
      intro τ
      have hsum_y : ∑ y, wv y * SCCutsPre.occB y τ = (SCCutsPre.sRow μ p₀ v₀ / 2) * SCCutsPre.occB p₀ τ := by
        simp [wv]
      rw [hsum_y]; unfold SCCutsPre.Yrow; ring
    have hobs_fun : (fun τ => (1 / 2 : ℝ) * SCCutsPre.occB v₀ τ + ∑ y, wv y * SCCutsPre.occB y τ) =
        (fun τ => (1 / 2 : ℝ) * (SCCutsPre.sRow μ p₀ v₀ - SCCutsPre.Yrow μ p₀ v₀ τ)) := by
      funext τ; rw [hobs τ]; ring
    rw [hobs σ, hobs_fun, piB_const_mul, piB_sub, piB_const hμ0 I (SCCutsPre.sRow μ p₀ v₀) hσ]
    ring
  -- Part 2: descendant differences via `hB` on `S_w`, spatial Markov, and prefix swap
  have hpart2 : ∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i,
        dW G d lam R θ a₀ x u w k σ *
          (-(1 - SCCutsPre.occB (vtx x w (t + i - 1)) σ)) *
          ∑ ζ ∈ I, hbField G d sl P lam
            (fwdSet G (vtx x w (t + i - 1)) (vtx x w (t + i)) (T - i))
            (vtx x w (t + i)) 1 (fun _ => 0) σ ζ * SCProb.hbRes μ ζ σ =
      ∑ u' ∈ extSet G a₀ x u l, cEnd G d lam R θ a₀ x u u' k σ *
        ∑ i ∈ Icc 1 l, zCoef G lam I a₀ x u' t l i σ *
          (pst μ I (vtx x u' (t + i - 1)) (vtx x u' (t + i)) σ *
              (1 - SCCutsPre.occB (vtx x u' (t + i - 1)) σ) -
            SCCutsPre.occB (vtx x u' (t + i)) σ) := by
    have hinner : ∀ i ∈ Icc 1 l, ∀ w ∈ extSet G a₀ x u i,
        (-(1 - SCCutsPre.occB (vtx x w (t + i - 1)) σ)) *
          ∑ ζ ∈ I, hbField G d sl P lam
            (fwdSet G (vtx x w (t + i - 1)) (vtx x w (t + i)) (T - i))
            (vtx x w (t + i)) 1 (fun _ => 0) σ ζ * SCProb.hbRes μ ζ σ =
        pst μ I (vtx x w (t + i - 1)) (vtx x w (t + i)) σ *
            (1 - SCCutsPre.occB (vtx x w (t + i - 1)) σ) -
          SCCutsPre.occB (vtx x w (t + i)) σ := by
      intro i hi w hw
      obtain ⟨hi1, hil⟩ := mem_Icc.1 hi
      set par := vtx x w (t + i - 1)
      set cur := vtx x w (t + i)
      set S := fwdSet G par cur (T - i)
      obtain ⟨hadj_w, hS_sub_I, hpar_I, hpar_not_S, hcur_S, hS_tree, hsep⟩ :=
        desc_subtree_props G d hR hθ hrow.dart hk hu hlive hi1 hil hw
      have hS_reg : TreeReg G d lamLo lam S cur :=
        ⟨hS_tree.1, hS_tree.2.1, hS_tree.2.2, fun y _ => hrow.lam_ok y⟩
      rw [sum_hbField_subset G d hS_sub_I sl P lam cur 1 (fun _ => 0) σ (fun ζ => SCProb.hbRes μ ζ σ)]
      have hrep := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam S cur hS_reg 1 (fun _ => 0)
        (fun _ h => absurd rfl h) (by simp)).1 σ hσ
      simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero] at hrep
      rw [← hrep]
      cases hσpar : σ par
      · have hmarkov := piB_eq_pst_of_sep G hlam hS_sub_I hpar_I hpar_not_S hcur_S hsep hσ hσpar
        rw [hmarkov]
        simp [SCCutsPre.occB, hσpar]; rfl
      · have hσcur : σ cur = false := by
          cases hc : σ cur
          · rfl
          · exfalso
            have hz : μ σ = 0 := hcMu_eq_zero_of_adj G hadj_w hσpar hc
            linarith
        simp [SCCutsPre.occB, hσpar, hσcur]
    calc ∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i,
          dW G d lam R θ a₀ x u w k σ *
            (-(1 - SCCutsPre.occB (vtx x w (t + i - 1)) σ)) *
            ∑ ζ ∈ I, hbField G d sl P lam
              (fwdSet G (vtx x w (t + i - 1)) (vtx x w (t + i)) (T - i))
              (vtx x w (t + i)) 1 (fun _ => 0) σ ζ * SCProb.hbRes μ ζ σ
        = ∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i,
            (∑ u' ∈ (extSet G a₀ x u l).filter (fun u' => w <+: u'),
              cEnd G d lam R θ a₀ x u u' k σ * zCoef G lam I a₀ x u' t l i σ) *
            (pst μ I (vtx x w (t + i - 1)) (vtx x w (t + i)) σ *
                (1 - SCCutsPre.occB (vtx x w (t + i - 1)) σ) -
              SCCutsPre.occB (vtx x w (t + i)) σ) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun w hw => ?_
          rw [mul_assoc, hinner i hi w hw]
          congr 1
          unfold dW
          refine Finset.sum_congr rfl fun u' _ => ?_
          have hwlen : w.length = t + i + 1 := by
            have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
            have := ((mem_rtPre_iff G).1 ((mem_extSet_iff G).1 hw).1).2.2.2.1
            omega
          have hidx : w.length - 1 - t = i := by omega
          simp only [hidx, t, l, I]
      _ = ∑ i ∈ Icc 1 l, ∑ u' ∈ extSet G a₀ x u l,
            (cEnd G d lam R θ a₀ x u u' k σ * zCoef G lam I a₀ x u' t l i σ) *
            (pst μ I (vtx x u' (t + i - 1)) (vtx x u' (t + i)) σ *
                (1 - SCCutsPre.occB (vtx x u' (t + i - 1)) σ) -
              SCCutsPre.occB (vtx x u' (t + i)) σ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨hi1, hil⟩ := mem_Icc.1 hi
          rw [sum_extSet_prefix_swap G hu hil]
          refine Finset.sum_congr rfl fun u' hu' => ?_
          have hulen := ((mem_rtPre_iff G).1 hu).2.2.2.1
          have hu'len : u'.length = t + l + 1 := by
            have := ((mem_rtPre_iff G).1 ((mem_extSet_iff G).1 hu').1).2.2.2.1; omega
          have htlen : (u'.take (t + i + 1)).length = t + i + 1 := by
            rw [List.length_take, hu'len]; omega
          rw [vtx_of_prefix (List.take_prefix (t + i + 1) u') (by omega),
            vtx_of_prefix (List.take_prefix (t + i + 1) u') (by omega)]
      _ = ∑ u' ∈ extSet G a₀ x u l, cEnd G d lam R θ a₀ x u u' k σ *
            ∑ i ∈ Icc 1 l, zCoef G lam I a₀ x u' t l i σ *
              (pst μ I (vtx x u' (t + i - 1)) (vtx x u' (t + i)) σ *
                  (1 - SCCutsPre.occB (vtx x u' (t + i - 1)) σ) -
                SCCutsPre.occB (vtx x u' (t + i)) σ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  -- Part 3: kept centered root spin via `hB` on `(I, v₀)`
  have hpart3 : dRoot G d lam R θ a₀ x u k σ *
        ∑ ζ ∈ I, hbField G d sl P lam I v₀ 1 (fun _ => 0) σ ζ * SCProb.hbRes μ ζ σ =
      ∑ u' ∈ extSet G a₀ x u l, cEnd G d lam R θ a₀ x u u' k σ *
        (zCoef G lam I a₀ x u' t l 0 σ * (SCCutsPre.occB v₀ σ - piB μ I (SCCutsPre.occB v₀) σ)) := by
    have hrep := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam I v₀ hI_reg 1 (fun _ => 0)
      (fun _ h => absurd rfl h) (by simp)).1 σ hσ
    simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero] at hrep
    rw [← hrep]
    unfold dRoot
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u' _ => by ring
  -- Combine Parts 1, 2, 3 via `end_diff_eq_zCoef_sum`
  rw [hpart1, hpart2, hpart3, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [← mul_add, ← end_diff_eq_zCoef_sum G d hlo hR hrow hθ hk hu hlive hu' hσ]

/-- Last-ball identity: `J_K Y_end − Σ liftG (fieldFin) D_z = termFin_summand`. -/
private lemma sub_liftG_fieldFin {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo) (hR : 1 ≤ R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) (hB : HbBridgePosStmt d)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hok : okBef G d c0 W O R θ a₀ x u (nBat R θ))
    (hfin : chkFin G d c0 W O R θ a₀ x u)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    Jm G d lam R θ a₀ x u K σ *
        SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) σ -
      ∑ γ ∈ Walks.pfrom G x,
        liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x (fieldFin G d sl P lam R θ a₀ x u σ) γ *
          SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ =
    Jm G d lam R θ a₀ x u K σ * (1 - SCCutsPre.occB (prd a₀ u (totLen θ)) σ) *
      (SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) -
        pst (SCProb.hcMu G lam) (finInt G R θ a₀ x u) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) σ) := by
  set p := prd a₀ u (totLen θ)
  set v := vtx x u (totLen θ)
  set F := finInt G R θ a₀ x u
  set μ := SCProb.hcMu G lam
  have hlam : ∀ w, 0 ≤ lam w := fun w => by
    rcases hrow.lam_ok w with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hadj : G.Adj p v := prd_adj_vtx_of_rtPre G hrow.dart hu le_rfl
  obtain ⟨hF_tree, hU_tree, hp_not_F⟩ := isTree_last_ball G d hR hθ hrow.dart hu hok hfin
  have hF_reg : TreeReg G d lamLo lam F v :=
    ⟨hF_tree.1, hF_tree.2.1, hF_tree.2.2, fun y _ => hrow.lam_ok y⟩
  rw [sum_pfrom_liftG_eq_sum G hU_tree _ (fun ζ => SCProb.hbRes μ ζ σ)]
  have hfield : ∑ ζ ∈ u.toFinset ∪ F, fieldFin G d sl P lam R θ a₀ x u σ ζ * SCProb.hbRes μ ζ σ =
      -(Jm G d lam R θ a₀ x u K σ) *
        ∑ ζ ∈ F, hbField G d sl P lam F v 1 (fun _ => 0) σ ζ * SCProb.hbRes μ ζ σ := by
    unfold fieldFin
    rw [← sum_hbField_subset G d Finset.subset_union_right sl P lam v 1 (fun _ => 0) σ
      (fun ζ => SCProb.hbRes μ ζ σ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun ζ _ => by ring
  rw [hfield]
  have hrep := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam F v hF_reg 1 (fun _ => 0)
    (fun _ h => absurd rfl h) (by simp)).1 σ hσ
  simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero] at hrep
  rw [← hrep, piB_occB_adj_not_mem G hlam F hadj hp_not_F σ]
  unfold SCCutsPre.Yrow
  ring

end batch_identities

/-! ## Section 7: Per-parameter telescoping and main theorem `decomp_proof` -/

section telescoping

open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The active frontier sum at batch `k ≤ nBat R θ`. -/
private def Front {K NB : ℕ} (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ)
    (θ : RPar K NB) (a₀ x : V) (σ : V → Bool) (k : ℕ) : ℝ :=
  ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
    ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
      (if okBef G d c0 W O R θ a₀ x u k then
        multB G d lam R θ a₀ x u k σ *
          SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
            (vtx x u (batAt R θ k).start) σ else 0)

private lemma front_zero {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (lam : V → ℝ) (W : V → ℝ) (O : Finset V) {a₀ x : V} (hadj0 : G.Adj a₀ x) (σ : V → Bool) :
    Front G d lam c0 W O R θ a₀ x σ 0 = SCCutsPre.Yrow (SCProb.hcMu G lam) a₀ x σ := by
  unfold Front
  rw [batAt_start_zero R hR θ, rtPre_zero G hadj0, Finset.sum_singleton]
  have hok0 : okBef G d c0 W O R θ a₀ x [x] 0 := fun k' hk' => absurd hk' (Nat.not_lt_zero k')
  rw [if_pos hok0, multB_zero G d hc0 hc0h hR hθ lam a₀ x [x] σ]
  simp [prd, vtx]

private lemma front_step {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo)
    (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 1 ≤ R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) (hJ5 : J5Stmt d) (hB : HbBridgePosStmt d)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    Front G d lam c0 W O R θ a₀ x σ k - Front G d lam c0 W O R θ a₀ x σ (k + 1) =
      (∑ u ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
        (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then
          multB G d lam R θ a₀ x u k σ *
            SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
              (vtx x u (batAt R θ k).start) σ else 0)) +
      (∑ u ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
        (if liveAt G d c0 W O R θ a₀ x u k then
          ∑ γ ∈ Walks.pfrom G x,
            liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ *
              SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ else 0)) +
      (∑ u ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
        (if liveAt G d c0 W O R θ a₀ x u k then
          ∑ j ∈ range (batAt R θ k).len, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
            (multB G d lam R θ a₀ x u k σ *
              partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + j) σ *
              eStep G lam (prd a₀ u'' ((batAt R θ k).start + j))
                (vtx x u'' ((batAt R θ k).start + j)) *
              piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
                (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' ((batAt R θ k).start + j)) τ -
                  SCCutsPre.occB (vtx x u'' ((batAt R θ k).start + j)) τ) σ) else 0)) +
      (if (batAt R θ k).lastInBlk = true then
        ∑ u' ∈ rtPre G a₀ x (blkStart θ ((batAt R θ k).blk + 1)),
          ((d : ℝ)⁻¹) ^ (blkStart θ ((batAt R θ k).blk + 1)) *
            (if liveBlk G d c0 W O R θ a₀ x u' (batAt R θ k).blk then
              Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
                SCCutsPre.Yrow (SCProb.hcMu G lam)
                  (prd a₀ u' (blkStart θ ((batAt R θ k).blk + 1)))
                  (vtx x u' (blkStart θ ((batAt R θ k).blk + 1))) σ else 0)
      else 0) := by
  classical
  set t := (batAt R θ k).start
  set l := (batAt R θ k).len
  set μ := SCProb.hcMu G lam
  have hst_succ : t + l = (batAt R θ (k + 1)).start := batAt_start_add_len R hR θ hk
  -- Step 1: split `Front k` into failed check at `k` and live at `k`
  have hsplit_k : Front G d lam c0 W O R θ a₀ x σ k =
      (∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t *
        (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then
          multB G d lam R θ a₀ x u k σ * SCCutsPre.Yrow μ (prd a₀ u t) (vtx x u t) σ else 0)) +
      (∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t *
        (if liveAt G d c0 W O R θ a₀ x u k then
          multB G d lam R θ a₀ x u k σ * SCCutsPre.Yrow μ (prd a₀ u t) (vtx x u t) σ else 0)) := by
    unfold Front
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [liveAt_iff_okBef_and_chkAt]
    by_cases h1 : okBef G d c0 W O R θ a₀ x u k <;> by_cases h2 : chkAt G d c0 W O R θ a₀ x u k
    all_goals simp [h1, h2, t, μ]
  -- Step 2: expand each live `(u, k)` via `[J5]` and `sum_liftG_fieldBat`
  have hlive_expand :
      (∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t *
        (if liveAt G d c0 W O R θ a₀ x u k then
          multB G d lam R θ a₀ x u k σ * SCCutsPre.Yrow μ (prd a₀ u t) (vtx x u t) σ else 0)) =
      (∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t *
        (if liveAt G d c0 W O R θ a₀ x u k then
          ∑ γ ∈ Walks.pfrom G x,
            liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ *
              SCProb.hbRes μ (γ.getLastD x) σ else 0)) +
      (∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t *
        (if liveAt G d c0 W O R θ a₀ x u k then
          ∑ j ∈ range l, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
            (multB G d lam R θ a₀ x u k σ *
              partP G d lam R θ a₀ x u'' t (t + j) σ *
              eStep G lam (prd a₀ u'' (t + j)) (vtx x u'' (t + j)) *
              piB μ (bInt G R θ a₀ x u k)
                (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' (t + j)) τ -
                  SCCutsPre.occB (vtx x u'' (t + j)) τ) σ) else 0)) +
      (∑ u ∈ rtPre G a₀ x t, ∑ u' ∈ extSet G a₀ x u l,
        ((d : ℝ)⁻¹) ^ (t + l) *
          (if liveAt G d c0 W O R θ a₀ x u k then
            multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' t (t + l) σ *
              SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
    · simp only [hlive, ↓reduceIte]
      have hj5 := hJ5 lamLo Cb c0 K hlo V G hdeg lam O W a₀ x hrow R hR θ hθ k hk u hu hlive σ hσ
      have hhb := sum_liftG_fieldBat G d hlo hR hdeg sl P hP hB hrow hθ hk hu hlive hσ
      set M := multB G d lam R θ a₀ x u k σ
      have hj5_mul : M * SCCutsPre.Yrow μ (prd a₀ u t) (vtx x u t) σ =
          (∑ γ ∈ Walks.pfrom G x,
            liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ *
              SCProb.hbRes μ (γ.getLastD x) σ) +
          (∑ j ∈ range l, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
            (M * partP G d lam R θ a₀ x u'' t (t + j) σ *
              eStep G lam (prd a₀ u'' (t + j)) (vtx x u'' (t + j)) *
              piB μ (bInt G R θ a₀ x u k)
                (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' (t + j)) τ -
                  SCCutsPre.occB (vtx x u'' (t + j)) τ) σ)) +
          (∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
            (M * partP G d lam R θ a₀ x u' t (t + l) σ *
              SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ)) := by
        have hM_end : M * (∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
              partP G d lam R θ a₀ x u' t (t + l) σ *
              (SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ -
                piB μ (bInt G R θ a₀ x u k)
                  (SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l))) σ)) =
            -(∑ u' ∈ extSet G a₀ x u l, cEnd G d lam R θ a₀ x u u' k σ *
              (SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ -
                piB μ (bInt G R θ a₀ x u k)
                  (SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l))) σ)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u' _ => ?_
          unfold cEnd; ring
        have hM_cont : M * (∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
              partP G d lam R θ a₀ x u' t (t + l) σ *
              SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ) =
            ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
              (M * partP G d lam R θ a₀ x u' t (t + l) σ *
                SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u' _ => by ring
        have hM_res : M * (∑ j ∈ range l, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
              partP G d lam R θ a₀ x u'' t (t + j) σ *
              eStep G lam (prd a₀ u'' (t + j)) (vtx x u'' (t + j)) *
              piB μ (bInt G R θ a₀ x u k)
                (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' (t + j)) τ -
                  SCCutsPre.occB (vtx x u'' (t + j)) τ) σ) =
            ∑ j ∈ range l, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
              (M * partP G d lam R θ a₀ x u'' t (t + j) σ *
                eStep G lam (prd a₀ u'' (t + j)) (vtx x u'' (t + j)) *
                piB μ (bInt G R θ a₀ x u k)
                  (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' (t + j)) τ -
                    SCCutsPre.occB (vtx x u'' (t + j)) τ) σ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u'' _ => by ring
        have hmul : M * SCCutsPre.Yrow μ (prd a₀ u t) (vtx x u t) σ =
            M * (SCCutsPre.Yrow μ (prd a₀ u t) (vtx x u t) σ -
              piB μ (bInt G R θ a₀ x u k) (SCCutsPre.Yrow μ (prd a₀ u t) (vtx x u t)) σ) +
            M * (∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
              partP G d lam R θ a₀ x u' t (t + l) σ *
              SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ) -
            M * (∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
              partP G d lam R θ a₀ x u' t (t + l) σ *
              (SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ -
                piB μ (bInt G R θ a₀ x u k)
                  (SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l))) σ)) +
            M * (∑ j ∈ range l, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
              partP G d lam R θ a₀ x u'' t (t + j) σ *
              eStep G lam (prd a₀ u'' (t + j)) (vtx x u'' (t + j)) *
              piB μ (bInt G R θ a₀ x u k)
                (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' (t + j)) τ -
                  SCCutsPre.occB (vtx x u'' (t + j)) τ) σ) := by
          dsimp only [t, l, μ]
          calc M * SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
                  (vtx x u (batAt R θ k).start) σ
              = M * _ := congrArg (M * ·) hj5
            _ = _ := by ring
        rw [hM_end, hM_cont, hM_res] at hmul
        dsimp only [t, l, μ] at hhb ⊢
        linarith
      rw [hj5_mul, mul_add, mul_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [pow_add]; ring
    · simp [hlive]
  -- Step 3: reindex continuation sum to `rtPre (t + l)` and split by `lastInBlk`
  have hcont :
      (∑ u ∈ rtPre G a₀ x t, ∑ u' ∈ extSet G a₀ x u l,
        ((d : ℝ)⁻¹) ^ (t + l) *
          (if liveAt G d c0 W O R θ a₀ x u k then
            multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' t (t + l) σ *
              SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ else 0)) =
      Front G d lam c0 W O R θ a₀ x σ (k + 1) +
      (if (batAt R θ k).lastInBlk = true then
        ∑ u' ∈ rtPre G a₀ x (blkStart θ ((batAt R θ k).blk + 1)),
          ((d : ℝ)⁻¹) ^ (blkStart θ ((batAt R θ k).blk + 1)) *
            (if liveBlk G d c0 W O R θ a₀ x u' (batAt R θ k).blk then
              Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
                SCCutsPre.Yrow μ (prd a₀ u' (blkStart θ ((batAt R θ k).blk + 1)))
                  (vtx x u' (blkStart θ ((batAt R θ k).blk + 1))) σ else 0)
      else 0) := by
    rw [sum_rtPre_extSet G t l]
    have hrewrite : ∀ u' ∈ rtPre G a₀ x (t + l),
        ((d : ℝ)⁻¹) ^ (t + l) *
          (if liveAt G d c0 W O R θ a₀ x (u'.take (t + 1)) k then
            multB G d lam R θ a₀ x (u'.take (t + 1)) k σ *
              partP G d lam R θ a₀ x u' t (t + l) σ *
              SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ else 0) =
        ((d : ℝ)⁻¹) ^ (t + l) *
          (if okBef G d c0 W O R θ a₀ x u' (k + 1) then
            multB G d lam R θ a₀ x u' k σ *
              partP G d lam R θ a₀ x u' t (t + l) σ *
              SCCutsPre.Yrow μ (prd a₀ u' (t + l)) (vtx x u' (t + l)) σ else 0) := by
      intro u' hu'
      have hu'len : u'.length = t + l + 1 := ((mem_rtPre_iff G).1 hu').2.2.2.1
      have htlen : (u'.take (t + 1)).length = t + 1 := by rw [List.length_take, hu'len]; omega
      have hlive_iff := liveAt_iff_okBef_succ G d c0 W O R hR θ (a₀ := a₀) (x := x) hk
        (List.take_prefix (t + 1) u') (by omega)
      have hmult_eq := multB_of_prefix G d lam R hR θ (a₀ := a₀) (x := x) hk
        (List.take_prefix (t + 1) u') (by omega) σ
      simp only [hlive_iff, hmult_eq]
    rw [Finset.sum_congr rfl hrewrite]
    cases hlast : (batAt R θ k).lastInBlk
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      unfold Front
      rw [← hst_succ]
      refine Finset.sum_congr rfl fun u' _ => ?_
      dsimp only [t, l, μ]
      rw [multB_step_not_last G d lam R hR θ hk hlast σ]
    · simp only [↓reduceIte]
      have hst_blk : t + l = blkStart θ ((batAt R θ k).blk + 1) := by
        rw [hst_succ, (batAt_succ_of_last hc0 hc0h hR hθ hk hlast).2.1]
      unfold Front
      rw [← hst_succ, ← hst_blk, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u' _ => ?_
      have hlb := okBef_succ_iff_liveBlk_of_last G d hc0 hc0h hR hθ W O a₀ x u' hk hlast
      simp only [← hlb]
      dsimp only [t, l, μ]
      rw [multB_step_last G d hc0 hc0h hR hθ lam hk hlast σ]
      by_cases hok : okBef G d c0 W O R θ a₀ x u' (k + 1)
      · simp only [hok, ↓reduceIte]; ring
      · simp [hok]
  dsimp only [t, l, μ] at hsplit_k hlive_expand hcont
  linarith

/-- Per-parameter decomposition identity for any `θ ∈ parSet c0 K R`. -/
private lemma decomp_per_theta {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hlo : 0 < lamLo)
    (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (hR : 1 ≤ R)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) (hJ5 : J5Stmt d) (hB : HbBridgePosStmt d)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    SCCutsPre.Yrow (SCProb.hcMu G lam) a₀ x σ -
      ∑ γ ∈ Walks.pfrom G x, rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ *
        SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ =
    termFail G d lam c0 W O R θ a₀ x σ +
      termRes G d lam c0 W O R θ a₀ x σ +
      termOne G d lam c0 W O R θ a₀ x σ +
      termFin G d lam c0 W O R θ a₀ x σ := by
  classical
  set μ := SCProb.hcMu G lam
  set N := nBat R θ
  -- Telescope `Front 0 - Front N = ∑ k ∈ range N, (Front k - Front (k + 1))`
  have htele : Front G d lam c0 W O R θ a₀ x σ 0 - Front G d lam c0 W O R θ a₀ x σ N =
      ∑ k ∈ range N,
        (Front G d lam c0 W O R θ a₀ x σ k - Front G d lam c0 W O R θ a₀ x σ (k + 1)) := by
    have h := Finset.sum_range_sub' (Front G d lam c0 W O R θ a₀ x σ) N
    linarith
  -- Evaluate the telescoping sum using `front_step`
  have hsum_step :
      ∑ k ∈ range N,
        (Front G d lam c0 W O R θ a₀ x σ k - Front G d lam c0 W O R θ a₀ x σ (k + 1)) =
      (∑ k ∈ range N, ∑ u ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
        (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then
          multB G d lam R θ a₀ x u k σ *
            SCCutsPre.Yrow μ (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start) σ else 0)) +
      (∑ k ∈ range N, ∑ u ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
        (if liveAt G d c0 W O R θ a₀ x u k then
          ∑ γ ∈ Walks.pfrom G x,
            liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ *
              SCProb.hbRes μ (γ.getLastD x) σ else 0)) +
      termRes G d lam c0 W O R θ a₀ x σ +
      termOne G d lam c0 W O R θ a₀ x σ := by
    have hcongr := Finset.sum_congr rfl fun k hk =>
      front_step G d hlo hc0 hc0h hR hdeg sl P hP hJ5 hB hrow hθ (mem_range.1 hk) hσ
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    exact lastInBlk_sum_eq hc0 hc0h hR hθ (fun h =>
      ∑ u' ∈ rtPre G a₀ x (blkStart θ (h + 1)), ((d : ℝ)⁻¹) ^ (blkStart θ (h + 1)) *
        (if liveBlk G d c0 W O R θ a₀ x u' h then
          Jm G d lam R θ a₀ x u' h σ *
            SCCutsPre.Yrow μ (prd a₀ u' (blkStart θ (h + 1))) (vtx x u' (blkStart θ (h + 1))) σ
        else 0))
  -- Evaluate `Front N` minus the last-ball HB sum
  have hfrontN :
      Front G d lam c0 W O R θ a₀ x σ N -
        (∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O R θ a₀ x u N ∧ chkFin G d c0 W O R θ a₀ x u then
            ∑ γ ∈ Walks.pfrom G x,
              liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x (fieldFin G d sl P lam R θ a₀ x u σ) γ *
                SCProb.hbRes μ (γ.getLastD x) σ else 0)) =
      (∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
        (if okBef G d c0 W O R θ a₀ x u N ∧ ¬ chkFin G d c0 W O R θ a₀ x u then
          Jm G d lam R θ a₀ x u K σ *
            SCCutsPre.Yrow μ (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) σ else 0)) +
      termFin G d lam c0 W O R θ a₀ x σ := by
    unfold Front termFin
    rw [batAt_nBat]
    dsimp only
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [multB_nBat]
    by_cases hok : okBef G d c0 W O R θ a₀ x u N <;> by_cases hfin : chkFin G d c0 W O R θ a₀ x u
    · simp only [N, μ, hok, hfin, and_self, not_true_eq_false, and_false, ↓reduceIte, mul_zero, zero_add]
      rw [← mul_sub, sub_liftG_fieldFin G d hlo hR hdeg sl P hP hB hrow hθ hu hok hfin hσ]
    · simp [N, μ, hok, hfin]
    · simp [N, hok, hfin]
    · simp [N, hok, hfin]
  -- Swap `∑ γ ∈ Walks.pfrom G x` out of `rowCoefPar`
  have hcoef :
      ∑ γ ∈ Walks.pfrom G x, rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ *
        SCProb.hbRes μ (γ.getLastD x) σ =
      (∑ k ∈ range N, ∑ u ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
        (if liveAt G d c0 W O R θ a₀ x u k then
          ∑ γ ∈ Walks.pfrom G x,
            liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ *
              SCProb.hbRes μ (γ.getLastD x) σ else 0)) +
      (∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
        (if okBef G d c0 W O R θ a₀ x u N ∧ chkFin G d c0 W O R θ a₀ x u then
          ∑ γ ∈ Walks.pfrom G x,
            liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x (fieldFin G d sl P lam R θ a₀ x u σ) γ *
              SCProb.hbRes μ (γ.getLastD x) σ else 0)) := by
    unfold rowCoefPar
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
      · simp only [hlive, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by ring
      · simp [hlive]
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hcond : okBef G d c0 W O R θ a₀ x u N ∧ chkFin G d c0 W O R θ a₀ x u
      · simp only [N, hcond.1, hcond.2, and_self, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by ring
      · simp [N, hcond]
  have hf0 := front_zero G d hc0 hc0h hR hθ lam W O hrow.dart σ
  unfold termFail
  linarith

end telescoping

/-! ## Main theorem [DECOMP] -/

/-- **[DECOMP]** (`proof/batches.md:62-75`, §5): the frozen statement `DecompStmt d`. -/
theorem decomp_proof {d : ℕ} (hd : 2 ≤ d) (hJ5 : J5Stmt d) (hB : HbBridgePosStmt d) :
    DecompStmt d := by
  intro b CH lamLo Cb c0 K R0 hlo hc0 hc0h V _ _ G _ hdeg sl P hP lam O W a₀ x hrow hR0 σ hσ
  set R := Rsc G d c0 W x with hR_def
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hnotlt : ¬ R < R0 := not_lt.2 hR0
  have hne : (parSet c0 K R).Nonempty := parSet_nonempty hc0 hc0h hR
  have hcard_ne : ((parSet c0 K R).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_ne_zero
  unfold Lrow rowCoef
  simp only [← hR_def, hnotlt, ↓reduceIte]
  unfold avgPar
  have hY : SCCutsPre.Yrow (SCProb.hcMu G lam) a₀ x σ =
      ((parSet c0 K R).card : ℝ)⁻¹ *
        ∑ _θ ∈ parSet c0 K R, SCCutsPre.Yrow (SCProb.hcMu G lam) a₀ x σ := by
    rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
  have hswap :
      (∑ γ ∈ Walks.pfrom G x,
        (((parSet c0 K R).card : ℝ)⁻¹ *
          ∑ θ ∈ parSet c0 K R, rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ) *
        SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ) =
      ((parSet c0 K R).card : ℝ)⁻¹ *
        ∑ θ ∈ parSet c0 K R, ∑ γ ∈ Walks.pfrom G x,
          rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ *
            SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ := by
    calc ∑ γ ∈ Walks.pfrom G x,
          (((parSet c0 K R).card : ℝ)⁻¹ *
            ∑ θ ∈ parSet c0 K R, rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ) *
          SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ
        = ∑ γ ∈ Walks.pfrom G x, ∑ θ ∈ parSet c0 K R,
            ((parSet c0 K R).card : ℝ)⁻¹ *
              (rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ *
                SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun θ _ => by ring
      _ = ∑ θ ∈ parSet c0 K R, ∑ γ ∈ Walks.pfrom G x,
            ((parSet c0 K R).card : ℝ)⁻¹ *
              (rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ *
                SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ) := Finset.sum_comm
      _ = ((parSet c0 K R).card : ℝ)⁻¹ *
            ∑ θ ∈ parSet c0 K R, ∑ γ ∈ Walks.pfrom G x,
              rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ *
                SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun θ _ => (Finset.mul_sum _ _ _).symm
  rw [hY, hswap, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun θ hθ =>
    decomp_per_theta G d hlo hc0 hc0h hR hdeg sl P hP hJ5 hB hrow hθ hσ

end CritFPTAS.SCBatches.N
