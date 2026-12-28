import CritFPTAS.SCCutsPreStmts

/-!
# CUTS-PRE node [P6-CMP] `p6_cmp`: proof of `P6CmpStmt` (cuts.md:67-71)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p6_cmp_aux

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Surviving simple paths of length `k` from `z` avoiding `a` and `O` after the start (cuts.md:66). -/
def survFull (O : Finset V) (a z : V) (k : ℕ) : Finset (List V) :=
  (Walks.pfrom G z).filter (fun l => l.length = k + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)

/-- Continuation set after prefix `l` (empty if `l` ends in `O`, else `survFull`) (cuts.md:66-71). -/
def contSet (O : Finset V) (x : V) (J : ℕ) (l : List V) : Finset (List V) :=
  if l.getLastD x ∈ O then ∅
  else survFull G O (l.dropLast.getLastD x) (l.getLastD x) J

/-- Simple paths of length `k` from `x` avoiding `a` (cuts.md:67-71). -/
def fwdPaths (a x : V) (k : ℕ) : Finset (List V) :=
  (Walks.pfrom G x).filter (fun l => l.length = k + 1 ∧ a ∉ l)

/-- Predecessor of the endpoint of a non-empty path (using `a` at length 1). -/
def prevV (a x : V) (p : List V) : V :=
  if p.length = 1 then a else p.dropLast.getLastD x

lemma bPlus_eq (d : ℕ) (O : Finset V) (a z : V) (k : ℕ) :
    bPlus G d O a z k = 1 - ((survFull G O a z k).card : ℝ) * ((d : ℝ)⁻¹) ^ k := by
  simp [bPlus, survFull]

lemma bDart_eq (d : ℕ) (O : Finset V) (x : V) (J : ℕ) (l : List V) :
    bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J =
      1 - ((contSet G O x J l).card : ℝ) * ((d : ℝ)⁻¹) ^ J := by
  by_cases hO : l.getLastD x ∈ O
  · rw [bDart, contSet, if_pos hO, if_pos hO]; simp
  · rw [bDart, contSet, if_neg hO, if_neg hO, bPlus_eq]

lemma split_dropLast_getLastD {l : List V} (hl : l ≠ []) (x : V) :
    l.dropLast ++ [l.getLastD x] = l := by
  have h1 : l.getLastD x = l.getLast hl := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl]; rfl
  rw [h1, List.dropLast_append_getLast hl]

lemma getLast?_eq_some_getLastD {l : List V} (hl : l ≠ []) (x : V) :
    l.getLast? = some (l.getLastD x) :=
  (Walks.getLastD_eq_iff hl).1 rfl

lemma adj_prevV_end {a x : V} (hax : G.Adj a x) {k : ℕ} {p : List V}
    (hp : p ∈ fwdPaths G a x k) :
    G.Adj (p.getLastD x) (prevV a x p) := by
  simp only [fwdPaths, mem_filter, Walks.mem_pfrom] at hp
  obtain ⟨⟨hhead, -, hch⟩, hlen, -⟩ := hp
  by_cases h1 : p.length = 1
  · rcases p with _ | ⟨y, _ | ⟨z, t⟩⟩
    · simp at h1
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp [prevV, hax.symm]
    · simp at h1
  · have hpne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hpdl_ne : p.dropLast ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hsplit : p.dropLast ++ [p.getLastD x] = p := split_dropLast_getLastD hpne x
    rw [← hsplit] at hch
    have hadj := (List.isChain_append.1 hch).2.2 (p.dropLast.getLastD x)
      (by rw [getLast?_eq_some_getLastD hpdl_ne x]; rfl) (p.getLastD x) (by simp)
    simp only [prevV, h1, ↓reduceIte]
    exact hadj.symm

/-- Number of simple `a`-avoiding paths of length `k` from `x` is at most `d^k` (cuts.md:67). -/
lemma card_fwdPaths_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a x : V}
    (hax : G.Adj a x) : ∀ k : ℕ, (fwdPaths G a x k).card ≤ d ^ k
  | 0 => by
    have hsub : fwdPaths G a x 0 ⊆ {[x]} := by
      intro l hl
      simp only [fwdPaths, mem_filter, Walks.mem_pfrom] at hl
      rcases l with _ | ⟨y, _ | ⟨z, t⟩⟩
      · simp at hl
      · simp only [List.head?_cons, Option.some.injEq] at hl
        rw [hl.1.1, mem_singleton]
      · simp at hl
    simpa using Finset.card_le_card hsub
  | k + 1 => by
    have ih := card_fwdPaths_le hdeg hax k
    set T := (fwdPaths G a x k).sigma
      (fun p => (G.neighborFinset (p.getLastD x)).erase (prevV a x p))
    have hinj : (fwdPaths G a x (k + 1)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun l => (⟨l.dropLast, l.getLastD x⟩ : Σ _ : List V, V)) ?_ ?_
      · intro l hl
        simp only [Finset.mem_coe, fwdPaths, mem_filter, Walks.mem_pfrom] at hl
        obtain ⟨⟨hhead, hnd, hch⟩, hlen, ha⟩ := hl
        have hlne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        set p := l.dropLast
        set w := l.getLastD x
        have hsplit : p ++ [w] = l := split_dropLast_getLastD hlne x
        have hplen : p.length = k + 1 := by simp [p, hlen]
        have hpne : p ≠ [] := by intro h; rw [h] at hplen; simp at hplen
        rw [← hsplit] at hhead hnd hch ha
        have hnd' := List.nodup_append.1 hnd
        have hch' := List.isChain_append.1 hch
        have hp_head : p.head? = some x := by
          rwa [List.head?_append_of_ne_nil _ hpne] at hhead
        have hp_mem : p ∈ fwdPaths G a x k := by
          simp only [fwdPaths, mem_filter, Walks.mem_pfrom]
          exact ⟨⟨hp_head, hnd'.1, hch'.1⟩, hplen, fun h => ha (List.mem_append_left _ h)⟩
        have hadj_pw : G.Adj (p.getLastD x) w :=
          hch'.2.2 (p.getLastD x) (by rw [getLast?_eq_some_getLastD hpne x]; rfl) w (by simp)
        have hw_ne : w ≠ prevV a x p := by
          by_cases h1 : p.length = 1
          · simp only [prevV, h1, ↓reduceIte]
            intro hweq
            exact ha (by rw [hweq]; simp)
          · simp only [prevV, h1, ↓reduceIte]
            have hpdl_ne : p.dropLast ≠ [] := by
              intro h
              have := congrArg List.length h
              simp at this
              omega
            have hprev_in_p : p.dropLast.getLastD x ∈ p := by
              have hlast : p.dropLast.getLastD x = p.dropLast.getLast hpdl_ne := by
                rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hpdl_ne]; rfl
              rw [hlast]
              exact List.mem_of_mem_dropLast (List.getLast_mem hpdl_ne)
            exact (hnd'.2.2 _ hprev_in_p w (by simp)).symm
        rw [Finset.mem_coe, mem_sigma]
        exact ⟨hp_mem, mem_erase.2 ⟨hw_ne, (SimpleGraph.mem_neighborFinset G _ _).2 hadj_pw⟩⟩
      · intro l₁ hl₁ l₂ hl₂ heq
        simp only [Finset.mem_coe, fwdPaths, mem_filter] at hl₁ hl₂
        have h1ne : l₁ ≠ [] := by intro h; rw [h] at hl₁; simp at hl₁
        have h2ne : l₂ ≠ [] := by intro h; rw [h] at hl₂; simp at hl₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rw [← split_dropLast_getLastD h1ne x, ← split_dropLast_getLastD h2ne x, heq.1, heq.2]
    have hT : T.card ≤ (fwdPaths G a x k).card * d := by
      rw [Finset.card_sigma]
      calc ∑ p ∈ fwdPaths G a x k, ((G.neighborFinset (p.getLastD x)).erase (prevV a x p)).card
          ≤ ∑ _p ∈ fwdPaths G a x k, d := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hmem : prevV a x p ∈ G.neighborFinset (p.getLastD x) :=
              (SimpleGraph.mem_neighborFinset G _ _).2 (adj_prevV_end G hax hp)
            rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
            have := hdeg (p.getLastD x)
            omega
        _ = (fwdPaths G a x k).card * d := by simp
    calc (fwdPaths G a x (k + 1)).card ≤ T.card := hinj
      _ ≤ (fwdPaths G a x k).card * d := hT
      _ ≤ d ^ k * d := Nat.mul_le_mul_right d ih
      _ = d ^ (k + 1) := by rw [pow_succ]

lemma card_survivors_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {a x : V}
    (hax : G.Adj a x) (j : ℕ) : (survivors G O a x j).card ≤ d ^ j := by
  have hsub : survivors G O a x j ⊆ fwdPaths G a x j := by
    intro l hl
    simp only [survivors, fwdPaths, mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.1, hl.2.2.1⟩
  exact (Finset.card_le_card hsub).trans (card_fwdPaths_le G hdeg hax j)

/-- Splitting a `(J+j)`-step surviving path at `j` injects into prefix-continuation pairs (cuts.md:67-71). -/
lemma card_survFull_le_sum_contSet (O : Finset V) (a x : V) (J j : ℕ) (hj : 1 ≤ j) :
    (survFull G O a x (J + j)).card ≤
      ∑ l ∈ survivors G O a x j, (contSet G O x J l).card := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun w => (⟨w.take (m + 2), w.drop (m + 1)⟩ : Σ _ : List V, List V)) ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, survFull, mem_filter, Walks.mem_pfrom] at hw
    obtain ⟨⟨hhead, hnd, hch⟩, hlen, ha, hO⟩ := hw
    rcases w with _ | ⟨x', wt⟩
    · simp at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst x'
    simp only [List.tail_cons] at hO
    have hmlt : m < wt.length := by simp at hlen; omega
    have hm1lt : m + 1 < (x :: wt).length := by simp at hlen ⊢; omega
    have hmlt' : m < (x :: wt).length := by simp at hlen ⊢; omega
    set l := (x :: wt).take (m + 2)
    set r := (x :: wt).drop (m + 1)
    have hl_len : l.length = m + 2 := List.length_take_of_le (by omega)
    have hr_len : r.length = J + 1 := by simp [r]; simp at hlen; omega
    have hl_eq : l = (x :: wt).take (m + 1) ++ [wt[m]] :=
      List.take_succ_eq_append_getElem hm1lt
    have hl_dropLast : l.dropLast = (x :: wt).take (m + 1) := by rw [hl_eq, List.dropLast_concat]
    have hl_last : l.getLastD x = wt[m] := by
      rw [hl_eq, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
    have htake_m1 : (x :: wt).take (m + 1) = (x :: wt).take m ++ [(x :: wt)[m]] :=
      List.take_succ_eq_append_getElem hmlt'
    have hl_par : l.dropLast.getLastD x = (x :: wt)[m] := by
      rw [hl_dropLast, htake_m1, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
    have hr_eq : r = wt[m] :: wt.drop (m + 1) :=
      (List.cons_getElem_drop_succ (h := hmlt)).symm
    have hwj_notO : l.getLastD x ∉ O := by
      rw [hl_last]
      exact hO _ (List.getElem_mem hmlt)
    have hl_mem_surv : l ∈ survivors G O a x (m + 1) := by
      simp only [survivors, mem_filter, Walks.mem_pfrom]
      have hsplit_l : l ++ (x :: wt).drop (m + 2) = x :: wt := List.take_append_drop (m + 2) _
      have hnd_l : l.Nodup := (List.nodup_append.1 (hsplit_l.symm ▸ hnd)).1
      have hch_l : l.IsChain G.Adj := (List.isChain_append.1 (hsplit_l.symm ▸ hch)).1
      refine ⟨⟨by simp [l], hnd_l, hch_l⟩, hl_len, fun h => ha (List.mem_of_mem_take h), ?_⟩
      intro v hv
      have hv1 : v ∈ l.tail := List.mem_of_mem_dropLast hv
      have hl_tail : l.tail = wt.take (m + 1) := by simp [l]
      rw [hl_tail] at hv1
      exact hO v (List.mem_of_mem_take hv1)
    have hr_mem_cont : r ∈ contSet G O x J l := by
      simp only [contSet, hwj_notO, ↓reduceIte, survFull, mem_filter, Walks.mem_pfrom]
      have hsplit_r : (x :: wt).take (m + 1) ++ r = x :: wt := List.take_append_drop (m + 1) _
      have hnd_r := List.nodup_append.1 (hsplit_r.symm ▸ hnd)
      have hch_r := List.isChain_append.1 (hsplit_r.symm ▸ hch)
      refine ⟨⟨by rw [hr_eq, hl_last]; rfl, hnd_r.2.1, hch_r.2.1⟩, hr_len, ?_, ?_⟩
      · rw [hl_par]
        have hmem_take : (x :: wt)[m] ∈ (x :: wt).take (m + 1) := by
          rw [htake_m1]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        intro hr_mem
        exact hnd_r.2.2 _ hmem_take _ hr_mem rfl
      · intro v hv
        rw [hr_eq, List.tail_cons] at hv
        exact hO v (List.mem_of_mem_drop hv)
    exact Finset.mem_coe.2 (mem_sigma.2 ⟨hl_mem_surv, hr_mem_cont⟩)
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_coe, survFull, mem_filter] at hw₁ hw₂
    obtain ⟨-, hw₁len, -⟩ := hw₁
    obtain ⟨-, hw₂len, -⟩ := hw₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    have h1 : (w₁.take (m + 2)).dropLast = w₁.take (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, List.take_succ_eq_append_getElem (by omega),
        List.dropLast_concat]
    have h2 : (w₂.take (m + 2)).dropLast = w₂.take (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, List.take_succ_eq_append_getElem (by omega),
        List.dropLast_concat]
    calc w₁ = w₁.take (m + 1) ++ w₁.drop (m + 1) := (List.take_append_drop (m + 1) w₁).symm
      _ = (w₁.take (m + 2)).dropLast ++ w₁.drop (m + 1) := by rw [h1]
      _ = (w₂.take (m + 2)).dropLast ++ w₂.drop (m + 1) := by rw [heq.1, heq.2]
      _ = w₂.take (m + 1) ++ w₂.drop (m + 1) := by rw [h2]
      _ = w₂ := List.take_append_drop (m + 1) w₂

end p6_cmp_aux

/-- **[P6-CMP]** (cuts.md:67-71; frozen template `SCCutsPreNodes.lean:128`). -/
theorem p6_cmp_proof {d : ℕ} (hd : 2 ≤ d) : P6CmpStmt d := by
  intro V _ _ G _ hdeg O a x J j hax hj
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have h1 : ((survivors G O a x j).card : ℝ) * ((d : ℝ)⁻¹) ^ j ≤ 1 := by
    have hcard : ((survivors G O a x j).card : ℝ) ≤ (d : ℝ) ^ j := by
      exact_mod_cast p6_cmp_aux.card_survivors_le G hdeg hax j
    calc ((survivors G O a x j).card : ℝ) * ((d : ℝ)⁻¹) ^ j
        ≤ (d : ℝ) ^ j * ((d : ℝ)⁻¹) ^ j := mul_le_mul_of_nonneg_right hcard (pow_nonneg hdi j)
      _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ j := (mul_pow _ _ _).symm
      _ = 1 := by rw [mul_inv_cancel₀ hd0.ne', one_pow]
  have h2 : ((p6_cmp_aux.survFull G O a x (J + j)).card : ℝ) * ((d : ℝ)⁻¹) ^ (J + j) ≤
      (∑ l ∈ survivors G O a x j, ((p6_cmp_aux.contSet G O x J l).card : ℝ)) *
        ((d : ℝ)⁻¹) ^ (J + j) := by
    have hcard : ((p6_cmp_aux.survFull G O a x (J + j)).card : ℝ) ≤
        ∑ l ∈ survivors G O a x j, ((p6_cmp_aux.contSet G O x J l).card : ℝ) := by
      exact_mod_cast p6_cmp_aux.card_survFull_le_sum_contSet G O a x J j hj
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hdi (J + j))
  have hlhs : ∑ l ∈ survivors G O a x j,
      ((d : ℝ)⁻¹) ^ j * bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J =
      ((survivors G O a x j).card : ℝ) * ((d : ℝ)⁻¹) ^ j -
        (∑ l ∈ survivors G O a x j, ((p6_cmp_aux.contSet G O x J l).card : ℝ)) *
          ((d : ℝ)⁻¹) ^ (J + j) := by
    have hrew : ∀ l ∈ survivors G O a x j,
        ((d : ℝ)⁻¹) ^ j * bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J =
          ((d : ℝ)⁻¹) ^ j -
            ((p6_cmp_aux.contSet G O x J l).card : ℝ) * ((d : ℝ)⁻¹) ^ (J + j) := by
      intro l _
      rw [p6_cmp_aux.bDart_eq, mul_sub, mul_one, pow_add]
      ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul]
  rw [hlhs, p6_cmp_aux.bPlus_eq]
  linarith

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p6_cmp_proof
