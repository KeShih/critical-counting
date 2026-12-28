import CritFPTAS.MSAMirror

/-!
# MS-A node N7 `coreM_val` (proof)

Frozen statement: `MSANodes.lean` (N7). Unfolding with the `val` lemmas (C8): the parsing
mirrors compute `nblOf x` and `DegOK`, the list sets of the mirror represent the `Finset`s of
`zEstQ`/`seqEstQ` (duplicate-free lists, `toFinset`), and the per-problem calls are the kit's value
clause (at the accuracy `epsRound (1/m) ∈ (0,1]`, `m ≥ 1`; Review round 1, P5).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA.N

open Finset
open CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (anyL anyL_val)
open CriticalCounting.Walks.Solve (tabM readV tabM_val readV_val)

theorem eraseLM_toFinset {n : ℕ} (u : Fin n) (l : List (Fin n)) :
    (l.filter (fun y => !decide (y = u))).toFinset = l.toFinset.erase u := by
  ext y
  simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, Finset.mem_erase]
  tauto

theorem eraseLM_nodup {n : ℕ} (u : Fin n) {l : List (Fin n)} (hl : l.Nodup) :
    (l.filter (fun y => !decide (y = u))).Nodup := hl.filter _

theorem clipM_val (q : ℚ) : (clipM q).val = clip01Q q := by
  unfold clipM clip01Q
  by_cases h0 : q < 0
  · simp only [val_bind, ltQ_val, h0, decide_true, if_true, val_pure]
    rw [min_def]
    split_ifs <;> (rw [max_eq_left (by linarith)])
  · by_cases h1 : 1 < q
    · simp only [val_bind, ltQ_val, h0, h1, decide_true, decide_false, if_true, val_pure,
        Bool.false_eq_true, if_false]
      rw [min_eq_left h1.le, max_eq_right (by norm_num)]
    · simp only [val_bind, ltQ_val, h0, h1, decide_false, val_pure, Bool.false_eq_true, if_false]
      push_neg at h0 h1
      rw [min_eq_right h1, max_eq_right h0]

theorem degOKM_val (d : ℕ) (x : FPTASInput) : (degOKM d x (nblOf x)).val = decide (DegOK d x) := by
  unfold degOKM DegOK
  simp only [val_bind, addN, val_charge]
  rw [allL_val]
  rw [Bool.eq_iff_iff]
  simp only [val_bind, readV_val, lengthL, val_charge, leN_val, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies]
  exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩

theorem filter_mem_length (x : FPTASInput) (Tl : List (Fin x.n)) (u : Fin x.n) :
    ((nblOf x u).filter (fun y => decide (y ∈ Tl))).length =
      (Tl.toFinset.filter (x.graph.Adj u)).card := by
  rw [← List.toFinset_card_of_nodup ((nblOf_nodup x u).filter _)]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, nblOf_mem, decide_eq_true_eq,
    Finset.mem_filter]
  tauto

theorem lamcQM_val (d : ℕ) : (lamcQM d).val = lamcQ d := by
  unfold lamcQM lamcQ
  simp [val_bind, castQ, subQ, addN, divQ, powQ_val]

theorem epsRoundM_val (m : ℕ) : (epsRoundM m).val = epsRound (1 / (m : ℚ)) := by
  unfold epsRoundM
  simp [val_bind, castQ, divQ, ceilQ, epsRound, one_div]

theorem orderM_val (n : ℕ) : (orderM n).val = List.finRange n := by
  unfold orderM
  simp [mapL_val]

variable {d : ℕ}

theorem graphSpec_nb (x : FPTASInput) : (graphSpec x).val.1 = nblOf x := rfl

theorem zhatFamM_val (kit : MSAKit d) (hkit : kit.OK) (K : MSAConsts d) (x : FPTASInput)
    (hD : DegOK d x) (ε : ℚ) (hε : 0 < ε) (hε1 : ε ≤ 1) (Tl : List (Fin x.n)) (hTl : Tl.Nodup)
    (u : Fin x.n) :
    (zhatFamM kit.zhatM K x (graphSpec x) ε Tl u).val =
      zhatFamE kit.tabQ K x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hD ε Tl.toFinset u := by
  unfold zhatFamM zhatFamE
  simp only [graphSpec_nb]
  simp only [val_bind]
  split_ifs with hb hc hc
  · exact hkit.zhatM_val K x hD Tl u hc.1 hc.2 ε hε hε1 hTl
  · exfalso
    simp only [memLM_val, readV_val, filterL_val, lengthL, val_charge, leN_val, Bool.and_eq_true,
      decide_eq_true_eq] at hb
    rw [filter_mem_length] at hb
    exact hc ⟨List.mem_toFinset.mpr hb.1, hb.2⟩
  · exfalso
    apply hb
    simp only [memLM_val, readV_val, filterL_val, lengthL, val_charge, leN_val, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [filter_mem_length]
    exact ⟨List.mem_toFinset.mp hc.1, hc.2⟩
  · rfl

theorem seqEstM_val {n : ℕ} (zf : List (Fin n) → Fin n → TimeM ℚ)
    (zhat : Finset (Fin n) → Fin n → ℚ)
    (hz : ∀ Tl : List (Fin n), Tl.Nodup → ∀ u, (zf Tl u).val = zhat Tl.toFinset u) :
    ∀ (l Tl : List (Fin n)), Tl.Nodup → (seqEstM zf Tl l).val = seqEstQ zhat Tl.toFinset l := by
  intro l
  induction l with
  | nil => intro Tl _; rfl
  | cons u l ih =>
    intro Tl hTl
    unfold seqEstM seqEstQ
    simp only [val_bind, memLM_val, eraseLM_val]
    rw [ih _ (eraseLM_nodup u hTl), eraseLM_toFinset]
    by_cases hu : u ∈ Tl
    · have hu' : u ∈ Tl.toFinset := List.mem_toFinset.mpr hu
      simp only [hu, decide_true, if_true, hu', val_bind, clipM_val, hz Tl hTl u]
      rfl
    · have hu' : u ∉ Tl.toFinset := fun h => hu (List.mem_toFinset.mp h)
      simp only [hu, decide_false, Bool.false_eq_true, if_false, hu', val_pure, one_mul]

theorem zEstM_val {n : ℕ} (lam : ℚ) (nb : Fin n → List (Fin n))
    (zf : List (Fin n) → Fin n → TimeM ℚ) (zhat : Finset (Fin n) → Fin n → ℚ)
    (hz : ∀ Tl : List (Fin n), Tl.Nodup → ∀ u, (zf Tl u).val = zhat Tl.toFinset u) :
    ∀ (l Sl : List (Fin n)), Sl.Nodup →
      (zEstM lam nb zf Sl l).val = zEstQ lam nb zhat Sl.toFinset l := by
  intro l
  induction l with
  | nil => intro Sl _; rfl
  | cons v l ih =>
    intro Sl hSl
    unfold zEstM zEstQ
    simp only [val_bind, memLM_val, eraseLM_val]
    rw [ih _ (eraseLM_nodup v hSl), eraseLM_toFinset]
    by_cases hv : v ∈ Sl
    · have hv' : v ∈ Sl.toFinset := List.mem_toFinset.mpr hv
      simp only [hv, decide_true, if_true, hv', val_bind, readV_val]
      rw [seqEstM_val zf zhat hz _ _ (eraseLM_nodup v hSl), eraseLM_toFinset]
      rfl
    · have hv' : v ∉ Sl.toFinset := fun h => hv (List.mem_toFinset.mp h)
      simp only [hv, decide_false, Bool.false_eq_true, if_false, hv', val_pure, one_mul]

theorem coreM_val (kit : MSAKit d) (hkit : kit.OK) (K : MSAConsts d)
    (x : FPTASInput) : (coreMOf kit.zhatM K x).val = coreOf kit.tabQ K x := by
  unfold coreMOf coreOf
  simp only [val_bind]
  split_ifs with hb hc hc
  · simp only [graphM_val, graphSpec_nb] at hb ⊢
    simp only [val_bind, epsRoundM_val, orderM_val, lamcQM_val]
    unfold fptasEstE
    have hm0 : (0 : ℚ) < 1 / (x.m : ℚ) := by
      have : (0 : ℚ) < x.m := by exact_mod_cast hc.2
      positivity
    have hm1 : 1 / (x.m : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hc.2)]
      exact_mod_cast hc.2
    have hr0 : 0 < epsRound (1 / (x.m : ℚ)) := epsRound_pos hm0
    have hr1 : epsRound (1 / (x.m : ℚ)) ≤ 1 := le_trans (epsRound_le hm0) hm1
    rw [zEstM_val (lamcQ d) (nblOf x) _ (zhatFamE kit.tabQ K x.graph (nblOf x) (nblOf_mem x)
      (nblOf_nodup x) hc.1 (epsRound (1 / (x.m : ℚ))))
      (fun Tl hTl u => zhatFamM_val kit hkit K x hc.1 _ hr0 hr1 Tl hTl u) _ _ (List.nodup_finRange x.n)]
    rw [List.toFinset_finRange]
  · exfalso
    simp only [graphM_val, graphSpec_nb, degOKM_val, leN_val, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hc hb
  · exfalso
    apply hb
    simp only [graphM_val, graphSpec_nb, degOKM_val, leN_val, Bool.and_eq_true, decide_eq_true_eq]
    exact hc
  · rfl

end CritFPTAS.MSA.N
