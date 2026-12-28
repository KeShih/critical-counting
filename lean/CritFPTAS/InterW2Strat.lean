import CritFPTAS.InterW2Gen

/-!
# `walk_lemma2`, part 3: the strategy of Lemma 2 for fixed slots

For fixed slots `x`, the strategy `strat` re-simulates the walk with the coins read off the revealed
diagonal (`diagC`). At step `j` it outputs the comparisons along `P` of the entry of record `j` with
the entries of the earlier records, whether record `j` is exceptional, and (used only then) the
diagonal value `1 + [second vertex before entry]` of record `j`.

* `strat_spec`: if the revealed diagonal agrees with the true coins at the earlier ordinary
  records, the strategy outputs the true data of record `j` (the walk with the read coins agrees
  with the true walk up to the arrival at record `j`, `genL_congr`);
* `runOnline_strat`: run on the true coins, the online process of Lemma 2 reveals the record matrix
  `Dn` with exception count the number of exceptional records.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.W2

open CritFPTAS.Intersection CritFPTAS.IntersectionBound CritFPTAS.FewCh Finset

section Strat

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (P : List V)

/-- Coins read off the diagonal of a revealed matrix. -/
def diagC (A : ℕ → ℕ → ZMod 2) : ℕ → Bool := fun i => decide (A i i = 1)

/-- Comparison of two vertices along `P`, as a bit. -/
def cmpB (a b : V) : ZMod 2 := if pos P a < pos P b then 1 else 0

/-- **The strategy for fixed slots `x`.** -/
noncomputable def strat (u₀ u₁ : V) (l : ℕ) (x : ℕ → ℕ) : Strategy := fun j A =>
  match (recT G P u₀ u₁ x (diagC A) (l - 1))[j]? with
  | some r => some (fun b => match (recT G P u₀ u₁ x (diagC A) (l - 1))[b]? with
      | some r' => cmpB P r'.1 r.1
      | none => 0, r.2.2, cmpB P r.2.1 r.1 + 1)
  | none => none

theorem recT_length_mono (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) {t t' : ℕ} (h : t ≤ t') :
    (recT G P u₀ u₁ x c t).length ≤ (recT G P u₀ u₁ x c t').length :=
  (recT_prefix G P u₀ u₁ x c h).length_le

theorem recT_zero_length (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) :
    (recT G P u₀ u₁ x c 0).length ≤ 1 := by
  unfold recT genL
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [recs_pair]; split_ifs <;> simp

/-- **Agreement up to the arrival at record `j`**: the walk with coins `c'` agreeing with `c` at
the ordinary records before `j` has the same first `j` records as the walk with coins `c`, and a
record `j` with the same entry and flag (and the same second vertex if exceptional). -/
theorem recT_agree (hP : P.Nodup) (u₀ u₁ : V) (l : ℕ) (x : ℕ → ℕ) (c c' : ℕ → Bool) (j : ℕ)
    (r : V × V × Bool) (hr : (recT G P u₀ u₁ x c (l - 1))[j]? = some r)
    (hA : ∀ i < j, ∀ r', (recT G P u₀ u₁ x c (l - 1))[i]? = some r' → r'.2.2 = false →
      c' i = c i) :
    (∀ b < j, (recT G P u₀ u₁ x c' (l - 1))[b]? = (recT G P u₀ u₁ x c (l - 1))[b]?) ∧
    ∃ y, (recT G P u₀ u₁ x c' (l - 1))[j]? = some (r.1, y, r.2.2) ∧ (r.2.2 = true → y = r.2.1) := by
  set f := fun t => (recT G P u₀ u₁ x c t).length with hf
  have hj : j < f (l - 1) := (List.getElem?_eq_some_iff.1 hr).1
  -- agreement of the walks while at most `j` records exist
  have hag : ∀ t, t ≤ l - 1 → f t ≤ j → genL G P u₀ u₁ x c t = genL G P u₀ u₁ x c' t := by
    intro t htl hft
    apply genL_congr G P u₀ u₁ x t
    intro t' ht' m hm
    obtain ⟨v, -, hm', hv⟩ := recs_gstep_used G P hP hm
    have hstep : recT G P u₀ u₁ x c (t' + 1) = recT G P u₀ u₁ x c t' ++
        [(v, if c m then fwdV P v else bwdV P v, false)] := hv c
    have hlt : m < f (t' + 1) := by
      show m < (recT G P u₀ u₁ x c (t' + 1)).length
      have e : (recT G P u₀ u₁ x c t').length = m := hm'.symm
      rw [hstep, List.length_append, List.length_singleton, e]; omega
    have hmono := recT_length_mono G P u₀ u₁ x c (show t' + 1 ≤ t by omega)
    have hget : (recT G P u₀ u₁ x c (l - 1))[m]? =
        some (v, if c m then fwdV P v else bwdV P v, false) := by
      have e : (recT G P u₀ u₁ x c t').length = m := hm'.symm
      rw [← prefix_getElem? (recT_prefix G P u₀ u₁ x c (show t' + 1 ≤ l - 1 by omega)) hlt,
        hstep, List.getElem?_append_right (by rw [e])]
      simp [e]
    have h1 : f (t' + 1) ≤ f t := hmono
    exact (hA m (by omega) _ hget rfl).symm
  -- records at a time where both runs agree are shared
  have hshare : ∀ t, t ≤ l - 1 → genL G P u₀ u₁ x c t = genL G P u₀ u₁ x c' t → ∀ b, b < f t →
      (recT G P u₀ u₁ x c' (l - 1))[b]? = (recT G P u₀ u₁ x c (l - 1))[b]? := by
    intro t htl he b hb
    have e1 : recT G P u₀ u₁ x c' t = recT G P u₀ u₁ x c t := by unfold recT; rw [he]
    have hb' : b < (recT G P u₀ u₁ x c' t).length := by rw [e1]; exact hb
    rw [← prefix_getElem? (recT_prefix G P u₀ u₁ x c' htl) hb',
      ← prefix_getElem? (recT_prefix G P u₀ u₁ x c htl) hb, e1]
  have hex : ∃ t, j + 1 ≤ f t := ⟨l - 1, hj⟩
  classical
  set t₀ := Nat.find hex with ht₀
  have ht₀s : j + 1 ≤ f t₀ := Nat.find_spec hex
  have ht₀l : t₀ ≤ l - 1 := Nat.find_min' hex hj
  -- if both runs agree at a time with more than `j` records, done
  have hdone : ∀ t, t ≤ l - 1 → genL G P u₀ u₁ x c t = genL G P u₀ u₁ x c' t → j < f t →
      (∀ b < j, (recT G P u₀ u₁ x c' (l - 1))[b]? = (recT G P u₀ u₁ x c (l - 1))[b]?) ∧
      ∃ y, (recT G P u₀ u₁ x c' (l - 1))[j]? = some (r.1, y, r.2.2) ∧
        (r.2.2 = true → y = r.2.1) := by
    intro t htl he hjt
    refine ⟨fun b hb => hshare t htl he b (by omega), r.2.1, ?_, fun _ => rfl⟩
    rw [hshare t htl he j hjt, hr]
  rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
  · exact hdone 0 (by omega) rfl (by rw [← h0]; omega)
  · obtain ⟨t, ht⟩ : ∃ t, t₀ = t + 1 := ⟨t₀ - 1, by omega⟩
    rw [ht] at ht₀s ht₀l
    have hft : f t ≤ j := by
      have := Nat.find_min hex (show t < Nat.find hex by rw [← ht₀]; omega)
      omega
    have hstep := recT_succ_le G P u₀ u₁ x c t
    have hft' : f t = j := by simp only [hf] at ht₀s hft ⊢; omega
    have hagt := hag t (by omega) hft
    cases hu : usedC G P (x t) (genL G P u₀ u₁ x c t) with
    | none =>
      have he : genL G P u₀ u₁ x c (t + 1) = genL G P u₀ u₁ x c' (t + 1) := by
        rw [genL_succ, genL_succ, ← hagt]
        exact gstep_congr G P (fun m hm => by rw [hu] at hm; cases hm)
      exact hdone (t + 1) ht₀l he (by omega)
    | some m =>
      obtain ⟨v, -, hm', hv⟩ := recs_gstep_used G P hP hu
      have s1 : recT G P u₀ u₁ x c (t + 1) = recT G P u₀ u₁ x c t ++
          [(v, if c m then fwdV P v else bwdV P v, false)] := hv c
      have s2 : recT G P u₀ u₁ x c' (t + 1) = recT G P u₀ u₁ x c t ++
          [(v, if c' m then fwdV P v else bwdV P v, false)] := by
        unfold recT; rw [genL_succ, ← hagt]; exact hv c'
      have hmj : m = j := by rw [hm']; exact hft'
      have hL0 : (recT G P u₀ u₁ x c t).length = j := hft'
      have hjc : (recT G P u₀ u₁ x c (l - 1))[j]? =
          some (v, if c m then fwdV P v else bwdV P v, false) := by
        rw [← prefix_getElem? (recT_prefix G P u₀ u₁ x c ht₀l) (by rw [s1]; simp [hL0]), s1,
          List.getElem?_append_right (by rw [hL0]), hL0]
        simp
      rw [hr, Option.some.injEq] at hjc
      subst hjc
      refine ⟨fun b hb => ?_, if c' m then fwdV P v else bwdV P v, ?_, fun h => by simp at h⟩
      · rw [← prefix_getElem? (recT_prefix G P u₀ u₁ x c' ht₀l) (by rw [s2]; simp; omega), s2,
          ← prefix_getElem? (recT_prefix G P u₀ u₁ x c ht₀l) (by rw [s1]; simp; omega), s1,
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      · rw [← prefix_getElem? (recT_prefix G P u₀ u₁ x c' ht₀l) (by rw [s2]; simp [hL0]), s2,
          List.getElem?_append_right (by rw [hL0]), hL0]
        simp

/-- **The strategy outputs the data of record `j`.** -/
theorem strat_spec (hP : P.Nodup) (u₀ u₁ : V) (l : ℕ) (x : ℕ → ℕ) (c : ℕ → Bool) (j : ℕ)
    (r : V × V × Bool) (hr : (recT G P u₀ u₁ x c (l - 1))[j]? = some r) (A : ℕ → ℕ → ZMod 2)
    (hA : ∀ i < j, ∀ r', (recT G P u₀ u₁ x c (l - 1))[i]? = some r' → r'.2.2 = false →
      diagC A i = c i) :
    ∃ col val, strat G P u₀ u₁ l x j A = some (col, r.2.2, val) ∧
      (∀ b < j, ∀ r', (recT G P u₀ u₁ x c (l - 1))[b]? = some r' → col b = cmpB P r'.1 r.1) ∧
      (r.2.2 = true → val = cmpB P r.2.1 r.1 + 1) := by
  obtain ⟨h1, y, h2, h3⟩ := recT_agree G P hP u₀ u₁ l x c (diagC A) j r hr hA
  unfold strat
  rw [h2]
  refine ⟨_, _, rfl, fun b hb r' hr' => ?_, fun h => by rw [h3 h]⟩
  simp only
  rw [h1 b hb, hr']

/-- The record matrix: diagonal `1 + [second vertex before entry along P]`, off-diagonal the
comparison of the entries along `P` (the earlier record first). -/
def Dn (rs : List (V × V × Bool)) (a b : ℕ) : ZMod 2 :=
  match rs[a]?, rs[b]? with
  | some ra, some rb =>
    if a = b then cmpB P ra.2.1 ra.1 + 1
    else if a < b then cmpB P ra.1 rb.1 else cmpB P rb.1 ra.1
  | _, _ => 0

theorem diag_ord (hP : P.Nodup) {r : V × V × Bool} (hr : PE P r.1 r.2.1) (b : Bool)
    (hb : b = decide (pos P r.1 < pos P r.2.1)) :
    (if b then (1 : ZMod 2) else 0) = cmpB P r.2.1 r.1 + 1 ∧
      decide (cmpB P r.2.1 r.1 + 1 = 1) = b := by
  have hne : pos P r.1 ≠ pos P r.2.1 := fun h =>
    PE_ne hP hr (pos_inj (PE_mem hr).1 (PE_mem hr).2 h)
  subst hb
  by_cases h : pos P r.1 < pos P r.2.1
  · have hc : cmpB P r.2.1 r.1 = 0 := by unfold cmpB; rw [if_neg (by omega)]
    rw [hc]; simp [h]
  · have hc : cmpB P r.2.1 r.1 = 1 := by unfold cmpB; rw [if_pos (by omega)]
    rw [hc]; simp only [h, decide_false]; decide

/-- **The online process run with the strategy reveals the record matrix.** -/
theorem runOnline_strat (hP : P.Nodup) (u₀ u₁ : V) (l : ℕ) (x : ℕ → ℕ) (c : ℕ → Bool) :
    ∀ j ≤ (recT G P u₀ u₁ x c (l - 1)).length, ∃ A,
      runOnline (strat G P u₀ u₁ l x) c j =
        some (A, ((recT G P u₀ u₁ x c (l - 1)).take j).countP (fun r => r.2.2)) ∧
      ∀ a b, a < j → b < j → A a b = Dn P (recT G P u₀ u₁ x c (l - 1)) a b := by
  set rs := recT G P u₀ u₁ x c (l - 1) with hrs
  have hPE : ∀ r ∈ rs, PE P r.1 r.2.1 := recs_PE P _
  have hinv := genL_coin_inv G P hP u₀ u₁ x c (l - 1)
  intro j
  induction j with
  | zero => intro _; exact ⟨fun _ _ => 0, rfl, fun a b ha => absurd ha (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨A, hA, hAD⟩ := ih (by omega)
    have hjl : j < rs.length := by omega
    set r := rs[j] with hr
    have hr' : rs[j]? = some r := List.getElem?_eq_getElem hjl
    have hdiag : ∀ i < j, ∀ r', rs[i]? = some r' → r'.2.2 = false → diagC A i = c i := by
      intro i hi r' hr' hex
      unfold diagC
      rw [hAD i i hi hi]
      unfold Dn
      rw [hr']
      simp only [if_true]
      exact (diag_ord P hP (hPE r' (List.mem_of_getElem? hr')) (c i)
        (hinv i r' hr' hex)).2
    obtain ⟨col, val, hs, hcol, hval⟩ := strat_spec G P hP u₀ u₁ l x c j r hr' A hdiag
    refine ⟨fun a b => if a = j ∧ b = j then (if r.2.2 then val else (if c j then 1 else 0))
      else if a = j ∧ b < j then col b else if b = j ∧ a < j then col a else A a b, ?_, ?_⟩
    · simp only [runOnline]
      rw [hA]
      simp only
      rw [hs]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      rw [List.take_add_one, List.countP_append, hr']
      simp
    · intro a b ha hb
      have hDjj : (if r.2.2 then val else (if c j then 1 else 0)) = Dn P rs j j := by
        unfold Dn
        rw [hr']
        simp only [if_true]
        cases he : r.2.2
        · simp only [Bool.false_eq_true, if_false]
          exact (diag_ord P hP (hPE r (List.getElem_mem hjl)) (c j) (hinv j r hr' he)).1
        · simp only [if_true]; exact hval he
      beta_reduce
      by_cases haj : a = j <;> by_cases hbj : b = j
      · rw [if_pos (show a = j ∧ b = j from ⟨haj, hbj⟩), haj, hbj]; exact hDjj
      · have hb' : b < j := by omega
        rw [if_neg (show ¬ (a = j ∧ b = j) from fun h => hbj h.2),
          if_pos (show a = j ∧ b < j from ⟨haj, hb'⟩)]
        obtain ⟨rb, hrb⟩ : ∃ rb, rs[b]? = some rb :=
          ⟨rs[b], List.getElem?_eq_getElem (by omega)⟩
        rw [hcol b hb' rb hrb, haj]
        unfold Dn
        rw [hr', hrb]
        simp only [if_neg (show j ≠ b by omega), if_neg (show ¬ j < b by omega)]
      · have ha' : a < j := by omega
        rw [if_neg (show ¬ (a = j ∧ b = j) from fun h => haj h.1),
          if_neg (show ¬ (a = j ∧ b < j) from fun h => haj h.1),
          if_pos (show b = j ∧ a < j from ⟨hbj, ha'⟩)]
        obtain ⟨ra, hra⟩ : ∃ ra, rs[a]? = some ra :=
          ⟨rs[a], List.getElem?_eq_getElem (by omega)⟩
        rw [hcol a ha' ra hra, hbj]
        unfold Dn
        rw [hr', hra]
        simp only [if_neg (show a ≠ j by omega), if_pos ha']
      · rw [if_neg (show ¬ (a = j ∧ b = j) from fun h => haj h.1),
          if_neg (show ¬ (a = j ∧ b < j) from fun h => haj h.1),
          if_neg (show ¬ (b = j ∧ a < j) from fun h => hbj h.1)]
        exact hAD a b (by omega) (by omega)

end Strat

end CritFPTAS.W2
