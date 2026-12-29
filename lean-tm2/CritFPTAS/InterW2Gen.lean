import CritFPTAS.InterW2Rec
import CritFPTAS.OnlineDefs

/-!
# `walk_lemma2`, part 2: the walk from slots and direction coins, and the strategy

The nonbacktracking walk from the dart `(u₀, u₁)` is generated from slots `x : ℕ → ℕ` (one per
step, indexing the continuations `nbL u v` of the current dart; a missing slot kills the walk) and
direction coins `c : ℕ → Bool`: at an arrival from a non-`P`-edge at an internal vertex of `P` whose
slot hits a `P`-neighbour (a *coin step*), the coin of the current record index `m` chooses the
direction along `P` (`true`: forward). So the coins of `intersection.md` §4 ("conditional on
recording, the direction on `P` is fair") are explicit.

* `genL_congr`: the walk only depends on the coins used at its coin steps;
* `genL_coin_inv`: the coin of every ordinary record is its direction along `P`;
* `strat` (for fixed slots): re-simulates the walk with the coins read off the revealed diagonal and
  outputs the comparisons of the entry of record `j` with the earlier entries, the exceptional flag
  and the diagonal value of an exceptional record; `strat_spec` (the prefix up to record `j` is the
  same as for the true coins);
* `runOnline_strat`: the online process of Lemma 2 run with the strategy on the true coins reveals the
  record matrix `Dn` (diagonal `1` iff the direction is forward) with exception count the number
  of exceptional records.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.W2

open CritFPTAS.Intersection CritFPTAS.IntersectionBound CritFPTAS.FewCh Finset

section Gen

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (P : List V)

/-- Slot enumeration of the nonbacktracking continuations of the dart `(u, v)`. -/
noncomputable def nbL (u v : V) : List V := (nbr G u v).toList

/-- The next vertex of `P` after `v`. -/
def fwdV (v : V) : V := (P[pos P v + 1]?).getD v

/-- The vertex of `P` before `v`. -/
def bwdV (v : V) : V := (P[pos P v - 1]?).getD v

/-- A coin step at the dart `(u, v)` towards `w`: arrival from a non-`P`-edge at an internal vertex
of `P`, and `w` is a `P`-neighbour. -/
def CoinC (u v w : V) : Prop := ¬ PE P u v ∧ IsInt P v ∧ PE P v w

instance (u v w : V) : Decidable (CoinC P u v w) := by unfold CoinC; infer_instance

/-- One step of the walk from the reversed prefix `R` with slot `s` and coins `c`. -/
noncomputable def gstep (s : ℕ) (c : ℕ → Bool) (R : List V) : List V :=
  match R with
  | v :: u :: _ =>
    if h : s < (nbL G u v).length then
      (if CoinC P u v (nbL G u v)[s] then
          (if c (recs P R.reverse).length then fwdV P v else bwdV P v)
        else (nbL G u v)[s]) :: R
    else R
  | _ => R

/-- The coin index used by the step from `R` with slot `s`, if it is a coin step. -/
noncomputable def usedC (s : ℕ) (R : List V) : Option ℕ :=
  match R with
  | v :: u :: _ =>
    if h : s < (nbL G u v).length then
      (if CoinC P u v (nbL G u v)[s] then some (recs P R.reverse).length else none)
    else none
  | _ => none

/-- The reversed prefix of the walk after `t` steps. -/
noncomputable def genL (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) : ℕ → List V
  | 0 => [u₁, u₀]
  | t + 1 => gstep G P (x t) c (genL u₀ u₁ x c t)

theorem genL_succ (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) (t : ℕ) :
    genL G P u₀ u₁ x c (t + 1) = gstep G P (x t) c (genL G P u₀ u₁ x c t) := rfl

theorem gstep_congr {s : ℕ} {c c' : ℕ → Bool} {R : List V}
    (h : ∀ m, usedC G P s R = some m → c m = c' m) : gstep G P s c R = gstep G P s c' R := by
  match R, h with
  | [], _ => rfl
  | [_], _ => rfl
  | v :: u :: rest, h =>
    simp only [gstep]
    simp only [usedC] at h
    by_cases h1 : s < (nbL G u v).length
    · rw [dif_pos h1, dif_pos h1]
      by_cases h2 : CoinC P u v (nbL G u v)[s]
      · rw [if_pos h2, if_pos h2]
        rw [dif_pos h1, if_pos h2] at h
        rw [h _ rfl]
      · rw [if_neg h2, if_neg h2]
    · rw [dif_neg h1, dif_neg h1]

/-- **The walk only depends on the coins used at its coin steps.** -/
theorem genL_congr (u₀ u₁ : V) (x : ℕ → ℕ) {c c' : ℕ → Bool} : ∀ t,
    (∀ t' < t, ∀ m, usedC G P (x t') (genL G P u₀ u₁ x c t') = some m → c m = c' m) →
    genL G P u₀ u₁ x c t = genL G P u₀ u₁ x c' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := genL_congr u₀ u₁ x t (fun t' ht' => h t' (by omega))
    rw [genL_succ, genL_succ, ← ih]
    exact gstep_congr G P (h t (by omega))

theorem gstep_ext (s : ℕ) (c : ℕ → Bool) (R : List V) : ∃ T, gstep G P s c R = T ++ R := by
  match R with
  | [] => exact ⟨[], rfl⟩
  | [_] => exact ⟨[], rfl⟩
  | v :: u :: rest =>
    simp only [gstep]
    by_cases h1 : s < (nbL G u v).length
    · rw [dif_pos h1]; exact ⟨[_], rfl⟩
    · rw [dif_neg h1]; exact ⟨[], rfl⟩

theorem genL_ext (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) {t t' : ℕ} (h : t ≤ t') :
    ∃ T, genL G P u₀ u₁ x c t' = T ++ genL G P u₀ u₁ x c t := by
  induction t', h using Nat.le_induction with
  | base => exact ⟨[], rfl⟩
  | succ t' _ ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := gstep_ext G P (x t') c (genL G P u₀ u₁ x c t')
    exact ⟨T' ++ T, by rw [genL_succ, hT', hT, List.append_assoc]⟩

/-- Records of the reversed prefix after `t` steps. -/
noncomputable def recT (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) (t : ℕ) : List (V × V × Bool) :=
  recs P (genL G P u₀ u₁ x c t).reverse

theorem recT_prefix (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) {t t' : ℕ} (h : t ≤ t') :
    recT G P u₀ u₁ x c t <+: recT G P u₀ u₁ x c t' := by
  obtain ⟨T, hT⟩ := genL_ext G P u₀ u₁ x c h
  unfold recT
  rw [hT, List.reverse_append]
  exact recs_prefix_append P _ _

theorem recs_gstep_le (s : ℕ) (c : ℕ → Bool) (R : List V) :
    (recs P (gstep G P s c R).reverse).length ≤ (recs P R.reverse).length + 1 := by
  obtain ⟨T, hT⟩ := gstep_ext G P s c R
  match R with
  | [] => simp [gstep]
  | [_] => simp [gstep]
  | v :: u :: rest =>
    simp only [gstep]
    by_cases h1 : s < (nbL G u v).length
    · rw [dif_pos h1, List.reverse_cons]; exact recs_length_snoc_le P _ _
    · rw [dif_neg h1]; omega

theorem recT_succ_le (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) (t : ℕ) :
    (recT G P u₀ u₁ x c (t + 1)).length ≤ (recT G P u₀ u₁ x c t).length + 1 :=
  recs_gstep_le G P (x t) c _

theorem genL_shape (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) (t : ℕ) :
    ∃ v u rest, genL G P u₀ u₁ x c t = v :: u :: rest := by
  induction t with
  | zero => exact ⟨u₁, u₀, [], rfl⟩
  | succ t ih =>
    obtain ⟨T, hT⟩ := gstep_ext G P (x t) c (genL G P u₀ u₁ x c t)
    obtain ⟨v, u, rest, h⟩ := ih
    rw [genL_succ, hT, h]
    match T with
    | [] => exact ⟨v, u, rest, rfl⟩
    | [a] => exact ⟨a, v, u :: rest, rfl⟩
    | a :: b :: T => exact ⟨a, b, T ++ v :: u :: rest, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem prefix_getElem? {α : Type*} {xs ys : List α} (h : xs <+: ys) {i : ℕ} (hi : i < xs.length) :
    xs[i]? = ys[i]? := by
  obtain ⟨_, rfl⟩ := h
  exact (List.getElem?_append_left hi).symm

variable {P}

theorem fwdV_eq {v : V} (hv : IsInt P v) :
    fwdV P v = P[pos P v + 1]'(by have := hv.2.2; omega) := by
  unfold fwdV
  rw [List.getElem?_eq_getElem (by have := hv.2.2; omega)]
  rfl

theorem bwdV_eq {v : V} (hv : IsInt P v) :
    bwdV P v = P[pos P v - 1]'(by have := hv.2.2; omega) := by
  unfold bwdV
  rw [List.getElem?_eq_getElem (by have := hv.2.2; omega)]
  rfl

theorem PE_fwdV (hP : P.Nodup) {v : V} (hv : IsInt P v) : PE P v (fwdV P v) := by
  rw [fwdV_eq hv]; exact (int_nbrs hP hv).1

theorem PE_bwdV (hP : P.Nodup) {v : V} (hv : IsInt P v) : PE P v (bwdV P v) := by
  rw [bwdV_eq hv]; exact (int_nbrs hP hv).2.1

theorem pos_fwdV (hP : P.Nodup) {v : V} (hv : IsInt P v) : pos P (fwdV P v) = pos P v + 1 := by
  rw [fwdV_eq hv, pos_getElem hP]

theorem pos_bwdV (hP : P.Nodup) {v : V} (hv : IsInt P v) : pos P (bwdV P v) = pos P v - 1 := by
  rw [bwdV_eq hv, pos_getElem hP]

theorem fwdV_ne_bwdV (hP : P.Nodup) {v : V} (hv : IsInt P v) : fwdV P v ≠ bwdV P v := by
  rw [fwdV_eq hv, bwdV_eq hv]; exact (int_nbrs hP hv).2.2

variable (P)

/-- The step at a coin step. -/
theorem gstep_used {s : ℕ} {R : List V} {m : ℕ} (h : usedC G P s R = some m) :
    ∃ v u rest, R = v :: u :: rest ∧ m = (recs P R.reverse).length ∧ ¬ PE P u v ∧ IsInt P v ∧
      ∀ c : ℕ → Bool, gstep G P s c R = (if c m then fwdV P v else bwdV P v) :: R := by
  match R, h with
  | v :: u :: rest, h =>
    simp only [usedC] at h
    by_cases h1 : s < (nbL G u v).length
    · rw [dif_pos h1] at h
      by_cases h2 : CoinC P u v (nbL G u v)[s]
      · rw [if_pos h2, Option.some.injEq] at h
        refine ⟨v, u, rest, rfl, h.symm, h2.1, h2.2.1, fun c => ?_⟩
        simp only [gstep]
        rw [dif_pos h1, if_pos h2, ← h]
      · rw [if_neg h2] at h; simp at h
    · rw [dif_neg h1] at h; simp at h

/-- The records after a coin step: one new ordinary record, the direction chosen by the coin. -/
theorem recs_gstep_used (hP : P.Nodup) {s : ℕ} {R : List V} {m : ℕ}
    (h : usedC G P s R = some m) :
    ∃ v, IsInt P v ∧ m = (recs P R.reverse).length ∧ ∀ c : ℕ → Bool,
      recs P (gstep G P s c R).reverse =
        recs P R.reverse ++ [(v, if c m then fwdV P v else bwdV P v, false)] := by
  obtain ⟨v, u, rest, rfl, hm, hpe, hint, hg⟩ := gstep_used G P h
  refine ⟨v, hint, hm, fun c => ?_⟩
  rw [hg c]
  have e1 : (v :: u :: rest).reverse = rest.reverse ++ [u, v] := by simp
  rw [List.reverse_cons, e1, recs_snoc2]
  have hPE : PE P v (if c m then fwdV P v else bwdV P v) := by
    split_ifs
    · exact PE_fwdV hP hint
    · exact PE_bwdV hP hint
  rw [if_pos ⟨hpe, hPE⟩]
  simp [hint]

/-- At a step that is not a coin step, every new record is exceptional. -/
theorem recs_gstep_unused {s : ℕ} {R : List V} (h : usedC G P s R = none) (c : ℕ → Bool) :
    ∀ r, recs P (gstep G P s c R).reverse = recs P R.reverse ++ [r] → r.2.2 = true := by
  intro r hr
  match R, h, hr with
  | [], _, hr => simp [gstep] at hr
  | [_], _, hr => simp [gstep] at hr
  | v :: u :: rest, h, hr =>
    simp only [usedC] at h
    simp only [gstep] at hr
    by_cases h1 : s < (nbL G u v).length
    · rw [dif_pos h1] at h hr
      by_cases h2 : CoinC P u v (nbL G u v)[s]
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2] at hr
        have e1 : (v :: u :: rest).reverse = rest.reverse ++ [u, v] := by simp
        rw [List.reverse_cons, e1, recs_snoc2] at hr
        split_ifs at hr with h3
        · have := List.append_cancel_left hr
          simp only [List.cons.injEq, and_true] at this
          rw [← this]
          have hni : ¬ IsInt P v := fun hi => h2 ⟨h3.1, hi, h3.2⟩
          simp [hni]
        · simp at hr
    · rw [dif_neg h1] at hr; simp at hr

theorem recs_initial (u₀ u₁ : V) : ∀ r ∈ recs P [u₀, u₁], r.2.2 = true := by
  rw [recs_pair]
  split_ifs <;> simp

/-- **The coin of every ordinary record is its direction along `P`.** -/
theorem genL_coin_inv (hP : P.Nodup) (u₀ u₁ : V) (x : ℕ → ℕ) (c : ℕ → Bool) : ∀ t i r,
    (recT G P u₀ u₁ x c t)[i]? = some r → r.2.2 = false →
      c i = decide (pos P r.1 < pos P r.2.1) := by
  intro t
  induction t with
  | zero =>
    intro i r hr hex
    have hmem : r ∈ recs P [u₀, u₁] := List.mem_of_getElem? (by simpa [recT, genL] using hr)
    have := recs_initial P u₀ u₁ r hmem
    rw [hex] at this; simp at this
  | succ t ih =>
    intro i r hr hex
    have hpre : recT G P u₀ u₁ x c t <+: recT G P u₀ u₁ x c (t + 1) :=
      recT_prefix G P u₀ u₁ x c (Nat.le_succ t)
    have hlen := recT_succ_le G P u₀ u₁ x c t
    by_cases hi : i < (recT G P u₀ u₁ x c t).length
    · apply ih i r _ hex
      rw [← hr]
      exact prefix_getElem? hpre hi
    · -- the new record
      have hi' : i < (recT G P u₀ u₁ x c (t + 1)).length := (List.getElem?_eq_some_iff.1 hr).1
      have hieq : i = (recT G P u₀ u₁ x c t).length := by omega
      obtain ⟨T, hT⟩ := hpre
      have hTlen : T.length = 1 := by
        have := congrArg List.length hT; simp only [List.length_append] at this; omega
      obtain ⟨r', rfl⟩ : ∃ r', T = [r'] := by
        match T, hTlen with
        | [r'], _ => exact ⟨r', rfl⟩
      have hr' : r' = r := by
        rw [← hT, hieq, List.getElem?_append_right (le_refl _)] at hr
        simpa using hr
      subst hr'
      cases hu : usedC G P (x t) (genL G P u₀ u₁ x c t) with
      | none =>
        have := recs_gstep_unused G P hu c r' hT.symm
        rw [hex] at this; simp at this
      | some m =>
        obtain ⟨v, hint, hm, hv⟩ := recs_gstep_used G P hP hu
        have hrec : recT G P u₀ u₁ x c (t + 1) = recT G P u₀ u₁ x c t ++
            [(v, if c m then fwdV P v else bwdV P v, false)] := hv c
        rw [hrec] at hT
        have hr'' := List.append_cancel_left hT
        simp only [List.cons.injEq, and_true] at hr''
        subst hr''
        have hmi : m = i := by rw [hieq]; exact hm
        subst hmi
        simp only
        cases hcm : c m
        · simp only [Bool.false_eq_true, if_false]
          rw [pos_bwdV hP hint]
          have := hint.2.1
          symm
          rw [decide_eq_false_iff_not]
          omega
        · simp only [if_true]
          rw [pos_fwdV hP hint]
          simp

end Gen

end CritFPTAS.W2
