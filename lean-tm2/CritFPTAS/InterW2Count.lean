import CritFPTAS.InterW2Strat

/-!
# `walk_lemma2`, part 4: every simple path has `2^k` preimages (slots × coins)

For a vertex-simple path `Q` from the dart `(u₀, u₁)` of length `l` with `k` records, the walk
generated from slots `x : Fin (l-1) → Fin d` and coins `ω : Fin k → Bool` is `Q` whenever
* at each coin step of `Q` the slot hits one of the two `P`-neighbours (`2` choices), and at every
  other step the slot is that of the next vertex of `Q` (`1` choice): the set `slotSet`;
* the coin of every ordinary record is its direction along `P` (`1` choice), the other coins being
  arbitrary (`2` choices): the set `coinSet`.
The number of coin steps equals the number of ordinary records (`prod_coin_steps`), so the product
set has exactly `2^k` elements (`card_sets`), and `genL_of_sets` shows that each of its elements
generates `Q` (`intersection.md` §4: the walk from the slots, with the fair direction at recorded
arrivals, has the law of the nonbacktracking walk).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.W2

open CritFPTAS.Intersection CritFPTAS.IntersectionBound CritFPTAS.FewCh Finset

section Count

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (P : List V)

/-- Slots as natural numbers. -/
def xN {n d : ℕ} (x : Fin n → Fin d) : ℕ → ℕ := fun t => if h : t < n then (x ⟨t, h⟩ : ℕ) else 0

/-- The slot of `w` at the dart `(u, v)`. -/
noncomputable def slotF {d : ℕ} (hd : 0 < d) (u v w : V) : Fin d :=
  ⟨(nbL G u v).idxOf w % d, Nat.mod_lt _ hd⟩

/-- The allowed slots at step `t` for the path `Q`. -/
noncomputable def slotSet {d : ℕ} (hd : 0 < d) (u₀ : V) (Q : List V) (t : ℕ) : Finset (Fin d) :=
  if CoinC P (Q.getD t u₀) (Q.getD (t + 1) u₀) (Q.getD (t + 2) u₀) then
    {slotF G hd (Q.getD t u₀) (Q.getD (t + 1) u₀) (fwdV P (Q.getD (t + 1) u₀)),
      slotF G hd (Q.getD t u₀) (Q.getD (t + 1) u₀) (bwdV P (Q.getD (t + 1) u₀))}
  else {slotF G hd (Q.getD t u₀) (Q.getD (t + 1) u₀) (Q.getD (t + 2) u₀)}

/-- The allowed coins for the record list `rs`. -/
def coinSet (rs : List (V × V × Bool)) (i : ℕ) : Finset Bool :=
  match rs[i]? with
  | some r => if r.2.2 = false then {decide (pos P r.1 < pos P r.2.1)} else univ
  | none => univ

theorem nbL_length_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {u v : V} (huv : G.Adj u v) :
    (nbL G u v).length ≤ d := by
  unfold nbL; rw [Finset.length_toList]; exact card_nbr_le hdeg huv

theorem mem_nbL {u v w : V} : w ∈ nbL G u v ↔ w ∈ nbr G u v := by
  unfold nbL; exact Finset.mem_toList

theorem slotF_val {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1) {u v w : V}
    (huv : G.Adj u v) (hw : w ∈ nbr G u v) : (slotF G hd u v w : ℕ) = (nbL G u v).idxOf w := by
  unfold slotF
  simp only
  apply Nat.mod_eq_of_lt
  have h1 := List.idxOf_lt_length_of_mem ((mem_nbL G).2 hw)
  have h2 := nbL_length_le G hdeg huv
  omega

theorem gstep_idx {u v w : V} (rest : List V) (c : ℕ → Bool) (hw : w ∈ nbr G u v) :
    ∃ _ : (nbL G u v).idxOf w < (nbL G u v).length,
      gstep G P ((nbL G u v).idxOf w) c (v :: u :: rest) =
        (if CoinC P u v w then
          (if c (recs P (v :: u :: rest).reverse).length then fwdV P v else bwdV P v)
        else w) :: v :: u :: rest := by
  have hlt := List.idxOf_lt_length_of_mem ((mem_nbL G).2 hw)
  refine ⟨hlt, ?_⟩
  simp only [gstep]
  rw [dif_pos hlt]
  simp only [List.getElem_idxOf]

variable {G P}

theorem fwd_mem_nbr (hP : IsSPath G P) {u v : V} (hpe : ¬ PE P u v) (hv : IsInt P v) :
    fwdV P v ∈ nbr G u v := by
  rw [mem_nbr]
  refine ⟨PE_adj hP (PE_fwdV hP.2.1 hv), fun h => hpe ?_⟩
  have := PE_fwdV hP.2.1 hv
  rw [h] at this; exact PE_comm.1 this

theorem bwd_mem_nbr (hP : IsSPath G P) {u v : V} (hpe : ¬ PE P u v) (hv : IsInt P v) :
    bwdV P v ∈ nbr G u v := by
  rw [mem_nbr]
  refine ⟨PE_adj hP (PE_bwdV hP.2.1 hv), fun h => hpe ?_⟩
  have := PE_bwdV hP.2.1 hv
  rw [h] at this; exact PE_comm.1 this

/-- At a coin step towards `w`, the direction coin equal to the direction of `w` along `P` yields
`w`. -/
theorem coin_dir (hP : P.Nodup) {v w : V} (hv : IsInt P v) (hw : PE P v w) (b : Bool)
    (hb : b = decide (pos P v < pos P w)) :
    (if b then fwdV P v else bwdV P v) = w := by
  obtain ⟨-, hwP, hpos⟩ := (PE_iff hP).1 hw
  subst hb
  by_cases h : pos P v < pos P w
  · rw [decide_eq_true h, if_pos rfl]
    apply pos_inj (PE_mem (PE_fwdV hP hv)).2 hwP
    rw [pos_fwdV hP hv]; omega
  · rw [decide_eq_false h, if_neg (by simp)]
    apply pos_inj (PE_mem (PE_bwdV hP hv)).2 hwP
    rw [pos_bwdV hP hv]; omega

omit [Fintype V] [DecidableEq V] in
theorem getD_eq_get {Q : List V} (u₀ : V) {n : ℕ} (h : n < Q.length) : Q.getD n u₀ = Q[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

omit [Fintype V] [DecidableEq V] in
theorem take_succ_getD {Q : List V} (u₀ : V) {n : ℕ} (h : n < Q.length) :
    Q.take (n + 1) = Q.take n ++ [Q.getD n u₀] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getD_eq_get u₀ h]
  simp

omit [Fintype V] [DecidableEq V] in
theorem take_two_more {Q : List V} (u₀ : V) {n : ℕ} (h : n + 2 ≤ Q.length) :
    Q.take (n + 2) = Q.take n ++ [Q.getD n u₀, Q.getD (n + 1) u₀] := by
  have e1 := take_succ_getD u₀ (show n + 1 < Q.length by omega)
  have e2 := take_succ_getD u₀ (show n < Q.length by omega)
  rw [show n + 1 + 1 = n + 2 from rfl] at e1
  rw [e1, e2]
  simp

/-- **Every element of the product set generates `Q`.** -/
theorem genL_of_sets {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hP : IsSPath G P)
    {u₀ u₁ : V} {l k : ℕ} {Q : List V} (hQ : IsSPath G Q) (hlen : Q.length = l + 1)
    (h01 : Q.take 2 = [u₀, u₁]) (hk : (recs P Q).length = k)
    (x : Fin (l - 1) → Fin d)
    (hx : x ∈ Fintype.piFinset (fun t : Fin (l - 1) => slotSet G P hd u₀ Q t.val))
    (ω : Fin k → Bool) (hω : ω ∈ Fintype.piFinset (fun i : Fin k => coinSet P (recs P Q) i)) :
    ∀ t ≤ l - 1, genL G P u₀ u₁ (xN x) (pad ω) t = (Q.take (t + 2)).reverse := by
  intro t
  induction t with
  | zero => intro _; rw [h01]; rfl
  | succ t ih =>
    intro ht
    rw [genL_succ, ih (by omega)]
    have htl : t + 2 < Q.length := by omega
    rw [take_two_more u₀ (by omega : t + 2 ≤ Q.length), List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    set u := Q.getD t u₀ with hu
    set v := Q.getD (t + 1) u₀ with hv
    set w := Q.getD (t + 2) u₀ with hw
    have hxt : xN x t = (x ⟨t, by omega⟩ : ℕ) := by unfold xN; rw [dif_pos (by omega)]
    have hxs := Fintype.mem_piFinset.1 hx ⟨t, by omega⟩
    rw [hxt]
    -- `Q` is a nonbacktracking walk
    have hQe : Q = Q.take t ++ [u, v, w] ++ Q.drop (t + 3) := by
      rw [show [u, v, w] = [u, v] ++ [w] by rfl, ← List.append_assoc,
        ← take_two_more u₀ (by omega : t + 2 ≤ Q.length), ← take_succ_getD u₀ htl,
        List.take_append_drop]
    have hadj : G.Adj u v ∧ G.Adj v w ∧ u ≠ w := by
      have hch := hQ.2.2
      have hnd := hQ.2.1
      rw [hQe] at hch hnd
      rw [List.append_assoc, List.isChain_append] at hch
      obtain ⟨-, hch2, -⟩ := hch
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch2
      refine ⟨hch2.1, hch2.2.1, ?_⟩
      intro huw
      rw [List.append_assoc, List.nodup_append] at hnd
      have := (List.nodup_append.1 hnd.2.1).1
      simp [huw] at this
    have hwn : w ∈ nbr G u v := (mem_nbr).2 ⟨hadj.2.1, fun h => hadj.2.2 h.symm⟩
    -- records of the prefix
    have hrec : recs P (Q.take (t + 3)) = recs P (Q.take t ++ [u, v]) ++
        (if ¬ PE P u v ∧ PE P v w then [(v, w, !decide (IsInt P v))] else []) := by
      rw [show t + 3 = (t + 2) + 1 by omega, take_succ_getD u₀ htl,
        take_two_more u₀ (by omega : t + 2 ≤ Q.length), recs_snoc2]
    have hpre : recs P (Q.take (t + 3)) <+: recs P Q := by
      have := recs_prefix_append P (Q.take (t + 3)) (Q.drop (t + 3))
      rwa [List.take_append_drop] at this
    have hrev : (v :: u :: (Q.take t).reverse).reverse = Q.take t ++ [u, v] := by simp
    have hfin : w :: v :: u :: (Q.take t).reverse = (Q.take (t + 1 + 2)).reverse := by
      rw [show t + 1 + 2 = (t + 2) + 1 by omega, take_succ_getD u₀ htl,
        take_two_more u₀ (by omega : t + 2 ≤ Q.length)]
      simp [hu, hv, hw]
    unfold slotSet at hxs
    by_cases hco : CoinC P u v w
    · rw [if_pos hco] at hxs
      have hfw := fwd_mem_nbr hP hco.1 hco.2.1
      have hbw := bwd_mem_nbr hP hco.1 hco.2.1
      -- the coin of the new (ordinary) record
      set m := (recs P (Q.take t ++ [u, v])).length with hm
      have hnew : recs P (Q.take (t + 3)) = recs P (Q.take t ++ [u, v]) ++ [(v, w, false)] := by
        rw [hrec, if_pos ⟨hco.1, hco.2.2⟩]; simp [hco.2.1]
      have hmk : m < k := by
        have := hpre.length_le; rw [hnew] at this; simp at this; omega
      have hget : (recs P Q)[m]? = some (v, w, false) := by
        rw [← prefix_getElem? hpre (by rw [hnew]; simp [hm]), hnew,
          List.getElem?_append_right (le_refl _)]
        simp
      have hωm := Fintype.mem_piFinset.1 hω ⟨m, hmk⟩
      unfold coinSet at hωm
      simp only at hωm
      rw [hget] at hωm
      simp only [if_true, Finset.mem_singleton] at hωm
      have hpad : pad ω m = decide (pos P v < pos P w) := by
        unfold pad; rw [dif_pos hmk]; exact hωm
      have hcoin : (if pad ω m then fwdV P v else bwdV P v) = w :=
        coin_dir hP.2.1 hco.2.1 hco.2.2 _ hpad
      rcases Finset.mem_insert.1 hxs with hs | hs
      · rw [hs, slotF_val G hd hdeg hadj.1 hfw]
        obtain ⟨-, hg⟩ := gstep_idx G P (Q.take t).reverse (pad ω) hfw
        rw [hg, if_pos ⟨hco.1, hco.2.1, PE_fwdV hP.2.1 hco.2.1⟩, hrev, ← hm, hcoin, hfin]
      · rw [Finset.mem_singleton] at hs
        rw [hs, slotF_val G hd hdeg hadj.1 hbw]
        obtain ⟨-, hg⟩ := gstep_idx G P (Q.take t).reverse (pad ω) hbw
        rw [hg, if_pos ⟨hco.1, hco.2.1, PE_bwdV hP.2.1 hco.2.1⟩, hrev, ← hm, hcoin, hfin]
    · rw [if_neg hco, Finset.mem_singleton] at hxs
      rw [hxs, slotF_val G hd hdeg hadj.1 hwn]
      obtain ⟨-, hg⟩ := gstep_idx G P (Q.take t).reverse (pad ω) hwn
      rw [hg, if_neg hco, hfin]

end Count

end CritFPTAS.W2
