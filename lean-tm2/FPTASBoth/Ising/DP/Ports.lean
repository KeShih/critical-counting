import FPTASBoth.Ising.Params
import FPTASBoth.Ising.Read
import FPTASBoth.Loop

/-! Slot assignment on the actual list of edges. A scan of the first ends
precedes a scan of the second ends. Both ends of a loop take distinct slots.
The row number and slot number are unary, while vertex names stay binary. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising.DP

abbrev Port := ℕ × ℕ
abbrev encPort : Port ↪ List Bool := encProd encNat encUnary
abbrev Run := List Row × ℕ
abbrev encRun : Run ↪ List Bool := encProd (encList encRow) encUnary

def atRow (l : List Row) (i : ℕ) : Row := l.getD i (0,0,0)

def owner (l : List Row) (fstEnd : Bool) (i : ℕ) : ℕ :=
  if fstEnd then (atRow l i).1 else (atRow l i).2.1

def ordinal (l : List Row) (fstEnd : Bool) (i : ℕ) : ℕ :=
  if fstEnd then i else l.length + i

def countBefore (l : List Row) (fstEnd : Bool) (v cut : ℕ) : ℕ :=
  ((List.range l.length).filter fun i =>
    decide (owner l fstEnd i = v ∧ ordinal l fstEnd i < cut)).length

def rank (l : List Row) (v cut : ℕ) : ℕ :=
  countBefore l true v cut + countBefore l false v cut

def site (l : List Row) (fstEnd : Bool) (i : ℕ) : Port :=
  let v := owner l fstEnd i
  (v, rank l v (ordinal l fstEnd i))

def move (base p : Port) : Port :=
  (p.1, if p.1 = base.1 then
     (if p.2 = base.2 then 0 else if p.2 = 0 then base.2 else p.2)
   else p.2)

def endpoint (r : Run) (fstEnd : Bool) (i : ℕ) : Port :=
  move (site r.1 true r.2) (site r.1 fstEnd i)

section Certificates
variable {A : Type} {e : A ↪ List Bool} {l : A → List Row} {i v cut : A → ℕ}
  {b : A → Bool}

theorem atRow_poly (hl : ComputableInPolyTime l e (encList encRow))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => atRow (l a) (i a)) e encRow :=
  listGetDWithInput hl hi (0,0,0)

theorem owner_poly (hl : ComputableInPolyTime l e (encList encRow))
    (hb : ComputableInPolyTime b e encBool) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => owner (l a) (b a) (i a)) e encNat := by
  have h := atRow_poly hl hi
  exact ComputableInPolyTime.ite hb h.fst' h.snd'.fst'

theorem ordinal_poly (hl : ComputableInPolyTime l e (encList encRow))
    (hb : ComputableInPolyTime b e encBool) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => ordinal (l a) (b a) (i a)) e encUnary :=
  ComputableInPolyTime.ite hb hi (unary_add' (length_list' hl) hi)

theorem countBefore_poly (s : Bool) (hl : ComputableInPolyTime l e (encList encRow))
    (hv : ComputableInPolyTime v e encNat) (hc : ComputableInPolyTime cut e encUnary) :
    ComputableInPolyTime (fun a => countBefore (l a) s (v a) (cut a)) e encUnary := by
  have ha := ComputableInPolyTime.fst e encUnary
  have hj := ComputableInPolyTime.snd e encUnary
  have ho := owner_poly (hl.comp ha) (ComputableInPolyTime.const s) hj
  have ht := ordinal_poly (hl.comp ha) (ComputableInPolyTime.const s) hj
  have htest := decide_and (ho.decide_eq' (hv.comp ha)) (unary_lt' ht (hc.comp ha))
  exact length_list' (filterWith htest id' (ComputableInPolyTime.range.comp (length_list' hl)))

theorem site_poly (hl : ComputableInPolyTime l e (encList encRow))
    (hb : ComputableInPolyTime b e encBool) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => site (l a) (b a) (i a)) e encPort := by
  have hv := owner_poly hl hb hi
  have hc := ordinal_poly hl hb hi
  exact hv.prod (unary_add' (countBefore_poly true hl hv hc) (countBefore_poly false hl hv hc))

theorem move_poly {u p : A → Port} (hu : ComputableInPolyTime u e encPort)
    (hp : ComputableInPolyTime p e encPort) :
    ComputableInPolyTime (fun a => move (u a) (p a)) e encPort := by
  have hz : ComputableInPolyTime (fun _ : A => 0) e encUnary := ComputableInPolyTime.const _
  have hs := ite_decide (hp.snd'.decide_eq' hu.snd') hz
    (ite_decide (hp.snd'.decide_eq' hz) hu.snd' hp.snd')
  exact hp.fst'.prod (ite_decide (hp.fst'.decide_eq' hu.fst') hs hp.snd')

theorem endpoint_poly {r : A → Run} (hr : ComputableInPolyTime r e encRun)
    (hb : ComputableInPolyTime b e encBool) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => endpoint (r a) (b a) (i a)) e encPort :=
  move_poly (site_poly hr.fst' (ComputableInPolyTime.const true) hr.snd')
    (site_poly hr.fst' hb hi)

end Certificates

section Exact
variable {n Δ : ℕ}

def packPort (p : Fin n × Fin Δ) : Port := (p.1.val, p.2.val)

@[simp] theorem packPort_eq {u v : Fin n × Fin Δ} :
    packPort u = packPort v ↔ u = v := by
  simp only [packPort, Prod.mk.injEq, ← Fin.ext_iff, Prod.ext_iff]

theorem move_eq (u v : Fin n) (i j : Fin Δ) :
    move (u.val,i.val) (v.val,j.val) = packPort (v,(frontSwap u i (v,j)).2) := by
  by_cases h : v = u
  · subst v
    simp only [move, packPort, frontSwap, ite_true, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl
  · have hn : v.val ≠ u.val := fun he => h (Fin.ext he)
    simp [move, packPort, frontSwap, h, hn]

variable (x : Checked Δ)

theorem atRow_eq (i : Fin x.val.2.1.length) :
    atRow x.val.2.1 i.val = x.val.2.1[i.val] :=
  List.getD_eq_getElem _ _ i.isLt

private theorem filter_count (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (l.filter fun i => decide (p i)).length =
      (l.map fun i => if p i then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : p i <;> simp [h, ih, Nat.add_comm]

theorem rank_eq (s : Fin x.val.2.1.length ⊕ Fin x.val.2.1.length) :
    rank x.val.2.1 ((graph x).endOwner s).val (QMultigraph.endCode s).val =
      (graph x).endSlot s := by
  rw [rank, QMultigraph.endSlot, Finset.card_filter, Fintype.sum_sum_type]
  apply congrArg₂ Nat.add
  · rw [countBefore, filter_count, Fin.sum_univ_def]
    symm
    refine congrArg List.sum (map_range_fin _ _ _ ?_)
    intro i
    apply ite_cond_congr
    simp only [owner, atRow_eq, Fin.ext_iff, Fin.lt_def] <;> rfl
  · rw [countBefore, filter_count, Fin.sum_univ_def]
    symm
    refine congrArg List.sum (map_range_fin _ _ _ ?_)
    intro i
    apply ite_cond_congr
    simp only [owner, atRow_eq, Fin.ext_iff, Fin.lt_def] <;> rfl

theorem site_fst (i : Fin x.val.2.1.length) :
    site x.val.2.1 true i.val = packPort ((graph x).fst i, (graph x).slotPf (fits x) i) := by
  change ((atRow x.val.2.1 i.val).1, rank x.val.2.1 (atRow x.val.2.1 i.val).1 i.val) = _
  rw [atRow_eq]
  exact Prod.ext rfl (rank_eq x (.inl i))

theorem site_snd (i : Fin x.val.2.1.length) :
    site x.val.2.1 false i.val = packPort ((graph x).snd i, (graph x).slotPs (fits x) i) := by
  change ((atRow x.val.2.1 i.val).2.1,
    rank x.val.2.1 (atRow x.val.2.1 i.val).2.1 (x.val.2.1.length + i.val)) = _
  rw [atRow_eq]
  exact Prod.ext rfl (rank_eq x (.inr i))

abbrev runAt (k : Fin x.val.2.1.length) : Run := (x.val.2.1,k.val)

theorem endpoint_fst (k i : Fin x.val.2.1.length) :
    endpoint (runAt x k) true i.val =
      packPort ((graph x).fst i, frontPf (graph x).fst ((graph x).slotPf (fits x)) k i) := by
  change move (site x.val.2.1 true k.val) (site x.val.2.1 true i.val) = _
  rw [site_fst, site_fst]
  exact move_eq _ _ _ _

theorem endpoint_snd (k i : Fin x.val.2.1.length) :
    endpoint (runAt x k) false i.val =
      packPort ((graph x).snd i, frontPs (graph x).fst (graph x).snd
        ((graph x).slotPf (fits x)) ((graph x).slotPs (fits x)) k i) := by
  change move (site x.val.2.1 true k.val) (site x.val.2.1 false i.val) = _
  rw [site_fst, site_snd]
  exact move_eq _ _ _ _

end Exact

end FPTASBoth.Ising.DP
