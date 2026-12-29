import CritFPTAS.CA1V2_P22K_TransitI
import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P22K_A1_3t_cx
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge
import Mathlib.Data.List.Find

/-! # Matrix-cycle transport through a change of clock (packets.md:106–123)

Under D4.cyclesOK each row identifier is unique. Thus list permutation
does not affect the rows found by a tour. The output darts on the tour are
distinct, so the tie-break on the new identifiers does not affect parity.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
open AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ}

theorem rid_injective (d : ℕ) (σ : Equiv.Perm ℕ) :
    Function.Injective (rid d σ) := by
  have left : Function.LeftInverse (rid d σ.symm) (rid d σ) := by
    intro i
    have hd : 0 < d + 5 := by omega
    unfold rid
    rw [Nat.mul_comm (σ _), Nat.mul_add_div hd, Nat.div_eq_of_lt (Nat.mod_lt i hd),
      Nat.add_zero, Equiv.symm_apply_apply, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt i hd),
      Nat.mul_comm, Nat.div_add_mod]
  exact Function.injective_iff_hasLeftInverse.mpr ⟨_,left⟩

theorem rows_recd (σ : Equiv.Perm ℕ) (I : IRec2 d) :
    D4.rows (recd σ I) = (D4.rows I).map (inc σ) := by
  refine Classical.byContradiction fun h => h ?_
  rw [D4.rows, D4.rows]
  exact List.zip_map (f := row σ) (g := rx σ)

variable {σ : Equiv.Perm ℕ} {rs rs' : List (D4.Inc d)}
  (he : rs'.Perm (rs.map (inc σ))) (hc : D4.cyclesOK rs)

include he hc in
private theorem nodup_rid : (rs'.map fun q => q.2.rid).Nodup := by
  apply (he.map fun q => q.2.rid).nodup_iff.mpr
  rw [List.map_map]
  have h := hc.1.map (rid_injective d σ)
  rw [List.map_map] at h
  exact h

include he hc in
private theorem find_rid (i : ℕ) :
    (rs'.find? fun q => q.2.rid == rid d σ i) =
    (rs.find? fun q => q.2.rid == i).map (inc σ) := by
  have uniq : {q ∈ rs' | (q.2.rid == rid d σ i) = true}.Subsingleton := by
    intro q hq y hy
    exact List.inj_on_of_nodup_map (nodup_rid he hc) hq.1 hy.1
      ((eq_of_beq hq.2).trans (eq_of_beq hy.2).symm)
  rw [List.find?_eq_find?_of_perm he uniq, List.find?_map]
  apply congrArg (Option.map (inc σ))
  apply List.find?_congr rfl
  intro q _
  change (rid d σ q.2.rid == rid d σ i) = (q.2.rid == i)
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, (rid_injective d σ).eq_iff]

private theorem tour_succ (l : List (D4.Inc d)) (st n i : ℕ) :
    D4.tour l st (n+1) i = (l.find? fun q => q.2.rid == i).bind fun q =>
      q.2.rcv.bind fun j =>
        if j = st then some [q] else (D4.tour l st n j).bind fun t => some (q :: t) := by
  refine Classical.byContradiction fun h => h ?_
  simp only [D4.tour]
  rfl

include he hc in
private theorem tour_map (st n i : ℕ) :
    D4.tour rs' (rid d σ st) n (rid d σ i) =
      (D4.tour rs st n i).map (List.map (inc σ)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [tour_succ, tour_succ, find_rid he hc]
    cases rs.find? (fun q => q.2.rid == i) with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_some]
      have hr : (inc σ q).2.rcv = q.2.rcv.map (rid d σ) := rfl
      rw [hr]
      cases q.2.rcv with
      | none => rfl
      | some j =>
        simp only [Option.map_some, Option.bind_some, (rid_injective d σ).eq_iff]
        by_cases h : j = st
        · rw [if_pos h, if_pos h]
          rfl
        · rw [if_neg h, if_neg h, ih]
          cases D4.tour rs st n j <;> rfl

private theorem least_map (σ : Equiv.Perm ℕ) (c : List (D4.Inc d))
    (hn : (c.map fun u => u.1.matIO.map Prod.fst).Nodup) :
    D4.leastFirst (c.map (inc σ)) = D4.leastFirst c := by
  cases c with
  | nil => rfl
  | cons a l =>
    have hh (q : D4.Inc d) (hq : q ∈ a :: l) (h : D4.cycleKey a = D4.cycleKey q) : a = q := by
      refine List.inj_on_of_nodup_map hn List.mem_cons_self hq ?_
      unfold D4.cycleKey at h
      cases ha : a.1.matIO <;> cases hb : q.1.matIO <;> simp [ha, hb] at h ⊢
      exact h
    rw [List.map_cons, D4.leastFirst, D4.leastFirst, ← List.map_cons, List.all_map]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    apply forall_congr'
    intro q
    apply forall_congr'
    intro hq
    simp only [Function.comp_apply, decide_eq_true_eq]
    change (D4.cycleKey a < D4.cycleKey q ∨
      D4.cycleKey a = D4.cycleKey q ∧ rid d σ a.2.rid ≤ rid d σ q.2.rid) ↔ _
    by_cases h : D4.cycleKey a = D4.cycleKey q
    · rw [hh q hq h]
      simp
    · simp only [h, false_and, or_false]

include he hc in
theorem cycles :
    D4.cyclesOK rs' ∧ ∀ q ∈ rs, D4.parity rs' (inc σ q) = D4.parity rs q := by
  have hl : rs'.length = rs.length := he.length_eq.trans (List.length_map _)
  constructor
  · refine ⟨nodup_rid he hc, ?_, ?_⟩
    · apply (he.map fun q => q.2.rcv).nodup_iff.mpr
      rw [List.map_map]
      have h := hc.2.1.map (Option.map_injective (rid_injective d σ))
      rw [List.map_map] at h
      exact h
    · intro y hy
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (he.mem_iff.mp hy)
      obtain ⟨c,ht,hlen,hn⟩ := hc.2.2 q hq
      refine ⟨c.map (inc σ), ?_, by simpa using hlen, ?_⟩
      · change D4.tour rs' (rid d σ q.2.rid) rs'.length (rid d σ q.2.rid) = _
        rw [hl, tour_map he hc, ht, Option.map_some]
      · rw [List.map_map]
        exact hn
  · intro q hq
    obtain ⟨c,ht,_,hn⟩ := hc.2.2 q hq
    have ht' : D4.tour rs' (inc σ q).2.rid rs'.length (inc σ q).2.rid = some (c.map (inc σ)) := by
      change D4.tour rs' (rid d σ q.2.rid) rs'.length (rid d σ q.2.rid) = _
      rw [hl, tour_map he hc, ht, Option.map_some]
    unfold D4.parity
    rw [ht', ht]
    simp only [List.length_map, least_map σ c hn]
    rfl

include he hc in
theorem parity_of_row (q : D4.Inc d) (hq : q.1.ch = .mat → q ∈ rs) :
    D4.parity rs' (inc σ q) = D4.parity rs q := by
  by_cases h : q.1.ch = .mat
  · exact (cycles he hc).2 q (hq h)
  · have h' : (inc σ q).1.ch ≠ .mat := h
    rw [D4.parity, D4.parity, if_neg h', if_neg h]

include he hc in
theorem signed (I : IRec2 d) (hrows : ∀ q ∈ D4.rows I, q.1.ch = .mat → q ∈ rs) :
    D4.signed rs' (recd σ I) = recd σ (D4.signed rs I) := by
  have aux (l : List (D4.Inc d)) (hl : ∀ q ∈ l, q.1.ch = .mat → q ∈ rs) (b : Bool) :
      (l.map (inc σ)).foldl (fun b q => b ^^ D4.parity rs' q) b =
        l.foldl (fun b q => b ^^ D4.parity rs q) b := by
    induction l generalizing b with
    | nil => rfl
    | cons q l ih =>
      rw [List.map_cons, List.foldl_cons, List.foldl_cons,
        parity_of_row he hc q (hl q List.mem_cons_self)]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _
  unfold D4.signed
  rw [rows_recd, aux _ hrows]
  rfl


/-! The part's role tape also records the terminal fields relative to the first position. -/

open Finset SC.Words SC.Phi.N.lemmaB_inj_aux
open private CX.in_pad from CritFPTAS.CA1V2_P22K_A1_3t_cx
open private A22.Back.term_span from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge

private def terminalCode {t : ℕ} (a : CA2.Replay d t) (f : ℕ) : Tape :=
  match D4.terminal a with
  | .wd u =>
    match u.st with
    | .CO x y => [1] ++ D4.sideCode f x ++ D4.sideCode f y
    | .CP x => [2] ++ D4.sideCode f x
    | .CD i => [3, i-f]
    | _ => []
  | .ob .. => [0]

private theorem terminalCode_shift {t k : ℕ} {a b : CA2.Replay d t}
    (h : HistShift k a b) (f : ℕ) : terminalCode b (f+k) = terminalCode a f := by
  unfold terminalCode D4.terminal
  rw [h.work, List.getLast?_map]
  cases a.work.getLast? with
  | none => rfl
  | some z =>
    cases z with
    | ob => rfl
    | wd u =>
      cases hst : u.st <;>
        simp [shI, shW, hst, shSt, D4.sideCode, Nat.add_sub_add_right]

private theorem first_recd (σ : Equiv.Perm ℕ) (I : IRec2 d) :
    (recd σ I).base.first = σ I.base.first := by
  refine Classical.byContradiction fun h => h ?_
  unfold IRec.first
  cases h : I.base.str <;> simp [recd, base, h, recTime]

variable {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {q : D11.Record L p x} {I : Part d x.t} {b : CA2.Replay d x.t}

theorem roles (P : Pass L p x v w q σ) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hH : Hist σ I b)
    (he : rs'.Perm (rs.map (inc σ))) (hc : D4.cyclesOK rs)
    (hrows : ∀ r ∈ D4.rows I.recd, r.1.ch = .mat → r ∈ rs) :
    D4.roles b (recd σ I.recd) rs' = D4.roles I.hist I.recd rs := by
  have hpl := placement_of_records L p x P.record
  have hmt := CX.mark_le hr hg hpl hI
  have hm := (CX.in_pad hr hg hpl hI).marks_sub _ (mem_insert_self _ _)
  change I.recd.base.tmark ∈ padIv L.block.g I.recd.base.first I.recd.base.last at hm
  simp only [padIv,mem_Icc,ell0] at hm
  obtain ⟨z,hz,heq⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x v).symm ▸ hpl :
    q.parts ∈ (P21.Occurrence.placed L p x v).map Prod.snd)
  obtain ⟨hfs,hsl⟩ := A22.Back.term_span hr hg
    (show (z.1,q.parts) ∈ P21.Occurrence.placed L p x v by rw [← heq]; exact hz) hI
  have ht := (coverLocalAll L p x v q hr hg P.record I hI).last
  have g1 : 1 ≤ L.block.g := by omega
  have hwin (j : ℕ) (hl : I.recd.base.first - 1 ≤ j)
      (hu : j ≤ I.recd.base.last + L.block.g - 1) (hj : j ≤ x.t) :
      σ j - σ I.recd.base.first = j - I.recd.base.first := by
    have hw := (P.window (i := j) g1 hI (by omega) (by omega)).2.2.1
    omega
  have hs := hwin I.recd.base.term.s (by omega) (by omega) (by omega)
  have hm' := hwin I.recd.base.tmark hm.1 hm.2 hmt
  have hl := hwin I.recd.base.last (by omega) (by omega) ht
  have hh : terminalCode b (σ I.recd.base.first) = terminalCode I.hist I.recd.base.first := by
    rcases hH with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · exact (congrArg (terminalCode b) hk).trans (terminalCode_shift h _)
    · exact ((congrArg (terminalCode I.hist) hk).trans (terminalCode_shift h _)).symm
  have hp :
      (D4.rows (recd σ I.recd)).map (fun r => (D4.parity rs' r).toNat) =
      (D4.rows I.recd).map (fun r => (D4.parity rs r).toNat) := by
    rw [rows_recd, List.map_map]
    exact List.map_congr_left fun r hr => congrArg Bool.toNat (parity_of_row he hc r (hrows r hr))
  unfold D4.roles
  dsimp only
  rw [hp, first_recd]
  change [σ I.recd.base.term.s - σ I.recd.base.first, σ I.recd.base.tmark - σ I.recd.base.first,
    σ I.recd.base.last - σ I.recd.base.first] ++ terminalCode b (σ I.recd.base.first) ++ _ = _
  rw [hs, hm', hl, hh]
  rfl

#print axioms rid_injective
#print axioms rows_recd
#print axioms nodup_rid
#print axioms find_rid
#print axioms tour_succ
#print axioms tour_map
#print axioms least_map
#print axioms cycles
#print axioms parity_of_row
#print axioms signed
#print axioms terminalCode_shift
#print axioms first_recd
#print axioms roles
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
end
