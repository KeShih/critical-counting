import CritFPTAS.CA1V2_P16K3_InwardPivot
import CritFPTAS.CA1V2_P16K3_CleanDecor
import CritFPTAS.CA1V2_P16K3_StaticPrefix
import CritFPTAS.CA1V2_P16K3_InwardFilter
import CritFPTAS.CA1V2_P16K3_B22Swap

/-! Strip the last directional multiplier. All other factors and membership
in the collision-free table are constant on its prefix. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 P21 P7K
open AH.N.RD8S (slotL)
open Classical
open private altAgy.index_inr_eq from CritFPTAS.CA1V2_P16_alt_agy_OptPolicy
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
section Base
variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w w' : Word d x.t}
  {z : Tag d x.t} {I : Part d x.t}

theorem Allowed.prefix (hz : Allowed L p x w z) (hd : 2 ≤ d) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g)
    (hsl : ∀ k : Fin x.t, k.val < lastMark z.2 →
      slotL (letterAt w k) = slotL (letterAt w' k)) :
    Allowed L p x w' z := by
  have hj : ∀ I ∈ z.2, I.recd.base.tmark ≤ lastMark z.2 := fun _ hI => le_lastMark hI
  have hs := hz.strict hd hr hg
  obtain ⟨ha,hp,hk,hc,hl,hu,ho,hcc,hcl,hde,hf,hse,hv⟩ := hz
  exact ⟨ha,hp,hk,hc,hl,hu,ho,hcc,hcl,
    decorate_prefix L p x w w' z.2 ho hde _ hj hs hsl,hf,hse,
    valid_filter L p x w w' z.2 ho hde hv _ hj hs hsl⟩

private theorem mark_of (c : List (Part d t)) {i : ℕ} (hi : i ∈ P7.Stretch.allMarks ∅ c) :
    ∃ I ∈ c, i ∈ I.recd.base.marks := by
  induction c with
  | nil => simp [P7.Stretch.allMarks] at hi
  | cons a c ih =>
    simp only [P7.Stretch.allMarks,empty_union,List.map_cons,List.foldr_cons,mem_union] at hi
    rcases hi with hi|hi
    · exact ⟨a,List.mem_cons_self,hi⟩
    obtain ⟨I,hI,hm⟩ := ih (by rwa [P7.Stretch.allMarks,empty_union])
    exact ⟨I,List.mem_cons_of_mem _ hI,hm⟩

theorem Allowed.inside (hz : Allowed L p x w z) (hd : 2 ≤ d) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (hH : Multi.B22.Hits ∅ z.2)
    (hI : I ∈ z.2) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) :
    ∀ g b, q.1.alt = some (g,b) → 1 ≤ g ∧ q.1.pos + g ≤ lastMark z.2 := by
  intro g b he
  refine ⟨(hz.row hd hr hg hI hq).2.2.2.2.1 g b he,?_⟩
  obtain ⟨J,hJ,hj⟩ := mark_of z.2 (hH I hI q hq g b he).2
  apply le_trans _ (le_lastMark hJ)
  rcases mem_insert.mp hj with hj|hj
  · exact hj.le
  · exact (hz.strict hd hr hg J hJ _ (List.mem_toFinset.mp hj)).le

private theorem Allowed.entry (hz : Allowed L p x w z)
    (e : P7.Entry d) (he : e ∈ P7.ordered x z.2) :
    e.2.1.term ≠ .z4 := by
  obtain ⟨I,hi,q,hq,rfl⟩ := S4c.mem_ordered x he
  exact (hz.opt I hi).2.2.2 q hq

def rowBefore (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample L p x)
    (j : ℕ) (e : P7.Entry d) : ℂ :=
  match D6.index x e.1 e.2 with
  | none => 0
  | some i =>
    (if e.2.1.pos = j then (1 : ℂ) else D8.multiplier x w e.2) *
      altAgy.unitBefore L p x w η e.1 e.2.1 i

theorem Allowed.strip (hz : Allowed L p x w z) (hd : 2 ≤ d) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (η : D6.Sample L p x)
    (j : Fin x.t) (s : Fin d) (hj : j.val = lastMark z.2)
    (k : P7.Occ x z.2) (hp : ((P7.ordered x z.2).get k).2.1.pos = j.val)
    (hs : ((P7.ordered x z.2).get k).2.1.slot = some s.val) :
    unitStoppedRows L p x w z.2 hd η 0 =
      slotMul d (rawSlot (letterAt w j)) s *
        ∏ n : P7.Occ x z.2, rowBefore L p x w η (lastMark z.2) ((P7.ordered x z.2).get n) := by
  have hact : P7.activeReaders L p x w z.2 hd
      (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) = ∅ := by
    refine eq_empty_of_forall_notMem fun n hn => ?_
    exact hz.entry _ (List.get_mem _ n) (mem_filter.mp hn).2.2.1
  have hnm : ((P7.ordered x z.2).get k).2.2.nm = none := by
    have h := List.get_mem (P7.ordered x z.2) k
    obtain ⟨I,hi,q,hq,he⟩ := S4c.mem_ordered x h
    rw [he]
    exact (hz.row hd hr hg hi hq).2.1
  let a := slotMul d (rawSlot (letterAt w j)) s
  have e (n : P7.Occ x z.2) :
      unitFixedRow L p x w hd η ((P7.ordered x z.2).get n) =
        (if n = k then a else 1) *
          rowBefore L p x w η (lastMark z.2) ((P7.ordered x z.2).get n) := by
    have hn := hz.entry _ (List.get_mem _ n)
    unfold unitFixedRow rowBefore
    cases D6.index x ((P7.ordered x z.2).get n).1 ((P7.ordered x z.2).get n).2 with
    | none => exact (mul_zero _).symm
    | some i =>
      dsimp only
      rw [if_neg hn]
      by_cases hnk : n = k
      · subst n
        rw [if_pos (hp.trans hj), if_pos rfl, one_mul, multiplier_eq_slotMul x w _ j s hnm hp hs]
      · have hne : ((P7.ordered x z.2).get n).2.1.pos ≠ lastMark z.2 :=
          fun he => hnk (hz.pos_inj hd hr hg (he.trans (hp.trans hj).symm))
        rw [if_neg hnk, if_neg hne, one_mul]
  unfold unitStoppedRows unitFixedProduct
  rw [hact, prod_empty, mul_one]
  simp_rw [e]
  rw [prod_mul_distrib]
  simp [a]

end Base
section Scalar
variable {d m : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
theorem padded : 2 ≤ (plan hd Q ε h).block.g :=
  le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
variable {w w' : Word d x.t} {z : Tag d x.t} {I : Part d x.t}

def value (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (c : List (Part d x.t)) : ℂ :=
  mon (D8.uGrade c) 1 * (1 : ℂ) ^ D8.zGrade c *
    (Readers.outer (plan hd Q ε h) p x w c η a *
      ((if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0) *
        ∏ n : P7.Occ x c, rowBefore (plan hd Q ε h) p x w η (lastMark c) ((P7.ordered x c).get n))) *
    ∏ k : Fin x.t, Copies.fixed Q (ReplayScale.owners (plan hd Q ε h) p c k)

theorem raw_factor (hr : 1 ≤ p.R) (hz : Allowed (plan hd Q ε h) p x w z)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (j : Fin x.t) (s : Fin d) (hj : j.val = lastMark z.2)
    (k : P7.Occ x z.2) (hp : ((P7.ordered x z.2).get k).2.1.pos = j.val)
    (hs : ((P7.ordered x z.2).get k).2.1.slot = some s.val)
    (θ : Fin x.t → Fin m) :
    rawExact hd Q ε h p x w η a 1 1 0 θ z.2 =
      slotMul d (rawSlot (letterAt w j)) s * value hd Q ε h p x w η a z.2 := by
  have hg := padded hd Q ε h
  unfold rawExact value
  rw [copies_scalar_of_isOpt Q (plan hd Q ε h) p x w θ hz.opt,hz.strip hd hr hg η j s hj k hp hs]
  ac_rfl

private theorem row_prefix (hr : 1 ≤ p.R) (hz : Allowed (plan hd Q ε h) p x w z)
    (hH : Multi.B22.Hits ∅ z.2) (η : D6.Sample (plan hd Q ε h) p x)
    (hsl : ∀ k : Fin x.t, k.val < lastMark z.2 →
      slotL (letterAt w k) = slotL (letterAt w' k))
    (hI : I ∈ z.2) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) :
    rowBefore (plan hd Q ε h) p x w η (lastMark z.2) (I.recd,q) =
      rowBefore (plan hd Q ε h) p x w' η (lastMark z.2) (I.recd,q) := by
  have hg := padded hd Q ε h
  obtain ⟨hp,hn,-,⟨s,hs⟩,-,hstop,hterm⟩ := hz.row hd hr hg hI hq
  have hj := (hz.last_row hd hr hg).1
  have hle := hp.trans (le_lastMark hI)
  have hi := lt_of_le_of_lt hle hj
  have hv := bareVtx_congr_of_slots x.P hj.le hsl
  have hobs : D6.observed x (plan hd Q ε h) p η = D6.observed x (plan hd Q ε h) p η := rfl
  have hind := altAgy.index_inr_eq x I.recd q q.1.pos hi s hn rfl hs
  let i : Fin (x.t+1) := ⟨q.1.pos,Nat.lt_succ_of_lt hi⟩
  unfold rowBefore
  dsimp only
  rw [hind]
  dsimp only
  refine congrArg₂ (· * ·) ?_ ?_
  · by_cases he : q.1.pos = lastMark z.2
    · simp [he]
    have hsc : slotChron w q.1.pos = slotChron w' q.1.pos := by
      unfold slotChron
      rw [dif_pos hi, dif_pos hi]
      exact congrArg some (hsl ⟨q.1.pos, hi⟩ (lt_of_le_of_ne hle he))
    unfold D8.multiplier D8.successor
    rw [hsc]
  by_cases hc : q.1.ch = .fore
  · have hfore := fore_dir_pred_congr hd Q ε h p x i s
      (fun l hl => hv l (hl.trans hle)) hobs
    have hvac : D8.vacancy (plan hd Q ε h) p x w
        (P7.Matrix.env (plan hd Q ε h) p x η (P7.Matrix.initial (plan hd Q ε h) p x)) q.1.pos =
        D8.vacancy (plan hd Q ε h) p x w'
          (P7.Matrix.env (plan hd Q ε h) p x η (P7.Matrix.initial (plan hd Q ε h) p x)) q.1.pos := by
      change ((1 - spinV η.1 (SCB25.bareVtx x.P w q.1.pos) : ℝ) : ℂ) =
        ((1 - spinV η.1 (SCB25.bareVtx x.P w' q.1.pos) : ℝ) : ℂ)
      rw [hv _ hle]
    unfold altAgy.unitBefore
    simp only [hc]
    rw [hvac]
    rcases hterm with ht | ⟨-,n,ht⟩
    · rw [ht]; exact congrArg _ (congrArg Complex.ofReal hfore.1)
    · rw [ht]; exact congrArg _ (congrArg Complex.ofReal (hfore.2 n))
  have ht := hterm.resolve_right fun he => hc he.1
  by_cases hc' : q.1.ch = .stop
  · exact stop_static_pred_congr hd Q ε h p x I.recd q.1 i s (lastMark z.2) hc' ht rfl
      ((hstop hc').trans (le_lastMark hI)) hv hobs
  refine demand_static_pred_congr hd Q ε h p x η I.recd q.1 i s (lastMark z.2)
    ?_ ht rfl hle (hz.inside hd hr hg hH hI hq) hv hsl
  cases he : q.1.ch <;> simp [he] at hc hc' ⊢

theorem value_prefix (hr : 1 ≤ p.R) (hz : Allowed (plan hd Q ε h) p x w z)
    (hH : Multi.B22.Hits ∅ z.2) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (hsl : ∀ k : Fin x.t, k.val < lastMark z.2 →
      slotL (letterAt w k) = slotL (letterAt w' k)) :
    value hd Q ε h p x w η a z.2 = value hd Q ε h p x w' η a z.2 := by
  have hg := padded hd Q ε h
  have ho : Readers.outer (plan hd Q ε h) p x w z.2 η a = Readers.outer (plan hd Q ε h) p x w' z.2 η a := by
    let y := Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2
    have houter (J : Part d x.t) (hi : J ∈ z.2) :
        D9.replay (plan hd Q ε h) p x w y false J * D8.coverFactor (plan hd Q ε h) p x w y J =
        D9.replay (plan hd Q ε h) p x w' y false J * D8.coverFactor (plan hd Q ε h) p x w' y J := by
      rw [hz.replay_true hd hr hg hi w y, hz.replay_true hd hr hg hi w' y,
        cover_prefix (plan hd Q ε h) p x w w' z.2 hz.opt hz.decor (lastMark z.2) (fun _ ht => le_lastMark ht)
          (hz.strict hd hr hg) hsl y J hi]
      rfl
    exact congrArg List.prod (List.map_congr_left houter)
  have he (e : P7.Entry d) (he : e ∈ P7.ordered x z.2) :
      rowBefore (plan hd Q ε h) p x w η (lastMark z.2) e = rowBefore (plan hd Q ε h) p x w' η (lastMark z.2) e := by
    obtain ⟨I,hi,q,hq,rfl⟩ := S4c.mem_ordered x he
    exact row_prefix hd Q ε h p x hr hz hH η hsl hi hq
  have ht : (∏ n : P7.Occ x z.2, rowBefore (plan hd Q ε h) p x w η (lastMark z.2) ((P7.ordered x z.2).get n)) =
      ∏ n : P7.Occ x z.2, rowBefore (plan hd Q ε h) p x w' η (lastMark z.2) ((P7.ordered x z.2).get n) :=
    prod_congr rfl (fun n _ => he _ (List.get_mem _ n))
  unfold value
  rw [ho, ht]

end Scalar
end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
