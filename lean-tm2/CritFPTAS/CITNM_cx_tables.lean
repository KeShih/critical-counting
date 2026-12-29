import CritFPTAS.CITNM_cx_entries
import CritFPTAS.CITNM_cx_fin

/-! CN-M2, norm sums, matrix products and final rounding (CITNMDefs.lean:467–471,517–546).
All summand bounds are uniform before the table index is supplied. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

variable {a b S : ℕ}

theorem abs_entry (a : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S : ℕ} {cd : CutDM V d},
    CutBd S cd a → ∀ k i, QB S (readM cd.W k i >>= absQM) e := by
  apply Exists.intro
  intro V d S cd hc k i
  apply Bd.qbind
  · exact hc.len.mat hc.len _ _ _
  have hw := hc.w k i
  have ht := (((hw.plus 2).pow 2).times 2).sub (absQM_time_le _)
  have hs : Bd S (sizeQ (absQM (cd.W k i)).val) a := by
    rw [NV.absQM_val]
    rcases abs_choice (cd.W k i) with h|h
    · rw [h]; exact hw
    · rw [h, sizeQ_neg]; exact hw
  exact ht.add hs

theorem norm_bound (a : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S : ℕ} {cd : CutDM V d},
    CutBd S cd a → QB S (wNormM cd) e := by
  obtain ⟨u, hu⟩ := abs_entry a
  obtain ⟨v, hv⟩ := sum_bound a u
  obtain ⟨w, hw⟩ := sum_bound a v
  apply Exists.intro
  intro V d S cd hc
  unfold wNormM
  apply qstep
  · apply hw hc.len
    exact fun k => hv hc.len (hu hc k)
  intro x hx
  have h1 := oneQ hx.two
  exact (hx.arith h1).add (hx.qadd h1)

theorem dot_entry (a b : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S : ℕ} {cb : CutDM V d}
    {g : Fin cb.cs.length → ℚ}, CutBd S cb a → (∀ i, Bd S (sizeQ (g i)) b) →
    ∀ i j, QB S (do
      let gi ← readF g j
      let w ← readM cb.W i j
      mulQ gi w) e := by
  apply Exists.intro
  intro V d S cb g hb hg i j
  apply Bd.qbind
  · exact hb.len.read _ _
  apply Bd.qbind
  · exact hb.len.mat hb.len _ _ _
  exact (hg j).product (hb.w i j)

theorem sandwich_entry (a b : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S : ℕ} {ca cb : CutDM V d}
    {G : Fin ca.cs.length → Fin cb.cs.length → ℚ}, CutBd S ca a → CutBd S cb a →
    (∀ k i, Bd S (sizeQ (G k i)) b) → ∀ k i l j, QB S (do
      let w1 ← readM ca.W k l
      let g ← readM G l j
      let w2 ← readM cb.W i j
      let x ← mulQ w1 g
      mulQ x w2) e := by
  apply Exists.intro
  intro V d S ca cb G ha hb hg k i l j
  apply Bd.qbind
  · exact ha.len.mat ha.len _ _ _
  apply Bd.qbind
  · exact ha.len.mat hb.len _ _ _
  apply Bd.qbind
  · exact hb.len.mat hb.len _ _ _
  apply Bd.qbind
  · exact (ha.w k l).arith (hg l j)
  exact ((ha.w k l).qmul (hg l j)).product (hb.w i j)

theorem rounded (a b : ℕ) : ∃ e : ℕ, ∀ {S N : ℕ} {m : TimeM ℚ},
    Bd S N a → QB S m b → Bd S (m >>= rndCM N).time e := by
  apply Exists.intro
  intro S N m hN hm
  apply Bd.bind
  · exact hm.tm
  exact ((((hm.sz.add (hN.bits.times 2)).plus 20).pow 2).times 10).sub (rndCM_time_le _ _)

theorem zero_time (hS : 2 ≤ S) (e : ℕ) : Bd S (pure (0 : ℚ) : TimeM ℚ).time e :=
  (qzero hS e).tm

theorem last_table (a b c rE : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S r N : ℕ}
    {cb : CutDM V d} (F : HRec V d → TimeM ℚ), CutBd S cb a → Bd S r rE → Bd S N c →
    (∀ i, QB S (F (cb.cs.get i)) b) →
    Bd S ((do
      let g ← tabF (s := cb.cs.length) fun i' => do
        let c' ← readF cb.cs.get i'
        F c'
      tabF fun k => tabF fun i => do
        let k0 ← eqN k.val 0
        let _ ← ltN i.val cb.cs.length
        if hi : i.val < cb.cs.length then
          if k0 then do
            let sm ← sumF (s := cb.cs.length) fun i' => do
              let gi ← readF g i'
              let w ← readM cb.W ⟨i.val, hi⟩ i'
              mulQ gi w
            rndCM N sm
          else pure 0
        else pure 0) : TimeM (Fin r → Fin r → ℚ)).time e := by
  obtain ⟨u, hu⟩ := dot_entry a b
  obtain ⟨v, hv⟩ := sum_bound a u
  obtain ⟨w, hw⟩ := rounded c v
  apply Exists.intro
  intro V d S r N cb F hb hr hN hF
  apply Bd.bind
  · apply Bd.tab hb.len
    intro i
    apply Bd.bind
    · exact hb.len.read _ _
    exact (hF i).tm
  apply Bd.tab hr
  intro k
  apply Bd.tab hr
  intro i
  apply Bd.bind
  · exact (hr.sub k.isLt.le).ncmp (num hr.two 0)
  apply Bd.bind
  · exact (hr.sub i.isLt.le).ncmp hb.len
  split
  · rename_i hi
    split
    · apply hw hN
      apply hv hb.len
      exact hu (g := fun j => (F (cb.cs.get j)).val) hb (fun j => (hF j).sz) ⟨i.val,hi⟩
    · exact zero_time hr.two _
  · exact zero_time hr.two _

theorem mid_table (a b c rE : ℕ) : ∃ e : ℕ, ∀ {V : Type} {d S r N : ℕ}
    {ca cb : CutDM V d} (F : HRec V d → HRec V d → TimeM ℚ),
    CutBd S ca a → CutBd S cb a → Bd S r rE → Bd S N c →
    (∀ k i, QB S (F (ca.cs.get k) (cb.cs.get i)) b) →
    Bd S ((do
      let Ga ← tabF (s := ca.cs.length) fun a => tabF (s := cb.cs.length) fun b => do
        let x ← readF ca.cs.get a
        let y ← readF cb.cs.get b
        F x y
      tabF fun k => tabF fun i => do
        let _ ← ltN k.val ca.cs.length
        let _ ← ltN i.val cb.cs.length
        if hk : k.val < ca.cs.length then
          if hi : i.val < cb.cs.length then do
            let sm ← sumF (s := ca.cs.length) fun k' => sumF (s := cb.cs.length) fun i' => do
              let w1 ← readM ca.W ⟨k.val, hk⟩ k'
              let g ← readM Ga k' i'
              let w2 ← readM cb.W ⟨i.val, hi⟩ i'
              let x ← mulQ w1 g
              mulQ x w2
            rndCM N sm
          else pure 0
        else pure 0) : TimeM (Fin r → Fin r → ℚ)).time e := by
  obtain ⟨u, hu⟩ := sandwich_entry a b
  obtain ⟨v, hv⟩ := sum_bound a u
  obtain ⟨w, hw⟩ := sum_bound a v
  obtain ⟨z, hz⟩ := rounded c w
  apply Exists.intro
  intro V d S r N ca cb F ha hb hr hN hF
  apply Bd.bind
  · apply Bd.tab ha.len
    intro k
    apply Bd.tab hb.len
    intro i
    apply Bd.bind
    · exact ha.len.read _ _
    apply Bd.bind
    · exact hb.len.read _ _
    exact (hF k i).tm
  apply Bd.tab hr
  intro k
  apply Bd.tab hr
  intro i
  apply Bd.bind
  · exact (hr.sub k.isLt.le).ncmp ha.len
  apply Bd.bind
  · exact (hr.sub i.isLt.le).ncmp hb.len
  split
  · rename_i hk
    split
    · rename_i hi
      apply hz hN
      apply hw ha.len
      intro l
      apply hv hb.len
      exact hu (G := fun l j => (F (ca.cs.get l) (cb.cs.get j)).val) ha hb
        (fun l j => (hF l j).sz) ⟨k.val,hk⟩ ⟨i.val,hi⟩ l
    · exact zero_time hr.two _
  · exact zero_time hr.two _

end CritFPTAS.CITNM.cx
