import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Base
import CritFPTAS.CA1V2_P22K_A2_1_I
import CritFPTAS.CA1V2_P7_Ordinary
import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P7K_S3w_Valid

/-!
# Issuance of standalone records on the actual word

The base module handles routing, syntax, fixed tickets, positive witnesses
and clocks. Here we transport physical level tests under the D10 view and
assemble the remaining estimates into the A2.1 interface.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels
open D10 (Code Ticket Reason)
open private P7.success_trace P7.success_slot P7.named_position P7.atFin_data
  from CritFPTAS.CA1V2_P7_Window

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w v : Word d x.t}
  {r : D11.Record L p x} {U : Finset x.V} {a : D6.Draw x}
  {i j : D6.Index d x.t} {k g B : ℕ}

section Levels

theorem neighbors {n l : ℕ} (hw : (x.P.bareRun w).isSome) (hv : (x.P.bareRun v).isSome)
    (he : D10.fact x w n = D10.fact x v l) : P7.Neighbors x w v n l := by
  have hp : D6.previous x w n = D6.previous x v l := congrArg (fun z => z.2.1) he
  have hz : D6.vertex x w n = D6.vertex x v l := congrArg Prod.fst he
  refine ⟨hp,hz,?_⟩
  by_cases hn : n < x.t
  · have hl := (right_end he).mp hn
    have hs : slotChron w n = slotChron v l := congrArg (fun z => z.2.2) he
    simp only [slotChron,dif_pos hn,dif_pos hl,Option.some.injEq] at hs
    have h := P7.success_slot x w hw n hn
    dsimp only at h
    rw [hp,hz,hs] at h
    rw [P7.success_trace x w hw _ hn,P7.success_trace x v hv _ hl]
    exact h.symm.trans (P7.success_slot x v hv l hl)
  · have hl := mt (right_end he).mpr hn
    simp [trace,show ¬ n+1 ≤ x.t by omega,show ¬ l+1 ≤ x.t by omega]

/-- Only the fields used in the D6 or D10 tests need to be invariant. -/
structure Sync (L : Plan d) (x : Instc d) (w v : Word d x.t)
    (i j : D6.Index d x.t) : Prop where
  len : i.len = j.len
  off : i.off = j.off
  role : D10.rowRole x i = D10.rowRole x j
  valid : j.valid
  center : j.st+j.off ≤ x.t
  pivot : D6.vertex x w (i.st+i.off) = D6.vertex x v (j.st+j.off)
  sites : (D6.physical x w i).map (D6.site x w) = (D6.physical x v j).map (D6.site x v)
  cut : D6.cut x w i (D6.physical x w i) = D6.cut x v j (D6.physical x v j)
  weight : D6.weight x w i (D6.physical x w i) = D6.weight x v j (D6.physical x v j)
  short : D6.short x w L i (D6.physical x w i) = D6.short x v L j (D6.physical x v j)
  pos : D6.vertex x w (((D6.physical x w i).map Prod.fst).getD i.st) =
    D6.vertex x v (((D6.physical x v j).map Prod.fst).getD j.st)

namespace Sync
variable (h : Sync L x w v i j)
include h

theorem pm (s : D6.Status x) :
    D6.promote x w s (D6.physical x w i) = D6.promote x v s (D6.physical x v j) := by
  have he (t : Word d x.t) (b : Option (D6.Label d)) :
      D6.promote x t s b = ((b.map (D6.site x t)).map
        (fun z => s z.1 z.2.1 z.2.2)).getD (fun _ _ => false) := by cases b <;> rfl
  rw [he,h.sites,← he]

theorem first (hd : 2 ≤ d) (s : D6.Status x) (σ : x.V → Bool) :
    D6.testAt x w hd (D6.physical x w) s i σ =
      D6.testAt x v hd (D6.physical x v) s j σ := by
  funext n
  have he := h.sites
  have hp := h.pos
  simp only [D6.testAt,rowS,LvRows.apre,D6.frame,h.pm s,h.cut,hp]
  cases hw : D6.physical x w i <;> cases hv : D6.physical x v j <;>
    simp [hw,hv] at he
  · rfl
  · simp only [he]

theorem ell (s : D6.Status x) (σ : x.V → Bool) :
    ellC (D6.actual x w L s) i σ = ellC (D6.actual x v L s) j σ := by
  have ht (hd : 2 ≤ d) := h.first hd s σ
  have hr : (D6.frame x w (D6.physical x w) s).R i =
      (D6.frame x v (D6.physical x v) s).R j := congrArg (SCTransport.rIdx d) h.weight
  simp only [ellC,D6.actual,D6.represent,D6.first,ht,hr]

theorem hit (hs : D10.shiftedHit L x w a i g k) : D10.shiftedHit L x v a j g k := by
  have he := h.sites
  have hp := h.pos
  unfold D10.shiftedHit at hs ⊢
  split at hs
  · rename_i hd
    rw [dif_pos hd]
    simp only [D6.actual,D6.represent,rowS,LvRows.apre,D6.frame,h.pm a.status,h.cut,hp] at hs ⊢
    cases hw : D6.physical x w i <;> cases hv : D6.physical x v j <;>
      simp [hw,hv] at he hs ⊢
    simpa only [he] using hs
  · contradiction

theorem levels (hl : (i,k) ∈ D10.levels L p x w a) :
    (j,k) ∈ D10.levels L p x v a := by
  classical
  obtain ⟨hm,⟨hr,hs,he,hk,hb⟩,_⟩ := mem_filter.mp hl
  have hstat := (mem_filter.mp hr).2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,(mem_product.mp hm).2⟩,
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.valid⟩,?_⟩,?_,?_,?_,?_⟩,h.center⟩
  · simpa only [D6.actual,D6.represent,h.weight] using hstat
  · exact h.short.symm.trans hs
  · exact (h.ell _ _).symm.trans_le he
  · simpa only [D6.actual,D6.represent,LvRows.R,D6.frame,h.weight] using hk
  · exact (congrArg (k + ·) h.len).symm.trans_le hb

theorem shifted (hl : (i,g,k) ∈ D10.shifted L p x w a) :
    (j,g,k) ∈ D10.shifted L p x v a := by
  classical
  obtain ⟨hm,hs,he,hk,hb,_⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,(mem_product.mp hm).2⟩,
    h.short.symm.trans hs,h.hit he,?_,?_,h.center⟩
  · simpa only [D6.actual,D6.represent,LvRows.R,D6.frame,h.weight] using hk
  · exact (congrArg (fun n => k + (n+g)) h.len).symm.trans_le hb

end Sync


/-- Translate a whole terminal interval by the displacement of its first
vertex. Both endpoints are included, even if the last has no departure. -/
theorem translate (hv : (x.P.bareRun v).isSome) (ha : Agrees x w v U)
    {s e : ℕ} (h : s ≤ e) (ht : e ≤ x.t)
    (hu : ∀ l, s ≤ l → l ≤ e → D6.vertex x w l ∈ U) :
    ∃ b, b+(e-s) ≤ x.t ∧ ∀ n ≤ e-s, D10.fact x w (s+n) = D10.fact x v (b+n) := by
  obtain ⟨b,hb,he⟩ := ha s (h.trans ht) (hu _ le_rfl h)
  suffices ∀ n ≤ e-s, b+n ≤ x.t ∧ D10.fact x w (s+n) = D10.fact x v (b+n) from
    ⟨b,(this _ le_rfl).1,fun n hn => (this n hn).2⟩
  intro n
  induction n with
  | zero => simp [hb,he]
  | succ n ih =>
    intro hn
    obtain ⟨ht',he'⟩ := ih (by omega)
    obtain ⟨j,hj,hj'⟩ := ha (s+n+1) (by omega) (hu _ (by omega) (by omega))
    have eq := adjacent hv ht' hj he' hj'
    subst j
    exact ⟨hj,hj'⟩

structure Segment (x : Instc d) (w : Word d x.t) (U : Finset x.V)
    (i : D6.Index d x.t) : Prop where
  valid : i.valid
  start : i.st ≤ x.t
  off : i.off < max i.len 1
  present : ∀ l, i.st ≤ l → l ≤ i.st + (i.len - 1) → D6.vertex x w l ∈ U

theorem Segment.pivot (h : Segment x w U i) : D6.vertex x w (i.st+i.off) ∈ U :=
  h.present _ (Nat.le_add_right _ _) (by have := h.off; omega)

/-- A request used solely as coordinates for the P7 comparison theorem. -/
def coords (x : Instc d) (w : Word d x.t) (i : D6.Index d x.t) (b : IRec2 d) (q : D4.Inc d) :
    D8.Request x :=
  ⟨w,{b with base := {b.base with term :=
    {b.base.term with s := i.st, e := i.st + (i.len-1)}}},
    ({q.1 with pos := i.st+i.off},q.2),i⟩

theorem sync_window {u t : D6.Window d x.t}
    (hu : Segment x w U (.inl u)) (hv : Segment x v (D11.path x v) (.inl t))
    (hpivot : D10.fact x w (u.1.val+u.2.2.1.val) = D10.fact x v (t.1.val+t.2.2.1.val))
    (he : u.2 = t.2) (b : IRec2 d) (q : D4.Inc d)
    (hal : P7.Aligned x (coords x w (.inl u) b q) (coords x v (.inl t) b q)) :
    Sync L x w v (.inl u) (.inl t) := by
  have hn : P7.Neighbors x w v (u.1.val+u.2.2.1.val) (t.1.val+t.2.2.1.val) :=
    P7.Aligned.side x hal
  have h₁ := hu.valid
  have h₂ := hv.valid
  have h₃ := hu.off
  have h₄ := hv.off
  simp only [Idx13.valid,Idx13.off,Idx13.len] at h₁ h₂ h₃ h₄
  have hs := P7.Neighbors.same_sides x hn hal.liveA hal.liveB (by omega) (by omega)
  have hphys : ∃ lab : Option (Fin d),
      D6.physical x w (.inl u) = lab.map (u.1.val+u.2.2.1.val,·) ∧
      D6.physical x v (.inl t) = lab.map (t.1.val+t.2.2.1.val,·) := by
    have ho := right_end hpivot
    simp only [D6.physical,D6.request,ho,hs]
    rw [he]
    split
    · cases h : D6.atFin d (t.2.2.2.val % (d+2)) with
      | none => exact ⟨none,rfl,rfl⟩
      | some s =>
        by_cases hh : s ∈ D6.sides x v (t.1.val+t.2.2.1.val)
        · exact ⟨some s,by simp [hh],by simp [hh]⟩
        · exact ⟨none,by simp [hh],by simp [hh]⟩
    · exact ⟨none,rfl,rfl⟩
  have hstart : D6.vertex x w u.1.val = D6.vertex x v t.1.val := by
    have h := hal.inside 0 (by
      change u.1.val + 0 ≤ u.1.val + (u.2.1.val-1)
      omega)
    exact h
  obtain ⟨lab,ha,hb⟩ := hphys
  refine ⟨congrArg (fun z => z.1.val) he,congrArg (fun z => z.2.1.val) he,
    congrArg (fun z => z.2.2.val) he, hv.valid,?_,hn.here,?_,?_,?_,?_,?_⟩
  · change t.1.val + t.2.2.1.val ≤ x.t
    omega
  · rw [ha,hb]; cases lab <;> simp [D6.site,hn.here,hn.prev]
  · rw [ha,hb]
    cases lab with
    | none => simp [D6.cut,Idx13.st,hstart]
    | some s =>
      exact P7.same_cut x (a := coords x w (.inl u) b q) (b := coords x v (.inl t) b q)
        (i := u) (j := t) rfl rfl hn (P7.Aligned.comparisons x hal s)
  · rw [ha,hb]
    cases lab with
    | none => rfl
    | some s =>
      have hc (z : SCLevels.Wd d) :
          D6.comparisons x w (.inl u) (u.1.val+u.2.2.1.val,s) z =
          D6.comparisons x v (.inl t) (t.1.val+t.2.2.1.val,s) z :=
        P7.Aligned.comparisons x hal s z
      simp only [Option.map_some,D6.weight,P7.Neighbors.same_root x hn s,D6.markSum,hc,
        D6.tree,hn.here]
  · rw [ha,hb]
    have hd (s : Fin d) : D4.depth x w (u.1.val+u.2.2.1.val) s =
        D4.depth x v (t.1.val+t.2.2.1.val) s := by
      simp only [D4.depth,P7.Neighbors.same_root x hn]
    have hlen : u.2.1.val = t.2.1.val := congrArg (fun z => z.1.val) he
    cases lab <;> simp only [Option.map_none,Option.map_some,D6.short,hd,Idx13.len,hlen]
    rfl
  · rw [ha,hb]; cases lab <;> simp [Idx13.st,hstart,hn.here]


theorem sync (b : IRec2 d) (q : D4.Inc d) (hw : x.P.live w)
    (h : Segment x w U i) (hv : (x.P.bareRun v).isSome) (ha : Agrees x w v U) :
    ∃ j, Sync L x w v i j := by
  have hb := x.P.sdl_bareLive_of_live w hw
  cases i with
  | inr i =>
    have ht : i.1.val ≤ x.t := Nat.le_of_lt_succ i.1.isLt
    obtain ⟨l,hl,he⟩ := ha _ ht h.pivot
    have hn := neighbors hb hv he
    refine ⟨.inr (⟨l,Nat.lt_succ_of_le hl⟩,i.2),rfl,rfl,rfl,trivial,hl,hn.here,?_,?_,?_,
      rfl,hn.here⟩
    · simp [D6.physical,D6.site,hn.prev,hn.here]
    · have hwgt : D6.weight x w (.inr i) (some (i.1.val,i.2)) =
          D6.weight x v (.inr (⟨l,Nat.lt_succ_of_le hl⟩,i.2)) (some (l,i.2)) := by
        simp only [D6.weight,P7.Neighbors.same_root x hn]
      simp only [D6.physical,D6.cut,hwgt,D6.tree,P7.Neighbors.same_root x hn,hn.here]
      rfl
    · simp [D6.physical,D6.weight,P7.Neighbors.same_root x hn]
  | inl i =>
    have hi := h.valid
    have ho := h.off
    simp only [Idx13.valid,Idx13.len,Idx13.off] at hi ho
    let s := i.1.val
    let n := i.2.1.val-1
    have ht : s+n ≤ x.t := by unfold s n; omega
    obtain ⟨l,hl,hf⟩ := translate hv ha (Nat.le_add_right s n) ht h.present
    rw [Nat.add_sub_cancel_left] at hl hf
    let j : D6.Window d x.t := (⟨l,by omega⟩,i.2)
    have hj : Segment x v (D11.path x v) (.inl j) := by
      constructor
      · change 1 ≤ i.2.1.val ∧ l+i.2.1.val ≤ x.t+1 ∧ i.2.2.1.val < i.2.1.val+1
        unfold n at hl
        omega
      · change l ≤ x.t
        omega
      · exact ho
      · intro m _ hm
        change m ≤ l+n at hm
        exact mem_image_of_mem _ (mem_range.mpr (by omega))
    have hm : i.2.2.1.val ≤ n := by unfold n; omega
    have hstart := neighbors hb hv (hf 0 (Nat.zero_le _))
    have hend := neighbors hb hv (hf n le_rfl)
    refine ⟨.inl j,sync_window h hj (hf _ hm) rfl b q ?_⟩
    refine ⟨?_,hb,hv,⟨rfl,?_⟩,⟨rfl,?_⟩,hstart.prev,hend.next⟩
    · constructor
      · exact Nat.le_add_right _ _
      · exact Nat.add_le_add_left hm _
      · exact ht
      · exact Nat.le_add_right _ _
      · exact Nat.add_le_add_left hm _
      · exact hl
      · change s+i.2.2.1.val-s = l+i.2.2.1.val-l
        omega
      · change s+n-(s+i.2.2.1.val) = l+n-(l+i.2.2.1.val)
        omega
      · intro k hk
        change s+k ≤ s+n at hk
        exact congrArg Prod.fst (hf k (by omega))
    · change s+i.2.1.val = s+n+1
      unfold n
      omega
    · change l+i.2.1.val = l+n+1
      unfold n
      omega

theorem level_ticket (b : IRec2 d) (q : D4.Inc d) (hw : x.P.live w) (h : Segment x w U i)
    (hl : (i,k) ∈ D10.levels L p x w a) (hb : k + i.len ≤ B) :
    Certificate L p x w a U B := by
  refine ⟨_,h.pivot,none,by simp,.row i.off (D10.rowRole x i),k,i.len,hb,?_⟩
  intro v hv ha
  obtain ⟨j,hj⟩ := sync (L := L) b q hw h hv ha
  refine ⟨D6.rowEvent j k,rfl,hj.len.symm,List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨(j,k),mem_toList.mpr (hj.levels hl),?_⟩))⟩
  rw [hj.pivot,hj.off,hj.role]
  rfl

theorem shifted_ticket (b : IRec2 d) (q : D4.Inc d) (hw : x.P.live w) (h : Segment x w U i)
    (hl : (i,g,k) ∈ D10.shifted L p x w a) (hb : k + (i.len+g) ≤ B) :
    Certificate L p x w a U B := by
  refine ⟨_,h.pivot,none,by simp,.shifted i.off (D10.rowRole x i) g,k,i.len+g,hb,?_⟩
  intro v hv ha
  obtain ⟨j,hj⟩ := sync (L := L) b q hw h hv ha
  refine ⟨D10.shiftedEvent x j g k,rfl,congrArg (· + g) hj.len.symm,List.mem_append_right _
    (List.mem_map.mpr ⟨(j,g,k),mem_toList.mpr (hj.shifted hl),?_⟩)⟩
  rw [hj.pivot,hj.off,hj.role]
  rfl

end Levels


section Rows
variable {I : Part d x.t} {q : D4.Inc d}

theorem segment (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hr : r ∈ D11.records L p x w)
    (hI : I ∈ r.parts) (hq : q ∈ D4.rows I.recd) (hi : D6.index x I.recd q = some i) :
    Segment x w (need w r) i ∧ i.st + i.off = q.1.pos := by
  have hc := A1.P2.coverLocalAll L p x w r hR hg hr I hI
  have ht := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r hr).1 I hI q hq
  have hp := hc.rows q hq
  have hg' : 1 ≤ L.block.g := by omega
  let A : D8.Request x := ⟨w,I.recd,q,i⟩
  cases hn : q.2.nm with
  | none =>
    obtain ⟨j,s,he,hj,_⟩ := P7.directional_index x A hi hn
    change i = .inr (j,s) at he
    change j.val = q.1.pos at hj
    subst i
    refine ⟨⟨trivial,Nat.le_of_lt_succ j.isLt,by exact Nat.lt_succ_self 0,?_⟩,hj⟩
    intro l hl hu
    change j.val ≤ l at hl
    change l ≤ j.val at hu
    exact A1.P2.required_window L p x hg' hr hI (by omega) (by omega)
  | some z =>
    have hn' : q.2.nm.isSome := by simp [hn]
    obtain ⟨hl,hu,_⟩ := P7.named_position L p x hR hg w
      (A1.P2.placement_of_records L p x hr) hI hq hn'
    obtain ⟨j,he,hs,hlen,ho,_⟩ := P7.ordinary_index x A hi hn'
    change i = .inl j at he
    change j.1.val = I.recd.base.term.s at hs
    change j.2.1.val = I.recd.base.term.e + 1 - I.recd.base.term.s at hlen
    change j.2.2.1.val = q.1.pos - I.recd.base.term.s at ho
    have hlast : I.recd.base.term.e ≤ x.t := hc.last
    have hfirst := hc.term
    subst i
    refine ⟨⟨?_,Nat.le_of_lt_succ j.1.isLt,?_,?_⟩,?_⟩
    · simp only [Idx13.valid]; omega
    · simp only [Idx13.off,Idx13.len]; omega
    · intro l hl' hu'
      simp only [Idx13.st,Idx13.len] at hl' hu'
      apply A1.P2.required_window L p x hg' hr hI
      · omega
      · unfold IRec.last
        omega
    · simp only [Idx13.st,Idx13.off]; omega

/-- An actual paying witness on the given word, before the universal
quantification over all completions of the report. -/
def Witness (w : Word d x.t) (r : D11.Record L p x) (a : D6.Draw x)
    (I : Part d x.t) (q : D4.Inc d) (i : D6.Index d x.t) : Prop :=
  (D11.reach L I.recd q.1 ≤ budget r ∧
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t q.1.pos ≤ (D11.reach L I.recd q.1 : ℕ∞)) ∨
  (∃ k t, 1 ≤ k ∧ k ≤ budget r ∧ D10.shortAt L x w q.1.pos k t) ∨
  (∃ k, k + i.len ≤ budget r ∧ (i,k) ∈ D10.levels L p x w a) ∨
  ∃ g k, k + (i.len+g) ≤ budget r ∧ (i,g,k) ∈ D10.shifted L p x w a

theorem witness_pay (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hr : r ∈ D11.records L p x w) (hb : budget r ≤ D10.limit L p x)
    (hI : I ∈ r.parts) (hq : q ∈ D4.rows I.recd) (hi : D6.index x I.recd q = some i)
    (h : Witness w r a I q i) : Certificate L p x w a (need w r) (budget r) := by
  obtain ⟨hs,hpos⟩ := segment hR hg hr hI hq hi
  have ht := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r hr).1 I hI q hq
  rcases h with ⟨hl,h⟩|⟨k,t,hk,hl,h⟩|⟨k,hl,h⟩|⟨g,k,hl,h⟩
  · exact row_geometric hw hI hq ht rfl (hl.trans hb) hl h
  · exact short ht (hpos ▸ hs.pivot) hk (hl.trans hb) hl h
  · exact level_ticket I.recd q hw hs h hl
  · exact shifted_ticket I.recd q hw hs h hl

end Rows


/-- A sufficient linear bound for the code size. The assembly also accepts
any direct proof of the weaker cutoff bound via S1.CodeFits. -/
def VolumeBound : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (r : D11.Record (plan hd Q ε h) p x),
      r ∈ D11.records (plan hd Q ε h) p x w → Retained (plan hd Q ε h) p x r →
      AH.setE1 (piece Q (plan hd Q ε h) p x w ρ r.parts u.fixed) ≠ 0 → Volume w r

/-- Context of an actual nonstatic row on a record with no permanent
obstacle. In particular all factors of the actual product must survive. -/
structure Occurs (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : Trace.Base L p x) (r : D11.Record L p x) (I : Part d x.t) (q : D4.Inc d)
    (i : D6.Index d x.t) : Prop where
  live : x.P.live w
  record : r ∈ D11.records L p x w
  kept : Retained L p x r
  nonzero : AH.setE1 (piece Q L p x w ρ r.parts u.fixed) ≠ 0
  clear : ¬ Obstacle w r
  limit : budget r ≤ D10.limit L p x
  part : I ∈ r.parts
  row : q ∈ D4.rows I.recd
  active : q.1.isStatic ≠ true
  index : D6.index x I.recd q = some i
  value : ∃ z, D8.row L p x w u.fixed I.recd q z ≠ 0

/-- An arrow may have its witness on a different row in the component. -/
def Found (w : Word d x.t) (r : D11.Record L p x) (a : D6.Draw x) : Prop :=
  ∃ I ∈ r.parts, ∃ q ∈ D4.rows I.recd, ∃ i, D6.index x I.recd q = some i ∧ Witness w r a I q i

def Trigger (P : RowD → Prop) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (r : D11.Record (plan hd Q ε h) p x) (I : Part d x.t) (q : D4.Inc d) (i : D6.Index d x.t),
      Occurs Q w ρ u r I q i → P q.1 → Found w r (D10.observe (plan hd Q ε h) p x u.fixed)

theorem codeFits_of_volume (hvol : VolumeBound) : S1.CodeFits := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hg' : 1 ≤ L.block.g := by omega
  have hprice : price r ≤ cutL p.CQ x.n x.s :=
    (Nat.mul_le_mul_left L.charge hk).trans (CA2.fits (A := D0.contour hd ε) hx le_rfl).1
  exact code hg' hw hr (hvol hd Q ε h p x hx w hw ρ u r hr hk hn) hprice

/-- The ticket argument uses only the cutoff for the given code. -/
theorem certified_of_trigger (htr : Trigger (fun _ => True)) : S1.Certified := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hk hn s hc hl
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hg' : 1 ≤ L.block.g := by omega
  have hb : budget r ≤ D10.limit L p x :=
    (budget_le (frame_syntax hd hc).1 hc).trans (Nat.mul_le_mul_left _ hl)
  refine S1.certificate_of_issued hd hg' hw hr (issued hd hg' hw hr hc hl ?_) hc
  by_cases ho : Obstacle w r
  · have hstep : 2 ≤ L.stepRadius := by
      change 2 ≤ D0.radius hd ε
      unfold D0.radius
      exact (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have htwo : 2 ≤ budget r :=
      hstep.trans (Nat.le_mul_of_pos_right _ (le_max_left 1 _))
    exact permanent hw (htwo.trans hb) htwo ho
  obtain ⟨I,hI,q,hq,hactive⟩ := active hx.1 hg hw hr ho
  obtain ⟨z,hz⟩ := row_value hI hq hn
  cases hi : D6.index x I.recd q with
  | none => simp [D8.row,hi] at hz
  | some i =>
    have ho' : Occurs Q w ρ u r I q i :=
      ⟨hw,hr,hk,hn,ho,hb,hI,hq,hactive,hi,z,hz⟩
    obtain ⟨J,hJ,t,ht,j,hj,hwit⟩ := htr hd Q ε h p x hx w ρ u r I q i ho' trivial
    exact witness_pay hx.1 hg hw hr hb hJ ht hj hwit

theorem issuance_of_trigger (hvol : VolumeBound) (htr : Trigger (fun _ => True)) : A2_1 :=
  S1.a2_1_of_pieces (codeFits_of_volume hvol) (certified_of_trigger htr)


section Charges
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {I : Part d x.t} {q : D4.Inc d}

theorem cost_eq (hr : r ∈ D11.records L p x w) (hI : I ∈ r.parts) :
    I.cost = I.recd.base.cost L.block.toV1 := by
  classical
  have hc := (Contour.record_data p x L w r hr).1
  have hp := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hc).1).2
  have hd := (hp.resolve_left (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,_,hf⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired,_,he⟩ := List.mem_filterMap.mp hf
  dsimp only at he
  split at he
  · rw [← Option.some.inj he] at hI
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hI
    rfl
  · contradiction

theorem Occurs.cost (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    I.recd.base.term.span + q.1.kappa ≤ D8.zGrade r.parts := by
  have hw := mt (wall hR hg h.record h.part) h.clear
  have hf := (A1.P2.coverLocalAll L p x w r hR hg h.record I h.part).term
  have hc : I.cost ≤ D8.zGrade r.parts := List.le_sum_of_mem (List.mem_map_of_mem h.part)
  have hk : q.1.kappa ≤ (I.recd.base.rows.map RowD.kappa).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.of_mem_zip h.row).1)
  have hs : I.recd.base.term.span ≤ (I.recd.base.pad L.block.toV1).card := by
    simp only [IRec.pad,padIv,ell0,Nat.card_Icc,Rec.span,IRec.last]
    change _ ≤ I.recd.base.term.e + L.block.g - 1 + 1 - (I.recd.base.first - 1)
    omega
  rw [cost_eq h.record h.part,IRec.cost,if_neg hw] at hc
  omega

theorem Occurs.length (h : Occurs Q w ρ u r I q i) : i.len ≤ I.recd.base.term.span := by
  let A : D8.Request x := ⟨w,I.recd,q,i⟩
  cases hn : q.2.nm with
  | none =>
    obtain ⟨j,s,e,_⟩ := P7.directional_index x A h.index hn
    change i = .inr (j,s) at e
    rw [e]
    exact Nat.zero_le _
  | some n =>
    obtain ⟨j,e,_,hl,_⟩ := P7.ordinary_index x A h.index (show q.2.nm.isSome by simp [hn])
    change i = .inl j at e
    rw [e]
    exact hl.le

theorem Occurs.before (h : Occurs Q w ρ u r I q i) (hn : q.1.term ≠ .z4) :
    D8.before L p x w u.fixed I.recd q.1 i ≠ 0 := by
  obtain ⟨z,hz⟩ := h.value
  simp only [D8.row,h.index,if_neg hn] at hz
  exact right_ne_zero_of_mul hz

theorem Occurs.found (h : Occurs Q w ρ u r I q i)
    (ht : Witness w r (D10.observe L p x u.fixed) I q i) :
    Found w r (D10.observe L p x u.fixed) :=
  ⟨I,h.part,q,h.row,i,h.index,ht⟩

theorem Occurs.geometric (h : Occurs Q w ρ u r I q i)
    (hb : D11.reach L I.recd q.1 ≤ budget r)
    (hc : Geo3.aPlus x.P.GS (D6.vertex x w) x.t q.1.pos ≤ (k : ℕ∞))
    (hk : k ≤ D11.reach L I.recd q.1) : Found w r (D10.observe L p x u.fixed) :=
  h.found (.inl ⟨hb,hc.trans (ENat.natCast_le_natCast.mpr hk)⟩)

theorem Occurs.level (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hb : k+i.len ≤ budget r)
    (hl : D6.eligible x (D6.actual x w L (D10.observe L p x u.fixed).status)
      (D10.observe L p x u.fixed).redraw i k (D10.limit L p x)) :
    Found w r (D10.observe L p x u.fixed) := by
  classical
  have ht := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r h.record).1
    I h.part q h.row
  rw [← (segment hR hg h.record h.part h.row h.index).2] at ht
  refine h.found (.inr (.inr (.inl ⟨k,hb,?_⟩)))
  have hle := hb.trans h.limit
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (by omega)⟩,hl,ht⟩

theorem plus_of_minus {n : ℕ} (hn : n ≤ x.t)
    (h : Geo3.aMinus x.P.GS (D6.vertex x w) n ≤ (k : ℕ∞)) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t n ≤ (k : ℕ∞) := by
  classical
  unfold Geo3.aMinus Geo3.aOf at h
  split at h
  · rename_i he
    obtain ⟨hr,ht⟩ := Nat.find_spec he
    have hc : Geo3.capTestP x.P.GS (D6.vertex x w) x.t n (Nat.find he) := by
      rcases ht with ht|⟨j,hj,ht⟩
      · exact .inl ht
      exact .inr ⟨j,by omega,.inl hj,ht⟩
    have hex : ∃ t, 1 ≤ t ∧ Geo3.capTestP x.P.GS (D6.vertex x w) x.t n t := ⟨_,hr,hc⟩
    rw [Geo3.aPlus,Geo3.aOf,dif_pos hex]
    exact (ENat.natCast_le_natCast.mpr (Nat.find_min' hex ⟨hr,hc⟩)).trans h
  · simp at h

theorem capH_ge {C : ℕ} (hC : 1 ≤ C) (b : ℕ∞) : b ≤ Probe3LEVELS.capH C b := by
  unfold Probe3LEVELS.capH
  exact (le_add_self).trans (le_mul_of_one_le_left zero_le (by exact_mod_cast hC))

theorem position {s : D6.Status x} (h : k < (D6.actual x w L s).F.R i) :
    (D6.actual x w L s).F.pos i = i.st+i.off := by
  obtain ⟨a,_,he,_⟩ := P19S.slot_of_R L x w s i k h
  change ((D6.physical x w i).map Prod.fst).getD i.st = _
  rw [he,Option.map_some,Option.getD_some]
  cases i with
  | inr j => cases he; rfl
  | inl j =>
    unfold D6.physical D6.request at he
    dsimp only at he
    split at he
    · obtain ⟨t,_,ht⟩ := Option.bind_eq_some_iff.mp he
      split at ht
      · cases ht; rfl
      · contradiction
    · contradiction

end Charges


section Forecast
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {I : Part d x.t} {q : D4.Inc d}

theorem Occurs.unshifted (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : 1 ≤ L.stepRadius) (hm : 1 ≤ L.Cm) (hp : 1 ≤ L.Cp)
    (hc : q.1.ch = .fore) (ht : q.1.term = .n16A k ∨ q.1.term = .n16E k) :
    Found w r (D10.observe L p x u.fixed) := by
  classical
  let a := D10.observe L p x u.fixed
  let rp := D6.actual x w L a.status
  obtain ⟨hi,he⟩ := segment hR hg h.record h.part h.row h.index
  have hpos := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r h.record).1
    I h.part q h.row
  have hreach : D11.reach L I.recd q.1 = k+1 := by
    rcases ht with ht|ht <;> simp [D11.reach,D4.short,hc,ht,D4.testAt]
  have hb : k+1+i.len ≤ budget r := by
    have hk : 1+k ≤ q.1.kappa := by
      rcases ht with ht|ht <;> simp only [RowD.kappa,ht] <;> omega
    have hbudget : D8.zGrade r.parts ≤ budget r :=
      (le_max_right 1 _).trans (Nat.le_mul_of_pos_left _ hs)
    have := h.length
    have := h.cost hR hg
    omega
  have hle : D11.reach L I.recd q.1 ≤ budget r := by omega
  have hkj : k ≤ D11.reach L I.recd q.1 := by omega
  have hne : q.1.term ≠ .z4 := by rcases ht with ht|ht <;> simp [ht]
  have hv := h.before hne
  have hnr : k < rp.F.R i ∧
      ((rp.flat i = false ∧ ellC rp i (bv a.redraw) ≤ k) ∨
        Geo3.capHi x.P.GS (D6.vertex x w) L.Cm (rp.F.pos i) ≤ (k : ℕ∞) ∨
        Geo3.capFi x.P.GS (D6.vertex x w) L.Cp x.t (rp.F.pos i) ≤ (k : ℕ∞)) := by
    rcases ht with ht|ht
    · have hA : D6.incrementA x w L a i k ≠ 0 := by
        intro he
        apply hv
        change D6.incrementA x w L (D6.observed x L p u.fixed.1) i k = 0 at he
        simp [D8.before,hc,ht,he]
      change (if rp.flat i then 0 else rowA x.P.GS (D6.vertex x w) L.Cm rp.F k
        (ellC rp) i (bv a.redraw)) ≠ 0 at hA
      have hf : rp.flat i = false := by
        cases hf : rp.flat i
        · rfl
        · simp [hf] at hA
      rw [if_neg (by simp [hf])] at hA
      constructor
      · by_contra hn
        simp [rowA,Probe3LEVELS.Aval,Probe3LEVELS.ind,hn] at hA
      · by_cases he : ellC rp i (bv a.redraw) ≤ k
        · exact .inl ⟨hf,he⟩
        right; left
        by_contra hn
        simp [rowA,Probe3LEVELS.Aval,Probe3LEVELS.ind,hn,he] at hA
    · have hE : D6.incrementE x w L a i k ≠ 0 := by
        intro he
        apply hv
        change D6.incrementE x w L (D6.observed x L p u.fixed.1) i k = 0 at he
        simp [D8.before,hc,ht,he]
      change (if rp.flat i then 0 else rowE x.P.GS (D6.vertex x w) x.t L.Cm L.Cp rp.F k
        i (bv a.redraw)) ≠ 0 at hE
      split at hE
      · contradiction
      constructor
      · by_contra hn
        simp [rowE,Probe3LEVELS.Eval,Probe3LEVELS.ind,hn] at hE
      · right; right
        by_contra hn
        simp [rowE,Probe3LEVELS.Eval,Probe3LEVELS.ind,hn] at hE
  obtain ⟨hk,hcases⟩ := hnr
  have e : rp.F.pos i = q.1.pos := (position (L := L) (w := w) (s := a.status) hk).trans he
  rcases hcases with ⟨hf,hl⟩|hhi|hfi
  · have hf' : rp.stat i = false ∧ rp.short i = false := by simpa [RowRep.flat] using hf
    have hpay : k+i.len ≤ budget r := by omega
    exact h.level hR hg hpay ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hi.valid⟩,hf'.1⟩,hf'.2,hl,hk,hpay.trans h.limit⟩
  · rw [e] at hhi
    exact h.geometric hle (plus_of_minus hpos ((capH_ge hm _).trans hhi)) hkj
  · rw [e] at hfi
    exact h.geometric hle ((capH_ge hp _).trans hfi) hkj

end Forecast


section High
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {I : Part d x.t} {q : D4.Inc d}

def slopeOK (hd : 2 ≤ d) (L : Plan d) :=
  4 ≤ L.M ∧ D0.firstTest hd + 4*L.block.Dc ≤ D4.firstLevel L

theorem slope_selected (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    slopeOK hd (plan hd Q ε h) := by
  refine ⟨D0.stopSlope_ge hd,?_⟩
  unfold D4.firstLevel
  rw [dif_pos hd]
  apply Nat.add_le_add_left
  let b := D0.small hd ε
  have h₁ : 4 * D0.disp d b ≤ D0.gap d b := by unfold D0.gap D0.buffer; omega
  have h₂ : D0.gap d b ≤ D0.sitePrice d b := by
    unfold D0.sitePrice
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    omega
  exact (h₁.trans h₂).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem first_hit {N R r : ℕ} {f : ℕ → Prop} (h : D6.firstIn N R f ≤ r) (hr : r < R) :
    ∃ n ≤ r, N ≤ n ∧ f n := by
  classical
  refine ⟨_,h,?_⟩
  have hm : D6.firstIn N R f ∈ insert R ((Ico N R).filter f) :=
    min'_mem _ _
  have hn := mem_filter.mp ((mem_insert.mp hm).resolve_left (by omega))
  exact ⟨(mem_Ico.mp hn.1).1,hn.2⟩

theorem phys_pos {t : D6.Label d} (he : D6.physical x w i = some t) :
    t.1 = i.st + i.off := by
  cases i with
  | inr j => cases he; rfl
  | inl j =>
    unfold D6.physical D6.request at he
    dsimp only at he
    split at he
    · obtain ⟨s,_,ht⟩ := Option.bind_eq_some_iff.mp he
      split at ht
      · cases ht; rfl
      · contradiction
    · contradiction

theorem Occurs.short (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : 1 ≤ L.stepRadius) {t : D6.Label d} (ht : D6.physical x w i = some t)
    (hz : (D4.slotRoot x w t.1 t.2).isSome)
    (hl : D6.short x w L i (D6.physical x w i) = true) :
    Found w r (D10.observe L p x u.fixed) := by
  have ha := (segment hR hg h.record h.part h.row h.index).1
  have he := (phys_pos ht).trans (segment hR hg h.record h.part h.row h.index).2
  have hb : i.len ≤ budget r :=
    h.length.trans ((Nat.le_add_right _ _).trans ((h.cost hR hg).trans
      ((le_max_right 1 _).trans (Nat.le_mul_of_pos_left _ hs))))
  rw [ht] at hl
  cases i with
  | inr j => contradiction
  | inl j =>
    refine h.found (.inr (.inl ⟨_,t.2,ha.valid.1,hb,?_⟩))
    rw [← he]
    exact ⟨hz,of_decide_eq_true hl⟩

theorem Occurs.shifted (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hd : 2 ≤ d) (hsl : slopeOK hd L)
    (hs : 2 ≤ L.stepRadius) (hm : 1 ≤ L.Cm) (hp : 1 ≤ L.Cp)
    (hgrad : k+1 ≤ q.1.kappa) (hreach : D11.reach L I.recd q.1 = k+1)
    {G : ℕ} (hG : G ≤ g + L.block.Dc)
    (hk : k < (D6.actual x w L (D10.observe L p x u.fixed).status).F.R i)
    (hc : D6.cap x w L (D6.actual x w L (D10.observe L p x u.fixed).status) i ≤ k ∨
      D8.first L p x w u.fixed i g
        ((D6.actual x w L (D10.observe L p x u.fixed).status).F.R i) G ≤ k) :
    Found w r (D10.observe L p x u.fixed) := by
  classical
  let a := D10.observe L p x u.fixed
  let rp := D6.actual x w L a.status
  have hpos := Dictionary.row_pos L p x w hR hg _ (Contour.record_data p x L w r h.record).1
    I h.part q h.row
  obtain ⟨_,he⟩ := segment hR hg h.record h.part h.row h.index
  have hlen := h.length
  have hcost := h.cost hR hg
  have hbud : 2 * D8.zGrade r.parts ≤ budget r := Nat.mul_le_mul hs (le_max_right _ _)
  have hb : 2*(k+1+i.len) ≤ budget r := by omega
  have hle : D11.reach L I.recd q.1 ≤ budget r := by omega
  rcases hc with hc|hc
  · have hpos' : rp.F.pos i = q.1.pos := (position hk).trans he
    change Geo3.rhoN4 x.P.GS (D6.vertex x w) (rp.F.R i) L.Cm L.Cp x.t (rp.F.pos i) ≤ k at hc
    rw [hpos',Geo3.rhoN4,Probe3LEVELS.rhoCap_le_iff _ _ hk] at hc
    refine h.geometric hle (k := k) ?_ (by omega)
    rcases hc with hhi|hfi
    · exact plus_of_minus hpos ((capH_ge hm _).trans hhi)
    · exact (capH_ge hp _).trans hfi
  · unfold D8.first at hc
    rw [dif_pos hd] at hc
    obtain ⟨n,hn,hstart,hret⟩ := first_hit hc hk
    have hshift : 4 * (1+G) + D0.firstTest hd ≤ n := by
      unfold SCStops.Ng at hstart
      have hm' := Nat.mul_le_mul_right (1+g) hsl.1
      have := hsl.2
      omega
    have hpay : n + (i.len+G) ≤ budget r := by omega
    have hlim := hpay.trans h.limit
    cases ht : rp.short i with
    | true =>
      obtain ⟨t,z,ht',hz⟩ := P19S.slot_of_R L x w a.status i k hk
      exact h.short hR hg (by omega) ht' (by simp [hz]) ht
    | false =>
      refine h.found (.inr (.inr (.inr ⟨G,n,hpay,?_⟩)))
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr
        ⟨mem_range.mpr (show G < D10.limit L p x + 1 by omega),
         mem_range.mpr (show n < D10.limit L p x + 1 by omega)⟩⟩,ht,?_,hn.trans_lt hk,hlim,he.trans_le hpos⟩
      unfold D10.shiftedHit
      rw [dif_pos hd]
      exact ⟨hshift,hret⟩

end High


section HighRows
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {I : Part d x.t} {q : D4.Inc d}

/-- In a nonzero U4 difference at least one of the two stopping depths
has been reached. The gap encoded by U4 is checked before this test. -/
theorem Occurs.stopped (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hd : 2 ≤ d) (hsl : slopeOK hd L)
    (hs : 2 ≤ L.stepRadius) (hm : 1 ≤ L.Cm) (hp : 1 ≤ L.Cp)
    (hc : q.1.ch = .stop) (ht : q.1.term = .u4E g k) :
    Found w r (D10.observe L p x u.fixed) := by
  have hv := h.before (by simp [ht])
  simp only [D8.before,hc,ht] at hv
  split at hv
  · rename_i hh
    refine h.shifted (k := k) (g := D5.stopGap I.recd.base q.1.pos)
      (G := D5.stopGap I.recd.base q.1.pos) hR hg hd hsl hs hm hp
      (by simp only [RowD.kappa,ht]; omega)
      (by simp [D11.reach,D4.short,hc,ht,D4.testAt])
      (Nat.le_add_right _ _) hh.2 ?_
    by_contra! hlt
    unfold D10.observe at hlt
    simp [SC.KID.RowSplitKind.termVal,not_le.mpr hlt.1,not_le.mpr hlt.2] at hv
  · contradiction

/-- A high U2 term can be tested with the full displacement of the
terminal block. Its index is above the low range by construction. -/
theorem Occurs.high (h : Occurs Q w ρ u r I q i) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hd : 2 ≤ d) (hsl : slopeOK hd L)
    (hs : 2 ≤ L.stepRadius) (hm : 1 ≤ L.Cm) (hp : 1 ≤ L.Cp)
    (hf : q.1.ch ≠ .fore) (hj : q.1.ch ≠ .stop) (ht : q.1.term = .u2hi k) :
    Found w r (D10.observe L p x u.fixed) := by
  let a := D6.observed x L p u.fixed.1
  let rp := D6.actual x w L a.status
  let ρ' := D6.cap x w L rp i
  let S := (min (rp.F.R i : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm q.1.pos)).toNat
  let g := SCStops.gOf 3 (q.1.traj + (q.1.alt.map Prod.fst).getD 0)
  let ℓ := D8.first L p x w u.fixed i g (rp.F.R i) (g + L.block.Dc)
  let A := fun n => D8.atDepth L p x w u.fixed I.recd q.1 i n none
  have hv := h.before (by simp [ht])
  have hne : (if rp.short i then 0 else
      if D4.lowRange L q.1 ≤ k ∧ k < rp.F.R i then
        (SC.KID.RowSplitKind.u2 A ρ' S ℓ (D4.lowRange L q.1) (rp.F.R i)).termVal 0 (.u2hi k)
      else 0) ≠ 0 := by
    cases hc : q.1.ch <;> first
      | contradiction
      | simpa [D8.before,hc,ht] using hv
  split at hne
  · contradiction
  split at hne
  · rename_i hh
    have hn := hh.1
    have hg' : D11.reach L I.recd q.1 = k + 1 := by
      simp [D11.reach,ht,D4.testAt]
      split <;> omega
    refine h.shifted (k := k) (g := g) (G := g + L.block.Dc) hR hg hd hsl hs hm hp
      (by simp only [RowD.kappa,ht]; omega) hg' le_rfl hh.2 ?_
    change ρ' ≤ k ∨ ℓ ≤ k
    by_contra! hlt
    simp [SC.KID.RowSplitKind.termVal,not_le.mpr hlt.1,not_le.mpr hlt.2] at hne
  · contradiction
end HighRows


section Static
open P7K.S3w
open private P5.in_product from CritFPTAS.CA1V2_P5

theorem vacant_alt {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {q : D4.Inc d}
    (ha : q ∈ D4.atSlot L x w wd j name s) (hc : q.1.ch = .fore ∨ q.1.ch = .stop) :
    q.1.alt = none := by
  obtain ⟨v,hv,t,ht,rfl⟩ := P7K.S1.mem_atSlot ha
  obtain ⟨y,hy,hterm⟩ := List.mem_flatMap.mp ht
  obtain ⟨tm,rh,qr,rfl⟩ := terms_form hterm
  change y.ch = .fore ∨ y.ch = .stop at hc
  change y.alt = none
  have hvs : v.ch = y.ch := by
    rcases alternatives_form hy with rfl | ⟨_,_,_,rfl⟩ <;> rfl
  have hns : D4.short v = false := by
    rcases hc with hc|hc <;> simp [D4.short,hvs,hc]
  have he : y = v := by simpa [D4.alternatives,hns] using hy
  rw [he]
  exact (P7K.S1.label_props hv).2.1

theorem vacant_unchanged {q₀ q : D4.Inc d}
    {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    (ha : q ∈ D4.arrows x w ds rs q₀) (hc : q.1.ch = .fore ∨ q.1.ch = .stop) :
    q = q₀ := by
  rcases arrows_cases ha with ⟨hm,_,_,_,_,_,_,_,_,rfl⟩|⟨hd,_,_,_,_,_,_,_,_,rfl⟩|⟨_,_,he⟩
  · change q₀.1.ch = .fore ∨ q₀.1.ch = .stop at hc
    simp [hm] at hc
  · change q₀.1.ch = .fore ∨ q₀.1.ch = .stop at hc
    rcases hc with hc|hc <;> simp [D4.demand,hc] at hd
  · exact he

theorem Occurs.not_static {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
    {I : Part d x.t} {q : D4.Inc d} (h : Occurs Q w ρ u r I q i)
    (hc : q.1.ch = .fore ∨ q.1.ch = .stop) : q.1.term ≠ .static := by
  classical
  intro ht
  apply h.active
  have hI := h.part
  have hq := h.row
  have hp := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp
    (Contour.record_data p x L w r h.record).1).1).2
  obtain ⟨fs,hfs,hf⟩ := List.mem_flatMap.mp ((hp.resolve_left (List.ne_nil_of_mem hI)).1)
  obtain ⟨wired,hw,he⟩ := List.mem_filterMap.mp hf
  dsimp only at he
  split at he
  · rw [← Option.some.inj he] at hI
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
    obtain ⟨F,hF,hG⟩ := P5.in_product hw hG
    obtain ⟨z,_,hF⟩ := P5.in_product hfs hF
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    change q ∈ D4.rows (D4.project F.recd.base qs) at hq
    rw [rows_project] at hq
    obtain ⟨y,hy,ha⟩ := P5.in_product hqs hq
    rw [← vacant_unchanged ha hc] at hy
    have htg := (frame_row hF hy).tgt
    have hal : q.1.alt = none := by
      obtain ⟨_,s,_,front,hfront,back,hback,he⟩ := frame_shape hF
      rw [he,rows_project] at hy
      rcases List.mem_append.mp hy with hf|hb
      · obtain ⟨_,_,hz⟩ := forall₂_mem (front_facts hfront) hf
        exact hz.2.2.2.2.1
      · obtain ⟨_,_,_,_,ha⟩ := P7K.S1.atSlot_of_terminal hback _ hb
        exact vacant_alt ha hc
    rcases hc with hc|hc <;> simp [RowD.isStatic,ht,hal,htg,hc]
  · contradiction

end Static


end CritFPTAS.CA1V2J.P22.K.A2.CX
end
