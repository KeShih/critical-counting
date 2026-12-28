import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P10
import CritFPTAS.CA1V2_P14
import CritFPTAS.CA1V2_P23_Run
import CritFPTAS.CA1V2_P23_Window

/-! # P23. The positions read by a numerical fibre

The S window contains every free word with its two outside spins.
The D window starts at the first stretch mark. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {d t g h : ℕ}

def spanLength (L : Plan d) (p : Par) (x : Instc d) (n : Name L p x) :=
  let a := iv L p x n
  if a.cls then (shape L p x n).2.2 else a.len-1

private theorem gaps {ys : List (Item d)}
    (hp : ys.Pairwise (fun a b => a.hi + g < b.lo)) :
    (words ys).Pairwise (fun a b => a.e < b.s) := by
  induction ys with
  | nil => simp [words]
  | cons y ys ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hp
    cases y with
    | ob => exact ih ht
    | wd u =>
      refine List.pairwise_cons.mpr ⟨?_,ih ht⟩
      intro v hv
      obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hv
      cases z <;> simp at hz'
      subst v
      exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz)

private def pivot (v : WWord d) := v.st.cdPiv.getD 0

structure Extent (I : Part d t) (b : D4.Block d) (v : WWord d) extends Decoded I b v where
  pos : v.StPos
  range : ∀ u ∈ b.stretch ++ [v], b.span.1 ≤ u.s ∧ u.s ≤ u.e ∧ u.e ≤ v.e
  start : b.span.1 ≤ I.recd.base.tmark
  finish : I.recd.base.tmark ≤ v.e
  issuers : ∀ i ∈ I.recd.base.strPiv, b.span.1 ≤ i ∧ i < I.recd.base.tmark
  ordered : I.recd.base.strPiv.Pairwise (· < ·)

variable {I : Part d t} {b : D4.Block d} {v : WWord d}

private theorem extent (hd : Decoded I b v)
    (hp : (b.stretch ++ [v]).Pairwise (fun a b => a.e < b.s))
    (ho : ∀ u ∈ b.stretch ++ [v], u.s ≤ u.e ∧ u.StPos)
    (hc : ∀ u ∈ b.stretch, u.st.cdPiv.isSome) : Extent I b v := by
  have hlast := (List.pairwise_append.mp hp).2.2
  have hse := ho v (by simp)
  have hl : ∀ u ∈ b.stretch ++ [v], b.span.1 ≤ u.s := by
    unfold D4.Block.span
    rw [hd.word]
    cases he : b.stretch with
    | nil => simp [Item.lo]
    | cons z zs =>
      rw [he,List.cons_append] at hp ho
      intro u hu
      change z.s ≤ u.s
      rcases List.mem_cons.mp hu with rfl|h
      · exact le_rfl
      · exact (ho z List.mem_cons_self).1.trans ((List.pairwise_cons.mp hp).1 u h).le
  have hpiv (u : WWord d) (hu : u ∈ b.stretch) : u.s ≤ pivot u ∧ pivot u ≤ u.e := by
    have h := hc _ hu
    have h' := (ho u (List.mem_append_left _ hu)).2
    unfold WWord.StPos at h'
    cases he : u.st <;> simp [pivot,he,WSt.cdPiv] at h h' ⊢
    exact h'
  have ht : v.s ≤ I.recd.base.tmark ∧ I.recd.base.tmark ≤ v.e := by
    rw [hd.time]
    obtain ⟨h,h'⟩ := hse
    unfold WWord.StPos at h'
    cases he : v.st <;> simp [D4.mark,he,WSt.cdPiv,h] at h' ⊢
    exact h'
  refine ⟨hd,hse.2,?_,(hl v (by simp)).trans ht.1,ht.2,?_,?_⟩
  · intro u hu
    refine ⟨hl _ hu,(ho _ hu).1,?_⟩
    rcases List.mem_append.mp hu with h|h
    · exact (hlast _ h _ List.mem_cons_self).le.trans hse.1
    · rw [List.mem_singleton.mp h]
  · rw [hd.piv]
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact ⟨(hl _ (List.mem_append_left _ hu)).trans (hpiv u hu).1,
      lt_of_le_of_lt (hpiv u hu).2 (lt_of_lt_of_le (hlast _ hu _ List.mem_cons_self) ht.1)⟩
  · rw [hd.piv]
    apply List.pairwise_map.mpr
    have h := (List.pairwise_append.mp hp).1
    exact h.imp_of_mem fun {u z} hu hz h => lt_of_le_of_lt (hpiv u hu).2
      (lt_of_lt_of_le h (hpiv z hz).1)

structure Windowed (L : Plan d) (p : Par) (a : SchedInterval (t+1) h) (r : ℕ)
    (I : Part d t) : Prop where
  free : ∃ v, D4.terminal I.hist = .wd v ∧ v.StPos ∧ I.recd.base.term = v.toRec
  replay : ∃ l, D9.layer L p I.hist = some l ∧ l.frozen = [] ∧
    ∀ u ∈ words I.hist.work, P3.Coordinates.OnWord u (l.free u) ∧
      I.recd.base.first ≤ u.s ∧ u.e ≤ I.recd.base.last
  core : a.cls = false →
    (procTime a).val ≤ I.recd.base.first+r ∧ I.recd.base.last+1 ≤ (procTime a).val
  terminal : I.recd.base.tkind ≠ .D → a.cls = false
  finish : I.recd.base.tmark ≤ (procTime a).val
  mark : ∀ i ∈ I.recd.base.strPiv,
    (procTime a).val ≤ i+r ∧ i < I.recd.base.tmark
  rows : ∀ q ∈ D4.rows I.recd, q.1.term = .static ∧
    ((q.1.ch = .stop ∧ q.2.nm = none ∧ q.1.pos ∈ I.recd.base.strPiv) ∨
      (q.1.ch = .fore ∧ (procTime a).val ≤ q.1.pos+r ∧ q.1.pos ≤ (procTime a).val))

variable (L : Plan d) (p : Par) (x : Instc d)

theorem windowed (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (n : Name L p x) (I : Part d x.t) (hi : I ∈ fiber L p x n) :
    Windowed L p (iv L p x n) (spanLength L p x n) I := by
  obtain ⟨hs,hsh,_,hkey,_⟩ := (D9.mem_fiber L p x n I).mp hi
  obtain ⟨y,hy,b,hb,hh,v,hv⟩ := decode hs hsh
  obtain ⟨he,hc,hn,hcov⟩ := single_free hd L p x hr hg hy hb hv.word
  have hv' := (sentinel_valid L p x hr hg (n := rounds L p x ∅) hy).1
  have hp := gaps (P3.Barrier.all_gaps hv'.gap hv'.lohi)
  rw [he] at hp
  have H : Extent I b v := extent hv hp (by
    rw [← he]
    intro u hu
    refine ⟨?_,(hv'.pos u hu).2⟩
    obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hu
    cases z <;> simp at hz'
    subst u
    exact hv'.lohi _ hz) hc
  have hin : ∀ u ∈ words y.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2 := by
    rw [he]
    intro u hu
    exact ⟨(H.range _ hu).1,by simp only [D4.Block.span,hv.word]; exact (H.range u hu).2.2⟩
  obtain ⟨l,hl,hf,hvalid⟩ := single_layer L p x hd hr hg hy hn hcov b hin
  let a := iv L p x n
  let r := spanLength L p x n
  let τ := (procTime a).val
  have hk : n.val.key = I.recd.key (D6.Grid L p x) := congrArg D7.Numerical.key hkey.symm
  obtain ⟨ha,hℓ,ho,hkind⟩ := D9.iv_data L p x n
  have htime := D9.proc_eq L p x n
  rw [hk] at ha hℓ ho hkind htime
  have hcls : a.cls = true ↔ I.recd.base.tkind = .D := by
    rw [show a.cls = _ from hkind]
    cases h : I.recd.base.tkind <;> simp [IRec2.key,IRec.nk,h]
  have hs' (h : a.cls = false) : τ ≤ b.span.1+r ∧ v.e+1 ≤ τ := by
    have he : r = a.len-1 := if_neg (by rw [h]; decide)
    have hst : a.start.val = b.span.1-1 := by
      change _ = I.recd.base.first - 1 at ha
      rwa [hv.first] at ha
    have hlen : a.len = v.e+L.block.g-1+1-(b.span.1-1) := by
      change _ = I.recd.base.last + L.block.g - 1 + 1 - (I.recd.base.first-1) at hℓ
      rwa [hv.first,hv.last] at hℓ
    have ht : τ = a.start.val+a.len-1 := if_neg (by rw [h]; decide)
    have h₁ := H.start
    have h₂ := H.finish
    omega
  have ht (h : a.cls = true) : τ = I.recd.base.tmark ∧ r = I.recd.base.Gst := by
    have he : r = n.val.key.G := if_pos h
    rw [hk] at he
    have h₁ := H.start
    change τ = I.recd.base.padStart + I.recd.base.offS _ at htime
    simp only [IRec.offS,hcls.mp h,if_true,IRec.padStart,hv.first,ell0] at htime
    exact ⟨by omega,he⟩
  have hfinish : I.recd.base.tmark ≤ τ := by
    cases h : a.cls
    · exact H.finish.trans ((Nat.le_succ _).trans (hs' h).2)
    · exact (ht h).1.ge
  refine ⟨⟨v,hv.term,H.pos,hv.core⟩,⟨l,hh.symm ▸ hl,hf,?_⟩,?_,?_,hfinish,?_,?_⟩
  · have hw : words I.hist.work = b.stretch ++ [v] := by
      rw [hh]
      change words (b.stretch.map Item.wd ++ [b.terminal]) = _
      simp [words,hv.word,List.filterMap_map]
    rw [hw,hv.first,hv.last]
    intro u hu
    exact ⟨hvalid _ (he.symm ▸ hu),(H.range _ hu).1,(H.range _ hu).2.2⟩
  · rw [hv.first,hv.last]
    exact hs'
  · intro h
    exact Bool.eq_false_iff.mpr (mt hcls.mp h)
  · intro i hi
    obtain ⟨hl,hu⟩ := H.issuers i hi
    refine ⟨?_,hu⟩
    change τ ≤ i+r
    cases h : a.cls with
    | false => exact (hs' h).1.trans (Nat.add_le_add_right hl _)
    | true =>
      rw [(ht h).1,(ht h).2,IRec.Gst]
      have hord := H.ordered
      cases he : I.recd.base.strPiv with
      | nil => rw [he] at hi; contradiction
      | cons j js =>
        rw [he] at hi hord
        have hj : j ≤ i := by
          rcases List.mem_cons.mp hi with rfl|hi
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hord).1 _ hi).le
        dsimp only
        omega
  · intro q hq
    obtain ⟨ht',hq⟩ := hv.rows H.pos q hq
    refine ⟨ht',hq.imp_right ?_⟩
    rintro ⟨hc,hl,hu,he⟩
    refine ⟨hc,?_⟩
    change τ ≤ q.1.pos+r ∧ q.1.pos ≤ τ
    cases h : a.cls with
    | false =>
      have h₁ := (H.range v (by simp)).1
      have h₂ := hs' h
      omega
    | true =>
      rw [he (hv.kind ▸ hcls.mp h),← hv.time,← (ht h).1]
      exact ⟨Nat.le_add_right ..,le_rfl⟩

end CritFPTAS.CA1V2J.P23
end

/-! # P23. Evaluation on the window of a sampled path -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words AH.N.RD8S
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

variable {d m t h r : ℕ} {x : Instc d} {w u : Word d x.t} {a : SchedInterval (x.t+1) h}

def PrefixTrace (x : Instc d) : Prop :=
  ∀ w u : Word d x.t, ∀ j ≤ x.t, (∀ i < j, slotChron w i = slotChron u i) →
    trace x w j = trace x u j

theorem mask_slot (a : SchedInterval (t+1) h) (w : Word d t)
    (i : ℕ) (hi : a.cls = true → i < (procTime a).val) :
    slotChron (D9.slots a w) i = slotChron w i := by
  unfold slotChron
  split
  · rename_i ht
    have he : ¬(a.cls = true ∧ (procTime a).val ≤ i) := fun e => (hi e.1).not_ge e.2
    change some (slotL (D9.slots a w (Fin.rev ⟨i,ht⟩))) = _
    rw [D9.slots,slotL_repW,Fin.rev_rev]
    simp only [he,if_false]
    rfl
  · rfl

theorem mask_vertex (hp : PrefixTrace x) (w : Word d x.t)
    (j : ℕ) (hj : j ≤ (procTime a).val) :
    D6.vertex x (D9.slots a w) j = D6.vertex x w j := by
  have h : j ≤ x.t := by omega
  have he := hp (D9.slots a w) w j h (fun i hi => mask_slot a w _ (fun _ => hi.trans_le hj))
  have hv (u : Word d x.t) : D6.vertex x u j = (trace x u j).getD x.P.root := by
    simp only [D6.vertex,SCB25.bareVtx,trace,dif_pos h]
    cases x.P.bareRun (SCB25.wordPref u j h) <;> rfl
  rw [hv,hv,he]

private theorem before_slots (hw : x.P.live w) (ha : a.cls = false) (k : Fin x.t) :
    pivAt x.P (D9.slots a w) k = D6.vertex x w k.val ∧
    ∀ s, slotAt x.P (D9.slots a w) k s = x.P.slots (D6.vertex x w k.val)
      (D6.previous x w k.val) s := by
  obtain ⟨v,_,hv,_⟩ := AH.N.revLab_law_live_step x.P w hw k.rev
  have hr : x.P.run (hist w k.castSucc).2 = some v := by
    rw [hist,dif_pos (show k.castSucc.val < x.t from k.isLt)]
    exact hv
  obtain ⟨hc,hp⟩ := arrival_data hr
  obtain ⟨z,hz,hc',hp',_⟩ := x.P.live_bare _ _ hv
  have he : bareAt x.P (D9.slots a w) k = some z := by
    unfold bareAt
    rw [bareRun_stepHist_slots x.P _ w _ (fun i => by simp [D9.slots,ha])]
    exact hz
  change D6.vertex x w k.val = v.cur at hc
  change D6.previous x w k.val = v.pred at hp
  simp [pivAt,slotAt,he,hc,hp,hc',hp']

variable (L : Plan d) (p : Par) {I : Part d x.t}
    (H : Windowed L p a r I) (e : Agree x a.cls r (procTime a) w u) (η : Ω L p x)
local notation "τ" => Fin.val (procTime a)
local notation "W₀" => D9.slots a w
local notation "U₀" => D9.slots a u

include H e

private theorem image_eq (ha : a.cls = false) (β : D3.Beta d x.t) :
    (D8.sides I.hist).map (D8.imageSlot x W₀ I.hist.src β) =
      (D8.sides I.hist).map (D8.imageSlot x U₀ I.hist.src β) := by
  obtain ⟨v,ht,hp,hv⟩ := H.free
  have hmem : v ∈ words I.hist.work := by
    obtain ⟨z,hz⟩ := List.getLast?_eq_some_iff.mp
      (show I.hist.work.getLast? = some (.wd v) from by
        unfold D4.terminal at ht
        cases he : I.hist.work.getLast? <;> simp [he] at ht ⊢
        exact ht)
    exact SC.Phi.mem_words (by rw [hz]; simp)
  obtain ⟨l,_,_,hs⟩ := H.replay
  obtain ⟨_,hl,hu⟩ := hs _ hmem
  obtain ⟨h₁,h₂⟩ := H.core ha
  simp only [D8.sides,ht]
  apply List.map_congr_left
  intro y hy
  have h : v.s ≤ y.piv ∧ y.piv ≤ v.e := by
    cases he : v.st <;> simp [WWord.StPos,he,D3.keptSides] at hp hy <;> grind
  unfold D8.imageSlot
  split
  · rename_i hi
    have he := e.letter ⟨y.piv,hi⟩ (by dsimp; omega) (by dsimp; omega) (by simp [ha])
    simp only [letterAt] at he
    simp only [letterAt,D9.slots,slotL_repW,ha,Bool.false_eq_true,false_and,if_false,he]
  · rfl

private theorem eval_eq (ha : a.cls = false) (β : D3.Beta d x.t) (l : D3.Layer d)
    (hl : D9.layer L p I.hist = some l) :
    D9.evaluate I.hist l (D3.physical x W₀ I.hist.src β η.1.1) =
      D9.evaluate I.hist l (D3.physical x U₀ I.hist.src β η.1.1) := by
  obtain ⟨z,hz,hf,hm⟩ := H.replay
  cases Option.some.inj (hz.symm.trans hl)
  obtain ⟨h₁,h₂⟩ := H.core ha
  simp only [D9.evaluate,hf,List.map_nil,List.prod_nil,mul_one]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v hv
  obtain ⟨h,hl',hu⟩ := hm v hv
  apply h
  · intro i hi hi' _
    unfold D3.physical
    dsimp only
    split
    · rename_i hi
      rw [(before_slots e.left ha ⟨i,hi⟩).1,(before_slots e.right ha ⟨i,hi⟩).1,
        e.vertex (j := i) (by omega) (by omega)]
    · rfl
  · intro i j hi hi' _ _
    simp only [D3.physical]
    split
    · rename_i hit
      obtain ⟨hc,hp⟩ := e.data (j := i) (by omega) (by omega)
      have he := e.letter ⟨i,hit⟩ (by dsimp; omega) (by dsimp; omega) (by simp [ha])
      rw [(before_slots e.left ha ⟨i,hit⟩).2,(before_slots e.right ha ⟨i,hit⟩).2]
      simp only [letterAt] at he
      simp only [hc,hp,letterAt,D9.slots,slotL_repW,ha,Bool.false_eq_true,false_and,if_false,he]
    · rfl

theorem replay_eq : D9.replay L p x W₀ η a.cls I = D9.replay L p x U₀ η a.cls I := by
  unfold D9.replay
  cases hl : D9.layer L p I.hist with
  | none => rfl
  | some l =>
    cases ha : a.cls
    · simp only [Bool.false_eq_true,if_false,image_eq L p H e ha,eval_eq L p H e η ha _ l hl]
    · rfl

end CritFPTAS.CA1V2J.P23
end

/-! # P23. Cover sets, emission addresses and static rows -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {d t h r : ℕ} {x : Instc d} {w u : Word d x.t} {a : SchedInterval (x.t+1) h}
variable (L : Plan d) (p : Par) {I : Part d x.t}
    (H : Windowed L p a r I) (e : Agree x a.cls r (procTime a) w u) (η : Ω L p x)
    (hp : PrefixTrace x)
local notation "τ" => Fin.val (procTime a)
local notation "W₀" => D9.slots a w
local notation "U₀" => D9.slots a u

include e hp
private theorem same (i : ℕ) (hl : τ ≤ i+r+1) (hh : i ≤ τ) :
    D6.vertex x W₀ i = D6.vertex x U₀ i := by
  rw [mask_vertex hp w i hh,mask_vertex hp u i hh,e.vertex hl hh]

include H
private theorem stretch_eq {i : ℕ} (hi : i ∈ I.recd.base.strPiv) (rcv : Option ℕ) :
    D4.stretchFaces L x W₀ rcv i I.recd.base.tmark =
      D4.stretchFaces L x U₀ rcv i I.recd.base.tmark := by
  have hl := (H.mark i hi).1
  have hh := H.finish
  have he (j : ℕ) (h₁ : i ≤ j+1) (h₂ : j ≤ I.recd.base.tmark) :
      SCB25.bareVtx x.P W₀ j = SCB25.bareVtx x.P U₀ j := same e hp j (by omega) (by omega)
  unfold D4.stretchFaces
  dsimp only
  congr 1
  · apply List.map_congr_left
    intro k hk
    rw [List.mem_range'] at hk
    rw [he k (by omega) (by omega)]
  · apply List.map_congr_left
    intro k hk
    rw [List.mem_range'] at hk
    have hset : SC.Cover.strSet x.P.GS (L.block.Dc-1) (SCB25.bareVtx x.P W₀) k (k+1) =
        SC.Cover.strSet x.P.GS (L.block.Dc-1) (SCB25.bareVtx x.P U₀) k (k+1) := by
      -- Restrict the argument of SCCoverN_strSet_predict to this link and its predecessor.
      unfold SC.Cover.strSet
      congr 1
      · congr 1
        refine List.map_congr_left fun j hj => ?_
        rw [List.mem_range'] at hj
        exact he j (by omega) (by omega)
      · refine biUnion_congr rfl fun j hj => ?_
        rw [mem_Ico] at hj
        rw [he j (by omega) (by omega)]
        ext y
        simp only [mem_filter,mem_univ,true_and,he (j+1) (by omega) (by omega),
          he (j-1) (by omega) (by omega)]
    rw [hset]

private theorem row_vertex {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) :
    SCB25.bareVtx x.P W₀ q.1.pos = SCB25.bareVtx x.P U₀ q.1.pos := by
  apply same e hp
  · rcases (H.rows _ hq).2 with h|h
    · exact (H.mark _ h.2.2).1.trans (Nat.le_succ _)
    · exact h.2.1.trans (Nat.le_succ _)
  · rcases (H.rows _ hq).2 with h|h
    · exact (H.mark _ h.2.2).2.le.trans H.finish
    · exact h.2.2

private theorem terminal_eq :
    D4.terminalFaces L x W₀ I.recd = D4.terminalFaces L x U₀ I.recd := by
  have hs (ht : I.recd.base.tkind ≠ .D) (rcv : Option ℕ) :
      D4.stars x W₀ rcv (I.recd.base.term.s,I.recd.base.term.e) =
        D4.stars x U₀ rcv (I.recd.base.term.s,I.recd.base.term.e) := by
    obtain ⟨h₁,h₂⟩ := H.core (H.terminal ht)
    obtain ⟨v,htv,_,hv⟩ := H.free
    have he : I.recd.base.first ≤ I.recd.base.term.s := by
      obtain ⟨l,_,_,h⟩ := H.replay
      rw [hv]
      have hm : v ∈ words I.hist.work := by
        unfold D4.terminal at htv
        cases eq : I.hist.work.getLast? <;> simp [eq] at htv
        subst_vars
        obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp eq
        exact mem_words (by rw [hl]; simp)
      exact (h v hm).2.1
    change I.recd.base.term.e+1 ≤ τ at h₂
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range'] at hk
    dsimp only at hk
    have heq : SCB25.bareVtx x.P W₀ k = SCB25.bareVtx x.P U₀ k :=
      same e hp k (by omega) (by omega)
    simp only [heq]
  unfold D4.terminalFaces
  dsimp only
  congr 1
  · apply List.flatMap_congr
    intro q hq
    simp only [D4.rowFaces,row_vertex L p H e hp hq]
  · cases h : I.recd.base.tkind <;> first | rfl | exact hs (by simp [h]) _

private theorem cover_eq :
    D8.coverFactor L p x W₀ η I = D8.coverFactor L p x U₀ η I := by
  obtain ⟨v,ht,_⟩ := H.free
  have hdecl : D4.declarations L x W₀ I.hist I.recd = D4.declarations L x U₀ I.hist I.recd := by
    simp only [D4.declarations,ht,terminal_eq L p H e hp]
    cases h : I.recd.base.strPiv with
    | nil => rfl
    | cons i is => simp only [stretch_eq L p H e hp (i := i) (by rw [h]; simp)]
  simp only [D8.coverFactor,tags,D4.tagSets,hdecl]

private theorem emit_eq : D8.emit L p x W₀ η I = D8.emit L p x U₀ η I := by
  have he : (emissions x I).map (D5.emEnc x W₀) = (emissions x I).map (D5.emEnc x U₀) := by
    apply List.map_congr_left
    intro y hy
    obtain ⟨q,hq,hy⟩ := List.mem_filterMap.mp hy
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    simp only [D5.emEnc,row_vertex L p H e hp hq]
  simp only [D8.emit,he]


omit hp e in
private theorem gap_bound {i : ℕ} (hi : i ∈ I.recd.base.strPiv) :
    i + D5.stopGap I.recd.base i ≤ τ := by
  have hu := H.finish
  have hl := (H.mark i hi).2
  unfold D5.stopGap
  dsimp only
  cases hf : (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [I.recd.base.tmark])).find?
      (fun a => a.1 == i) with
  | none => simp; omega
  | some z =>
    have hz := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2
    have hh : z.2 ≤ I.recd.base.tmark := by
      rcases List.mem_append.mp hz with h|h
      · exact (H.mark _ (List.mem_of_mem_tail h)).2.le
      · exact (List.mem_singleton.mp h).le
    simp only [Option.map_some,Option.getD_some]
    omega

private theorem static_eq (hω : 0 ≤ (D6.Grid L p x).omegaK4)
    (q : D4.Inc d) (hq : q ∈ D4.rows I.recd) :
    D9.staticRow L p x W₀ η I.recd q = D9.staticRow L p x U₀ η I.recd q := by
  obtain ⟨ht,hs⟩ := H.rows q hq
  rcases hs with ⟨hc,hn,hi⟩|⟨hc,_,_⟩
  · obtain ⟨hl,hu⟩ := H.mark _ hi
    have hj := hu.trans_le H.finish
    have hslot : slotChron W₀ q.1.pos = slotChron U₀ q.1.pos := by
      rw [mask_slot a w _ (fun _ => hj),mask_slot a u _ (fun _ => hj),e.slot hl hj.le (fun _ => hj)]
    have hsucc : D8.successor x W₀ q.1 = D8.successor x U₀ q.1 := by
      simp only [D8.successor,hslot]
    have hlink : Link x W₀ U₀ q.1.pos (D5.stopGap I.recd.base q.1.pos) := by
      have hg := gap_bound L p H hi
      exact ⟨same e hp _ (by omega) hj.le,same e hp _ (by omega) (by omega),
        fun k hk => same e hp _ (by omega) (by omega)⟩
    have hrow : D8.row L p x W₀ η I.recd q 0 = D8.row L p x U₀ η I.recd q 0 := by
      cases he : D6.index x I.recd q with
      | none => simp only [D8.row,he]
      | some i =>
        have hi' : ∃ (j : Fin (x.t+1)) (s : Fin d), j.val = q.1.pos ∧ i = .inr (j,s) := by
          unfold D6.index at he
          obtain ⟨k,_,he⟩ := Option.bind_eq_some_iff.mp he
          rw [hn] at he
          obtain ⟨j,hj,he⟩ := Option.bind_eq_some_iff.mp he
          obtain ⟨s,_,he⟩ := Option.bind_eq_some_iff.mp he
          cases he
          refine ⟨j,s,?_,rfl⟩
          unfold D6.atFin at hj
          split at hj
          · cases hj; rfl
          · contradiction
        obtain ⟨j,s,hj,rfl⟩ := hi'
        rw [← hj] at hlink
        have hb := hlink.before L p η s hω I.recd q.1 hc ht (by rw [hj])
        simp only [D8.row,he,D8.multiplier,hsucc,ht,reduceCtorEq,if_false,hb]
    simp only [D9.staticRow,hc,hsucc,hrow]
  · have hv : D6.vertex x W₀ q.1.pos = D6.vertex x U₀ q.1.pos := row_vertex L p H e hp hq
    simp only [D9.staticRow,hc,D8.vacancy,hv]

theorem multiplier_eq (hω : 0 ≤ (D6.Grid L p x).omegaK4) :
    D9.multiplier L p x W₀ η a.cls I = D9.multiplier L p x U₀ η a.cls I := by
  have hs := List.map_congr_left (static_eq L p H e η hp hω)
  simp only [D9.multiplier,replay_eq L p H e η,cover_eq L p H e η hp,emit_eq L p H e η hp,hs]

end CritFPTAS.CA1V2J.P23
end

/-! # CA-1 v2, P23. Realization of the S and D factors

Use the common priority table on the recovered keys and compare the
summands on the entire D9 fibre. -/
noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 D12
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {d m : ℕ}

namespace P23

def MultLocal (L : Plan d) (p : Par) (x : Instc d) : Prop :=
  ∀ (η : Ω L p x) (n : Name L p x) (I : Part d x.t), I ∈ fiber L p x n →
    let a := iv L p x n
    ∀ w u, Agree x a.cls (spanLength L p x n) (procTime a) w u →
      D9.multiplier L p x (D9.slots a w) η a.cls I =
        D9.multiplier L p x (D9.slots a u) η a.cls I

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => Engine.model (kit Q L₀ p x)

theorem coef_local (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (hl : FieldLocl (Engine.model (kit Q L p x))) (hm : MultLocal L p x)
    (η : Ω L p x) (Hh : D11.Priorities x m) (n : Name L p x)
    (w u : Word d x.t)
    (he : Agree x (iv L p x n).cls (spanLength L p x n) (procTime (iv L p x n)) w u) :
    coef Q L p x w (priorities x Hh w) η n = coef Q L p x u (priorities x Hh u) η n := by
  let a := iv L p x n
  have he' (k : Fin x.t) (hk : k.val ∈ a.times) (hc : a.cls ≠ true) :
      letterAt w k = letterAt u k ∧ priorities x Hh w k.rev = priorities x Hh u k.rev := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hk
    have hp := a.len_pos
    have hb : spanLength L p x n = a.len-1 := if_neg hc
    have ht : (procTime a).val = a.start.val+a.len-1 := if_neg hc
    have he₀ : Agree x a.cls (spanLength L p x n) (procTime a) w u := he
    have hk' := he₀.key k (by omega) (by omega) (fun ht => (hc ht).elim)
    refine ⟨?_,congrArg Hh hk'⟩
    unfold letterAt
    rw [← depKey_letter x.P w,← depKey_letter x.P u,hk']
  by_cases hs : a.cls = false ∧ ∀ j : ℕ, slotChron w j = slotChron u j
  · dsimp only [FieldLocl, Engine.model, CA2.pack, Engine.tpl, kit] at hl
    exact (hl w u (priorities x Hh w) (priorities x Hh u) η).2.2.2.1
      n a rfl hs.1 hs.2 (fun k hk => he' k hk (by rw [hs.1]; decide))
  have ha : D9.address L p x w n = D9.address L p x u n :=
    congrArg (fun v => D7.address L p x v n) he.at_time.1
  unfold coef
  refine sum_congr rfl fun j _ => ?_
  let I := (fiber L p x n).get j
  have hi : I ∈ fiber L p x n := List.get_mem _ j
  obtain ⟨_,_,_,_,_,ht,_,hc⟩ := ((D9.mem_fiber L p x n I).mp hi).2
  have hp : D9.priorityFactor Q I.hist.src w (priorities x Hh w) =
      D9.priorityFactor Q I.hist.src u (priorities x Hh u) := by
    apply D9.priority_congr
    intro k hk
    exact he' k (ht k hk) fun eq => by rw [hc eq] at hk; exact notMem_empty k hk
  have hm' := hm η n I hi w u he
  simp only [D9.scalar,ha]
  rw [hp,hm']

theorem sum_local (hx : OK (L₀).K ε p x) (hm : MultLocal L₀ p x) : SLocal Q L₀ p x := by
  intro η Hh z a ha w u he
  unfold classSum
  refine sum_congr rfl fun n hn => ?_
  have ei := Option.some.inj (mem_filter.mp hn).2
  change iv L₀ p x n = a at ei
  subst a
  have hk : ∀ k, kind L₀ p x n ≠ .D k := by
    intro k hk
    have hc := ((names_proof hd Q ε h p x hx n).1 _ rfl).2.2.1.mpr ⟨k,hk⟩
    exact Bool.false_ne_true (ha.symm.trans hc)
  have hc := coef_local Q L₀ p x (out.locl_proof hd Q ε h p x hx) hm η Hh n w u (by
    simp only [spanLength,ha,Bool.false_eq_true,if_false]
    exact he)
  have hf := he.fore hd L₀ η n ha
  cases eq : kind L₀ p x n with
  | D k => exact (hk k eq).elim
  | O | P => simp only [hf,hc]

theorem dir_local (hx : OK (L₀).K ε p x) (hm : MultLocal L₀ p x) : DLocal Q L₀ p x := by
  intro η Hh z a ha k n hn hk w u he
  subst a
  have hc := coef_local Q L₀ p x (out.locl_proof hd Q ε h p x hx) hm η Hh n w u (by
    simp only [spanLength,ha,if_true]
    exact he)
  rw [directional,directional,he.bs hd L₀ η k,hc]

theorem realSD_of_multiplier (hx : OK (L₀).K ε p x) (hm : MultLocal L₀ p x) :
    FieldRealSD M₀ p.ξ (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re := by
  have ht := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact realSD_of_local Q L₀ p x ht (sum_local hd Q ε h p x hx hm) (dir_local hd Q ε h p x hx hm)

theorem mult_local (hx : OK (L₀).K ε p x) : MultLocal L₀ p x := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hω : 0 ≤ (D6.Grid L₀ p x).omegaK4 :=
    (ConcreteCA1.L.omegaT_pos hd (D0.early_pos hd h)).le
  have hp : PrefixTrace x := pref_proof hd Q ε h p x hx
  intro η n I hi _ w u he
  exact multiplier_eq L₀ p (windowed L₀ p x hd hx.1 hg n I hi) he η hp hω

end P23

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => Engine.model (kit Q L₀ p x)

/-- Both reverse banks realize their interval products on every live path. -/
theorem out.realSD_proof (hx : OK (L₀).K ε p x) :
    FieldRealSD M₀ p.ξ (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re :=
  P23.realSD_of_multiplier hd Q ε h p x hx (P23.mult_local hd Q ε h p x hx)

alias realSD_proof := out.realSD_proof

end CritFPTAS.CA1V2J
end
