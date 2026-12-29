import CritFPTAS.CA1V2_P16K3_ReqRole

/-! Reception is functional even when two terminal roles share one time mark. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {d t m : ℕ}

def rid (a : Atom d t) := a.row.map fun q => q.2.rid

theorem different_rid {u : CanonPart d t}
    (hn : ((back u).map fun q => q.2.rid).Nodup)
    {q : D4.Inc d} (hq : (back u)[1]? = some q) :
    rid (primary u) ≠ rid (secondary u q) := by
  refine Classical.byContradiction fun hf => hf ?_
  clear hf
  change ((back u).head?.map clip).map (fun q => q.2.rid) ≠ some q.2.rid
  generalize back u = l at hn hq ⊢
  cases l with
  | nil => contradiction
  | cons y ys =>
    have hm : q ∈ ys := List.mem_of_getElem? (i := 0) hq
    intro he
    have hh : y.2.rid = q.2.rid := Option.some.inj he
    exact (List.nodup_cons.mp hn).1 (List.mem_map.mpr ⟨q,hm,hh.symm⟩)

theorem rid_inj {u : CanonPart d t}
    (hn : ((back u).map fun q => q.2.rid).Nodup) :
    Set.InjOn rid (atoms u : Set (Atom d t)) := by
  intro a ha b hb he
  rcases mem_atoms.mp ha with rfl | ⟨q,hq,rfl⟩
  · rcases mem_atoms.mp hb with rfl | ⟨y,hy,rfl⟩
    · rfl
    · exact (different_rid hn hy he).elim
  · rcases mem_atoms.mp hb with rfl | ⟨y,hy,rfl⟩
    · exact (different_rid hn hq he.symm).elim
    · rw [Option.some.inj (hq.symm.trans hy)]

section Place
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {hs : List (Replay d x.t)} {c : List (Part d x.t)} {I : Part d x.t}

theorem rid_nodup (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c) (hi : I ∈ c) :
    ((back (canonPart L p I)).map fun q => q.2.rid).Nodup := by
  have hh : (D4.rows I.recd).map Prod.snd = I.recd.rx :=
    P7K.S3w.rows_snd (ReqScalar.row_parts hc hi).1
  have hn : I.recd.rids.Nodup := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
    exact hv.2.2.2.2.2.2.2.1 i (mem_univ _)
  rw [IRec2.rids,← hh,List.map_map,ReqScalar.row_split,List.map_append] at hn
  exact (List.nodup_append.mp hn).2.1

theorem rid_real (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    {a b : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms)
    (hb : b ∈ (Arrow.records L p c).biUnion atoms)
    (hm : a.mark = b.mark) (he : rid a = rid b) : a = b := by
  obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
  obtain ⟨v,hv',hb⟩ := mem_biUnion.mp hb
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv')
  have hI := ReqLand.owner_unique hv hi hj
    ((mark_eq ha).symm.trans (hm.trans (mark_eq hb)))
  subst J
  exact rid_inj (u := canonPart L p I) (rid_nodup hc hv hi) ha hb he

theorem ungroup {a : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms) :
    ∃ I ∈ c, a ∈ atoms (canonPart L p I) := by
  obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  exact ⟨I,hi,ha⟩

theorem empty_same (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    {a b : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms)
    (hb : b ∈ (Arrow.records L p c).biUnion atoms)
    (hm : a.mark = b.mark) : a.row = none ↔ b.row = none := by
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨J,hj,hbj⟩ := ungroup hb
  have hI := ReqLand.owner_unique hv hi hj
    ((mark_eq hai).symm.trans (hm.trans (mark_eq hbj)))
  rw [row_empty hc hi hai,row_empty hc hj hbj,hI]

theorem receiver (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    {a b z : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms)
    (hb : b ∈ (Arrow.records L p c).biUnion atoms)
    (hz : sends z a) (hz' : sends z b) : a = b := by
  obtain ⟨q,hq,ht,hr⟩ := hz
  obtain ⟨r,hr',ht',hm⟩ := hz'
  obtain rfl := Option.some.inj (hr'.symm.trans hq)
  have he := Option.some.inj (ht.symm.trans ht')
  apply rid_real hc hv ha hb he
  have hiff := empty_same hc hv ha hb he
  unfold rid
  cases hx : a.row with
  | none => rw [hiff.mp hx]
  | some y =>
    cases hy : b.row with
    | none =>
      rw [hiff.mpr hy] at hx
      contradiction
    | some s =>
      exact congrArg some (Option.some.inj ((hr _ hx).symm.trans (hm _ hy)))

theorem same_mark (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    (hp : c ∈ D8.placements L p x w)
    {a b : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms)
    (hb : b ∈ (Arrow.records L p c).biUnion atoms)
    (hm : a.mark = b.mark) (hne : a ≠ b) :
    ¬ (sends a b ∧ sends b a) := by
  rintro ⟨⟨q,hq,_,hr⟩,⟨y,hy,_,hs⟩⟩
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨J,hj,hbj⟩ := ungroup hb
  obtain ⟨r,hr',rfl⟩ := row_of_atom hai hq
  obtain ⟨s,hs',rfl⟩ := row_of_atom hbj hy
  have hw : r.2.wd = s.2.wd := (back_fields hc hi hr').2.trans
    (((mark_eq hai).symm.trans (hm.trans (mark_eq hbj))).trans (back_fields hc hj hs').2.symm)
  have hid : r.2.rid ≠ s.2.rid := by
    intro he
    apply hne
    apply rid_real hc hv ha hb hm
    unfold rid
    rw [hq,hy]
    exact congrArg some he
  exact ReqLand.no_two_cycle hp hi (q := r) (List.mem_of_mem_drop hr') hj
    (y := s) (List.mem_of_mem_drop hs') hw hid ⟨hr (clip s) hy,hs (clip r) hq⟩

theorem receiver_exists (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D4.decorate L p x w hs) (hp : c ∈ D8.placements L p x w)
    {a : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms)
    {z : D4.Inc d} (hz : a.row = some z) {k} (ht : z.1.tgt = some k) :
    ∃ b ∈ (Arrow.records L p c).biUnion atoms, sends a b := by
  obtain ⟨I,hI,hau⟩ := ungroup ha
  obtain ⟨q,hq,rfl⟩ := row_of_atom hau hz
  have hdec := hc
  have hqr : q ∈ D4.rows I.recd := List.mem_of_mem_drop hq
  obtain ⟨J,hJ,he,hrecv⟩ := ReqLand.receiver hd hr hg hp hI hqr (k := k) ht
  have htarget : ∃ b ∈ atoms (canonPart L p J),
      ∀ y, b.row = some y → q.2.rcv = some y.2.rid := by
    by_cases hj : J.recd.base.tkind = .wall
    · refine ⟨_,primary_mem _,fun y h => ?_⟩
      rw [(row_empty hdec hJ (primary_mem (canonPart L p J))).mpr hj] at h
      contradiction
    obtain ⟨y,hy,hs,hry⟩ := hrecv hj
    rw [ReqScalar.row_split] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact (hs (front_fields hdec hJ hy).1).elim
    obtain ⟨b,hb,hby⟩ := atom_of_row (u := canonPart L p J) (back_len hdec hJ) hy
    refine ⟨b,hb,fun z hz => ?_⟩
    rw [← Option.some.inj (hby.symm.trans hz)]
    exact hry
  obtain ⟨b,hb',hrc⟩ := htarget
  have hn : b ∈ (Arrow.records L p c).biUnion atoms :=
    mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hJ),hb'⟩
  have he' : b.mark = k := (mark_eq hb').trans he
  exact ⟨_,hn,_,hz,by rw [he']; exact ht,hrc⟩

end Place

variable {p : Par} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
variable {γ : CanonComp d x.t}
include hx hw

theorem receiver_unique (hγ : G₀ γ) {a b z : Atom d x.t}
    (ha : a ∈ encode γ) (hb : b ∈ encode γ) (hz : sends z a) (hz' : sends z b) : a = b := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha hb
  rw [← hj] at ha hb
  exact receiver (ReqLayout.decorated hd Q ε h p x w hx j) (Arrow.valid_of_records hpl j.2.1)
    ha hb hz hz'

theorem no_two_cycle (hγ : G₀ γ) {a b : Atom d x.t}
    (ha : a ∈ encode γ) (hb : b ∈ encode γ) (hm : a.mark = b.mark) (hne : a ≠ b) :
    ¬ (sends a b ∧ sends b a) := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha hb
  rw [← hj] at ha hb
  exact same_mark (ReqLayout.decorated hd Q ε h p x w hx j) (Arrow.valid_of_records hpl j.2.1)
    (List.get_mem C₀ j.1) ha hb hm hne

theorem has_receiver (hγ : G₀ γ) {a : Atom d x.t} (ha : a ∈ encode γ)
    {z : D4.Inc d} (hz : a.row = some z) {k} (ht : z.1.tgt = some k) :
    ∃! b, b ∈ encode γ ∧ sends a b := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  have hex : ∃ b ∈ encode γ, sends a b := by
    unfold encode at ha ⊢
    rw [← hj] at ha ⊢
    exact receiver_exists hd hx.1 (P16K.P1.g_two hd Q ε h)
      (ReqLayout.decorated hd Q ε h p x w hx j) (List.get_mem C₀ j.1) ha hz ht
  obtain ⟨b,hb,hs⟩ := hex
  exact ⟨b,⟨hb,hs⟩,fun _ hv => receiver_unique hd Q ε h x w η hx hw hγ hv.1 hb hv.2 hs⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
