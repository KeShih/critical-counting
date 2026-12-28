import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Window

/-!
# P7. Physical requests in the same interval

Translate indices by the relative offset in the terminal interval. All
side-slot comparisons are made on successful bare walks.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 SCShort SC.Proj
open private atFin_data success_trace from CritFPTAS.CA1V2_P7_Window
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

section Ordinary
open ConcreteD

abbrev lo (a : Request x) := a.recd.base.term.s
abbrev lastPos (a : Request x) := a.recd.base.term.e
abbrev pivot (a : Request x) := a.inc.1.pos

theorem issuer_in_term (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Request x} (ha : Issued L p x a) (hn : a.inc.2.nm.isSome) :
    lo x a ≤ pivot x a ∧ pivot x a ≤ lastPos x a ∧ pivot x a < x.t ∧ lastPos x a ≤ x.t := by
  obtain ⟨c,hc,I,hi,he,hq,hz⟩ := ha
  obtain ⟨h₁,h₂,h₃⟩ := issuer_bounds L p x hr hg ⟨c,hc,I,hi,he,hq,hz⟩ hq hn
  refine ⟨h₁,h₂,h₃,?_⟩
  unfold lastPos
  rw [← he]
  exact ((valid_of_placement L p x _ hc (List.ne_nil_of_mem hi)).1 I hi).1.last_le
    (by omega : 1 ≤ L.block.g)

theorem ordinary_index (a : Request x) (ha : D6.index x a.recd a.inc = some a.idx)
    (hn : a.inc.2.nm.isSome) :
    ∃ i : D6.Window d x.t, a.idx = .inl i ∧ i.1.val = lo x a ∧
    i.2.1.val = a.recd.base.term.span ∧ i.2.2.1.val = pivot x a - lo x a ∧
    i.2.2.2.val = roleField a.inc * (d+2) + a.inc.1.slot.getD d := by
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hn
  unfold D6.index at ha
  obtain ⟨k,hk,ha⟩ := Option.bind_eq_some_iff.mp ha
  rw [hu] at ha
  obtain ⟨s,hs,ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨l,hl,ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨o,ho,ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨r,hr,ha⟩ := Option.bind_eq_some_iff.mp ha
  exact ⟨(s,l,o,r),(Option.some.inj ha).symm,atFin_data hs,atFin_data hl,atFin_data ho,
    by rw [roleField,hu,hk]; exact atFin_data hr⟩

theorem extent_data {a b : Request x} (ha : Issued L p x a) (hb : Issued L p x b)
    (hna : a.inc.2.nm.isSome) (hnb : b.inc.2.nm.isSome) (hs : SameWindow L x a b) :
    pivot x a - lo x a = pivot x b - lo x b ∧
    lastPos x a - pivot x a = lastPos x b - pivot x b ∧
    roleField a.inc = roleField b.inc ∧ a.inc.1.slot.getD d = b.inc.1.slot.getD d := by
  obtain ⟨hc,hf⟩ := named_read L x p ha hna
  obtain ⟨hc',hf'⟩ := named_read L x p hb hnb
  have he := hs.init
  simp only [initial,D5.extents,if_neg hc,if_neg hc',hf,hf',Option.map_none,Option.getD_none,
    Nat.max_zero,List.cons.injEq] at he
  exact ⟨he.2.2.2.2.1,he.2.2.2.2.2.1,he.1,he.2.2.1⟩

theorem near_prev {a b : Request x} (h : Nearby L x a b) (h' : Nearby L x b a) :
    D6.previous x a.path (pivot x a) = D6.previous x b.path (pivot x b) := by
  have le1 (q : Request x) : 1 ≤ leftSteps L x q :=
    le_trans (by unfold reach; omega : 1 ≤ reach L x q) (le_max_right ..)
  unfold pivot D6.previous
  by_cases hz : 1 ≤ a.inc.1.pos
  · obtain ⟨ht,he⟩ := h.left 1 (le1 _) hz
    rw [if_neg (by omega),if_neg (by omega),he]
  · have ht : ¬1 ≤ b.inc.1.pos := fun ht => hz (h'.left 1 (le1 _) ht).1
    rw [if_pos (by omega),if_pos (by omega)]

theorem issuer_neighbors {a b : Request x} (hw : (x.P.bareRun a.path).isSome)
    (hv : (x.P.bareRun b.path).isSome) (ha : pivot x a < x.t)
    (hs : SameWindow L x a b) (h : Nearby L x a b) (h' : Nearby L x b a) :
    Neighbors x a.path b.path (pivot x a) (pivot x b) := by
  refine ⟨near_prev L x h h',hs.vertex,?_⟩
  obtain ⟨ht,he⟩ := h.right 1
    (le_trans (by unfold reach; omega : 1 ≤ reach L x a) (le_max_right ..)) ha
  rw [success_trace x a.path hw _ ha,success_trace x b.path hv _ ht]
  exact congrArg some he

/-- Synchronized endpoints including both exterior pins. -/
def Pins (a b : Request x) : Prop :=
  D6.previous x a.path (lo x a) = D6.previous x b.path (lo x b) ∧
  trace x a.path (lastPos x a+1) = trace x b.path (lastPos x b+1)

structure Position (a b : Request x) : Prop where
  leftA : lo x a ≤ pivot x a
  rightA : pivot x a ≤ lastPos x a
  endA : lastPos x a ≤ x.t
  leftB : lo x b ≤ pivot x b
  rightB : pivot x b ≤ lastPos x b
  endB : lastPos x b ≤ x.t
  diffL : pivot x a - lo x a = pivot x b - lo x b
  diffR : lastPos x a - pivot x a = lastPos x b - pivot x b
  inside : ∀ k, lo x a + k ≤ lastPos x a →
    D6.vertex x a.path (lo x a + k) = D6.vertex x b.path (lo x b + k)

theorem get_position (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a b : Request x} (ha : Issued L p x a) (hb : Issued L p x b)
    (hna : a.inc.2.nm.isSome) (hnb : b.inc.2.nm.isSome)
    (hs : SameWindow L x a b) (h : Nearby L x a b) : Position x a b := by
  obtain ⟨h₁,h₂,_,h₃⟩ := issuer_in_term L p x hr hg ha hna
  obtain ⟨h₄,h₅,_,h₆⟩ := issuer_in_term L p x hr hg hb hnb
  obtain ⟨he,hf,_⟩ := extent_data L p x ha hb hna hnb hs
  obtain ⟨hc,_⟩ := named_read L x p ha hna
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,he,hf,?_⟩
  intro k hk
  by_cases hl : lo x a + k ≤ pivot x a
  · let n := pivot x a - (lo x a+k)
    have hm : n ≤ leftSteps L x a := by
      rw [leftSteps,D5.extents,if_neg hc]
      exact le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) (le_max_left ..)
    have hj : D6.vertex x a.path (pivot x a - n) = D6.vertex x b.path (pivot x b - n) :=
      (h.left n hm (Nat.sub_le ..)).2
    unfold n at hj
    rw [show pivot x a - (pivot x a - (lo x a+k)) = lo x a+k by omega,
      show pivot x b - (pivot x a - (lo x a+k)) = lo x b+k by omega] at hj
    exact hj
  · let n := lo x a+k - pivot x a
    have hm : n ≤ rightSteps L x a := by
      rw [rightSteps,D5.extents,if_neg hc]
      exact le_trans (Nat.sub_le_sub_right hk _) ((le_max_left ..).trans (le_max_left ..))
    have ht : pivot x a + n ≤ x.t := by unfold n; omega
    have hj : D6.vertex x a.path (pivot x a+n) = D6.vertex x b.path (pivot x b+n) :=
      (h.right n hm ht).2
    unfold n at hj
    rw [show pivot x a + (lo x a+k - pivot x a) = lo x a+k by omega,
      show pivot x b + (lo x a+k - pivot x a) = lo x b+k by omega] at hj
    exact hj

theorem Position.neighbors {a b : Request x} (h : Position x a b)
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (he : Pins x a b) (k : ℕ) (hk : lo x a + k ≤ lastPos x a) :
    Neighbors x a.path b.path (lo x a+k) (lo x b+k) := by
  obtain ⟨hl,hr,ht,hl',hr',ht',hd,hf,hh⟩ := h
  refine ⟨?_,hh k hk,?_⟩
  · cases k with
    | zero => exact he.1
    | succ k =>
      simp only [D6.previous,Nat.add_succ,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      exact congrArg some (hh k (by omega))
  · by_cases hk' : lo x a + k = lastPos x a
    · rw [hk',show lo x b+k = lastPos x b by omega]
      exact he.2
    rw [success_trace x a.path hw _ (by omega),success_trace x b.path hv _ (by omega)]
    simp only [Nat.add_assoc]
    exact congrArg some (hh (k+1) (by omega))

theorem Position.symm {a b : Request x} (h : Position x a b) : Position x b a := by
  obtain ⟨hl,hr,ht,hl',hr',ht',hd,hf,hh⟩ := h
  exact ⟨hl',hr',ht',hl,hr,ht,hd.symm,hf.symm,fun k hk => (hh k (by omega)).symm⟩

structure Fits (a : Request x) : Prop where
  start : a.idx.st = lo x a
  finish : a.idx.st + a.idx.len = lastPos x a + 1

theorem fits (a : Request x) (ha : D6.index x a.recd a.inc = some a.idx)
    (hn : a.inc.2.nm.isSome) (hl : lo x a ≤ lastPos x a) : Fits x a := by
  obtain ⟨i,hi,hs,he,_⟩ := ordinary_index x a ha hn
  constructor
  · rw [hi]; exact hs
  · rw [hi,Idx13.st,Idx13.len,hs,he,Rec.span]
    change lo x a + (lastPos x a + 1 - lo x a) = _
    omega

structure Aligned (a b : Request x) : Prop extends Position x a b where
  liveA : (x.P.bareRun a.path).isSome
  liveB : (x.P.bareRun b.path).isSome
  fitsA : Fits x a
  fitsB : Fits x b
  pins : Pins x a b

theorem Aligned.symm {a b : Request x} (h : Aligned x a b) : Aligned x b a :=
  ⟨Position.symm x h.toPosition,h.liveB,h.liveA,h.fitsB,h.fitsA,⟨h.pins.1.symm,h.pins.2.symm⟩⟩

theorem Aligned.protect_sub {a b : Request x} (h : Aligned x a b) :
    D6.protect x a.path a.idx ⊆ D6.protect x b.path b.idx := by
  intro u hu
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
  simp only [mem_filter,mem_Icc,↓h.fitsA.finish,h.fitsA.start] at hk
  rw [D6.protect,h.fitsB.finish,h.fitsB.start]
  obtain ⟨hl,hr,ht,hl',hr',ht',hd,hf,hh⟩ := h.toPosition
  by_cases hlk : k < lo x a
  · have hp := h.pins.1
    rw [D6.previous,if_neg (by omega),D6.previous] at hp
    split at hp
    · contradiction
    exact mem_image.mpr ⟨lo x b - 1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,by omega⟩,
      by rw [show k = lo x a-1 by omega]; exact (Option.some.inj hp).symm⟩
  by_cases hkr : lastPos x a < k
  · have hp := h.pins.2
    rw [success_trace x a.path h.liveA _ (by omega)] at hp
    have hbt : lastPos x b+1 ≤ x.t := by
      by_contra hb
      simp [trace,hb] at hp
    rw [success_trace x b.path h.liveB _ hbt] at hp
    exact mem_image.mpr ⟨lastPos x b+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,hbt⟩,
      by rw [show k = lastPos x a+1 by omega]; exact (Option.some.inj hp).symm⟩
  have he := hh (k-lo x a) (by omega)
  rw [Nat.add_sub_of_le (by omega : lo x a ≤ k)] at he
  exact mem_image.mpr ⟨lo x b+(k-lo x a),mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    by omega⟩,he.symm⟩

def shiftLabel (a b : Request x) (c : D6.Label d) : D6.Label d :=
  (lo x b + (c.1 - lo x a),c.2)

def sideLabel (a : Request x) (s : Fin d) : D6.Label d := (pivot x a,s)

theorem cp_mem {a : Request x} (h : Fits x a) (s : Fin d) (c : D6.Label d) :
    c ∈ D6.counterparts x a.path a.idx (sideLabel x a s) ↔
      c ≠ sideLabel x a s ∧ (lo x a ≤ c.1 ∧ c.1 ≤ lastPos x a) ∧
        c.2 ∈ D6.sides x a.path c.1 := by
  simp only [D6.counterparts,mem_erase,mem_filter,mem_product,mem_univ,and_true,
    mem_Ico,↓h.finish,h.start,Nat.lt_succ_iff]

theorem Aligned.at_offset {a b : Request x} (h : Aligned x a b) {c : D6.Label d}
    (hc : lo x a ≤ c.1 ∧ c.1 ≤ lastPos x a) :
    Neighbors x a.path b.path c.1 (shiftLabel x a b c).1 := by
  have he := Position.neighbors x h.toPosition h.liveA h.liveB h.pins
    (c.1-lo x a) (by omega)
  rw [Nat.add_sub_of_le hc.1] at he
  exact he

theorem Aligned.maps_cp {a b : Request x} (h : Aligned x a b) (s : Fin d) (c : D6.Label d)
    (hc : c ∈ D6.counterparts x a.path a.idx (sideLabel x a s)) :
    shiftLabel x a b c ∈ D6.counterparts x b.path b.idx (sideLabel x b s) := by
  obtain ⟨hn,hp,hm⟩ := (cp_mem x h.fitsA s c).mp hc
  obtain ⟨hl,hr,ht,hl',hr',ht',hd,hf,_⟩ := h.toPosition
  have he : (shiftLabel x a b c).1 ≤ lastPos x b := by simp only [shiftLabel]; omega
  refine (cp_mem x h.fitsB s _).mpr ⟨?_,⟨Nat.le_add_right ..,he⟩,?_⟩
  · intro hj
    apply hn
    simp only [shiftLabel,sideLabel,Prod.mk.injEq] at hj
    exact Prod.ext (by change c.1 = pivot x a; omega) hj.2
  · rw [← Neighbors.same_sides x (Aligned.at_offset x h hp) h.liveA h.liveB
      (hp.2.trans ht) (he.trans ht')]
    exact hm

theorem Aligned.shift_back {a b : Request x} (h : Aligned x a b) (s : Fin d) (c : D6.Label d)
    (hc : c ∈ D6.counterparts x a.path a.idx (sideLabel x a s)) :
    shiftLabel x b a (shiftLabel x a b c) = c := by
  have hp := ((cp_mem x h.fitsA s c).mp hc).2.1
  refine Prod.ext ?_ rfl
  simp only [shiftLabel]
  omega

theorem side_tree {w v : Word d x.t} {i j : ℕ} (h : Neighbors x w v i j) (s : Fin d) :
    D6.tree x w (i,s) = D6.tree x v (j,s) := by
  simp only [D6.tree,h.here,Neighbors.same_root x h s]

theorem Aligned.side {a b : Request x} (h : Aligned x a b) :
    Neighbors x a.path b.path (pivot x a) (pivot x b) := by
  have ht := Position.neighbors x h.toPosition h.liveA h.liveB h.pins
    (pivot x a - lo x a) (by rw [Nat.add_sub_of_le h.leftA]; exact h.rightA)
  rw [Nat.add_sub_of_le h.leftA,h.diffL,Nat.add_sub_of_le h.leftB] at ht
  exact ht

open SCLevels SCLevelsN1518 in
theorem Aligned.comparisons {a b : Request x} (h : Aligned x a b) (s : Fin d) (w : Wd d) :
    D6.comparisons x a.path a.idx (sideLabel x a s) w =
      D6.comparisons x b.path b.idx (sideLabel x b s) w := by
  classical
  have hp := Subset.antisymm (Aligned.protect_sub x h) (Aligned.protect_sub x (Aligned.symm x h))
  have ht : D6.tree x a.path (sideLabel x a s) = D6.tree x b.path (sideLabel x b s) :=
    side_tree x (Aligned.side x h) s
  simp only [D6.comparisons,ht,hp]
  refine congrArg (· + _) (sum_nbij' (shiftLabel x a b) (shiftLabel x b a)
    (Aligned.maps_cp x h s) (Aligned.maps_cp x (Aligned.symm x h) s)
    (Aligned.shift_back x h s) (Aligned.shift_back x (Aligned.symm x h) s) ?_)
  intro c hc
  have he : D6.tree x a.path c = D6.tree x b.path (shiftLabel x a b c) :=
    side_tree x (Aligned.at_offset x h (((cp_mem x h.fitsA s c).mp hc).2.1)) c.2
  rw [he]

/-- Recenter the ordinary request at its pivot. -/
def sideSlot (a : Request x) : Option (Fin d) := by
  let r := roleField a.inc * (d+2) + a.inc.1.slot.getD d
  exact if 0 < r / (d+2) then
      (D6.atFin d (r % (d+2))).bind fun s =>
        if s ∈ D6.sides x a.path (pivot x a) then some s else none
    else none

theorem sideSlot_spec (a : Request x) (ha : D6.index x a.recd a.inc = some a.idx)
    (hn : a.inc.2.nm.isSome) (hl : lo x a ≤ pivot x a) (he : pivot x a ≤ lastPos x a)
    (ht : pivot x a < x.t) :
    D6.physical x a.path a.idx = (sideSlot x a).map (sideLabel x a) := by
  obtain ⟨i,hi,hs,hh,ho,hr⟩ := ordinary_index x a ha hn
  have hk : i.1.val + i.2.2.1.val = pivot x a := by rw [hs,ho,Nat.add_sub_of_le hl]
  have hf : i.2.2.1.val < i.2.1.val := by
    rw [ho,hh,Rec.span]
    change pivot x a - lo x a < lastPos x a + 1 - lo x a
    omega
  simp only [hi,D6.physical,D6.request,hk,hr,hf,ht,true_and,sideSlot]
  split
  · generalize D6.atFin d _ = s
    cases s with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      split <;> rfl
  · rfl

theorem sideSlot_eq {a b : Request x} (ha : Issued L p x a) (hb : Issued L p x b)
    (hna : a.inc.2.nm.isSome) (hnb : b.inc.2.nm.isSome)
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (hta : pivot x a < x.t) (htb : pivot x b < x.t)
    (hs : SameWindow L x a b) (h : Nearby L x a b) (h' : Nearby L x b a) :
    sideSlot x a = sideSlot x b := by
  obtain ⟨_,_,hr,hk⟩ := extent_data L p x ha hb hna hnb hs
  have he := Neighbors.same_sides x (issuer_neighbors L x hw hv hta hs h h') hw hv hta.le htb.le
  simp only [sideSlot,hr,hk,he]

/-- Counts at corresponding nodes of the common forward tree. -/
def SameCounts (a b : Request x) (s : Fin d) : Prop :=
  ∀ w : SCLevels.Wd d, D6.comparisons x a.path a.idx (sideLabel x a s) w =
    D6.comparisons x b.path b.idx (sideLabel x b s) w

theorem same_cut {a b : Request x} {i j : D6.Window d x.t}
    (ha : a.idx = .inl i) (hb : b.idx = .inl j)
    (h : Neighbors x a.path b.path (pivot x a) (pivot x b)) {s : Fin d}
    (hc : SameCounts x a b s) :
    D6.cut x a.path a.idx (some (sideLabel x a s)) =
      D6.cut x b.path b.idx (some (sideLabel x b s)) := by
  classical
  have ht : D6.tree x a.path (sideLabel x a s) = D6.tree x b.path (sideLabel x b s) :=
    side_tree x h s
  have hm : D6.marked x a.path a.idx (sideLabel x a s) =
      D6.marked x b.path b.idx (sideLabel x b s) := by
    unfold SameCounts at hc
    simp only [D6.marked,ht,hc]
  have hw : D6.markSum x a.path a.idx (sideLabel x a s) =
      D6.markSum x b.path b.idx (sideLabel x b s) := by
    unfold SameCounts at hc
    simp only [D6.markSum,ht,hc]
  rw [ha,hb] at hm hw ⊢
  have hu := Neighbors.same_root x h s
  unfold sideLabel at hm hw ht ⊢
  simp only [D6.cut,D6.weight,hu,h.here,hw,hm,ht]
  congr 1

theorem same_ordinary {a b : Request x} (ha : D6.index x a.recd a.inc = some a.idx)
    (hb : D6.index x b.recd b.inc = some b.idx)
    (hna : a.inc.2.nm.isSome) (hnb : b.inc.2.nm.isSome)
    (hta : pivot x a < x.t) (htb : pivot x b < x.t)
    (hr : a.inc.1.rho = b.inc.1.rho) (hp : Position x a b)
    (h : Neighbors x a.path b.path (pivot x a) (pivot x b))
    (hs : sideSlot x a = sideSlot x b)
    (hc : ∀ s, sideSlot x a = some s → SameCounts x a b s) : SameTree x a b := by
  have ha' := sideSlot_spec x a ha hna hp.leftA hp.rightA hta
  have hb' := sideSlot_spec x b hb hnb hp.leftB hp.rightB htb
  rw [← hs] at hb'
  obtain ⟨i,hi,_⟩ := ordinary_index x a ha hna
  obtain ⟨j,hj,_⟩ := ordinary_index x b hb hnb
  cases hz : sideSlot x a with
  | none =>
    have hl := (fits x a ha hna (hp.leftA.trans hp.rightA)).start
    have hl' := (fits x b hb hnb (hp.leftB.trans hp.rightB)).start
    have he := hp.inside 0 (hp.leftA.trans hp.rightA)
    simp only [Nat.add_zero] at he
    simp only [SameTree,tree,slot,ha',hb',hz,Option.map_none,Option.getD_none,hr,D6.cut,hl,hl',he]
    exact ⟨trivial,trivial⟩
  | some s =>
    have he := same_cut x hi hj h (hc s hz)
    simp only [SameTree,tree,slot,ha',hb',hz,Option.map_some,Option.getD_some,hr,he]
    exact ⟨h.here,trivial⟩

def CoveredPins (a : Request x) : Prop :=
  pivot x a - lo x a < reach L x a ∧ lastPos x a - pivot x a < reach L x a

theorem pins_of_cover {a b : Request x} (hw : (x.P.bareRun a.path).isSome)
    (hv : (x.P.bareRun b.path).isSome)
    (hs : SameWindow L x a b) (h : Nearby L x a b) (h' : Nearby L x b a)
    (hp : Position x a b) (hc : CoveredPins L x a) : Pins x a b := by
  obtain ⟨hl,hr,ht,hl',hr',ht',hd,hf,_⟩ := hp
  obtain ⟨h₁,h₂⟩ := hc
  have he : reach L x a = reach L x b := by rw [reach,reach,SameWindow.rho L x hs]
  constructor
  · let k := pivot x a - lo x a + 1
    have hl₁ : k ≤ leftSteps L x a := le_trans h₁ (le_max_right ..)
    have hl₂ : k ≤ leftSteps L x b := le_trans (he ▸ h₁ : k ≤ reach L x b) (le_max_right ..)
    unfold D6.previous
    by_cases hz : lo x a = 0
    · have hz' : lo x b = 0 := by
        by_contra hh
        have hk : k ≤ pivot x b := by unfold k; omega
        have hk' : k ≤ pivot x a := (h'.left k hl₂ hk).1
        unfold k at hk'
        omega
      rw [if_pos hz,if_pos hz']
    have hk : k ≤ pivot x a := by unfold k; omega
    have hk' : k ≤ pivot x b := (h.left k hl₁ hk).1
    have hh : D6.vertex x a.path (pivot x a - k) = D6.vertex x b.path (pivot x b - k) :=
      (h.left k hl₁ hk).2
    unfold k at hk' hh
    rw [if_neg hz,if_neg (by omega)]
    rw [show pivot x a - (pivot x a - lo x a + 1) = lo x a - 1 by omega,
        show pivot x b - (pivot x a - lo x a + 1) = lo x b - 1 by omega] at hh
    exact congrArg some hh
  · let k := lastPos x a - pivot x a + 1
    have hr₁ : k ≤ rightSteps L x a := le_trans h₂ (le_max_right ..)
    have hr₂ : k ≤ rightSteps L x b := le_trans (he ▸ h₂ : k ≤ reach L x b) (le_max_right ..)
    have ha : pivot x a + k = lastPos x a + 1 := by unfold k; omega
    have hb : pivot x b + k = lastPos x b + 1 := by unfold k; omega
    rw [← ha,← hb]
    by_cases hk : pivot x a + k ≤ x.t
    · have hk' : pivot x b + k ≤ x.t := (h.right k hr₁ hk).1
      rw [success_trace x a.path hw _ hk,success_trace x b.path hv _ hk']
      exact congrArg some (h.right k hr₁ hk).2
    · have hk' : ¬ pivot x b + k ≤ x.t := fun hq => hk (h'.right k hr₂ hq).1
      rw [trace,dif_neg hk,trace,dif_neg hk']

/-- The remaining comparison is restricted to reads with an actual side
and an exterior pin outside the common window. -/
def BoundaryCounts : Prop :=
  ∀ a : Request x, Issued L p x a → x.P.live a.path →
    D6.index x a.recd a.inc = some a.idx → possible L x a → a.inc.2.nm.isSome →
    ∀ b : Request x, Issued L p x b → (x.P.bareRun b.path).isSome →
    D6.index x b.recd b.inc = some b.idx → b.inc.2.nm.isSome →
    SameWindow L x a b → Nearby L x a b → Nearby L x b a →
    Position x a b → ¬ CoveredPins L x a → ¬ Pins x a b →
    ∀ s, sideSlot x a = some s → sideSlot x b = some s → SameCounts x a b s

theorem ordinary_of_boundary (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ho : BoundaryCounts L p x) : OrdinaryTree L p x := by
  intro a ha hw hi hp hn b hb hv hj hn' hs h h'
  have hu := (SC.KID.bare_path_simple x.P a.path).1 hw
  have pos := get_position L p x hr hg ha hb hn hn' hs h
  have ht := (issuer_in_term L p x hr hg ha hn).2.2.1
  have ht' := (issuer_in_term L p x hr hg hb hn').2.2.1
  have he := sideSlot_eq L p x ha hb hn hn' hu hv ht ht' hs h h'
  apply same_ordinary x hi hj hn hn' ht ht' (SameWindow.rho L x hs) pos
    (issuer_neighbors L x hu hv ht hs h h') he
  intro s hslot
  by_cases hex : Pins x a b
  · have h₁ := fits x a hi hn (pos.leftA.trans pos.rightA)
    have h₂ := fits x b hj hn' (pos.leftB.trans pos.rightB)
    exact Aligned.comparisons x ⟨pos,hu,hv,h₁,h₂,hex⟩ s
  · exact ho a ha hw hi hp hn b hb hv hj hn' hs h h' pos
      (fun hc => hex (pins_of_cover L x hu hv hs h h' pos hc)) hex s hslot (he.symm.trans hslot)

/-- If the exterior pins differ we only need the mass at shared
regular roots, and only at labels on the live path. Counts that change
without changing this mass are immaterial. -/
def BoundaryMass : Prop :=
  ∀ a : Request x, Issued L p x a → x.P.live a.path →
    D6.index x a.recd a.inc = some a.idx → possible L x a → a.inc.2.nm.isSome →
    ∀ b : Request x, Issued L p x b → (x.P.bareRun b.path).isSome →
    D6.index x b.recd b.inc = some b.idx → b.inc.2.nm.isSome →
    SameWindow L x a b → Nearby L x a b → Nearby L x b a →
    Position x a b → ¬ CoveredPins L x a → ¬ Pins x a b →
    ∀ s, sideSlot x a = some s → sideSlot x b = some s → ¬ SameCounts x a b s →
    ∀ z ∈ roots L x a, z ∈ roots L x b → ∀ j, OnPath x a.path j →
      labelCode x (decodeLabel x j) ∉ exempt x a →
      massAt L x a z (decodeLabel x j) = massAt L x b z (decodeLabel x j)

theorem boundary_of_counts (ho : BoundaryCounts L p x) : BoundaryMass L p x := by
  intro a ha hw hi hp hn b hb hv hj hn' hs h h' pos hc hex s hk hks hne
  exact False.elim (hne (ho a ha hw hi hp hn b hb hv hj hn' hs h h' pos hc hex s hk hks))

theorem mass_of_boundary (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (ho : BoundaryMass L p x) : MassAgreement L p x := by
  intro a ha hw hi hp b hb hv hj hs z hz hz' j hpath
  have hu := (SC.KID.bare_path_simple x.P a.path).1 hw
  have hta := issued_pos L p x hr hg ha
  have htb := issued_pos L p x hr hg hb
  obtain ⟨hx,hy⟩ := recover_walks L x hu hv hta htb hs
  have h := nearby_of_walks L x hta htb ⟨hx,hy⟩
  have h' := nearby_of_walks L x htb hta ⟨hx.symm,hy.symm⟩
  have hnm := named_iff L x hs
  by_cases hn : a.inc.2.nm.isSome
  · have hn' := hnm.symm.trans hn
    have hu' := same_exempt L p x hr hg ha hb hn hn' h h' hs
    by_cases ht : labelCode x (decodeLabel x j) ∈ exempt x a
    · unfold labelCode at ht
      simp only [massAt,← hu',if_pos ht]
    have pos := get_position L p x hr hg ha hb hn hn' hs h
    have ht₁ := (issuer_in_term L p x hr hg ha hn).2.2.1
    have ht₂ := (issuer_in_term L p x hr hg hb hn').2.2.1
    have he := sideSlot_eq L p x ha hb hn hn' hu hv ht₁ ht₂ hs h h'
    by_cases htree : SameTree x a b
    · exact local_mass L x hδ h h' hs.vertex htree hu' z _
    have hnbr := issuer_neighbors L x hu hv ht₁ hs h h'
    have bad : ¬ ∀ s, sideSlot x a = some s → SameCounts x a b s :=
      fun hq => htree (same_ordinary x hi hj hn hn' ht₁ ht₂ (SameWindow.rho L x hs) pos hnbr he hq)
    obtain ⟨s,hq⟩ := not_forall.mp bad
    obtain ⟨hk,hbad⟩ := Classical.not_imp.mp hq
    have hex : ¬ Pins x a b := by
      intro hpin
      have h₁ := fits x a hi hn (pos.leftA.trans pos.rightA)
      have h₂ := fits x b hj hn' (pos.leftB.trans pos.rightB)
      exact hbad (Aligned.comparisons x ⟨pos,hu,hv,h₁,h₂,hpin⟩ s)
    exact ho a ha hw hi hp hn b hb hv hj hn' hs h h' pos
      (fun hc => hex (pins_of_cover L x hu hv hs h h' pos hc)) hex s hk
      (he.symm.trans hk) hbad z hz hz' j hpath ht
  · have hn' : ¬ b.inc.2.nm.isSome := by rw [← hnm]; exact hn
    have htree := directional_tree L x h h' hs hi hj (by simpa using hn) (by simpa using hn')
    exact local_mass L x hδ h h' hs.vertex htree (by simp only [exempt,if_neg hn,if_neg hn']) z _

end Ordinary

end CritFPTAS.CA1V2J.P7
