import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Phases
import CritFPTAS.SCShortN_witness_cap
import CritFPTAS.SCShortN_nat_walk_root

/-!
# P7. Translating the physical Z1 comparison

The two directed walks in a read have a common issuer. They recover
the neighboring vertices at relative offsets in each direction. A
cancelled arm tests only offsets within the recorded radius.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 SCShort SC.Proj
open private SCShort.bbSeg_spec from CritFPTAS.SCShortN_witness_cap
open private SCShort.bbSeg_length from CritFPTAS.SCShortN_nat_walk_root
open private SCShort.armOf_spec from CritFPTAS.SCShortN_z2_col
open private SCShort.length_lt_mx_of_mem_nodes SCShort.length_le_mx_of_mem_leaves
  from CritFPTAS.SCShortN_z6_unswitched

set_option maxHeartbeats 750000
set_option maxRecDepth 4096
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

theorem issued_pos (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Request x} (ha : Issued L p x a) : a.inc.1.pos ≤ x.t := by
  obtain ⟨c,hc,I,hi,he,hq,_⟩ := ha
  rw [← he] at hq
  exact (placement_info L p x a.path hr hg hc hi hq).2.1

private theorem ports_injective (u : x.V) (s t : List x.V)
    (hs : (u :: s).IsChain x.P.GS.Adj)
    (h : (u :: s).zipWith (D5.port x) s = (u :: t).zipWith (D5.port x) t) :
    s = t := by
  induction s generalizing u t with
  | nil => cases t <;> first | rfl | contradiction
  | cons v s ih =>
    cases t with
    | nil => contradiction
    | cons v' t =>
      obtain ⟨hv,hs⟩ := List.isChain_cons_cons.mp hs
      have he : D5.port x u v = D5.port x u v' := (List.cons.inj h).1
      have hv' : v = v' := (List.idxOf_inj (mem_toList.mpr
        ((x.P.GS.mem_neighborFinset u v).mpr hv))).mp he
      subst v'
      exact congrArg (v :: ·) (ih v t hs (List.cons.inj h).2)

private theorem recover_seg (w w' : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (hw' : (x.P.bareRun w').isSome)
    {i j i' j' : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t) (hi' : i' ≤ x.t) (hj' : j' ≤ x.t)
    (hv : D6.vertex x w i = D6.vertex x w' i')
    (he : D5.walk x (bbSeg (D6.vertex x w) i j) =
      D5.walk x (bbSeg (D6.vertex x w') i' j')) :
    bbSeg (D6.vertex x w) i j = bbSeg (D6.vertex x w') i' j' := by
  have ha := SCB25.bare_path_props x.P w hw
  have hb := SCB25.bare_path_props x.P w' hw'
  obtain ⟨⟨_,hs⟩,_,hh,_⟩ := SCShort.bbSeg_spec x.P.GS (v := D6.vertex x w)
    ⟨ha.2.1,ha.2.2.1⟩ hi hj
  obtain ⟨_,_,ht,_⟩ := SCShort.bbSeg_spec x.P.GS (v := D6.vertex x w')
    ⟨hb.2.1,hb.2.2.1⟩ hi' hj'
  have he' := (read_vector (s := []) (t := []) (a :=
    (bbSeg (D6.vertex x w) i j).zipWith (D5.port x) (bbSeg (D6.vertex x w) i j).tail)
    (b := (bbSeg (D6.vertex x w') i' j').zipWith (D5.port x) (bbSeg (D6.vertex x w') i' j').tail)
    (by rw [List.append_nil,List.append_nil]; exact he)).1
  rw [hv] at hh
  generalize bbSeg (D6.vertex x w) i j = s at hs hh he' ⊢
  generalize bbSeg (D6.vertex x w') i' j' = t at ht he' ⊢
  cases s with
  | nil => contradiction
  | cons u s =>
    cases t with
    | nil => contradiction
    | cons v t =>
      have : u = v := Option.some.inj (hh.trans ht.symm)
      subst v
      exact congrArg (u :: ·) (ports_injective x u s t hs he')

def reach (a : Request x) := 2 * (1 + a.inc.1.rho) + L.block.Bbuf + 2
def leftSteps (a : Request x) :=
  max (D5.extents a.recd.base a.inc.1).1 (reach L x a)
def rightSteps (a : Request x) :=
  max (D5.extents a.recd.base a.inc.1).2 (reach L x a)

def rewind (a : Request x) :=
  bbSeg (D6.vertex x a.path) a.inc.1.pos (a.inc.1.pos - leftSteps L x a)
def advanceSeg (a : Request x) :=
  bbSeg (D6.vertex x a.path) a.inc.1.pos (min x.t (a.inc.1.pos + rightSteps L x a))

structure Nearby (a b : Request x) : Prop where
  left : ∀ k ≤ leftSteps L x a, k ≤ a.inc.1.pos →
    k ≤ b.inc.1.pos ∧ D6.vertex x a.path (a.inc.1.pos - k) =
      D6.vertex x b.path (b.inc.1.pos - k)
  right : ∀ k ≤ rightSteps L x a, a.inc.1.pos + k ≤ x.t →
    b.inc.1.pos + k ≤ x.t ∧ D6.vertex x a.path (a.inc.1.pos + k) =
      D6.vertex x b.path (b.inc.1.pos + k)

private theorem backward (v : ℕ → x.V) (i r : ℕ) :
    bbSeg v i (i-r) = (List.range (min i r + 1)).map (fun k => v (i-k)) := by
  unfold bbSeg
  split
  · rw [show i-r-i = 0 by omega,show min i r = 0 by omega]
    rfl
  · rw [show i-(i-r) = min i r by omega]

private theorem forward (v : ℕ → x.V) (i r : ℕ) (hi : i ≤ x.t) :
    bbSeg v i (min x.t (i+r)) = (List.range (min (x.t-i) r + 1)).map (fun k => v (i+k)) := by
  unfold bbSeg
  rw [if_pos (by omega),show min x.t (i+r) - i = min (x.t-i) r by omega]

/-- The recorded window reaches one step past each extent (Revision 3), so
the recovered segments contain `rewind` and `advanceSeg` as prefixes. -/
theorem recover_walks {a b : Request x}
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (ha : a.inc.1.pos ≤ x.t) (hb : b.inc.1.pos ≤ x.t)
    (hs : SameWindow L x a b) :
    rewind L x a = rewind L x b ∧ advanceSeg L x a = advanceSeg L x b := by
  have he := hs.raw
  simp only [D5.window,List.cons_append,List.nil_append,List.cons.injEq] at he
  obtain ⟨hleft,hright⟩ := read_vector he.2.2
  have hL : bbSeg (D6.vertex x a.path) a.inc.1.pos
      (a.inc.1.pos - max ((D5.extents a.recd.base a.inc.1).1 + 1) (reach L x a)) =
      bbSeg (D6.vertex x b.path) b.inc.1.pos
      (b.inc.1.pos - max ((D5.extents b.recd.base b.inc.1).1 + 1) (reach L x b)) :=
    recover_seg x a.path b.path hw hv ha (by omega) hb (by omega) hs.vertex
      (congrArg D5.vector hleft)
  have hR : bbSeg (D6.vertex x a.path) a.inc.1.pos
      (min x.t (a.inc.1.pos + max ((D5.extents a.recd.base a.inc.1).2 + 1) (reach L x a))) =
      bbSeg (D6.vertex x b.path) b.inc.1.pos
      (min x.t (b.inc.1.pos + max ((D5.extents b.recd.base b.inc.1).2 + 1) (reach L x b))) :=
    recover_seg x a.path b.path hw hv ha (min_le_left ..) hb (min_le_left ..) hs.vertex hright
  have hi := hs.init
  have hl : (D5.extents a.recd.base a.inc.1).1 = (D5.extents b.recd.base b.inc.1).1 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj hi).2).2).2).2).1
  have hh : (D5.extents a.recd.base a.inc.1).2 = (D5.extents b.recd.base b.inc.1).2 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj hi).2).2).2).2).2).1
  have hr : reach L x a = reach L x b := by rw [reach,reach,SameWindow.rho L x hs]
  rw [backward,backward] at hL
  rw [forward x _ _ _ ha,forward x _ _ _ hb] at hR
  have hL' := congrArg List.length hL
  have hR' := congrArg List.length hR
  simp only [List.length_map,List.length_range,Nat.succ.injEq] at hL' hR'
  rw [← hL'] at hL
  rw [← hR'] at hR
  constructor
  · rw [rewind,rewind,backward,backward]
    have hm : min b.inc.1.pos (leftSteps L x b) = min a.inc.1.pos (leftSteps L x a) := by
      simp only [leftSteps]; omega
    rw [hm]
    apply List.map_inj_left.mpr
    intro k hk
    rw [List.mem_range] at hk
    exact List.map_inj_left.mp hL k (List.mem_range.mpr (by simp only [leftSteps] at hk; omega))
  · rw [advanceSeg,advanceSeg,forward x _ _ _ ha,forward x _ _ _ hb]
    have hm : min (x.t - b.inc.1.pos) (rightSteps L x b) =
        min (x.t - a.inc.1.pos) (rightSteps L x a) := by
      simp only [rightSteps]; omega
    rw [hm]
    apply List.map_inj_left.mpr
    intro k hk
    rw [List.mem_range] at hk
    exact List.map_inj_left.mp hR k (List.mem_range.mpr (by simp only [rightSteps] at hk; omega))

theorem nearby_of_walks {a b : Request x} (ha : a.inc.1.pos ≤ x.t) (hb : b.inc.1.pos ≤ x.t)
    (he : rewind L x a = rewind L x b ∧ advanceSeg L x a = advanceSeg L x b) :
    Nearby L x a b := by
  obtain ⟨hl,hr⟩ := he
  rw [rewind,rewind,backward,backward] at hl
  rw [advanceSeg,advanceSeg,forward x _ _ _ ha,forward x _ _ _ hb] at hr
  have hl' := congrArg List.length hl
  have hr' := congrArg List.length hr
  simp only [List.length_map,List.length_range,Nat.succ.injEq] at hl' hr'
  rw [hl'] at hl
  rw [hr'] at hr
  constructor
  · intro k hk ht
    exact ⟨by omega,List.map_inj_left.mp hl k (List.mem_range.mpr (by omega))⟩
  · intro k hk ht
    exact ⟨by omega,List.map_inj_left.mp hr k (List.mem_range.mpr (by omega))⟩

private theorem left_segment {a b : Request x} (h : Nearby L x a b)
    {r : ℕ} (hr : r ≤ reach L x a) (hi : r ≤ a.inc.1.pos) :
    r ≤ b.inc.1.pos ∧
      bbSeg (D6.vertex x a.path) a.inc.1.pos (a.inc.1.pos-r) =
      bbSeg (D6.vertex x b.path) b.inc.1.pos (b.inc.1.pos-r) := by
  have hs : r ≤ leftSteps L x a := hr.trans (le_max_right ..)
  have hb := (h.left _ hs hi).1
  refine ⟨hb,?_⟩
  rw [backward,backward,min_eq_right hi,min_eq_right hb,List.map_inj_left]
  intro k hk
  have hk' := Nat.le_of_lt_succ (List.mem_range.mp hk)
  exact (h.left k (hk'.trans hs) (hk'.trans hi)).2

private theorem right_segment {a b : Request x} (h : Nearby L x a b)
    {r : ℕ} (hr : r ≤ reach L x a) (hi : a.inc.1.pos+r ≤ x.t) :
    b.inc.1.pos + r ≤ x.t ∧
      bbSeg (D6.vertex x a.path) a.inc.1.pos (a.inc.1.pos+r) =
      bbSeg (D6.vertex x b.path) b.inc.1.pos (b.inc.1.pos+r) := by
  have hs : r ≤ rightSteps L x a := hr.trans (le_max_right ..)
  refine ⟨(h.right _ hs hi).1,?_⟩
  simp only [bbSeg,le_add_iff_nonneg_right,Nat.zero_le,↓reduceIte,Nat.add_sub_cancel_left,
    List.map_inj_left]
  intro k hk
  have hk' := Nat.le_of_lt_succ (List.mem_range.mp hk)
  exact (h.right k (hk'.trans hs) (by omega)).2

private theorem cancel_bound {V : Type} [DecidableEq V] (A K : List V) :
    (cancelJoinAux A K).2.length ≤ A.length + (K.length - 1) := by
  induction A generalizing K with
  | nil => cases K <;> simp [cancelJoinAux]
  | cons a as ih =>
    cases as with
    | nil => cases K <;> simp [cancelJoinAux]
    | cons b bs =>
      cases K with
      | nil => simp [cancelJoinAux]
      | cons k ks =>
        cases ks with
        | nil => simp [cancelJoinAux]
        | cons j js =>
          rw [cancelJoinAux]
          split
          · specialize ih (j :: js)
            simp only [List.length_cons] at ih ⊢
            omega
          · simp; omega

theorem geo_length (u v : x.V) (k : ℕ) (hk : x.P.GS.edist u v = (k : ℕ∞)) :
    (geodesic x u v).length - 1 ≤ k := by
  unfold geodesic
  cases h : (Walks.pl x.P.GS u v).toList.find? (fun A =>
    decide (((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v)) with
  | none => simp
  | some A =>
    have he : ((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v := by simpa using List.find?_some h
    rw [hk] at he
    exact (Nat.cast_injective (R := ℕ∞) he).le

theorem nonnatural_of_nearby (hδ : L.block.deltaZ1 ≤ 1)
    {a b : Request x} (h : Nearby L x a b)
    (hv : D6.vertex x a.path a.inc.1.pos = D6.vertex x b.path b.inc.1.pos)
    {A : List x.V} {v : x.V} (hA : A.length ≤ a.inc.1.rho + 3)
    (hB : nonnatural L x b.path b.inc.1.pos A v) :
    nonnatural L x a.path a.inc.1.pos A v := by
  obtain ⟨hne,hc,hnd,hh,hl,hi,hk,h₁,h₂⟩ := hB
  let u := A.getLast?.getD (D6.vertex x b.path b.inc.1.pos)
  let B := (cancelJoin A (geodesic x u v)).2
  have hn : B.length - 1 ≤ reach L x a := by
    obtain ⟨k,hd,hs⟩ := hk
    have hk' : k ≤ A.length - 1 := by
      exact_mod_cast hs.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ)
    have he := geo_length x u v k hd
    have ht : B.length ≤ A.length + ((geodesic x u v).length - 1) := by
      simpa only [B,cancelJoin,List.length_reverse] using cancel_bound A.reverse (geodesic x u v)
    unfold reach
    omega
  simp only [nonnatural,hv]
  refine ⟨hne,hc,hnd,hh,hl,?_,hk,?_,?_⟩
  · intro hs
    have hf := h.left 1 (le_trans (by unfold reach; omega : 1 ≤ reach L x a)
      (le_max_right ..)) hs
    rw [hf.2]
    exact hi hf.1
  · intro hs
    obtain ⟨h₀,he⟩ := left_segment L x h hn hs
    rw [he]
    exact h₁ h₀
  · intro hs
    obtain ⟨h₀,he⟩ := right_segment L x h hn hs
    rw [he]
    exact h₂ h₀

def SameTree (a b : Request x) :=
  (tree x a).u = (tree x b).u ∧ (tree x a).c = (tree x b).c

theorem local_witness (hδ : L.block.deltaZ1 ≤ 1) {a b : Request x}
    (h : Nearby L x a b)
    (hv : D6.vertex x a.path a.inc.1.pos = D6.vertex x b.path b.inc.1.pos)
    (hc : SameTree x a b) {z : Pos (d-1)} (hz : z ∈ allPos (T0D (tree x a))) (v : x.V)
    (hw : witness L x b z v) : witness L x a z v := by
  obtain ⟨A,he,hn⟩ := hw
  have hl := (SCShort.armOf_spec he).1
  have hlen : z.length ≤ 1 + a.inc.1.rho := by
    refine le_trans ?_ (tree_height x a)
    rcases mem_union.mp hz with hn|hl
    · exact (SCShort.length_lt_mx_of_mem_nodes hn).le
    · exact SCShort.length_le_mx_of_mem_leaves hl
  exact ⟨A,by rw [hc.1,hc.2]; exact he,nonnatural_of_nearby L x hδ h hv (by omega) hn⟩

theorem local_mass (hδ : L.block.deltaZ1 ≤ 1) {a b : Request x}
    (h : Nearby L x a b) (h' : Nearby L x b a)
    (hv : D6.vertex x a.path a.inc.1.pos = D6.vertex x b.path b.inc.1.pos)
    (hc : SameTree x a b) (he : exempt x a = exempt x b) (z : Pos (d-1)) (j : Label x) :
    massAt L x a z j = massAt L x b z j := by
  classical
  have ht : T0D (tree x a) = T0D (tree x b) := congrArg CompT11.layT hc.2
  unfold massAt
  rw [he,ht]
  split
  · rfl
  unfold z1W
  refine congrArg (_ * ·) (sum_congr rfl fun u hu => ?_)
  have hb := (mem_filter.mp hu).1
  have ha : u ∈ allPos (T0D (tree x a)) := by rw [ht]; exact hb
  have hw : witness L x a u j.1 ↔ witness L x b u j.1 :=
    ⟨local_witness L x hδ h' hv.symm ⟨hc.1.symm,hc.2.symm⟩ hb _,
      local_witness L x hδ h hv hc ha _⟩
  simp only [hw]

theorem same_slotRoot {a b : Request x}
    (h : Nearby L x a b) (h' : Nearby L x b a)
    (hv : D6.vertex x a.path a.inc.1.pos = D6.vertex x b.path b.inc.1.pos)
    (s : Fin d) :
    D4.slotRoot x a.path a.inc.1.pos s = D4.slotRoot x b.path b.inc.1.pos s := by
  have le1 (q : Request x) : 1 ≤ leftSteps L x q :=
    le_trans (by unfold reach; omega : 1 ≤ reach L x q) (le_max_right ..)
  have hi :
      (if a.inc.1.pos = 0 then none else some (D6.vertex x a.path (a.inc.1.pos-1))) =
      (if b.inc.1.pos = 0 then none else some (D6.vertex x b.path (b.inc.1.pos-1))) := by
    by_cases hz : 1 ≤ a.inc.1.pos
    · obtain ⟨ht,he⟩ := h.left 1 (le1 _) hz
      rw [if_neg (by omega),if_neg (by omega),he]
    · have ht : ¬1 ≤ b.inc.1.pos := fun ht => hz (h'.left 1 (le1 _) ht).1
      rw [if_pos (by omega),if_pos (by omega)]
  unfold D6.vertex at hv hi
  simp only [D4.slotRoot,hv,hi]

private theorem atFin_data {k n : ℕ} {i : Fin n} (h : D6.atFin n k = some i) :
    i.val = k := by
  unfold D6.atFin at h
  split at h
  · cases h; rfl
  · contradiction

theorem directional_index (a : Request x) (ha : D6.index x a.recd a.inc = some a.idx)
    (hn : a.inc.2.nm = none) :
    ∃ (i : Fin (x.t+1)) (k : Fin d), a.idx = .inr (i,k) ∧
      i.val = a.inc.1.pos ∧ k.val = a.inc.1.slot.getD d := by
  unfold D6.index at ha
  obtain ⟨k,hk,ha⟩ := Option.bind_eq_some_iff.mp ha
  rw [hn] at ha
  obtain ⟨i,hi,ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨s,hs,ha⟩ := Option.bind_eq_some_iff.mp ha
  exact ⟨i,s,(Option.some.inj ha).symm,atFin_data hi,by rw [hk]; exact atFin_data hs⟩

theorem directional_tree {a b : Request x} (h : Nearby L x a b) (h' : Nearby L x b a)
    (hs : SameWindow L x a b) (ha : D6.index x a.recd a.inc = some a.idx)
    (hb : D6.index x b.recd b.inc = some b.idx)
    (hna : a.inc.2.nm = none) (hnb : b.inc.2.nm = none) : SameTree x a b := by
  obtain ⟨i,k,hi,hp,hk⟩ := directional_index x a ha hna
  obtain ⟨j,l,hj,hq,hl⟩ := directional_index x b hb hnb
  have hkl : k = l := by
    apply Fin.ext
    rw [hk,hl]
    exact (List.cons.inj (List.cons.inj (List.cons.inj hs.init).2).2).1
  subst l
  have hv := hs.vertex
  have hu := same_slotRoot L x h h' hv k
  simp only [SameTree,tree,hi,hj,slot,D6.physical,Option.map_some,Option.getD_some,
    D6.cut,D6.weight,D6.tree,hp,hq,hu,hv,SameWindow.rho L x hs]
  exact ⟨trivial,trivial⟩

/-- At an ordinary read the two physical tree coordinates and the
exempt labels determine the remaining Z1 comparison. -/
def OrdinaryComparison : Prop :=
  ∀ a : Request x, Issued L p x a → x.P.live a.path →
    D6.index x a.recd a.inc = some a.idx → possible L x a → a.inc.2.nm.isSome →
    ∀ b : Request x, Issued L p x b → (x.P.bareRun b.path).isSome →
    D6.index x b.recd b.inc = some b.idx → b.inc.2.nm.isSome →
    SameWindow L x a b → Nearby L x a b → Nearby L x b a →
      SameTree x a b ∧ exempt x a = exempt x b

theorem named_iff {a b : Request x} (hs : SameWindow L x a b) :
    a.inc.2.nm.isSome = b.inc.2.nm.isSome := by
  have hn : roleField a.inc = roleField b.inc := (List.cons.inj hs.init).1
  have h (q : D4.Inc d) : q.2.nm.isSome = decide (roleField q ≠ 0) := by
    unfold roleField
    cases q.2.nm with
    | none => rfl
    | some n =>
      simp only [Option.map_some,Option.getD_some]
      obtain ⟨_,_,r,_⟩ := n; cases r <;> rfl
  rw [h,h,hn]

theorem mass_of_ordinary (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (ho : OrdinaryComparison L p x) : MassAgreement L p x := by
  intro a ha hw hi hp b hb hv hj hs z _ _ j _
  have ht := issued_pos L p x hr hg ha
  have ht' := issued_pos L p x hr hg hb
  obtain ⟨he,hf⟩ := recover_walks L x ((SC.KID.bare_path_simple x.P a.path).1 hw) hv ht ht' hs
  have h := nearby_of_walks L x ht ht' ⟨he,hf⟩
  have h' := nearby_of_walks L x ht' ht ⟨he.symm,hf.symm⟩
  have hn := named_iff L x hs
  by_cases hnm : a.inc.2.nm.isSome
  · obtain ⟨htree,hex⟩ := ho a ha hw hi hp hnm b hb hv hj (hn.symm.trans hnm) hs h h'
    exact local_mass L x hδ h h' hs.vertex htree hex z _
  · have hnm' : ¬ b.inc.2.nm.isSome := by rw [← hn]; exact hnm
    have htree := directional_tree L x h h' hs hi hj (by simpa using hnm) (by simpa using hnm')
    exact local_mass L x hδ h h' hs.vertex htree (by simp only [exempt,if_neg hnm,if_neg hnm']) z _

section Emission
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux D4
open private P5.in_product P5.terminal_local from CritFPTAS.CA1V2_P5
open private row_project arrows_keep frame_info group_terminal from CritFPTAS.CA1V2_P7_Address

private theorem named_position (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) :
    q.2.nm.isSome → I.recd.base.term.s ≤ q.1.pos ∧ q.1.pos ≤ I.recd.base.term.e ∧
      q.1.pos < x.t := by
  classical
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  have hinv := (P3.layer_valid p x L w (n := rounds L p x (permanents x.P w)) hr hg ha).1
  unfold split at hs
  split at hs
  · contradiction
  split at hs
  · simp at hs; simp [hs] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,_,hv'⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv')
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨a',ha',hF⟩ := P5.in_product hfs hF
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    change q ∈ D4.rows (project F.recd.base qs) at hq
    rw [row_project] at hq
    obtain ⟨r,hr',hqr⟩ := P5.in_product hqs hq
    obtain ⟨hpos,hnm,hrid⟩ := arrows_keep x v _ _ _ _ hqr
    have hgood := frame_info L p x v _ (by
      intro u hu
      rw [P5.terminal_local] at hu
      exact (hinv.pos u (mem_words (group_terminal _ _ _ _ _ hbs b hb u hu))).2) F hF r hr'
    rw [hnm,hpos]
    intro hn
    have hn' := hgood.2.2 hn
    obtain ⟨s,_,hf⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
    let m := restrictTo L.block.g p.R a b
    change (skeleton p.R m s).term.s ≤ r.1.pos ∧ r.1.pos ≤ (skeleton p.R m s).term.e ∧ _
    change (D4.terminal m).lo ≤ r.1.pos ∧ r.1.pos ≤ (D4.terminal m).hi ∧ _ at hn'
    simp only [skeleton]
    generalize D4.terminal m = z at hn' ⊢
    cases z <;> exact hn'
  · contradiction

def localName (i : ℕ) (q : Inc d) : Option (ℕ × ℕ × ℕ) :=
  q.2.nm.map fun n => (roleNo n.role,i-q.1.pos,q.1.pos-i)

private def triples (l : List (ℕ × ℕ × ℕ)) : List ℕ :=
  l.flatMap fun q => [q.1,q.2.1,q.2.2]

private theorem triples_inj : Function.Injective triples := by
  intro l
  induction l with
  | nil =>
    intro t h
    cases t <;> first | rfl | contradiction
  | cons u l ih =>
    intro t h
    cases t with
    | nil => contradiction
    | cons v t =>
      simp only [triples,List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at h
      exact congrArg₂ List.cons (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)) (ih h.2.2.2)

private theorem names_eq (a : Request x) (hn : a.inc.2.nm.isSome) :
    D5.own a.recd a.inc =
      triples ((D4.rows a.recd).filterMap (localName a.inc.1.pos)) := by
  rw [D5.own,if_pos hn]
  generalize D4.rows a.recd = l
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [triples] at ih ⊢
    cases he : q.2.nm <;> simp [localName,he,ih]

theorem issuer_bounds (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Request x} (ha : Issued L p x a) {q : Inc d}
    (hq : q ∈ D4.rows a.recd) (hn : q.2.nm.isSome) :
    a.recd.base.term.s ≤ q.1.pos ∧ q.1.pos ≤ a.recd.base.term.e ∧ q.1.pos < x.t := by
  obtain ⟨c,hc,I,hi,he,_⟩ := ha
  rw [← he] at hq ⊢
  exact named_position L p x hr hg _ hc hi hq hn

private theorem other_vertex (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a b : Request x} (ha : Issued L p x a) (hna : a.inc.2.nm.isSome)
    (h : Nearby L x a b) {q r : Inc d} (hq : q ∈ D4.rows a.recd)
    (hn : q.2.nm.isSome)
    (hl : a.inc.1.pos - q.1.pos = b.inc.1.pos - r.1.pos)
    (ht : q.1.pos - a.inc.1.pos = r.1.pos - b.inc.1.pos) :
    D6.vertex x a.path q.1.pos = D6.vertex x b.path r.1.pos := by
  obtain ⟨hc,_⟩ := named_read L x p ha hna
  obtain ⟨hf,he,ht'⟩ := issuer_bounds L p x hr hg ha hq hn
  by_cases hs : q.1.pos ≤ a.inc.1.pos
  · have hm : a.inc.1.pos - q.1.pos ≤ leftSteps L x a := by
      unfold leftSteps
      rw [D5.extents,if_neg hc]
      exact le_trans (Nat.sub_le_sub_left hf _) (le_max_left ..)
    have h₁ := (h.left _ hm (Nat.sub_le _ _)).2
    rw [show a.inc.1.pos - (a.inc.1.pos - q.1.pos) = q.1.pos by omega,
      show b.inc.1.pos - (a.inc.1.pos - q.1.pos) = r.1.pos by omega] at h₁
    exact h₁
  · have hm : q.1.pos - a.inc.1.pos ≤ rightSteps L x a := by
      unfold rightSteps
      rw [D5.extents,if_neg hc]
      exact le_trans (Nat.sub_le_sub_right he _) ((le_max_left ..).trans (le_max_left ..))
    have h₁ := (h.right _ hm (by omega)).2
    rw [show a.inc.1.pos + (q.1.pos - a.inc.1.pos) = q.1.pos by omega,
      show b.inc.1.pos + (q.1.pos - a.inc.1.pos) = r.1.pos by omega] at h₁
    exact h₁

private theorem role_inj : Function.Injective roleNo := by
  intro a b h
  cases a <;> cases b <;> simp_all [roleNo]

private theorem exempt_sub (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a b : Request x} (ha : Issued L p x a) (hna : a.inc.2.nm.isSome)
    (hnb : b.inc.2.nm.isSome) (h : Nearby L x a b)
    (ho : D5.own a.recd a.inc = D5.own b.recd b.inc) : exempt x a ⊆ exempt x b := by
  unfold exempt
  rw [if_pos hna,if_pos hnb]
  intro j hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  obtain ⟨q,hq,hu⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hu)
  obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [names_eq x a hna,names_eq x b hnb] at ho
  have hm : (roleNo n.role,a.inc.1.pos-q.1.pos,q.1.pos-a.inc.1.pos) ∈
      (D4.rows b.recd).filterMap (localName b.inc.1.pos) := by
    rw [← triples_inj ho]
    exact List.mem_filterMap.mpr ⟨q,hq,by simp [localName,hn]⟩
  obtain ⟨r,hr',he⟩ := List.mem_filterMap.mp hm
  obtain ⟨m,hm,ht⟩ := Option.map_eq_some_iff.mp he
  simp only [Prod.mk.injEq] at ht
  have hmn := role_inj ht.1
  have hv := other_vertex L p x hr hg ha hna h hq (by simp [hn]) (r := r)
    ht.2.1.symm ht.2.2.symm
  refine mem_image.mpr ⟨(r.1.pos,[if m.role = .oB then 1 else 0]),
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨r,hr',by simp [D5.emission,hm]⟩),?_⟩
  unfold D6.vertex at hv
  simp only [D5.emEnc,hmn,hv]

theorem same_exempt (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a b : Request x} (ha : Issued L p x a) (hb : Issued L p x b)
    (hna : a.inc.2.nm.isSome) (hnb : b.inc.2.nm.isSome)
    (h : Nearby L x a b) (h' : Nearby L x b a) (hs : SameWindow L x a b) :
    exempt x a = exempt x b :=
  Subset.antisymm (exempt_sub L p x hr hg ha hna hnb h hs.own)
    (exempt_sub L p x hr hg hb hnb hna h' hs.own.symm)

end Emission


/-- Only the physical cut of an ordinary read remains to be compared. -/
def OrdinaryTree : Prop :=
  ∀ a : Request x, Issued L p x a → x.P.live a.path →
    D6.index x a.recd a.inc = some a.idx → possible L x a → a.inc.2.nm.isSome →
    ∀ b : Request x, Issued L p x b → (x.P.bareRun b.path).isSome →
    D6.index x b.recd b.inc = some b.idx → b.inc.2.nm.isSome →
    SameWindow L x a b → Nearby L x a b → Nearby L x b a → SameTree x a b

theorem mass_of_tree (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hδ : L.block.deltaZ1 ≤ 1) (ho : OrdinaryTree L p x) : MassAgreement L p x := by
  apply mass_of_ordinary L p x hr hg hδ
  intro a ha hw hi hp hn b hb hv hj hn' hs h h'
  exact ⟨ho a ha hw hi hp hn b hb hv hj hn' hs h h',
    same_exempt L p x hr hg ha hb hn hn' h h' hs⟩

section Sides

private theorem success_trace (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (i : ℕ) (hi : i ≤ x.t) :
    trace x w i = some (D6.vertex x w i) := by
  obtain ⟨bs,hbs⟩ := Option.isSome_iff_exists.mp
    (SCStatic.Tr.bareRun_wpre_isSome x.P w hw i hi)
  change x.P.bareRun (SCB25.wordPref w i hi) = some bs at hbs
  simp only [trace,D6.vertex,SCB25.bareVtx,dif_pos hi,hbs,Option.map_some]

-- Prefix calculation as in the bare path lemmas used in P15.
private theorem success_slot (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (i : ℕ) (hi : i < x.t) :
    let l := AH.letterAt w ⟨i,hi⟩
    x.P.slots (D6.vertex x w i) (D6.previous x w i) (l.1 l.2) =
      some (D6.vertex x w (i+1)) := by
  obtain ⟨bs,hb⟩ := Option.isSome_iff_exists.mp
    (SCStatic.Tr.bareRun_wpre_isSome x.P w hw (i+1) hi)
  change x.P.bareRun (SCB25.wordPref w (i+1) hi) = some bs at hb
  have he := hb
  rw [SCB25.wordPref_succ, x.P.bareRun_ext] at he
  obtain ⟨bs₀,hb₀,hs⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v,hv,_,_,rfl⟩ := x.P.bdc_step hs
  have hpred : D6.previous x w i = bs₀.pred := by
    cases i with
    | zero =>
      rw [SCB25.wordPref_zero] at hb₀
      cases hb₀
      rfl
    | succ j =>
      rw [SCB25.wordPref_succ,x.P.bareRun_ext] at hb₀
      obtain ⟨bs₁,hb₁,hs₁⟩ := Option.bind_eq_some_iff.mp hb₀
      obtain ⟨_,_,_,_,rfl⟩ := x.P.bdc_step hs₁
      rw [D6.previous,if_neg (Nat.succ_ne_zero j)]
      change some (D6.vertex x w j) = some bs₁.cur
      rw [D6.vertex,SCB25.bareVtx,dif_pos (by omega),hb₁]
  rw [hpred]
  simp only [D6.vertex,SCB25.bareVtx,dif_pos hi.le,dif_pos (show i+1 ≤ x.t from hi),hb₀,hb]
  exact hv

structure Neighbors (u v : Word d x.t) (i j : ℕ) : Prop where
  prev : D6.previous x u i = D6.previous x v j
  here : D6.vertex x u i = D6.vertex x v j
  next : trace x u (i+1) = trace x v (j+1)

theorem Neighbors.same_root {u v : Word d x.t} {i j : ℕ}
    (h : Neighbors x u v i j) (s : Fin d) :
    D4.slotRoot x u i s = D4.slotRoot x v j s := by
  have hp := h.prev
  have hv := h.here
  unfold D6.previous D6.vertex at hp
  unfold D6.vertex at hv
  simp only [D4.slotRoot,hp,hv]

theorem Neighbors.same_sides {u v : Word d x.t} {i j : ℕ}
    (h : Neighbors x u v i j) (hu : (x.P.bareRun u).isSome) (hv : (x.P.bareRun v).isSome)
    (hi : i ≤ x.t) (hj : j ≤ x.t) : D6.sides x u i = D6.sides x v j := by
  have hd : D6.departure x u i = D6.departure x v j := by
    have hn := h.next
    by_cases hit : i < x.t
    · rw [success_trace x u hu _ hit] at hn
      have hjt : j < x.t := by
        by_contra h'
        simp [trace,show ¬ j+1 ≤ x.t by omega] at hn
      rw [success_trace x v hv _ hjt] at hn
      have hu' := success_slot x u hu i hit
      rw [h.here,h.prev,hn] at hu'
      rw [D6.departure,D6.departure,AH.slotChron,AH.slotChron,dif_pos hit,dif_pos hjt]
      exact congrArg some (x.P.slot_inj _ _ _ _ _ hu' (success_slot x v hv j hjt))
    · have hjt : ¬ j < x.t := by
        intro hjt
        rw [success_trace x v hv _ hjt] at hn
        simp [trace,show ¬ i+1 ≤ x.t by omega] at hn
      rw [D6.departure,D6.departure,AH.slotChron,AH.slotChron,dif_neg hit,dif_neg hjt]
  ext s
  simp only [D6.sides,mem_filter,D6.realSide,hd,h.prev,h.next,Neighbors.same_root x h s,
    success_trace x u hu i hi,success_trace x v hv j hj,h.here]

end Sides

end CritFPTAS.CA1V2J.P7
