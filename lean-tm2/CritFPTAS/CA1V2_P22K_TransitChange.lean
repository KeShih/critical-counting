import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P22K_TransitFirst
import CritFPTAS.CA1V2_P22K_FacRows_cx

/-! # P22. Z4 change claims under retiming (packets.md:94–100)

Recover each slot tree from the ordinary interval and its pins, or from
a directional slot. The candidate set reads only the issuer's band on
top of that tree. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words
open private P7.named_position P7.success_trace from CritFPTAS.CA1V2_P7_Window
open private RowsCx.candidates RowsCx.candidates_eq from CritFPTAS.CA1V2_P22K_FacRows_cx

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I J : Part d x.t} {r : D4.Inc d}

/-- The fields discarded here do not enter the tree or the witness. With
zero extents the walk lengths of P7 are exactly the reach of the Z4 test. -/
private def focusReq (a : D8.Request x) : D8.Request x :=
  let t := a.recd.base.term
  let u := {t with s := a.inc.1.pos, e := a.inc.1.pos}
  {a with
    recd := {a.recd with base := {a.recd.base with term := u}},
    inc := ({a.inc.1 with ch := .phys, alt := none}, a.inc.2)}

private theorem nearby_band (P : Pass L p x v w q σ) {a b : D8.Request x}
    (ha : a.path = v) (hb : b.path = w)
    (hi : a.inc.1.pos ≤ x.t) (hj : b.inc.1.pos ≤ x.t)
    (he : D6.vertex x v a.inc.1.pos = D6.vertex x w b.inc.1.pos)
    (hρ : a.inc.1.rho = b.inc.1.rho)
    (hu : D11.sites x v (D11.band x.t a.inc.1.pos (P7.reach L x a)) ⊆
      D11.required L p x v q.parts q.neg) :
    P7.Nearby L x (focusReq a) (focusReq b) ∧
    P7.Nearby L x (focusReq b) (focusReq a) := by
  have hl (c : D8.Request x) : P7.leftSteps L x (focusReq c) = P7.reach L x c := by
    simp [P7.leftSteps, D5.extents, focusReq, P7.reach]
  have hr (c : D8.Request x) : P7.rightSteps L x (focusReq c) = P7.reach L x c := by
    simp [P7.rightSteps, D5.extents, focusReq, P7.reach]
  have hbr : P7.reach L x b = P7.reach L x a := by simp [P7.reach, hρ]
  have l := Dictionary.before_len x w v P.liveW P.agree hi hj hu he
  have t := Dictionary.after_len x w v P.liveW P.liveV P.agree hi hj hu he
  have left (k : ℕ) (hk : k ≤ P7.reach L x a) :
      D6.vertex x v (a.inc.1.pos-k) = D6.vertex x w (b.inc.1.pos-k) :=
    congrArg Prod.fst (Dictionary.backward x w v P.liveW P.agree hi hj hu he k hk)
  have right (k : ℕ) (hk : k ≤ P7.reach L x a) (hv : a.inc.1.pos + k ≤ x.t)
      (hw : b.inc.1.pos + k ≤ x.t) :
      D6.vertex x v (a.inc.1.pos+k) = D6.vertex x w (b.inc.1.pos+k) := by
    have h := Dictionary.forward x w v P.liveW P.liveV P.agree hi hj hu he k hk
    rw [min_eq_right hv, min_eq_right hw] at h
    exact congrArg Prod.fst h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals intro k hk hn
  all_goals simp only [hl, hr, hbr] at hk
  all_goals simp only [focusReq, ha, hb] at hn ⊢
  · exact ⟨by omega, left k hk⟩
  · exact ⟨by omega, right k hk hn (by omega)⟩
  · exact ⟨by omega, (left k hk).symm⟩
  · exact ⟨by omega, (right k hk (by omega) hn).symm⟩

private theorem change_band (hI : I ∈ q.parts) (hrI : r ∈ D4.rows I.recd)
    (hz : r.1.term = .z4) (i : D6.Index d x.t) :
    D11.sites x v (D11.band x.t r.1.pos (P7.reach L x ⟨v,I.recd,r,i⟩)) ⊆
      D11.required L p x v q.parts q.neg := by
  have hR : P7.reach L x ⟨v,I.recd,r,i⟩ ≤ D11.reach L I.recd r.1 := by
    unfold D11.reach
    rw [hz]
    exact le_trans (by simp only [P7.reach]; omega) (le_max_left ..)
  intro z hz
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  refine rowBand_required hI (List.of_mem_zip hrI).1 (mem_image_of_mem _ ?_)
  simp only [D11.rowBand, D11.band, mem_Icc] at hn ⊢
  omega

private theorem ordinary_tree {a b : D8.Request x}
    (hi : D6.index x a.recd a.inc = some a.idx)
    (hj : D6.index x b.recd b.inc = some b.idx)
    (nh : a.inc.2.nm.isSome) (nh' : b.inc.2.nm.isSome)
    (ht : a.inc.1.pos < x.t) (ht' : b.inc.1.pos < x.t)
    (hρ : a.inc.1.rho = b.inc.1.rho)
    (hs : a.inc.1.slot = b.inc.1.slot) (hr : P7.roleField a.inc = P7.roleField b.inc)
    (h : P7.Aligned x a b) (hn : P7.Neighbors x a.path b.path a.inc.1.pos b.inc.1.pos) :
    P7.SameTree x a b := by
  apply P7.same_ordinary x hi hj nh nh' ht ht' hρ h.toPosition hn
  · have he := P7.Neighbors.same_sides x hn h.liveA h.liveB ht.le ht'.le
    simp only [P7.sideSlot, P7.pivot, hs, hr, he]
  · exact fun s _ => P7.Aligned.comparisons x h s

private theorem directional_tree {a b : D8.Request x}
    (hi : D6.index x a.recd a.inc = some a.idx)
    (hj : D6.index x b.recd b.inc = some b.idx)
    (nh : a.inc.2.nm = none) (nh' : b.inc.2.nm = none)
    (hρ : a.inc.1.rho = b.inc.1.rho) (hs : a.inc.1.slot = b.inc.1.slot)
    (hn : P7.Neighbors x a.path b.path a.inc.1.pos b.inc.1.pos) :
    P7.SameTree x a b := by
  obtain ⟨i,k,hi,hp,hk⟩ := P7.directional_index x a hi nh
  obtain ⟨j,l,hj,hq,hl⟩ := P7.directional_index x b hj nh'
  have hkl : k = l := by
    apply Fin.ext
    rw [hk, hl, hs]
  subst l
  have hu := P7.Neighbors.same_root x hn k
  simp only [P7.SameTree, D8.tree, hi, hj, D8.slot, D6.physical, Option.map_some,
    Option.getD_some, D6.cut, D6.weight, D6.tree, hp, hq, hu, hn.here, hρ]
  exact ⟨trivial,trivial⟩

private theorem reach_z4 (L : Plan d) (σ : Equiv.Perm ℕ) (A B : IRec2 d)
    (r : D4.Inc d) (hz : r.1.term = .z4) :
    D11.reach L B (inc σ r).1 = D11.reach L A r.1 := by
  simp [D11.reach, inc, row, hz, D4.lowRange, D4.short]
  rfl

variable (P : Pass L p x v w q σ)
include P

private theorem Pass.change_neighbors (hg : 2 ≤ L.block.g) (hI : I ∈ q.parts)
    {n : ℕ} (hl : I.recd.base.first - 1 ≤ n)
    (hu : n ≤ I.recd.base.last + L.block.g - 1) (ht : n ≤ x.t) :
    P7.Neighbors x v w n (σ n) := by
  have hg' : 1 ≤ L.block.g := by omega
  obtain ⟨_,he,hoff,_⟩ := P.window hg' hI (i := n) (by omega) (by omega)
  refine ⟨congrArg (fun y => y.2.1) he, congrArg Prod.fst he, ?_⟩
  have h := Dictionary.right_edge x w v he
  by_cases hn : n < x.t
  · have hv := (SC.KID.bare_path_simple x.P v).1 P.liveV
    have hw := (SC.KID.bare_path_simple x.P w).1 P.liveW
    rw [P7.success_trace x v hv _ hn, P7.success_trace x w hw _ (h.mp hn)]
    obtain ⟨_,hf,hshift,_⟩ := P.window hg' hI (i := n+1) (by omega) (by omega)
    rw [show σ (n+1) = σ n + 1 by omega] at hf
    exact congrArg some (congrArg Prod.fst hf)
  · simp [trace, show ¬ n+1 ≤ x.t by omega, show ¬ σ n+1 ≤ x.t by omega]

private theorem Pass.index_preserved (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hrI : r ∈ D4.rows I.recd) :
    (D6.index x I.recd r).isSome = (D6.index x (recd σ I.recd) (inc σ r)).isSome := by
  have hpl := placement_of_records L p x P.record
  have hp := (P7.placement_info L p x v hr hg hpl hI hrI).2.1
  have hp' := P.le hp
  cases hn : r.2.nm with
  | none =>
    cases hs : r.1.slot <;>
      simp [D6.index, D6.atFin, hn, hs, inc, row, rx, show r.1.pos < x.t+1 by omega,
        show σ r.1.pos < x.t+1 by omega]
    split_ifs <;> rfl
  | some name =>
    obtain ⟨h1,h2,h3⟩ := P7.named_position L p x hr hg v hpl hI hrI (by rw [hn]; rfl)
    have hc := coverLocal_of_placement L p x v hr hg hpl hI
    have hf := hc.term
    have ht : I.recd.base.term.e ≤ x.t := hc.last
    have hlast : I.recd.base.term.e = I.recd.base.last := rfl
    have hg' : 1 ≤ L.block.g := by omega
    obtain ⟨hs',_,es,_⟩ := P.window hg' hI (i := I.recd.base.term.s) (by omega) (by omega)
    have ep := (P.window hg' hI (i := r.1.pos) (by omega) (by omega)).2.2.1
    have ee := (P.window hg' hI (i := I.recd.base.term.e) (by omega) (by omega)).2.2.1
    have hd : σ r.1.pos - σ I.recd.base.term.s = r.1.pos - I.recd.base.term.s := by omega
    have he : (recTime σ I.recd.base.term).span = I.recd.base.term.span := by
      simp only [SC.Phi.Rec.span, recTime]
      omega
    unfold D6.index
    simp only [hn, inc, row, rx, recd, base, Option.map_some, he]
    cases r.1.slot <;>
      simp [D6.atFin, show I.recd.base.term.s < x.t+1 by omega,
        show σ I.recd.base.term.s < x.t+1 by omega, recTime, SC.Phi.Rec.span,
        hd, show I.recd.base.term.e + 1 - I.recd.base.term.s < x.t + 2 by omega,
        show r.1.pos ≤ x.t + 2 + I.recd.base.term.s by omega]
    split_ifs <;> rfl

private theorem Pass.aligned_change (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hrI : r ∈ D4.rows I.recd)
    {i j : D6.Index d x.t} (hi : D6.index x I.recd r = some i)
    (hj : D6.index x (recd σ I.recd) (inc σ r) = some j)
    (hn : r.2.nm.isSome) :
    P7.Aligned x ⟨v,I.recd,r,i⟩ ⟨w,recd σ I.recd,inc σ r,j⟩ := by
  have hpl := placement_of_records L p x P.record
  obtain ⟨h1,h2,h3⟩ := P7.named_position L p x hr hg v hpl hI hrI hn
  have hc := coverLocal_of_placement L p x v hr hg hpl hI
  have hf := hc.term
  have ht : I.recd.base.term.e ≤ x.t := hc.last
  have hlast : I.recd.base.term.e = I.recd.base.last := rfl
  have hg' : 1 ≤ L.block.g := by omega
  obtain ⟨_,_,es,_⟩ := P.window hg' hI (i := I.recd.base.term.s) (by omega) (by omega)
  have ep := (P.window hg' hI (i := r.1.pos) (by omega) (by omega)).2.2.1
  obtain ⟨het,_,ee,_⟩ := P.window hg' hI (i := I.recd.base.term.e) (by omega) (by omega)
  have hn' : (inc σ r).2.nm.isSome := by simp only [inc, rx, Option.isSome_map, hn]
  have hle : σ I.recd.base.term.s ≤ σ I.recd.base.term.e := by omega
  refine ⟨?_, (SC.KID.bare_path_simple x.P v).1 P.liveV, (SC.KID.bare_path_simple x.P w).1 P.liveW,
    P7.fits x _ hi hn (h1.trans h2), P7.fits x _ hj hn' hle, ?_⟩
  · refine ⟨h1,h2,ht,?_,?_,het,?_,?_,?_⟩
    all_goals simp only [P7.lo, P7.pivot, P7.lastPos, recd, base, inc, recTime, row]
    all_goals try omega
    intro n hn
    obtain ⟨_,e,hshift,_⟩ := P.window hg' hI (i := I.recd.base.term.s+n) (by omega) (by omega)
    rw [show σ (I.recd.base.term.s+n) = σ I.recd.base.term.s+n by omega] at e
    exact congrArg Prod.fst e
  · exact ⟨(P.change_neighbors hg hI (n := I.recd.base.term.s)
      (by omega) (by omega) (by omega)).prev,
      (P.change_neighbors hg hI (n := I.recd.base.term.e) (by omega) (by omega) ht).next⟩

private theorem Pass.change_tree (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hrI : r ∈ D4.rows I.recd)
    {i j : D6.Index d x.t} (hi : D6.index x I.recd r = some i)
    (hj : D6.index x (recd σ I.recd) (inc σ r) = some j) :
    P7.SameTree x ⟨v,I.recd,r,i⟩ ⟨w,recd σ I.recd,inc σ r,j⟩ := by
  have hpl := placement_of_records L p x P.record
  have hp := (P7.placement_info L p x v hr hg hpl hI hrI).2.1
  have hloc := (coverLocal_of_placement L p x v hr hg hpl hI).rows r hrI
  have hn := P.change_neighbors hg hI hloc.1 hloc.2 hp
  by_cases ha : r.2.nm.isSome
  · have hb : (inc σ r).2.nm.isSome := by simp only [inc, rx, Option.isSome_map, ha]
    have ht := (P7.named_position L p x hr hg v hpl hI hrI ha).2.2
    have he := (P.rowBand hI (List.of_mem_zip hrI).1 hp (i := r.1.pos)
      (mem_Icc.mpr (by omega))).2.1
    have hc : P7.roleField r = P7.roleField (inc σ r) := by
      simp only [P7.roleField, inc, rx, Option.map_map]; rfl
    exact ordinary_tree hi hj ha hb ht ((Dictionary.right_edge x w v he).mp ht)
      rfl rfl hc (P.aligned_change hr hg hI hrI hi hj ha) hn
  · have ha' : r.2.nm = none := by simpa using ha
    have hb : (inc σ r).2.nm = none := by simp [inc, rx, ha']
    exact directional_tree hi hj ha' hb rfl rfl hn

theorem Pass.change_transport (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hδ : L.block.deltaZ1 ≤ 1) (hI : I ∈ q.parts) (hIJ : Rel σ I J)
    (r : D4.Inc d) (hrI : r ∈ D4.rows I.recd) :
    (D11.changeClaims L x v I.recd r).map (retime σ) =
      D11.changeClaims L x w J.recd (inc σ r) := by
  classical
  rw [hIJ.recEq]
  have hterm : (inc σ r).1.term = r.1.term := rfl
  by_cases hz : r.1.term = .z4
  · have he := P.index_preserved hr hg hI hrI
    unfold D11.changeClaims
    rw [hterm, if_pos hz, if_pos hz, reach_z4 L σ I.recd _ r hz]
    cases hi : D6.index x I.recd r <;> cases hj : D6.index x (recd σ I.recd) (inc σ r) <;>
      simp only [hi, hj, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        Bool.true_eq_false] at he
    · rfl
    rename_i i j
    let A : D8.Request x := ⟨v,I.recd,r,i⟩
    let B : D8.Request x := ⟨w,recd σ I.recd,inc σ r,j⟩
    let H := D11.reach L I.recd r.1
    have ht := (P7.placement_info L p x v hr hg (placement_of_records L p x P.record)
      hI hrI).2.1
    have hv : D6.vertex x v r.1.pos = D6.vertex x w (σ r.1.pos) :=
      congrArg Prod.fst (P.rowBand hI (List.of_mem_zip hrI).1 ht (i := r.1.pos)
        (mem_Icc.mpr (by omega))).2.1
    obtain ⟨hAB,hBA⟩ := nearby_band P (a := A) (b := B) rfl rfl ht (P.le ht) hv rfl
      (change_band hI hrI hz i)
    have heq : RowsCx.candidates L x A H = RowsCx.candidates L x B H :=
      RowsCx.candidates_eq L x hδ hAB hBA hv (P.change_tree hr hg hI hrI hi hj) H
    change [retime σ (D11.firstClaim x v r.1.pos H (RowsCx.candidates L x A H))] =
      [D11.firstClaim x w (σ r.1.pos) H (RowsCx.candidates L x B H)]
    rw [← heq, List.singleton_inj]
    apply P.first_transport hv
    refine List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨I,hI,List.mem_flatMap.mpr ⟨r,hrI,List.mem_append_right _ ?_⟩⟩)
    rw [D11.changeClaims, if_pos hz, hi]
    exact List.mem_singleton_self _
  · simp only [D11.changeClaims, hterm, if_neg hz, List.map_nil]

#print axioms Pass.change_transport
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
