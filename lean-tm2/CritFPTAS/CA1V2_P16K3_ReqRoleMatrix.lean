import CritFPTAS.CA1V2_P16K3_ReqRoleEdges

/-! A matrix incidence has exactly one incoming matrix edge. Extract
the last step of its actual D4 tour before erasing witnesses. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ}

theorem tour_last {rs : List (D4.Inc d)} {start fuel i : ℕ} {l : List (D4.Inc d)}
    (ht : D4.tour rs start fuel i = some l) :
    ∃ q ∈ rs, q.2.rcv = some start := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  induction fuel generalizing i l with
  | zero => simp [D4.tour] at ht
  | succ fuel ih =>
    rw [P7K.S1.tour_succ] at ht
    obtain ⟨q,hq,ht⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨j,hj,ht⟩ := Option.bind_eq_some_iff.mp ht
    split at ht
    · rename_i h
      exact ⟨q,List.mem_of_find?_eq_some hq,hj.trans (congrArg some h)⟩
    · obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp ht
      exact ih h

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)}

theorem matrix_cycles (hc : c ∈ D4.decorate L p x w hs) : D4.cyclesOK (ReqLayout.mRows c) := by
  obtain ⟨_,ws,_,_,h,rfl⟩ := P7K.S1.mem_decorate.mp hc
  unfold ReqLayout.mRows
  rw [List.flatMap_map]
  exact h

theorem matrix_member (hc : c ∈ D4.decorate L p x w hs)
    {a : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms)
    {q : D4.Inc d} (hq : a.row = some q) (hm : q.1.ch = .mat) :
    ∃ r ∈ ReqLayout.mRows c, q = clip r ∧ a.mark = r.2.wd := by
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨r,hr,rfl⟩ := row_of_atom hai hq
  have hm' : r.1.ch = .mat := hm
  exact ⟨r,List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨I,hi,List.mem_of_mem_drop hr⟩,by simp [hm']⟩,rfl,
    (mark_eq hai).trans (back_fields hc hi hr).2.symm⟩

theorem matrix_receive_placed (hc : c ∈ D4.decorate L p x w hs) (hv : D4.valid L x w c)
    {a : Atom d x.t} (ha : a ∈ (Arrow.records L p c).biUnion atoms)
    {q : D4.Inc d} (hq : a.row = some q) (hm : q.1.ch = .mat) :
    ∃! z, z ∈ (Arrow.records L p c).biUnion atoms ∧ sends z a ∧
      ∃ y, z.row = some y ∧ y.1.ch = .mat := by
  have hcy := matrix_cycles hc
  obtain ⟨r,hr,rfl,har⟩ := matrix_member hc ha hq hm
  obtain ⟨J,hj,hjr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hr).1
  obtain ⟨_,ht,_,_⟩ := hcy.2.2 r hr
  obtain ⟨s,hsm,hsr⟩ := tour_last ht
  obtain ⟨I,hi,his⟩ := List.mem_flatMap.mp (List.mem_filter.mp hsm).1
  have hch : s.1.ch = .mat := eq_of_beq (List.mem_filter.mp hsm).2
  have hb : s ∈ ReqLayout.back I := by
    rw [ReqScalar.row_split] at his
    refine (List.mem_append.mp his).resolve_left fun hf => ?_
    have e := (front_fields hc hi hf).1
    rw [hch] at e
    contradiction
  obtain ⟨z,hzi,hz⟩ := atom_of_row (u := canonPart L p I) (back_len hc hi) hb
  have hm' : r.1.ch = .mat := hm
  have htgt : s.1.tgt = some a.mark := by
    have hw := ((ReqLand.fields hc hj hjr).1 (by rw [hm']; decide)).2
    rw [har,hw]
    exact (ReqLand.rcv_target hv hi his hj hjr hsr).1
  have hmem : z ∈ (Arrow.records L p c).biUnion atoms :=
    mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hi),hzi⟩
  have he : sends z a := by
    refine ⟨_,hz,htgt,fun y hy => ?_⟩
    obtain rfl := Option.some.inj (hy.symm.trans hq)
    exact hsr
  refine ⟨z,⟨hmem,he,_,hz,hch⟩,?_⟩
  rintro v ⟨hv',⟨y,hy,_,hrc⟩,f,hf,hfch⟩
  obtain rfl := Option.some.inj (hy.symm.trans hf)
  obtain ⟨e,hem,rfl,hmark⟩ := matrix_member hc hv' hf hfch
  have he' : e.2.rcv = some r.2.rid := hrc (clip r) hq
  have hes := List.inj_on_of_nodup_map hcy.2.1 hem hsm (he'.trans hsr.symm)
  subst e
  apply rid_real hc hv hv' hmem
  · exact hmark.trans ((back_fields hc hi hb).2.trans (mark_eq hzi).symm)
  · unfold rid
    rw [hf,hz]

theorem matrix_recv (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {a : Atom d x.t} (ha : a ∈ encode γ) {q : D4.Inc d} (hq : a.row = some q)
    (hm : q.1.ch = .mat) :
    ∃! z, z ∈ encode γ ∧ sends z a ∧ ∃ y, z.row = some y ∧ y.1.ch = .mat := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha ⊢
  rw [← hj] at ha ⊢
  exact matrix_receive_placed (ReqLayout.decorated hd Q ε h p x w hx j)
    (Arrow.valid_of_records hpl j.2.1) ha hq hm

theorem matrix_recv_block (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {B : Finset (Atom d x.t)} (hb : Cluster.Closed adj (encode γ) B)
    {a : Atom d x.t} (ha : a ∈ B) {q : D4.Inc d} (hq : a.row = some q)
    (hm : q.1.ch = .mat) :
    ∃! z, z ∈ B ∧ sends z a ∧ ∃ y, z.row = some y ∧ y.1.ch = .mat := by
  obtain ⟨z,⟨hz,hs,hmz⟩,hu⟩ := matrix_recv hd Q ε h p x w η hx hw hγ (hb.1 ha) hq hm
  exact ⟨z,⟨hb.2 a ha z hz (.inr hs),hs,hmz⟩,fun y hy => hu y ⟨hb.1 hy.1,hy.2⟩⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
