import CritFPTAS.CA1V2_P16_alt_agy_OptPred
import CritFPTAS.CA1V2_P7K_S1_1c_Faces
import CritFPTAS.CA1V2_P7K_S1_1d
import CritFPTAS.SCHrelLib

/-!
# P16. Prefix locality of the pair filter for directional components

A source comparison with another position at most j has already failed
to extend its natural run by time j. The prefix therefore suffices even
when a leg itself stretches much farther. All positions and all landing
bases are bounded by the last mark, using the original decoration.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P7K P7K.S1 P16.altAgy
open AH.N.RD8S (slotL)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w w' : Word d x.t}
  {i j k n : ℕ} {I J : IRec2 d} {A B : List ℕ} {r : D4.Inc d}

namespace Pair

private theorem natural_le (hv : ∀ m ≤ j, bareVtx x.P w m = bareVtx x.P w' m)
    (hl : i + D4.natural x w i A < j) :
    D4.natural x w' i A ≤ D4.natural x w i A := by
  unfold D4.natural at *
  by_contra! hlt
  have hp := SC.Hrel.natRun_pos_le (bareVtx x.P w') x.t (A.map (ConcreteC.vDec x.P)) i
    (by omega)
  have hlen : SC.Phi.Filter.natRun (bareVtx x.P w) x.t i (A.map (ConcreteC.vDec x.P)) + 1 <
      (A.map (ConcreteC.vDec x.P)).length := by
    rcases D1.natRun_le_length (bareVtx x.P w') x.t i (A.map (ConcreteC.vDec x.P)) with h | h
    · omega
    · rw [h] at hlt; simp [SC.Phi.Filter.natRun] at hlt
  apply SC.Hrel.natRun_max _ _ _ _ hlen
  refine ⟨?_,by omega⟩
  rw [hv (i + SC.Phi.Filter.natRun (bareVtx x.P w) x.t i (A.map (ConcreteC.vDec x.P)) + 1)
      (by omega),Nat.add_assoc]
  exact D1.natRun_get (bareVtx x.P w') x.t i _ _ (by omega) (by omega)

private theorem shifted (hv : ∀ m ≤ j, bareVtx x.P w m = bareVtx x.P w' m)
    (hk : k ≤ j) (hs : D4.shifted x w i A k) : D4.shifted x w' i A k := by
  rcases hs with h|h
  · exact Or.inl h
  have := natural_le hv (h.trans_le hk)
  exact Or.inr (by omega)

private theorem earlier (hv : ∀ m ≤ j, bareVtx x.P w m = bareVtx x.P w' m)
    {K : PhiConst2} (hk : k ≤ j) (h : D4.earlier K x w i k A B) :
    D4.earlier K x w' i k A B := by
  obtain ⟨hb,ha⟩ := h
  have := natural_le (A := A) (i := i) hv (by omega)
  refine ⟨?_,by omega⟩
  rwa [← hv (k - 1) (by omega)]

private theorem unshifted (hv : ∀ m ≤ j, bareVtx x.P w m = bareVtx x.P w' m)
    {K : PhiConst2} (hi : i ≤ j) (hk : k ≤ j) (h : D4.unshifted K x w i k A B) :
    D4.unshifted K x w' i k A B := by
  rcases h with ⟨h,e⟩ | ⟨h,e⟩
  · exact Or.inl ⟨h,earlier hv hk e⟩
  · exact Or.inr ⟨h,earlier hv hi e⟩

private def Bounded (j : ℕ) (I : IRec2 d) : Prop :=
  I.base.tkind = .D ∧ ∀ q ∈ D4.rows I, q.1.pos ≤ j

private theorem terminal_faces (hv : ∀ m ≤ j, bareVtx x.P w m = bareVtx x.P w' m)
    (hb : Bounded j I) :
    D4.terminalFaces L x w I = D4.terminalFaces L x w' I := by
  unfold D4.terminalFaces
  rw [hb.1]
  dsimp only
  rw [List.append_nil,List.append_nil]
  apply List.flatMap_congr
  intro q hq
  unfold D4.rowFaces
  simp only [hv _ (hb.2 q hq)]

private theorem terminal_bound (hb : Bounded j I) {f : D4.Face x.V}
    (hf : f ∈ D4.terminalFaces L x w I) : f.star = false ∧ f.base ≤ j := by
  unfold D4.terminalFaces at hf
  rw [hb.1] at hf
  dsimp only at hf
  rw [List.append_nil] at hf
  obtain ⟨q,hq,hf⟩ := List.mem_flatMap.mp hf
  refine ⟨?_,(D1.rowFaces_path hf).1.trans_le (hb.2 _ hq)⟩
  unfold D4.rowFaces at hf
  dsimp only at hf
  split at hf
  · rcases List.mem_singleton.mp hf with rfl
    rfl
  · contradiction
  · rcases List.mem_append.mp hf with h|h
    · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
      rfl

private theorem scalar (hv : ∀ m ≤ j, bareVtx x.P w m = bareVtx x.P w' m)
    (hi : r.1.pos ≤ j) (hb : Bounded j J)
    (hwit : ∀ k n, r.1.wit = some (Nat.pair k n) → k ≤ j)
    (h : D4.scalarTest L x w I J r) : D4.scalarTest L x w' I J r := by
  obtain ⟨k,n,hk,hs⟩ := h
  refine ⟨k,n,hk,?_⟩
  have hk' := hwit k n hk
  cases ho : r.2.out <;> simp only [ho] at hs ⊢
  · obtain ⟨f,hf,ht⟩ := hs
    have hbase := (terminal_bound hb (List.mem_of_getElem? hf)).2
    refine ⟨f,by rw [← terminal_faces hv hb]; exact hf,?_⟩
    split_ifs at ht ⊢
    · exact shifted hv hk' ht
    exact ⟨unshifted hv hi hbase ht.1,ht.2⟩
  · exact shifted hv hk' hs
  · exact shifted hv hk' hs

private theorem filter_pair (hv : ∀ m ≤ j, bareVtx x.P w m = bareVtx x.P w' m)
    (hi : Bounded j I) (hb : Bounded j J)
    (hwit : ∀ r ∈ D4.rows I, ∀ k n, r.1.wit = some (Nat.pair k n) → k ≤ j)
    (hf : D4.filterPair L x w I J) : D4.filterPair L x w' I J := by
  intro r hr ht
  have h := hf r hr ht
  split_ifs at h ⊢
  · obtain ⟨y,hy,he,hu⟩ := h
    exact ⟨y,hy,he,unshifted hv (hi.2 r hr) (hb.2 y hy) hu⟩
  exact scalar hv (hi.2 r hr) hb (hwit r hr) h

private theorem frame_bounds {a : CA2.Replay d x.t} {F : D4.Frame d x.t}
    (hF : F ∈ D4.frames L p x w a) (hk : F.recd.base.tkind = .D)
    (ht : F.recd.base.tmark ≤ j)
    (hst : ∀ k ∈ F.recd.base.strPiv, k < F.recd.base.tmark) :
    Bounded j F.recd ∧ ∃ u, D4.terminal F.hist = .wd u := by
  obtain ⟨ha,s,_,front,hfront,back,hback,he⟩ := S3w.frame_shape hF
  have hkind : D4.kind (D4.terminal a) = .D := by rw [he] at hk; exact hk
  obtain ⟨u,hu⟩ : ∃ u, D4.terminal a = .wd u := by
    cases e : D4.terminal a with
    | ob => rw [e] at hkind; cases hkind
    | wd u => exact ⟨u,rfl⟩
  refine ⟨⟨hk,?_⟩,u,ha.symm ▸ hu⟩
  intro q hq
  rw [he,S3w.rows_project] at hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨k,hk',he'⟩ := S3w.forall₂_mem (S3w.front_facts hfront) h
    rw [he'.2.2.1]
    exact (hst k (by rw [he]; exact hk')).le.trans ht
  unfold D4.terminalRows at hback
  rw [hu] at hkind hback
  dsimp only at hback
  cases hs : u.st with
  | CD i =>
    rw [hs] at hback
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hback
    rcases List.mem_singleton.mp h with rfl
    rw [(S3w.atSlot_facts hr).2.2.1]
    have hmark : F.recd.base.tmark = i := by
      simp [he,D4.project,D4.skeleton,D4.mark,hu,hs,WSt.cdPiv]
    rwa [← hmark]
  | U1 _ | U2 _ _ | U3 _ _ | CO _ _ | CP _ =>
    simp [D4.kind,kindOf,hs] at hkind

private theorem decl_bound {F : D4.Frame d x.t} {D : D4.Declaration x.V} {f : D4.Face x.V}
    (hb : Bounded j F.recd) (ht : F.recd.base.tmark ≤ j)
    (htm : ∃ u, D4.terminal F.hist = .wd u)
    (hD : D ∈ D4.declarations L x w F.hist F.recd) (hf : f ∈ D.faces) :
    f.star = false ∧ f.base ≤ j := by
  rcases C1c.decl_cases hD with ⟨_,i,_,_,e⟩|⟨_,_,_,_,e,_⟩|⟨_,_,_,e⟩
  · rw [e] at hf
    have h := C1c.stretchFaces_mem hf
    exact ⟨h.1,h.2.2.1.trans ht⟩
  · obtain ⟨_,hu⟩ := htm
    rw [hu] at e; contradiction
  · rw [e] at hf
    exact terminal_bound hb hf

private theorem bounds {c : List (Part d x.t)}
    (hopt : isOpt L p x c) (hdec : c ∈ D4.decorate L p x w (c.map Part.hist))
    (hj : ∀ I ∈ c, I.recd.base.tmark ≤ j)
    (hst : ∀ I ∈ c, ∀ k ∈ I.recd.base.strPiv, k < I.recd.base.tmark) :
    ∀ I ∈ c, Bounded j I.recd ∧
      ∀ r ∈ D4.rows I.recd, ∀ k n, r.1.wit = some (Nat.pair k n) → k ≤ j := by
  obtain ⟨fs,ws,hfs,hws,_,he⟩ := mem_decorate.mp hdec
  have frames (F) (hF : F ∈ fs) : ∃ a, F ∈ D4.frames L p x w a := by
    obtain ⟨a,_,h⟩ := S3w.forall₂_mem hfs hF
    exact ⟨a,h⟩
  have all (F) (hF : F ∈ fs) : Bounded j F.recd ∧ F.recd.base.tmark ≤ j ∧
      ∃ u, D4.terminal F.hist = .wd u := by
    obtain ⟨G,hG,hwire⟩ := S3w.forall₂_mem_left hws hF
    obtain ⟨qs,_,rfl⟩ := S3w.wire_rows hwire
    have hI : D4.emit L x w (D4.matrix ws) {F with recd := D4.project F.recd.base qs} ∈ c := by
      rw [he]; exact List.mem_map_of_mem hG
    obtain ⟨a,hf⟩ := frames F hF
    have ht : F.recd.base.tmark ≤ j := hj _ hI
    have hh := frame_bounds hf (hopt _ hI).1 ht (hst _ hI)
    exact ⟨hh.1,ht,hh.2⟩
  intro I hI
  rw [he] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hw⟩ := S3w.forall₂_mem hws hG
  obtain ⟨qs,hqs,rfl⟩ := S3w.wire_rows hw
  have hb := (all F hF).1
  have hrows : D4.rows (D4.emit L x w (D4.matrix ws)
      {F with recd := D4.project F.recd.base qs}).recd = qs :=
    S3w.rows_project F.recd.base qs
  refine ⟨⟨hb.1,?_⟩,?_⟩
  · intro r hr
    rw [hrows] at hr
    obtain ⟨r₀,hr₀,ha⟩ := S3w.forall₂_mem hqs hr
    exact (S3w.arrows_same ha).pos.trans_le (hb.2 _ hr₀)
  intro r hr k n hk
  rw [hrows] at hr
  obtain ⟨r₀,hr₀,ha⟩ := S3w.forall₂_mem hqs hr
  obtain ⟨a,hf⟩ := frames F hF
  have hno := (S3w.frame_row hf hr₀).wit
  rcases S3w.arrows_cases ha with ⟨_,_,_,_,_,_,_,_,_,rfl⟩|
      ⟨_,u,D,f,n',_,hD,_,hfind,rfl⟩|⟨_,_,rfl⟩
  · change r₀.1.wit = _ at hk
    rw [hno] at hk; contradiction
  · obtain ⟨F',hF',hD'⟩ := List.mem_flatMap.mp hD
    obtain ⟨hb',ht,hm⟩ := all F' hF'
    obtain ⟨hs,hl⟩ := decl_bound hb' ht hm hD' (S3w.face_of_find hfind)
    change some (Nat.pair (D4.baseAt x w u f) n') = some (Nat.pair k n) at hk
    have he' := congrArg Nat.unpair (Option.some.inj hk)
    rw [Nat.unpair_pair,Nat.unpair_pair] at he'
    rw [← (Prod.mk.inj he').1]
    simpa [D4.baseAt,hs] using hl
  rw [hno] at hk; contradiction

end Pair

open Pair in
theorem valid_filter (L : Plan d) (p : Par) (x : Instc d) (w w' : Word d x.t)
    (c : List (Part d x.t)) (hopt : isOpt L p x c)
    (hdec : c ∈ D4.decorate L p x w (c.map Part.hist))
    (hval : SC.KID.ValidR2NoL3 L.block (D4.placed c) (D4.filterPair L x w) univ)
    (j : ℕ) (hj : ∀ I ∈ c, I.recd.base.tmark ≤ j)
    (hst : ∀ I ∈ c, ∀ k ∈ I.recd.base.strPiv, k < I.recd.base.tmark)
    (hsl : ∀ k : Fin x.t, k.val < j → slotL (letterAt w k) = slotL (letterAt w' k)) :
    SC.KID.ValidR2NoL3 L.block (D4.placed c) (D4.filterPair L x w') univ := by
  have hv : ∀ m ≤ j, bareVtx x.P w m = bareVtx x.P w' m := by
    intro m hm
    by_cases ht : m ≤ x.t
    · exact bareVtx_congr_of_slots x.P ht (fun k hk => hsl k (hk.trans_le hm)) m le_rfl
    simp [bareVtx,ht]
  have hb := bounds hopt hdec hj hst
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hval
  refine ⟨h1,h2,h3,h4,?_,h6,h7,h8,h9,h10,h11,h12⟩
  intro i hi k hk h
  exact filter_pair hv (hb _ (c.get_mem i)).1 (hb _ (c.get_mem k)).1
    (hb _ (c.get_mem i)).2 (h5 i hi k hk h)

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
