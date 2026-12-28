import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P22K_A2_1_cx_Frames
import CritFPTAS.CA1V2_P7K_S1_1d
import CritFPTAS.CA1V2_P22K_A1_2_Local

/-!
# P22K. Transport of the pair filters

The first-edge condition holds at either end of a contact. A failed distance
test in the new word lies inside the row band of the new earlier endpoint.
Pulling it back gives the same order and distance in the original word.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
open ConcreteC P7K P7K.S1
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I J : Part d x.t} {r : D4.Inc d} {i j k n : ℕ} {A B : List ℕ}

namespace PairFilter
open private P25.altAgy.RowsZ4Bounds.legEdges_nodup_of_nodup
  P25.altAgy.RowsZ4Bounds.legEdges_length
  P25.altAgy.RowsZ4Bounds.legEdges_dropLast_subset
  P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount
  from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds

/-- At most the very last edge of an actual leg can be a repeat. -/
private theorem length_bound (hn : A.dropLast.Nodup) (ha : A ∈ r.1.legs)
    (he : r.1.traj = legsEdgeCount r.1) : A.length ≤ r.1.traj + 2 := by
  have hsub : (legEdges A.dropLast).toFinset ⊆ (legEdges A).toFinset := by
    intro e h
    rw [List.mem_toFinset] at h ⊢
    exact P25.altAgy.RowsZ4Bounds.legEdges_dropLast_subset A e h
  have h := (card_le_card hsub).trans
    (P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount ha)
  rw [List.toFinset_card_of_nodup (P25.altAgy.RowsZ4Bounds.legEdges_nodup_of_nodup hn),
    P25.altAgy.RowsZ4Bounds.legEdges_length, List.length_dropLast] at h
  omega

private def PathOf (r : RowD) (A : List ℕ) : Prop :=
  A.length ≤ 1 ∨ ∃ ℓ ∈ r.legs, ∃ k, A = ℓ.take k

private theorem path_main (r : RowD) : PathOf r (D4.mainLeg r) := by
  by_cases h : D4.mainLeg r = []
  · exact Or.inl (by simp [h])
  exact Or.inr ⟨_, P1b.mainLeg_mem h, (D4.mainLeg r).length, by simp⟩

private theorem path_test (r : RowD) : PathOf r (D4.testLeg r) := by
  rcases P1b.testLeg_cases r with ⟨a,_,e,h⟩ | ⟨_,e⟩
  · exact Or.inr ⟨a,h,a.length, by simp [e]⟩
  rw [e]
  exact path_main r

private theorem path_bounds (hv : x.P.live v) (hc : q.parts ∈ D8.placements L p x v)
    (hI : I ∈ q.parts) (hr : r ∈ D4.rows I.recd) (ht : r.1.pos ≤ x.t)
    (ha : PathOf r.1 A) :
    A.length ≤ r.1.traj + 2 ∧
    (A.length ≤ 1 ∨ A[1]? ≠ some (vEnc (D6.vertex x v (r.1.pos-1)))) := by
  rcases ha with h | ⟨a,hm,k,rfl⟩
  · exact ⟨by omega, Or.inl h⟩
  obtain ⟨fs,F,hF,r₀,hr₀,ha,hfs,_⟩ := A2.CX.frame_of hc hI hr
  have hs := S3w.arrows_same ha
  obtain ⟨_,hf⟩ := hfs F hF
  rcases Geo.frame_row_shape x v hf hr₀ with ⟨_,h₀,_⟩ | ⟨wd,name,s,h₀,_⟩
  · rw [hs.legs, h₀] at hm
    contradiction
  have hs' := Geo.LegShape.of_eq x v (Geo.atSlot_shape x v h₀).1 hs.legs hs.matIO hs.ch
  rw [← hs.pos] at hs'
  have hn : a.dropLast.Nodup := by
    obtain ⟨pin,l,hl,rfl⟩ := hs'.legs _ hm
    rw [← List.map_dropLast]
    exact (A2.CX.leg_of_arm hv ht hl).simple.map (fun u v h => by
      have := congrArg (vDec x.P) h
      simpa [vDec_vEnc] using this)
  have hw := (P7.valid_of_placement L p x v hc (List.ne_nil_of_mem hI)).1 I hI
  have he := hw.1.2.2.2.1 r.1 (List.of_mem_zip hr).1
  have hl := length_bound (r := r) hn hm he
  refine ⟨by rw [List.length_take]; omega, ?_⟩
  by_cases h : k ≤ 1
  · left; rw [List.length_take]; omega
  right
  rw [List.getElem?_take_of_lt (by omega)]
  exact Geo.leg_second_ne x v hs' hm

private structure LocalLeg (L : Plan d) (x : Instc d) (v w : Word d x.t)
    (σ : Equiv.Perm ℕ) (i : ℕ) (A : List ℕ) : Prop where
  le : σ i ≤ x.t
  second : A.length ≤ 1 ∨ A[1]? ≠ some (vEnc (D6.vertex x w (σ i-1)))
  run : D4.natural x w (σ i) A ≤ D4.natural x v i A
  clock : ∀ k, σ i ≤ σ k → σ k ≤ x.t →
    σ k < σ i + D4.natural x w (σ i) A + L.block.Dc + 2 → σ k + i = σ i + k

private theorem run_le {V : Type} [DecidableEq V] (a b : ℕ → V) (t i j : ℕ) (l : List V)
    (h : ∀ k < l.length, j + k ≤ t → i + k ≤ t ∧ a (i + k) = b (j + k)) :
    SC.Phi.Filter.natRun b t j l ≤ SC.Phi.Filter.natRun a t i l := by
  by_contra! hlt
  have hp := SC.Hrel.natRun_pos_le b t l j (by omega)
  have hl : SC.Phi.Filter.natRun a t i l + 1 < l.length := by
    rcases D1.natRun_le_length b t j l with hle | rfl
    · omega
    · simp [SC.Phi.Filter.natRun] at hlt
  obtain ⟨ht,he⟩ := h _ hl (by omega)
  apply SC.Hrel.natRun_max a t l i hl
  rw [Nat.add_assoc, ← he.symm]
  exact ⟨D1.natRun_get b t j l _ (by omega) (by omega), ht⟩

private theorem local_leg (P : Pass L p x v w q σ) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hr : r ∈ D4.rows I.recd) (ha : PathOf r.1 A) :
    LocalLeg L x v w σ r.1.pos A := by
  have ht := Dictionary.row_pos L p x v hR hg _ (Contour.record_data p x L v q P.record).1 _ hI _ hr
  have hr' := (List.of_mem_zip hr).1
  obtain ⟨hlen,hsecond⟩ := path_bounds (q := q) P.liveV (placement_of_records L p x P.record) hI hr ht ha
  let R := max (2 * D11.reach L I.recd r.1 + 3) (r.1.traj + L.block.Dc + 2)
  have hR' : r.1.traj + L.block.Dc + 2 ≤ R := le_max_right _ _
  have hu := rowBand_required (v := v) hI hr'
  have hband : (D11.band x.t r.1.pos R).image σ = D11.band x.t (σ r.1.pos) R :=
    P.band ht hu
  have lift (k : ℕ) (hk : σ r.1.pos ≤ k) (hk' : k ≤ x.t) (hl : k ≤ σ r.1.pos + R) :
      ∃ j, σ j = k ∧ j ≤ x.t ∧ σ j + r.1.pos = σ r.1.pos + j ∧
        D6.vertex x v j = D6.vertex x w k := by
    have hm : k ∈ D11.band x.t (σ r.1.pos) R := mem_Icc.mpr (by omega)
    rw [← hband] at hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have hh := P.rowBand hI hr' ht hj
    exact ⟨j,rfl,(mem_Icc.mp hj).2.trans (min_le_left _ _),hh.2.2,congrArg Prod.fst hh.2.1⟩
  refine ⟨P.le ht,?_,?_,?_⟩
  · have hraw := (P.rowBand hI hr' ht (i := r.1.pos) (mem_Icc.mpr (by omega))).2.1
    have he : D6.vertex x v (r.1.pos - 1) = D6.vertex x w (σ r.1.pos - 1) := by
      have he0 := Dictionary.left_edge x w v hraw
      by_cases h0 : r.1.pos = 0
      · rw [show r.1.pos - 1 = r.1.pos by omega, show σ r.1.pos - 1 = σ r.1.pos by omega]
        exact congrArg Prod.fst hraw
      have hp : D6.previous x v r.1.pos = D6.previous x w (σ r.1.pos) :=
        congrArg (fun z => z.2.1) hraw
      simpa [D6.previous,h0,mt he0.mpr h0] using hp
    rwa [← he]
  · apply run_le
    intro k hk hk'
    rw [List.length_map] at hk
    obtain ⟨j,hj,hjt,e,he⟩ := lift _ (by omega) hk' (by omega)
    have hjs : j = r.1.pos + k := by omega
    exact ⟨by omega, by rw [← hjs]; exact he⟩
  · intro k hlo ht' hhi
    have hrun : D4.natural x w (σ r.1.pos) A ≤ r.1.traj+1 := by
      unfold D4.natural
      rcases D1.natRun_le_length (SCB25.bareVtx x.P w) x.t (σ r.1.pos)
          (A.map (vDec x.P)) with hle | hnil
      · rw [List.length_map] at hle; omega
      · rw [hnil]; simp [SC.Phi.Filter.natRun]
    obtain ⟨j,hj,_,e,_⟩ := lift _ hlo ht' (by omega)
    rwa [σ.injective hj] at e

private theorem LocalLeg.shifted (ha : LocalLeg L x v w σ i A) (h : D4.shifted x v i A k) :
    D4.shifted x w (σ i) A (σ k) := by
  unfold D4.shifted at *
  by_contra! hh
  have hk : σ k ≤ x.t := by
    have hl : σ i + D4.natural x w (σ i) A ≤ x.t := by
      rcases Nat.eq_zero_or_pos (D4.natural x w (σ i) A) with h0|hp
      · rw [h0,Nat.add_zero]; exact ha.le
      exact SC.Hrel.natRun_pos_le _ _ _ _ hp
    omega
  have := ha.clock k hh.1 hk (by omega)
  have := ha.run
  omega

private theorem LocalLeg.unshifted (ha : LocalLeg L x v w σ i A) (hb : LocalLeg L x v w σ j B)
    (h : D4.unshifted L.block x v i j A B) : D4.unshifted L.block x w (σ i) (σ j) A B := by
  have hne : σ i ≠ σ j := σ.injective.ne (by unfold D4.unshifted at h; omega)
  unfold D4.unshifted D4.earlier at h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine Or.inl ⟨hlt,hb.second,?_⟩
    by_contra! hh
    have := ha.clock j hlt.le hb.le (by omega)
    have := ha.run
    omega
  · refine Or.inr ⟨hlt,ha.second,?_⟩
    by_contra! hh
    have := hb.clock i hlt.le ha.le (by omega)
    have := hb.run
    omega

private theorem aux_rows (σ : Equiv.Perm ℕ) (I : IRec2 d) :
    D4.rows (recd σ I) = (D4.rows I).map (inc σ) := by
  change (I.base.rows.map _).zip (I.rx.map _) = _
  rw [List.zip_map]
  rfl

/-- A face in the row portion retains its path, tags, and position in the list. -/
private def moveFace (d : ℕ) (σ : Equiv.Perm ℕ) {V : Type} (f : D4.Face V) : D4.Face V :=
  {f with base := σ f.base, carrier := f.carrier.map (rid d σ)}

private theorem move_rows (P : Pass L p x v w q σ) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hJ : J ∈ q.parts) :
    (D4.rows (recd σ J.recd)).flatMap (D4.rowFaces L x w) =
      ((D4.rows J.recd).flatMap (D4.rowFaces L x v)).map (moveFace d σ) := by
  rw [aux_rows, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro y hy
  have ht := Dictionary.row_pos L p x v hR hg _ (Contour.record_data p x L v q P.record).1 _ hJ _ hy
  have hraw := (P.rowBand hJ (List.of_mem_zip hy).1 ht (i := y.1.pos) (mem_Icc.mpr (by omega))).2.1
  have he : SCB25.bareVtx x.P v y.1.pos = SCB25.bareVtx x.P w (σ y.1.pos) := congrArg Prod.fst hraw
  change D4.rowFaces L x w (inc σ y) = (D4.rowFaces L x v y).map (moveFace d σ)
  unfold D4.rowFaces
  simp only [inc, row, rx, D4.tagOf, he]
  cases y.1.ch <;> simp [List.map_flatMap,List.map_map,Function.comp_def,Option.toList_map,moveFace]

private def extras (x : Instc d) (v : Word d x.t) (J : IRec2 d) : List (D4.Face x.V) :=
  let rcv := (firstOfWord J.rx J.base.tmark).map (·.rid)
  match J.base.tkind with
  | .O | .P => D4.stars x v rcv (J.base.term.s, J.base.term.e)
  | _ => []

private theorem extra_shift {J : IRec2 d} {f : D4.Face x.V} (hf : f ∈ extras x v J) :
    f.shifted = true := by
  unfold extras at hf
  dsimp only at hf
  split at hf <;> first | contradiction | obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf; rfl

private theorem extra_length (P : Pass L p x v w q σ) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hJ : J ∈ q.parts) :
    (extras x v J.recd).length ≤ (extras x w (recd σ J.recd)).length := by
  have hc := coverLocal_of_placement L p x v hR hg (placement_of_records L p x P.record) hJ
  have hl := hc.term
  have he : J.recd.base.term.e = J.recd.base.last := rfl
  have ht := hc.last
  have hlen : J.recd.base.term.e + 1 - J.recd.base.term.s ≤
      σ J.recd.base.term.e + 1 - σ J.recd.base.term.s := by
    by_cases h : J.recd.base.term.s ≤ J.recd.base.term.e
    · have hs := (P.window (by omega) hJ (i := J.recd.base.term.s) (by omega) (by omega)).2.2.1
      have hz := (P.window (by omega) hJ (i := J.recd.base.term.e) (by omega) (by omega)).2.2.1
      omega
    omega
  simp only [extras, recd, base, recTime]
  cases J.recd.base.tkind <;> simp [D4.stars, hlen]

private theorem move_terminal (P : Pass L p x v w q σ) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hJ : J ∈ q.parts) {f : D4.Face x.V} (hf : (D4.terminalFaces L x v J.recd)[n]? = some f) :
    ∃ g, (D4.terminalFaces L x w (recd σ J.recd))[n]? = some g ∧ g.shifted = f.shifted ∧
      (f.shifted = false → g.base = σ f.base ∧ g.path = f.path ∧ LocalLeg L x v w σ f.base f.path) := by
  let fs := (D4.rows J.recd).flatMap (D4.rowFaces L x v)
  change (fs ++ extras x v J.recd)[n]? = some f at hf
  change ∃ g, ((D4.rows (recd σ J.recd)).flatMap (D4.rowFaces L x w) ++
    extras x w (recd σ J.recd))[n]? = some g ∧ _
  rw [move_rows P hR hg hJ]
  by_cases hn : n < fs.length
  · rw [List.getElem?_append_left hn] at hf
    refine ⟨moveFace d σ f,?_,rfl,fun _ => ⟨rfl,rfl,?_⟩⟩
    · rw [List.getElem?_append_left (by rw [List.length_map]; exact hn),
        List.getElem?_map,hf]; rfl
    obtain ⟨y,hy,hf'⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hf : f ∈ fs)
    obtain ⟨hb,hpath⟩ := D1.rowFaces_path hf'
    rw [hb]
    exact local_leg P hR hg hJ hy hpath
  rw [List.getElem?_append_right (by omega)] at hf
  have hs := extra_shift (List.mem_of_getElem? hf)
  have hlt := List.getElem?_eq_some_iff.mp hf |>.choose
  have hlt' := hlt.trans_le (extra_length P hR hg hJ)
  refine ⟨_,?_,(extra_shift (List.getElem_mem hlt')).trans hs.symm,by simp [hs]⟩
  rw [List.getElem?_append_right (by rw [List.length_map]; exact le_of_not_gt hn),
    List.length_map, List.getElem?_eq_getElem hlt']

private theorem scalar (P : Pass L p x v w q σ) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hI : I ∈ q.parts) (hJ : J ∈ q.parts) (hr : r ∈ D4.rows I.recd)
    (h : D4.scalarTest L x v I.recd J.recd r) :
    D4.scalarTest L x w (recd σ I.recd) (recd σ J.recd) (inc σ r) := by
  have ha := local_leg P hR hg hI hr (path_main _)
  obtain ⟨k,n,hk,hs⟩ := h
  refine ⟨σ k,n,?_,?_⟩
  · change r.1.wit.map (paired σ) = _
    simp [hk,paired]
  have he : (inc σ r).2.out = outTime σ r.2.out := rfl
  rw [he]
  cases ho : r.2.out <;> simp only [ho,outTime] at hs ⊢
  · obtain ⟨f,hf,h⟩ := hs
    obtain ⟨g,hg',he,hu⟩ := move_terminal P hR hg hJ hf
    refine ⟨g,hg',?_⟩
    rw [he]
    cases hb : f.shifted with
    | true =>
      rw [if_pos hb] at h
      exact ha.shifted h
    | false =>
      rw [if_neg (by simp [hb])] at h
      obtain ⟨hb',hp,hl⟩ := hu hb
      rw [if_neg (by decide),hb',hp]
      exact ⟨ha.unshifted hl h.1,h.2⟩
  · exact ha.shifted hs
  · exact ha.shifted hs

end PairFilter

open PairFilter in
theorem Pass.filter_pair (P : Pass L p x v w q σ)
    (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {I J : Part d x.t} (hI : I ∈ q.parts) (hJ : J ∈ q.parts)
    (hf : D4.filterPair L x v I.recd J.recd) :
    D4.filterPair L x w (recd σ I.recd) (recd σ J.recd) := by
  intro r' hr' ht
  rw [aux_rows] at hr'
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hr'
  change r.1.tgt.map σ = some (σ J.recd.base.tmark) at ht
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp ht
  have h := hf r hr (by rw [ha,σ.injective he])
  have hc : (inc σ r).1.ch = r.1.ch := rfl
  rw [hc]
  split_ifs at h ⊢
  · obtain ⟨y,hy,hry,hu⟩ := h
    refine ⟨inc σ y,by rw [aux_rows]; exact List.mem_map_of_mem hy,?_,?_⟩
    · change r.2.rcv.map (rid d σ) = some (rid d σ y.2.rid)
      rw [hry]; rfl
    exact (local_leg P hR hg hI hr (path_test _)).unshifted
      (local_leg P hR hg hJ hy (path_main _)) hu
  · exact scalar P hR hg hI hJ hr h

#print axioms Pass.filter_pair
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
