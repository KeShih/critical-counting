import CritFPTAS.CA1V2_P16K3_ArrowBlock
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Options

/-! A dart on a matrix edge u → v is the input of u and the output
of v. It occurs at most once as an output on each connected component.
Different components may still contain the same dart. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P7K P7K.S1 P16K2Skeptic.DartCX P22.K.A2.CX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d t : ℕ}

def MatrixEnd (u : CanonPart d t) (e : D4.Inc d) : Prop :=
  Terminal u.core.recd e ∧ e.1.ch = .mat

def outPort (x : Instc d) (e : D4.Inc d) := D4.undart x (e.1.matIO.getD (0,0)).1

def inPort (x : Instc d) (e : D4.Inc d) := D4.undart x (e.1.matIO.getD (0,0)).2

def matrixRows (c : List (Part d t)) :=
  (c.flatMap fun I => D4.rows I.recd).filter fun q => q.1.ch == .mat

theorem dart_tour {rs : List (D4.Inc d)} (hok : D4.cyclesOK rs)
    {e : D4.Inc d} (he : e ∈ rs) :
    ∃ ys : List (D4.Inc d), e ∈ ys ∧ (ys.map fun e => e.1.matIO.map Prod.fst).Nodup ∧
      ∀ f ∈ ys, ∀ g ∈ rs, f.2.rcv = some g.2.rid → g ∈ ys := by
  have tour_cover (rs : List (D4.Inc d)) (st : ℕ) {n j : ℕ} {ys : List (D4.Inc d)}
      (ht : D4.tour rs st n j = some ys) :
      (∃ e ∈ ys, e.2.rid = j) ∧ ∀ e ∈ ys, e ∈ rs ∧
        ∃ k, e.2.rcv = some k ∧ (k = st ∨ ∃ f ∈ ys, f.2.rid = k) := by
    induction n generalizing j ys with
    | zero => simp [D4.tour] at ht
    | succ n ih =>
      rw [tour_succ] at ht
      obtain ⟨e,he,ht⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨k,hk,ht⟩ := Option.bind_eq_some_iff.mp ht
      have hpred := List.find?_some he
      have her := eq_of_beq hpred
      have hem := List.mem_of_find?_eq_some he
      split at ht
      · rename_i hs
        cases ht
        exact ⟨⟨_,List.mem_singleton_self _,her⟩,fun f hf =>
          (List.mem_singleton.mp hf).symm ▸ ⟨hem,k,hk,.inl hs⟩⟩
      obtain ⟨zs,hz,heq⟩ := Option.bind_eq_some_iff.mp ht
      cases heq
      obtain ⟨⟨f,hf,hfk⟩,hrest⟩ := ih hz
      refine ⟨⟨_,List.mem_cons_self,her⟩,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨hem,k,hk,.inr ⟨f,List.mem_cons_of_mem _ hf,hfk⟩⟩
      obtain ⟨ha,b,hb,h⟩ := hrest a ha
      refine ⟨ha,b,hb,h.imp_right ?_⟩
      rintro ⟨f,hf,h⟩
      exact ⟨f,List.mem_cons_of_mem _ hf,h⟩
  let ys := Classical.choose (hok.2.2 e he)
  obtain ⟨ht,_,hn⟩ := Classical.choose_spec (hok.2.2 e he)
  obtain ⟨⟨y,hy,hye⟩,h⟩ := tour_cover _ _ ht
  have hy' := List.inj_on_of_nodup_map hok.1 (h y hy).1 he hye
  subst y
  refine ⟨ys,hy,hn,fun f hf g hg hfg => ?_⟩
  obtain ⟨k,hk,hk'⟩ := (h f hf).2
  have heq := Option.some.inj (hk.symm.trans hfg)
  rcases hk' with rfl|⟨r,hr,hrk⟩
  · rwa [← List.inj_on_of_nodup_map hok.1 he hg heq]
  rwa [← List.inj_on_of_nodup_map hok.1 (h r hr).1 hg (hrk.trans heq)]

section Ports
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {B : Finset (CanonPart d x.t)}
  {u v : CanonPart d x.t} {e f : D4.Inc d} {q : D8.Dart x}

theorem mem_outPort :
    q ∈ matDartsRow x v.core ↔ ∃ e, MatrixEnd v e ∧ outPort x e = q := by
  rw [matDartsRow, P7.Matrix.darts, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨r,hr,he⟩
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp hr
    split at he
    · rename_i h
      exact ⟨e,⟨⟨he',by rw [h]; decide⟩,h⟩,Option.some.inj he⟩
    contradiction
  · rintro ⟨e,he,rfl⟩
    exact ⟨_,List.mem_map_of_mem he.1.1,by simp [he.2,outPort]⟩

theorem mem_matrixRows (hv : v ∈ records L p c) (he : MatrixEnd v e) : e ∈ matrixRows c := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨I,hI,he.1.1⟩,by simp [he.2]⟩

theorem Context.cycles (hc : Context L p x w c) (hne : c ≠ []) :
    D4.cyclesOK (matrixRows c) := by
  obtain ⟨_,fs,_,_,hok,he⟩ := mem_decorate.mp (hc.decorate hne)
  rw [he, matrixRows, List.flatMap_map]
  exact hok

theorem Context.port_code (hc : Context L p x w c)
    (hv : v ∈ records L p c) (he : MatrixEnd v e) :
    outPort x e ≠ inPort x e ∧
    e.1.matIO = some (D4.dart (outPort x e),D4.dart (inPort x e)) := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨fs,F,hF,q₀,hq₀,ha,hfs,_⟩ := hc.frame_of hI he.1.1
  have hs := S3w.arrows_same ha
  obtain ⟨_,h⟩ := hfs F hF
  have hm : q₀.1.ch = .mat := hs.ch.symm.trans he.2
  rcases Geo.frame_row_shape x w h hq₀ with ⟨hstop,_⟩|⟨wd,name,s,h₀,_⟩
  · rw [hm] at hstop
    contradiction
  obtain ⟨ℓ,hℓ,t,ht,hq₀'⟩ := mem_atSlot h₀
  obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,rfl,_⟩ := mem_alternatives hv
  obtain ⟨_,hch,_,_,_,hmio,_⟩ := er_fields (er_of_mem_terms hu)
  rw [hq₀'] at hm
  simp only [D4.annotate,hch] at hm
  rcases List.mem_cons.mp hℓ with rfl|hℓ
  · contradiction
  obtain ⟨q,r,hn,heq⟩ := S6.G.CX.outputs_mat_props x hℓ hm
  simp only [outPort,inPort,hs.matIO,hq₀',D4.annotate,hmio,heq,
    Option.getD_some,D1.undart_dart]
  exact ⟨hn,trivial⟩

theorem Context.owner (hc : Context L p x w c) (ho : isOpt L p x c)
    (hu : u ∈ records L p c) (hv : v ∈ records L p c)
    (hu' : MatrixEnd u e) (hv' : MatrixEnd v e) : u = v := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact congrArg (canonPart L p) (hc.mark_inj hI hJ
    ((hc.terminal_shape ho hI hu'.1).1.symm.trans (hc.terminal_shape ho hJ hv'.1).1))

theorem Context.matrix_link (hc : Context L p x w c) (ho : isOpt L p x c)
    (hu : u ∈ records L p c) (hv : v ∈ records L p c)
    (hp : Parent u v) (hf : MatrixEnd u f) :
    u ≠ v ∧ ∃ e, MatrixEnd v e ∧ f.2.rcv = some e.2.rid ∧ inPort x f = outPort x e ∧
      D4.unshifted L.block x w f.1.pos e.1.pos (D4.testLeg f.1) (D4.mainLeg e.1) ∧
      outPort x e ∈ SC.Cover.incTags x.P.GS (lastSite x (D4.mainLeg e.1)) ∧
      inPort x f ∈ SC.Cover.incTags x.P.GS (lastSite x (D4.testLeg f.1)) := by
  have hm : channel u .mat := ⟨f,hf⟩
  obtain ⟨ht,hn⟩ : (node u).2 = {(node v).1} ∧ u ≠ v := by
    rcases hp with ⟨_,_,h⟩|⟨ht,⟨_,_,hn⟩|h|h⟩
    · cases hc.channel_unique ho hu hm h
    · exact ⟨ht,hn⟩
    all_goals cases hc.channel_unique ho hu hm h
  refine ⟨hn,?_⟩
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hmat := hf.2
  obtain ⟨K,hK,hfk,_,hk⟩ := hc.target hI hf.1.1 (by simp [D4.short,hmat])
  have hmem := (hc.target_iff ho hI hf.1 _).mpr hfk
  change I.recd.base.tgts = {J.recd.base.tmark} at ht
  rw [ht,mem_singleton] at hmem
  have hkj : K = J := hc.mark_inj hK hJ hmem
  subst K
  rw [if_pos hmat] at hk
  obtain ⟨e,he,hr,hu⟩ := hk
  obtain ⟨a,b,g,ha,hb⟩ := hc.matrix_ports hI hf.1.1 hmat hJ he hr
  obtain ⟨hech,htag,_⟩ := hc.row_ports hJ he g b hb
  refine ⟨e,⟨⟨he,by rw [hech]; decide⟩,hech⟩,hr,?_,hu,?_,?_⟩
  · simp [inPort,outPort,ha,hb]
  · simpa [outPort,hb] using htag
  · simp only [inPort,ha,Option.getD_some]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp htag).2.1,
      (hc.row_ports hI hf.1.1 a g ha).2.2⟩

theorem Context.end_unique (hc : Context L p x w c) (ho : isOpt L p x c)
    (hu : u ∈ records L p c) (he : MatrixEnd u e) (hf : MatrixEnd u f) : e = f := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  exact (hc.unique_terminal ho hI).unique he.1 hf.1

theorem Context.output_inj (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hl : Cluster.Linked adj B)
    (hu : u ∈ B) (hv : v ∈ B) (hf : MatrixEnd u f) (he : MatrixEnd v e)
    (hq : outPort x f = outPort x e) : u = v := by
  obtain ⟨π,hp,_⟩ := hc.component_shape ho hb hl
  have he' (a b : B) (h : adj a.val b.val) : π a = b ∨ π b = a :=
    Or.symm (h.imp (fun h' => hc.successor_of_target hb hp h')
      (fun h' => hc.successor_of_target hb hp h'))
  let a : B := ⟨u,hu⟩
  let b : B := ⟨v,hv⟩
  have hm : b ∈ periodicPts π := hc.matrix_periodic ho hb hp b ⟨e,he⟩
  obtain ⟨n,hn⟩ := orbit_meets hl π he' b hm a
  have hne : c ≠ [] := by
    obtain ⟨I,hI,_⟩ := List.mem_map.mp (List.mem_toFinset.mp (hb.1 hu))
    exact List.ne_nil_of_mem hI
  obtain ⟨ys,hy,nd,hs⟩ := dart_tour (hc.cycles hne) (mem_matrixRows (hb.1 hu) hf)
  have hits (k : ℕ) : ∃ y ∈ ys, MatrixEnd (π^[k] a).val y := by
    induction k with
    | zero => exact ⟨f,hy,hf⟩
    | succ k ih =>
      obtain ⟨y,hy',hm'⟩ := ih
      rw [iterate_succ_apply']
      obtain ⟨_,z,hz,hr,_⟩ := hc.matrix_link ho (hb.1 (π^[k] a).property)
        (hb.1 (π (π^[k] a)).property) (hp _) hm'
      exact ⟨z,hs y hy' z (mem_matrixRows (hb.1 (π (π^[k] a)).property) hz) hr,hz⟩
  obtain ⟨z,hz,hz'⟩ := hits n
  rw [hn] at hz'
  have hze := hc.end_unique ho (hb.1 hv) hz' he
  subst z
  have hfe : f = e := by
    refine List.inj_on_of_nodup_map nd hy hz ?_
    simp only [(hc.port_code (hb.1 hu) hf).2,(hc.port_code (hb.1 hv) he).2, hq,
      Option.map_some]
  subst f
  exact hc.owner ho (hb.1 hu) (hb.1 hv) hf he

def Carries (x : Instc d) (q : D8.Dart x) (u v : CanonPart d x.t) : Prop :=
  Parent u v ∧ ∃ f e, MatrixEnd u f ∧ MatrixEnd v e ∧
    f.2.rcv = some e.2.rid ∧ inPort x f = q ∧ outPort x e = q

theorem Context.transfer_exists (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B)
    (hv : v ∈ B) (hq : q ∈ matDartsRow x v.core) :
    ∃ u ∈ B, Carries x q u v := by
  obtain ⟨e,he,heq⟩ := mem_outPort.mp hq
  choose π hp using hc.parent_exists ho hb
  obtain ⟨a,⟨f,hf⟩,ha⟩ := hc.matrix_pre ho hb hp ⟨v,hv⟩ ⟨e,he⟩
  have hp' := hp a
  rw [ha] at hp'
  obtain ⟨_,r,hr,hfr,hq',_⟩ := hc.matrix_link ho (hb.1 a.property) (hb.1 hv) hp' hf
  have hre := hc.end_unique ho (hb.1 hv) hr he
  subst r
  exact ⟨a.val,a.property,hp',f,e,hf,he,hfr,hq'.trans heq,heq⟩

theorem Context.transfer_inj (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hl : Cluster.Linked adj B)
    {u' v' : CanonPart d x.t} (hu : u ∈ B) (hv : v ∈ B)
    (hu' : u' ∈ B) (hv' : v' ∈ B)
    (ht : Carries x q u v) (ht' : Carries x q u' v') : u = u' ∧ v = v' := by
  obtain ⟨_,f,e,hf,he,hr,_,hq⟩ := ht
  obtain ⟨_,f',e',hf',he',hr',_,hq'⟩ := ht'
  have hvv := hc.output_inj ho hb hl hv hv' he he' (hq.trans hq'.symm)
  subst v'
  have hee := hc.end_unique ho (hb.1 hv) he he'
  subst e'
  obtain ⟨I,hI,_⟩ := List.mem_map.mp (List.mem_toFinset.mp (hb.1 hu))
  have hnd := (hc.cycles (List.ne_nil_of_mem hI)).2.1
  have hff := List.inj_on_of_nodup_map hnd
    (mem_matrixRows (hb.1 hu) hf) (mem_matrixRows (hb.1 hu') hf') (hr.trans hr'.symm)
  subst f'
  exact ⟨hc.owner ho (hb.1 hu) (hb.1 hu') hf hf',rfl⟩

/-- The two marked records are distinct, so one of the two estimates
leaves at least half the total length available for decay. -/
theorem Context.pair_mass (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B)
    (hu : u ∈ B) (hv : v ∈ B) (ht : Carries x q u v)
    (m : CanonPart d x.t → ℕ) :
    u ≠ v ∧ m u + m v ≤ ∑ i ∈ B, m i := by
  obtain ⟨hp,f,_,hf,_⟩ := ht
  have hn := (hc.matrix_link ho (hb.1 hu) (hb.1 hv) hp hf).1
  refine ⟨hn,?_⟩
  have hs : ({u,v} : Finset (CanonPart d x.t)) ⊆ B :=
    insert_subset hu (singleton_subset_iff.mpr hv)
  simpa only [sum_insert (show u ∉ ({v} : Finset _) by simp [hn]),sum_singleton]
    using sum_le_sum_of_subset_of_nonneg (f := m) hs (fun _ _ _ => Nat.zero_le _)

theorem Context.locate (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hl : Cluster.Linked adj B)
    (hq : q ∈ B.biUnion fun v => matDartsRow x v.core) :
    ∃! z : CanonPart d x.t × CanonPart d x.t,
      z.1 ∈ B ∧ z.2 ∈ B ∧ Carries x q z.1 z.2 := by
  obtain ⟨v,hv,hq'⟩ := mem_biUnion.mp hq
  obtain ⟨u,hu,ht⟩ := hc.transfer_exists ho hb hv hq'
  refine ⟨(u,v),⟨hu,hv,ht⟩,?_⟩
  rintro ⟨u',v'⟩ ⟨hu',hv',ht'⟩
  obtain ⟨e,f⟩ := hc.transfer_inj ho hb hl hu' hv' hu hv ht' ht
  exact Prod.ext e f

/-- Expose the marked edge in a sum over blocks with multiplicity one. -/
theorem marked_sum {G : Finset (Finset (CanonPart d x.t))}
    (hG : ∀ B ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) B ∧ Cluster.Linked adj B)
    (q : D8.Dart x) (W : Finset (CanonPart d x.t) → ℝ) :
    (∑ B ∈ G.filter (fun B => q ∈ B.biUnion fun v => matDartsRow x v.core), W B) =
      ∑ B ∈ G, ∑ _z ∈ (B ×ˢ B).filter (fun z => Carries x q z.1 z.2), W B := by
  rw [sum_filter]
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨c,hc,ho,hb,hl⟩ := hG B hB
  split
  · rename_i hq
    obtain ⟨z,⟨hu,hv,ht⟩,he⟩ := hc.locate ho hb hl hq
    symm
    refine sum_eq_single_of_mem z (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,ht⟩) ?_
    intro y hy hne
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    exact (hne (he y ⟨(mem_product.mp hy).1,(mem_product.mp hy).2,hp⟩)).elim
  · rename_i hq
    symm
    refine sum_eq_zero fun z hz => ?_
    obtain ⟨hz,_,f,e,_,he,_,_,heq⟩ := mem_filter.mp hz
    exact (hq (mem_biUnion.mpr ⟨z.2,(mem_product.mp hz).2,
      mem_outPort.mpr ⟨e,he,heq⟩⟩)).elim

end Ports
end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
