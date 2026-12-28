import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_B2_Final
import CritFPTAS.CA1V2_P22K_A2_1_cx_Base
import CritFPTAS.CA1V2_P22_alt_kimi_B1Probes

/-!
# P22K. Availability of the remote witnesses

AV1 is a single request on the actual path, including the common positive test.
AV2 is the simultaneous length bound with separators, only for distinct cells.
The sufficient quantitative hypothesis is `Budget` on the descriptors of one skeleton.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

structure Atom (L : Plan d) (p : Par) (x : Instc d) where
  j : Des L p x
  a : Probe x.V
  mode : Mode
  i : ℕ

def Atom.allowed (w : Word d x.t) (n : ℕ) (b : Trial) (z : Atom L p x) : Prop :=
  z.mode ∈ D11.modes (trialKind b) ∧ z.a ∈ D11.probes L p x ∧
  D11.desc L p x z.a = some z.j ∧ z.i + z.a.width < n ∧
  D6.vertex x w z.i ∈ D11.sources x z.a (D6.vertex x w n) z.mode

def Atom.code (w : Word d x.t) (n : ℕ) (z : Atom L p x) : Option (Code d) :=
  D11.auxCode L p x ⟨n,D6.vertex x w n,none,none,[]⟩ z.mode z.a
    (D6.vertex x w z.i) (Remote.chain x w z.i z.a.width)

def AV1 (w : Word d x.t) (u : Trace.Base L p x) (D : Finset (Des L p x)) : Prop :=
  ∀ (k : Fin x.t) (b : Trial) (z : Atom L p x), z.j ∈ D →
    z.allowed w (D10.time k b) b →
      ∃ t, z.code w (D10.time k b) = some t ∧ t ≠ [] ∧ Fin.last (d+1) ∉ t ∧
        t.length ≤ cutL p.CQ x.n x.s ∧
        (D10.attempt L p x (D10.view x w k b t) (D10.observe L p x u.fixed)).isSome

def AV2 (w : Word d x.t) (D : Finset (Des L p x)) : Prop :=
  ∀ (k : Fin x.t) (b : Trial) (zs : List (Atom L p x)),
    (∀ z ∈ zs, z.j ∈ D ∧ z.allowed w (D10.time k b) b) →
    (zs.map Atom.j).Nodup →
    (List.intercalate [Fin.last (d+1)]
      (zs.map fun z => (z.code w (D10.time k b)).getD [])).length ≤ cutL p.CQ x.n x.s

def Budget (D : Finset (Des L p x)) : Prop :=
  (∑ j ∈ D, 112 * j.2.1.val) ≤ cutL p.CQ x.n x.s

variable {k : Fin x.t} {b : Trial} {n : ℕ} {z : Atom L p x} {D : Finset (Des L p x)}

theorem balls (h : z.allowed w n b) :
    D6.vertex x w n ∈ x.P.gsBall z.a.radius z.a.center ∧
    D6.vertex x w z.i ∈ x.P.gsBall z.a.radius z.a.center := by
  obtain ⟨_,ha,_,_,hs⟩ := h
  obtain ⟨v,r,c,_,_,hc,he,_⟩ := altKimi.probe_spec _ ha
  have hsub := altKimi.claim_bad_sub v r.parts r.neg c hc
  rw [he] at hsub
  have hm := x.P.mem_gsBall_self z.a.radius z.a.center
  have hh {u v : x.V} (m : Mode) (h : u ∈ D11.sources x z.a v m) :
      (v = z.a.center ∨ v ∈ z.a.bad) ∧ (u = z.a.center ∨ u ∈ z.a.bad) := by
    cases m <;> simp only [D11.sources] at h <;> split at h
    all_goals try exact (Finset.notMem_empty _ h).elim
    · exact ⟨Or.inl (by assumption),Or.inr h⟩
    · exact ⟨Or.inr (by assumption),Or.inr h⟩
    all_goals
      rename_i hh
      exact ⟨Or.inr hh.2,Or.inl (mem_singleton.mp h)⟩
  obtain ⟨h₁,h₂⟩ := hh _ hs
  exact ⟨h₁.elim (fun e => e.symm ▸ hm) (fun h => hsub h),
    h₂.elim (fun e => e.symm ▸ hm) (fun h => hsub h)⟩

theorem width_le (h : z.allowed w n b) :
    z.a.radius + 2 ≤ z.j.2.1.val ∧ (D11.spelling L p x z.a).length = z.j.2.1.val := by
  have he := h.2.2.1
  unfold D11.desc D11.label at he
  split at he
  · rw [← Option.some.inj he]
    exact ⟨by simp only [altKimi.spelling_length]; omega, rfl⟩
  · simp at he

theorem chain_walk (hw : x.P.live w) (i a : ℕ) (ha : i+a ≤ x.t) :
    ∃ (v : x.V) (q : x.P.GS.Walk (D6.vertex x w i) v),
      q.support = Remote.chain x w i a ∧ q.length = a := by
  induction a generalizing i with
  | zero => exact ⟨_,.nil,by simp [Remote.chain],rfl⟩
  | succ a ih =>
    obtain ⟨v,q,hq,hl⟩ := ih (i+1) (by omega)
    have hij : x.P.GS.Adj (D6.vertex x w i) (D6.vertex x w (i+1)) :=
      (SCB25.bare_path_props x.P w (x.P.sdl_bareLive_of_live w hw)).2.1 i (by omega)
    exact ⟨v,.cons hij q,by simp [Remote.chain_succ,hq],by simp [hl]⟩

theorem plan_walk {S : Finset x.V} {u v : x.V} (q : x.P.GS.Walk u v)
    (hs : S ⊆ q.support.toFinset) (hl : 2 * q.length ≤ cutL p.CQ x.n x.s) :
    ∃ s, D11.planWalk p x u S = some s ∧ s.length ≤ 2 * q.length := by
  have hc := q.isChain_adj_support
  rw [← q.cons_tail_support] at hc hs
  obtain ⟨s,ys,he,hn,hsub,hend,hdec⟩ := A2.CX.out_back (x := x) u q.support.tail hc
  rw [List.length_tail,q.length_support,Nat.add_sub_cancel] at he
  have hdecode : AH.decode x.P u s = u :: ys := by
    unfold AH.decode
    congr 1
    simpa [AH.decodeFrom] using hdec u []
  rw [← he]
  refine altKimi.planWalk_le u S s (he.le.trans hl) hn ?_ (by rwa [hdecode])
  intro z' hz
  rw [hdecode,List.mem_toFinset]
  exact List.cons_subset_cons _ hsub (List.mem_toFinset.mp (hs hz))



theorem syntax_of_code (hd : 2 ≤ d) {s : Code d} (hc : z.code w n = some s) :
    s ≠ [] ∧ Fin.last (d+1) ∉ s ∧ 2*z.a.radius + 1 ≤ s.length := by
  unfold Atom.code D11.auxCode at hc
  have hl := B1.entry_le_frame _ hc (List.mem_singleton_self _)
  simp only [D10.entryBits,D5.tally,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil,altKimi.spelling_length] at hl
  refine ⟨List.ne_nil_of_length_pos (by omega),?_,by omega⟩
  obtain ⟨walk,hw,_,rfl⟩ := Contour.frame_header p x _ hc
  have hn := (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hw)).2).1
  intro h
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ((List.mem_append.mp h).resolve_right hn)
  have he : Fin.last (d+1) ≠ D10.bitPort a := by
    intro e
    have : d+1 = a.toNat := congrArg Fin.val e
    cases a <;> simp at this
    omega
  simp only [D10.bounce] at ha
  split at ha
  · exact he (List.mem_singleton.mp ha)
  · have hm := congrArg Fin.val (List.mem_singleton.mp ((List.mem_cons.mp ha).resolve_left he))
    simp only [Fin.val_last] at hm
    exact (Nat.mod_lt _ (Nat.succ_pos d)).ne hm.symm

theorem code_bound_split (hw : x.P.live w) (hn : n ≤ x.t) (hz : z.allowed w n b)
    (hc : 112 * z.j.2.1.val ≤ cutL p.CQ x.n x.s) :
    ∃ s, z.code w n = some s ∧ s.length + 1 ≤ 8 * z.j.2.1.val + 104 * (z.a.radius + 2) := by
  obtain ⟨h₁,h₂⟩ := balls hz
  obtain ⟨q,hq⟩ := (x.P.mem_gsBall_iff _ _ _).mp ((x.P.mem_gsBall_comm _ _ _).mp h₁)
  obtain ⟨r,hr⟩ := (x.P.mem_gsBall_iff _ _ _).mp h₂
  obtain ⟨u,y,hy,hy'⟩ := chain_walk hw z.i z.a.width (hz.2.2.2.1.le.trans hn)
  obtain ⟨ha,hb⟩ := width_le hz
  let g : D11.Context x := ⟨n,D6.vertex x w n,none,none,[]⟩
  let A := Remote.chain x w z.i z.a.width
  let S := insert g.site A.toFinset ∪ ({D6.vertex x w z.i} : Finset x.V) ∪
    (([(z.a.center,D10.Kind.descriptor,D11.spelling L p x z.a)] : D11.Names x).map Prod.fst).toFinset
  let walk := (q.append r).append y
  have hlen : 2 * walk.length ≤ 8 * z.a.radius + 6 := by
    simp only [walk,SimpleGraph.Walk.length_append,hy',D11.Probe.width]
    omega
  have hs : S ⊆ walk.support.toFinset := by
    intro v hv
    simp only [S,g,A,List.mem_toFinset,List.map_singleton,List.mem_singleton,mem_union,
      mem_singleton,mem_insert] at hv
    rw [List.mem_toFinset,SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.mem_support_append_iff,hy]
    rcases hv with ((rfl | h) | rfl) | rfl
    · exact .inl (.inl q.start_mem_support)
    · exact .inr h
    · exact .inl (.inr r.end_mem_support)
    · exact .inl (.inl q.end_mem_support)
  obtain ⟨t,ht,ht'⟩ := plan_walk (p := p) walk hs (by omega)
  have hex : ∃ s, z.code w n = some s := by
    unfold Atom.code D11.auxCode D11.frame
    change D11.planWalk p x g.site S = some t at ht
    dsimp only
    exact Option.isSome_iff_exists.mp (by change (Option.bind (D11.planWalk p x g.site S) _).isSome = _
                                          rw [ht]; rfl)
  obtain ⟨s,hc'⟩ := hex
  refine ⟨s,hc',?_⟩
  obtain ⟨t',ht₁,ht₂⟩ := B1.auxCode_length_le_linear g z.mode z.a (D6.vertex x w z.i) A hc'
  change D11.planWalk p x g.site S = some t' at ht₁
  have : t = t' := Option.some.inj (ht.symm.trans ht₁)
  subst t'
  have : (D11.modeBits z.mode).length ≤ 1 := by cases z.mode <;> decide
  omega

theorem code_bound (hw : x.P.live w) (hn : n ≤ x.t) (hz : z.allowed w n b)
    (hc : 112 * z.j.2.1.val ≤ cutL p.CQ x.n x.s) :
    ∃ s, z.code w n = some s ∧ s.length + 1 ≤ 112 * z.j.2.1.val := by
  obtain ⟨s,hs,hl⟩ := code_bound_split hw hn hz hc
  obtain ⟨hu,_⟩ := width_le hz
  exact ⟨s,hs,by omega⟩

open private Dictionary.ball_iff from CritFPTAS.CA1V2_P22_Caps
open private Reports.asks_subset from CritFPTAS.CA1V2_P22_Reports

/-- All candidate paths containing the reported chain place its first
vertex at least the chain width before the current vertex. -/
theorem lag {v : Word d x.t} (hv : (x.P.bareRun v).isSome)
    (hn : n ≤ x.t) (i r : ℕ)
    (h : ∀ j ≤ r, D10.fact x w (i+j) ∈ D10.facts x v n) :
    ∃ l, l+r ≤ n ∧ D6.vertex x w i = D6.vertex x v l := by
  have hm (j) (hj : j ≤ r) : ∃ t ≤ n, D10.fact x w (i+j) = D10.fact x v t := by
    obtain ⟨t,ht,he⟩ := mem_image.mp (h j hj)
    exact ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),he.symm⟩
  obtain ⟨l,hl,he⟩ := hm 0 (Nat.zero_le r)
  have aux (j) (hj : j ≤ r) : l+j ≤ n ∧ D10.fact x w (i+j) = D10.fact x v (l+j) := by
    induction j with
    | zero => exact ⟨hl,he⟩
    | succ j ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      obtain ⟨t,ht,he'⟩ := hm _ hj
      have : t = l+j+1 := A2.CX.adjacent hv (h₁.trans hn) (ht.trans hn) h₂ he'
      subst t
      exact ⟨ht,he'⟩
  exact ⟨l,(aux r le_rfl).1,congrArg Prod.fst he⟩

theorem test (hw : x.P.live w) (hstep : 1 ≤ L.stepRadius)
    (hz : z.allowed w (D10.time k b) b) {s : Code d} (hc : z.code w (D10.time k b) = some s)
    (hs : s.length ≤ cutL p.CQ x.n x.s) (hd : 2 ≤ d) (a : D6.Draw x) :
    (D10.attempt L p x (D10.view x w k b s) a).isSome := by
  classical
  let n := D10.time k b
  let g := D10.view x w k b s
  let R := 2*z.a.radius + 1
  let u := D6.vertex x w n
  let y := D6.vertex x w z.i
  have hn := Reports.time_le x k b
  have hi : z.i + z.a.width < n := hz.2.2.2.1
  have ha : D10.asks x u s = insert u (Remote.chain x w z.i z.a.width).toFinset := by
    unfold Atom.code D11.auxCode at hc
    exact (Contour.frame_asks p x _ hd hc).trans (Finset.insert_idem _ _)
  have hu : u ∈ D10.required x g := by
    refine mem_image.mpr ⟨D10.fact x w n,mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self n)),?_⟩,rfl⟩
    change u ∈ D10.asks x u s
    rw [ha]; simp
  have hseen (j : ℕ) (hj : j ≤ z.a.width) : D10.fact x w (z.i+j) ∈ g.seen := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr (show z.i+j < n+1 by omega)),?_⟩
    change D6.vertex x w (z.i+j) ∈ D10.asks x u s
    rw [ha]
    exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_,List.mem_range'.mpr ⟨j,by omega,by simp⟩,rfl⟩))
  have hy : y ∈ D10.required x g := mem_image.mpr ⟨_,hseen 0 (by omega),rfl⟩
  have hsub : D10.required x g ⊆ D10.supports x g := by
    intro q hq
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hq
    exact List.mem_toFinset.mpr (Reports.asks_subset x u s _ (mem_filter.mp hf).2)
  obtain ⟨hne,hsep,hl⟩ := syntax_of_code hd hc
  have hp : R ≤ L.stepRadius * s.length := hl.trans (Nat.le_mul_of_pos_left _ hstep)
  have hlim : R ≤ D10.limit L p x := hp.trans (Nat.mul_le_mul_left _ hs)
  have hb : y ∈ x.P.gsBall R u := by
    obtain ⟨h₁,h₂⟩ := balls hz
    obtain ⟨q,hq⟩ := (x.P.mem_gsBall_iff _ _ _).mp ((x.P.mem_gsBall_comm _ _ _).mp h₁)
    obtain ⟨r,hr⟩ := (x.P.mem_gsBall_iff _ _ _).mp h₂
    exact (x.P.mem_gsBall_iff _ _ _).mpr ⟨q.append r,by rw [SimpleGraph.Walk.length_append]; unfold R; omega⟩
  let c : D10.Ticket x.V := ⟨D10.geometric (n,R),u,some y,.excess⟩
  have hall (v) (hv : D10.extendsView x g v) :
      D10.stamp x u s c ∈ D10.reports L p x g a v := by
    obtain ⟨l,hl',he⟩ := lag hv.1 hn z.i z.a.width fun j hj => hv.2.2 (hseen j hj)
    have hnear : ¬ D10.near n l R := by
      unfold D10.near R
      unfold Probe.width at hl'
      omega
    have ht : c ∈ D10.tickets L p x v a := by
      have e : D6.vertex x v n = u := hv.2.1
      change y = D6.vertex x v l at he
      have hm := (Dictionary.ball_iff x _ _ _).mp hb
      rw [he,← e] at hm
      have htest : Geo3.capTestP x.P.GS (D6.vertex x v) x.t n R :=
        .inr ⟨l,by omega,by unfold D10.near at hnear; omega,hm⟩
      refine A2.CX.geo_ticket (A2.CX.geo_mem hv.1 hn (by unfold R; omega) hlim htest) ?_
      unfold D10.geoTickets D10.attach
      refine List.mem_map.mpr ⟨(some y,D10.Reason.excess),?_,?_⟩
      · dsimp only
        rw [if_pos (show 1 ≤ R by unfold R; omega)]
        exact List.mem_append_right _ (List.mem_filterMap.mpr
          ⟨l,List.mem_range.mpr (by omega),by rw [if_pos ⟨hm,hnear⟩,he]⟩)
      · change (⟨D10.geometric (n,R),D6.vertex x v n,some y,.excess⟩ : D10.Ticket x.V) = c
        unfold c
        rw [e]
    have hpay : D10.payable L x g.site g.trial g.code (D10.required x g) c := by
      refine ⟨?_,hu,by simpa [c] using hy,hp⟩
      unfold D10.serves
      cases trialKind g.trial <;> simp [c,g,u,n,D10.view]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(D10.stamp x u s c,c.event),
      List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨ht,decide_eq_true hpay⟩,rfl⟩,rfl⟩)
  have hext := D10.extends_view x w (x.P.sdl_bareLive_of_live w hw) k b s
  have ht : D10.stamp x u s c ∈ D10.tests L p x g a := mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hext⟩,hall w hext⟩,
      fun v hv => hall v (mem_filter.mp hv).2⟩
  change (D10.attempt L p x g a).isSome = true
  unfold D10.attempt
  rw [if_pos ⟨hne,hsep,hu,hsub⟩,List.head?_eq_some_head (List.ne_nil_of_mem (mem_toList.mpr ht))]
  rfl


theorem one_le (hc : Budget D) (hj : z.j ∈ D) :
    112 * z.j.2.1.val ≤ cutL p.CQ x.n x.s :=
  (single_le_sum (f := fun j : Des L p x => 112 * j.2.1.val) (fun _ _ => Nat.zero_le _) hj).trans hc

theorem av1_of_budget (hd : 2 ≤ d) (hw : x.P.live w) (hstep : 1 ≤ L.stepRadius)
    (hc : Budget D) (u : Trace.Base L p x) : AV1 w u D := by
  intro k b z hj hz
  have h := one_le hc hj
  obtain ⟨s,hs,hl⟩ := code_bound hw (Reports.time_le x k b) hz h
  obtain ⟨hn,hsep,_⟩ := syntax_of_code hd hs
  exact ⟨s,hs,hn,hsep,by omega,test hw hstep hz hs (by omega) hd _⟩

theorem av2_of_budget (hw : x.P.live w) (hc : Budget D) : AV2 w D := by
  intro k b zs hz hn
  let f (j : Des L p x) := 112 * j.2.1.val
  let g (z : Atom L p x) := (z.code w (D10.time k b)).getD []
  have hsub : (zs.map Atom.j).toFinset ⊆ D := by
    intro j hj
    obtain ⟨z,hz',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact (hz z hz').1
  apply le_trans _ ((sum_le_sum_of_subset hsub (f := f)).trans hc)
  rw [List.sum_toFinset f hn]
  clear hn hsub
  change (List.intercalate _ (zs.map g)).length ≤ _
  induction zs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hj,ha⟩ := hz z List.mem_cons_self
    obtain ⟨s,hs,hl⟩ := code_bound hw (Reports.time_le x k b) ha (one_le hc hj)
    have he : g z = s := by simp [g,hs]
    have ht := ih fun y hy => hz y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons,he,List.map_cons,List.map_cons,List.sum_cons]
    by_cases h : zs = []
    · simp [h,f]; omega
    · rw [List.intercalate_cons_of_ne_nil (by simpa using h),List.length_append,
        List.length_append]
      simp only [List.length_singleton,f] at *
      omega

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
