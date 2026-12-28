import CritFPTAS.CA1V2_P16K3_Arrow
import CritFPTAS.CA1V2_P16K3_ArrowRows
import CritFPTAS.CA1V2_P16K3_ArrowOrbit
import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Geometry

/-! Each closed arrow component has an actual successor function.  A missing
edge is completed by a fixed point at the forecast. This distinguishes
forecast roots from genuine scalar self-contacts on stretches. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d t m : ℕ}

def channel (u : CanonPart d t) (k : RowCh) : Prop :=
  ∃ q, Terminal u.core.recd q ∧ q.1.ch = k

def Parent (u v : CanonPart d t) : Prop :=
  ((node u).2 = ∅ ∧ v = u ∧ channel u .fore) ∨
  ((node u).2 = {(node v).1} ∧
    ((channel u .mat ∧ channel v .mat ∧ u ≠ v) ∨ channel u .phys ∨ channel u .aux))

section Block
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {B : Finset (CanonPart d x.t)}
  {u v : CanonPart d x.t}

theorem Context.channel_unique (hc : Context L p x w c) (ho : isOpt L p x c)
    (hu : u ∈ records L p c) {a b : RowCh} (ha : channel u a) (hb : channel u b) :
    a = b := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨q,hq,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  rw [(hc.unique_terminal ho hI).unique hq hy]

theorem Context.node_inj (hc : Context L p x w c) (hu : u ∈ records L p c)
    (hv : v ∈ records L p c) (he : (node u).1 = (node v).1) : u = v := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact congrArg (canonPart L p) (hc.mark_inj hI hJ he)

theorem Context.parent_exists (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (u : B) : ∃ v : B, Parent u.val v.val := by
  obtain ⟨u,hu⟩ := u
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hb.1 hu))
  obtain ⟨q,hq,-⟩ := hc.unique_terminal ho hI
  rcases hc.classify ho hI hq with ⟨h,-,-,ht⟩|⟨J,⟨hJ,-,ht,hc'⟩,-⟩
  · exact ⟨⟨_,hu⟩,.inl ⟨ht,rfl,q,hq,h⟩⟩
  have hmem : canonPart L p J ∈ records L p c :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hJ)
  have hJB := hb.2 _ hu _ hmem (.inr (show J.recd.base.tmark ∈ I.recd.base.tgts by simp [ht]))
  refine ⟨⟨_,hJB⟩,.inr ⟨ht,?_⟩⟩
  rcases hc' with ⟨hm,hn,y,hy,hy',_⟩|⟨hs,_⟩
  · exact .inl ⟨⟨q,hq,hm⟩,⟨y,hy,hy'⟩,fun e =>
      hn (hc.mark_inj hI hJ (congrArg (fun u => (node u).1) e))⟩
  · exact .inr (hs.imp (fun h => ⟨q,hq,h⟩) (fun h => ⟨q,hq,h⟩))

variable {π : B → B}
theorem Context.successor_of_target (hc : Context L p x w c)
    (hb : Cluster.Closed adj (records L p c) B) (hp : ∀ u : B, Parent u.val (π u).val)
    {a b : B} (ht : (node b.val).1 ∈ (node a.val).2) : π a = b := by
  rcases hp a with ⟨hn,_⟩|⟨he,_⟩
  · rw [hn] at ht; cases ht
  rw [he,mem_singleton] at ht
  exact Subtype.ext (hc.node_inj (hb.1 (π a).property) (hb.1 b.property) ht.symm)

theorem Context.matrix_step (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hp : ∀ u : B, Parent u.val (π u).val)
    (u : B) (hu : channel u.val .mat) : channel (π u).val .mat ∧ u ≠ π u := by
  rcases hp u with ⟨_,_,h⟩|⟨_,⟨_,hm,hn⟩|h|h⟩
  · cases hc.channel_unique ho (hb.1 u.property) hu h
  · exact ⟨hm,fun he => hn (congrArg Subtype.val he)⟩
  · cases hc.channel_unique ho (hb.1 u.property) hu h
  · cases hc.channel_unique ho (hb.1 u.property) hu h

theorem Context.matrix_pre (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hp : ∀ u : B, Parent u.val (π u).val)
    (u : B) (hu : channel u.val .mat) : ∃ v : B, channel v.val .mat ∧ π v = u := by
  obtain ⟨u,hu'⟩ := u
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hb.1 hu'))
  obtain ⟨e,he,hm⟩ := hu
  have he' : Terminal I.recd e := he
  have hd := hc.decorate (List.ne_nil_of_mem hI)
  obtain ⟨J,hJ,f,hf,hfm,hr⟩ := predecessor hd hI he'.1 hm
  have hf' : Terminal J.recd f := ⟨hf,by rw [hfm]; decide⟩
  obtain ⟨K,hK,ht,-,hu⟩ := hc.target hJ hf (by simp [D4.short,hfm])
  rw [if_pos hfm] at hu
  obtain ⟨y,hy,hry,_⟩ := hu
  have hye := hc.rid_unique hK hy hI he'.1 (Option.some.inj (hry.symm.trans hr))
  subst y
  have hki : K.recd.base.tmark = I.recd.base.tmark :=
    (hc.terminal_shape ho hK ⟨hy,he'.2⟩).1.symm.trans (hc.terminal_shape ho hI he').1
  rw [hki] at ht
  have hmem : canonPart L p J ∈ records L p c :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hJ)
  have ha := (hc.target_iff ho hJ hf' _).mpr ht
  have hJB := hb.2 _ hu' _ hmem (.inl ha)
  exact ⟨⟨_,hJB⟩,⟨f,hf',hfm⟩,hc.successor_of_target hb hp ha⟩

theorem Context.matrix_periodic (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hp : ∀ u : B, Parent u.val (π u).val)
    (u : B) (hu : channel u.val .mat) : u ∈ periodicPts π := by
  let M := {v : B // channel v.val .mat}
  let f : M → M := fun v => ⟨π v.val,(hc.matrix_step ho hb hp _ v.property).1⟩
  have hf : Surjective f := by
    intro y
    obtain ⟨z,hz,he⟩ := hc.matrix_pre ho hb hp _ y.property
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  have hi : Injective f := Finite.injective_iff_surjective.mpr hf
  let z : M := ⟨u,hu⟩
  have hs : Semiconj (fun v : M => v.val) f π := fun _ => rfl
  suffices hz : z ∈ periodicPts f from hs.mapsTo_periodicPts hz
  have hper (i j : ℕ) (h : i < j) (he : f^[i] z = f^[j] z) : z ∈ periodicPts f := by
    refine mk_mem_periodicPts (n := j-i) (by omega) ?_
    show f^[j-i] z = z
    apply hi.iterate i
    rw [← iterate_add_apply,Nat.add_sub_of_le h.le,he]
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] z)
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · exact hper i j h he
  · exact hper j i h he.symm

/-- A forecast gives the unique root. With no forecast, the cycle is
entirely scalar or consists exactly of the matrix records. -/
theorem Context.component_shape (hc : Context L p x w c) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hl : Cluster.Linked adj B) :
    ∃ π : B → B, (∀ u : B, Parent u.val (π u).val) ∧
      ((∃ r : B, channel r.val .fore ∧ π r = r ∧
        (∀ v : B, ∃ n, π^[n] v = r) ∧ (∀ v : B, v ∈ periodicPts π ↔ v = r) ∧
        (∀ v : B, v ≠ r → channel v.val .phys ∨ channel v.val .aux)) ∨
       ((∀ v : B, ¬ channel v.val .fore) ∧
        (∃ k, 0 < k ∧ ∃ cyc : Fin k ↪ B,
          (∀ i, π (cyc i) = cyc (finRotate k i)) ∧
          (∀ v, v ∈ periodicPts π ↔ ∃ i, cyc i = v) ∧
          (∀ v i, ∃ n, π^[n] v = cyc i)) ∧
        ((∀ v : B, channel v.val .phys ∨ channel v.val .aux) ∨
         (∀ v : B, v ∈ periodicPts π ↔ channel v.val .mat)))) := by
  choose π hp using hc.parent_exists ho hb
  have he (u v : B) (h : adj u.val v.val) : π u = v ∨ π v = u :=
    Or.symm (h.imp (fun h' => hc.successor_of_target hb hp h')
      (fun h' => hc.successor_of_target hb hp h'))
  have hfore (v : B) (hf : channel v.val .fore) : π v = v := by
    rcases hp v with ⟨_,he',_⟩|⟨_,⟨h,_⟩|h|h⟩
    · exact Subtype.ext he'
    all_goals cases hc.channel_unique ho (hb.1 v.property) hf h
  have hother (v : B) (hf : ¬ channel v.val .fore) (hm : ¬ channel v.val .mat) :
      channel v.val .phys ∨ channel v.val .aux := by
    rcases hp v with ⟨_,_,h⟩|⟨_,⟨h,_⟩|h⟩
    · exact (hf h).elim
    · exact (hm h).elim
    · exact h
  refine ⟨π,hp,?_⟩
  by_cases h : ∃ r : B, channel r.val .fore
  · obtain ⟨r,hr⟩ := h
    have hfix := hfore r hr
    have hper : r ∈ periodicPts π := mk_mem_periodicPts (n := 1) Nat.one_pos hfix
    have hu (v : B) : v ∈ periodicPts π ↔ v = r := by
      refine ⟨fun hv => ?_,fun e => e.symm ▸ hper⟩
      obtain ⟨n,hn⟩ := orbit_meets hl π he v hv r
      exact hn.symm.trans ((show IsFixedPt π r from hfix).isPeriodicPt n).eq
    refine .inl ⟨r,hr,hfix,orbit_meets hl π he r hper,hu,fun v hn => hother v ?_ ?_⟩
    · exact fun h' => hn ((hu v).mp (mk_mem_periodicPts (n := 1) Nat.one_pos (hfore v h')))
    · exact fun h' => hn ((hu v).mp (hc.matrix_periodic ho hb hp _ h'))
  · push Not at h
    refine .inr ⟨h,single_orbit hl π he,?_⟩
    by_cases hm : ∃ v : B, channel v.val .mat
    · obtain ⟨u,hu⟩ := hm
      refine .inr fun v => ⟨fun hv => ?_,hc.matrix_periodic ho hb hp _⟩
      obtain ⟨n,rfl⟩ := orbit_meets hl π he v hv u
      clear hv
      induction n with
      | zero => exact hu
      | succ n ih =>
        rw [iterate_succ_apply']
        exact (hc.matrix_step ho hb hp _ ih).1
    · exact .inl fun v => hother v (h v) (fun h' => hm ⟨v,h'⟩)

theorem channel_unique (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c)
    (hu : u ∈ records L p c) {a b : RowCh} (ha : channel u a) (hb : channel u b) :
    a = b :=
  (Context.of_placement hc).channel_unique ho hu ha hb

theorem node_inj (hc : c ∈ D8.placements L p x w) (hu : u ∈ records L p c)
    (hv : v ∈ records L p c) (he : (node u).1 = (node v).1) : u = v :=
  (Context.of_placement hc).node_inj hu hv he

theorem parent_exists (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (u : B) : ∃ v : B, Parent u.val v.val :=
  (Context.of_placement hc).parent_exists ho hb u

theorem successor_of_target (hc : c ∈ D8.placements L p x w)
    (hb : Cluster.Closed adj (records L p c) B) (hp : ∀ u : B, Parent u.val (π u).val)
    {a b : B} (ht : (node b.val).1 ∈ (node a.val).2) : π a = b :=
  (Context.of_placement hc).successor_of_target hb hp ht

theorem matrix_step (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hp : ∀ u : B, Parent u.val (π u).val)
    (u : B) (hu : channel u.val .mat) : channel (π u).val .mat ∧ u ≠ π u :=
  (Context.of_placement hc).matrix_step ho hb hp u hu

theorem matrix_pre (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hp : ∀ u : B, Parent u.val (π u).val)
    (u : B) (hu : channel u.val .mat) : ∃ v : B, channel v.val .mat ∧ π v = u :=
  (Context.of_placement hc).matrix_pre ho hb hp u hu

theorem matrix_periodic (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hp : ∀ u : B, Parent u.val (π u).val)
    (u : B) (hu : channel u.val .mat) : u ∈ periodicPts π :=
  (Context.of_placement hc).matrix_periodic ho hb hp u hu

theorem component_shape (hc : c ∈ D8.placements L p x w) (ho : isOpt L p x c)
    (hb : Cluster.Closed adj (records L p c) B) (hl : Cluster.Linked adj B) :
    ∃ π : B → B, (∀ u : B, Parent u.val (π u).val) ∧
      ((∃ r : B, channel r.val .fore ∧ π r = r ∧
        (∀ v : B, ∃ n, π^[n] v = r) ∧ (∀ v : B, v ∈ periodicPts π ↔ v = r) ∧
        (∀ v : B, v ≠ r → channel v.val .phys ∨ channel v.val .aux)) ∨
       ((∀ v : B, ¬ channel v.val .fore) ∧
        (∃ k, 0 < k ∧ ∃ cyc : Fin k ↪ B,
          (∀ i, π (cyc i) = cyc (finRotate k i)) ∧
          (∀ v, v ∈ periodicPts π ↔ ∃ i, cyc i = v) ∧
          (∀ v i, ∃ n, π^[n] v = cyc i)) ∧
        ((∀ v : B, channel v.val .phys ∨ channel v.val .aux) ∨
         (∀ v : B, v ∈ periodicPts π ↔ channel v.val .mat)))) :=
  (Context.of_placement hc).component_shape ho hb hl

end Block
end CritFPTAS.CA1V2J.P16.P16K3.Arrow
