import CritFPTAS.CA1V2_P16K3_WallCoding
import CritFPTAS.CA1V2_P16K3_WallLengths

/-! A local time bound for the free stretch and the sliced attachments. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 D4 P3 P7.Shuffle P16
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open private WallRun.recorded from CritFPTAS.CA1V2_P16K3_RunDecay
open private Frozen.hoursI Frozen.move_hours from CritFPTAS.CA1V2_P16K3_WallLengths
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d g t R : ℕ} {r q : Move d} {xs ys : List (Item d)} {s : Step}
    {b : Block d} {K : Set (SC.Phi.Rec d)}

private def freeL : Item d → ℕ
  | .wd v => v.l
  | .ob .. => 0

private theorem queued (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g xs)
    (hr : r ∈ moves g xs) :
    (r.work.map freeL).sum + ((addition r).map (·.l)).sum =
      (xs.map freeL).sum + (r.runs.map Run.len).sum := by
  have h := Frozen.move_hours hr
  have he : ∀ v : Item d, Frozen.hoursI v = freeL v + ((attOf v).map (·.l)).sum := by
    intro v
    cases v <;> simp [Frozen.hoursI,freeL,attOf]
  have hw := (focus_spec (Coordinates.move_focus (l := ⟨xs,fun _ _ => 0,[]⟩) hr).1).1
  change xs = _ at hw
  rw [hw,Move.work] at h ⊢
  unfold wrap at h ⊢
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,he,att_eq hd hg hi hr] at h ⊢
  split_ifs at h ⊢ <;>
    simp only [List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,he,attOf] at h ⊢ <;> omega

private theorem used (hd : 2 ≤ d) (hg : 2 ≤ g) (h : Link g b xs s r q) :
    (q.work.map freeL).sum + ((addition r).map (·.l)).sum =
      (xs.map freeL).sum + WallRun.hours s := by
  obtain ⟨ws,hi,hr⟩ := h.valid
  have he := matching_cost hd freeL (fun _ _ _ => rfl) hr h.loc h.cor
  have ht := queued hd hg hi hr
  have hh := WallRun.recorded h.loc
  have hm : q.runs = r.runs := by rw [Move.runs,Move.runs,h.cor.same,h.cor.issuer]
  rw [hm] at hh
  omega

private theorem pieces {ss : List Step} {es : List (List (Ev d))}
    (hd : 2 ≤ d) (hg : 2 ≤ g) (hw : Walk g b xs ss es ys K)
    (A : Finset (SC.Phi.Rec d)) (hA : ∀ z ∈ A, z ∈ K) :
    (ys.map freeL).sum + ∑ z ∈ A, z.l ≤ (xs.map freeL).sum + (ss.map WallRun.hours).sum := by
  induction hw generalizing A with
  | start =>
    have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => hA z hz
    simp [he]
  | @take ss es ys K s r q hh hm ih =>
    let B := A.filter fun z => z ∈ K
    let C := A.filter fun z => z ∉ K
    have hsplit : (∑ z ∈ B, z.l) + (∑ z ∈ C, z.l) = ∑ z ∈ A, z.l :=
      sum_filter_add_sum_filter_not A (fun z => z ∈ K) _
    have hsub : C ⊆ (addition r).toFinset := by
      intro z hz
      obtain ⟨ha,hk⟩ := mem_filter.mp hz
      exact List.mem_toFinset.mpr ((hA z ha).resolve_left hk)
    have hnd : (addition r).Nodup := by
      unfold addition
      generalize List.drop _ _ = l
      cases l <;> simp
    have hc := sum_le_sum_of_subset_of_nonneg hsub (f := fun z => z.l) (fun _ _ _ => Nat.zero_le _)
    rw [List.sum_toFinset _ hnd] at hc
    have hb := ih B (fun z hz => (mem_filter.mp hz).2)
    have ht := used hd hg hm
    rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    omega

private theorem empty_clock (g R : ℕ) (v : Replay d t) :
    ((initialWork g R v).map freeL).sum = 0 := by
  have h (P : Finset ℕ) (xs : List D2.Span) :
      ((xs.map (D2.item R v.src P)).map freeL).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih]
      unfold D2.item
      split <;> rfl
  exact Classical.byContradiction fun hn => hn (h _ _)

private theorem free_sum (xs : List (Item d)) :
    (((xs.map face).filterMap id).map (·.l)).sum = (xs.map freeL).sum := by
  refine Classical.byContradiction fun hn => hn ?_
  clear hn
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases y <;> simpa [-List.filterMap_map,face,jw,freeL] using ih

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem wall_clock (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    I.recd.base.lCont ≤ WallRun.time I.hist := by
  obtain ⟨hdec,r,ha,bs,hbs,b,hb,hist,_,_,hstr⟩ := block_of_placed hc hi
  obtain ⟨j,e,att,ht⟩ := is_obstacle hdec hi hk
  have hbt := ht
  rw [hist,P7K.S3w.restrict_terminal] at hbt
  obtain ⟨es,ys,hy,hw⟩ := script_exists hd hr hg ha hbs hb
  obtain ⟨hatt,hnd⟩ := kept_terminal hd hr hg ha hbs hb hbt
  have hn : att.Nodup := hnd.imp fun {x y} he h => by cases h; exact Nat.lt_irrefl x.s he
  have hp := pieces hd hg hw att.toFinset
    (fun z hz => ((hatt z).mp (List.mem_toFinset.mp hz)).1)
  rw [List.sum_toFinset _ hn,empty_clock,zero_add,← free_sum,get_stretch hd hr hg ha hbs hb hbt hy] at hp
  have ht' := (ReqScalar.row_parts hdec hi).2.2
  rw [ht] at ht'
  rw [IRec.lCont,hstr,ht',hist,List.map_map]
  exact hp

/-- Local size estimates in the common degree and time profile. -/
theorem OfPart.bounds (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : ReqRole.Atom d x.t} {I : Part d x.t} (h : OfPart L p x w a I) :
    1 ≤ altAgy.degTotal I.intrinsic ∧
    (D2.support p.R I.hist.src).card ≤ 2 * altAgy.degTotal I.intrinsic ∧
    I.recd.base.strPiv.length ≤ 2 * altAgy.degTotal I.intrinsic ∧
    I.hist.steps.length ≤ 2 * altAgy.degTotal I.intrinsic ∧
    I.recd.base.last + 1 - I.recd.base.first ≤
      100 * (L.block.g+1) * altAgy.degTotal I.intrinsic + WallRun.time I.hist + gap I ∧
    I.recd.base.lCont ≤ WallRun.time I.hist := by
  obtain ⟨_,_,_,_,_,_,hk,hstr,_⟩ := h.data hd hr hg
  obtain ⟨⟨c,hc,hi⟩,_,hw⟩ := h
  obtain ⟨_,r,ha,bs,hbs,b,hb,hist,_⟩ := block_of_placed hc hi
  obtain ⟨es,hs⟩ := script_exists hd hr hg ha hbs hb
  obtain ⟨hstep,_⟩ := potential hd hr hg ha hbs hb es hs.tapes.1
  have hsup := altCodex2.support_le hr (source_inside hd hr hg ha hbs hb).1
  rw [← hist,← Spread.part_degree hc hi] at hstep hsup
  obtain ⟨m,⟨Q⟩⟩ := AH.exists_quadrature d
  exact ⟨hk,hsup,hstr,hstep,Spread.part_width hd Q hr hg hc hi hk hstep,
    wall_clock hd hr hg hc hi hw⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
