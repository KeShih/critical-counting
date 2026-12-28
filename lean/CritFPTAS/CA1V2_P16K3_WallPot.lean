import CritFPTAS.CA1V2_P16K3_WallBegin

/-! # Local charges for the steps of a restricted replay

Only joins consume the neighbouring word. The local replay agrees with the
global replay on such words, and on the issuing and resulting words. Hence
the changes in the two word potentials coincide, without requiring the
local work list to satisfy the global spacing invariant.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open P3 P16 D2 D3 D4 P7.Shuffle P7.Shuffle.Sequence P21.Path Spread
open private P3.Interval.witness from CritFPTAS.CA1V2_P3_Initial
open private altAgy.wdeg altAgy.wdeg_items altAgy.degree_sum altAgy.restrict_mem
  altAgy.decode_localMove altAgy.focus_three_aux altAgy.neighbour_unf
  altAgy.quadrature_nonempty from CritFPTAS.CA1V2_P16_alt_agy_Replay
open private P21.Path.moved from CritFPTAS.CA1V2_P21_Path
open private Spread.pot_le from CritFPTAS.CA1V2_P16K3_WallCover
open private Spread.budget_bound from CritFPTAS.CA1V2_P16K3_WallBegin

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d g R t : ℕ} {s : Source d t} {P : Finset ℕ}

private theorem ends_le (hP : ∀ i ∈ P, i ≤ t) :
    ∀ i ∈ insert 0 (insert t P), i ≤ t := by
  simp only [mem_insert]
  rintro i (rfl | rfl | hi)
  · exact Nat.zero_le _
  · exact le_rfl
  · exact hP i hi

private theorem start_sound (hr : 1 ≤ R) (hg : 2 ≤ g) (hP : ∀ i ∈ P, i ≤ t)
    (hs : s ∈ sources d t) : Sound g (beginReplay g R P s).work :=
  ⟨hg,_,_,initial_ok hs hr (by omega) (ends_le hP)
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)),Reach.refl⟩

/-- Active words use only support sites, so no additive charge for the two
artificial endpoints is needed even at degree zero. -/
private theorem start_credit (hr : 1 ≤ R) (hg : 2 ≤ g) (hP : ∀ i ∈ P, i ≤ t)
    (hs : s ∈ sources d t) :
    let ws := (beginReplay g R P s).work
    let k := altCodex2.degree R s
    pot ws ≤ 2*k ∧ reserve g ws ≤ 100*(g+1)*k := by
  let A := insert 0 (insert t P)
  let U := D2.support R s
  let zs := spans g t (U ∪ A)
  let ws := (beginReplay g R P s).work
  let k := altCodex2.degree R s
  have hu : ∀ i ∈ U ∪ A, i ≤ t :=
    fun i hi => (mem_union.mp hi).elim (support_bound hs i) (ends_le hP i)
  have hpot : pot ws ≤ 2*k := by
    have hsep := spans_separated (R := R) (s := s) (P := A) hu g
    change pot (zs.map (item R s A)) ≤ _
    refine (Spread.pot_le ?_).trans (Nat.mul_le_mul_left _ ((altAgy.wdeg_items R s A zs).trans
      (altAgy.degree_sum hs _ (hsep.imp fun h => by omega))))
    intro v hv
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
    unfold item at he
    split at he
    · rename_i hd
      cases Item.wd.inj he
      exact free_degree hs hr (by omega) (ends_le hP) (mem_insert_self ..)
        (mem_spans.mp hz) hd
    · contradiction
  let C := U.biUnion fun i => Icc (i-g) (i+2*g)
  have hc : ∀ v : WWord d, .wd v ∈ ws → Icc v.s (v.e+g) ⊆ C := by
    intro v hv
    change Item.wd v ∈ zs.map (item R s A) at hv
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
    unfold item at he
    split at he
    · rename_i hdis
      cases Item.wd.inj he
      change Icc z.1 (z.2+g) ⊆ C
      have ha := mem_spans.mp hz
      intro j hj
      have ho := ha.ord
      rw [mem_Icc] at hj
      obtain ⟨i,hi,l,_,h₁,h₂,h₃,h₄,h₅⟩ :=
        P3.Interval.witness ha hu (mem_Icc.mpr
          ⟨show z.1 ≤ min j z.2 by omega,min_le_right _ _⟩)
      have hi' : i ∈ U := (mem_union.mp hi).resolve_right fun h =>
        disjoint_left.mp hdis h (mem_Icc.mpr ⟨h₄,by omega⟩)
      exact mem_biUnion.mpr ⟨i,hi',mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · contradiction
  have hi := (start_sound hr hg hP hs).inv
  have hbd : Spread.budget ws ≤ 2*k*(3*g+1) :=
    (Spread.budget_bound (Barrier.all_gaps hi.gap hi.lohi) hc).trans
      ((card_biUnion_le_card_mul _ _ (3*g+1)
        (fun i _ => by rw [Nat.card_Icc]; omega)).trans
          (Nat.mul_le_mul_right _ (altCodex2.support_le hr hs)))
  refine ⟨hpot,(Nat.add_le_add hbd (Nat.mul_le_mul_left (2*(g+1)) hpot)).trans ?_⟩
  change 2*k*(3*g+1) + 2*(g+1)*(2*k) ≤ 100*(g+1)*k
  rw [show 2*k*(3*g+1) + 2*(g+1)*(2*k) = (10*g+6)*k by ring]
  exact Nat.mul_le_mul_right _ (by omega)

variable {xs ys : List (Item d)} {r q : Move d} {b : Block d} {z : Step}

private def used_cost (f : Item d → ℕ) (u : Move d) : ℕ :=
  f (.wd u.word) + (if jLE u.events then f u.left else 0) +
    (if jRE u.events then f u.right else 0)

private theorem local_cost (f : Item d → ℕ) (hz : ∀ i j rs, f (.ob i j rs) = 0)
    (hm : D4.localMove g ys z = some q) :
    (q.work.map f).sum + used_cost f q = (ys.map f).sum + f q.result := by
  obtain ⟨pre, left, w, right, post, hf, u, hu, rfl⟩ := altAgy.decode_localMove hm
  obtain ⟨he, hw, hr⟩ := focus_spec hf
  have h3 := altAgy.focus_three_aux (D4.neighbour (D4.frontier z) 0 left)
    (D4.neighbour (D4.frontier z) 3 right) w hw
    (by rw [altAgy.neighbour_unf]; exact hr _ List.mem_cons_self)
  have hmf := (P3.Coordinates.move_focus
    (l := ⟨[D4.neighbour (D4.frontier z) 0 left, .wd w,
      D4.neighbour (D4.frontier z) 3 right], fun _ _ => 0, []⟩) hu).1
  rw [h3] at hmf
  simp only [Option.some.injEq, Prod.mk.injEq] at hmf
  have hwl : f u.left = f left := by rw [← hmf.2.1]; cases left <;> simp [neighbour,hz]
  have hwr : f u.right = f right := by rw [← hmf.2.2.2.1]; cases right <;> simp [neighbour,hz]
  simp only [Move.work,used_cost,he,wrap,← hmf.2.2.1]
  cases jLE u.events <;> cases jRE u.events <;> simp [hwl,hwr] <;> omega

theorem matching_cost (hd : 2 ≤ d) (f : Item d → ℕ)
    (hz : ∀ i j rs, f (.ob i j rs) = 0)
    (hr : r ∈ moves g xs) (hq : D4.localMove g ys z = some q) (hc : Corresponds b r q) :
    (q.work.map f).sum + (xs.map f).sum = (r.work.map f).sum + (ys.map f).sum := by
  have same_item
      {u v : Item d} (h : ∀ w, u = .wd w ↔ v = .wd w) : f u = f v := by
    cases u with
    | wd w => rw [(h w).mp rfl]
    | ob =>
      cases v with
      | wd w => cases (h w).mpr rfl
      | ob => rw [hz,hz]
  have eu : used_cost f q = used_cost f r := by
    unfold used_cost
    rw [hc.same,hc.issuer]
    have hl : (if jLE r.events then f q.left else 0) =
        (if jLE r.events then f r.left else 0) := by
      split
      · rename_i h
        exact (same_item (hc.left h).1).symm
      · rfl
    have hh : (if jRE r.events then f q.right else 0) =
        (if jRE r.events then f r.right else 0) := by
      split
      · rename_i h
        exact (same_item (hc.right h).1).symm
      · rfl
    rw [hl,hh]
  have eo := same_item hc.output
  have h₁ := local_cost f hz (P7.local_move_self hd g 0 ∅ hr)
  have h₂ := local_cost f hz hq
  omega

private def item_credit : Item d → ℕ
  | .wd v => freeSlots v
  | .ob .. => 0

private theorem local_drop (hd : 2 ≤ d) (hi : Sound g xs) (hr : r ∈ moves g xs)
    (hq : D4.localMove g ys z = some q) (hc : Corresponds b r q) :
    pot q.work < pot ys ∧
    reserve g q.work + (r.events.map lengthE).sum ≤
      reserve g ys + 2*(r.runs.map Run.len).sum := by
  have budget_eq (ws : List (Item d)) : (ws.map item_credit).sum = Spread.budget ws := by
    unfold Spread.budget
    induction ws with
    | nil => rfl
    | cons u us ih =>
      unfold words at ih
      cases u <;> simp [item_credit,ih,words]
  have hwi : ∀ w ∈ words xs, lemmaN_WI w := by
    obtain ⟨hg,_,_,hi,hs⟩ := hi
    exact lemmaN_reach SC.Phi.N.lemmaI hi hg hs
  have hbd := credit hd hi.1 hi.inv hwi hr
  have h₁ : pot q.work + pot xs = pot r.work + pot ys :=
    matching_cost hd (fun u => u.free + u.unf) (fun _ _ _ => rfl) hr hq hc
  have h₂ := matching_cost hd item_credit (fun _ _ _ => rfl) hr hq hc
  simp only [budget_eq] at h₂
  have h₃ := (P21.Path.moved hr).2
  have hlt : pot q.work < pot ys := by omega
  have h₄ := Nat.mul_le_mul_left (2*(g+1)) hlt
  rw [Nat.mul_succ] at h₄
  exact ⟨hlt,by unfold reserve; omega⟩

variable {a : Replay d t}

/-- Retain a witness for the restricted list of events. Steps outside the
block leave all local terms unchanged. -/
private theorem tracks (hd : 2 ≤ d) (hr : 1 ≤ R) (hg : 2 ≤ g)
    (hP : ∀ i ∈ P, i ≤ t) (hf : Follows g R P b a ys) :
    let c := D4.restrictTo g R a b
    let k := altCodex2.degree R c.src
    Sound g a.work ∧ c.steps.length + pot ys ≤ 2*k ∧
      ∃ es : List (List (Ev d)),
        es.map (fun E => E.flatMap D3.eventTape) = c.steps.map D4.events ∧
        ((es.flatMap id).map lengthE).sum + reserve g ys ≤
          100*(g+1)*k + 2 * WallRun.time c := by
  induction hf with
  | first s hs =>
    let c := D4.restrictTo g R (beginReplay g R P s) b
    have hp : ∀ i ∈ blockers c, i ≤ t := by
      intro i hi
      rw [P7.blockers_restrict,P7.blockers_start] at hi
      exact ends_le hP i (mem_filter.mp hi).1
    obtain ⟨h₁,h₂⟩ := start_credit hr hg hp (altAgy.restrict_mem hs b.span)
    refine ⟨start_sound hr hg hP hs,?_,[],rfl,?_⟩
    · exact (Nat.zero_add _).le.trans h₁
    · exact (Nat.zero_add _).le.trans (h₂.trans (Nat.le_add_right _ _))
  | @step a ys _ r i hi _ _ ys' hm ih =>
    obtain ⟨hs,hb,es,he,hc⟩ := ih
    let c := D4.restrictTo g R a b
    let v := r.record g (insert 0 (insert t P)) i
    let c' := D4.restrictTo g R (advance g P a r i) b
    have hv : c'.steps = c.steps ++ if swept b r then [v] else [] := by
      change (a.steps ++ [v]).filter (fun e => D4.inside b.span e.origin) = _
      rw [List.filter_append,List.filter_cons,List.filter_nil]
      rfl
    have hsrc : c'.src = c.src := rfl
    have hmem : r ∈ moves g a.work := List.mem_of_getElem? hi
    refine ⟨hs.advance hmem,?_⟩
    unfold WallRun.time at hc ⊢
    rw [hsrc,hv]
    dsimp only [c]
    split at hm
    · rename_i ht
      obtain ⟨q,hq,hcor,rfl⟩ := hm
      obtain ⟨hl,hq'⟩ := local_drop hd hs hmem hq hcor
      have htime : WallRun.hours v = (r.runs.map Run.len).sum := by
        simp [v,WallRun.hours,Move.record,List.map_map,Function.comp_def,Run.entry]
      rw [if_pos ht]
      refine ⟨?_,es ++ [r.events],?_,?_⟩
      · rw [List.length_append,List.length_singleton]
        omega
      · rw [List.map_append,List.map_append,he]
        simp only [List.map_cons,List.map_nil,v,P7.record_events]
      · simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,id_eq,List.append_nil,
          List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
          Nat.add_zero,htime]
        omega
    · rename_i ht
      rw [if_neg ht,List.append_nil,hm]
      exact ⟨hb,es,he,hc⟩

theorem final_pot (hd : 2 ≤ d) (hr : 1 ≤ R) (hg : 2 ≤ g)
    (hP : ∀ i ∈ P, i ≤ t) (hf : Follows g R P b a ys) :
    pot ys ≤ 2 * altCodex2.degree R (D4.restrictTo g R a b).src :=
  (Nat.le_add_left _ _).trans (tracks hd hr hg hP hf).2.1


theorem follows_bound (hd : 2 ≤ d) (hr : 1 ≤ R) (hg : 2 ≤ g)
    (hP : ∀ i ∈ P, i ≤ t) (hf : Follows g R P b a ys)
    (es : List (List (Ev d)))
    (he : es.map (fun E => E.flatMap D3.eventTape) =
      (D4.restrictTo g R a b).steps.map D4.events) :
    let c := D4.restrictTo g R a b
    let k := altCodex2.degree R c.src
    c.steps.length ≤ 2*k ∧ ((es.flatMap id).map lengthE).sum ≤
      100*(g+1)*k + 2 * WallRun.time c := by
  obtain ⟨_,hb,fs,hf',hc⟩ := tracks hd hr hg hP hf
  have heq : es = fs := List.map_injective_iff.mpr (P7.events_injective hd) (he.trans hf'.symm)
  subst fs
  exact ⟨(Nat.le_add_right _ _).trans hb,(Nat.le_add_right _ _).trans hc⟩

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- Uniform bound for the length of a restricted replay and for the sum of
its event costs, over any block of any actual grouping. -/
theorem potential (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g a a.work [])
    {b : D4.Block d} (hb : b ∈ bs) (es : List (List (Ev d)))
    (he : es.map (fun E => E.flatMap D3.eventTape) =
      (D4.restrictTo L.block.g p.R a b).steps.map D4.events) :
    let c := D4.restrictTo L.block.g p.R a b
    let k := altCodex2.degree p.R c.src
    c.steps.length ≤ 2*k ∧ ((es.flatMap id).map lengthE).sum ≤
      100*(L.block.g+1)*k + 2 * WallRun.time c := by
  obtain ⟨m,⟨Q⟩⟩ := AH.exists_quadrature d
  obtain ⟨j⟩ := altAgy.quadrature_nonempty Q
  let ρ : Fin x.t → Fin m := fun _ => j
  obtain ⟨l,_,he',_⟩ := P7.local_replay Q hd L p x _ (D3.draw w ρ) a ha
  have hal := allocate hd hr hg Q ρ ha he' hbs
  have hc := hal.covers_work hd hr hg ha hbs
  have ha' : a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := ha
  obtain ⟨ys,hy,_⟩ := follows_induction hd hr hg hal.sorted hb
    (fun s hs hcs => init_tracks hd hr hg hal.sorted hb hs hcs) ha' hc
  exact follows_bound hd hr hg (perm_bound x w) hy es he


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
