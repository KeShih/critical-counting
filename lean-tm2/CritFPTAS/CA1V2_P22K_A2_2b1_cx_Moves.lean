import CritFPTAS.CA1V2_P22K_A2_2b1_cx_Group
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Start
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Focus

/-! Project the route by deleting the moves of a single wall. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P21.Path P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 Back
open private P4.Has P4.region P4.Apart P4.contains_of_cover P4.compare_spans
  P4.Account P4.Account.inside P4.accounts P4.cover_spans P4.at_ob P4.Ob
  from CritFPTAS.CA1V2_P4
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {P : Finset ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {w : Word d x.t} {bs cs : List (D4.Block d)} {B C : D4.Block d}
  {a b : CA2.Replay d t} {f : ℕ → Bool}

open D2
open private Back.no_att Back.active Back.active_le from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Start

/-- All the sites of a covered interval have the same fate. -/
theorem Uniform.interval (h : Uniform g bs f) (hg : 1 ≤ g)
    {l r : ℕ} (hc : ∀ i ∈ Icc l r, InBlocks bs i) {i j}
    (hi : i ∈ Icc l r) (hj : j ∈ Icc l r) : f i = f j := by
  have aux (k) (hk : k ∈ Icc l r) : f l = f k := by
    rw [mem_Icc] at hk
    obtain ⟨hl,hr⟩ := hk
    induction k,hl using Nat.le_induction with
    | base => rfl
    | succ k hl ih =>
      exact (ih (by omega)).trans (h (hc k (mem_Icc.mpr (by omega)))
        (hc (k+1) (mem_Icc.mpr (by omega))) (by omega) (by omega))
  exact (aux i hi).symm.trans (aux j hj)

private theorem trim_close {U V : Finset ℕ} (hu : Uniform g bs f)
    (hc : ∀ k ∈ closeSet g t U, InBlocks bs k)
    (ht : ∀ i ∈ U, i ≤ t)
    (he : ∀ k, k ∈ V ↔ k ∈ U ∧ f k) (n) :
    n ∈ closeSet g t V ↔ n ∈ closeSet g t U ∧ f n := by
  have cov (i) (hi : i ∈ U) := hc i (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (ht i hi)),i,hi,i,hi,le_rfl,le_rfl,Nat.le_add_right ..⟩)
  simp only [closeSet,mem_filter,he]
  constructor
  · rintro ⟨hn,i,⟨hi,fi⟩,j,⟨hj,_⟩,hle⟩
    have h : n ∈ closeSet g t U := mem_filter.mpr ⟨hn,i,hi,j,hj,hle⟩
    exact ⟨mem_filter.mp h,(hu (hc n h) (cov i hi) (by omega) (by omega)).trans fi⟩
  · rintro ⟨⟨hn,i,hi,j,hj,hle⟩,fn⟩
    have h := hc n (mem_filter.mpr ⟨hn,i,hi,j,hj,hle⟩)
    exact ⟨hn,i,⟨hi,(hu (cov i hi) h (by omega) (by omega)).trans fn⟩,
      j,⟨hj,(hu (cov j hj) h (by omega) (by omega)).trans fn⟩,hle⟩

private def activeOn (g : ℕ) (P U : Finset ℕ) (fixed : List D2.Span) :=
  fixed.toFinset.biUnion fun z =>
    if Disjoint U (Icc z.1 z.2) then ∅
    else match witOf g P z with
      | some o => Icc (min z.1 o) (max z.2 o)
      | none => ∅

private theorem activeOn_mem {U : Finset ℕ} {xs : List D2.Span} {k : ℕ} :
    k ∈ activeOn g P U xs ↔ ∃ z ∈ xs, ∃ n ∈ U, n ∈ Icc z.1 z.2 ∧
      ∃ o, witOf g P z = some o ∧ k ∈ Icc (min z.1 o) (max z.2 o) := by
  simp only [activeOn,mem_biUnion,List.mem_toFinset]
  constructor
  · rintro ⟨z,hz,h⟩
    split at h
    · contradiction
    rename_i hn
    obtain ⟨n,hn,hn'⟩ := not_disjoint_iff.mp hn
    cases ho : witOf g P z with
    | none => rw [ho] at h; contradiction
    | some o => rw [ho] at h; exact ⟨z,hz,n,hn,hn',o,ho,h⟩
  · rintro ⟨z,hz,n,hn,hz',o,ho,hk⟩
    refine ⟨z,hz,?_⟩
    rw [if_neg (not_disjoint_iff.mpr ⟨n,hn,hz'⟩),ho]
    exact hk

theorem trim_start {s r : Source d t}
    (hu : Uniform g bs f) (hg : 1 ≤ g)
    (hp : ∀ i ∈ insert 0 (insert t P), i ≤ t)
    (hc : Covers bs (beginReplay g R P s))
    (hw : words (beginReplay g R P r).work =
      (words (beginReplay g R P s).work).filter fun v => f v.s)
    (he : (beginReplay g R P r).walls =
      paidWalls g t (insert 0 (insert t P)) ((support R s).filter fun k => f k)
        (beginReplay g R P s).fixed) :
    Trim f (beginReplay g R P s) (beginReplay g R P r) := by
  refine ⟨?_,?_,?_⟩
  · intro v
    rw [← N.lemmaN_mem_words,← N.lemmaN_mem_words,hw,List.mem_filter]
  · let M := insert 0 (insert t P)
    let U := support R s
    let xs := (beginReplay g R P s).fixed
    let A := activeOn g M U xs
    have bound : ∀ i ∈ A, i ≤ t := fun _ hi => Back.active_le (g := g) (U := U) hp hi
    have cov : ∀ k ∈ closeSet g t A, InBlocks bs k :=
      fun k hk => hc.paid k (has_spans.mpr hk)
    have eq (z) (hz : z ∈ xs) (n) (hn : n ∈ U) (hn' : n ∈ Icc z.1 z.2)
        (o) (ho : witOf g M z = some o) (k) (hk : k ∈ Icc (min z.1 o) (max z.2 o)) :
        f k = f n := by
      refine hu.interval hg ?_ hk (mem_Icc.mpr ⟨(min_le_left ..).trans (mem_Icc.mp hn').1,
        (mem_Icc.mp hn').2.trans (le_max_left ..)⟩)
      intro i hi
      have h : i ∈ A := activeOn_mem.mpr ⟨_,hz,n,hn,hn',o,ho,hi⟩
      exact cov i (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound i h)),
        i,h,i,h,le_rfl,le_rfl,Nat.le_add_right ..⟩)
    intro n
    unfold Back.Paid
    rw [he]
    change P4.Has (spans g t (activeOn g M (U.filter fun i => f i) xs)) n ↔
      P4.Has (spans g t A) n ∧ f n
    rw [has_spans,has_spans]
    apply trim_close hu cov bound
    intro k
    simp only [A,activeOn_mem,mem_filter]
    constructor
    · rintro ⟨z,hz,i,⟨hi,hf⟩,hzi,o,ho,hk⟩
      exact ⟨⟨_,hz,i,hi,hzi,o,ho,hk⟩,(eq z hz i hi hzi o ho k hk).trans hf⟩
    · rintro ⟨⟨z,hz,i,hi,hzi,o,ho,hk⟩,hf⟩
      exact ⟨_,hz,i,⟨hi,(eq z hz i hi hzi o ho k hk).symm.trans hf⟩,hzi,o,ho,hk⟩
  · intro z
    exact iff_of_false (Back.no_att r z) (fun h => Back.no_att s z h.1)


open private P21.Path.move_spec from CritFPTAS.CA1V2_P21_Path
open private Back.enabled_step from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Order
open private P4.front P4.back P4.eaten P4.stays P4.window P4.new_list from CritFPTAS.CA1V2_P4

private theorem Trim.mark (h : Trim f a b) {n : ℕ} (hm : Mark P b n) : Mark P a n := by
  rcases hm with hp|⟨v,hv,hn⟩
  · exact .inl (hp.imp_right fun hp => ((h.paid _).mp hp).1)
  exact .inr ⟨_,((h.free _).mp hv).1,hn⟩

private theorem Trim.edge (h : Trim f a b) (ha : Good g P a) (hb : Good g P b)
    {i : Item d} (hi : i ∈ a.work) {n : ℕ}
    (he : n = i.lo ∨ n = i.hi) (hn : n ∈ Icc i.lo i.hi) (hf : f n) (hw : ∀ v, i = .wd v → f v.s) :
    Mark P b n ∧ ∀ j ∈ b.work, n ∈ Icc j.lo j.hi → face i = face j := by
  cases i with
  | wd v =>
    have hv := (h.free v).mpr ⟨hi,hw v rfl⟩
    exact ⟨.inr ⟨_,hv,hn⟩,fun j hj hj' => congrArg face (hb.point hv hj hn hj')⟩
  | ob l u rs =>
    have hp : Pin P a n := he.elim (fun e => e.symm ▸ ha.left _ hi rfl)
      (fun e => e.symm ▸ ha.right _ hi rfl)
    refine ⟨.inl (hp.imp_right fun h' => (h.paid n).mpr ⟨h',hf⟩),?_⟩
    intro j hj hj'
    cases j with
    | ob => rfl
    | wd v => cases ha.point hi ((h.free _).mp hj).1 hn hj'


variable {a₀ b₀ : CA2.Replay d x.t} {z z' : Path.Choice d}

private theorem focus_trim (ht : Trim f a₀ b₀) (ha : Reachable L p x w a₀)
    (hb : Reachable L p x w b₀) (hz : z ∈ (D3.moves L.block.g a₀.work).zipIdx)
    (hf : f z.1.word.s) :
    ∃ pre l r post, focus b₀.work = some (pre,l,z.1.word,r,post) := by
  have h₁ := ha.good.focused (P21.Path.move_spec (branch_mem hz)).1
  have hv := (ht.free _).mpr ⟨h₁.word,hf⟩
  obtain ⟨_,hm⟩ := hb.mem
  obtain ⟨pre,l,v,r,post,he,hu,_⟩ := P3.layer_focus p x L w hb.hr hb.hg hm
    (List.any_eq_true.mpr ⟨_,hv,h₁.unf⟩)
  have h₂ := hb.good.focused he
  have eq : v = z.1.word := by
    rcases h₁.last _ ((ht.free _).mp h₂.word).1 hu with eq|hlt
    · exact eq
    rcases h₂.last _ hv h₁.unf with eq|hlt'
    · exact eq.symm
    omega
  subst v
  exact ⟨_,_,_,_,he⟩

private theorem move_trim (ht : Trim f a₀ b₀) (h₁ : Reachable L p x w a₀)
    (h₂ : Reachable L p x w b₀) (hz : z ∈ (D3.moves L.block.g a₀.work).zipIdx)
    (hf : ∀ n ∈ Icc z.1.hull.1 z.1.hull.2, f n) :
    ∃ z' ∈ (D3.moves L.block.g b₀.work).zipIdx, Aligned z.1 z'.1 := by
  let u := z.1
  let g := L.block.g
  have ha := h₁.good
  have hb := h₂.good
  have hm : u ∈ D3.moves g a₀.work := branch_mem hz
  obtain ⟨he,hev,hy⟩ := P21.Path.move_spec hm
  have hs := swept_span h₁.hd h₁.hg ha.inv hm
  obtain ⟨pre,l,r,post,hb'⟩ := focus_trim ht h₁ h₂ hz (hf _ (mem_Icc.mpr hs.hit))
  have ca := ha.focused he
  have cb := hb.focused hb'
  obtain ⟨_,_,hel,her⟩ := edge h₁.hd h₁.hg ha.inv he hev hy
  have hl : l.hi ≤ u.left.hi := ca.closestL _ (ht.mark (hb.edges cb.left).2)
    (lt_of_le_of_lt (Nat.le_add_right ..) cb.gapL)
  have hr : u.right.lo ≤ r.lo := ca.closestR _ (ht.mark (hb.edges cb.right).1)
    (lt_of_le_of_lt (Nat.le_add_right ..) cb.gapR)
  have hg₁ : u.left.hi + g < u.word.s := ca.gapL
  have hg₂ : u.word.e + g < u.right.lo := ca.gapR
  have ho : u.word.s ≤ u.word.e := ha.inv.lohi _ ca.word
  have hit : u.hull.1 ≤ u.word.s ∧ u.word.s ≤ u.hull.2 := hs.hit
  have left (hj : jLE u.events = true) : Back.Matches Item.hi u.left l := by
    have h₀ := ha.inv.lohi _ ca.left
    have ie : u.hull.1 ≤ u.left.hi := by
      simp only [D3.Move.hull,hj,Bool.true_and,hel hj]
      split <;> first | exact le_rfl | exact h₀
    have hm := ht.edge ha hb ca.left (.inr rfl) (mem_Icc.mpr ⟨h₀,le_rfl⟩)
      (hf u.left.hi (mem_Icc.mpr (show u.hull.1 ≤ u.left.hi ∧ u.left.hi ≤ u.hull.2 by omega)))
      (fun v he => by
        have hy : Item.wd v ∈ P4.eaten u := by simp [P4.eaten,hj,he]
        have hc := hs.within v hy
        have ho : v.s ≤ v.e := ha.inv.lohi (.wd v) (he ▸ ca.left)
        exact hf _ (mem_Icc.mpr ⟨hc.1,ho.trans hc.2⟩))
    have eq := le_antisymm (cb.closestL _ hm.1 (lt_of_le_of_lt (Nat.le_add_right ..) hg₁)) hl
    exact ⟨eq,hm.2 l cb.left (by rw [eq]; exact mem_Icc.mpr ⟨hb.inv.lohi _ cb.left,le_rfl⟩)⟩
  have right (hj : jRE u.events = true) : Back.Matches Item.lo u.right r := by
    have h₀ := ha.inv.lohi _ ca.right
    have ie : u.right.lo ≤ u.hull.2 := by
      simp only [D3.Move.hull,hj,Bool.true_and,her hj]
      split <;> first | exact le_rfl | exact h₀
    have hm := ht.edge ha hb ca.right (.inl rfl) (mem_Icc.mpr ⟨le_rfl,h₀⟩)
      (hf u.right.lo (mem_Icc.mpr (show u.hull.1 ≤ u.right.lo ∧ u.right.lo ≤ u.hull.2 by omega)))
      (fun v he => by
        have hy : Item.wd v ∈ P4.eaten u := by simp [P4.eaten,hj,he]
        have hc := hs.within v hy
        have ho : v.s ≤ v.e := ha.inv.lohi (.wd v) (he ▸ ca.right)
        exact hf _ (mem_Icc.mpr ⟨hc.1,ho.trans hc.2⟩))
    have eq := le_antisymm hr (cb.closestR _ hm.1 (lt_of_le_of_lt (Nat.le_add_right ..) hg₂))
    exact ⟨eq,hm.2 r cb.right (by rw [eq]; exact mem_Icc.mpr ⟨le_rfl,hb.inv.lohi _ cb.right⟩)⟩
  have hinv : SC.Phi.Inv g u.work := (h₁.step hz).good.inv
  have hgap := P3.separated hinv.gap hinv.lohi
  rw [P4.new_list] at hgap
  have he' : Enabled g b₀.work (u.word.s,u.events) := by
    apply enabled_of_frontier h₁.hd ha.sound hz hb'
    · cases hj : jLE u.events
      · have h : u.left.hi + g < u.result.lo :=
          (List.pairwise_append.mp hgap).2.2 u.left (by simp [P4.front,hj]) _ List.mem_cons_self
        exact .inr ⟨rfl,lt_of_le_of_lt (Nat.add_le_add_right hl _) h⟩
      · exact .inl (left hj).1.symm
    · cases hj : jRE u.events
      · have h : u.result.hi + g < u.right.lo :=
          (List.pairwise_cons.mp (List.pairwise_append.mp hgap).2.1).1 u.right (by simp [P4.back,hj])
        exact .inr ⟨rfl,h.trans_le hr⟩
      · exact .inl (right hj).1.symm
  obtain ⟨z',hz',hkey⟩ := Back.enabled_step hb.sound he'
  obtain ⟨_,el,ew,er,_⟩ := (by
    simpa only [Prod.mk.injEq] using Option.some.inj
      ((P21.Path.move_spec (branch_mem hz')).1.symm.trans hb') :
    z'.1.pre = pre ∧ z'.1.left = l ∧ z'.1.word = u.word ∧ z'.1.right = r ∧ z'.1.post = post)
  exact ⟨z',hz',ew.symm,(Prod.mk.inj hkey).2.symm,by rw [el]; exact left,by rw [er]; exact right⟩


open private Back.word_after Back.att_after Back.sites Back.sites_iff Back.paid_after
  Back.Formed.closed from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Focus
open private P25.altAgy.Configs.nw_att_covered from CritFPTAS.CA1V2_P25_alt_agy_Configs

private theorem paid_att (ha : Good g P a) {r : SC.Phi.Rec d}
    (hr : r ∈ attached a.work) : Back.Paid a r.s := by
  obtain ⟨y,hy,hr⟩ := List.mem_flatMap.mp hr
  cases y with
  | wd => contradiction
  | ob => exact (ha.atts _ _ _ hy).1 r hr |>.2.2.2

private theorem new_att {u : D3.Move d} (hm : u ∈ D3.moves g a.work)
    (hn : Good g P b) (he : b.work = u.work) (r : SC.Phi.Rec d)
    (hr : r ∈ attached b.work) : r ∈ attached a.work ∨ r.s ∈ P4.region u.hull := by
  have hf := (P21.Path.move_spec hm).1
  obtain ⟨y,hy,hr⟩ := List.mem_flatMap.mp hr
  have hy' := hy
  rw [he,P4.new_list] at hy
  have old (h : y ∈ a.work) : r ∈ attached a.work := List.mem_flatMap.mpr ⟨_,h,hr⟩
  rcases List.mem_append.mp hy with hy|hy
  · left; apply old; rw [P4.window (r := u) (focus_spec hf).1]; simp [hy]
  rcases List.mem_cons.mp hy with he'|hy
  · cases y with
    | wd => contradiction
    | ob l k rs =>
      have ord := ((hn.atts _ _ _ hy').1 r hr).2.1
      have h := (P21.Path.move_spec hm).2.2
      rw [← he'] at h
      rcases P25.altAgy.Configs.nw_att_covered h r hr with ⟨i,j,ys,he,h⟩|⟨i,j,ys,he,h⟩|h
      · left
        exact List.mem_flatMap.mpr ⟨.ob i j ys,by rw [(focus_spec hf).1,he]; simp,h⟩
      · left
        exact List.mem_flatMap.mpr ⟨.ob i j ys,by rw [(focus_spec hf).1,he]; simp,h⟩
      · right
        rw [D3.Move.hull,← he']
        exact mem_Icc.mpr ⟨h.1,ord.trans h.2⟩
  left; apply old; rw [P4.window (r := u) (focus_spec hf).1]; simp [hy]

private theorem result_s (hu : Uniform L.block.g bs f) (ha : Reachable L p x w a₀)
    (hz : z ∈ (D3.moves L.block.g a₀.work).zipIdx) (hc : Covers bs (nextAt L x w a₀ z))
    {v} (he : z.1.result = .wd v) : f v.s = f z.1.word.s := by
  have hs := swept_span ha.hd ha.hg ha.good.inv (branch_mem hz)
  have hv : Item.wd v ∈ (nextAt L x w a₀ z).work := by
    change Item.wd v ∈ z.1.work
    rw [P4.new_list,he]; simp
  have h := hs.sub
  rw [he] at h
  exact hu.interval (le_trans (by decide) ha.hg) (hc.free v hv)
    (mem_Icc.mpr ⟨le_rfl,(ha.step hz).good.inv.lohi _ hv⟩)
    (mem_Icc.mpr ⟨h.1.trans hs.hit.1,hs.hit.2.trans h.2⟩)

private theorem trim_aligned (hu : Uniform L.block.g bs f)
    (ha : Reachable L p x w a₀) (hb : Reachable L p x w b₀) (ht : Trim f a₀ b₀)
    (hz : z ∈ (D3.moves L.block.g a₀.work).zipIdx)
    (hc : Covers bs (nextAt L x w a₀ z))
    (hk : ∀ n ∈ P4.region z.1.hull, f n)
    (hz' : z' ∈ (D3.moves L.block.g b₀.work).zipIdx) (he : Aligned z.1 z'.1) :
    Trim f (nextAt L x w a₀ z) (nextAt L x w b₀ z') := by
  have hm := branch_mem hz
  have hm' := branch_mem hz'
  have hy := (P21.Path.move_spec hm').2.2
  rw [← he.word,← he.events] at hy
  obtain ⟨hf,hl,hr,rs,he₁,he₂⟩ := nw_update (P21.Path.move_spec hm).2.2 hy he.left he.right
  have eh : z.1.hull = z'.1.hull := by
    unfold D3.Move.hull
    rw [← he.events]
    exact Prod.ext hl hr
  have hs := swept_span ha.hd ha.hg ha.good.inv hm
  have paid (n) : Back.Paid (nextAt L x w b₀ z') n ↔ Back.Paid (nextAt L x w a₀ z) n ∧ f n := by
    have eq : isOb z.1.result = isOb z'.1.result := by
      generalize z.1.result = x at hf ⊢
      generalize z'.1.result = y at hf ⊢
      cases x <;> cases y <;> first | rfl | simp [face,jw] at hf
    unfold nextAt
    rw [Back.paid_after,Back.paid_after,← eq,← eh]
    split
    · rename_i he
      apply trim_close hu
      · intro k h
        apply hc.paid
        change Back.Paid (nextAt L x w a₀ z) k
        rw [nextAt,Back.paid_after,if_pos he]
        exact h
      · intro k h
        rcases mem_union.mp h with h|h
        · have hres : z.1.result ∈ (nextAt L x w a₀ z).work := by
            change z.1.result ∈ z.1.work
            rw [P4.new_list]; simp
          exact ((mem_Icc.mp h).2.trans hs.sub.2).trans ((ha.step hz).good.bound _ hres)
        exact ha.good.paid_le (Back.sites_iff.mp h)
      intro k
      rw [mem_union,mem_union,Back.sites_iff,Back.sites_iff,ht.paid]
      have := hk k
      tauto
    exact ht.paid _
  refine ⟨?_,paid,?_⟩
  · intro v
    change Item.wd v ∈ z'.1.work ↔ Item.wd v ∈ z.1.work ∧ f v.s
    rw [Back.word_after ha.hd hb.good hm',Back.word_after ha.hd ha.good hm,← eh,
      ← face_eq,← face_eq,← hf,ht.free]
    have hv (h : face z.1.result = some v) : f v.s :=
      (result_s hu ha hz hc (face_eq.mp h)).trans (hk _ (mem_Icc.mpr hs.hit))
    tauto
  · intro r
    rw [he.events] at he₂
    have hy (h : r ∈ attached z'.1.work) := ((paid r.s).mp (paid_att (hb.step hz').good h)).2
    change r ∈ attached z'.1.work ↔ r ∈ attached z.1.work ∧ f r.s
    rw [Back.att_after hm' he₂] at hy ⊢
    rw [Back.att_after hm he₁,ht.att]
    tauto


private theorem trim_skip (hu : Uniform L.block.g bs f)
    (ha : Reachable L p x w a₀) (_hb : Reachable L p x w b₀) (ht : Trim f a₀ b₀)
    (hn : Formed L.block.g b₀)
    (hz : z ∈ (D3.moves L.block.g a₀.work).zipIdx)
    (hc : Covers bs (nextAt L x w a₀ z))
    (hk : ∀ n ∈ P4.region z.1.hull, f n = false) :
    Trim f (nextAt L x w a₀ z) b₀ := by
  have hm := branch_mem hz
  have hs := swept_span ha.hd ha.hg ha.good.inv hm
  have ha' := (ha.step hz).good
  refine ⟨?_,?_,?_⟩
  · intro v
    change Item.wd v ∈ b₀.work ↔ Item.wd v ∈ z.1.work ∧ f v.s
    rw [Back.word_after ha.hd ha.good hm,ht.free]
    have res (h : z.1.result = .wd v) : f v.s = false :=
      (result_s hu ha hz hc h).trans (hk _ (mem_Icc.mpr hs.hit))
    have h := hk v.s
    constructor
    · rintro ⟨hv,hf⟩
      exact ⟨.inr ⟨hv,fun h' => Bool.noConfusion (hf.symm.trans (h h'))⟩,hf⟩
    · rintro ⟨he|⟨hv,_⟩,hf⟩
      · exact Bool.noConfusion (hf.symm.trans (res he))
      exact ⟨hv,hf⟩
  · intro n
    rw [nextAt,Back.paid_after]
    split
    · rename_i he
      rw [← Back.Formed.closed hn n]
      apply trim_close hu
      · intro k h
        apply hc.paid
        change Back.Paid (nextAt L x w a₀ z) k
        rw [nextAt,Back.paid_after,if_pos he]
        exact h
      · intro k h
        rcases mem_union.mp h with h|h
        · have hres : z.1.result ∈ (nextAt L x w a₀ z).work := by
            change z.1.result ∈ z.1.work
            rw [P4.new_list]; simp
          exact ((mem_Icc.mp h).2.trans hs.sub.2).trans (ha'.bound _ hres)
        exact ha.good.paid_le (Back.sites_iff.mp h)
      intro k
      rw [mem_union,Back.sites_iff,Back.sites_iff,ht.paid]
      exact ⟨fun h => ⟨.inr h.1,h.2⟩,fun h =>
        ⟨h.1.resolve_left fun hk' => Bool.noConfusion (h.2.symm.trans (hk _ hk')),h.2⟩⟩
    exact ht.paid _
  · intro r
    rw [ht.att]
    have hy := (P21.Path.move_spec hm).2.2
    obtain ⟨_,_,_,rs,he,_⟩ := nw_update hy hy (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)
    constructor
    · exact fun h => ⟨(Back.att_after hm he r).mpr (.inl h.1),h.2⟩
    rintro ⟨hr,hf⟩
    exact ⟨(new_att hm ha' rfl r hr).resolve_right
      (fun h => Bool.noConfusion (hf.symm.trans (hk _ h))),hf⟩

theorem project_route {q : List (Path.Choice d)} (hu : Uniform L.block.g bs f)
    (ha : Track L p x w bs a₀ q)
    (hb : Reachable L p x w b₀) (hn : Formed L.block.g b₀) (ht : Trim f a₀ b₀) :
    ∃ q' ys, Route L.block.g b₀.work q' ys ∧
      scriptOf q' = (scriptOf q).filter (fun k => f k.1) ∧
      Reachable L p x w (finishAt L x w b₀ q') ∧
      Trim f (finishAt L x w a₀ q) (finishAt L x w b₀ q') := by
  induction q generalizing a₀ b₀ with
  | nil => exact ⟨[],_,.nil _,rfl,hb,ht⟩
  | cons z q ih =>
    obtain ⟨hz,htail⟩ := ha.head
    have hc := htail.start
    have hh := (ha.reach.back hz hc).2
    have hs := swept_span ha.reach.hd ha.reach.hg ha.reach.good.inv (branch_mem hz)
    have eq (n) (h : n ∈ P4.region z.1.hull) : f n = f z.1.word.s :=
      hu.interval (le_trans (by decide) ha.reach.hg) hh h (mem_Icc.mpr hs.hit)
    cases he : f z.1.word.s with
    | false =>
      have t := trim_skip hu ha.reach hb ht hn hz hc (fun n h => (eq n h).trans he)
      obtain ⟨u,ys,hr,hk,hb',ht'⟩ := ih htail hb hn t
      exact ⟨u,ys,hr,by simpa [scriptOf,he] using hk,hb',ht'⟩
    | true =>
      have hf := fun n h => (eq n h).trans he
      obtain ⟨z',hz',he'⟩ := move_trim ht ha.reach hb hz hf
      have t := trim_aligned hu ha.reach hb ht hz hc hf hz' he'
      obtain ⟨u,ys,hr,hk,hb',ht'⟩ := ih htail (hb.step hz') (hn.step _ _) t
      refine ⟨z' :: u,ys,.cons hz' hr,?_,hb',ht'⟩
      simp only [scriptOf,List.map_cons,List.filter_cons,← he'.word,← he'.events,he,ite_true]
      exact congrArg (List.cons _) hk


open private P22.K.m_pos from CritFPTAS.CA1V2_P22K_T
open private Back.prefixes_of_route Back.script_unique from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Order

theorem projected_tests {U V : List (D4.Block d)}
    (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal = .wall) (hall : OnlyWalls (U ++ V))
    (i : Gp L p x w (U ++ B :: V)) :
    let P := permanents x.P w
    let a := CA1V2J.start L p x P i.val.1.src
    let b := CA1V2J.start L p x P (SourceCut.mask (keep B) i.val.1).src
    let X := (support p.R i.val.1.src).filter (fun k => keep B k)
    let paid := paidWalls L.block.g x.t (P3.Cut.blockers x.t P) X a.fixed
    let s := (scriptOf i.val.2).filter (fun k => keep B k.1)
    words b.work = (words a.work).filter (fun v => keep B v.s) →
    b.walls = paid →
    Prefixes L.block.g b.work s ∧
    ∀ q ys, Route L.block.g b.work q ys → scriptOf q = s →
      U ++ V ∈ D4.group L.block.g
        {a with walls := (q.map Path.stamp).foldl (SourceCut.wallStep L.block.g x.t) paid} ys [] := by
  intro P a b X paid s hwords hpaid
  have hp : ∀ n ∈ insert 0 (insert x.t P), n ≤ x.t := by
    simp only [mem_insert]
    rintro n (rfl|rfl|hP)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w n hP
  have walls : OnlyWalls (U ++ B :: V) := by
    intro C hc
    simp only [List.mem_append,List.mem_cons] at hc
    rcases hc with hc|rfl|hc
    · exact hall _ (List.mem_append_left _ hc)
    · exact hk
    exact hall _ (List.mem_append_right _ hc)
  have ha : runAt L p x w i.val ∈ P3.layer L p x w (CA1V2J.rounds L p x P) :=
    Slice.final_mem i.property.1
  let θ : Fin x.t → Fin m := fun _ => ⟨0,P22.K.m_pos Q⟩
  obtain ⟨l,hl,_⟩ := P3.layer_replay Q L p x w θ _ ha
  have halloc := P7.Shuffle.allocate hd hr hg Q θ ha hl i.property.2
  have hc := P7.Shuffle.Allocation.covers_work halloc hd hr hg ha i.property.2
  have hreach : Reachable L p x w (runAt L p x w i.val) := ⟨hd,hr,hg,_,ha⟩
  obtain ⟨hu,finish⟩ := deletion hreach walls i.property.2
  obtain ⟨hv,ys,ht,hend⟩ := (Path.mem_indices L p x P).mp i.property.1
  have start_mem (r : P3.Cut.Recipe d x.t) (hv : r.Valid) :
      Reachable L p x w (CA1V2J.start L p x P r.src) := by
    refine ⟨hd,hr,hg,0,?_⟩
    simp only [P3.layer,Function.iterate_zero_apply]
    exact List.mem_map.mpr ⟨_,hv.mem,rfl⟩
  have tr : Track L p x w (U ++ B :: V) a i.val.2 :=
    ⟨start_mem _ hv,⟨_,rfl⟩,⟨_,ht,hend⟩,hc⟩
  have htrim : Trim (keep B) a b := trim_start hu (le_trans (by decide) hg) hp tr.start hwords hpaid
  have hb : Reachable L p x w b := start_mem _ (SourceCut.mask_valid _ hv)
  obtain ⟨q,zs,hq,he,hb',ht'⟩ := project_route hu tr hb ⟨_,rfl⟩ htrim
  refine ⟨?_,?_⟩
  · unfold s; rw [← he]; exact Back.prefixes_of_route hq
  intro u us hr' he'
  obtain ⟨hu,hus⟩ := Back.script_unique hq hr' (he.trans he'.symm)
  subst u us
  have hs := finish _ hb' ht'
  have hw : (finishAt L x w b q).work = zs := hq.work P
  let c := {a with walls := (q.map Path.stamp).foldl (SourceCut.wallStep L.block.g x.t) paid}
  have eq : (finishAt L x w b q).walls = c.walls :=
    (SourceCut.perform_data L.block.g P b q).2.2.2.trans
      (congrArg (fun v => (q.map Path.stamp).foldl (SourceCut.wallStep L.block.g x.t) v) hpaid)
  rw [hw,SourceCut.group_congr L.block.g eq] at hs
  exact hs

end CritFPTAS.CA1V2J.P22.K.A22.CX
end
