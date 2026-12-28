import CritFPTAS.CA1V2_P25_Walls

/-!
# CA-1 v2, P25. Charging receiving sites to the cost of a list

We count the sites before choosing arrows. An accepted arrow assignment
witnesses a bound on the cost, since wiring preserves the trajectory
and the record endpoints. The row projections below follow the case
analysis of P7_Address for issuing sites.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.Volume
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D4 P3
open private P5.in_product P5.group_proper P5.Before P5.Proper P5.shape_of_frame
  P5.Shape P5.Shape.first P5.Shape.last P5.Shape.cost P5.Shape.mark P5.terminal_local
  P5.pad_cost P5.wall_bounds P5.site_price P5.radius from CritFPTAS.CA1V2_P5

set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t g : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private theorem row_project (I : IRec d) (qs : List (Inc d)) :
    D4.rows (project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons a qs ih => simp [ih]


private theorem inputs_len (i : ℕ) (s : Fin d) (z : x.V) (e : x.V × x.V) (u : List (List ℕ))
    (h : (e,u) ∈ inputs x w i s z) : u.length ≤ 1 := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨a,_,h⟩ := List.mem_map.mp h
    cases h
    exact Nat.zero_le 1
  · obtain ⟨a,_,h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h
      · contradiction
      cases h
      exact le_rfl
    · contradiction

private theorem outputs_len (i : ℕ) (s : Fin d) (r : RowD) (hr : r ∈ outputs x w i s) :
    r.legs.length ≤ 2 := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp ha with rfl|ha
  · exact Nat.le_succ 1
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl|hu
  · exact Nat.le_succ 1
  obtain ⟨⟨e,t⟩,ht,he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  exact Nat.succ_le_succ (inputs_len x w i s _ e t ht)

private theorem alternatives_legs (dir : Bool) (N : ℕ) (r q : RowD)
    (h : q ∈ alternatives N dir r) : q.legs = r.legs := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> rfl
  · contradiction

private theorem terms_legs (s : Fin d) (dir : Bool) (g : ℕ) (r q : RowD)
    (h : q ∈ terms L x w s dir g r) : q.legs = r.legs ∧ q.traj = legsEdgeCount q := by
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨rfl,rfl⟩
  rcases List.mem_append.mp h with h|h
  · split at h
    · rcases List.mem_append.mp h with h|h
      · split at h
        · contradiction
        cases List.mem_singleton.mp h
        exact ⟨rfl,rfl⟩
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl <;> exact ⟨rfl,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,rfl⟩
    · rcases List.mem_cons.mp h with rfl|h
      · exact ⟨rfl,rfl⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,rfl⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl⟩


private def LeanRow (q : Inc d) : Prop := q.1.legs.length ≤ 2 ∧ q.1.traj = legsEdgeCount q.1

private theorem slot_legs (n i : ℕ) (a : Option (TieName d)) (s : Fin d) (q : Inc d)
    (h : q ∈ atSlot L x w n i a s) : LeanRow q := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hr
  obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp hv
  obtain ⟨h₁,h₂⟩ := terms_legs L x w _ _ _ _ _ hv'
  refine ⟨?_,h₂⟩
  change r.legs.length ≤ 2
  rw [h₁,alternatives_legs _ _ _ _ hu']
  rcases List.mem_cons.mp hu with rfl|hu
  · exact Nat.zero_le _
  exact outputs_len x w i s u hu

private theorem side_legs (a : Replay d x.t) (u : WWord d) (R : Role) (b : Side d)
    (q : Inc d) (h : q ∈ sideMenu L x w a u R b) : LeanRow q := by
  unfold sideMenu at h
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    exact slot_legs L x w _ _ _ _ _ hi
  · contradiction

private theorem terminal_legs (a : Replay d x.t)
    (s : Fin d) (l : List (Inc d)) (hl : l ∈ terminalRows L x w a s)
    (q : Inc d) (hq : q ∈ l) : LeanRow q := by
  unfold terminalRows at hl
  split at hl
  · simp at hl; simp [hl] at hq
  split at hl
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    cases List.mem_singleton.mp hq
    exact slot_legs L x w _ _ _ _ _ hb
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
    cases List.mem_singleton.mp hq
    exact side_legs L x w _ _ _ _ _ hz
  · obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hl
    obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hm
    split at he
    · cases he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl
      · exact side_legs L x w _ _ _ _ _ hr
      · exact side_legs L x w _ _ _ _ _ hz
    · contradiction
  · contradiction

private theorem frame_legs (a : Replay d x.t)
    (F : D4.Frame d x.t) (hf : F ∈ frames L p x w a)
    (q : Inc d) (hq : q ∈ D4.rows F.recd) : LeanRow q := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
  obtain ⟨front,hfront,hf⟩ := List.mem_flatMap.mp hs
  obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hf
  change q ∈ D4.rows (project _ (front ++ back)) at hq
  rw [row_project] at hq
  rcases List.mem_append.mp hq with hq|hq
  · unfold stopMenus at hfront
    obtain ⟨ij,_,hj⟩ := P5.in_product hfront hq
    simp only [stopped] at hj
    split at hj
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
      obtain ⟨h₁,h₂⟩ := terms_legs L x w _ _ _ _ _ hr
      refine ⟨?_,h₂⟩
      change r.legs.length ≤ 2
      rw [h₁]
      exact Nat.zero_le _
    · contradiction
  · exact terminal_legs L x w _ _ _ hback _ hq

private theorem row_sum (qs : List (Inc d)) (h : ∀ q ∈ qs, LeanRow q) :
    (qs.map rowUnits).sum ≤ 4 * (qs.length + (qs.map (fun q => q.1.kappa)).sum) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨h₁,h₂⟩ := h _ List.mem_cons_self
    have hk : legsEdgeCount q.1 ≤ q.1.kappa := by rw [← h₂,RowD.kappa]; omega
    have ht := ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons,List.map_cons,List.sum_cons,rowUnits]
    omega

/-! ### Marks of the closing word and the first stopped word -/

private def Pivots (ws : List (WWord d)) := ∀ v ∈ ws, v.s ≤ v.st.cdPiv.getD 0

private def Aligned (b : Block d) :=
  Pivots b.stretch ∧ ∀ u, b.terminal = .wd u → u.st.cdPiv.getD u.s ≤ u.e

private theorem pivot_bounds (u : WWord d) (hp : u.StPos) (hu : u.s ≤ u.e) :
    (u.st.cdPiv.isSome → u.s ≤ u.st.cdPiv.getD 0) ∧ u.st.cdPiv.getD u.s ≤ u.e := by
  unfold WWord.StPos at hp
  cases he : u.st <;> simp_all [WSt.cdPiv]


private theorem aligned {a : Replay d t} (ha : SC.Phi.Inv g a.work)
    {ys : List (Item d)} (hs : ys ⊆ a.work)
    {ws : List (WWord d)} (hw : Pivots ws) :
    ∀ bs ∈ group g a ys ws, ∀ b ∈ bs, Aligned b := by
  induction ys generalizing ws with
  | nil => rw [group]; split <;> simp
  | cons y ys ih =>
    have hsub : ys ⊆ a.work := fun _ hy => hs (List.mem_cons_of_mem _ hy)
    have hrest := ih hsub (ws := []) (by simp [Pivots])
    cases y with
    | ob lo hi att =>
      intro bs hbs b hb
      rw [group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hb|hb
      · unfold wallBlocks at hb
        split at hb
        · contradiction
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ⟨hw, fun _ he => by cases he⟩
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
        exact ⟨by simp [Pivots], fun _ he => by cases he⟩
      · exact hrest l hl b hb
    | wd v =>
      have hv : Item.wd v ∈ a.work := hs (List.mem_cons_self ..)
      obtain ⟨hleft,hright⟩ := pivot_bounds v (ha.pos v (mem_words hv)).2 (ha.lohi _ hv)
      have hclose : ∀ bs ∈ (group g a ys []).map (⟨ws, .wd v⟩ :: ·),
          ∀ b ∈ bs, Aligned b := by
        intro bs hbs b hb
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
        rcases List.mem_cons.mp hb with rfl|hb
        · refine ⟨hw,?_⟩
          intro u he
          change Item.wd v = Item.wd u at he
          cases he
          exact hright
        · exact hrest l hl b hb
      rw [group]
      split
      · simp
      split
      · rename_i hcd
        have hnext : Pivots (ws ++ [v]) := by
          intro u hu
          rcases List.mem_append.mp hu with h|h
          · exact hw u h
          cases List.mem_singleton.mp h
          exact hleft hcd
        intro bs hbs
        exact (List.mem_append.mp hbs).elim (hclose bs) (ih hsub hnext bs)
      · exact hclose

private theorem stretch_eq (g R : ℕ) (a : Replay d t) (b : Block d) :
    stretch (restrictTo g R a b) = b.stretch := by
  change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
  rw [List.dropLast_concat]
  unfold SC.Phi.words
  simp [List.filterMap_map]


private theorem front_le {a : Replay d t} {B : Block d} {R : ℕ} (s : Fin d)
    (qs : List (Inc d)) (hp : P5.Proper g a B) (hi : Aligned B) :
    frontUnits (project (skeleton R (restrictTo g R a B) s) qs) ≤ 2 * spanUnits B.span := by
  have he : D4.mark B.terminal ≤ B.span.2 := by
    change D4.mark B.terminal ≤ B.terminal.hi
    have h₁ := hp.2
    cases ht : B.terminal with
    | wd u => exact hi.2 u ht
    | ob lo hi att =>
      rw [ht] at h₁
      obtain ⟨l,r,k,hz⟩ := h₁
      exact (P5.wall_bounds hz).2.1
  have hv := hi.1
  simp only [frontUnits,project,skeleton,stretch_eq,P5.terminal_local]
  cases hst : B.stretch with
  | nil => simp
  | cons u us =>
    rw [hst] at hv
    have hi := hv u List.mem_cons_self
    have hb : B.span.1 = u.s := by simp [Block.span,hst]
    simp only [List.map_cons,spanUnits,hb]
    omega

private theorem frame_shape {a : Replay d x.t} {B : Block d} {F : Frame d x.t}
    (hf : F ∈ frames L p x w (restrictTo L.block.g p.R a B))
    (hp : P5.Proper L.block.g a B) (hi : Aligned B) :
    F.hist = restrictTo L.block.g p.R a B ∧
    frontUnits F.recd ≤ 2 * spanUnits B.span ∧ F.recd.base.term.s = B.terminal.lo ∧
    F.recd.base.term.e = B.terminal.hi := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
  obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp hs
  obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
  refine ⟨rfl,front_le s _ hp hi,?_⟩
  simp only [project,skeleton,P5.terminal_local]
  cases B.terminal <;> exact ⟨rfl,rfl⟩

/-! ### The arrow menu leaves both sizes unchanged -/

private theorem arrows_keep (ds : List (Declaration x.V)) (rs : List (Inc d))
    (q r : Inc d) (hr : r ∈ arrows x w ds rs q) : r.1.kappa = q.1.kappa ∧ rowUnits r = rowUnits q := by
  unfold arrows at hr
  split at hr
  · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
    unfold matchInput at ha
    obtain ⟨⟨b,e⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨u,c⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    exact ⟨rfl,rfl⟩
  split at hr
  · split at hr
    · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
      unfold land at ha
      obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨f,n⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      exact ⟨rfl,rfl⟩
    · contradiction
  cases List.mem_singleton.mp hr
  exact ⟨rfl,rfl⟩



private abbrev fee (q : Inc d) := q.1.kappa

private theorem keep {ds : List (Declaration x.V)} {rs : List (Inc d)}
    {us vs : List (Inc d)} (hv : vs ∈ D4.product (us.map (arrows x w ds rs))) :
    vs.length = us.length ∧ vs.map fee = us.map fee ∧ vs.map rowUnits = us.map rowUnits := by
  induction us generalizing vs with
  | nil =>
    simp only [List.map_nil,D4.product,List.mem_singleton] at hv
    simp [hv]
  | cons u us ih =>
    rw [List.map_cons,D4.product] at hv
    obtain ⟨v,hm,h⟩ := List.mem_flatMap.mp hv
    obtain ⟨vs,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨hk,hu⟩ := arrows_keep x w ds rs u v hm
    obtain ⟨hl,h₁,h₂⟩ := ih hs
    have he : fee v = fee u := hk
    simp only [List.length_cons,List.map_cons,hl,he,h₁,hu,h₂,true_and]

private theorem wired_units {ds : List (Declaration x.V)} {rs : List (Inc d)}
    {F G : Frame d x.t} (hg : G ∈ D4.wire x w ds rs F) :
    units G.hist G.recd = units F.hist F.recd := by
  obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp hg
  have he := (keep x w hv).2.2
  simp only [units,terminalUnits,row_project,he]
  rfl

/-- Each stop or ordinary row uses one extra site in addition to its
trajectory. The second bound includes all declarations of the frame. -/
private theorem bounds (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hsite : L.block.g + 4 * (2 * P5.radius L.block.g + 1) ≤ L.site)
    {v : Word d x.t} {a : Replay d x.t} {n : ℕ} (ha : a ∈ layer L p x v n)
    {bs : List (Block d)} (hbs : bs ∈ group L.block.g a a.work [])
    {B : Block d} (hb : B ∈ bs) {F : Frame d x.t}
    (hf : F ∈ frames L p x w (restrictTo L.block.g p.R a B))
    {ds : List (Declaration x.V)} {rs : List (Inc d)} {G : Frame d x.t}
    (hwire : G ∈ D4.wire x w ds rs F) (ms : List (Inc d)) :
    let c := (D4.emit L x w ms G).cost
    (D4.rows F.recd).length + ((D4.rows F.recd).map fee).sum ≤ c ∧
    units F.hist F.recd ≤ (4*L.site + 4) * c := by
  have hv := (layer_valid p x L v hr hg ha).1
  have hP := P5.group_proper (Barrier.all_gaps hv.gap hv.lohi) hv.lohi
    (by simp [P5.Before]) bs hbs B hb
  have hI := aligned hv (List.Subset.refl a.work) (by simp [Pivots]) bs hbs B hb
  obtain ⟨hh,hfront,hs,he⟩ := frame_shape L p x w hf hP hI
  obtain ⟨vs,hv',rfl⟩ := List.mem_map.mp hwire
  obtain ⟨hlen,hfee,_⟩ := keep x w hv'
  let I := D4.emit L x w ms {F with recd := project F.recd.base vs}
  have hshape := P5.shape_of_frame p x L w a B vs ms hf
  have hm : (D4.rows F.recd).length + ((D4.rows F.recd).map fee).sum ≤ I.cost := by
    rw [← hlen,← hfee]
    have hrow : I.recd.base.rows = vs.map Prod.fst := rfl
    have h₁ : vs.length + (vs.map fee).sum =
        I.recd.base.rows.length + (I.recd.base.rows.map RowD.kappa).sum := by
      rw [hrow,List.length_map,List.map_map]
      rfl
    rw [h₁]
    change _ ≤ I.recd.base.cost L.block.toV1
    unfold IRec.cost
    omega
  refine ⟨hm,?_⟩
  have hpad : spanUnits B.span ≤ L.site * I.cost := by
    refine le_trans ?_ (P5.pad_cost p x L v hr hg hsite ha hP hshape).2
    rw [IRec.pad,P5.Shape.first hshape,P5.Shape.last hshape,padIv,Nat.card_Icc]
    change B.span.2+1-B.span.1 ≤ B.span.2+L.block.g-ell0+1-(B.span.1-ell0)
    unfold ell0
    omega
  have hstart := hP.1
  have hspan : B.span.2 = B.terminal.hi := rfl
  change units F.hist F.recd ≤ (4*L.site + 4) * I.cost
  rw [units,hh,P5.terminal_local,Nat.add_mul,Nat.mul_assoc]
  cases ht : B.terminal with
  | wd u =>
    have hrw := (row_sum _ (frame_legs L p x w _ _ hf)).trans (Nat.mul_le_mul_left 4 hm)
    have ht' : F.recd.base.term.e+1-F.recd.base.term.s ≤ spanUnits B.span := by
      rw [he,hs,spanUnits,hspan]
      omega
    change frontUnits F.recd + terminalUnits F.recd ≤ _
    unfold terminalUnits
    omega
  | ob lo hi att =>
    have hw := wall_bound_of_group L p x v hr hg ha hbs hb ht
    have hs' : spanUnits (lo,hi) ≤ spanUnits B.span := by
      rw [ht] at hstart hspan
      change B.span.1 ≤ lo at hstart
      change B.span.2 = hi at hspan
      change hi+1-lo ≤ B.span.2+1-B.span.1
      omega
    change frontUnits F.recd + wallUnits (restrictTo L.block.g p.R a B) att ≤ _
    omega

private theorem costs (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hsite : L.block.g + 4 * (2 * P5.radius L.block.g + 1) ≤ L.site)
    {a : Replay d x.t} {n : ℕ} (ha : a ∈ layer L p x w n)
    {bs : List (Block d)} (hbs : bs ∈ group L.block.g a a.work [])
    (fs : List (Frame d x.t))
    (hfs : ∀ F ∈ fs, ∃ B ∈ bs, F ∈ frames L p x w (restrictTo L.block.g p.R a B))
    {ds : List (Declaration x.V)} {rs : List (Inc d)} {gs : List (Frame d x.t)}
    (hw : gs ∈ D4.product (fs.map (D4.wire x w ds rs))) (ms : List (Inc d)) :
    let c := D8.zGrade (gs.map (D4.emit L x w ms))
    (allRows x fs).length ≤ c ∧ size fs ≤ (4*L.site+4) * c := by
  induction fs generalizing gs with
  | nil =>
    simp only [List.map_nil,D4.product,List.mem_singleton] at hw
    simp [hw,allRows,size,D8.zGrade]
  | cons F fs ih =>
    rw [List.map_cons,D4.product] at hw
    obtain ⟨G,hG,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨gs,hgs,rfl⟩ := List.mem_map.mp h
    obtain ⟨B,hB,hF⟩ := hfs _ List.mem_cons_self
    obtain ⟨hf,hs⟩ := bounds L p x w hr hg hsite (v := w) ha hbs hB hF hG ms
    obtain ⟨ht,ht'⟩ := ih (fun _ h => hfs _ (List.mem_cons_of_mem _ h)) hgs
    simp only [allRows,List.flatMap_cons,List.length_append,size,List.map_cons,List.sum_cons,
      D8.zGrade,Nat.mul_add]
    exact ⟨Nat.add_le_add ((Nat.le_add_right _ _).trans hf) ht, Nat.add_le_add hs ht'⟩

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem active_size (hr : 1 ≤ p.R) (U : Finset x.V) (q : ℕ) (fs : List (Frame d x.t))
    (hf : fs ∈ activeFrames L₀ p x w U q) :
    (allRows x fs).length ≤ q ∧ size fs ≤ (4*(L₀).site+4) * q := by
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε)
    unfold D0.gap
    omega
  obtain ⟨a,ha,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨bs,hbs,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨hfs,he⟩ := List.mem_filter.mp hf
  obtain ⟨c,hw,hc⟩ := List.any_eq_true.mp he
  simp only [test,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  obtain ⟨gs,hgs,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    have hs := costs L₀ p x w hr hg (P5.site_price d (D0.small hd ε))
      (n := rounds L₀ p x (permanents x.P w)) ha hbs fs ?_ hgs (matrix gs)
    · exact ⟨hs.1.trans hc.1.1.2.1,hs.2.trans (Nat.mul_le_mul_left _ hc.1.1.2.1)⟩
    · intro F hF
      obtain ⟨a',ha',hf⟩ := P5.in_product hfs hF
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha'
      exact ⟨B,hB,hf⟩
  · contradiction

/-- A part may originate in a replay on another path. As in P5.part_shape,
the endpoints come from that replay, the legs from the decorating path. -/
theorem part_units (hr : 1 ≤ p.R) {I : Part d x.t} (hm : I ∈ parts L₀ p x) :
    units I.hist I.recd ≤ (4*(L₀).site+4)*I.cost := by
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε)
    unfold D0.gap
    omega
  classical
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hm
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  let n := rounds L₀ p x (permanents x.P v)
  unfold split at hc
  split at hc
  · simp at hc
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨a',ha',hF⟩ := P5.in_product hfs hF
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha'
    change units G.hist G.recd ≤ _
    rw [wired_units x w hG]
    exact (bounds L₀ p x w hr hg (P5.site_price d (D0.small hd ε))
      (v := v) (n := n) ha hbs hB hF hG (D4.matrix wired)).2
  · contradiction

def coverBase :=
  let K := D6.Grid L₀ p x
  SCAn.A20.a20C K.ε0 * Real.exp (K.ε0 * (((4*(L₀).site+4) * cap d (L₀).block.Dc : ℕ) : ℝ))

theorem cover_pow (hr : 1 ≤ p.R) {I : Part d x.t} (hm : I ∈ parts L₀ p x)
    (hc : I.cost = I.recd.base.cost (L₀).block.toV1) :
    coverPrice L₀ p x w I ≤ coverBase p x hd Q ε h ^ I.cost := by
  have he := eps0_pos p x hd Q ε h
  have hs := part_units p x hd Q ε h hr hm
  have hlen : I.recd.base.rows.length ≤ I.cost := by rw [hc,IRec.cost]; omega
  refine (coverPrice_bound L₀ p x w hd (Nat.succ_pos _) I he).trans ?_
  unfold coverBase
  dsimp only
  rw [mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul (pow_le_pow_right₀ (SCAn.A20.one_le_a20C he) hlen) _
    (Real.exp_pos _).le (pow_nonneg (SCAn.A20.a20C_pos he).le _)
  apply Real.exp_le_exp.mpr
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hs)) he.le) ?_
  push_cast
  exact le_of_eq (by ring)

end CritFPTAS.CA1V2J.P25.Volume
end
