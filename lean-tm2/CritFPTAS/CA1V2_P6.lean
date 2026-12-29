import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D5
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P3_Replay

/-!
# CA-1 v2, P6. Grid order and implicit declarations

CA1V2JSelected.lean:71–85 and cover.md:19–43. The grid counts entire
splits, including rejected ones. For the volume estimate we use the
invariant of the replay that generated the part. This precedes all
compatibility checks. The assembly interfaces retain the inputs h_paid
and h_graded from P5, though the estimates also hold independently.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
variable {d m t : ℕ}

section Grid
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (M20 L₀ p x)

/-- Preserve the smooth density and promotion data while updating the A20 order
(CA1V2JN_prices.lean:12–22, CA1V2_D0.lean:377–391). -/
private theorem tune_ok : (tune L₀ p x M₀).Ok := by
  have hy := D0.small_pos hd h
  have ha : 0 < (L₀).block.ε0 := div_pos hy (mul_pos (by norm_num) (D0.tagPrice_pos hd _))
  obtain ⟨_,_,_,he,_,hg,hh,hi,hj,hk,hl,hm,hn,_,_⟩ :=
    ConcreteCA1.L.K2TrueAt_ok hd (D0.early_pos hd h)
  exact ⟨⟨le_max_left _ _, Nat.lt_of_succ_le (le_max_right _ _), Nat.succ_pos _, le_rfl, ha⟩,
    (show 1 ≤ 8 by decide).trans (le_max_left _ _), le_rfl, he, hy, hg, hh, hi, hj, hk, hl, hm, hn,
    ConcreteCA1.L.M20At_spec ha _ (le_max_right _ _), le_rfl⟩

/-- Each declaration contributes at most one use of any given tag (cover.md:41–43). -/
theorem P6.grid :
    tune L₀ p x M₀ = {(L₀).block with Hc := H p x, M20 := M₀} ∧
    (tune L₀ p x M₀).Ok ∧ 1 ≤ M₀ ∧
    ∀ w : Word d x.t, ∀ a ∈ finals L₀ p x (permanents x.P w), ∀ c ∈ split L₀ p x a,
      (c.flatMap (tags L₀ x w)).length ≤ M₀ ∧
      ∀ e ∈ c.flatMap (tags L₀ x w), Disjoint e.1 e.2 := by
  refine ⟨rfl, tune_ok hd Q ε h p x, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro w a ha c hc
  have hcount := D5.le_preGridMax L₀ p x
    (fun v l => (l.flatMap (tags L₀ x v)).length) w ha hc
  refine ⟨hcount.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro e he
  obtain ⟨I, _, hI⟩ := List.mem_flatMap.mp he
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hI
  exact Finset.disjoint_sdiff

end Grid

namespace P6
open D4
set_option maxHeartbeats 1000000

/-! ## Geometry before compatibility (CA1V2_D4.lean:73–85,196–207) -/

private def firstSite (ws : List (WWord d)) (u : WWord d) : ℕ :=
  (ws.head?.map fun v => v.s).getD u.s

private def Before (ws : List (WWord d)) (ys : List (Item d)) : Prop :=
  (∀ u, Item.wd u ∈ ys → firstSite ws u + ws.length ≤ u.s) ∧
  ∀ v ∈ ws, v.s ≤ v.st.cdPiv.getD 0

private theorem before_nil (ys : List (Item d)) : Before [] ys :=
  ⟨fun _ _ => le_rfl, by simp⟩

private theorem pivot_bounds (u : WWord d) (hp : u.StPos) (hu : u.s ≤ u.e) :
    (u.st.cdPiv.isSome → u.s ≤ u.st.cdPiv.getD 0) ∧ u.st.cdPiv.getD u.s ≤ u.e := by
  unfold WWord.StPos at hp
  cases he : u.st <;> simp_all [WSt.cdPiv]

private def Good (b : Block d) : Prop :=
  ∀ u, b.terminal = .wd u →
    Before b.stretch [.wd u] ∧ u.s ≤ u.e ∧ u.st.cdPiv.getD u.s ≤ u.e

private theorem wall_good (g : ℕ) (a : Replay d t) (lo hi : ℕ)
    (att : List (SC.Phi.Rec d)) (ws : List (WWord d)) :
    ∀ b ∈ wallBlocks g a lo hi att ws, Good b := by
  unfold wallBlocks
  split
  · simp
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · intro u he
      cases he
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb
      intro u he
      cases he

/-- Pending directions occupy distinct sites before the closing word (cover.md:11). -/
private theorem group_good {g : ℕ} {a : Replay d t} (ha : SC.Phi.Inv g a.work)
    {ys : List (Item d)} (hs : ys ⊆ a.work)
    (hp : ys.Pairwise fun u v => u.hi + g < v.lo)
    {ws : List (WWord d)} (hw : Before ws ys) :
    ∀ bs ∈ group g a ys ws, ∀ b ∈ bs, Good b := by
  induction ys generalizing ws with
  | nil =>
    simp only [group]
    split <;> simp
  | cons y ys ih =>
    have hsub : ys ⊆ a.work := fun _ hy => hs (List.mem_cons_of_mem _ hy)
    obtain ⟨hgap,hpair⟩ := List.pairwise_cons.mp hp
    have hrest := ih hsub hpair (before_nil ys)
    cases y with
    | ob lo hi att =>
      intro bs hbs b hb
      rw [group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hb | hb
      · exact wall_good _ _ _ _ _ _ b hb
      · exact hrest l hl b hb
    | wd v =>
      have hv : Item.wd v ∈ a.work := hs (List.mem_cons_self ..)
      have hve : v.s ≤ v.e := ha.lohi _ hv
      obtain ⟨hleft,hright⟩ := pivot_bounds v (ha.pos v (mem_words hv)).2 hve
      have hlen := hw.1 v (List.mem_cons_self ..)
      have hclose : ∀ bs ∈ (group g a ys []).map (⟨ws, .wd v⟩ :: ·),
          ∀ b ∈ bs, Good b := by
        intro bs hbs b hb
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
        rcases List.mem_cons.mp hb with rfl | hb
        · intro u he
          change Item.wd v = Item.wd u at he
          cases he
          exact ⟨⟨fun u hu => by cases List.mem_singleton.mp hu; exact hlen, hw.2⟩,hve,hright⟩
        · exact hrest l hl b hb
      rw [group]
      split
      · simp
      split
      · rename_i hcd
        have hnext : Before (ws ++ [v]) ys := by
          constructor
          · intro u hu
            have hgu : v.e + g < u.s := hgap _ hu
            have he : firstSite (ws ++ [v]) u = firstSite ws v := by cases ws <;> rfl
            rw [he, List.length_append, List.length_singleton]
            omega
          · intro u hu
            rcases List.mem_append.mp hu with h | h
            · exact hw.2 u h
            · rw [List.mem_singleton] at h
              exact h.symm ▸ hleft hcd
        intro bs hbs
        exact (List.mem_append.mp hbs).elim (hclose bs) (ih hsub hpair hnext bs)
      · exact hclose

private theorem stretch_eq (g R : ℕ) (a : Replay d t) (b : Block d) :
    stretch (restrictTo g R a b) = b.stretch := by
  change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
  rw [List.dropLast_concat]
  unfold SC.Phi.words
  simp [List.filterMap_map]

private theorem terminal_eq (g R : ℕ) (a : Replay d t) (b : Block d) :
    terminal (restrictTo g R a b) = b.terminal := by
  change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
  simp

private structure Geometry (a : Replay d t) (I : IRec d) : Prop where
  free : ∃ u, terminal a = .wd u
  before : I.first + I.strPiv.length ≤ I.term.s
  order : I.term.s ≤ I.term.e
  endpoint : I.tmark ≤ I.term.e
  start : ∀ i is, I.strPiv = i :: is → I.first ≤ i
  count : I.rows.length ≤ I.strPiv.length + 2

private theorem skeleton_geometry {g R : ℕ} {a : Replay d t} {b : Block d} (hb : Good b)
    (s : Fin d) (hk : (skeleton R (restrictTo g R a b) s).tkind ≠ .wall) :
    Geometry (restrictTo g R a b) (skeleton R (restrictTo g R a b) s) := by
  change D4.kind (terminal _) ≠ .wall at hk
  rw [terminal_eq] at hk
  cases ht : b.terminal with
  | ob => simp [ht,D4.kind] at hk
  | wd u =>
    obtain ⟨hw,hu,hj⟩ := hb u ht
    have hs := hw.1 u (List.mem_singleton_self _)
    have hfirst : (skeleton R (restrictTo g R a b) s).first = firstSite b.stretch u := by
      simp only [IRec.first, skeleton, terminal_eq, stretch_eq, ht, termRec]
      cases b.stretch <;> rfl
    constructor
    · exact ⟨u,(terminal_eq ..).trans ht⟩
    · rw [hfirst]
      simpa only [skeleton,stretch_eq,terminal_eq,ht,termRec,List.length_map] using hs
    · simpa only [skeleton,terminal_eq,ht,termRec] using hu
    · simpa only [skeleton,terminal_eq,ht,D4.mark,termRec] using hj
    · intro i is hi
      rw [hfirst]
      simp only [skeleton, stretch_eq] at hi
      cases hws : b.stretch with
      | nil => simp [hws] at hi
      | cons v vs =>
        have hv := hw.2 v (by simp [hws])
        simp only [hws,List.map_cons,List.cons.injEq] at hi
        exact hi.1 ▸ hv
    · exact Nat.zero_le _

/-! ## Row counts through the two menu products (CA1V2_D4.lean:389–425,589–593) -/

private theorem product_spec {α : Type} {menus : List (List α)} {l : List α}
    (h : l ∈ D4.product menus) :
    l.length = menus.length ∧ ∀ z ∈ l, ∃ s ∈ menus, z ∈ s := by
  induction menus generalizing l with
  | nil => simp [D4.product] at h; simp [h]
  | cons s ss ih =>
    rw [D4.product] at h
    obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hl,he⟩ := ih hr
    refine ⟨by rw [List.length_cons,List.length_cons,hl], ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨s,List.mem_cons_self ..,hy⟩
    · obtain ⟨u,hu,hz⟩ := he z hz
      exact ⟨u,List.mem_cons_of_mem _ hu,hz⟩

private theorem product_origin {α β : Type} {f : α → List β}
    {xs : List α} {ys : List β} (h : ys ∈ D4.product (xs.map f)) {y : β} (hy : y ∈ ys) :
    ∃ a ∈ xs, y ∈ f a := by
  obtain ⟨s,hs,hy⟩ := (product_spec h).2 y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact ⟨a,ha,hy⟩

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

private theorem terminal_count {a : Replay d x.t} {s : Fin d} {l : List (Inc d)}
    (hl : l ∈ terminalRows L x w a s) : l.length ≤ 2 := by
  unfold terminalRows at hl
  split at hl
  · simp at hl; simp [hl]
  · split at hl
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
      simp
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
      simp
    · obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hl
      obtain ⟨q,_,he⟩ := List.mem_filterMap.mp hr
      split at he
      · cases he
        simp
      · contradiction
    · simp at hl

private def FrameOK (F : Frame d t) : Prop :=
  F.recd.base.tkind ≠ .wall → Geometry F.hist F.recd.base

private theorem frames_ok {a : Replay d x.t} {b : Block d} (hb : Good b)
    {F : Frame d x.t} (hf : F ∈ frames L p x w (restrictTo L.block.g p.R a b)) :
    FrameOK F := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
  obtain ⟨front,hfront,hf⟩ := List.mem_flatMap.mp hs
  obtain ⟨back,hback,rfl⟩ := List.mem_map.mp hf
  intro hk
  have hg := skeleton_geometry (a := a) (g := L.block.g) (R := p.R) hb s hk
  refine ⟨hg.free,hg.before,hg.order,hg.endpoint,hg.start,?_⟩
  have hu := (product_spec hfront).1
  have hv := terminal_count hback
  simp only [stopMenus,List.length_map,List.length_zip] at hu
  simp only [project,List.length_map,List.length_append]
  omega

private theorem wire_ok {ds : List (Declaration x.V)} {rs : List (Inc d)}
    {F G : Frame d x.t} (hf : FrameOK F) (h : G ∈ wire x w ds rs F) : FrameOK G := by
  obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp h
  intro hk
  have hg := hf hk
  refine ⟨hg.free,hg.before,hg.order,hg.endpoint,hg.start,?_⟩
  have hu := (product_spec hqs).1
  simp only [D4.rows,List.length_map,List.length_zip] at hu
  simp only [project,List.length_map,hu]
  exact (min_le_left _ _).trans hg.count

private theorem decorate_geometry {hs : List (Replay d x.t)}
    (hframes : ∀ a ∈ hs, ∀ F ∈ frames L p x w a, FrameOK F)
    {c : List (Part d x.t)} (hc : c ∈ decorate L p x w hs)
    {I : Part d x.t} (hi : I ∈ c) (hk : I.recd.base.tkind ≠ .wall) :
    Geometry I.hist I.recd.base := by
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := product_origin hwire hG
    obtain ⟨a,ha,hF⟩ := product_origin hfs hF
    have hg := wire_ok (hframes a ha F hF) hG hk
    exact ⟨hg.free,hg.before,hg.order,hg.endpoint,hg.start,hg.count⟩
  · contradiction

private theorem split_geometry {a : Replay d x.t} {c : List (Part d x.t)}
    {I : Part d x.t} (hInv : Inv L.block.g a.work)
    (hc : c ∈ split L p x a) (hi : I ∈ c) (hk : I.recd.base.implicitShape = true) :
    Geometry I.hist I.recd.base := by
  classical
  unfold split at hc
  split at hc
  · simp at hc
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
  refine decorate_geometry ?_ (List.mem_toFinset.mp hw) hi (ne_wall_of_implicitShape hk)
  intro r hr F hf
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  exact frames_ok (group_good hInv (List.Subset.refl _) (P3.separated hInv.gap hInv.lohi)
    (before_nil _) bs hbs b hb) hf

private theorem part_geometry (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {I : Part d x.t}
    (hi : I ∈ parts L p x) (hk : I.recd.base.implicitShape = true) :
    Geometry I.hist I.recd.base := by
  classical
  obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  have hInv := (P3.layer_valid p x L v (n := rounds L p x (permanents x.P v)) hr hg ha).1
  exact split_geometry hInv hc hi hk

/-! ## Physical tags in a face (cover.md:27–32)

Use the closed ball estimate underlying SCCoverN_strSet_card.lean:12–42
on each consecutive link. A cap for one face also covers radius-one
stars. The union inside a declaration can only reduce the count.
-/

private def cap (d r : ℕ) : ℕ := 3 * (d+2) * d^r

private theorem cap_ge (hd : 2 ≤ d) {r k : ℕ} (hk : k ≤ r) :
    2 * (3 * d^k) ≤ cap d r := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hk)

private theorem star_card (x : Instc d) (hd : 2 ≤ d) {r : ℕ} (hr : 1 ≤ r) (y : x.V) :
    (physicalSet (SC.Cover.declBalls x.P.GS 1 [y])).card ≤ cap d r := by
  refine card_image_le.trans ?_
  simp only [SC.Cover.declBalls, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    singleton_biUnion]
  have h := SCArms.N.geo_cnt_ball_card hd (fun z => x.P.GS_degree_le z) y 1
  exact h.trans ((by omega : 3 * d^1 ≤ 2 * (3 * d^1)).trans (cap_ge hd hr))

private theorem link_card (x : Instc d) (hd : 2 ≤ d) (r : ℕ) (v : ℕ → x.V) (i : ℕ) :
    (physicalSet (SC.Cover.strSet x.P.GS (r-1) v i (i+1))).card ≤ cap d r := by
  classical
  let ball := fun k => SCArms.N.geo_cnt_ball x.P.GS (v k) (r-1)
  have hsub : SC.Cover.strSet x.P.GS (r-1) v i (i+1) ⊆ (Icc i (i+1)).biUnion ball := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hk
      refine mem_biUnion.mpr ⟨i + 1*j, mem_Icc.mpr ⟨?_,?_⟩, SCArms.N.geo_cnt_mem_ball.mpr ?_⟩
      · omega
      · omega
      · rw [SimpleGraph.edist_self]
        exact bot_le
    · obtain ⟨k,hk,hy⟩ := mem_biUnion.mp h
      obtain ⟨_,p,_,hlen,_⟩ := mem_filter.mp hy
      obtain ⟨hl,hu⟩ := mem_Ico.mp hk
      refine mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hl,hu.le⟩,SCArms.N.geo_cnt_mem_ball.mpr ?_⟩
      exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hlen)
  have hb := card_biUnion_le_card_mul (Icc i (i+1)) ball (3 * d^(r-1))
    (fun k _ => SCArms.N.geo_cnt_ball_card hd (fun z => x.P.GS_degree_le z) (v k) (r-1))
  rw [Nat.card_Icc, show i + 1 + 1 - i = 2 by omega] at hb
  exact card_image_le.trans ((card_le_card hsub).trans (hb.trans (cap_ge hd (Nat.sub_le _ _))))

private def Fits {V : Type} (C n : ℕ) (fs : List (Face V)) : Prop :=
  fs.length ≤ n ∧ ∀ f ∈ fs, f.tags.card ≤ C

private theorem Fits.append {V : Type} {C n k : ℕ} {fs gs : List (Face V)}
    (hf : Fits C n fs) (hg : Fits C k gs) : Fits C (n+k) (fs ++ gs) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add hf.1 hg.1, ?_⟩
  intro f h
  exact (List.mem_append.mp h).elim (hf.2 f) (hg.2 f)

private theorem Fits.weaken {V : Type} {C n k : ℕ} {fs : List (Face V)}
    (hf : Fits C n fs) (hn : n ≤ k) : Fits C k fs := ⟨hf.1.trans hn,hf.2⟩

private theorem Fits.card {V : Type} [DecidableEq V] {C n : ℕ} {D : Declaration V}
    (hf : Fits C n D.faces) : D.tags.2.card ≤ n * C := by
  refine (card_le_card sdiff_subset).trans ?_
  unfold Declaration.whole
  refine (card_biUnion_le_card_mul _ _ C ?_).trans (Nat.mul_le_mul_right C ?_)
  · intro S hS
    obtain ⟨f,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    exact hf.2 f hm
  · exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hf.1)

private theorem stretch_fit (hd : 2 ≤ d) (L : Plan d) (x : Instc d) (w : Word d x.t)
    (rcv : Option ℕ) (i j : ℕ) :
    Fits (cap d L.block.Dc) (2 * (j+1-i)) (stretchFaces L x w rcv i j) := by
  unfold stretchFaces
  constructor
  · simp only [List.length_append,List.length_map,List.length_range']
    omega
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      refine card_image_le.trans ?_
      rw [card_singleton]
      have hd0 : 0 < d := by omega
      exact Nat.succ_le_of_lt (by unfold cap; positivity)
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact link_card x hd _ _ k

private theorem stars_fit (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t)
    {r : ℕ} (hr : 1 ≤ r) (rcv : Option ℕ) (i j : ℕ) :
    Fits (cap d r) (j+1-i) (stars x w rcv (i,j)) := by
  refine ⟨by simp [stars],?_⟩
  intro f hf
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
  exact star_card x hd hr _

private theorem rows_fit (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    (x : Instc d) (w : Word d x.t) (rs : List (Inc d))
    (hs : ∀ q ∈ rs, q.1.isStatic = true) :
    Fits (cap d L.block.Dc) rs.length (rs.flatMap (rowFaces L x w)) := by
  induction rs with
  | nil => simp [Fits]
  | cons q qs ih =>
    have hq := hs q (List.mem_cons_self ..)
    simp only [RowD.isStatic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
    have hf : Fits (cap d L.block.Dc) 1 (rowFaces L x w q) := by
      rcases hq.2 with hc | hc
      · simp only [rowFaces,hc]
        refine ⟨le_rfl,?_⟩
        intro f h
        cases List.mem_singleton.mp h
        exact star_card x hd hr _
      · simp [rowFaces,hc,Fits]
    rw [List.flatMap_cons,List.length_cons,Nat.add_comm]
    exact hf.append (ih fun r h => hs r (List.mem_cons_of_mem _ h))

private theorem terminal_fit (hd : 2 ≤ d) (hr : 1 ≤ L.block.Dc)
    (x : Instc d) (w : Word d x.t) {I : IRec2 d} (hk : I.base.implicitShape = true) :
    Fits (cap d L.block.Dc) (I.base.rows.length + (I.base.term.e+1-I.base.term.s))
      (terminalFaces L x w I) := by
  have hs : ∀ q ∈ D4.rows I, q.1.isStatic = true := by
    simp only [IRec.implicitShape,Bool.and_eq_true] at hk
    exact fun q h => List.all_eq_true.mp hk.1.1.2 _ (List.of_mem_zip h).1
  have hlen : (D4.rows I).length ≤ I.base.rows.length := by
    rw [D4.rows,List.length_zip]
    exact min_le_left _ _
  unfold terminalFaces
  refine ((rows_fit hd hr x w _ hs).weaken hlen).append ?_
  cases I.base.tkind <;> first | exact stars_fit hd x w hr _ _ _ | simp [Fits]

/-! ## The two declarations of a free interval (cover.md:28–32) -/

private theorem pads {a : Replay d t} {I : IRec d} (h : Geometry a I) {K : PhiConst}
    (hg : 2 ≤ K.g) :
    (∀ i is, I.strPiv = i :: is → I.tmark+1-i ≤ (I.pad K).card) ∧
    I.rows.length + (I.term.e+1-I.term.s) ≤ 3 * (I.pad K).card := by
  have hb := h.before
  have ho := h.order
  have he := h.endpoint
  have hc := h.count
  simp only [IRec.pad,padIv,IRec.last,ell0,Nat.card_Icc]
  constructor
  · intro i is hi
    have hs := h.start i is hi
    omega
  · omega

private theorem volume (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hr : 1 ≤ L.block.Dc)
    (x : Instc d) (w : Word d x.t) (I : Part d x.t)
    (h : Geometry I.hist I.recd.base) (hk : I.recd.base.implicitShape = true) :
    ((tags L x w I).map fun e => e.2.card).sum ≤
      cap d L.block.Dc * (D0.roles d + 1) * (I.recd.base.pad L.block.toV1).card := by
  let n := (I.recd.base.pad L.block.toV1).card
  let C := cap d L.block.Dc
  have hprice : 2*n*C + 3*n*C ≤ C * (D0.roles d + 1) * n := by
    have hroles : 5 ≤ D0.roles d + 1 := by unfold D0.roles; omega
    calc
      _ = C * 5 * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n (Nat.mul_le_mul_left C hroles)
  obtain ⟨u,hu⟩ := h.free
  obtain ⟨hs,ht⟩ := pads h (K := L.block.toV1) hg
  refine le_trans ?_ hprice
  simp only [tags,tagSets,declarations,hu,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  refine Nat.add_le_add ?_ ?_
  · cases he : I.recd.base.strPiv with
    | nil => simp
    | cons i is =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      apply Fits.card
      exact (stretch_fit hd L x w _ i I.recd.base.tmark).weaken
        (Nat.mul_le_mul_left 2 (hs i is he))
  · apply Fits.card
    exact (terminal_fit hd hr x w hk).weaken ht

private theorem price (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    let L := plan hd Q ε h
    ((cap d L.block.Dc * (D0.roles d+1) : ℕ) : ℝ) = L.Ctag := by
  change ((cap d (D0.disp d (D0.small hd ε)) * (D0.roles d+1) : ℕ) : ℝ) =
    D0.tagPrice d (D0.small hd ε)
  simp [cap,D0.tagPrice]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- The geometric count also applies when an alternative is dormant (CA1V2JSelected.lean:81). -/
theorem tag_bound (hr : 1 ≤ p.R) (w : Word d x.t) (I : Part d x.t)
    (hi : I ∈ parts L₀ p x) (hk : I.recd.base.implicitShape = true) :
    (((tags L₀ x w I).map fun e => e.2.card).sum : ℝ) ≤
      (L₀).Ctag * ((I.recd.base.pad (L₀).block.toV1).card : ℝ) := by
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hc : 1 ≤ (L₀).block.Dc := Nat.succ_pos _
  have hv := volume hd hg hc x w I (part_geometry hr hg hi hk) hk
  have hu := Nat.cast_le (α := ℝ) |>.mpr hv
  rw [Nat.cast_mul,price hd Q ε h,Nat.cast_list_sum,List.map_map] at hu
  exact hu

/-- A single split can also come from the isolated replay with no
permanent obstacles in D9. The geometry proof only uses the work list. -/
theorem split_bounds (w : Word d x.t) (I : Part d x.t) {a : Replay d x.t}
    (ha : Inv (L₀).block.g a.work) (hc : [I] ∈ split L₀ p x a)
    (hk : I.recd.base.implicitShape = true) :
    (((tags L₀ x w I).map fun e => e.2.card).sum : ℝ) ≤
      (L₀).Ctag * ((I.recd.base.pad (L₀).block.toV1).card : ℝ) ∧
    I.recd.base.rows.length ≤ 3 * (I.recd.base.pad (L₀).block.toV1).card := by
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hg' := split_geometry ha hc (List.mem_singleton.mpr (rfl : I = I)) hk
  have hv := volume hd hg (Nat.succ_pos _) x w I hg' hk
  have hu := Nat.cast_le (α := ℝ) |>.mpr hv
  rw [Nat.cast_mul,price hd Q ε h,Nat.cast_list_sum,List.map_map] at hu
  exact ⟨hu, (Nat.le_add_right _ _).trans (pads hg' (K := (L₀).block.toV1) hg).2⟩

end P6

section Assembly
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
  (hx : OK (plan hd Q ε h).K ε p x)
  (h_paid : Paid (make hd Q ε h p x))
  (h_graded : Graded (make hd Q ε h p x))
include hx h_paid h_graded
set_option linter.unusedSectionVars false

/-- Grid order of the selected family (CA1V2JSelected.lean:185). -/
theorem grid_proof : Grid (make hd Q ε h p x) :=
  P6.grid hd Q ε h p x

/-- Implicit tag price of the selected family (CA1V2JSelected.lean:186). -/
theorem tags_proof : TagPrice (make hd Q ε h p x) := by
  intro w _ I hi hk
  exact P6.tag_bound hd Q ε h p x hx.1 w I hi hk

end Assembly
end CritFPTAS.CA1V2J
end
