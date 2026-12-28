import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Reduction
import CritFPTAS.SCB25Final

/-!
# CA-1 v2, P7. Separation of physical requests and emissions

D4 retains incidence identifiers under wiring. The first field of
D5.header recovers the virtual role even when the two pivots coincide.
Use the pad of the enclosing terminal to separate ordinary emissions.
The projections of D4's menus below adapt the row-position arguments
of CA1V2_P22_Dictionary to the full split before recording.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N D4
open SC.Phi.N.lemmaB_inj_aux
open private P5.in_product P5.group_proper P5.Before P5.Proper P5.shape_of_frame
  P5.Shape P5.Shape.first P5.Shape.last P5.terminal_local from CritFPTAS.CA1V2_P5

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d t : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

def roleField (q : Inc d) : ℕ :=
  (q.2.nm.map fun n => roleNo n.role).getD 0

def Labelled (q : Inc d) : Prop :=
  q.2.rid = q.1.pos * (d+5) + roleField q

private theorem annotated (k : ℕ) (n : Option (TieName d)) (r : RowD) :
    Labelled (annotate k n r) := rfl

private theorem row_project (I : IRec d) (qs : List (Inc d)) :
    D4.rows (project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons a qs ih => simp [ih]

private theorem group_terminal (g : ℕ) (a : Replay d t) (ys : List (Item d))
    (ws : List (WWord d)) (bs : List (Block d)) (hbs : bs ∈ D4.group g a ys ws)
    (b : Block d) (hb : b ∈ bs) (u : WWord d) (he : b.terminal = .wd u) :
    Item.wd u ∈ ys := by
  induction ys generalizing ws bs with
  | nil =>
    rw [D4.group] at hbs
    split at hbs <;> simp at hbs
    simp [hbs] at hb
  | cons y ys ih =>
    cases y with
    | ob lo hi att =>
      rw [D4.group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hm|hm
      · unfold wallBlocks at hm
        split at hm
        · contradiction
        rcases List.mem_cons.mp hm with rfl|hm
        · cases he
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
        cases he
      · exact List.mem_cons_of_mem _ (ih [] l hl hm)
    | wd y =>
      rw [D4.group] at hbs
      split at hbs
      · contradiction
      have hclose : bs ∈ (D4.group g a ys []).map (⟨ws,.wd y⟩ :: ·) →
          Item.wd u ∈ Item.wd y :: ys := by
        intro h
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp hb with rfl|hm
        · exact List.mem_cons.mpr (Or.inl he.symm)
        · exact List.mem_cons_of_mem _ (ih [] l hl hm)
      split at hbs
      · rcases List.mem_append.mp hbs with hm|hm
        · exact hclose hm
        · exact List.mem_cons_of_mem _ (ih _ bs hm hb)
      · exact hclose hbs

private theorem outputs_pos (i : ℕ) (s : Fin d) (r : RowD) (hr : r ∈ outputs x w i s) :
    r.pos = i := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp ha with rfl|ha
  · rfl
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl|hu
  · rfl
  obtain ⟨⟨e,t⟩,_,he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  rfl

private theorem alternatives_pos (dir : Bool) (N : ℕ) (r q : RowD)
    (h : q ∈ alternatives N dir r) : q.pos = r.pos := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> rfl
  · contradiction

private theorem terms_pos (s : Fin d) (dir : Bool) (g : ℕ) (r q : RowD)
    (h : q ∈ terms L x w s dir g r) : q.pos = r.pos := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  rcases List.mem_append.mp h with h|h
  · split at h
    · rcases List.mem_append.mp h with h|h
      · split at h
        · contradiction
        cases List.mem_singleton.mp h
        rfl
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl <;> rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
    · rcases List.mem_cons.mp h with rfl|h
      · rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl

private theorem slot_pos (n i : ℕ) (a : Option (TieName d)) (s : Fin d) (q : Inc d)
    (h : q ∈ atSlot L x w n i a s) : q.1.pos = i := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hr
  obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp hv
  change r.pos = i
  rw [terms_pos L x w _ _ _ _ _ hv',alternatives_pos _ _ _ _ hu']
  rcases List.mem_cons.mp hu with rfl|hu
  · rfl
  exact outputs_pos x w i s u hu

private theorem arrows_keep (ds : List (Declaration x.V)) (rs : List (Inc d))
    (q r : Inc d) (hr : r ∈ arrows x w ds rs q) : r.1.pos = q.1.pos ∧ r.2.nm = q.2.nm ∧ r.2.rid = q.2.rid := by
  unfold arrows at hr
  split at hr
  · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
    unfold matchInput at ha
    obtain ⟨⟨b,e⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨u,c⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    exact ⟨rfl,rfl,rfl⟩
  split at hr
  · split at hr
    · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
      unfold land at ha
      obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨f,n⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      exact ⟨rfl,rfl,rfl⟩
    · contradiction
  cases List.mem_singleton.mp hr
  exact ⟨rfl,rfl,rfl⟩


private theorem slot_info (n i : ℕ) (a : Option (TieName d)) (s : Fin d) (q : Inc d)
    (h : q ∈ atSlot L x w n i a s) :
    Labelled q ∧ q.2.nm = a ∧ q.1.pos = i := by
  have hp := slot_pos L x w n i a s q h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact ⟨annotated ..,rfl,hp⟩

private theorem side_info (a : Replay d x.t) (u : WWord d) (R : Role) (b : Side d)
    (q : Inc d) (h : q ∈ sideMenu L x w a u R b) :
    Labelled q ∧ q.1.pos = b.piv ∧ q.1.pos < x.t := by
  unfold sideMenu at h
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨h₁,_,h₂⟩ := slot_info L x w _ _ _ _ _ hi
    exact ⟨h₁,h₂,h₂.symm ▸ ‹b.piv < x.t›⟩
  · contradiction

private def Good (lo hi : ℕ) (q : Inc d) : Prop :=
  Labelled q ∧ q.1.pos ≤ max t hi ∧ (q.2.nm.isSome → lo ≤ q.1.pos ∧ q.1.pos ≤ hi ∧ q.1.pos < t)

private theorem terminal_info (a : Replay d x.t)
    (ha : ∀ u, D4.terminal a = .wd u → u.StPos)
    (s : Fin d) (l : List (Inc d)) (hl : l ∈ terminalRows L x w a s)
    (q : Inc d) (hq : q ∈ l) :
    Good (t := x.t) (D4.terminal a).lo (D4.terminal a).hi q := by
  unfold terminalRows at hl
  split at hl
  · simp at hl; simp [hl] at hq
  · rename_i u hu
    have hp := ha u hu
    rw [hu]
    have hs (r : Inc d) (R : Role) (b : Side d) (h : r ∈ sideMenu L x w a u R b)
        (hb : u.s ≤ b.piv) (he : b.piv ≤ u.e) : Good (t := x.t) u.s u.e r := by
      obtain ⟨hr,heq,ht⟩ := side_info L x w _ _ _ _ _ h
      exact ⟨hr,ht.le.trans (le_max_left ..),fun _ => ⟨heq.symm ▸ hb,heq.symm ▸ he,ht⟩⟩
    split at hl
    · rename_i i hst
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      obtain ⟨hr,hn,heq⟩ := slot_info L x w _ _ _ _ _ hb
      simp only [WWord.StPos,hst] at hp
      exact ⟨hr,heq.le.trans (hp.2.trans (le_max_right ..)),by simp [hn]⟩
    · rename_i b hst
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      simp only [WWord.StPos,hst] at hp
      exact hs _ _ _ hz hp.1 hp.2
    · rename_i b b' hst
      obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hl
      obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        simp only [WWord.StPos,hst] at hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · exact hs _ _ _ hr hp.2.1 hp.2.2.1
        · exact hs _ _ _ hz hp.2.2.2.1 hp.2.2.2.2
      · contradiction
    · contradiction

private theorem frame_info (a : Replay d x.t)
    (ha : ∀ u, D4.terminal a = .wd u → u.StPos)
    (F : D4.Frame d x.t) (hf : F ∈ frames L p x w a)
    (q : Inc d) (hq : q ∈ D4.rows F.recd) :
    Good (t := x.t) (D4.terminal a).lo (D4.terminal a).hi q := by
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
    · rename_i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
      refine ⟨annotated ..,?_,by simp [annotate]⟩
      change r.pos ≤ _
      rw [terms_pos L x w _ _ _ _ _ hr]
      exact hi.le.trans (le_max_left ..)
    · contradiction
  · exact terminal_info L x w a ha s back hback q hq

theorem valid_of_placement {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    (hne : c ≠ []) : D4.valid L x w c := by
  classical
  exact ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left hne).2

theorem placement_info (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) {q : Inc d} (hq : q ∈ D4.rows I.recd) :
    Labelled q ∧ q.1.pos ≤ x.t ∧ (q.2.nm.isSome → q.1.pos ∈ I.recd.base.pad L.block.toV1) := by
  classical
  have hv := valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have hlast := (hv.1 I hi).1.last_le (by omega : 1 ≤ L.block.g)
  obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  have hinv := (P3.layer_valid p x L w (n := rounds L p x (permanents x.P w)) hr hg ha).1
  unfold split at hs
  split at hs
  · contradiction
  split at hs
  · simp at hs; simp [hs] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,_,hv'⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv')
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
    obtain ⟨a',ha',hF⟩ := P5.in_product hfs hF
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    have hproper := P5.group_proper (P3.Barrier.all_gaps hinv.gap hinv.lohi) hinv.lohi
      (by simp [P5.Before]) bs hbs b hb
    have hshape := P5.shape_of_frame p x L v a b qs (D4.matrix wired) hF
    change q ∈ D4.rows (project F.recd.base qs) at hq
    rw [row_project] at hq
    obtain ⟨r,hr',hqr⟩ := P5.in_product hqs hq
    obtain ⟨hpos,hnm,hrid⟩ := arrows_keep x v _ _ _ _ hqr
    have hgood := frame_info L p x v _ (by
      intro u hu
      rw [P5.terminal_local] at hu
      exact (hinv.pos u (mem_words (group_terminal _ _ _ _ _ hbs b hb u hu))).2) F hF r hr'
    rw [P5.terminal_local] at hgood
    have hl : F.recd.base.last = b.terminal.hi := P5.Shape.last hshape
    have hh : F.recd.base.last ≤ x.t := hlast
    refine ⟨?_,?_,?_⟩
    · unfold Labelled roleField
      rw [hrid,hnm,hpos]
      exact hgood.1
    · rw [hpos]
      exact hgood.2.1.trans (max_le le_rfl (hl ▸ hh))
    · rw [hnm,hpos]
      intro hn
      obtain ⟨hm₁,hm₂,_⟩ := hgood.2.2 hn
      have hf : F.recd.base.first ≤ r.1.pos := (P5.Shape.first hshape).le.trans (hproper.1.trans hm₁)
      change r.1.pos ∈ padIv L.block.g F.recd.base.first F.recd.base.last
      simp only [padIv,ell0,mem_Icc]
      omega
  · contradiction

theorem live_pos (hw : x.P.live w) {i j : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (he : ConcreteC.vEnc (SCB25.bareVtx x.P w i) =
      ConcreteC.vEnc (SCB25.bareVtx x.P w j)) : i = j := by
  have hba := SC.KID.bare_path_simple x.P w
  have inj := (SCB25.kid_bareVtx_eq x.P w).2.mp (hba.2 (hba.1 hw))
  apply inj i j hi hj
  exact (Fintype.equivFin x.V).injective (Fin.ext he)

theorem emitter_issuer (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) {n : ℕ} (hn : n ∈ emitsAt x w I) :
    ∃ i ∈ I.recd.base.pad L.block.toV1, i ≤ x.t ∧
      n.unpair.1 = ConcreteC.vEnc (SCB25.bareVtx x.P w i) ∧ n.unpair.2 < 2 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp ha
  obtain ⟨_,ht,hpad⟩ := placement_info L p x w hr hg hc hi hq
  unfold D5.emission at he
  obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp he
  refine ⟨q.1.pos,hpad (by simp [hk]),ht,?_⟩
  simp only [D5.emEnc,Nat.unpair_pair,List.head?_cons,Option.getD_some,true_and]
  split <;> decide

theorem separate_emitters (hw : x.P.live w) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) :
    ((univ : Finset (Fin c.length)) : Set (Fin c.length)).PairwiseDisjoint
      (fun j => emitsAt x w (c.get j)) := by
  intro i hi j hj hij
  have hv := valid_of_placement L p x w hc (List.ne_nil_of_mem (List.get_mem c i))
  have hdis := hv.2.2.1 i hi j hj hij
  refine Finset.disjoint_left.mpr fun n hn hm => ?_
  obtain ⟨s,hs,hs',he,_⟩ := emitter_issuer L p x w hr hg hc (List.get_mem c i) hn
  obtain ⟨t,ht,ht',he',_⟩ := emitter_issuer L p x w hr hg hc (List.get_mem c j) hm
  obtain rfl := live_pos x w hw hs' ht' (he.symm.trans he')
  exact Finset.disjoint_left.mp hdis hs ht

private theorem rids_of_rows {I : IRec2 d} (hf : WF4 L.block x.t I) :
    (D4.rows I).map (fun q => q.2.rid) = I.rids := by
  have hh := hf.1
  unfold D4.rows IRec2.rids
  generalize I.base.rows = a at hh ⊢
  generalize I.rx = b at hh ⊢
  clear hf
  induction a generalizing b with
  | nil => simp at hh; simp [hh]
  | cons a l ih =>
    cases b with
    | nil => simp at hh
    | cons r rs =>
      simp only [List.length_cons,Nat.succ.injEq] at hh
      simp [ih rs hh]

theorem distinct_rids {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) :
    ((c.flatMap fun I => (D4.rows I.recd).map (I.recd,·)).map (fun a => a.2.2.rid)).Nodup := by
  by_cases he : c = []
  · simp [he]
  obtain ⟨hf,_,hv⟩ := valid_of_placement L p x w hc he
  obtain ⟨_,_,_,_,_,hn,hd,_⟩ := hv
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    rw [rids_of_rows L x (hf a ha).1]
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact hn i (mem_univ _)
  · apply List.pairwise_iff_get.mpr
    intro i j hij
    have hs := hd i (mem_univ _) j (mem_univ _) (ne_of_lt hij)
    intro k hk hk'
    dsimp only at hk hk'
    rw [rids_of_rows L x (hf _ (List.get_mem c i)).1] at hk
    rw [rids_of_rows L x (hf _ (List.get_mem c j)).1] at hk'
    exact Finset.disjoint_left.mp hs (List.mem_toFinset.mpr hk) (List.mem_toFinset.mpr hk')

/-- The unary terminator separates consecutive fields. -/
theorem read_tally (n m : ℕ) (s t : D5.Bits)
    (h : D5.tally n ++ s = D5.tally m ++ t) : n = m ∧ s = t := by
  induction n generalizing m with
  | zero => cases m <;> simp [D5.tally,List.replicate_succ] at h ⊢; exact h
  | succ n ih =>
    cases m with
    | zero => simp [D5.tally,List.replicate_succ] at h
    | succ m =>
      simp only [D5.tally,List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨rfl,rfl⟩ := ih m h
      exact ⟨rfl,rfl⟩

def spelling (a : D8.Request x) (b : D5.Bits) :=
  D5.header x a.recd a.inc ++ D5.window L x a.path a.recd.base a.inc.1 ++ b

theorem address_data {a a' : D8.Request x} {b b' : D5.Bits}
    (he : D8.address L x a b = D8.address L x a' b') :
    ConcreteC.vEnc (D6.vertex x a.path a.inc.1.pos) =
      ConcreteC.vEnc (D6.vertex x a'.path a'.inc.1.pos) ∧
      spelling L x a b = spelling L x a' b' := by
  obtain ⟨hv,ht⟩ := Nat.pair_eq_pair.mp he
  obtain ⟨hl,hd⟩ := Nat.pair_eq_pair.mp ht
  have hb : 1 < ConcreteCA1.L.codeAT d := by
    unfold ConcreteCA1.L.codeAT
    exact one_lt_pow₀ (by omega) (by decide)
  have hs (s : List Bool) : ∀ k ∈ s.map Bool.toNat, k < ConcreteCA1.L.codeAT d := by
    intro k hk
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hk
    cases b <;> simp <;> omega
  have ht := Nat.ofDigits_inj_of_len_eq hb hl (hs (spelling L x a b)) (hs (spelling L x a' b')) hd
  refine ⟨hv,?_⟩
  change (spelling L x a b).map Bool.toNat = (spelling L x a' b').map Bool.toNat at ht
  have hf := congrArg (List.map fun i : ℕ => i == 1) ht
  have hinv : (fun i : ℕ => i == 1) ∘ Bool.toNat = id := by funext z; cases z <;> rfl
  simpa only [List.map_map,hinv,List.map_id] using hf

private theorem role_data {a a' : D8.Request x} {b b' : D5.Bits}
    (he : spelling L x a b = spelling L x a' b') : roleField a.inc = roleField a'.inc := by
  simp only [spelling,D5.header,D5.fields,List.flatMap_cons,List.append_assoc] at he
  exact (read_tally _ _ _ _ he).1

theorem branch_of_address (a : D8.Request x) {n : D7.ReadAddr L p x}
    (hn : n ∈ allAddresses L p x a) : ∃ b, n.val = D8.address L x a b := by
  rcases hn with ⟨_,_,_,_,_,_,he⟩|⟨_,he⟩ <;> exact ⟨_,he⟩

theorem rid_eq (hw : x.P.live w) {a a' : D8.Request x} (ha : a.path = w) (ha' : a'.path = w)
    (hl : Labelled a.inc) (hl' : Labelled a'.inc)
    (ht : a.inc.1.pos ≤ x.t) (ht' : a'.inc.1.pos ≤ x.t)
    {n : D7.ReadAddr L p x} (h : n ∈ allAddresses L p x a) (h' : n ∈ allAddresses L p x a') :
    a.inc.2.rid = a'.inc.2.rid := by
  obtain ⟨b,hb⟩ := branch_of_address L p x a h
  obtain ⟨b',hb'⟩ := branch_of_address L p x a' h'
  obtain ⟨hv,he⟩ := address_data L x (a := a) (a' := a') (hb.symm.trans hb')
  rw [ha,ha'] at hv
  rw [hl,hl',live_pos x w hw ht ht' hv,role_data L x he]

end CritFPTAS.CA1V2J.P7
