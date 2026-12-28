import CritFPTAS.CA1V2_P25_R12
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P24

/-!
# CA-1 v2, P25. Rank of a demand at its physical address

The geometric and identifier lemmas adapt CA1V2_P25_alt_codex2.lean,
lines 132–657. They are local here since that module imports P25.
Each start vertex has four roles. Each nonneutral demand reaches
its address in GS, so only starts in one GS ball have to be counted.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.Rank
open AH CA2 ReadoutAsm Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : ℕ} (p : Par) (x : Instc d) (w : Word d x.t)

open SC.Phi SC.Words D4 ConcreteC P25
open private P25.tagNo from CritFPTAS.CA1V2_P25_R12

private theorem crossing (c : x.V) (n : ℕ) {y : x.V}
    (hy : y ∉ x.P.gsBall n c) {a : x.V} {l : List x.V}
    (ha : a ∈ x.P.gsBall n c) (hl : (a::l).IsChain x.P.GS.Adj) (hm : y ∈ a::l) :
    ∃ u v : x.V, Sym2.mk (vEnc u) (vEnc v) ∈ legEdges ((a::l).map vEnc) ∧
      u ∈ x.P.gsBall n c ∧ v ∉ x.P.gsBall n c ∧ v ∈ x.P.gsBall (n+1) c := by
  have hne : y ≠ a := by rintro rfl; contradiction
  induction l generalizing a with
  | nil => simp [hne] at hm
  | cons b l ih =>
    obtain ⟨h,h'⟩ := List.isChain_cons_cons.mp hl
    have hb := x.P.mem_gsBall_succ_of_adj ha h
    by_cases h₀ : b ∈ x.P.gsBall n c
    · obtain ⟨u,v,hu,hv⟩ := ih h₀ h' ((List.mem_cons.mp hm).resolve_left hne)
        (by rintro rfl; contradiction)
      exact ⟨u,v,List.mem_cons_of_mem _ hu,hv⟩
    · exact ⟨a,b,List.mem_cons_self,ha,h₀,hb⟩

private theorem reached (c : x.V) (l : List x.V) (hh : l.head? = some c)
    (hl : l.IsChain x.P.GS.Adj) (y : x.V) (hy : y ∈ l) :
    y ∈ x.P.gsBall (legEdges (l.map vEnc)).toFinset.card c := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hh
  let E := (legEdges ((c :: l).map vEnc)).toFinset
  by_contra h
  have cross (i : Fin (E.card+1)) :=
    crossing x c i (y:=y) (fun he => h (x.P.gsBall_mono (Nat.le_of_lt_succ i.isLt) c he))
      (x.P.mem_gsBall_self _ _) hl hy
  choose a b ha using cross
  let f : Fin (E.card+1) → E := fun i => ⟨_,List.mem_toFinset.mpr (ha i).1⟩
  have strict (i j : Fin (E.card+1)) (hij : i < j) (e : f i = f j) : False := by
    have h₁ := x.P.gsBall_mono (show i.val+1 ≤ j.val from hij) c (ha i).2.2.2
    have h₂ := x.P.gsBall_mono (show i.val ≤ j.val from hij.le) c (ha i).2.1
    have hv : Function.Injective (vEnc (V:=x.V)) := Function.LeftInverse.injective (vDec_vEnc x.P)
    have he : Sym2.mk (vEnc (a i)) (vEnc (b i)) = Sym2.mk (vEnc (a j)) (vEnc (b j)) :=
      congrArg Subtype.val e
    rcases Sym2.eq_iff.mp he with ⟨_,hb⟩ | ⟨hb,_⟩
    · exact (ha j).2.2.1 (hv hb ▸ h₁)
    · exact (ha j).2.2.1 (hv hb ▸ h₂)
  have inj : Function.Injective f := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => strict j i h e.symm)
      (le_of_not_gt fun h => strict i j h e)
  have hcard := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  omega

private theorem route_path (pin : Bool) (n : ℕ) (c : x.V) (pre : List x.V) (u : x.V)
    (hp : pre.head? = some c) (h : (pre ++ [u]).IsChain x.P.GS.Adj)
    {l : List x.V} (hm : l ∈ routes x pin n pre u) :
    l.head? = some c ∧ l.IsChain x.P.GS.Adj := by
  have hh : (pre ++ [u]).head? = some c := by simp [hp]
  induction n generalizing pre u with
  | zero =>
    cases List.mem_singleton.mp hm
    exact ⟨hh,h⟩
  | succ n ih =>
    rw [routes] at hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨hh,h⟩
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
    have hadj : x.P.GS.Adj u v := by simpa using hv
    have hc : (pre ++ [u] ++ [v]).IsChain x.P.GS.Adj := by
      rw [List.append_assoc,List.singleton_append,List.isChain_append_cons_cons]
      exact ⟨h,hadj,List.isChain_singleton _⟩
    have hh' : (pre ++ [u] ++ [v]).head? = some c := by simp [hp]
    split at hm
    · split at hm
      · cases List.mem_singleton.mp hm
        exact ⟨hh',hc⟩
      · contradiction
    · exact ih _ _ hh hc hm hh'

private theorem arm_path (hw : x.P.live w) (i : ℕ) (hi : i ≤ x.t) (s : Fin d)
    (pin : Bool) (l : List x.V) (hl : l ∈ arms x w i s pin) :
    l.head? = some (D6.vertex x w i) ∧ l.IsChain x.P.GS.Adj := by
  have hu := (SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)).1 i hi
  unfold arms at hl
  split at hl
  · contradiction
  rename_i v hv
  have hadj : x.P.GS.Adj (D6.vertex x w i) v := by
    unfold slotRoot at hv
    obtain ⟨y,hy,he⟩ := Option.bind_eq_some_iff.mp hv
    split at he
    · cases he
      exact ⟨(x.P.slot_adj _ _ _ _ hy).1,hu,by assumption⟩
    · contradiction
  exact route_path x pin _ _ _ _ rfl (List.isChain_pair.mpr hadj) hl

private def endpoint (u : ℕ) := vDec x.P u.unpair.2.unpair.1

private def numberOf (r : RowD) (k : ℕ) :=
  if r.ch = .mat then Nat.pair 1 ((r.matIO.map Prod.snd).getD 0)
  else if D4.demand r then ((D4.tagOf x r).map (P25.tagNo x)).getD (Nat.pair 0 k)
  else Nat.pair 0 k

private def Local (r : RowD) : Prop :=
  r.pos ≤ x.t ∧ ∀ k : ℕ, numberOf x r k = Nat.pair 0 k ∨
    ((numberOf x r k).unpair.1 ≠ 0 ∧
      endpoint x (numberOf x r k) ∈ x.P.gsBall (legsEdgeCount r + 1) (D6.vertex x w r.pos))

private theorem arm_ball (hw : x.P.live w) (i : ℕ) (hi : i ≤ x.t) (s : Fin d)
    (pin : Bool) (l : List x.V) (hl : l ∈ arms x w i s pin) (ls : List (List ℕ))
    (hm : l.map vEnc ∈ ls) (y : x.V) (hy : y ∈ l) :
    y ∈ x.P.gsBall (ls.flatMap legEdges).toFinset.card (D6.vertex x w i) := by
  obtain ⟨hh,hc⟩ := arm_path x w hw i hi s pin l hl
  apply x.P.gsBall_mono _ _ (reached x _ l hh hc y hy)
  apply card_le_card
  exact fun e he => List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,hm,List.mem_toFinset.mp he⟩)

private theorem near_ball (a z : x.V) (n : ℕ) (hz : z ∈ x.P.gsBall n a)
    (e : x.V × x.V) (he : e ∈ SC.Cover.incTags x.P.GS z) :
    e.1 ∈ x.P.gsBall (n+1) a := by
  obtain ⟨_,hadj,hz'⟩ := mem_filter.mp he
  rcases hz' with h|h
  · rw [h]; exact x.P.gsBall_mono (Nat.le_succ _) _ hz
  · rw [← h] at hz
    exact x.P.mem_gsBall_succ_of_adj hz hadj.symm

private theorem inputs_ball (hw : x.P.live w) (i : ℕ) (hi : i ≤ x.t) (s : Fin d)
    (z : x.V) (leg : List ℕ) (e : x.V × x.V) (t : List (List ℕ))
    (hz : z ∈ x.P.gsBall ((leg::t).flatMap legEdges).toFinset.card (D6.vertex x w i))
    (he : (e,t) ∈ inputs x w i s z) :
    e.1 ∈ x.P.gsBall (((leg::t).flatMap legEdges).toFinset.card + 1) (D6.vertex x w i) := by
  rcases List.mem_append.mp he with hn|h
  · obtain ⟨u,hu,he⟩ := List.mem_map.mp hn
    cases he
    exact near_ball x _ _ _ hz e (mem_toList.mp hu)
  obtain ⟨l,hl,h⟩ := List.mem_filterMap.mp h
  split at h
  · rename_i v a vs hv
    split at h
    · contradiction
    cases h
    apply x.P.gsBall_mono (Nat.le_succ _) _
    apply arm_ball x w hw i hi s true l hl _ (by simp)
    rw [← List.mem_reverse,hv]
    simp
  · contradiction

private theorem at_output (hw : x.P.live w) (i : ℕ) (hi : i ≤ x.t) (s : Fin d)
    (r : RowD) (hr : r ∈ outputs x w i s) : Local x w r := by
  obtain ⟨l,hl,hr⟩ := List.mem_flatMap.mp hr
  let z := l.getLast?.getD x.P.root
  have hn : l ≠ [] := by
    have h := (arm_path x w hw i hi s false l hl).1
    rintro rfl; contradiction
  have hm : z ∈ l := by simp [z,List.getLast?_eq_some_getLast hn,List.getLast_mem]
  have hz (t : List (List ℕ)) :=
    arm_ball x w hw i hi s false l hl (l.map vEnc :: t) List.mem_cons_self z hm
  rcases List.mem_cons.mp hr with rfl|hr
  · refine ⟨hi,fun k => Or.inr ?_⟩
    simp only [numberOf,vacant,reduceCtorEq,if_false,demand,
      true_or,decide_true,if_true,tagOf,Option.map_some,Option.getD_some,physical,P25.tagNo,
      endpoint,Nat.unpair_pair,vDec_vEnc]
    exact ⟨by decide,x.P.gsBall_mono (Nat.le_succ _) _ (hz [])⟩
  obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl|hr
  · refine ⟨hi,fun k => Or.inr ?_⟩
    simp only [numberOf,vacant,reduceCtorEq,if_false,demand,or_true,decide_true,if_true,
      tagOf,Option.map_some,Option.getD_some,D4.phase,P25.tagNo,endpoint,Nat.unpair_pair,vDec_vEnc,
      undart,dart]
    exact ⟨by decide,near_ball x _ _ _ (hz []) q (mem_toList.mp hq)⟩
  obtain ⟨⟨e,t⟩,he,hr⟩ := List.mem_filterMap.mp hr
  dsimp only at hr
  split at hr
  · contradiction
  cases hr
  refine ⟨hi,fun k => Or.inr ?_⟩
  simp only [numberOf,vacant,if_true,Option.map_some,Option.getD_some,dart,
    endpoint,Nat.unpair_pair,vDec_vEnc]
  exact ⟨by decide,inputs_ball x w hw i hi s z _ e t (hz t) he⟩


/-! ## Preservation through the menu

Adapt the D4 membership decompositions of CA1V2_P7_Address. Here the
invariant also retains reach and an unambiguous role at each start.
-/
variable {t : ℕ} (L : Plan d)
open private P5.in_product P5.terminal_local from CritFPTAS.CA1V2_P5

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

private theorem alternative_reach (dir : Bool) (N : ℕ) (r q : RowD)
    (h : q ∈ alternatives N dir r) : Local x w r → Local x w q := by
  rcases List.mem_cons.mp h with rfl|h
  · exact id
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> exact id
  · contradiction

private theorem term_reach (L : Plan d) (s : Fin d) (dir : Bool) (g : ℕ) (r q : RowD)
    (h : q ∈ terms L x w s dir g r) : Local x w r → Local x w q := by
  rcases List.mem_cons.mp h with rfl|h
  · exact id
  rcases List.mem_append.mp h with h|h
  · split at h
    · rcases List.mem_append.mp h with h|h
      · split at h
        · contradiction
        cases List.mem_singleton.mp h
        exact id
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl <;> exact id
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact id
    · rcases List.mem_cons.mp h with rfl|h
      · exact id
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact id
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact id


private def role (q : Inc d) := (q.2.nm.map fun n => roleNo n.role).getD 0
private theorem role_bound (q : Inc d) : role q < 4 := by
  unfold role
  cases q.2.nm with
  | none => exact (by decide : 0 < 4)
  | some n => simp only [Option.map_some,Option.getD_some]; cases n.role <;> decide

private def Good (q : Inc d) :=
  q.2.rid = q.1.pos * (d+5) + role q ∧ Local x w q.1

private theorem slot_good (hw : x.P.live w) (i : ℕ) (hi : i ≤ x.t)
    (wd : ℕ) (nm : Option (TieName d)) (s : Fin d) (q : Inc d)
    (hq : q ∈ atSlot L x w wd i nm s) : Good x w q := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hr
  obtain ⟨v,hv,h'⟩ := List.mem_flatMap.mp hu
  refine ⟨rfl,term_reach x w L _ _ _ _ _ h (alternative_reach x w _ _ _ _ h' ?_)⟩
  rcases List.mem_cons.mp hv with rfl|hv
  · exact ⟨hi,fun k => Or.inl rfl⟩
  exact at_output x w hw i hi s v hv

private theorem side_good (hw : x.P.live w) (a : Replay d x.t) (u : WWord d) (R : Role)
    (b : Side d) (q : Inc d) (h : q ∈ sideMenu L x w a u R b) : Good x w q := by
  unfold sideMenu at h
  split at h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    exact slot_good x w L hw _ (by omega : b.piv ≤ x.t) _ _ _ _ hi
  · contradiction

private def Pivots (t : ℕ) (a : Item d) :=
  ∀ u, a = .wd u → ∀ i, u.st = .CD i → i ≤ t

private theorem terminal_good (hw : x.P.live w) (a : Replay d x.t)
    (ha : Pivots x.t (D4.terminal a))
    (s : Fin d) (l : List (Inc d)) (hl : l ∈ terminalRows L x w a s)
    (q : Inc d) (hq : q ∈ l) : Good x w q := by
  unfold terminalRows at hl
  split at hl
  · simp at hl; simp [hl] at hq
  · rename_i u hu
    split at hl
    · rename_i i hst
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      exact slot_good x w L hw _ (ha u hu i hst) _ _ _ _ hb
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
      cases List.mem_singleton.mp hq
      exact side_good x w L hw _ _ _ _ _ hz
    · obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hl
      obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · exact side_good x w L hw _ _ _ _ _ hr
        · exact side_good x w L hw _ _ _ _ _ hz
      · contradiction
    · contradiction

private theorem frame_good (hw : x.P.live w) (a : Replay d x.t)
    (ha : Pivots x.t (D4.terminal a)) (F : D4.Frame d x.t) (hf : F ∈ frames L p x w a)
    (q : Inc d) (hq : q ∈ D4.rows F.recd) : Good x w q := by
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
      exact ⟨rfl,term_reach x w L _ _ _ _ _ hr ⟨hi.le,fun k => Or.inl rfl⟩⟩
    · contradiction
  · exact terminal_good x w L hw a ha s back hback q hq

open SC.Phi.N SC.Phi.N.lemmaB_inj_aux

private theorem pivot_bound (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (a : Replay d x.t) (ha : a ∈ finals L p x (permanents x.P w))
    (u : WWord d) (hu : Item.wd u ∈ a.work) (i : ℕ) (hi : u.st = .CD i) : i ≤ x.t := by
  let n := rounds L p x (permanents x.P w)
  have inv := (P3.layer_valid p x L w (n:=n) hr hg ha).1
  have hp := (inv.pos u (mem_words hu)).2
  simp only [WWord.StPos,hi] at hp
  obtain ⟨z,hz,_,he⟩ := (P3.Barrier.layer_protected p x L w (n:=n) hr hg ha).last
  have hsep := P3.Barrier.all_gaps inv.gap inv.lohi
  have hl := inv.lohi z (List.mem_of_getLast? hz)
  obtain ⟨l,heq⟩ := List.getLast?_eq_some_iff.mp hz
  rw [heq] at hu hsep
  refine hp.2.trans ?_
  change (Item.wd u).hi ≤ x.t
  rcases List.mem_append.mp hu with h|h
  · have := (List.pairwise_append.mp hsep).2.2 _ h z List.mem_cons_self
    omega
  · rw [List.mem_singleton.mp h,he]

private theorem all_good (hw : x.P.live w) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (U : Finset x.V) (n : ℕ) (fs : List (Frame d x.t)) (hf : fs ∈ activeFrames L p x w U n)
    (q : Inc d) (hq : q ∈ allRows x fs) : Good x w q := by
  obtain ⟨a,ha,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨bs,hbs,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨F,hF,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨z,hz,hF⟩ := P5.in_product (List.mem_filter.mp hf).1 hF
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  apply frame_good p x w L hw _ _ F hF q hq
  rw [P5.terminal_local]
  intro u hu
  exact pivot_bound p x w L hr hg a ha u (group_terminal _ _ _ _ _ hbs _ hb _ hu)


/-! ## A complete wiring witnesses both a budget and unique identifiers -/

private def token (q : Inc d) := (q.2.rid, legsEdgeCount q.1 + 1)

private theorem arrows_token (ds : List (Declaration x.V)) (rs : List (Inc d))
    (q r : Inc d) (hr : r ∈ arrows x w ds rs q) : token r = token q := by
  unfold arrows at hr
  split at hr
  · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
    unfold matchInput at ha
    obtain ⟨⟨b,e⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨u,c⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    rfl
  split at hr
  · split at hr
    · obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hr
      unfold land at ha
      obtain ⟨z,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨f,n⟩,_,ha⟩ := Option.bind_eq_some_iff.mp ha
      cases ha
      rfl
    · contradiction
  cases List.mem_singleton.mp hr
  rfl



private theorem product_tags {α β γ : Type} (xs : List α) (f : α → List β)
    (g : β → γ) (k : α → γ) (h : ∀ a b, b ∈ f a → g b = k a)
    (ys : List β) (hm : ys ∈ D4.product (xs.map f)) : ys.map g = xs.map k := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at hm; simp [hm]
  | cons a xs ih =>
    rw [List.map_cons,D4.product] at hm
    obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hs
    rw [List.map_cons,h a b hb,ih _ hbs,List.map_cons]

private theorem wire_tokens (fs : List (Frame d x.t)) (c : D11.Parts x)
    (hc : c ∈ wiredLists L x w fs) :
    (allRows x fs).map token = (c.flatMap fun I => D4.rows I.recd).map token ∧
    ∀ I ∈ c, I.cost = I.recd.base.cost L.block.toV1 := by
  obtain ⟨ys,hy,he⟩ := List.mem_filterMap.mp hc
  dsimp only at he
  split at he
  · cases he
    constructor
    · let g (F : Frame d x.t) := (D4.rows F.recd).map token
      have ee : ys.map g = fs.map g := by
        refine product_tags fs (D4.wire x w (P25.declarations L x w fs) (allRows x fs))
          g g ?_ ys hy
        intro F G hG
        obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
        unfold g
        dsimp only
        rw [row_project]
        exact product_tags _ _ _ _ (arrows_token x w _ _) qs hqs
      simp only [allRows,List.flatMap_map,List.map_flatMap]
      exact (congrArg List.flatten ee).symm
    · intro I hI
      obtain ⟨F,_,rfl⟩ := List.mem_map.mp hI
      rfl
  · contradiction

private theorem ids {I : IRec2 d} (hf : WF4 L.block x.t I) :
    (D4.rows I).map (fun q => q.2.rid) = I.rids := by
  unfold D4.rows IRec2.rids
  simpa only [List.map_map,Function.comp_def] using
    congrArg (List.map fun a => a.rid) (List.map_snd_zip hf.1.le)

private theorem no_repeat {c : List (Part d x.t)} (hv : valid L x w c) :
    ((c.flatMap fun I => D4.rows I.recd).map (fun a => a.2.rid)).Nodup := by
  obtain ⟨hf,_,hv⟩ := hv
  obtain ⟨_,_,_,_,_,hn,hd,_⟩ := hv
  simp only [List.map_flatMap]
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    rw [ids x L (hf a ha).1]
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact hn i (mem_univ _)
  · apply List.pairwise_iff_get.mpr
    intro i j hij
    have hs := hd i (mem_univ _) j (mem_univ _) (ne_of_lt hij)
    intro k hk hk'
    dsimp only at hk hk'
    rw [ids x L (hf _ (List.get_mem c i)).1] at hk
    rw [ids x L (hf _ (List.get_mem c j)).1] at hk'
    exact Finset.disjoint_left.mp hs (List.mem_toFinset.mpr hk) (List.mem_toFinset.mpr hk')

private theorem row_cost {I : IRec2 d} (hf : WF4 L.block x.t I) :
    ((D4.rows I).map fun q => legsEdgeCount q.1 + 1).sum ≤ I.base.cost L.block.toV1 := by
  have hk : (I.base.rows.map legsEdgeCount).sum ≤ (I.base.rows.map RowD.kappa).sum := by
    apply List.sum_le_sum
    intro r hr
    rw [← hf.2.2.2.1 r hr]
    unfold RowD.kappa
    omega
  have he : ((D4.rows I).map fun q => legsEdgeCount q.1 + 1) =
      I.base.rows.map (fun r => legsEdgeCount r + 1) := by
    simpa only [D4.rows,List.map_map,Function.comp_def] using
      congrArg (List.map fun r => legsEdgeCount r + 1) (List.map_fst_zip hf.1.symm.le)
  rw [he,List.sum_map_add]
  simp only [List.map_const', List.sum_replicate,smul_eq_mul,mul_one]
  unfold IRec.cost
  omega

private def charge (fs : List (Frame d x.t)) (i : Fin (allRows x fs).length) :=
  legsEdgeCount ((allRows x fs).get i).1 + 1

private theorem certified (U : Finset x.V) (q : ℕ) (fs : List (Frame d x.t))
    (hf : fs ∈ activeFrames L p x w U q) :
    ((allRows x fs).map (fun a => a.2.rid)).Nodup ∧ ∑ i, charge x fs i ≤ q := by
  obtain ⟨a,_,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨bs,_,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨c,hw,hc⟩ := List.any_eq_true.mp (List.mem_filter.mp hf).2
  simp only [test,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  have hne : c ≠ [] := by simpa using hc.1.1.1
  have hv := (hc.2.resolve_left hne).2
  obtain ⟨he,hcost⟩ := wire_tokens x w L fs c hw
  constructor
  · have hid := congrArg (List.map Prod.fst) he
    simp only [List.map_map,Function.comp_def,token] at hid
    rw [hid]
    exact no_repeat x w L hv
  · have hsum := congrArg (List.map Prod.snd) he
    simp only [List.map_map,Function.comp_def,token] at hsum
    let g (a : Inc d) := legsEdgeCount a.1 + 1
    have hx : ∑ i, charge x fs i = ((allRows x fs).map g).sum := by
      rw [← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
      rfl
    rw [hx]
    unfold g
    rw [hsum,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
    refine le_trans ?_ hc.1.1.2.1
    unfold D8.zGrade
    apply List.sum_le_sum
    intro I hI
    dsimp only [Function.comp_apply]
    rw [hcost I hI]
    exact row_cost x L (hv.1 I hI).1

private theorem distinct {α β : Type} {f : α → β} (xs : List α) (hn : (xs.map f).Nodup)
    (i j : Fin xs.length) (he : f (xs.get i) = f (xs.get j)) : i = j := by
  let k (i : Fin xs.length) : Fin (xs.map f).length := ⟨i.val, by simp⟩
  have hk : (xs.map f).get (k i) = (xs.map f).get (k j) := by
    simpa [k] using he
  have hi := congrArg Fin.val (List.nodup_iff_injective_get.mp hn hk)
  exact Fin.ext hi

private theorem rank_bound (hw : x.P.live w) (fs : List (Frame d x.t))
    (hg : ∀ q ∈ allRows x fs, Good x w q)
    (hn : ((allRows x fs).map (fun a => a.2.rid)).Nodup)
    (i : Fin (allRows x fs).length) :
    ((univ.filter fun j => P25.address x fs j = P25.address x fs i ∧
      charge x fs j ≤ charge x fs i).card : ℝ) ≤ (4 * (d+2:ℝ)) ^ charge x fs i := by
  let r := charge x fs i
  let num := P25.address x fs i
  let S := univ.filter fun j => P25.address x fs j = num ∧ charge x fs j ≤ r
  let row := (allRows x fs).get
  have hr : 1 ≤ r := Nat.succ_pos _
  have hrank : S.card ≤ 4 * (d+2)^r := by
    by_cases hc : num.unpair.1 = 0
    · have he (j) (hj : j ∈ S) : num.unpair.2 = j.val := by
        have ha : numberOf x (row j).1 j.val = num := (mem_filter.mp hj).2.1
        rcases (hg (row j) (List.get_mem ..)).2.2 j.val with h|h
        · rw [← ha,h,Nat.unpair_pair]
        · rw [ha] at h
          exact (h.1 hc).elim
      refine (card_le_one.mpr fun a ha b hb => Fin.ext ((he a ha).symm.trans (he b hb))).trans ?_
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · let code := fun j => (role (row j),D6.vertex x w (row j).1.pos)
      refine le_trans (b := (range 4 ×ˢ x.P.gsBall r (endpoint x num)).card) ?_ ?_
      · refine card_le_card_of_injOn code ?_ ?_
        · intro j hj
          have ha : numberOf x (row j).1 j.val = num := (mem_filter.mp hj).2.1
          refine mem_product.mpr ⟨mem_range.mpr (role_bound _),?_⟩
          rcases (hg (row j) (List.get_mem ..)).2.2 j.val with h|h
          · exact (hc (by rw [← ha,h,Nat.unpair_pair])).elim
          · have he := h.2
            rw [ha] at he
            exact (x.P.mem_gsBall_comm _ _ _).mp
              (x.P.gsBall_mono (mem_filter.mp hj).2.2 _ he)
        · intro j _ k _ h
          obtain ⟨hj,hj',_⟩ := hg (row j) (List.get_mem ..)
          obtain ⟨hk,hk',_⟩ := hg (row k) (List.get_mem ..)
          have hpos := P24.simple x w hw _ _ hj' hk' (congrArg Prod.snd h)
          apply distinct (allRows x fs) hn
          change (row j).2.rid = (row k).2.rid
          rw [hj,hk,hpos,show role (row j) = role (row k) from congrArg Prod.fst h]
      · rw [card_product,card_range]
        exact Nat.mul_le_mul_left _ (x.P.gsBall_card_le ..)
  have he : S.card ≤ (4 * (d+2))^r := hrank.trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ ((pow_one 4).symm.le.trans
      (Nat.pow_le_pow_right (by decide) hr)))
  change (S.card : ℝ) ≤ (4 * (d+2:ℝ))^r
  exact_mod_cast he

theorem budget (hw : x.P.live w) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (U : Finset x.V) (q : ℕ) (fs : List (Frame d x.t)) (hf : fs ∈ activeFrames L p x w U q) :
    ∃ b : Fin (allRows x fs).length → ℕ, (∑ i, b i) ≤ q ∧ ∀ i,
      ((univ.filter fun j => P25.address x fs j = P25.address x fs i ∧
        b j ≤ b i).card : ℝ) ≤ (4 * (d+2:ℝ)) ^ b i := by
  obtain ⟨hn,hs⟩ := certified p x w L U q fs hf
  exact ⟨_,hs,rank_bound x w hw fs (all_good p x w L hw hr hg U q fs hf) hn⟩

end CritFPTAS.CA1V2J.P25.Rank
end
