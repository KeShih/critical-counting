import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Trace

/-!
# A prescribed order for the two wall histories

The block list is in increasing spatial order. The rightmost-first rule
forces its event lists to be read in the reverse order, with no reversal
within a block. This leaves a local check at each prefix and a check of
the final obstacle slices. See words.md:142 and P21_Path.lean:474–521.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P16.altAgy.W2
open P21.Path P3.Cut SC.Phi.N.lemmaB_inj_aux
open private P21.Path.move_spec P21.Path.Sound.total from CritFPTAS.CA1V2_P21_Path
set_option maxHeartbeats 520000
set_option maxRecDepth 4096

variable {d m g t : ℕ} {bs cs : List (D4.Block d)}
  {xs ys : List (Item d)} {q : List (Path.Choice d)}

abbrev Key (d : ℕ) := ℕ × List (Ev d)
def scriptOf (q : List (Path.Choice d)) : List (Key d) :=
  q.map fun z => (z.1.word.s,z.1.events)
def select (B : D4.Block d) (k : Key d) := D4.inside B.span k.1

theorem keys_eq (B : D4.Block d) (q : List (Path.Choice d)) :
    keys B q = (scriptOf q).filter (select B) := by
  simp only [keys,scriptOf,List.filter_map,Function.comp_def,select]

private theorem sorted_script (hd : 2 ≤ d) (hr : Route g xs q ys) (hs : Sound g xs) :
    (scriptOf q).Pairwise (fun k l => l.1 ≤ k.1) := by
  suffices aux : ∀ a, (∀ i ∈ xs, i.isUnf = true → i.lo ≤ a) →
      (scriptOf q).Pairwise (fun k l => l.1 ≤ k.1) ∧ (∀ k ∈ scriptOf q, k.1 ≤ a) by
    exact (aux ((xs.map Item.lo).sum) (fun i hi _ =>
      List.le_sum_of_mem (List.mem_map_of_mem hi))).1
  induction hr with
  | nil => simp [scriptOf]
  | @cons xs ys z q hm hr ih =>
    intro a ha
    have hu := branch_mem hm
    obtain ⟨hf,hE,hy⟩ := P21.Path.move_spec hu
    obtain ⟨he,hw,ht⟩ := focus_spec hf
    have hb : z.1.word.s ≤ a := ha (.wd z.1.word) (by rw [he]; simp) hw
    have hn : ∀ i ∈ z.1.work, i.isUnf = true → i.lo ≤ z.1.word.s := by
      intro i hi hu'
      rcases P3.Cut.old_or_result (l := ⟨xs,fun _ _ => 1,[]⟩) hu hi with hi|rfl
      · have ho := hs.inv.lohi i hi
        have hp := P3.separated hs.inv.gap hs.inv.lohi
        have he' : xs = (z.1.pre ++ [z.1.left]) ++ .wd z.1.word :: z.1.right :: z.1.post := by
          rw [he]; simp
        rw [he'] at hp hi
        rcases List.mem_append.mp hi with hi|hi
        · have : i.hi + g < z.1.word.s :=
            (List.pairwise_append.mp hp).2.2 i hi _ List.mem_cons_self
          omega
        rcases List.mem_cons.mp hi with rfl|hi
        · exact le_rfl
        exact (Bool.noConfusion ((ht i hi).symm.trans hu'))
      · exact (edge hd hs.1 hs.inv hf hE hy).1
    obtain ⟨hp,hq⟩ := ih (hs.advance hu) _ hn
    exact ⟨List.pairwise_cons.mpr ⟨hq,hp⟩,
      List.forall_mem_cons.mpr ⟨hb,fun k hk => (hq k hk).trans hb⟩⟩

private theorem split_sorted {l : List (Key d)} (B : D4.Block d)
    (h : l.Pairwise fun i j => j.1 ≤ i.1)
    (hb : ∀ k ∈ l, B.span.1 ≤ k.1) :
    l = l.filter (fun k => !select B k) ++ l.filter (select B) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨hk,hl⟩ := List.pairwise_cons.mp h
    cases he : select B k with
    | false =>
      simp only [List.filter_cons,he,Bool.not_false,↓reduceIte,Bool.false_eq_true,List.cons_append]
      exact congrArg (k :: ·) (ih hl (List.forall_mem_cons.mp hb).2)
    | true =>
      have hx : ∀ x ∈ l, select B x = true := by
        intro x hx
        simp only [select,D4.inside,decide_eq_true_eq] at he ⊢
        exact ⟨(List.forall_mem_cons.mp hb).2 _ hx,(hk x hx).trans he.2⟩
      have hn : l.filter (fun k => !select B k) = [] := List.filter_eq_nil_iff.mpr
        fun x h => by simp [hx x h]
      simp [he,hn,List.filter_eq_self.mpr hx]

private theorem decompose {l : List (Key d)}
    (hp : bs.Pairwise (fun B C => B.span.2 + g < C.span.1))
    (ho : ∀ B ∈ bs, B.span.1 ≤ B.span.2)
    (h : l.Pairwise fun i j => j.1 ≤ i.1)
    (hc : ∀ k ∈ l, ∃ B ∈ bs, select B k = true) :
    l = bs.reverse.flatMap (fun B => l.filter (select B)) := by
  induction bs generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons k l => obtain ⟨_,hx,_⟩ := hc k List.mem_cons_self; contradiction
  | cons B bs ih =>
    obtain ⟨hb,hbs⟩ := List.pairwise_cons.mp hp
    have hn (C) (hC : C ∈ bs) (k) (hk : select C k = true) : select B k = false := by
      have := hb C hC
      simp [select,D4.inside] at hk ⊢
      omega
    have hlo (k) (hk : k ∈ l) : B.span.1 ≤ k.1 := by
      obtain ⟨C,hC,ht⟩ := hc _ hk
      simp [select,D4.inside] at ht
      rcases List.mem_cons.mp hC with rfl|hC
      · exact ht.1
      have := hb C hC
      have ord := ho B List.mem_cons_self
      omega
    have hl (k) (hk : k ∈ l.filter (fun k => !select B k)) :
        ∃ C ∈ bs, select C k = true := by
      obtain ⟨hk,he⟩ := List.mem_filter.mp hk
      obtain ⟨C,hC,ht⟩ := hc _ hk
      rcases List.mem_cons.mp hC with rfl|hC
      · simp [ht] at he
      exact ⟨C,hC,ht⟩
    have eq := ih hbs (List.forall_mem_cons.mp ho).2 (h.filter _) hl
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
    refine (split_sorted B h hlo).trans (congrArg (· ++ l.filter (select B)) (eq.trans ?_))
    apply List.flatMap_congr
    intro C hC
    rw [List.filter_comm]
    apply List.filter_eq_self.mpr
    intro k hk
    simp [hn C (List.mem_reverse.mp hC) k (List.mem_filter.mp hk).2]


open Classical in
def schedule (bs cs : List (D4.Block d)) (u v : List (Path.Choice d)) : List (Key d) :=
  (mergeBlocks bs cs).reverse.flatMap fun B => keys B (if B ∈ bs then u else v)

private theorem projection {B : D4.Block d} (hB : B ∈ bs)
    (hp : bs.Pairwise (fun B C => B.span.2 + g < C.span.1))
    (ho : ∀ C ∈ bs, C.span.1 ≤ C.span.2) (f : D4.Block d → List (Path.Choice d)) :
    (bs.reverse.flatMap fun C => keys C (f C)).filter (select B) = keys B (f B) := by
  have dis {A C : D4.Block d} (h : A.span.2 + g < C.span.1) (k : Key d) :
      ¬ (select A k = true ∧ select C k = true) := by
    simp only [select,D4.inside,decide_eq_true_eq]
    omega
  induction bs with
  | nil => contradiction
  | cons C cs ih =>
    obtain ⟨hc,hcs⟩ := List.pairwise_cons.mp hp
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.filter_append]
    rcases List.mem_cons.mp hB with rfl|hb
    · have hn : (cs.reverse.flatMap fun D => keys D (f D)).filter (select B) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro k hk
        obtain ⟨D,hD,hk⟩ := List.mem_flatMap.mp hk
        rw [keys_eq] at hk
        exact fun he => dis (hc D (List.mem_reverse.mp hD)) k ⟨he,(List.mem_filter.mp hk).2⟩
      rw [hn,List.nil_append]
      apply List.filter_eq_self.mpr
      intro k hk
      rw [keys_eq] at hk
      exact (List.mem_filter.mp hk).2
    · have hn : (keys C (f C)).filter (select B) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro k hk
        rw [keys_eq] at hk
        exact fun he => dis (hc B hb) k ⟨(List.mem_filter.mp hk).2,he⟩
      rw [hn,List.append_nil]
      exact ih hb hcs (List.forall_mem_cons.mp ho).2

theorem schedule_eq {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : Separated L bs cs) (k : Gp L p x w (mergeBlocks bs cs))
    (u v : List (Path.Choice d)) :
    scriptOf k.val.2 = schedule bs cs u v ↔
      (∀ B ∈ bs, keys B u = keys B k.val.2) ∧ (∀ B ∈ cs, keys B v = keys B k.val.2) := by
  classical
  let f (B : D4.Block d) := if B ∈ bs then u else v
  constructor
  · intro he
    have h1 (B) (hb : B ∈ mergeBlocks bs cs) : keys B k.val.2 = keys B (f B) := by
      rw [keys_eq,he]
      exact projection hb hs.1 hs.2.1 f
    constructor
    · intro B hB
      rw [h1 B ((mergeBlocks_mem_iff bs cs B).mpr (.inl hB)),show f B = u from if_pos hB]
    · intro B hB
      rw [h1 B ((mergeBlocks_mem_iff bs cs B).mpr (.inr hB)),
        show f B = v from if_neg (fun hh => hs.2.2 B hh hB)]
  rintro ⟨h1,h2⟩
  obtain ⟨hv,_,hrt,_⟩ := (Path.mem_indices L p x _).mp k.property.1
  have hP : ∀ n ∈ insert 0 (insert x.t (permanents x.P w)), n ≤ x.t := by
    simp only [mem_insert]
    rintro n (rfl|rfl|hn)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w n hn
  have hsnd : Sound L.block.g (CA1V2J.start L p x (permanents x.P w) k.val.1.src).work :=
    ⟨hg,x.t+1,_,P3.initial_ok hv.mem hr (by omega) hP (by simp) (by simp),.refl⟩
  have hcov (a) (ha : a ∈ scriptOf k.val.2) : ∃ B ∈ mergeBlocks bs cs, select B a = true := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact grouped_covered hd Q hr hg k z hz
  refine (decompose hs.1 hs.2.1 (sorted_script hd hrt hsnd) hcov).trans ?_
  unfold schedule
  apply List.flatMap_congr
  intro B hB
  rw [← keys_eq]
  split
  · exact (h1 _ (by assumption)).symm
  · exact (h2 _ (((mergeBlocks_mem_iff bs cs B).mp (List.mem_reverse.mp hB)).resolve_left
      (by assumption))).symm


/-- Legality at the rightmost unfinished word, before choosing a branch index. -/
def Enabled (g : ℕ) (xs : List (Item d)) (k : Key d) : Prop :=
  ∃ pre left v right post, focus xs = some (pre,left,v,right,post) ∧
    v.s = k.1 ∧ k.2 ∈ coreEvs g left v right

def Prefixes (g : ℕ) (xs : List (Item d)) (s : List (Key d)) : Prop :=
  ∀ (u : List (Path.Choice d)) (zs : List (Item d)) (k : Key d) (tail : List (Key d)),
    Route g xs u zs → s = scriptOf u ++ k :: tail → Enabled g zs k


open private P7.core_gaps from CritFPTAS.CA1V2_P7_Frontier

/-- For a joined obstacle only the inner endpoint matters. On an unjoined
side, it also suffices to clear the entire result by more than g. -/
theorem enabled_of_frontier (hd : 2 ≤ d) (hs : Sound g xs)
    {z : Path.Choice d} (hz : z ∈ (D3.moves g xs).zipIdx)
    {pre post : List (Item d)} {l r : Item d}
    (hf : focus ys = some (pre,l,z.1.word,r,post))
    (hl : l.hi = z.1.left.hi ∨
      (jLE z.1.events = false ∧ l.hi + g < z.1.result.lo))
    (hr : r.lo = z.1.right.lo ∨
      (jRE z.1.events = false ∧ z.1.result.hi + g < r.lo)) :
    Enabled g ys (z.1.word.s,z.1.events) := by
  obtain ⟨hf',he,hy⟩ := P21.Path.move_spec (branch_mem hz)
  have hw := P3.Cut.win hs.1 hs.inv hf'
  let l' := if l.hi = z.1.left.hi then z.1.left else l
  let r' := if r.lo = z.1.right.lo then z.1.right else r
  have ll : l.hi = l'.hi := by unfold l'; split <;> first | assumption | rfl
  have rr : r.lo = r'.lo := by unfold r'; split <;> first | assumption | rfl
  have room : P3.Cut.Room g z.1.left z.1.right l' r' z.1.result
      (jLE z.1.events) (jRE z.1.events) := by
    constructor
    · unfold l'
      split
      · exact .inl rfl
      · exact .inr (hl.resolve_left (by assumption))
    · unfold r'
      split
      · exact .inl rfl
      · exact .inr (hr.resolve_left (by assumption))
  refine ⟨pre,l,z.1.word,r,post,hf,rfl,?_⟩
  rw [P7.core_gaps g ll rr]
  exact P3.Cut.change_neighbor hd hw he hy room

private theorem enabled_step {k : Key d} (hs : Sound g xs) (he : Enabled g xs k) :
    ∃ z ∈ (D3.moves g xs).zipIdx, (z.1.word.s,z.1.events) = k := by
  obtain ⟨p,l,v,r,q,hf,hv,he⟩ := he
  obtain ⟨y,hy⟩ := P21.Path.Sound.total hs hf k.2 he
  have h : (⟨p,l,v,r,q,k.2,y⟩ : D3.Move d) ∈ D3.moves g xs := by
    rw [D3.moves,hf]
    exact List.mem_filterMap.mpr ⟨k.2,he,by rw [hy]; rfl⟩
  obtain ⟨z,hz,eq⟩ := branch_exists h
  exact ⟨z,hz,by rw [eq]; exact Prod.ext hv rfl⟩

theorem run_prefixes (hs : Sound g xs) (s : List (Key d)) (hp : Prefixes g xs s) :
    ∃ q ys, Route g xs q ys ∧ scriptOf q = s := by
  suffices h : ∀ (l : List (Key d)) {q ys}, Route g xs q ys → s = scriptOf q ++ l →
      ∃ u zs, Route g xs u zs ∧ scriptOf u = s from h s (.nil _) rfl
  intro l
  induction l with
  | nil =>
    intro q ys hr he
    rw [List.append_nil] at he
    exact ⟨q,ys,hr,he.symm⟩
  | cons k l ih =>
    intro q ys hr he
    obtain ⟨z,hz,hk⟩ := enabled_step (hr.sound hs) (hp q ys k l hr he)
    refine ih (hr.append (.cons hz (.nil _))) ?_
    simp [scriptOf,he,hk]

private theorem prefix_unique {u : List (Path.Choice d)} {zs : List (Item d)}
    (hr : Route g xs q ys) (hu : Route g xs u zs)
    {l : List (Key d)} (he : scriptOf q = scriptOf u ++ l) :
    ∃ v, q = u ++ v ∧ Route g zs v ys ∧ scriptOf v = l := by
  induction hu generalizing q with
  | nil => exact ⟨q,rfl,hr,he⟩
  | @cons xs zs z u hz hu ih =>
    cases hr with
    | nil => contradiction
    | @cons _ _ z' q' hz' hr =>
      obtain ⟨hh,ht⟩ := List.cons.inj he
      have eq : z' = z := List.inj_on_of_nodup_map (Path.event_nd g xs) hz' hz (Prod.mk.inj hh).2
      subst z'
      obtain ⟨v,hv,hr',he'⟩ := ih hr ht
      exact ⟨v,by rw [hv]; rfl,hr',he'⟩

private theorem prefixes_of_route (hr : Route g xs q ys) :
    Prefixes g xs (scriptOf q) := by
  intro u zs k l hu he
  obtain ⟨v,_,hv,hv'⟩ := prefix_unique hr hu he
  cases hv with
  | nil => contradiction
  | @cons _ _ z v hz _ =>
    have eq : (z.1.word.s,z.1.events) = k := (List.cons.inj hv').1
    obtain ⟨hf,hE,_⟩ := P21.Path.move_spec (branch_mem hz)
    rw [← eq]
    exact ⟨_,_,_,_,_,hf,rfl,hE⟩

private theorem script_unique {u : List (Path.Choice d)} {zs : List (Item d)}
    (hr : Route g xs q ys) (hu : Route g xs u zs) (he : scriptOf q = scriptOf u) :
    q = u ∧ ys = zs := by
  obtain ⟨v,hv,hr',he'⟩ := prefix_unique hr hu (l := []) (by rw [List.append_nil,he])
  have hv' : v = [] := by simpa [scriptOf] using he'
  subst v
  cases hr'
  exact ⟨hv.trans (List.append_nil _),rfl⟩


/-- Tests on the initial D2 replay and its prescribed right-to-left list
of origins and events. The predicate sees the joint work list only. -/
def WallTest (test : ∀ {d t : ℕ}, ℕ → Finset ℕ → CA2.Replay d t →
    List (D4.Block d) → List (Key d) → Prop) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ bs cs : List (D4.Block d), Separated (plan hd Q ε h) bs cs →
    OnlyWalls bs → OnlyWalls cs → bs ≠ [] → cs ≠ [] →
    ∀ (i : Gp (plan hd Q ε h) p x w bs) (j : Gp (plan hd Q ε h) p x w cs),
    let L := plan hd Q ε h
    let P := permanents x.P w
    let r := SourceCut.merge (owns bs) i.val.1 j.val.1
    test L.block.g P (CA1V2J.start L p x P r.src) (mergeBlocks bs cs)
      (schedule bs cs i.val.2 j.val.2)

/-- At every legal prefix, the next origin is focused and the prescribed
event list is still in the menu with the new exterior neighbours. -/
def WallStep : Prop := WallTest fun g _ a _ s => Prefixes g a.work s

/-- After the prescribed events, slicing the paid hulls and attachments
recovers the merged list of wall blocks. -/
def WallEnd : Prop := WallTest fun g P a ds s =>
  ∀ q ys, Route g a.work q ys → scriptOf q = s →
    ds ∈ D4.group g (perform g P a q) ys []

open private recover from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Trace

private theorem scheduled {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : Separated L bs cs) (i : Gp L p x w bs) (j : Gp L p x w cs)
    (q : List (Path.Choice d)) (ys : List (Item d))
    (ht : Route L.block.g (CA1V2J.start L p x (permanents x.P w)
      (SourceCut.merge (owns bs) i.val.1 j.val.1).src).work q ys)
    (ha : mergeBlocks bs cs ∈ D4.group L.block.g (runAt L p x w
      (SourceCut.merge (owns bs) i.val.1 j.val.1,q)) ys []) :
    scriptOf q = schedule bs cs i.val.2 j.val.2 ↔
      (∀ B ∈ bs, keys B i.val.2 = keys B q) ∧ (∀ B ∈ cs, keys B j.val.2 = keys B q) := by
  have h := (recover hd Q hr hg hs i j q ys ht ha).1
  exact schedule_eq hd Q hr hg hs ⟨_,h⟩ _ _

theorem step_of_path (hp : WallPath) : WallStep := by
  intro d m hd Q ε h p x hx w hw bs cs hs hb hc hn hm i j
  obtain ⟨q,ys,ht,ha,he⟩ := hp hd Q ε h p x hx w hw bs cs hs hb hc hn hm i j
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hh := (scheduled hd Q hx.1 hg hs i j q ys ht ha).mpr he
  exact hh ▸ prefixes_of_route ht

theorem end_of_path (hp : WallPath) : WallEnd := by
  intro d m hd Q ε h p x hx w hw bs cs hs hb hc hn hm i j _ _ _ u zs hu hu'
  obtain ⟨q,ys,ht,ha,he⟩ := hp hd Q ε h p x hx w hw bs cs hs hb hc hn hm i j
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hh := (scheduled hd Q hx.1 hg hs i j q ys ht ha).mpr he
  obtain ⟨rfl,rfl⟩ := script_unique ht hu (hh.trans hu'.symm)
  exact ha

theorem path_of_step_end (step : WallStep) (stop : WallEnd) : WallPath := by
  intro d m hd Q ε h p x hx w hw bs cs hs hb hc hn hm i j
  let L := plan hd Q ε h
  let P := permanents x.P w
  let r := SourceCut.merge (owns bs) i.val.1 j.val.1
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hi := ((Path.mem_indices L p x P).mp i.property.1).1
  have hj := ((Path.mem_indices L p x P).mp j.property.1).1
  have hv : r.Valid := SourceCut.merge_valid hi hj (grouped_confined hd Q hx.1 hg i)
    (fun n hn => right_owns hs (grouped_confined hd Q hx.1 hg j n hn))
  have hP : ∀ n ∈ insert 0 (insert x.t P), n ≤ x.t := by
    simp only [mem_insert]
    rintro n (rfl|rfl|ht)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w n ht
  have hsnd : Sound L.block.g (CA1V2J.start L p x P r.src).work :=
    ⟨hg,x.t+1,_,P3.initial_ok hv.mem hx.1 (by omega) hP (by simp) (by simp),.refl⟩
  obtain ⟨q,ys,ht,he⟩ := run_prefixes hsnd (schedule bs cs i.val.2 j.val.2)
    (step hd Q ε h p x hx w hw bs cs hs hb hc hn hm i j)
  have ha := stop hd Q ε h p x hx w hw bs cs hs hb hc hn hm i j q ys ht he
  exact ⟨q,ys,ht,ha,(scheduled hd Q hx.1 hg hs i j q ys ht ha).mp he⟩

theorem wallPath_iff : WallPath ↔ WallStep ∧ WallEnd :=
  ⟨fun h => ⟨step_of_path h,end_of_path h⟩,fun h => path_of_step_end h.1 h.2⟩

end CritFPTAS.CA1V2J.P22.K.A22.Back
end
