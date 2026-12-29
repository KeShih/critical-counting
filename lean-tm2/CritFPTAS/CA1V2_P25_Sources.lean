import CritFPTAS.CA1V2_P25_Groups

/-!
# CA-1 v2, P25. Localizing source choices

P4 supplies coverage from the initial word through the wall slices.
Encode the recipe only on the possible backbone sites. The long-arm
encoding uses the ordered starts as in P16_alt_codex2, restricted to
this set. We count recipes before identifying any equal sources.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.SourceCount
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 P3 P3.Cut P3.Barrier

set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t R : ℕ} {r s : Recipe d t} {T : Finset (Fin t)}

private def kind : Option ℕ → Fin 4
  | none => 0
  | some 0 => 1
  | some 1 => 2
  | some (_+2) => 3

private abbrev Letter (d : ℕ) := Fin 4 × Bool × Ends × Row d × Bool

private def letter (r : Recipe d t) (i : Fin t) : Letter d :=
  (kind (r.arm i),decide (∃ j, r.arm j = some (i.val+2)),r.ends i,r.side i,decide (i ∈ r.cen))

private def code (T : Finset (Fin t)) (r : Recipe d t) : Bool × (T → Letter d) :=
  (r.pin, fun i => letter r i)

private theorem past (hv : r.Valid) (hw : s.Valid)
    (he : ∀ i, letter r i = letter s i)
    {k : Fin t} {a b : ℕ} (hk : r.arm k = some (a+2)) (hk' : s.arm k = some (b+2)) :
    b ≤ a := by
  have hb := long_valid hw.mem k (r:=b) hk'
  let i : Fin t := ⟨b,hb.trans k.isLt⟩
  have hy : (letter r i).2.1 = true := by
    rw [he]
    exact decide_eq_true (show ∃ j, s.arm j = some (b+2) from ⟨k,hk'⟩)
  obtain ⟨j,hj⟩ := (of_decide_eq_true hy : ∃ j, r.arm j = some (b+2))
  have hi : isLong (r.arm k) = true := by rw [hk]; rfl
  have hm : isLong (r.arm j) = true := by rw [hj]; rfl
  rcases lt_trichotomy k j with h|rfl|h
  · have hh := hv.long k j h hi hm
    simp [hj] at hh
    omega
  · rw [hk] at hj
    simp at hj
    omega
  · have hh := hv.long j k h hm hi
    simp [hk] at hh
    have := long_valid hv.mem j (r:=b) hj
    omega

private theorem blank (hv : r.Valid) (i : Fin t) (hi : i.val ∉ support R r.src) :
    letter r i = (0,false,(false,false),fun _ => (false,none),false) := by
  have ha : r.arm i = none := by
    by_contra h
    exact hi (used_mem hv.mem i (.inl h))
  have hb : ¬ ∃ j, r.arm j = some (i.val+2) := by
    rintro ⟨j,hj⟩
    have hl := long_valid hv.mem j (r:=i.val) hj
    exact hi (Recipe.arm_site (i:=j) (by rw [hj,armSites]; exact mem_Icc.mpr ⟨le_rfl,hl.le⟩))
  have he := hv.flags i
  simp only [ha,endOpts,mem_singleton] at he
  have hs : r.side i = fun _ => (false,none) := by
    funext j
    have hh : selected (r.side i j) ≠ true := fun h =>
      hi (Recipe.side_site (i:=i) ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    rcases hv : r.side i j with ⟨a,b⟩
    rw [hv] at hh
    cases a <;> cases b <;> simp [selected] at hh ⊢
  have hc : i ∉ r.cen := by
    intro hc
    have hh := hv.center hc
    simp [priorityTimes,hs] at hh
  simp [letter,kind,ha,hb,he,hs,hc]

def fits (T : Finset (Fin t)) (R : ℕ) (r : Recipe d t) : Prop :=
  ∀ i : Fin t, i.val ∈ support R r.src → i ∈ T

private theorem read_code (hv : r.Valid) (hw : s.Valid) (hf : fits T R r) (hg : fits T R s)
    (he : code T r = code T s) : r = s := by
  have h : ∀ i, letter r i = letter s i := by
    intro i
    by_cases hi : i ∈ T
    · exact congrFun (congrArg Prod.snd he) ⟨i,hi⟩
    · exact (blank hv i (mt (hf i) hi)).trans (blank hw i (mt (hg i) hi)).symm
  have ha : r.arm = s.arm := by
    funext i
    have hk : kind (r.arm i) = kind (s.arm i) := congrArg Prod.fst (h i)
    rcases h₁ : r.arm i with _ | (_ | _ | a) <;>
      rcases h₂ : s.arm i with _ | (_ | _ | b) <;>
      simp [h₁,h₂,kind] at hk ⊢
    exact Nat.le_antisymm (past hw hv (fun i => (h i).symm) h₂ h₁) (past hv hw h h₁ h₂)
  have hp : r.pin = s.pin := congrArg Prod.fst he
  have hh (i) : r.ends i = s.ends i ∧ r.side i = s.side i ∧ (i ∈ r.cen ↔ i ∈ s.cen) := by
    have h' := h i
    simp [letter] at h'
    exact h'.2.2
  have h₁ : r.ends = s.ends := funext fun i => (hh i).1
  have h₂ : r.side = s.side := funext fun i => (hh i).2.1
  have h₃ : r.cen = s.cen := Finset.ext fun i => (hh i).2.2
  cases r; cases s
  congr

open Classical in
def localRecipes (d R : ℕ) (T : Finset (Fin t)) :=
  (Recipe.all d t).filter fun r => decide (fits T R r)

theorem recipes_length (d R : ℕ) (T : Finset (Fin t)) :
    (localRecipes d R T).length ≤ 2 * (64 * 6^(d-1))^T.card := by
  classical
  let xs := localRecipes d R T
  have hn : xs.Nodup := (Recipe.nd d t).filter _
  have he : Set.InjOn (code T (d:=d)) (↑xs.toFinset : Set (Recipe d t)) := by
    intro r hr s hs h
    have hr' : r ∈ localRecipes d R T := List.mem_toFinset.mp hr
    have hs' : s ∈ localRecipes d R T := List.mem_toFinset.mp hs
    rw [localRecipes,List.mem_filter,decide_eq_true_eq,Recipe.mem_all] at hr' hs'
    exact read_code hr'.1 hs'.1 hr'.2 hs'.2 h
  refine (List.toFinset_card_of_nodup hn).symm.le.trans
    ((card_le_card_of_injOn _ (fun _ _ => mem_univ _) he).trans ?_)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,
    Letter,Row,Ends,Fintype.card_fin,SideChoice,Fintype.card_option]
  ring_nf
  exact le_rfl

/-! ## Site localization through the actual split -/

open private P4.Has P4.loc P4.region P4.Account P4.Account.cover P4.accounts P4.Slices
  P4.Slices.cover P4.Slices.sep P4.Slices.ord P4.grouped_slices P4.has_loc P4.piece_bounds
  P4.piece_gap from CritFPTAS.CA1V2_P4
open private P5.Shape P5.Shape.first P5.Shape.last P5.shape_of_frame from CritFPTAS.CA1V2_P5

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
  (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

def places (U : Finset x.V) := univ.filter fun i : Fin x.t => D6.vertex x w i.val ∈ U

theorem place_bound (hw : x.P.live w) (U : Finset x.V) :
    (places x w U).card ≤ U.card := by
  refine card_le_card_of_injOn (fun i : Fin x.t => D6.vertex x w i.val)
    (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i _ j _ e
  exact Fin.ext (P24.simple x w hw _ _ i.isLt.le j.isLt.le e)

include hd in
private theorem support_block (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} {n : ℕ} (ha : a ∈ layer L p x w n)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g a a.work [])
    {i : ℕ} (hi : i ∈ support p.R a.src) :
    ∃ B ∈ bs, i ∈ Icc B.span.1 B.span.2 := by
  have hv := (P3.layer_valid p x L w hr hg ha).1
  have hp := all_gaps hv.gap hv.lohi
  have ht : ∀ y ∈ a.work, y.hi ≤ x.t := by
    obtain ⟨z,hz,_,he⟩ := (layer_protected p x L w hr hg ha).last
    obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
    have hzo := hv.lohi z (by rw [hl]; simp)
    intro y hy
    rw [hl] at hy hp
    rcases List.mem_append.mp hy with hy|hy
    · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
      omega
    · rw [List.mem_singleton.mp hy,he]
  have hac := P4.accounts hd p x L w hr hg ha
  obtain ⟨hs,_⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hv ht hac
    (ws := []) (xs := a.work) (by simp) (by simp) hp hbs
  obtain ⟨y,hy,hi'⟩ := P4.has_loc.mp (P4.Slices.cover hs i hi (P4.Account.cover hac i hi))
  obtain ⟨B,hB,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨hl,hr⟩ := P4.piece_bounds (P4.piece_gap (P4.Slices.sep hs) hB)
    (fun v hv => P4.Slices.ord hs v (List.mem_flatMap.mpr ⟨B,hB,hv⟩)) hy
  exact ⟨B,hB,mem_Icc.mpr ⟨hl.trans (mem_Icc.mp hi').1,(mem_Icc.mp hi').2.trans hr⟩⟩

private theorem prod_at {α β : Type} {f : α → List β} {ys : List β} {xs : List α}
    (h : ys ∈ D4.product (xs.map f)) {a : α} (ha : a ∈ xs) : ∃ b ∈ ys, b ∈ f a := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,D4.product] at h
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨b,List.mem_cons_self,hb⟩
    obtain ⟨y,hy,hy'⟩ := ih hbs ha
    exact ⟨y,List.mem_cons_of_mem _ hy,hy'⟩

private theorem required_at (hg : 2 ≤ L.block.g) (c : D11.Parts x)
    {I : Part d x.t} (hc : I ∈ c) (i : Fin x.t) (hi : i.val ∈ Icc I.recd.base.first I.recd.base.last) :
    D6.vertex x w i.val ∈ D11.required L p x w c ∅ := by
  have hs : i.val ∈ I.recd.base.pad L.block.toV1 := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    change i.val ∈ Icc (_ - ell0) (I.recd.base.last + L.block.g - ell0)
    unfold ell0
    apply mem_Icc.mpr
    omega
  have hraw : i.val ∈ D11.raw L x I := mem_union_right _ (mem_inter.mpr
    ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ hs)),
     mem_range.mpr (Nat.lt_succ_of_le i.isLt.le)⟩)
  have hcore : i.val ∈ D11.core L p x w c ∅ := mem_union_left _
    (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I,hc,mem_toList.mpr hraw⟩))
  have hm : i.val ∈ D11.margin L p x w c ∅ :=
    mem_biUnion.mpr ⟨_,hcore,mem_Icc.mpr ⟨Nat.sub_le _ _,le_min i.isLt.le (Nat.le_add_right _ _)⟩⟩
  exact mem_union_left _ (mem_image.mpr ⟨i.val,mem_union_left _ (mem_union_left _ hm),rfl⟩)

include hd in
theorem support_required (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {U : Finset x.V} {q : ℕ} {a : Replay d x.t} (ha : a ∈ Menu.viable L p x w U q) :
    ∀ i : Fin x.t, i.val ∈ support p.R a.src → i ∈ places x w U := by
  obtain ⟨ha,hne⟩ := List.mem_filter.mp ha
  obtain ⟨fs,hfs⟩ := List.exists_mem_of_ne_nil _ (show activeReplay L p x w (test L p x w U q) a ≠ []
    from by intro e; simp [e] at hne)
  obtain ⟨bs,hbs,hfs⟩ := List.mem_flatMap.mp hfs
  obtain ⟨hfs,he⟩ := List.mem_filter.mp hfs
  obtain ⟨c,hw,hc⟩ := List.any_eq_true.mp he
  simp only [test,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  intro i hi
  obtain ⟨B,hB,hi⟩ := support_block L p x w hd hr hg
    (n := rounds L p x (permanents x.P w)) ha hbs hi
  obtain ⟨F,hF,hf⟩ := prod_at hfs (List.mem_map_of_mem hB)
  obtain ⟨gs,hgs,he⟩ := List.mem_filterMap.mp hw
  obtain ⟨G,hG,hg'⟩ := prod_at hgs hF
  obtain ⟨us,_,rfl⟩ := List.mem_map.mp hg'
  dsimp only at he
  split at he
  · cases he
    have hs := P5.shape_of_frame p x L w a B us (D4.matrix gs) hf
    refine mem_filter.mpr ⟨mem_univ _,hc.1.1.2.2
      (required_at L p x w hg _ (List.mem_map_of_mem hG) i ?_)⟩
    rwa [P5.Shape.first hs,P5.Shape.last hs]
  · contradiction

/-! ## Separating the list at the original recipe -/

local notation "P₀" => permanents x.P w

def run (n : ℕ) (a : Replay d x.t) : List (Replay d x.t) :=
  (fun l : List (Replay d x.t) => l.flatMap (reduce L x P₀))^[n] [a]

theorem run_succ (n : ℕ) (a : Replay d x.t) :
    run L x w (n+1) a = (reduce L x P₀ a).flatMap (run L x w n) := by
  have aux (k : ℕ) (xs : List (Replay d x.t)) :
      (fun l : List (Replay d x.t) => l.flatMap (reduce L x P₀))^[k] xs =
        xs.flatMap (run L x w k) := by
    induction k with
    | zero =>
      change xs = xs.flatMap fun a => [a]
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,List.flatMap_assoc]
      congr 1
      funext a
      exact (Function.iterate_succ_apply' (fun l : List (Replay d x.t) =>
        l.flatMap (reduce L x P₀)) k [a]).symm
  unfold run
  rw [Function.iterate_succ_apply,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact aux _ _

private theorem fixed (n : ℕ) {a b : Replay d x.t} (hb : b ∈ run L x w n a) : b.src = a.src := by
  induction n generalizing a with
  | zero => cases List.mem_singleton.mp hb; rfl
  | succ n ih =>
    rw [run_succ] at hb
    obtain ⟨u,hu,hb⟩ := List.mem_flatMap.mp hb
    rw [ih hb]
    unfold reduce at hu
    split at hu
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
      rfl
    · cases List.mem_singleton.mp hu
      rfl

def branches (U : Finset x.V) (q : ℕ) (r : Recipe d x.t) :=
  (run L x w (rounds L p x P₀) (start L p x P₀ r.src)).filter fun a =>
    !(activeReplay L p x w (test L p x w U q) a).isEmpty

private theorem all_starts (U : Finset x.V) (q : ℕ) :
    Menu.viable L p x w U q = (Recipe.all d x.t).flatMap (branches L p x w U q) := by
  have aux (n : ℕ) :
      layer L p x w n = (Recipe.all d x.t).flatMap
        (fun r => run L x w n (start L p x P₀ r.src)) := by
    induction n with
    | zero =>
      change (sources d x.t).map (start L p x P₀) =
        (Recipe.all d x.t).flatMap (fun r => [start L p x P₀ r.src])
      rw [← Recipe.all_map,List.map_map]
      generalize Recipe.all d x.t = rs
      induction rs <;> simp_all
    | succ n ih =>
      rw [layer_succ,ih,List.flatMap_assoc]
      congr 1
      funext r
      exact (Function.iterate_succ_apply' (fun l : List (Replay d x.t) =>
        l.flatMap (reduce L x P₀)) n [start L p x P₀ r.src]).symm
  unfold Menu.viable
  rw [show finals L p x P₀ = layer L p x w (rounds L p x P₀) from rfl,aux,List.filter_flatMap]
  rfl

include hd in
theorem localized (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (U : Finset x.V) (q : ℕ) :
    Menu.viable L p x w U q =
      (localRecipes d p.R (places x w U)).flatMap (branches L p x w U q) := by
  classical
  let f := branches L p x w U q
  have keep (r : Recipe d x.t) (h : r ∈ Recipe.all d x.t)
      (hf : ¬fits (places x w U) p.R r) : f r = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hv : a ∈ Menu.viable L p x w U q := by
      rw [all_starts]
      exact List.mem_flatMap.mpr ⟨r,h,ha⟩
    have ht := support_required L p x w hd hr hg hv
    have he : a.src = r.src := fixed L x w _ (List.mem_filter.mp ha).1
    rw [he] at ht
    exact hf ht
  rw [all_starts,localRecipes]
  generalize Recipe.all d x.t = xs at *
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    specialize ih (fun i hi => keep i (List.mem_cons_of_mem _ hi))
    rw [List.flatMap_cons,List.filter_cons,ih]
    split
    · rfl
    · rename_i h
      rw [show branches L p x w U q r = [] from keep _ List.mem_cons_self
        (by simpa using h),List.nil_append]

/-! ## Counts at fixed recipe

Transport the exact stage equality of D3 through the iteration, then
use the multiplicity conclusion of Lemma B as in P12_Route. All
backbone permanents are retained.
-/
open D3

private theorem run_work (n : ℕ) (a : Replay d x.t) :
    (run L x w n a).map Replay.work = (SC.Phi.exec L.block.g n a.work).filterMap id := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [run_succ,reduce,SC.Phi.exec]
    split
    · rename_i hu
      trans (((SC.Phi.step L.block.g a.work).filterMap id).flatMap fun c =>
        (SC.Phi.exec L.block.g n c).filterMap id)
      swap
      · generalize SC.Phi.step L.block.g a.work = s
        induction s with
        | nil => rfl
        | cons o s ih' => cases o <;> simp [List.filterMap_append] <;> exact ih'
      rw [← exact_stages _ hu,List.map_flatMap,List.flatMap_map]
      trans ((moves L.block.g a.work).zipIdx.map Prod.fst).flatMap
        (fun b => (SC.Phi.exec L.block.g n b.work).filterMap id)
      · rw [List.flatMap_map]
        congr 1
        funext z
        exact ih _
      · rw [List.zipIdx_map_fst,List.flatMap_map]
    · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ih]
      cases n with
      | zero => rfl
      | succ n =>
        rw [SC.Phi.exec,if_neg (by assumption)]

private theorem work_done (hg : 2 ≤ L.block.g) (a : Replay d x.t)
    {c₁ : ℕ} (ha : InitOK L.block.g c₁ a.work) {n : ℕ} (hn : pot a.work ≤ n) :
    (run L x w n a).map Replay.work = (SC.Phi.finals L.block.g a.work).filterMap id := by
  induction n,hn using Nat.le_induction with
  | base => exact run_work L x w _ _
  | succ n _ ih =>
    have hs : run L x w (n+1) a = (run L x w n a).flatMap (reduce L x P₀) :=
      Function.iterate_succ_apply' _ _ _
    have hd : ∀ b ∈ run L x w n a, reduce L x P₀ b = [b] := by
      intro b hb
      have hm := List.mem_map_of_mem (f := Replay.work) hb
      rw [ih] at hm
      obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hm
      obtain ⟨f,rfl,hf⟩ := SC.Phi.finals_finished ha hg o ho
      cases Option.some.inj he
      rw [reduce,if_neg (by simp [hf])]
    rw [hs,← ih]
    congr 1
    generalize run L x w n a = ys at *
    clear ih hs
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,hd _ List.mem_cons_self,ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))]
      rfl

private theorem count_kept {α : Type} [BEq α] [LawfulBEq α] (s : List (Option α)) (x : α) :
    (s.filterMap id).count x = s.count (some x) := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp; exact ih
    | some b => by_cases h : b = x <;> simp [h] <;> exact ih

theorem distinct (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (U : Finset x.V) (q : ℕ) {r : Recipe d x.t} (hv : r.Valid) :
    ((branches L p x w U q r).map Replay.work).Nodup := by
  let a := start L p x P₀ r.src
  have ha : InitOK L.block.g (x.t+1) a.work := by
    have hP : ∀ i ∈ insert 0 (insert x.t P₀), i ≤ x.t := by
      simp only [mem_insert]
      rintro i (rfl|rfl|hi)
      · exact Nat.zero_le _
      · exact le_rfl
      · exact perm_bound x w i hi
    exact initial_ok hv.mem hr (by omega) hP (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
  refine List.Nodup.sublist ((List.filter_sublist).map Replay.work) ?_
  rw [work_done L x w hg a ha (initial_bound L p x P₀ hv.mem)]
  apply List.nodup_iff_count_eq_one.mpr
  intro f hf
  obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hf
  change o = some f at he
  subst o
  rw [count_kept]
  exact (SC.Phi.lemmaB_inj ha ha hg rfl ho ho).2

/-! ## Paying for all locally possible recipes -/

open private Budget.base Budget.base_one Budget.eighteen from CritFPTAS.CA1V2_P25_Budget
open private Menu.flat_bound from CritFPTAS.CA1V2_P25_Groups

local notation "A" => Budget.base hd ε h
local notation "N" => D0.contour hd ε

def factor := A ^ (2*d+5)
def balance := A ^ (N / 4 - 17 - (2*d+5))

private theorem split_price : factor hd ε h * balance hd ε h = Menu.initialBase hd ε h := by
  have hs : 1 ≤ (D0.layout hd ε).Dstar d := one_le_pow₀ (by omega)
  have hn : 8*(2*(d+3)+1)*3 ≤ N := by
    unfold D0.contour
    dsimp only
    refine le_trans ?_ (Nat.le_succ _)
    refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ ?_) _)) ?_
    · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact Nat.add_le_add_right ((Nat.le_mul_of_pos_right (d+2) (Nat.succ_pos (D0.roles d))).trans
        (Nat.le_mul_of_pos_right _ hs)) 1
    · have hh : 1 ≤ (D0.lengthPrice hd ε + 1) * ((D0.layout hd ε).Caux + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega
  unfold factor balance Menu.initialBase
  rw [← pow_add,show 2*d+5+(N/4-17-(2*d+5)) = N/4-17 by omega]

attribute [local irreducible] Budget.base D0.variation D0.tube

theorem recipes_price (hw : x.P.live w) (U : Finset x.V) (q : ℕ) (hq : 1 ≤ q)
    (hu : U.card ≤ q + 1) :
    ((localRecipes d p.R (places x w U)).length : ℝ) ≤ factor hd ε h ^ q := by
  have hb := Budget.eighteen hd ε h
  have ha := Budget.base_one hd ε h
  have hn := zero_le_one.trans ha
  have h₁ : (64:ℝ) ≤ A^2 := by
    exact (by norm_num : (64:ℝ) ≤ 18 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hb 2)
  have h₂ : (64:ℝ) * 6^(d-1) ≤ A^(d+2) := by
    rw [add_comm d,pow_add]
    exact mul_le_mul h₁ ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6)
      ((by norm_num : (6:ℝ) ≤ 18).trans hb) _).trans (pow_le_pow_right₀ ha (Nat.sub_le _ _)))
      (by positivity) (by positivity)
  have ht : (places x w U).card ≤ q+1 := (place_bound x w hw U).trans hu
  refine (Nat.cast_le.mpr (recipes_length d p.R (places x w U))).trans ?_
  push_cast
  refine (mul_le_mul (show (2:ℝ) ≤ A from (by norm_num : (2:ℝ) ≤ 18).trans hb) (pow_le_pow_left₀
    (by positivity) h₂ _) (by positivity) hn).trans ?_
  unfold factor
  rw [← pow_mul,← pow_succ',← pow_mul]
  apply pow_le_pow_right₀ ha
  have hq' : (places x w U).card ≤ 2*q := by omega
  have tmp := Nat.mul_le_mul_left (d+2) hq'
  nlinarith only [tmp, hq]

open Classical in
def works (U : Finset x.V) (q : ℕ) (r : Recipe d x.t) : Finset (List (Item d)) :=
  ((branches L p x w U q r).map Replay.work).toFinset

/-- No multiplicity estimate is needed after this point. Only the
distinct full final work lists at a single fixed source remain. -/
def Configurations : Prop :=
  ∀ v : Word d x.t, x.P.live v → ∀ U q, 1 ≤ q → U.card ≤ q+1 →
    ∀ r : Recipe d x.t, r.Valid → fits (places x v U) p.R r →
      ((works L₀ p x v U q r).card : ℝ) ≤ balance hd ε h ^ q

theorem initial (hr : 1 ≤ p.R) (hc : Configurations p x hd Q ε h) :
    Menu.Initial p x hd Q ε h := by
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε)
    unfold D0.gap
    omega
  intro v hv U q hq hu
  rw [localized L₀ p x v hd hr hg,← split_price hd ε h,mul_pow]
  have hp := zero_le_one.trans (Budget.base_one hd ε h)
  refine le_trans (Menu.flat_bound _ _ _ ?_)
    (mul_le_mul_of_nonneg_right (recipes_price p x v hd ε h hv U q hq hu)
      (by unfold balance; positivity))
  intro r hr'
  classical
  rw [localRecipes,List.mem_filter,decide_eq_true_eq,Recipe.mem_all] at hr'
  have hh := hc v hv U q hq hu r hr'.1 hr'.2
  rw [works,List.toFinset_card_of_nodup (distinct L₀ p x v hr hg U q hr'.1),List.length_map] at hh
  exact hh


end CritFPTAS.CA1V2J.P25.SourceCount
end
