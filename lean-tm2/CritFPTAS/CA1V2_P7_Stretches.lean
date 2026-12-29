import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Reduction

/-!
# P7. The signed sum over all stopped stretches

Evaluate the two branches of an exposed direction with the same gap.
When a stretch is passed on, its last gap is left open until the next
word or obstacle. A receiving wall starts at the original left blocker,
including a wall with no pre-existing paid slice.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.Stretch
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 D4 P3.Barrier
open private P4.cover_spans P4.Has P4.region from CritFPTAS.CA1V2_P4
open private P5.wall_bounds from CritFPTAS.CA1V2_P5
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m g t : ℕ} (a : Replay d t)

theorem first_wall (g lo hi : ℕ) (ht : lo ≤ t) :
    ∃ z zs, wallSpans g a lo hi true = z :: zs ∧ z.1 = lo := by
  have h : P4.Has (wallSpans g a lo hi true) lo :=
    P4.cover_spans g (mem_insert_self ..) ht
  have hs : (wallSpans g a lo hi true).Pairwise (fun u v => u.1 < v.1) := by
    unfold wallSpans D2.spans
    rw [List.pairwise_map]
    exact (D2.runStarts _).sortedLT_sort.pairwise
  obtain ⟨y,hy,he⟩ := h
  have hl := (mem_Icc.mp he).1
  cases hw : wallSpans g a lo hi true with
  | nil => rw [hw] at hy; contradiction
  | cons z zs =>
    have hb := (P5.wall_bounds (show z ∈ wallSpans g a lo hi true by simp [hw])).1
    refine ⟨z,zs,rfl,le_antisymm ?_ hb⟩
    rw [hw] at hs hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hl
    · exact (List.pairwise_cons.mp hs).1 y hy |>.le.trans hl

def firstMark (xs : List (Item d)) := (xs.head?.map D4.mark).getD 0

def following (v : WWord d) : ℕ :=
  ((a.work.find? fun y => decide (v.e < y.lo)).map D4.mark).getD 0

def Linked (xs : List (Item d)) : Prop :=
  ∀ pre v post, xs = pre ++ Item.wd v :: post → following a v = firstMark post

theorem linked (hi : SC.Phi.Inv g a.work) : Linked a a.work := by
  intro pre v post he
  have hp := all_gaps hi.gap hi.lohi
  have ho := hi.lohi (.wd v) (by rw [he]; simp)
  change v.s ≤ v.e at ho
  rw [he] at hp
  obtain ⟨_,hpost,hpre⟩ := List.pairwise_append.mp hp
  have hn : (pre.find? fun y => decide (v.e < y.lo)) = none := by
    apply List.find?_eq_none.mpr
    intro y hy
    have hb := hi.lohi y (by rw [he]; simp [hy])
    have hk : y.hi + g < v.s := hpre _ hy _ List.mem_cons_self
    simp only [decide_eq_true_eq]
    omega
  unfold following
  rw [he,List.find?_append,hn]
  have hno : ¬ v.e < (Item.wd v).lo := not_lt.mpr ho
  cases post with
  | nil => simp [hno,firstMark]
  | cons z zs =>
    have hz : v.e + g < z.lo := (List.pairwise_cons.mp hpost).1 _ List.mem_cons_self
    simp [hno,firstMark,show v.e < z.lo by omega]

def vm (v : WWord d) : ℕ := D4.mark (.wd v)

variable (f : WWord d → ℂ) (u : WWord d → ℕ → ℂ)

/-- The last gap ends at the receiving mark. -/
def chain : List (WWord d) → ℕ → ℂ
  | [], _ => 1
  | v :: vs, j => u v ((vs.head?.map vm).getD j - vm v) * chain vs j

theorem chain_snoc (ws : List (WWord d)) (v : WWord d) (j : ℕ) :
    chain u (ws ++ [v]) j = chain u ws (vm v) * u v (j - vm v) := by
  induction ws with
  | nil => simp [chain]
  | cons y ys ih =>
    rw [List.cons_append,chain,ih,chain,mul_assoc]
    cases ys <;> rfl

/-- What remains at a terminal after reserving its scalar link. -/
def close (v : WWord d) :=
  if v.st.cdPiv.isSome then f v - u v (following a v - vm v) else f v

def block (b : Block d) : ℂ :=
  chain u b.stretch (D4.mark b.terminal) *
    match b.terminal with
    | .ob .. => 1
    | .wd v => close a f u v

def weight (bs : List (Block d)) : ℂ := (bs.map (block a f u)).prod

theorem wall_value (g lo hi : ℕ) (att : List (SC.Phi.Rec d)) (ws : List (WWord d))
    (ht : lo ≤ t) :
    weight a f u (wallBlocks g a lo hi att ws) = chain u ws lo := by
  have ht' (zs : List D2.Span) :
      weight a f u (zs.map fun z => ⟨[],sliceItem att z⟩) = 1 := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp only [weight,List.map_cons,List.prod_cons] at ih ⊢
      rw [ih]
      simp [block,chain,sliceItem]
  unfold wallBlocks
  cases ws with
  | nil =>
    split
    · rfl
    · rename_i z zs he
      exact ht' (z :: zs)
  | cons v vs =>
    obtain ⟨z,zs,hz,he⟩ := first_wall a g lo hi ht
    simp only [List.isEmpty_cons,Bool.not_false,hz]
    have h := ht' zs
    unfold weight at h ⊢
    rw [List.map_cons,List.prod_cons,h,mul_one]
    simp [block,sliceItem,D4.mark,he]

def EndsWall (xs : List (Item d)) : Prop :=
  ∀ v, xs.getLast? ≠ some (.wd v)

theorem sum_groups (xs : List (Item d)) (ws : List (WWord d))
    (ht : ∀ y ∈ xs, y.lo ≤ t) (hl : Linked a xs) (he : EndsWall xs)
    (hu : unfinishedAny xs = false) (hn : xs = [] → ws = []) :
    ((D4.group g a xs ws).map (weight a f u)).sum =
      chain u ws (firstMark xs) * ((words xs).map f).prod := by
  induction xs generalizing ws with
  | nil => rw [hn rfl]; simp [D4.group,weight,chain,words]
  | cons y ys ih =>
    have ht' : ∀ z ∈ ys, z.lo ≤ t := fun z hz => ht z (List.mem_cons_of_mem _ hz)
    have hl' : Linked a ys := by
      intro pre v post h
      exact hl (y :: pre) v post (by rw [h]; rfl)
    have he' : EndsWall ys := by
      intro v
      cases ys with
      | nil => simp
      | cons z zs => simpa using he v
    have h₀ : y.isUnf = false ∧ unfinishedAny ys = false := by
      simpa [unfinishedAny] using hu
    have hi := ih [] ht' hl' he' h₀.2 (by simp)
    rw [chain,one_mul] at hi
    cases y with
    | ob lo hi' att =>
      have hw := wall_value a f u g lo hi' att ws (ht _ List.mem_cons_self)
      have hmul (bs : List (Block d)) :
          weight a f u (wallBlocks g a lo hi' att ws ++ bs) =
            chain u ws lo * weight a f u bs := by
        rw [← hw,weight,List.map_append,List.prod_append]; rfl
      rw [D4.group,List.map_map]
      simp only [Function.comp_def,hmul,List.sum_map_mul_left,hi]
      rfl
    | wd v =>
      have hv : v.st.unfinished = false := h₀.1
      have hnext : following a v = firstMark ys := hl [] v ys rfl
      have hw : ys = [] → ws ++ [v] = [] := by
        intro hz
        subst ys
        exact False.elim (he v rfl)
      have hclose : (((D4.group g a ys []).map (⟨ws,.wd v⟩ :: ·)).map
          (weight a f u)).sum = chain u ws (vm v) * close a f u v * ((words ys).map f).prod := by
        rw [List.map_map]
        change ((D4.group g a ys []).map (fun bs =>
          (chain u ws (vm v) * close a f u v) * weight a f u bs)).sum = _
        rw [List.sum_map_mul_left,hi]
      rw [D4.group,if_neg (by simp [hv])]
      change (List.sum (List.map _ _)) = chain u ws (vm v) * (f v * ((words ys).map f).prod)
      split
      · rename_i hcd
        rw [List.map_append,List.sum_append,hclose,ih _ ht' hl' he' h₀.2 hw,
          chain_snoc,close,if_pos hcd,hnext]
        ring
      · rename_i hcd
        rw [hclose,close,if_neg hcd,mul_assoc]

section Finals

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
  (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (r : Replay d x.t)

theorem final_sum (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : r ∈ finals L p x (permanents x.P w)) :
    ((D4.group L.block.g r r.work []).map (weight r f u)).sum =
      ((words r.work).map f).prod := by
  have hu := D3.finished L p x _ r ha
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hi := (P3.layer_valid p x L w hr hg ha).1
  have hp := all_gaps hi.gap hi.lohi
  obtain ⟨z,hz,hz',he⟩ := (layer_protected p x L w hr hg ha).last
  have ht : ∀ y ∈ r.work, y.lo ≤ x.t := by
    obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
    have hzo := hi.lohi z (by rw [hl]; simp)
    intro y hy
    have ho := hi.lohi y hy
    rw [hl] at hy hp
    rcases List.mem_append.mp hy with hy|hy
    · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
      omega
    · rw [List.mem_singleton.mp hy]; omega
  have hw : EndsWall r.work := by
    intro v hv
    cases Option.some.inj (hz.symm.trans hv)
    exact hz'
  rw [sum_groups _ _ _ _ _ ht (linked r hi) hw hu (fun _ => rfl),chain,one_mul]

/-- The full exposed factor for a single terminal, before reserving
any successor links. -/
def exposed (θ : Spins d) (v : WWord d) : ℂ :=
  (((keptSides v.st).map θ.side).prod * ((keptForward v.st).map θ.forward).prod : ℝ)

theorem eval_words (l : Layer d) (θ : Spins d) :
    (((words l.work).map fun v => l.free v θ).prod : ℂ) *
      (((l.frozen.map fun z => z.2 θ).prod : ℝ) : ℂ) *
      ((words l.work).map (exposed θ)).prod = (l.eval θ : ℂ) := by
  unfold Layer.eval
  have h (vs : List (WWord d)) :
      ((vs.map fun v => l.free v θ).prod : ℂ) * (vs.map (exposed θ)).prod =
      ((vs.map fun v => (expose v.st (l.free v)).eval θ).prod : ℂ) := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons,List.prod_cons,Complex.ofReal_mul]
      rw [mul_mul_mul_comm,ih]
      simp [exposed,Factor.eval,expose,mul_assoc]
  rw [mul_right_comm,h,Complex.ofReal_mul]

abbrev Links (x : Instc d) := Finset x.V → WWord d → ℕ → ℂ

def branch (l : Layer d) (σ : Finset x.V) (β : Beta d x.t) (U : Links x)
    (bs : List (Block d)) : ℂ :=
  let θ := physical x w r.src β σ
  ((((words l.work).map fun v => l.free v θ).prod : ℂ) *
    (((l.frozen.map fun z => z.2 θ).prod : ℝ) : ℂ)) *
    weight r (exposed θ) (U σ) bs

theorem sum_branch (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : r ∈ finals L p x (permanents x.P w)) (l : Layer d) (hw : l.work = r.work)
    (σ : Finset x.V) (β : Beta d x.t) (U : Links x) :
    ((D4.group L.block.g r r.work []).map (branch x w r l σ β U)).sum =
      (l.eval (physical x w r.src β σ) : ℂ) := by
  unfold branch
  rw [List.sum_map_mul_left,final_sum _ _ L p x w _ hr hg ha,← hw,eval_words]

-- As in CA1V2_P22.sum_list_finset, keep the list multiplicities.
private theorem exchange {ι κ : Type} (s : List ι) (t : Finset κ) (q : ι → κ → ℂ) :
    (s.map fun i => ∑ j ∈ t, q i j).sum = ∑ j ∈ t, (s.map fun i => q i j).sum := by
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

def test (U : Links x) (bs : List (Block d)) : ℂ :=
  match D4.localLayer Q L.block.g p.R (draw w ρ) r with
  | none => 0
  | some l => ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
      (PhiIn.sgnC r.src.sign * ((Fintype.card (Beta d x.t) : ℂ)⁻¹ *
        ∑ β, branch x w r l σ β U bs))

theorem test_sum (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : r ∈ finals L p x (permanents x.P w)) (U : Links x) :
    ((D4.group L.block.g r r.work []).map (test L p x w Q ρ r U)).sum =
      spinTarget L p x Q w ρ r := by
  obtain ⟨l,hl,_,hw,_⟩ := local_replay Q hd L p x _ (draw w ρ) r ha
  unfold test
  simp only [hl]
  rw [exchange,spinTarget]
  refine sum_congr rfl fun σ hσ => ?_
  rw [List.sum_map_mul_left,← value_slots L p x w σ Q ρ hd ha,
    local_value Q hd L p x w ρ ha σ,hl]
  apply congrArg ((gibbsW x.P σ : ℂ) * ·)
  rw [List.sum_map_mul_left,List.sum_map_mul_left,exchange]
  simp_rw [sum_branch L p x w r hr hg ha l hw]
  cases r.src.sign <;> simp [D3.average,PhiIn.sgnC,Complex.ofReal_sum,div_eq_mul_inv,mul_comm]

end Finals

section Menu

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

-- Adapted from the history projection in CA1V2_P12_Group.
private theorem product_hist {α β γ : Type} (xs : List α) (f : α → List β)
    (u : α → γ) (v : β → γ) (h : ∀ a b, b ∈ f a → v b = u a)
    {ys : List β} (hm : ys ∈ D4.product (xs.map f)) : ys.map v = xs.map u := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at hm; simp [hm]
  | cons a l ih =>
    rw [List.map_cons,D4.product] at hm
    obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hs
    rw [List.map_cons,List.map_cons,h _ _ hb,ih hbs]

theorem menu_hist {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ menus L p x hs) : c.map Part.hist = hs := by
  classical
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hc
  obtain ⟨fs,hfs,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨us,hu,he⟩ := List.mem_filterMap.mp h
  have hf := product_hist hs (frames L p x w) id Frame.hist (by
    intro a b hb
    obtain ⟨_,_,h₁⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,h₂⟩ := List.mem_flatMap.mp h₁
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h₂
    rfl) hfs
  rw [List.map_id] at hf
  have hg := product_hist fs (wire x w (fs.flatMap fun F => declarations L x w F.hist F.recd)
    (fs.flatMap fun F => D4.rows F.recd)) Frame.hist Frame.hist (by
      intro a b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      rfl) hu
  dsimp only at he
  split at he
  · cases he
    rw [List.map_map]
    exact hg.trans hf
  · contradiction

open Classical in
def placedMenu (hs : List (Replay d x.t)) : List (List (Part d x.t)) :=
  ((D4.menus L p x hs).toList.filter fun c => !c.isEmpty).filter
    fun c => decide (compatible L p x w c)

open Classical in
/-- There is only one copy of a decoration inside a fixed grouping
even when many paths witness it. The validity test uses the entire
permanent set on the evaluated path. -/
theorem placed_iff (hs : List (Replay d x.t)) (c : List (Part d x.t)) :
    c ∈ placedMenu L p x w hs ↔ c ∈ decorate L p x w hs ∧ c ≠ [] ∧ D4.valid L x w c := by
  simp only [placedMenu,List.mem_filter,mem_toList,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hm,hn⟩,he⟩
    obtain ⟨hd,hv⟩ := Or.resolve_left he hn
    rw [menu_hist L p x hm] at hd
    exact ⟨hd,hn,hv⟩
  · rintro ⟨hd,hn,hv⟩
    have hm : c ∈ menus L p x hs :=
      mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr hd⟩
    exact ⟨⟨hm,hn⟩,Or.inr ⟨by rw [menu_hist L p x hm]; exact hd,hv⟩⟩

theorem placed_nd (hs : List (Replay d x.t)) : (placedMenu L p x w hs).Nodup :=
  ((nodup_toList _).filter _).filter _

def fromBlocks (r : Replay d x.t) (bs : List (Block d)) :=
  placedMenu L p x w (bs.map (restrictTo L.block.g p.R r))

theorem accepted_eq {r : Replay d x.t} (hr : r ∈ residual L p x w) :
    accepted L p x w r = (D4.group L.block.g r r.work []).flatMap (fromBlocks L p x w r) := by
  classical
  obtain ⟨ha,hf⟩ := List.mem_filter.mp hr
  have hn : r.src.occurrence ≠ [0] := by
    intro he
    simp [he] at hf
  rw [accepted,split,if_neg (by simp [D3.finished L p x _ _ ha]),if_neg hn,List.filter_flatMap]
  rfl

end Menu

end CritFPTAS.CA1V2J.P7.Stretch
