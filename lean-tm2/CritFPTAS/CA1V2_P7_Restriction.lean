import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Shuffle

/-!
# P7. Numerical restriction of an advancing layer

At each step the free table at every word inside a fixed block is
preserved. Frozen tables can be compared by their product, because
the fixed inputs not represented by any restricted support evaluate
to one. The work lists outside the selected block can be different.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7.Shuffle
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 P3 P3.Barrier
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open private P4.region from CritFPTAS.CA1V2_P4
open private inside_iff from CritFPTAS.CA1V2_P7_Shuffle

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {s : Source d t} {z u : D2.Span}
  {a : Replay d t} {l k : Layer d} {b : Block d} {r q : Move d}

private theorem in_piece {i : Fin t} (hi : i.val ∈ P4.region z) :
    (restrictSource s z).transition i = s.transition i ∧
    D2.row (restrictSource s z) i = D2.row s i ∧
    (i ∈ (restrictSource s z).centered ↔ i ∈ s.centered) := by
  simp only [restrictSource,row_source,inside_iff,hi,if_true]
  simp [source,D4.inside,mem_Icc.mp hi]

-- The active transition may be a long arm. Its endpoint belongs to
-- the restricted support even before proving that the arm is internal.
private theorem restricted_use {i : Fin t} (hs : s ∈ sources d t) (hi : i.val ∈ P4.region z)
    (hu : Used s i) : i.val ∈ support R (restrictSource s z) := by
  obtain ⟨hf,hr,_⟩ := in_piece (s := s) hi
  rcases hu with ha | ha
  · apply mem_union_left
    apply mem_union_right
    refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    rw [hf]
    rcases he : s.transition i with _ | (_ | _ | r)
    · contradiction
    · simp [armSites]
    · simp [armSites]
    · exact mem_Icc.mpr ⟨(long_valid hs i he).le,le_rfl⟩
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,by simp [hr,ha]⟩)

private theorem sub_region (h : enclosed z u = true) : P4.region u ⊆ P4.region z :=
  Icc_subset_Icc (of_decide_eq_true h).1 (of_decide_eq_true h).2

variable (Q : Quadrature d m) (e : D3.Draw d m t)

/-- Full table equality, including assignments used by the pinned
projection. Generalizes the wall-only physical test in P7_alt_codex2. -/
theorem initial_eq (s : Source d t) (hu : enclosed z u = true)
    (xs : List (Side d)) (ys : List (ℕ × FM)) :
    initialTable Q (restrictSource s z) e u xs ys = initialTable Q s e u xs ys := by
  funext θ
  let s' := restrictSource s z
  have hp : (if u.1 = 0 then initialVal d (θ.a 0) s'.initial else 1) =
            (if u.1 = 0 then initialVal d (θ.a 0) s.initial else 1) := by
    split
    · rename_i h0
      have h := inside_iff.mpr (sub_region hu (mem_Icc.mpr ⟨h0.le,Nat.zero_le _⟩))
      simp [s',restrictSource,source,h]
    · rfl
  unfold initialTable
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) hp ?_) ?_
  · apply prod_congr rfl
    intro i hi
    have he := (in_piece (s := s) (i := i) (sub_region hu (mem_filter.mp hi).2)).1
    simp only [armWeight,he]
  · apply prod_congr rfl
    intro i hi
    obtain ⟨_,hr,hc⟩ := in_piece (s := s) (i := i) (sub_region hu (mem_filter.mp hi).2)
    simp only [rowWeight,hr,hc]

private theorem idle_restricted (hs : s ∈ sources d t) (hu : enclosed z u = true)
    (hoff : Disjoint (support R (restrictSource s z)) (P4.region u)) (θ : Spins d) :
    initialTable Q s e u [] [] θ = 1 := by
  have h0 : u.1 = 0 → s.initial = false := by
    intro h
    by_contra! h'
    have hm : 0 ∈ P4.region u := mem_Icc.mpr ⟨h.le,Nat.zero_le _⟩
    have hp : (restrictSource s z).initial = true := by
      change (s.initial && inside z 0) = true
      simp [h',inside_iff,sub_region hu hm]
    exact disjoint_left.mp hoff (show 0 ∈ support R (restrictSource s z) by
      simp [support,D2.optional,hp]) hm
  have he (i : Fin t) (hi : i.val ∈ P4.region u) : ¬ Used s i :=
    fun h => disjoint_left.mp hoff (restricted_use hs (sub_region hu hi) h) hi
  let ks := univ.filter fun k : Fin t => k.val ∈ P4.region u
  have ha : ∏ k ∈ ks, armWeight s [] θ k = 1 := by
    apply prod_eq_one
    intro k hk
    have hn : s.transition k = none := by_contra fun h =>
      he k (mem_filter.mp hk).2 (Or.inl h)
    simp [armWeight,hn,transitionVal]
  have hr : ∏ k ∈ ks, rowWeight Q s e [] θ k = 1 := by
    apply prod_eq_one
    intro k hk
    have h := he k (mem_filter.mp hk).2
    have hn : k ∉ s.centered := fun h' => h (centered_used hs k h')
    have hv : ¬ (D2.labels (D2.row s k)).Nonempty := fun h' => h (Or.inr h')
    have hj (j : Fin (d-1)) : selected (D2.row s k j) ≠ true :=
      fun h' => hv ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
    simp [rowWeight,hn,hv,sideVal,hj]
  unfold initialTable
  change _ * (∏ k ∈ ks, armWeight s [] θ k) * (∏ k ∈ ks, rowWeight Q s e [] θ k) = _
  rw [ha,hr]
  split
  · rename_i hp
    simp [initialVal,h0 hp]
  · simp


structure Related (b : Block d) (l k : Layer d) : Prop where
  free : ∀ v : WWord d, enclosed b.span (v.s,v.e) = true → k.free v = l.free v
  frozen : ∀ θ, (k.frozen.map fun z => z.2 θ).prod =
    ((allocated l b).map fun z => z.2 θ).prod

private theorem start_frozen (R : ℕ) (hs : s ∈ sources d t) (fs : List D2.Span)
    (z : D2.Span) (θ : Spins d) :
    let s' := restrictSource s z
    let ks := fs.filter fun u =>
      enclosed z u && !decide (Disjoint (support R s') (P4.region u))
    (ks.map fun u => initialTable Q s' e u [] [] θ).prod =
      ((fs.filter (enclosed z)).map fun u => initialTable Q s e u [] [] θ).prod := by
  dsimp only
  induction fs with
  | nil => rfl
  | cons u fs ih =>
    by_cases hu : enclosed z u = true
    · rw [List.filter_cons_of_pos hu,List.map_cons,List.prod_cons]
      by_cases ho : Disjoint (support R (restrictSource s z)) (P4.region u)
      · rw [idle_restricted Q e hs hu ho,one_mul,← ih]
        rw [List.filter_cons_of_neg (by simp [ho])]
      · rw [List.filter_cons_of_pos (by simp [hu,ho]),List.map_cons,List.prod_cons,
          initial_eq Q e s hu,ih]
    · rw [List.filter_cons_of_neg hu,List.filter_cons_of_neg (by simp [hu]),ih]

theorem start_related (g R : ℕ) (P : Finset ℕ) (hs : s ∈ sources d t) (b : Block d) :
    let a := beginReplay g R P s
    ∃ k, localLayer Q g R e (restrictTo g R a b) = some k ∧
      Related b (D3.initial Q e a) k := by
  let a := beginReplay g R P s
  let h := restrictTo g R a b
  let a' := beginReplay g R (blockers h) (restrictSource s b.span)
  let k := D3.initial Q e {a' with fixed := h.fixed}
  refine ⟨k,rfl,fun v hv => initial_eq Q e s hv _ _,?_⟩
  intro θ
  change (((h.fixed.map fun z => (z,initialTable Q (restrictSource s b.span) e z [] [])).map
      (fun z => z.2 θ))).prod =
    ((((a.fixed.map fun z => (z,initialTable Q s e z [] [])).filter
       fun z => enclosed b.span z.1)).map fun z => z.2 θ).prod
  rw [List.filter_map,List.map_map,List.map_map]
  exact start_frozen Q e R hs a.fixed b.span θ

def swept (b : Block d) (r : Move d) :=
  D4.inside b.span r.word.s

structure Corresponds (b : Block d) (r q : Move d) : Prop where
  issuer : q.word = r.word
  same : q.events = r.events
  left : jLE r.events = true →
    (∀ v, r.left = .wd v ↔ q.left = .wd v) ∧
    (∀ v, r.left = .wd v → enclosed b.span (v.s,v.e) = true)
  right : jRE r.events = true →
    (∀ v, r.right = .wd v ↔ q.right = .wd v) ∧
    (∀ v, r.right = .wd v → enclosed b.span (v.s,v.e) = true)
  held : enclosed b.span (r.word.s,r.word.e) = true
  output : ∀ v, r.result = .wd v ↔ q.result = .wd v
  frozen : isOb r.result = true → enclosed b.span r.hull = true

private theorem Related.neighbor (h : Related b l k) (j : Bool) (c c' : Item d)
    (hv : j = true → (∀ v, c = .wd v ↔ c' = .wd v) ∧
      (∀ v, c = .wd v → enclosed b.span (v.s,v.e) = true)) :
    k.neighbor j c' = l.neighbor j c := by
  cases j with
  | false => rfl
  | true =>
    obtain ⟨he,hz⟩ := hv rfl
    cases c with
    | ob =>
      cases c' with
      | ob => rfl
      | wd v => cases (he v).mpr rfl
    | wd v =>
      rw [(he v).mp rfl]
      simp only [Layer.neighbor,h.free v (hz v rfl)]

theorem Related.product (h : Related b l k) (he : Corresponds b r q) :
    k.product q = l.product r := by
  simp only [Layer.product,Move.runs,he.issuer,he.same,h.free r.word he.held,
    h.neighbor _ _ _ he.left,h.neighbor _ _ _ he.right]

theorem Related.take (h : Related b l k) (he : Corresponds b r q) :
    Related b (l.applyMove r) (k.applyMove q) := by
  have hp := h.product he
  unfold Layer.applyMove
  cases hr : r.result with
  | wd v =>
    rw [(he.output v).mp hr]
    refine ⟨?_,h.frozen⟩
    intro u hu
    dsimp only
    by_cases huv : u = v
    · rw [huv,Function.update_self,Function.update_self,hp]
    · rw [Function.update_of_ne huv,Function.update_of_ne huv,h.free u hu]
  | ob =>
    have hh := he.frozen (by simp [hr,isOb])
    cases hq : q.result with
    | wd v => have := (he.output v).mpr hq; simp [hr] at this
    | ob =>
      refine ⟨h.free,?_⟩
      intro θ
      have hf := h.frozen θ
      unfold allocated at hf ⊢
      simp only [List.filter_cons,hh,↓reduceIte,List.map_cons,List.prod_cons,hp,hf]

theorem Related.skip (h : Related b l k)
    (ho : r.result.lo ≤ r.word.s ∧ r.word.s ≤ r.result.hi)
    (ht : r.hull.1 ≤ r.word.s ∧ r.word.s ≤ r.hull.2)
    (hs : swept b r ≠ true) : Related b (l.applyMove r) k := by
  have hn : enclosed b.span r.hull ≠ true := by
    intro he
    apply hs
    simp only [swept,D4.inside,enclosed,decide_eq_true_eq] at he ⊢
    omega
  unfold Layer.applyMove
  cases hr : r.result with
  | wd v =>
    refine ⟨?_,h.frozen⟩
    intro u hu
    dsimp only
    by_cases huv : u = v
    · subst u
      -- The new free word must contain the issuer, even after a join.
      exact False.elim (hs (by
        rw [hr] at ho
        simp only [swept,D4.inside,Item.lo,Item.hi,enclosed,decide_eq_true_eq] at hu ho ⊢
        omega))
    · rw [Function.update_of_ne huv,h.free u hu]
  | ob =>
    refine ⟨h.free,?_⟩
    intro θ
    unfold allocated
    simpa only [allocated,List.filter_cons,if_neg hn] using h.frozen θ

/-- A witness concerns only the discrete work lists and the events.
The draw, table values, and spins are all absent. -/
inductive Follows (g R : ℕ) (P : Finset ℕ) (b : Block d) :
    Replay d t → List (Item d) → Prop
  | first (s : Source d t) (hs : s ∈ sources d t) :
    Follows g R P b (beginReplay g R P s)
      (beginReplay g R (blockers (restrictTo g R (beginReplay g R P s) b))
        (restrictSource s b.span)).work
  | step {a : Replay d t} {ys : List (Item d)} (prev : Follows g R P b a ys)
      {r : Move d} {i : ℕ} (hi : (moves g a.work)[i]? = some r)
      (ho : r.result.lo ≤ r.word.s ∧ r.word.s ≤ r.result.hi)
      (ht : r.hull.1 ≤ r.word.s ∧ r.word.s ≤ r.hull.2)
      {ys' : List (Item d)}
      (matchStep : if swept b r then
          ∃ q, localMove g ys (r.record g (insert 0 (insert t P)) i) = some q ∧
            Corresponds b r q ∧ ys' = q.work
        else ys' = ys) :
    Follows g R P b (advance g P a r i) ys'

variable {ys : List (Item d)} {P : Finset ℕ}

private theorem restrict_step (b : Block d) (r : Move d) (i : ℕ)
    (hk : localLayer Q g R e (restrictTo g R a b) = some k) :
    localLayer Q g R e (restrictTo g R (advance g P a r i) b) =
      if swept b r then (localMove g k.work (r.record g (insert 0 (insert t P)) i)).map k.applyMove
      else some k := by
  let c := restrictTo g R a b
  let s := r.record g (insert 0 (insert t P)) i
  have hs : restrictTo g R (advance g P a r i) b =
      { c with steps := c.steps ++ if swept b r then [s] else [] } := by
    change {c with steps := (a.steps ++ [s]).filter (fun e => D4.inside b.span e.origin)} = _
    rw [List.filter_append,List.filter_cons,List.filter_nil]
    rfl
  rw [hs]
  change localLayer Q g R e c = some k at hk
  unfold localLayer at hk ⊢
  simp only [blockers,List.foldlM_append] at hk ⊢
  simp only [hk]
  split <;> simp [List.foldlM_cons,List.foldlM_nil,s]

theorem Follows.layers (h : Follows g R P b a ys) :
    ∃ l k : Layer d, replay Q g R P e a = some l ∧ l.work = a.work ∧
      localLayer Q g R e (restrictTo g R a b) = some k ∧ k.work = ys ∧ Related b l k := by
  induction h with
  | first s hs =>
    let c := beginReplay g R P s
    let h := restrictTo g R c b
    let c' := beginReplay g R (blockers h) (restrictSource s b.span)
    let k := D3.initial Q e {c' with fixed := h.fixed}
    obtain ⟨j,hj,hr⟩ := start_related Q e g R P hs b
    change some k = some j at hj
    rw [← Option.some.inj hj] at hr
    exact ⟨D3.initial Q e c,k,rfl,rfl,rfl,rfl,hr⟩
  | @step a ys prev r i hi ho ht ys' matchStep ih =>
    obtain ⟨l,k,hl,hw,hk,he,hr⟩ := ih
    have hwork (l : Layer d) (r : Move d) : (l.applyMove r).work = r.work := by
      unfold Layer.applyMove
      cases r.result <;> rfl
    have hh := restrict_step Q e (P := P) b r i hk
    split at matchStep
    · rename_i htake
      obtain ⟨q,hq,hcq,rfl⟩ := matchStep
      rw [if_pos htake,he,hq,Option.map_some] at hh
      exact ⟨l.applyMove r,k.applyMove q,advance_ok Q r i hl hw hi,hwork _ _,hh,
        hwork _ _,hr.take hcq⟩
    · rename_i hskip
      rw [if_neg hskip] at hh
      exact ⟨l.applyMove r,k,advance_ok Q r i hl hw hi,hwork _ _,hh,
        he.trans matchStep.symm,hr.skip ho ht hskip⟩

open private word_mem from CritFPTAS.CA1V2_P7_Shuffle

theorem Related.piece_eq (h : Related b l k)
    (hinside : ∀ y ∈ b.work, b.span.1 ≤ y.lo ∧ y.hi ≤ b.span.2) (θ : Spins d) :
    ((words b.work).map fun v => k.free v θ).prod *
      (k.frozen.map fun z => z.2 θ).prod = piece l θ b := by
  rw [piece,h.frozen]
  apply congrArg (· * _)
  apply congrArg List.prod
  refine List.map_congr_left fun v hv => ?_
  exact congrFun (h.free v (decide_eq_true (hinside _ (word_mem hv)))) θ

variable (x : Instc d) (w : Word d x.t) (L : Plan d) (p : Par) (ρ : Fin x.t → Fin m)

theorem tables_of_follows {a : Replay d x.t}
    (h : Follows L.block.g p.R (permanents x.P w) b a ys)
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l)
    (hinside : ∀ y ∈ b.work, b.span.1 ≤ y.lo ∧ y.hi ≤ b.span.2) :
    Tables x w L p Q ρ a l b := by
  obtain ⟨l',k,he,_,hk,_,hr⟩ := h.layers Q (draw w ρ)
  obtain rfl := Option.some.inj (he.symm.trans hl)
  exact ⟨k,hk,hr.piece_eq hinside⟩

theorem follows_empty {a : Replay d x.t} {n : ℕ}
    (ha : a ∈ layer L p x w n) (he : a.steps = []) (b : Block d) :
    ∃ ys, Follows L.block.g p.R (permanents x.P w) b a ys := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,.first s hs⟩
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,_,rfl⟩ := List.mem_map.mp h
      simp [advance] at he
    · rw [List.mem_singleton.mp h] at he ⊢
      exact ih ha' he

variable {bs : List (Block d)}

/-- An entirely discrete criterion for using the product of local slot
sums in place of the full spin and permutation average. -/
theorem restricted_of_follows (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g a a.work []) (U : Stretch.Links x)
    (ht : ∀ b ∈ bs, ∃ ys, Follows L.block.g p.R (permanents x.P w) b a ys) :
    restricted x w L p Q ρ a U bs = Stretch.test L p x w Q ρ a U bs := by
  refine restricted_eq x w hd hr hg Q ρ ha hbs U ?_
  intro l hl b hb
  obtain ⟨_,hx⟩ := ht _ hb
  exact tables_of_follows Q x w L p ρ hx hl ((allocate hd hr hg Q ρ ha hl hbs).inside b hb)

theorem restricted_empty (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} (ha : a ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g a a.work []) (U : Stretch.Links x)
    (he : a.steps = []) :
    restricted x w L p Q ρ a U bs = Stretch.test L p x w Q ρ a U bs :=
  restricted_of_follows Q x w L p ρ hd hr hg ha hbs U fun b _ =>
    follows_empty x w L p (n := rounds L p x (permanents x.P w)) ha he b

end CritFPTAS.CA1V2J.P7.Shuffle
