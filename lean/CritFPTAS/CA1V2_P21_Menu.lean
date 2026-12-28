import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D4

/-!
# CA-1 v2, P21. Restricting an actual decoration

In D4.decorate the declared sets and the candidate inputs are computed
before connecting the arrows. Restrict the two lists of frames together.
The matrix cycles are unchanged, including their enumeration.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21
open Finset AH ReadoutAsm CA2 SC.Phi D4
set_option maxHeartbeats 220000
set_option maxRecDepth 4096

variable {α β : Type} {d t : ℕ}

/-- Keep the pointwise membership of each chosen alternative. -/
private lemma pair_prod (f : α → List β) {u : List α} {v : List β}
    (h : v ∈ D4.product (u.map f)) :
    ∃ s : List (α × β), s.map Prod.fst = u ∧ s.map Prod.snd = v ∧
      ∀ z ∈ s, z.2 ∈ f z.1 := by
  induction u generalizing v with
  | nil => simp only [List.map_nil,D4.product,List.mem_singleton] at h; exact ⟨[],rfl,h.symm,by simp⟩
  | cons a u ih =>
    rw [List.map_cons,D4.product] at h
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨s,hu,hv,hs⟩ := ih hv
    refine ⟨(a,b)::s,by rw [List.map_cons,hu],by rw [List.map_cons,hv],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hb
    · exact hs _ hz

private lemma prod_build {γ : Type} (s : List γ) (f : α → List β) (a : γ → α) (b : γ → β)
    (h : ∀ z ∈ s, b z ∈ f (a z)) : s.map b ∈ D4.product ((s.map a).map f) := by
  induction s with
  | nil => simp [D4.product]
  | cons z s ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,D4.product]
    exact List.mem_flatMap.mpr ⟨_,h z List.mem_cons_self,
      List.mem_map.mpr ⟨_,ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),rfl⟩⟩

private lemma proj_rows (I : IRec d) (qs : List (Inc d)) :
    rows (D4.project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = qs
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.map_cons,List.map_cons,List.zip_cons_cons,ih]

private lemma mat_data {q y r : Inc d} (h : matchInput q y = some r) :
    r.2.rid = q.2.rid ∧ r.2.rcv = some y.2.rid := by
  simp only [matchInput,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl⟩

private lemma land_data {x : Instc d} {w : Word d x.t} {q r : Inc d} {a : Key x.V}
    {D : Declaration x.V} (h : land x w q a D = some r) :
    r.2.rid = q.2.rid ∧ r.1.tgt = some D.owner := by
  simp only [land,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl⟩

private lemma wire_data {x : Instc d} {w : Word d x.t} {ds : List (Declaration x.V)}
    {rs : List (Inc d)} {F G : Frame d x.t} (h : G ∈ wire x w ds rs F) :
    G.hist = F.hist ∧ G.recd.base.tmark = F.recd.base.tmark ∧
      ∀ q ∈ rows F.recd, q.2.rid ∈ G.recd.rids := by
  obtain ⟨qs,hq,rfl⟩ := List.mem_map.mp h
  refine ⟨rfl,rfl,?_⟩
  obtain ⟨s,hf,hg,hs⟩ := pair_prod _ hq
  intro q hq
  rw [← hf] at hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  have hz' : z.2.2.rid = z.1.2.rid := by
    have ha := hs z hz
    unfold arrows at ha
    split at ha
    · obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp ha
      exact (mat_data hy).1
    split at ha
    · split at ha
      · obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp ha
        exact (land_data hy).1
      · contradiction
    · rw [List.mem_singleton.mp ha]
  exact List.mem_map.mpr ⟨z.2.2,List.mem_map.mpr
    ⟨z.2,by rw [← hg]; exact List.mem_map_of_mem hz,rfl⟩,hz'⟩

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private lemma owner_eq (F : Frame d x.t) {a : Declaration x.V}
    (h : a ∈ declarations L x w F.hist F.recd) : a.owner = F.recd.base.tmark := by
  unfold declarations at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · contradiction
    · rw [List.mem_singleton.mp h]
  · split at h
    · obtain ⟨⟨⟨k,z⟩,n⟩,_,rfl⟩ := List.mem_map.mp h
      rfl
    · rw [List.mem_singleton.mp h]

private lemma receive_avoid {c : List (Part d x.t)} (hv : valid L x w c)
    {I : Part d x.t} (hi : I ∈ c)
    (ha : ∀ J ∈ c, I.recd.base.tmark ∉ J.recd.base.tgts)
    {J : Part d x.t} (hj : J ∈ c) {q : Inc d} (hq : q ∈ rows J.recd)
    {r : ℕ} (hr : r ∈ I.recd.rids) : q.2.rcv ≠ some r := by
  obtain ⟨_,_,_,_,_,_,_,_,hd,_,_,he,_⟩ := hv
  intro h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
  obtain ⟨k,_,hk,ht⟩ := he j (mem_univ _) q hq r h
  have hik : i = k := by
    by_contra hn
    exact disjoint_left.mp (hd i (mem_univ _) k (mem_univ _) hn)
      (List.mem_toFinset.mpr hr) (List.mem_toFinset.mpr hk)
  subst k
  exact ha _ (List.get_mem c j) (List.mem_toFinset.mpr
    (List.mem_filterMap.mpr ⟨q.1,(List.of_mem_zip hq).1,ht⟩))

private lemma restrict_arrow (ds us : List (Declaration x.V)) (rs vs : List (Inc d))
    {q r : Inc d} (ha : r ∈ arrows x w ds rs q)
    (hd : ∀ a ∈ ds, r.1.tgt = some a.owner → a ∈ us)
    (hr : ∀ y ∈ rs, r.2.rcv = some y.2.rid → y ∈ vs) :
    r ∈ arrows x w us vs q := by
  unfold arrows at ha ⊢
  split
  · next h =>
    rw [if_pos h] at ha
    obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp ha
    refine List.mem_filterMap.mpr ⟨y,hr y hy ?_,he⟩
    exact (mat_data he).2
  · next h =>
    rw [if_neg h] at ha
    split
    · next hg =>
      rw [if_pos hg] at ha
      split
      · next a ht =>
        rw [ht] at ha
        obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp ha
        refine List.mem_filterMap.mpr ⟨y,hd y hy ?_,he⟩
        exact (land_data he).2
      · next ht => rw [ht] at ha; contradiction
    · next hg => rwa [if_neg hg] at ha


private abbrev Pairs (d t : ℕ) := List (Frame d t × Frame d t)

private def decls (s : Pairs d x.t) :=
  (s.map Prod.fst).flatMap fun F => declarations L x w F.hist F.recd

private def allRows (s : Pairs d x.t) :=
  (s.map Prod.fst).flatMap fun F => rows F.recd

private def output (ms : List (Inc d)) (z : Frame d x.t × Frame d x.t) :=
  emit L x w ms z.2

private lemma restrict_wire (s u : Pairs d x.t) (ms : List (Inc d))
    (hs : ∀ z ∈ s, z.2 ∈ wire x w (decls L x w s) (allRows x s) z.1)
    (hv : valid L x w (s.map (output L x w ms)))
    (hd : ∀ z ∈ s, z ∉ u → ∀ J ∈ s.map (output L x w ms),
      z.2.recd.base.tmark ∉ J.recd.base.tgts) (z) (hz : z ∈ s) :
    z.2 ∈ wire x w (decls L x w u) (allRows x u) z.1 := by
  obtain ⟨qs,hq,he⟩ := List.mem_map.mp (hs z hz)
  refine List.mem_map.mpr ⟨qs,?_,he⟩
  obtain ⟨l,hl,hq,ha⟩ := pair_prod _ hq
  rw [← hl,← hq]
  apply prod_build
  intro b hb
  have hrow : b.2 ∈ rows (output L x w ms z).recd := by
    change b.2 ∈ rows z.2.recd
    rw [← he]
    change b.2 ∈ rows (D4.project z.1.recd.base qs)
    rw [proj_rows,← hq]
    exact List.mem_map_of_mem hb
  refine restrict_arrow x w _ _ _ _ (ha b hb) ?_ ?_
  · intro a hda hta
    obtain ⟨F,hF,ha⟩ := List.mem_flatMap.mp hda
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hF
    refine List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨v,?_,rfl⟩,ha⟩
    by_contra hn
    have ht := hd v hv' hn _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    rw [(wire_data (hs v hv')).2.1,← owner_eq L x w v.1 ha] at ht
    exact ht (List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨b.2.1,(List.of_mem_zip hrow).1,hta⟩))
  · intro y hy hy'
    obtain ⟨F,hF,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hF
    refine List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨v,?_,rfl⟩,hy⟩
    by_contra hn
    exact receive_avoid L x w hv (List.mem_map.mpr ⟨v,hv',rfl⟩) (hd v hv' hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩) hrow ((wire_data (hs v hv')).2.2 y hy) hy'

private lemma matrix_filter (s : Pairs d t) (P : Frame d t × Frame d t → Bool)
    (h : ∀ z ∈ s, P z = false → z.2.recd.base.implicitShape = true) :
    matrix ((s.filter P).map Prod.snd) = matrix (s.map Prod.snd) := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    specialize ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    cases hp : P z with
    | true =>
      unfold matrix at ih ⊢
      simp only [List.filter_cons,hp,↓reduceIte,List.map_cons,List.flatMap_cons,
        List.filter_append,ih]
    | false =>
      have hz : (rows z.2.recd).filter (fun r => r.1.ch == .mat) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        have he := h z List.mem_cons_self hp
        simp only [IRec.implicitShape,Bool.and_eq_true] at he
        have hh := List.all_eq_true.mp he.1.1.2 r.1 (List.of_mem_zip hr).1
        simp only [RowD.isStatic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
        rcases hh.2 with he | he <;> simp [he]
      unfold matrix at ih ⊢
      simp only [List.filter_cons,hp,Bool.false_eq_true,↓reduceIte,List.map_cons,
        List.flatMap_cons,List.filter_append,hz,List.nil_append,ih]


private lemma map_select {P : β → Bool} (f : α → β) (s : List α) :
    (s.map f).filter P = (s.filter fun a => P (f a)).map f := by
  induction s with
  | nil => rfl
  | cons z s ih => cases h : P (f z) <;> simp [h,ih]

private lemma frames_self {fs : List (Frame d x.t)} {hs : List (Replay d x.t)}
    (hfs : fs ∈ D4.product (hs.map (frames L p x w))) :
    ∀ F ∈ fs, F ∈ frames L p x w F.hist := by
  obtain ⟨s,_,rfl,h⟩ := pair_prod _ hfs
  intro F hf
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
  have he : z.2.hist = z.1 := by
    obtain ⟨_,_,hf⟩ := List.mem_flatMap.mp (h z hz)
    obtain ⟨_,_,hg⟩ := List.mem_flatMap.mp hf
    obtain ⟨_,_,he⟩ := List.mem_map.mp hg
    rw [← he]
  rw [he]
  exact h z hz

/-- Delete any unhit subfamily of the static intervals, retaining the
same declarations, matrix cycles, and choices of receivers elsewhere. -/
theorem decorate_filter {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (h : c ∈ decorate L p x w hs) (hv : valid L x w c) (P : Part d x.t → Bool)
    (hd : ∀ I ∈ c, P I = false → I.recd.base.implicitShape = true ∧
      ∀ J ∈ c, I.recd.base.tmark ∉ J.recd.base.tgts) :
    c.filter P ∈ decorate L p x w ((c.filter P).map Part.hist) := by
  classical
  obtain ⟨fs,hf,hs'⟩ := List.mem_flatMap.mp h
  obtain ⟨gs,hg,hc⟩ := List.mem_filterMap.mp hs'
  obtain ⟨s,rfl,rfl,hs⟩ := pair_prod _ hg
  dsimp only at hc
  split at hc
  · next hcy =>
    cases hc
    let ms := matrix (s.map Prod.snd)
    let E := output L x w ms
    let B := fun z => P (E z)
    let u := s.filter B
    have hmap : (s.map Prod.snd).map (emit L x w ms) = s.map E := List.map_map
    change valid L x w ((s.map Prod.snd).map (emit L x w ms)) at hv
    rw [hmap] at hv
    rw [hmap] at hd
    change ((s.map Prod.snd).map (emit L x w ms)).filter P ∈
      decorate L p x w ((((s.map Prod.snd).map (emit L x w ms)).filter P).map Part.hist)
    rw [hmap,map_select]
    change u.map E ∈ decorate L p x w ((u.map E).map Part.hist)
    have hdel (z) (hz : z ∈ s) (hp : B z = false) :=
      hd (E z) (List.mem_map_of_mem hz) hp
    have hms : matrix (u.map Prod.snd) = ms :=
      matrix_filter s B fun z hz hp => (hdel z hz hp).1
    have hsub : u ⊆ s := fun _ h => (List.mem_filter.mp h).1
    refine List.mem_flatMap.mpr ⟨u.map Prod.fst,?_,?_⟩
    · rw [List.map_map]
      apply prod_build
      intro z hz
      have h₁ : (Part.hist ∘ E) z = z.1.hist := (wire_data (hs z (hsub hz))).1
      change z.1 ∈ frames L p x w ((Part.hist ∘ E) z)
      rw [h₁]
      exact frames_self L p x w hf _ (List.mem_map_of_mem (hsub hz))
    · refine List.mem_filterMap.mpr ⟨u.map Prod.snd,?_,?_⟩
      · apply prod_build
        intro z hz
        refine restrict_wire L x w s u ms hs hv ?_ z (hsub hz)
        intro b hb hn
        have hB : B b = false := by
          by_contra! he
          exact hn (List.mem_filter.mpr ⟨hb,by simpa using he⟩)
        exact (hdel b hb hB).2
      · dsimp only
        rw [hms,if_pos hcy,List.map_map]
        rfl
  · contradiction

/-! ## Inserting the isolated frames

Keep a witness of each original frame together with the result of
wiring it. Unchanged wires can be reused in a larger menu. A wire
with static output does not need any other frame.
-/

private def goodPair (s : Pairs d x.t) (z : Frame d x.t × Frame d x.t) : Prop :=
  z.1 ∈ frames L p x w z.1.hist ∧ z.2 ∈ wire x w (decls L x w s) (allRows x s) z.1

private lemma obtain_pairs {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ decorate L p x w hs) :
    ∃ s : Pairs d x.t, s.map (output L x w (matrix (s.map Prod.snd))) = c ∧
      cyclesOK (matrix (s.map Prod.snd)) ∧ ∀ z ∈ s, goodPair L p x w s z := by
  obtain ⟨fs,hf,hs'⟩ := List.mem_flatMap.mp hc
  obtain ⟨gs,hg,he⟩ := List.mem_filterMap.mp hs'
  obtain ⟨s,rfl,rfl,hwire⟩ := pair_prod _ hg
  dsimp only at he
  split at he
  · next hcy =>
    cases he
    exact ⟨s,List.map_map.symm,hcy,fun z hz =>
      ⟨frames_self L p x w hf _ (List.mem_map_of_mem hz), hwire z hz⟩⟩
  · contradiction

private lemma use_pairs (s : Pairs d x.t) {c : List (Part d x.t)}
    (he : s.map (output L x w (matrix (s.map Prod.snd))) = c)
    (hcy : cyclesOK (matrix (s.map Prod.snd)))
    (hg : ∀ z ∈ s, goodPair L p x w s z) :
    c ∈ decorate L p x w (c.map Part.hist) := by
  classical
  subst c
  refine List.mem_flatMap.mpr ⟨s.map Prod.fst,?_,?_⟩
  · rw [List.map_map]
    apply prod_build
    intro z hz
    change z.1 ∈ frames L p x w z.2.hist
    rw [(wire_data (hg z hz).2).1]
    exact (hg z hz).1
  · refine List.mem_filterMap.mpr ⟨s.map Prod.snd,?_,?_⟩
    · exact prod_build s _ _ _ fun z hz => (hg z hz).2
    · dsimp only
      rw [if_pos hcy,List.map_map]
      rfl

private lemma goodPair_mono {s u : Pairs d x.t} (hu : s ⊆ u) {z}
    (hz : goodPair L p x w s z) : goodPair L p x w u z := by
  obtain ⟨hs,hw⟩ := hz
  obtain ⟨qs,hq,he⟩ := List.mem_map.mp hw
  refine ⟨hs,List.mem_map.mpr ⟨qs,?_,he⟩⟩
  obtain ⟨l,hl,hq,ha⟩ := pair_prod _ hq
  rw [← hl,← hq]
  apply prod_build
  intro b hb
  refine restrict_arrow x w _ _ _ _ (ha b hb) ?_ ?_
  · intro a h _
    obtain ⟨F,hF,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hF
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (hu hv), h⟩
  · intro a h _
    obtain ⟨F,hF,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hF
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (hu hv), h⟩

private lemma static_data {I : IRec2 d} (hi : I.base.implicitShape = true)
    {q : Inc d} (hq : q ∈ rows I) : q.1.tgt = none ∧ q.1.ch ≠ .mat := by
  simp only [IRec.implicitShape,Bool.and_eq_true] at hi
  have hh := List.all_eq_true.mp hi.1.1.2 q.1 (List.of_mem_zip hq).1
  simp only [RowD.isStatic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
  refine ⟨Option.isNone_iff_eq_none.mp hh.1.2,?_⟩
  rcases hh.2 with he | he <;> simp [he]

private lemma static_pair {s : Pairs d x.t} {z} (hz : goodPair L p x w s z)
    (hi : z.2.recd.base.implicitShape = true) (u : Pairs d x.t) :
    goodPair L p x w u z := by
  obtain ⟨hs,hw⟩ := hz
  obtain ⟨qs,hq,he⟩ := List.mem_map.mp hw
  refine ⟨hs,List.mem_map.mpr ⟨qs,?_,he⟩⟩
  obtain ⟨l,hl,hq,ha⟩ := pair_prod _ hq
  rw [← hl,← hq]
  apply prod_build
  intro b hb
  have hr : b.2 ∈ rows z.2.recd := by
    rw [← he]
    change b.2 ∈ rows (D4.project z.1.recd.base qs)
    rw [proj_rows,← hq]
    exact List.mem_map_of_mem hb
  have ht := (static_data hi hr).1
  specialize ha b hb
  unfold arrows at ha ⊢
  by_cases hm : b.1.1.ch = .mat
  · rw [if_pos hm] at ha
    obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp ha
    simp only [matchInput,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hy
    obtain ⟨_,_,_,_,_,_,he'⟩ := hy
    rw [← he'] at ht
    contradiction
  rw [if_neg hm] at ha ⊢
  by_cases hd : demand b.1.1
  · rw [if_pos hd] at ha
    split at ha
    · obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp ha
      rw [(land_data hy).2] at ht
      contradiction
    · contradiction
  rwa [if_neg hd] at ha ⊢

private lemma static_matrix (F : Frame d t) (h : F.recd.base.implicitShape = true) :
    matrix [F] = [] := by
  simp only [matrix,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  simp [(static_data h hq).2]


private lemma static_fold (ms : List (Inc d)) (l : List (Inc d))
    (hl : ∀ q ∈ l, q.1.ch ≠ .mat) (b : Bool) :
    l.foldl (fun a q => a ^^ parity ms q) b = b := by
  induction l generalizing b with
  | nil => rfl
  | cons q l ih =>
    rw [List.foldl_cons,ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))]
    simp [parity,hl q List.mem_cons_self]

private lemma static_signed (ms : List (Inc d)) (I : IRec2 d)
    (hi : I.base.implicitShape = true) : signed ms I = I := by
  unfold signed
  dsimp only
  rw [static_fold _ _ (fun _ h => (static_data hi h).2)]

private lemma static_output (ms ns : List (Inc d)) (z : Frame d x.t × Frame d x.t)
    (hi : z.2.recd.base.implicitShape = true) : output L x w ms z = output L x w ns z := by
  have hr : roles z.2.hist z.2.recd ms = roles z.2.hist z.2.recd ns := by
    unfold roles
    dsimp only
    congr 1
    apply List.map_congr_left
    intro q hq
    simp only [parity,if_neg (static_data hi hq).2]
  unfold output emit
  dsimp only
  rw [static_signed ms _ hi,static_signed ns _ hi,hr]

private lemma matrix_add (u v : List (Frame d t)) : matrix (u ++ v) = matrix u ++ matrix v := by
  rw [matrix,List.flatMap_append,List.filter_append]
  rfl

/-- Every static frame in a decoration can be evaluated on its own.
This does not require the other records to be static. -/
theorem decorate_static {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ decorate L p x w hs) {I : Part d x.t} (hi : I ∈ c)
    (hI : I.recd.base.implicitShape = true) :
    [I] ∈ decorate L p x w [I.hist] := by
  obtain ⟨s,rfl,_,hg⟩ := obtain_pairs L p x w hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  change z.2.recd.base.implicitShape = true at hI
  refine use_pairs L p x w [z] (c := [output L x w (matrix (s.map Prod.snd)) z]) ?_ ?_ ?_
  · rw [List.map_singleton,static_output L x w _ (matrix (s.map Prod.snd)) z hI]
  · rw [List.map_singleton,static_matrix _ hI]
    simp [cyclesOK]
  · intro y hy
    rw [List.mem_singleton.mp hy]
    exact static_pair L p x w (hg _ hz) hI _

/-- Insert an isolated static frame at any cut in the list of records.
All existing wires are still available. The matrix rows remain in
exactly the same order, so every cycle and its sign are preserved. -/
theorem decorate_insert {hs : List (Replay d x.t)} {a b : List (Part d x.t)}
    (hc : a ++ b ∈ decorate L p x w hs) {I : Part d x.t}
    (hI : I.recd.base.implicitShape = true) (hi : [I] ∈ decorate L p x w [I.hist]) :
    a ++ I :: b ∈ decorate L p x w ((a ++ I :: b).map Part.hist) := by
  obtain ⟨s,he,hcy,hgood⟩ := obtain_pairs L p x w hc
  obtain ⟨u,v,rfl,hu,hv⟩ := List.map_eq_append_iff.mp he
  obtain ⟨t,ht,_,hg⟩ := obtain_pairs L p x w hi
  obtain ⟨z,hz,he⟩ := List.mem_map.mp
    (show I ∈ t.map (output L x w (matrix (t.map Prod.snd))) by rw [ht]; simp)
  have hstatic : z.2.recd.base.implicitShape = true := by rw [← he] at hI; exact hI
  have heq : matrix ((u ++ z :: v).map Prod.snd) = matrix ((u ++ v).map Prod.snd) := by
    have hmid : matrix (z.2 :: v.map Prod.snd) = matrix (v.map Prod.snd) := by
      simpa only [static_matrix _ hstatic,List.nil_append,List.singleton_append] using
        matrix_add [z.2] (v.map Prod.snd)
    rw [List.map_append,List.map_cons,matrix_add,hmid,List.map_append,matrix_add]
  refine use_pairs L p x w (u ++ z :: v) ?_ (heq.symm ▸ hcy) ?_
  · rw [heq,List.map_append,List.map_cons,hu,hv,static_output L x w _ (matrix (t.map Prod.snd))
      z hstatic,he]
  · have hsub : u ++ v ⊆ u ++ z :: v := by
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact goodPair_mono L p x w hsub (hgood _ (List.mem_append_left _ hy))
    rcases List.mem_cons.mp hy with rfl | hy
    · exact static_pair L p x w (hg _ hz) hstatic _
    · exact goodPair_mono L p x w hsub (hgood _ (List.mem_append_right _ hy))


/-- Reinsert an arbitrary family of static outputs, preserving the
order of both sublists. Their number need not be bounded in advance. -/
theorem decorate_merge (P : Part d x.t → Bool) (a b : List (Part d x.t))
    (hc : a ++ b.filter P ∈ decorate L p x w ((a ++ b.filter P).map Part.hist))
    (hi : ∀ I ∈ b, P I = false → I.recd.base.implicitShape = true ∧
      [I] ∈ decorate L p x w [I.hist]) :
    a ++ b ∈ decorate L p x w ((a ++ b).map Part.hist) := by
  induction b generalizing a with
  | nil => exact hc
  | cons I b ih =>
    have ht := fun J (hj : J ∈ b) => hi J (List.mem_cons_of_mem _ hj)
    have hh : (a ++ [I]) ++ b.filter P ∈
        decorate L p x w (((a ++ [I]) ++ b.filter P).map Part.hist) := by
      rw [List.append_assoc,List.singleton_append]
      cases hp : P I with
      | true =>
        simpa only [List.filter_cons,hp,↓reduceIte] using hc
      | false =>
        simp only [List.filter_cons,hp,Bool.false_eq_true,↓reduceIte] at hc
        obtain ⟨hs,hm⟩ := hi I List.mem_cons_self hp
        exact decorate_insert L p x w hc hs hm
    simpa only [List.append_assoc,List.singleton_append] using ih (a ++ [I]) hh ht

/-- Exact membership in the full menu, expressed using the restricted
menu and the singleton menus at the same word. -/
theorem decorate_iff (c : List (Part d x.t)) (hv : valid L x w c) (P : Part d x.t → Bool)
    (hd : ∀ I ∈ c, P I = false → I.recd.base.implicitShape = true ∧
      ∀ J ∈ c, I.recd.base.tmark ∉ J.recd.base.tgts) :
    c ∈ decorate L p x w (c.map Part.hist) ↔
      c.filter P ∈ decorate L p x w ((c.filter P).map Part.hist) ∧
      ∀ I ∈ c, P I = false → [I] ∈ decorate L p x w [I.hist] := by
  constructor
  · intro hc
    exact ⟨decorate_filter L p x w hc hv P hd,fun I hi h =>
      decorate_static L p x w hc hi (hd I hi h).1⟩
  · rintro ⟨hc,hi⟩
    exact decorate_merge L p x w P [] c hc fun I hI h => ⟨(hd I hI h).1,hi I hI h⟩

end CritFPTAS.CA1V2J.P21
