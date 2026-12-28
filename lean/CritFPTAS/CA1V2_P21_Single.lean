import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Slice
import CritFPTAS.CA1V2_P12_Group

/-!
# P21. Isolated histories

A free one-block grouping on the D9 side has just the two original
sentinels. This identifies the isolated positions used in the cut
equivalence with actual single-block branch positions.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.Slice
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 P3 D3
open SC.Phi.N.lemmaB_inj_aux CritFPTAS.CA1V2J.P21.Path SourceCut
set_option maxHeartbeats 500000
variable {d t g : ℕ} {l m v : List (Item d)} {B : Block d}
  {L : Plan d} {p : Par} {x : Instc d}

private theorem obstacles {r : Move d} (h : r ∈ moves g l)
    {u : WWord d} (he : r.result = .wd u) :
    r.work.filter isOb = l.filter isOb := by
  obtain ⟨hf,_,hy⟩ := Coordinates.move_focus (l := ⟨l,fun _ _ => 1,[]⟩) h
  have hh := (nw_key hy).1.1
  rw [he] at hh
  have hl : jLE r.events = true → isOb r.left = false := by
    intro h'
    simp [h',isOb] at hh
    exact hh.1
  have hr : jRE r.events = true → isOb r.right = false := by
    intro h'
    simp [h',isOb] at hh
    exact hh.2
  have e := (focus_spec hf).1
  change l = _ at e
  rw [e]
  have free (w : WWord d) : isOb (.wd w) = false := rfl
  cases h₁ : jLE r.events <;> cases h₂ : jRE r.events
  · simp [Move.work,wrap,he,h₁,h₂,List.filter_cons,free]
  · simp [Move.work,wrap,he,h₁,h₂,List.filter_cons,hr h₂,free]
  · simp [Move.work,wrap,he,h₁,h₂,List.filter_cons,hl h₁,free]
  · simp [Move.work,wrap,he,h₁,h₂,hl h₁,hr h₂,free]

private theorem clean {n : ℕ} {a : Replay d x.t} (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ P23.sentinel L p x n) (hc : P23.Clean a) :
    a.work.filter isOb = (start L p x ∅ a.src).work.filter isOb ∧
    a.walls = (start L p x ∅ a.src).walls := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have hn := (P23.sentinel_valid L p x hr hg ha).1
    have ht := P23.time_bound L p x hr hg ha
    rw [P23.sentinel_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (P23.sentinel_valid L p x hr hg hb).1
      obtain ⟨hc',u,hu⟩ := P23.clean_advance hg hi hm hn ht hc
      obtain ⟨h₁,h₂⟩ := ih hb hc'
      exact ⟨(obstacles hm hu).trans h₁,by simpa [advance,Move.walls,hu,isOb] using h₂⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ih hb hc


private theorem init {b c a e : ℕ} {r : P3.Cut.Recipe d t} {R : ℕ}
    (Z : Zone g t a b c e) (hv : r.Valid) (hu : D2.support R r.src ⊆ SourceCut.inside t a b c e) :
    (P3.Cut.seed g R ∅ r).work.filter isOb = guardAt 0 ++ guardAt t ∧
    (P3.Cut.seed g R ∅ r).walls = [] := by
  have h₁ := Subset.trans hu (filter_subset _ _)
  have h₂ := mask_self hv (R := R) (f := D4.inside (b,c)) (fun _ h => (mem_filter.mp (hu h)).2)
  have hw := Z.isolated_walls hv h₁
  rw [h₂] at hw
  refine ⟨?_,hw⟩
  obtain ⟨_,m,_,_,_,_,hm,_,_,_,he⟩ := Z.work hv h₁ (P := ∅) (by simp)
  rw [h₂] at he
  have hf : m.filter isOb = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    have hy' : y ∈ (P3.Cut.seed g R ∅ r).work := by rw [he]; simp [hy]
    obtain ⟨z,_,hz⟩ := List.mem_map.mp hy'
    have hyb := hm _ hy
    have h₀ := Z.west
    have he' := Z.east
    have ht := Z.bound
    subst y
    simp only [D2.item] at hyb ⊢
    split
    · simp [isOb]
    rename_i hd
    exfalso
    apply hd
    apply disjoint_left.mpr
    intro i hi hj
    simp only [mem_insert,notMem_empty,or_false] at hi
    rw [mem_Icc] at hj
    simp only [if_neg hd,Right,Item.lo,Item.hi] at hyb
    omega
  rw [he]
  simp [guardAt,hf,isOb,List.filter_cons]


private theorem only_ob (h : words l = []) : l.filter isOb = l := by
  apply List.filter_eq_self.mpr
  intro y hy
  cases y with
  | ob => rfl
  | wd u =>
    have hm := mem_words hy
    rw [h] at hm
    contradiction

private theorem ends_forced {u : WWord d} (he : B.terminal = .wd u)
    (h : Region g t ∅ l B v)
    (hp : Barrier.Protected (P3.Cut.blockers t ∅) t (l ++ (B.work ++ v)))
    (hw : words (l ++ (B.work ++ v)) = B.stretch ++ [u])
    (ho : (l ++ (B.work ++ v)).filter isOb = guardAt 0 ++ guardAt t) :
    l = guardAt 0 ∧ v = guardAt t := by
  have hne : l ≠ [] := by
    obtain ⟨i,hi,h₀⟩ := hp.holds 0 (by simp [P3.Cut.blockers])
    have hi₀ : i.lo ≤ 0 := by cases i with
      | ob => exact h₀.1
      | wd => contradiction
    rcases List.mem_append.mp hi with hi|hi
    · exact List.ne_nil_of_mem hi
    have := h.zone.west
    rcases List.mem_append.mp hi with hi|hi
    · have := (h.mid i hi).1
      omega
    · have := (h.right i hi).1
      omega
  have add (l v : List (Item d)) : words (l ++ v) = words l ++ words v := by
    simp only [words,List.filterMap_append]
  have hw' : words B.work = B.stretch ++ [u] := by
    simp [Block.work,he,words,List.filterMap_map]
  rw [add,add,hw'] at hw
  have hlen := congrArg List.length hw
  simp only [List.length_append] at hlen
  have hl := only_ob (l := l) (List.length_eq_zero_iff.mp (by omega))
  have hv := only_ob (l := v) (List.length_eq_zero_iff.mp (by omega))
  have hf : B.work.filter isOb = [] :=
    List.filter_eq_nil_iff.mpr (fun i hi => by simp [h.free i hi])
  rw [List.filter_append,List.filter_append,hl,hv,hf,List.nil_append] at ho
  have hne' := h.last
  cases l with
  | nil => contradiction
  | cons i l =>
    obtain ⟨rfl,he⟩ := List.cons.inj ho
    cases l with
    | nil => exact ⟨rfl,he⟩
    | cons i l =>
      have := (List.cons.inj he).2
      simp [hne'] at this

theorem recover_single (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {k : Path.Index d x.t} (hi : k ∈ indices L p x ∅)
    (hk : D4.kind B.terminal ≠ .wall)
    (hb : let a := replayAt L p x ∅ k
          [B] ∈ group L.block.g a a.work []) :
    ∃ z : Single L p x B, z.val.val = k := by
  let a := replayAt L p x ∅ k
  have ha : a ∈ finals L p x ∅ := final_mem hi
  obtain ⟨u,he⟩ : ∃ u, B.terminal = .wd u := by
    cases e : B.terminal with
    | ob => exact (hk (by rw [e]; rfl)).elim
    | wd => exact ⟨_,rfl⟩
  obtain ⟨hw,_,hc,hs⟩ := P23.single_free hd L p x hr hg ha hb he
  change a ∈ P23.sentinel L p x (rounds L p x ∅) at ha
  have hv := (P23.sentinel_valid L p x hr hg ha).1
  have hp := P23.sentinel_protected L p x hr hg ha
  have hd' : unfinishedAny a.work = false := done_mem hi
  obtain ⟨l,v,h,_,hm,_⟩ := (group_cut (a := a) (ys := a.work) (U := []) (V := [])
    (g := L.block.g) hk).mp hb
  rw [h] at hv hp hd'
  have hz := region (P := ∅) hg hk hv hp hd'
  have hsrc : a.src = k.1.src := source_eq L p x _ _
  have hu : D2.support p.R k.1.src ⊆ Middle L.block.g x.t B := by
    rw [← hsrc]
    intro i hi
    obtain ⟨w,hw',hi'⟩ := hs i hi
    rw [hw] at hw'
    have hmem : Item.wd w ∈ B.work := by
      rcases List.mem_append.mp hw' with hw'|hw'
      · exact List.mem_append_left _ (List.mem_map_of_mem hw')
      rw [List.mem_singleton.mp hw',Block.work,he]; simp
    have h' : B.span.1 ≤ i ∧ i ≤ B.span.2 :=
      ⟨(hz.mid _ hmem).1.trans (mem_Icc.mp hi').1,
        (mem_Icc.mp hi').2.trans (hz.mid _ hmem).2⟩
    exact mem_filter.mpr ⟨in_area.mpr (Or.inr (Or.inl h')),decide_eq_true h'⟩
  obtain ⟨h₁,h₂⟩ := init hz.zone ((mem_indices _ _ _ _).mp hi).1 hu
  obtain ⟨ho,hw'⟩ := clean hr hg ha hc
  rw [hsrc] at ho hw'
  have ho' := ho.trans h₁
  rw [h] at ho' hw
  obtain ⟨rfl,rfl⟩ := ends_forced he hz hp hw ho'
  exact ⟨⟨⟨k,hi,by simpa [Guarded] using h,hu⟩,hw'.trans h₂,hm⟩,rfl⟩


/-- A raw branch with a specified D4 grouping. Distinct zipIdx paths
are retained even if later observations on them agree. -/
abbrev Grouped (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    (bs : List (Block d)) :=
  {i : Path.Index d x.t // i ∈ indices L p x P ∧
    let a := replayAt L p x P i
    bs ∈ group L.block.g a a.work []}

variable {P : Finset ℕ} {U V : List (Block d)} {w : Word d x.t}

private def one (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) :
    Single L p x B ≃ Grouped L p x ∅ [B] :=
  Equiv.ofBijective (fun i => ⟨i.val.val,i.val.property.1,single_group i⟩) (by
    constructor
    · intro i j hij
      have h : i.val.val = j.val.val := congrArg (fun z : Grouped L p x ∅ [B] => z.val) hij
      exact Subtype.ext (Subtype.ext h)
    · intro i
      obtain ⟨z,hz⟩ := recover_single hd hr hg i.property.1 hk i.property.2
      exact ⟨z,Subtype.ext hz⟩)

abbrev Location (L : Plan d) (t : ℕ) (P : Finset ℕ) (B : Block d) :=
  {r : List (Item d) × List (Item d) // Region L.block.g t P r.1 B r.2}

def Room (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    (U : List (Block d)) (B : Block d) (V : List (Block d)) (i : Path.Index d x.t) : Prop :=
  ∃ l v, Region L.block.g x.t P l B v ∧ (replayAt L p x P i).work = l ++ v ∧
    SplitGroup L.block.g (replayAt L p x P i) l v U V

abbrev Exterior (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    (U : List (Block d)) (B : Block d) (V : List (Block d)) :=
  {j : Grouped L p x P (U ++ V) // Room L p x P U B V j.val}

private theorem left_eq {l' m' : List (Item d)} {a : ℕ}
    (h : l ++ m = l' ++ m')
    (hl : ∀ y ∈ l, Left a y) (hl' : ∀ y ∈ l', Left a y)
    (hm : ∀ y ∈ m, a < y.lo) (hm' : ∀ y ∈ m', a < y.lo)
    (hi : ∀ y ∈ l ++ m, y.lo ≤ y.hi) : l = l' := by
  have get (u v : List (Item d)) (hu : ∀ y ∈ u, Left a y) (hv : ∀ y ∈ v, a < y.lo)
      (ho : ∀ y ∈ u ++ v, y.lo ≤ y.hi) :
      (u ++ v).filter (fun y => decide (y.hi ≤ a)) = u := by
    rw [List.filter_append,List.filter_eq_self.mpr (fun y hy => decide_eq_true (show y.hi ≤ a from hu y hy)),
      List.filter_eq_nil_iff.mpr (fun y hy => by
        have := (hv _ hy).trans_le (ho _ (List.mem_append_right _ hy))
        simp [this.not_ge]),List.append_nil]
  exact (get l m hl hm hi).symm.trans (h ▸ get l' m' hl' hm' (h ▸ hi))

private theorem right {r : Location L t P B} (i) (hi : i ∈ B.work ++ r.val.2) :
    B.span.1 - L.block.g - 1 < i.lo := by
  have h := r.property
  have := h.zone.west
  have := h.zone.middle
  rcases List.mem_append.mp hi with hi|hi
  · have := (h.mid i hi).1
    omega
  · have := (h.right i hi).1
    omega

private theorem lohi (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {i : Path.Index d x.t}
    (hi : i ∈ indices L p x (permanents x.P w)) :
    ∀ y ∈ (replayAt L p x (permanents x.P w) i).work, y.lo ≤ y.hi :=
  (P3.layer_valid p x L w (n := rounds L p x (permanents x.P w)) hr hg (final_mem hi)).1.lohi

abbrev Whole (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    (U : List (Block d)) (B : Block d) (V : List (Block d)) :=
  (z : Location L x.t P B) × Full L p x P z.val.1 B z.val.2 U V

abbrev Outer (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
    (U : List (Block d)) (B : Block d) (V : List (Block d)) :=
  (z : Location L x.t P B) × Strip L p x P z.val.1 z.val.2 U V

private def whole (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) :
    Whole L p x (permanents x.P w) U B V ≃
    Grouped L p x (permanents x.P w) (U ++ B :: V) :=
  Equiv.ofBijective (fun i => ⟨i.2.val.val,i.2.val.property.1,full_group i.2⟩) (by
    constructor
    · rintro ⟨z,i⟩ ⟨z',i'⟩ he
      have hh : i.val.val = i'.val.val := congrArg Subtype.val he
      have eq := i.val.property.2
      have ho := lohi hr hg i.val.property.1
      rw [eq] at ho
      rw [hh,i'.val.property.2] at eq
      have hl := left_eq eq.symm z.property.left z'.property.left (right (r := z)) (right (r := z')) ho
      have hv : z.val.2 = z'.val.2 := by
        rw [hl] at eq
        exact (List.append_cancel_left (List.append_cancel_left eq)).symm
      have hz : z = z' := Subtype.ext (Prod.ext hl hv)
      subst z'
      exact congrArg (Sigma.mk z) (Subtype.ext (Subtype.ext hh))
    · intro i
      have h := i.property.1
      have hv := (P3.layer_valid p x L w (n := rounds L p x (permanents x.P w))
        hr hg (final_mem h)).1
      have hp := P3.Barrier.layer_protected p x L w (n := rounds L p x (permanents x.P w))
        hr hg (final_mem h)
      have hf := done_mem h
      obtain ⟨l,v,he,hl,hm,hr'⟩ := (group_cut hk).mp i.property.2
      rw [he] at hv hp hf
      exact ⟨⟨⟨(l,v),region hg hk hv hp hf⟩,⟨⟨i.val,h,he⟩,⟨hl,hr'⟩,hm⟩⟩,rfl⟩)

private def outer (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    Outer L p x (permanents x.P w) U B V ≃ Exterior L p x (permanents x.P w) U B V :=
  Equiv.ofBijective (fun i =>
    ⟨⟨i.2.val.val,i.2.val.property.1,strip_group i.2⟩,
      i.1.val.1,i.1.val.2,i.1.property,i.2.val.property.2,i.2.property⟩) (by
    constructor
    · rintro ⟨z,i⟩ ⟨z',i'⟩ he
      have hh : i.val.val = i'.val.val := congrArg (fun j => j.val.val) he
      have eq := i.val.property.2
      have ho := lohi hr hg i.val.property.1
      rw [eq] at ho
      rw [hh,i'.val.property.2] at eq
      have hl := left_eq eq.symm z.property.left z'.property.left
        (fun _ h => right (r := z) _ (List.mem_append_right _ h))
        (fun _ h => right (r := z') _ (List.mem_append_right _ h)) ho
      have hv : z.val.2 = z'.val.2 := by
        rw [hl] at eq
        exact (List.append_cancel_left eq).symm
      have hz : z = z' := Subtype.ext (Prod.ext hl hv)
      subst z'
      exact congrArg (Sigma.mk z) (Subtype.ext (Subtype.ext hh))
    · intro i
      obtain ⟨l,v,hz,he,hg'⟩ := i.property
      exact ⟨⟨⟨(l,v),hz⟩,⟨⟨i.val.val,i.val.property.1,he⟩,hg'⟩⟩,rfl⟩)

/-- The free-block cut, with the exterior work allowed to vary. The
right factor uses every one-block D9 grouping at this block. -/
theorem factor (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) (w : Word d x.t) (U V : List (Block d)) :
    let P := permanents x.P w
    ∃ E : Grouped L p x P (U ++ B :: V) ≃ Exterior L p x P U B V × Grouped L p x ∅ [B],
      ∀ i, Cut L p x P B i.val (E i).1.val.val (E i).2.val := by
  let P := permanents x.P w
  let F (z : Location L x.t P B) := Full L p x P z.val.1 B z.val.2 U V
  let G (z : Location L x.t P B) := Strip L p x P z.val.1 z.val.2 U V
  have aux (z : Location L x.t P B) : ∃ e : F z ≃ G z × Single L p x B,
      ∀ i, Cut L p x P B i.val.val (e i).1.val.val (e i).2.val.val :=
    factor_group hd hg hr z.property U V
  choose e he using aux
  let A : Whole L p x P U B V ≃ Grouped L p x P (U ++ B :: V) := whole hr hg hk
  let D : Outer L p x P U B V ≃ Exterior L p x P U B V := outer hr hg
  let H : Single L p x B ≃ Grouped L p x ∅ [B] := one hd hr hg hk
  refine ⟨A.symm.trans ((Equiv.sigmaCongrRight e).trans
    ((Equiv.sigmaProdDistrib G _).symm.trans (D.prodCongr H))),?_⟩
  intro i
  obtain ⟨⟨z,j⟩,rfl⟩ := A.surjective i
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact he z j

end CritFPTAS.CA1V2J.P21.Slice
end
