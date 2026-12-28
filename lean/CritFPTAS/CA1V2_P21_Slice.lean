import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Length
import CritFPTAS.CA1V2_P21_Source

/-!
# P21. Extraction at a free block of a D4 grouping

Use the permanent barriers to locate the two cuts. The support of the
recipe is then forced into the three separated regions by the work list.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.Slice
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 P3
open SC.Phi.N.lemmaB_inj_aux CritFPTAS.CA1V2J.P21.Path SourceCut
set_option maxHeartbeats 400000
variable {d t g : ℕ} {P : Finset ℕ} {l m v : List (Item d)} {B : Block d}

private theorem extreme (h : m.Pairwise (fun x y => x.hi + g < y.lo))
    (ho : ∀ i ∈ m, i.lo ≤ i.hi) {j : Item d} {xs : List (Item d)}
    (hm : m = j :: xs) (i : Item d) (hi : i ∈ m) : j.lo ≤ i.lo := by
  subst m
  rcases List.mem_cons.mp hi with rfl|hi
  · exact le_rfl
  · have := (List.pairwise_cons.mp h).1 _ hi
    have := ho _ List.mem_cons_self
    omega

private theorem ends (h : B.work.Pairwise (fun x y => x.hi + g < y.lo))
    (ho : ∀ i ∈ B.work, i.lo ≤ i.hi) :
    (∃ j ∈ B.work, j.lo = B.span.1) ∧ B.terminal ∈ B.work ∧
    ∀ i ∈ B.work, Right B.span.1 B.span.2 i := by
  have ht : B.terminal ∈ B.work := by simp [Block.work]
  have hm : ∃ j xs, B.work = j :: xs ∧ j.lo = B.span.1 := by
    cases he : B.stretch with
    | nil => exact ⟨B.terminal,[],by simp [Block.work,he],by simp [Block.span,he]⟩
    | cons w ws => exact ⟨.wd w,ws.map Item.wd ++ [B.terminal],by simp [Block.work,he],
        by simp [Block.span,he,Item.lo]⟩
  obtain ⟨j,xs,hj,hj'⟩ := hm
  refine ⟨⟨j,by rw [hj]; simp,hj'⟩,ht,fun i hi => ⟨hj' ▸ extreme h ho hj i hi,?_⟩⟩
  change i.hi ≤ B.terminal.hi
  rw [Block.work] at h hi
  rcases List.mem_append.mp hi with hi|hi
  · have := (List.pairwise_append.mp h).2.2 _ hi _ List.mem_cons_self
    have := ho _ ht
    omega
  · rw [List.mem_singleton.mp hi]

structure Region (g t : ℕ) (P : Finset ℕ) (l : List (Item d)) (B : Block d)
    (v : List (Item d)) : Prop where
  zone : Zone g t (B.span.1-g-1) B.span.1 B.span.2 (B.span.2+g+1)
  barriers : ∀ i ∈ P, i ≤ B.span.1-g-1 ∨ B.span.2+g+1 ≤ i ∧ i ≤ t
  left : ∀ i ∈ l, Left (B.span.1-g-1) i
  mid : ∀ i ∈ B.work, Right B.span.1 B.span.2 i
  right : ∀ i ∈ v, Right (B.span.2+g+1) t i
  last : v ≠ []
  free : ∀ i ∈ B.work, isOb i = false
  done : unfinishedAny (l ++ (B.work ++ v)) = false

theorem region (hg : 2 ≤ g) (hk : D4.kind B.terminal ≠ .wall)
    (hi : SC.Phi.Inv g (l ++ (B.work ++ v)))
    (hp : Barrier.Protected (P3.Cut.blockers t P) t (l ++ (B.work ++ v)))
    (hd : unfinishedAny (l ++ (B.work ++ v)) = false) : Region g t P l B v := by
  have hfree : ∀ i ∈ B.work, isOb i = false := by
    intro i h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      rfl
    · rw [List.mem_singleton.mp h]
      cases he : B.terminal
      · exact (hk (by rw [he]; rfl)).elim
      · rfl
  obtain ⟨_,hm,hl⟩ := List.pairwise_append.mp (P3.separated hi.gap hi.lohi)
  obtain ⟨hm,hv,hr⟩ := List.pairwise_append.mp hm
  obtain ⟨⟨j,hj,he⟩,ht,hmid⟩ := ends hm (fun i h => hi.lohi i (by simp [h]))
  have hbc : B.span.1 ≤ B.span.2 := by
    have h₁ := (hmid j hj).2
    have h₂ := hi.lohi j (by simp [hj])
    omega
  have hleft (i) (h : i ∈ l) : i.hi + g < B.span.1 :=
    he ▸ hl i h j (List.mem_append_left _ hj)
  have hright (i) (h : i ∈ v) : B.span.2 + g < i.lo := hr _ ht _ h
  have hbar (n) (hn : n ∈ P3.Cut.blockers t P) :
      n + g < B.span.1 ∨ B.span.2 + g < n := by
    obtain ⟨i,hi,h⟩ := hp.holds _ hn
    have h₀ : i.lo ≤ n ∧ n ≤ i.hi ∧ isOb i = true := by
      cases i with
      | wd => contradiction
      | ob => exact ⟨h.1,h.2,rfl⟩
    simp only [List.mem_append] at hi
    rcases hi with h|h|h
    · have := hleft i h
      omega
    · exact (Bool.noConfusion ((hfree i h).symm.trans h₀.2.2))
    · have := hright i h
      omega
  obtain ⟨y,hy,hyt,he'⟩ := hp.last
  have hv' : v ≠ [] := by
    intro h
    have h' : B.terminal = y := by
      simpa [h,Block.work] using hy
    subst y
    cases h : B.terminal with
    | ob => exact hk (by rw [h]; rfl)
    | wd => rw [h] at hyt; contradiction
  obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp hy
  have hvT (i) (hi' : i ∈ l ++ (B.work ++ v)) : i.hi ≤ t := by
    have h := P3.separated hi.gap hi.lohi
    rw [hu] at hi' h
    rcases List.mem_append.mp hi' with hi'|hi'
    · have := (List.pairwise_append.mp h).2.2 _ hi' _ List.mem_cons_self
      have := hi.lohi y (by rw [hu]; simp)
      omega
    · rw [List.mem_singleton.mp hi',he']
  have h₀ := hbar 0 (by simp [P3.Cut.blockers])
  have htt := hbar t (by simp [P3.Cut.blockers])
  obtain ⟨i,hiv⟩ := List.exists_mem_of_ne_nil v hv'
  have he₁ := hright _ hiv
  have he₂ := hvT i (by simp [hiv])
  have he₃ := hi.lohi i (by simp [hiv])
  refine ⟨⟨by omega,by omega,hbc,by omega,by omega⟩,?_,?_,hmid,?_,hv',hfree,hd⟩
  · intro n hn
    have hn' : n ∈ P3.Cut.blockers t P := by simp [P3.Cut.blockers,hn]
    have := hbar _ hn'
    obtain ⟨i,hi',hh⟩ := hp.holds _ hn'
    have he := hvT _ hi'
    have : n ≤ i.hi := by cases i with
      | wd => contradiction
      | ob => exact hh.2
    omega
  · intro i hi'
    have := hleft _ hi'
    unfold Left
    omega
  · intro i hi'
    exact ⟨hright _ hi',hvT i (by simp [hi'])⟩


section Groups
variable {a : Replay d t} {U V : List (Block d)} {ys : List (Item d)}
  {ws : List (WWord d)}

/-- Concatenation is allowed at any boundary with no pending stretch. -/
theorem group_append (hf : U ∈ group g a l ws) (hs : V ∈ group g a v []) :
    U ++ V ∈ group g a (l ++ v) ws := by
  induction l generalizing U ws with
  | nil =>
    cases ws <;> simp [group] at hf
    simpa [hf] using hs
  | cons y l ih =>
    cases y with
    | ob =>
      rw [group] at hf
      obtain ⟨l',hl,rfl⟩ := List.mem_map.mp hf
      rw [List.cons_append,group,List.append_assoc]
      exact List.mem_map.mpr ⟨_,ih hl,rfl⟩
    | wd u =>
      simp only [List.cons_append,group] at hf ⊢
      split at hf
      · contradiction
      rename_i hn
      rw [if_neg hn]
      split at hf
      · rename_i hc
        rw [if_pos hc]
        rcases List.mem_append.mp hf with h|h
        · obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp h
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih hbs,rfl⟩)
        · exact List.mem_append_right _ (ih h)
      · rename_i hc
        rw [if_neg hc]
        obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hf
        exact List.mem_map.mpr ⟨_,ih hbs,rfl⟩

private def Pending (ws : List (WWord d)) :=
  ∀ u ∈ ws, u.st.unfinished = false ∧ u.st.cdPiv.isSome = true

private theorem defer {us : List (WWord d)} (hw : Pending ws)
    (hf : U ∈ group g a ys (us ++ ws)) :
    U ∈ group g a (ws.map Item.wd ++ ys) us := by
  induction ws generalizing us with
  | nil => simpa using hf
  | cons z zs ih =>
    obtain ⟨hu,hc⟩ := hw z List.mem_cons_self
    rw [List.map_cons,List.cons_append,group,if_neg (by simp [hu]),if_pos hc]
    apply List.mem_append_right
    apply ih (fun u h => hw u (List.mem_cons_of_mem _ h))
    simpa using hf

private theorem wall_not_free {lo hi : ℕ} {att : List (SC.Phi.Rec d)}
    (hk : D4.kind B.terminal ≠ .wall) : B ∉ wallBlocks g a lo hi att ws := by
  intro h
  unfold wallBlocks at h
  split at h
  · contradiction
  rcases List.mem_cons.mp h with rfl|h
  · exact hk rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact hk rfl

private theorem cut_head {W T : List (Block d)} (hn : B ∉ W)
    (he : W ++ T = U ++ B :: V) :
    ∃ U', U = W ++ U' ∧ T = U' ++ B :: V := by
  rcases List.append_eq_append_iff.mp he with h|⟨_|⟨b,bs⟩,he',h⟩
  · exact h
  · exact ⟨[],by simpa using he'.symm,by simpa using h.symm⟩
  · exact (hn (he' ▸ List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.cons.inj h).1)))).elim

private theorem group_cut_aux (hk : D4.kind B.terminal ≠ .wall) (hw : Pending ws)
    (h : U ++ B :: V ∈ group g a ys ws) :
    ∃ l v, ws.map Item.wd ++ ys = l ++ (B.work ++ v) ∧
      U ∈ group g a l [] ∧ [B] ∈ group g a B.work [] ∧ V ∈ group g a v [] := by
  induction ys generalizing ws U with
  | nil =>
    rw [group] at h
    split at h <;> simp at h
  | cons y ys ih =>
    have next (W T : List (Block d)) (hW : W ∈ group g a [y] ws)
        (hU : U = W ++ T) (hT : T ++ B :: V ∈ group g a ys []) :
        ∃ l v, ws.map Item.wd ++ y :: ys = l ++ (B.work ++ v) ∧
          U ∈ group g a l [] ∧ [B] ∈ group g a B.work [] ∧ V ∈ group g a v [] := by
      obtain ⟨l,v,he,hl,hb,hv⟩ := ih (by simp [Pending]) hT
      change ys = _ at he
      refine ⟨(ws.map Item.wd ++ [y]) ++ l,v,by simp [he],?_,hb,hv⟩
      rw [hU]
      exact group_append (defer hw (by simpa using hW)) hl
    cases y with
    | ob lo hi att =>
      rw [group] at h
      obtain ⟨bs,hbs,he⟩ := List.mem_map.mp h
      obtain ⟨T,hu,ht⟩ := cut_head (wall_not_free hk) he
      exact next _ _ (by simp [group]) hu (ht ▸ hbs)
    | wd z =>
      rw [group] at h
      split at h
      · contradiction
      rename_i hn
      have close (hc : U ++ B :: V ∈ (group g a ys []).map (⟨ws,.wd z⟩ :: ·)) :
          ∃ l v, ws.map Item.wd ++ .wd z :: ys = l ++ (B.work ++ v) ∧
            U ∈ group g a l [] ∧ [B] ∈ group g a B.work [] ∧ V ∈ group g a v [] := by
        obtain ⟨bs,hbs,he⟩ := List.mem_map.mp hc
        have hw' : [⟨ws, .wd z⟩] ∈ group g a [.wd z] ws := by
          simp [group,hn]
        cases U with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj he
          exact ⟨[],_,by simp [Block.work],by simp [group],defer hw hw',hbs⟩
        | cons b U =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj he
          exact next [_] U hw' rfl hbs
      split at h
      · rename_i hc
        rcases List.mem_append.mp h with h|h
        · exact close h
        · have hw' : Pending (ws ++ [z]) := by
            intro u hu
            rcases List.mem_append.mp hu with hu|hu
            · exact hw _ hu
            rw [List.mem_singleton.mp hu]
            exact ⟨Bool.eq_false_iff.mpr hn,hc⟩
          simpa using ih hw' h
      · exact close h

/-- Splitting off a free block and splicing one in are inverse tests on
the actual grouping, including any stopped directions before the terminal. -/
theorem group_cut (hk : D4.kind B.terminal ≠ .wall) :
    U ++ B :: V ∈ group g a ys [] ↔
    ∃ l v, ys = l ++ (B.work ++ v) ∧
      U ∈ group g a l [] ∧ [B] ∈ group g a B.work [] ∧ V ∈ group g a v [] := by
  constructor
  · exact group_cut_aux hk (by simp [Pending])
  rintro ⟨l,v,rfl,h₁,h₂,h₃⟩
  exact group_append h₁ (group_append h₂ h₃)

end Groups


section Factor

private theorem group_free (g : ℕ) (a a' : Replay d t)
    (hw : ∀ y ∈ m, isOb y = false) (ws : List (WWord d)) :
    group g a m ws = group g a' m ws := by
  induction m generalizing ws with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | ob => exact (Bool.noConfusion (hw _ List.mem_cons_self))
    | wd =>
      specialize ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      simp only [group,ih]

private theorem empty_guard (a : Replay d t) (ha : a.walls = []) (g i : ℕ) :
    [] ∈ group g a (guardAt i) [] := by
  have e : D2.spans g t ∅ = [] := by simp [D2.spans,D2.runStarts,D2.closeSet]
  simp [guardAt,group,wallBlocks,wallSpans,ha,e]

variable {L : Plan d} {p : Par} {x : Instc d} {U V : List (Block d)}
  {i j k : Path.Index d x.t}

theorem source_eq (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ) (i : Path.Index d x.t) :
    (replayAt L p x P i).src = i.1.src := (perform_data _ _ _ _).1

theorem final_mem (hi : i ∈ indices L p x P) :
    replayAt L p x P i ∈ finals L p x P := by
  rw [finals_eq]
  exact List.mem_map_of_mem hi

theorem done_mem (hi : i ∈ indices L p x P) :
    unfinishedAny (replayAt L p x P i).work = false := by
  obtain ⟨_,ys,hh,hf⟩ := (mem_indices L p x P).mp hi
  unfold replayAt
  rwa [hh.work P]

abbrev Guarded (t : ℕ) (B : Block d) := guardAt 0 ++ B.work ++ guardAt t

abbrev Middle (g t : ℕ) (B : Block d) :=
  SourceCut.inside t (B.span.1-g-1) B.span.1 B.span.2 (B.span.2+g+1)

def SplitGroup (g : ℕ) (a : Replay d t) (l v : List (Item d)) (U V : List (Block d)) :=
  U ∈ group g a l [] ∧ V ∈ group g a v []

def Isolated (g : ℕ) (a : Replay d t) (B : Block d) :=
  a.walls = [] ∧ [B] ∈ group g a B.work []

theorem Isolated.grouped {a : Replay d t} (hi : Isolated g a B)
    (ha : a.work = Guarded t B) : [B] ∈ group g a a.work [] := by
  rw [ha]
  exact group_append (group_append (empty_guard a hi.1 g 0) hi.2) (empty_guard a hi.1 g t)

abbrev Full (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ) (l : List (Item d))
    (B : Block d) (v : List (Item d)) (U V : List (Block d)) :=
  {i : Ending L p x P (l ++ (B.work ++ v)) //
    SplitGroup L.block.g (replayAt L p x P i.val) l v U V ∧
    [B] ∈ group L.block.g (replayAt L p x P i.val) B.work []}

abbrev Strip (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ) (l v : List (Item d))
    (U V : List (Block d)) :=
  {j : Ending L p x P (l ++ v) //
    SplitGroup L.block.g (replayAt L p x P j.val) l v U V}

abbrev Single (L : Plan d) (p : Par) (x : Instc d) (B : Block d) :=
  {k : Positions L p x ∅ (Middle L.block.g x.t B) (Guarded x.t B) //
    Isolated L.block.g (replayAt L p x ∅ k.val) B}

structure Cut (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ) (B : Block d)
    (i j k : Path.Index d x.t) : Prop where
  project : Projection B.span.1 B.span.2 i j k
  fixed : (replayAt L p x P i).fixed = (replayAt L p x P j).fixed
  boundary : (replayAt L p x P i).boundary = (replayAt L p x P j).boundary
  walls : (replayAt L p x P i).walls = (replayAt L p x P j).walls

private def refineEquiv {α β γ : Type} {f : α → Prop} {u : β → Prop} {v : γ → Prop}
    (E : α ≃ β × γ) (h : ∀ i, f i ↔ u (E i).1 ∧ v (E i).2) :
    {i // f i} ≃ {j // u j} × {k // v k} where
  toFun i := (⟨_,((h i.val).mp i.property).1⟩,⟨_,((h i.val).mp i.property).2⟩)
  invFun z := ⟨E.symm (z.1.val,z.2.val),(h _).mpr (by
    rw [E.apply_symm_apply]
    exact ⟨z.1.property,z.2.property⟩)⟩
  left_inv _ := Subtype.ext (E.symm_apply_apply _)
  right_inv z := Prod.ext (Subtype.ext (congrArg Prod.fst (E.apply_symm_apply _)))
    (Subtype.ext (congrArg Prod.snd (E.apply_symm_apply _)))

/-- At fixed exterior work and fixed grouping the product is still exact.
Both the retained group and the one-block group refer to their own D3
replays. The equivalence counts indexed branches before decoration. -/
theorem factor_group (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hr : 1 ≤ p.R)
    (h : Region L.block.g x.t P l B v) (U V : List (Block d)) :
    ∃ E : Full L p x P l B v U V ≃ Strip L p x P l v U V × Single L p x B,
      ∀ i, Cut L p x P B i.val.val (E i).1.val.val (E i).2.val.val := by
  obtain ⟨E,hE⟩ := factor_free (L := L) (p := p) (x := x) hd hg hr h.zone
    h.barriers h.left h.mid h.right h.last h.free h.done
  refine ⟨refineEquiv E ?_,?_⟩
  · intro i
    obtain ⟨_,_,_,hw,hw'⟩ := hE i
    simp only [SplitGroup,Isolated,hw',group_congr _ hw,true_and]
    rw [group_free L.block.g (replayAt L p x P (E i).1.val)
        (replayAt L p x ∅ (E i).2.val) h.free]
  · intro i
    obtain ⟨he,hf,hb,hw,_⟩ := hE i.val
    exact ⟨he,hf,hb,hw⟩

theorem full_group (i : Full L p x P l B v U V) :
    let a := replayAt L p x P i.val.val
    U ++ B :: V ∈ group L.block.g a a.work [] := by
  dsimp only
  rw [i.val.property.2]
  exact group_append i.property.1.1 (group_append i.property.2 i.property.1.2)

theorem strip_group (j : Strip L p x P l v U V) :
    let a := replayAt L p x P j.val.val
    U ++ V ∈ group L.block.g a a.work [] := by
  dsimp only
  rw [j.val.property.2]
  exact group_append j.property.1 j.property.2

theorem single_group (k : Single L p x B) :
    let a := replayAt L p x ∅ k.val.val
    [B] ∈ group L.block.g a a.work [] :=
  k.property.grouped k.val.property.2.1

theorem extract_group (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hr : 1 ≤ p.R)
    {w : Word d x.t} (hi : i ∈ indices L p x (permanents x.P w))
    (hk : D4.kind B.terminal ≠ .wall)
    (hb : let a := replayAt L p x (permanents x.P w) i
          U ++ B :: V ∈ group L.block.g a a.work []) :
    ∃ l v, Region L.block.g x.t (permanents x.P w) l B v ∧
      ∃ j : Strip L p x (permanents x.P w) l v U V, ∃ k : Single L p x B,
        Cut L p x (permanents x.P w) B i j.val.val k.val.val := by
  have hm := final_mem hi
  have hv := (P3.layer_valid p x L w (n := rounds L p x (permanents x.P w)) hr hg hm).1
  have hp := P3.Barrier.layer_protected p x L w (n := rounds L p x (permanents x.P w)) hr hg hm
  have hf := done_mem hi
  obtain ⟨l,v,he,hl,hm',hv'⟩ := (group_cut hk).mp hb
  rw [he] at hv hp hf
  have hz := region hg hk hv hp hf
  obtain ⟨E,hE⟩ := factor_group (p := p) (L := L) (x := x) hd hg hr hz U V
  let a : Full L p x (permanents x.P w) l B v U V :=
    ⟨⟨i,hi,he⟩,⟨hl,hv'⟩,hm'⟩
  exact ⟨l,v,hz,(E a).1,(E a).2,hE a⟩

theorem insert_group (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hr : 1 ≤ p.R)
    (hz : Region L.block.g x.t P l B v)
    (j : Strip L p x P l v U V) (k : Single L p x B) :
    ∃ i : Full L p x P l B v U V, Cut L p x P B i.val.val j.val.val k.val.val := by
  obtain ⟨E,hE⟩ := factor_group (p := p) (L := L) (x := x) hd hg hr hz U V
  obtain ⟨i,he⟩ := E.surjective (j,k)
  exact ⟨i,by simpa [he] using hE i⟩

end Factor

end CritFPTAS.CA1V2J.P21.Slice
end
