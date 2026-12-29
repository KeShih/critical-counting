import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Single

/-!
# P21. Centered priorities of an isolated path

P3's forward mark invariant ensures that a final direction carries no
centered row. For the converse needed for P, a source without centered
rows can never create a mark or a completed P.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Marks
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open D2 D3 D4 P3 P3.Cut
open CritFPTAS.CA1V2J.P21.Path Slice
open private Path.move_spec from CritFPTAS.CA1V2_P21_Path
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {d t g n : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {a : Replay d x.t} {b c y : Item d} {v : WWord d} {es : List (Ev d)}

def Plain : Item d → Prop
  | .ob .. => True
  | .wd u => u.mrk = false ∧ u.st.isCP = false

private theorem state {n : ℕ} {xs : List (Side d)} {j : Option ℕ} {st : WSt d}
    (h : stOf false n xs j = some st) : st.isCP = false := by
  simp only [stOf,Bool.false_and,Bool.false_eq_true,Bool.not_false,Bool.true_and,if_false] at h
  split at h
  · split at h <;> cases h
    rfl
  · split at h
    · split at h <;> cases h <;> rfl
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

private theorem classify {r : SC.Phi.Rec d} {xs : List (Side d)} {l k : Bool}
    (hb : Plain b) (hc : Plain c)
    (h : clNew b r false xs l k c = some y) : Plain y := by
  have hl : ((jw l b).any fun w => w.mrk) = false := by
    cases b <;> cases l <;> simp [Plain,jw] at hb ⊢
    exact hb.1
  have hk : ((jw k c).any fun w => w.st.isCP) = false := by
    cases c <;> cases k <;> simp [Plain,jw] at hc ⊢
    exact hc.2
  unfold clNew at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · unfold attNew at h
    split at h <;> cases h <;> trivial
  · simp only [hl,hk,Bool.false_or] at h
    obtain ⟨_,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,state hs⟩

private theorem pair {r : SC.Phi.Rec d} {xs : List (Side d)} {l k : Option D3.Span}
    (hb : Plain b) (hv : v.mrk = false) (hc : Plain c)
    (h : nwPair g b v c r xs l k es = some y) : Plain y := by
  have hp {o o' : ROut d} (h : pairNew b v c r xs o o' = some y) : Plain y := by
    simp only [pairNew,hv] at h
    exact classify hb hc h
  unfold nwPair at h
  split at h
  · exact hp h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact hp h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact hp h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact hp h
  · contradiction

private def PlainBranch : Br d → Prop
  | .fin _ _ st m => m = false ∧ st.isCP = false
  | _ => True

private theorem chain {B : Br d} {ls : List (Ev d)} {i : ℕ}
    (h : chBr v ls i es = some B) (hv : v.mrk = false) : PlainBranch B := by
  unfold chBr at h
  split at h
  · cases h
    exact ⟨hv,rfl⟩
  · split at h
    · split at h <;> cases h
      exact ⟨hv,rfl⟩
    · cases h
      trivial
  · cases h
    trivial
  · cases h
    trivial
  · contradiction

private theorem branch {B : Br d} (h : brOf v es = some B) (hv : v.mrk = false) :
    PlainBranch B := by
  unfold brOf at h
  rw [hv] at h
  split at h <;> first | contradiction | exact chain h hv | (cases h; simp [PlainBranch,WSt.isCP])

private theorem advance_plain (hb : Plain b) (hv : Plain (.wd v)) (hc : Plain c)
    (h : nw g b v c es = some y) : Plain y := by
  obtain ⟨B,hB,hn⟩ := Option.bind_eq_some_iff.mp h
  have he := branch hB hv.1
  cases B with
  | fin =>
    simp only [nwBr,Option.some.injEq] at hn
    subst y
    exact he
  | pair => exact pair hb hv.1 hc hn
  | tp =>
    simp only [nwBr] at hn
    split at hn
    · cases c with
      | ob => cases hn; trivial
      | wd w =>
        have hc' := hc.2
        cases ht : w.st <;> simp [tpNew,ht] at hn <;> subst y <;>
          simp [Plain,hv.1,hc.1,WSt.isCP]
        simp [ht,WSt.isCP] at hc'
    · contradiction
  | tm =>
    simp only [nwBr] at hn
    split at hn
    · cases b with
      | ob => cases hn; trivial
      | wd w =>
        simp only [tmNew] at hn
        split at hn
        · cases hn
          exact ⟨hb.1,rfl⟩
        · contradiction
    · contradiction

private theorem advance_all {xs : List (Item d)} {r : Move d}
    (hp : ∀ u ∈ xs, Plain u) (hm : r ∈ moves g xs) : ∀ u ∈ r.work, Plain u := by
  obtain ⟨hf,_,hy⟩ := Path.move_spec hm
  rw [(focus_spec hf).1] at hp
  have h := advance_plain (hp r.left (by simp)) (hp (.wd r.word) (by simp))
    (hp r.right (by simp)) hy
  have hl := hp r.left (by simp)
  have hr := hp r.right (by simp)
  simp only [List.forall_mem_append,List.forall_mem_cons] at hp
  cases h₁ : jLE r.events <;> cases h₂ : jRE r.events <;>
    simp only [Move.work,wrap,h₁,h₂,Bool.false_eq_true,if_false,if_true,
      List.forall_mem_append,List.forall_mem_cons] <;> simp [h,hl,hr] <;> exact ⟨hp.1,hp.2.2.2.2⟩

theorem sentinel_plain (ha : a ∈ P23.sentinel L p x n) (he : a.src.centered = ∅) :
    ∀ u ∈ a.work, Plain u := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    change s.centered = ∅ at he
    intro y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    unfold item
    split
    · simp [Plain,freeWord,he,lastState]
      split <;> first | rfl | split <;> rfl
    · trivial
  | succ n ih =>
    rw [P23.sentinel_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      exact advance_all (ih hb he) (branch_mem hj)
    · rw [List.mem_singleton] at h
      subst a
      exact ih hb he

theorem sentinel_covered (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ P23.sentinel L p x n) : P3.Marks.Covered a.src a.work := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact P3.Marks.start_covered L.block.g p.R ∅ hs
  | succ n ih =>
    rw [P23.sentinel_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g a'.work := branch_mem hi
      obtain ⟨hf,_,hy⟩ := Path.move_spec hm
      have he := (focus_spec hf).1
      have hv := (P23.sentinel_valid L p x hr hg ha').1
      have hgap := hv.gap
      rw [he] at hgap
      have h := gap_win hgap
      exact (ih ha').step he (P3.Marks.nw_pres (b := r.left) (c := r.right) (v := r.word)
        (by omega) (by omega) (hv.lohi (.wd r.word) (by rw [he]; simp))
        (hv.lohi r.left (by rw [he]; simp)) (hv.lohi r.right (by rw [he]; simp)) hy)
    · rw [List.mem_singleton] at h
      subst a
      exact ih ha'


theorem centered (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {B : Block d} (hk : D4.kind B.terminal ≠ .wall)
    (k : Grouped L p x ∅ [B]) :
    let a := replayAt L p x ∅ k.val
    let s := (restrictTo L.block.g p.R a B).src
    (D4.kind B.terminal = .P → s.centered.Nonempty) ∧
    (D4.kind B.terminal = .D → s.centered = ∅) := by
  let a := replayAt L p x ∅ k.val
  have ha : a ∈ finals L p x ∅ := final_mem k.property.1
  obtain ⟨v,hv⟩ : ∃ v, B.terminal = .wd v := by
    cases ht : B.terminal with
    | ob => exact (hk (by rw [ht]; rfl)).elim
    | wd => exact ⟨_,rfl⟩
  obtain ⟨_,hc,_,_⟩ := P23.single_free hd L p x hr hg ha k.property.2 hv
  obtain ⟨z,hz⟩ := recover_single hd hr hg k.property.1 hk k.property.2
  have hw : a.work = Guarded x.t B := by
    unfold a
    rw [← hz]
    exact z.val.property.2.1
  change a ∈ P23.sentinel L p x (rounds L p x ∅) at ha
  have hu : ∀ i ∈ support p.R a.src, D4.inside B.span i := by
    unfold a
    rw [← hz,source_eq]
    exact fun _ hi => (mem_filter.mp (z.val.property.2.2 hi)).2
  have hs : (restrictTo L.block.g p.R a B).src = a.src :=
    P23.restrict_all (P23.sentinel_reach L p x ha).1 hu
  have ht := (P23.sentinel_valid L p x hr hg ha).1
  have hp := P23.sentinel_protected L p x hr hg ha
  have hf : unfinishedAny a.work = false := done_mem k.property.1
  have he := hw.trans (List.append_assoc _ _ _)
  rw [he] at ht hp hf
  have hl := (Slice.region hg hk ht hp hf).zone.west
  change (D4.kind B.terminal = .P → (restrictTo L.block.g p.R a B).src.centered.Nonempty) ∧
    (D4.kind B.terminal = .D → (restrictTo L.block.g p.R a B).src.centered = ∅)
  rw [hs,hv]
  constructor
  · intro hP
    apply nonempty_iff_ne_empty.mpr
    intro hn
    have hmem : Item.wd v ∈ a.work := by simp [hw,Guarded,Block.work,hv]
    have hplain := (sentinel_plain ha hn _ hmem).2
    change kindOf v.st = .P at hP
    cases hv' : v.st <;> simp [hv',kindOf,WSt.isCP] at hP hplain
  · intro hD
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := P3.used_mem (R := p.R) (P23.sentinel_reach L p x ha).1 i
      (P3.centered_used (P23.sentinel_reach L p x ha).1 i hi)
    have h₁ := of_decide_eq_true (hu _ hm)
    obtain ⟨y,hy,hy'⟩ := sentinel_covered hr hg ha i hi
    rw [hw,Guarded,Block.work,hv] at hy
    simp only [Path.guardAt,List.mem_append,List.mem_singleton,List.mem_map] at hy
    rcases hy with ((h|h|h)|h)
    · subst y
      have h₂ : i.val ≤ 0 := hy'.2.1
      omega
    · obtain ⟨u,hu,rfl⟩ := h
      have hc' := hc _ hu
      have hst : u.st.unfinished = true ∨ u.st.isCP = true := hy'.2.2.2
      cases h' : u.st <;> simp [h',WSt.cdPiv,WSt.unfinished,WSt.isCP] at hc' hst
    · subst y
      have hst : v.st.unfinished = true ∨ v.st.isCP = true := hy'.2.2.2
      change kindOf v.st = .D at hD
      cases h' : v.st <;> simp [h',kindOf,WSt.unfinished,WSt.isCP] at hD hst
    · subst y
      have h₂ : x.t ≤ i.val := hy'.1
      omega

end CritFPTAS.CA1V2J.P21.Marks
end
