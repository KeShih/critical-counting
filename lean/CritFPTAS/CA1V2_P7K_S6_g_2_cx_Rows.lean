import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Emit
import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Blocks

/-! Record data at an incidence. The directional gap is read from the first mark or from the issuing link. Source projection.md:134–169, placement.md:59. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G.CX
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7K P7K.S6
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option pp.maxSteps 1600
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (P7.slot0 hd)

theorem left_term {g t : ℕ} {b : D4.Block d} (hb : S3w.BlockOK g t b)
    {z : WWord d × Role × Side d} (hz : Sum.inl z ∈ tags b) : b.terminal = .wd z.1 := by
  rw [tags_eq hb] at hz
  rcases List.mem_append.mp hz with h|h
  · simp at h
  cases ht : b.terminal with
  | ob => simp [ht,termTags] at h
  | wd v =>
    cases hs : v.st <;> simp [ht,termTags,wordTags,hs] at h
    · rcases h with rfl | rfl <;> rfl
    · subst z; rfl

theorem right_term {g t : ℕ} {b : D4.Block d} (hb : S3w.BlockOK g t b)
    {v : WWord d} (hz : Sum.inr v ∈ tags b) : v ∈ b.stretch ∨ b.terminal = .wd v := by
  rw [tags_eq hb] at hz
  rcases List.mem_append.mp hz with h|h
  · left; simpa using h
  right
  cases ht : b.terminal with
  | ob => simp [ht,termTags] at h
  | wd u =>
    cases hs : u.st <;> simp [ht,termTags,wordTags,hs] at h
    rw [h]

def reads (w : Word d x.t) (e : List (Part d x.t)) (I J : IRec2 d) (q : D4.Inc d) (gap : Option ℕ) : Prop :=
    (q.2.nm.isSome → I.base.term = J.base.term) ∧
    (q.2.nm.isSome → (D4.rows I).filterMap D5.emission = (D4.rows J).filterMap D5.emission) ∧
    (q.1.ch = .stop → D5.stopGap I.base q.1.pos = D5.stopGap J.base q.1.pos) ∧
    (b22Row q → ∀ K : Option ℕ → ℂ,
      SC.KID.kAtFirstMark q.1.pos (x.t - q.1.pos) (P7.Stretch.allMarks (permanents x.P w) e)
        (fun n => K (some n)) (K none) = K gap)

theorem read_eq (w : Word d x.t) (hx : OK (L₀).K ε p x)
    {r : Replay d x.t} (hr : r ∈ P7.residual L₀ p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group (L₀).block.g r r.work [])
    {f a : Rows d} (hv : ∀ b ∈ bs, valid x w r f b) (ha : linked bs f a)
    (hw : MP.GenL p x w (bs.map (D4.restrictTo (L₀).block.g p.R r)) (batch hd (L₀).block.g p r bs f a))
    {b : D4.Block d} (hb : b ∈ bs) {k : Inc r} (hk : tag r k ∈ tags b) :
    let W := batch hd (L₀).block.g p r bs f a
    let I := (D4.emit L₀ x w (D4.matrix W) (frame hd (L₀).block.g p r f a b)).recd
    reads x w (MP.place L₀ x w W) I (recOf x s₀ r k) (f (tag r k)) (gapOf x r k) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have H := layout_of hd hx.1 hg hr hbs
  let W := batch hd (L₀).block.g p r bs f a
  let I := (D4.emit L₀ x w (D4.matrix W) (frame hd (L₀).block.g p r f a b)).recd
  cases k with
  | inl k =>
    let z := (sideIncs (words r.work)).get k
    have hz : z ∈ sideIncs (words r.work) := List.get_mem _ k
    have ht : b.terminal = .wd z.1 := left_term (H.ok b hb) hk
    have hn := (side_fields x w H hv hz).2.1
    have hne : (f (.inl z)).1.ch ≠ .stop := by
      have hs := side_ok x w H hv hz
      unfold sideMenuL at hs
      split at hs
      · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hs
        exact atSlotL_ch_ne_stop x w h
      · contradiction
    refine ⟨fun _ => ?_, fun _ => ?_, fun hs => (hne hs).elim, fun h => ?_⟩
    · change D4.termRec p.R (D4.restrictTo (L₀).block.g p.R r b).src
        (D4.terminal (D4.restrictTo (L₀).block.g p.R r b)) = z.1.toRec
      rw [S3w.restrict_terminal,ht]; rfl
    · change (D4.rows (frame hd (L₀).block.g p r f a b).recd).filterMap D5.emission =
        (D4.rows (canonRec s₀ z.1.toRec [] 0 (namedRows s₀ z.1))).filterMap D5.emission
      rw [rows_frame,rows_canon]
      exact named_emissions hd x w H hv ha hb ht
    · have h' : (f (.inl z)).2.nm.isNone = true := h.1
      simp [hn] at h'
  | inr k =>
    let v := (dirIncs (words r.work)).get k
    have hv' : v ∈ dirIncs (words r.work) := List.get_mem _ k
    obtain ⟨hp,hn⟩ := dir_fields x w H hv hv'
    obtain ⟨hm,hcd⟩ := List.mem_filter.mp hv'
    obtain ⟨i,hi⟩ : ∃ i, v.st = .CD i := by
      cases hs : v.st <;> simp [hs,WSt.cdPiv] at hcd
      exact ⟨_,rfl⟩
    have hpi : pivOf v = i := by simp [pivOf,hi,WSt.cdPiv]
    have hvm : P7.Stretch.vm v = i := by simp [P7.Stretch.vm,D4.mark,hi,WSt.cdPiv]
    have hnone : ¬ (f (.inr v)).2.nm.isSome := by simp [hn]
    refine ⟨fun h => (hnone h).elim, fun h => (hnone h).elim, ?_, ?_⟩
    · intro hs
      have hs' := (dir_ok x w H hv v hv').2.mp hs
      have hstr : v ∈ b.stretch := (right_term (H.ok b hb) hk).resolve_right
        (fun h => (H.terminal hb h).2 hs')
      change D5.stopGap (D4.skeleton p.R (D4.restrictTo (L₀).block.g p.R r b) (slot hd f b.terminal))
          (f (.inr v)).1.pos = D5.stopGap
            (canonRec s₀ v.toRec [pivOf v] (P7.Stretch.following r v) []).base (f (.inr v)).1.pos
      rw [hp,hpi, stopGap_of_genL hd Q ε h p x w hx hr hbs hb hstr hi, hvm]
      simp [D5.stopGap,canonRec]
    · intro _ K
      have hm' : Item.wd v ∈ r.work := by
        unfold words at hm
        obtain ⟨it,hit,he⟩ := List.mem_filterMap.mp hm
        cases it with
        | ob => simp at he
        | wd u => simp only [Option.some.injEq] at he; subst u; exact hit
      have hf : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
      have hnext := P7.Stretch.next_group hd hx.1 hg hf hbs hm'
      have he : (f (tag r (.inr k))).1.pos = P7.Stretch.vm v :=
        hp.trans (hpi.trans hvm.symm)
      rw [he, allMarks_of_genL hd Q ε h p x w hx hr hbs hw]
      exact hnext.eval (fun n => K (some n)) (K none)

end CritFPTAS.CA1V2J.P7K.S6.G.CX
