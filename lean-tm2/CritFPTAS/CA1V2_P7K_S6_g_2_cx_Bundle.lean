import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Frames

/-! Splitting and assembling all frame tuples without losing their order. Source projection.md:134–169. -/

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


variable {d g : ℕ} (hd : 2 ≤ d) (p : Par) (x : Instc d) (w : Word d x.t)
    {r : Replay d x.t} {bs : List (D4.Block d)} (H : Layout g r bs)

include hd in
theorem represent {α β : Type} {xs : List α} {ys : List β} (ts : α → List (Tag d))
    (rows : β → List (D4.Inc d)) (R : α → β → Prop) (P : Rows d → α → Prop)
    (mk : Rows d → α → β) (hu : (xs.flatMap ts).Nodup)
    (hl : ∀ a ∈ xs, ∀ b, R a b → (ts a).length = (rows b).length)
    (he : ∀ a ∈ xs, ∀ b f, rows b = (ts a).map f → (R a b ↔ P f a ∧ b = mk f a))
    (hm : List.Forall₂ R xs ys) : ∃ f, (∀ a ∈ xs, P f a) ∧ ys = xs.map (mk f) := by
  obtain ⟨f,hf⟩ := assignBlocks (D4.annotate 0 none (D4.vacant 0 (P7.slot0 hd) .fore))
    ts rows hu (MP.forall₂_imp_mem hm fun a ha b _ h => hl a ha b h)
  have hh : List.Forall₂ (fun a b => P f a ∧ b = mk f a) xs ys := by
    apply MP.forall₂_imp_mem (R := fun a b => R a b ∧ rows b = (ts a).map f) _
      (fun a ha b _ h => (he a ha b f h.2).mp h.1)
    rw [List.forall₂_iff_get] at hm hf ⊢
    exact ⟨hm.1,fun i h h' => ⟨hm.2 i h h',hf.2 i h h'⟩⟩
  rw [List.forall₂_and_left] at hh
  refine ⟨f,hh.1,?_⟩
  simpa using MP.forall₂_map_eq_mem (u := mk f) (v := id) (fun _ _ _ h => h) hh.2

def linked (bs : List (D4.Block d)) (f a : Rows d) : Prop :=
  ∀ z ∈ bs.flatMap tags, a z ∈ arrowsPre ((bs.flatMap tags).map f) (f z)

include H in
theorem gen_out {W : List (D4.Frame d x.t)}
    (hw : MP.GenL p x w (bs.map (D4.restrictTo g p.R r)) W) :
    ∃ f a, (∀ b ∈ bs, valid x w r f b) ∧ linked bs f a ∧
      W = batch hd g p r bs f a ∧ D4.cyclesOK (D4.matrix W) := by
  obtain ⟨fs,hfs,hw,hc⟩ := hw
  rw [List.forall₂_map_left_iff] at hfs
  obtain ⟨f,hvf,rfl⟩ := represent hd tags (fun F : D4.Frame d x.t => D4.rows F.recd)
    (fun b F => F ∈ framesL p x w (D4.restrictTo g p.R r b))
    (valid x w r) (fun f => frame hd g p r f f) H.unique
    (fun b hb _ => frame_len x w r g p (H.ok b hb))
    (fun b hb _ f => frame_iff x w r hd g p (H.ok b hb) f) hfs
  rw [List.forall₂_map_left_iff] at hw
  have hr := rows_batch hd g p r bs f f
  unfold batch at hr
  rw [hr] at hw
  let rs := (bs.flatMap tags).map f
  let R := fun b W => W ∈ wirePre x rs (frame hd g p r f f b)
  let P := fun a : Rows d => fun b => ∀ z ∈ tags b, a z ∈ arrowsPre rs (f z)
  obtain ⟨a,hva,he⟩ := represent hd tags (fun F : D4.Frame d x.t => D4.rows F.recd)
    R P (frame hd g p r f) H.unique (by
      intro b _ F h
      obtain ⟨qs,hqs,rfl⟩ := (MP.mem_wirePre x).mp h
      rw [rows_frame] at hqs
      simp only [S1.rows_project]
      simpa using hqs.length_eq) (by
      intro b _ F a he
      unfold R P
      rw [MP.mem_wirePre,rows_frame]
      constructor
      · rintro ⟨qs,hqs,rfl⟩
        simp only [S1.rows_project] at he
        subst qs
        rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same] at hqs
        exact ⟨hqs,rfl⟩
      · rintro ⟨h,rfl⟩
        exact ⟨(tags b).map a, by
          rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]; exact h,rfl⟩) hw
  refine ⟨f,a,hvf,?_,he,hc⟩
  intro z hz
  obtain ⟨b,hb,hz'⟩ := List.mem_flatMap.mp hz
  exact hva b hb _ hz'

include H in
theorem gen_in {f a : Rows d} (hv : ∀ b ∈ bs, valid x w r f b)
    (ha : linked bs f a) (hc : D4.cyclesOK (D4.matrix (batch hd g p r bs f a))) :
    MP.GenL p x w (bs.map (D4.restrictTo g p.R r)) (batch hd g p r bs f a) := by
  refine ⟨batch hd g p r bs f f, ?_, ?_, hc⟩
  · rw [batch,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    intro b hb
    exact (frame_iff x w r hd g p (H.ok b hb) f (rows_frame hd g p r f f b)).mpr ⟨hv b hb,rfl⟩
  · rw [rows_batch,batch,batch,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    intro b hb
    refine (MP.mem_wirePre x).mpr ⟨(tags b).map a,?_,rfl⟩
    rw [rows_frame,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun z hz => ha z (List.mem_flatMap.mpr ⟨b,hb,hz⟩)

theorem batch_congr {f a f' a' : Rows d}
    (hf : ∀ z ∈ bs.flatMap tags, f z = f' z)
    (ha : ∀ z ∈ bs.flatMap tags, a z = a' z) :
    batch hd g p r bs f a = batch hd g p r bs f' a' := by
  refine List.map_congr_left fun b hb => ?_
  have hs : slot hd f b.terminal = slot hd f' b.terminal := by
    cases ht : b.terminal with
    | ob => rfl
    | wd v =>
      cases hv : v.st <;> simp [slot,hv,WSt.cdPiv]
      rw [hf _ (List.mem_flatMap.mpr ⟨b,hb,by simp [tags,blockWords,ht,wordTags,hv]⟩)]
  have he : (tags b).map a = (tags b).map a' :=
    List.map_congr_left (fun z hz => ha z (List.mem_flatMap.mpr ⟨b,hb,hz⟩))
  simp only [frame,hs,he]

end CritFPTAS.CA1V2J.P7K.S6.G.CX
