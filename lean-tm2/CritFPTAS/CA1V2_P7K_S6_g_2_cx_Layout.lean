import CritFPTAS.CA1V2_P7K_S6_g_2_cx_Options

/-! The block order of incidences and terminal menus. Source cover.md:11, projection.md:134–169. -/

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


variable {d m t : ℕ}

abbrev Tag (d : ℕ) := (WWord d × Role × Side d) ⊕ WWord d

def tag (r : Replay d t) : Inc r → Tag d
  | .inl k => .inl ((sideIncs (words r.work)).get k)
  | .inr k => .inr ((dirIncs (words r.work)).get k)

def tags (b : D4.Block d) := (blockWords b).flatMap wordTags

def termTags : Item d → List (Tag d)
  | .ob .. => []
  | .wd v => wordTags v

def asRows (hd : 2 ≤ d) {r : Replay d t} (a : Inc r → D4.Inc d) : Tag d → D4.Inc d :=
  Function.extend (tag r) a (fun _ => D4.annotate 0 none (D4.vacant 0 (P7.slot0 hd) .fore))

structure Layout (g : ℕ) (r : Replay d t) (bs : List (D4.Block d)) : Prop where
  nd : (words r.work).Nodup
  done : ∀ v ∈ words r.work, v.st.unfinished = false
  words_eq : bs.flatMap blockWords = words r.work
  ok : ∀ b ∈ bs, S3w.BlockOK g t b

variable {g : ℕ} {r : Replay d t} {bs : List (D4.Block d)}

theorem layout_of {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {r : Replay d x.t}
    (hd : 2 ≤ d) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hr : r ∈ P7.residual L p x w) (hb : bs ∈ D4.group L.block.g r r.work []) :
    Layout L.block.g r bs := by
  have hf : r ∈ finals L p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hf' := hf
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hf
  have hv := (P3.layer_valid p x L w hR hg hf).1
  have hlo : ∀ y ∈ r.work, y.lo ≤ x.t :=
    fun y hy => (hv.lohi y hy).trans (P7.Stretch.bounds_layer hR hg hf y hy)
  refine ⟨words_nodup L p x w hR hg hf, ?_, (group_words L.block.g r r.work [] hlo
    (by simp) bs hb).1, (S3w.residual_blocks hd hR hg hr hb).1⟩
  intro v hv'
  have hmem : Item.wd v ∈ r.work := by
    unfold words at hv'
    obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hv'
    cases it with
    | wd v' => simp only [Option.some.injEq] at he; subst he; exact hit
    | ob => simp at he
  simpa [Item.isUnf] using List.any_eq_false.mp (D3.finished L p x _ r hf') _ hmem

namespace Layout
variable (H : Layout g r bs)
include H

theorem inj : Function.Injective (tag r) := by
  intro a b e
  cases a <;> cases b <;> simp only [tag, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e ⊢
  · exact (List.Nodup.get_inj_iff (sideIncs_nodup _ H.nd)).mp e
  · exact (List.Nodup.get_inj_iff (show (dirIncs (words r.work)).Nodup from H.nd.filter _)).mp e

theorem eval (hd : 2 ≤ d) (a : Inc r → D4.Inc d) (k : Inc r) :
    asRows hd a (tag r k) = a k := H.inj.extend_apply _ _ _

theorem whole : bs.flatMap tags = (words r.work).flatMap wordTags := by
  rw [← H.words_eq, List.flatMap_assoc]; rfl

theorem unique : (bs.flatMap tags).Nodup := by
  rw [H.whole]; exact wordTags_nodup _ H.nd

theorem mem_iff {z : Tag d} : z ∈ bs.flatMap tags ↔ ∃ k, tag r k = z := by
  rw [H.whole]
  cases z with
  | inl z =>
    have he : z ∈ sideIncs (words r.work) ↔ Sum.inl z ∈ (words r.work).flatMap wordTags := by
      rw [← filterMap_left_wordTags]; simp
    rw [← he, List.mem_iff_get]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨.inl k, rfl⟩
    · rintro ⟨k|k, hk⟩
      · exact ⟨k, Sum.inl.inj hk⟩
      · contradiction
  | inr v =>
    have he : v ∈ dirIncs (words r.work) ↔ Sum.inr v ∈ (words r.work).flatMap wordTags := by
      rw [← filterMap_right_wordTags]; simp
    rw [← he, List.mem_iff_get]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨.inr k, rfl⟩
    · rintro ⟨k|k, hk⟩
      · contradiction
      · exact ⟨k, Sum.inr.inj hk⟩

theorem order : ∃ ks : List (Inc r), ks.Nodup ∧ (∀ k, k ∈ ks) ∧ ks.map (tag r) = bs.flatMap tags := by
  have haux (l : List (Tag d)) (hl : ∀ z ∈ l, z ∈ bs.flatMap tags) :
      ∃ ks, List.map (tag r) ks = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons z l ih =>
      obtain ⟨k,rfl⟩ := H.mem_iff.mp (hl z List.mem_cons_self)
      obtain ⟨ks,hks⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
      exact ⟨k :: ks, by rw [List.map_cons, hks]⟩
  obtain ⟨ks,hks⟩ := haux _ (fun _ h => h)
  refine ⟨ks, List.Nodup.of_map _ (hks.symm ▸ H.unique : (ks.map (tag r)).Nodup), ?_, hks⟩
  intro k
  have hm := H.mem_iff.mpr (show ∃ j, tag r j = tag r k from ⟨k,rfl⟩)
  rw [← hks, List.mem_map] at hm
  obtain ⟨j,hj,hjk⟩ := hm
  exact H.inj hjk ▸ hj

theorem wmem {b : D4.Block d} (hb : b ∈ bs) {v : WWord d} (hv : v ∈ blockWords b) :
    v ∈ words r.work := by rw [← H.words_eq]; exact List.mem_flatMap.mpr ⟨b,hb,hv⟩

theorem terminal {b : D4.Block d} (hb : b ∈ bs) {v : WWord d} (ht : b.terminal = .wd v) :
    v ∈ words r.work ∧ v ∉ bs.flatMap D4.Block.stretch := by
  have h : v ∈ blockWords b := by simp [blockWords,ht]
  have hu := List.nodup_flatMap.mp (show (bs.flatMap blockWords).Nodup by rw [H.words_eq]; exact H.nd)
  refine ⟨H.wmem hb h, ?_⟩
  intro hm
  obtain ⟨b',hb',hv⟩ := List.mem_flatMap.mp hm
  by_cases he : b = b'
  · subst b'
    have hnd := hu.1 b hb
    simp only [blockWords,ht] at hnd
    exact (List.nodup_append'.mp hnd).2.2 hv List.mem_cons_self
  · have h' : v ∈ blockWords b' := List.mem_append_left _ hv
    rcases pairwise_or hu.2 b hb b' hb' he with h₁|h₁
    · exact h₁ h h'
    · exact h₁ h' h

theorem splitWord {v : WWord d} (hv : v ∈ words r.work) :
    v ∈ bs.flatMap D4.Block.stretch ∨ ∃ b ∈ bs, b.terminal = .wd v := by
  rw [← H.words_eq] at hv
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hv
  rcases List.mem_append.mp h with h' | h'
  · exact Or.inl (List.mem_flatMap.mpr ⟨b,hb,h'⟩)
  · refine Or.inr ⟨b,hb,?_⟩
    cases he : b.terminal <;> simp [he] at h' ⊢
    exact h'.symm

theorem isCD {v : WWord d} (hv : v ∈ bs.flatMap D4.Block.stretch) : ∃ i, v.st = .CD i := by
  obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp hv
  exact (H.ok b hb).stretchCD v hv

end Layout

theorem tags_eq {b : D4.Block d} (hb : S3w.BlockOK g t b) :
    tags b = b.stretch.map Sum.inr ++ termTags b.terminal := by
  have haux (vs : List (WWord d)) (hv : ∀ v ∈ vs, ∃ i, v.st = .CD i) :
      vs.flatMap wordTags = vs.map Sum.inr := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      obtain ⟨i,hi⟩ := hv v List.mem_cons_self
      simp [wordTags,hi, ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))]
  rw [tags, blockWords, List.flatMap_append, haux _ hb.stretchCD]
  cases b.terminal <;> simp [termTags]

theorem assign {α β : Type} (z : β) (xs : List α) (ys : List β)
    (hd : xs.Nodup) (hl : xs.length = ys.length) : ∃ f : α → β, ys = xs.map f := by
  classical
  induction xs generalizing ys with
  | nil => exact ⟨fun _ => z, (List.eq_nil_of_length_eq_zero hl.symm)⟩
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
      obtain ⟨f,hf⟩ := ih ys hd (by simpa using hl)
      refine ⟨fun i => if i = a then b else f i, ?_⟩
      rw [List.map_cons, if_pos rfl, hf]
      exact congrArg (List.cons _) (List.map_congr_left (fun i hi => (if_neg (by
        intro he; exact hn (he ▸ hi))).symm))

theorem assignBlocks {α β γ δ : Type} (z : δ) (f : α → List γ) (v : β → List δ)
    {xs : List α} {ys : List β} (hs : (xs.flatMap f).Nodup)
    (hl : List.Forall₂ (fun a b => (f a).length = (v b).length) xs ys) :
    ∃ a : γ → δ, List.Forall₂ (fun x y => v y = (f x).map a) xs ys := by
  obtain ⟨a,ha⟩ := assign z _ (ys.flatMap v) hs (by
    clear hs
    induction hl with
    | nil => rfl
    | cons he _ ih => simp only [List.flatMap_cons, List.length_append, he, ih])
  refine ⟨a, ?_⟩
  clear hs
  induction hl with
  | nil => exact .nil
  | @cons x y xs ys he _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append] at ha
    exact .cons (List.append_inj_left ha (by rw [List.length_map,he]))
      (ih (List.append_inj_right ha (by rw [List.length_map,he])))

end CritFPTAS.CA1V2J.P7K.S6.G.CX
