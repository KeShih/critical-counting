import CritFPTAS.CA1V2_P7K_S6_g_5c
import CritFPTAS.CA1V2_P7K_S6_g_6
import CritFPTAS.CA1V2_P7K_S6_g_4

/-!
# CA-1 v2, P7K, Step 6, piece 6g5 (part d): words, slots and matrix entries

* `sideIncs_same`: two distinct side incidences of one word (no repeated word) are the `oA` and
  `oB` sides of a `CO` word, at consecutive positions.
* `pairwise_or`, `words_sep`: distinct words of a residual history have disjoint spans.
* `slot_iff`: two sides at one pivot have equal images under a joint slot map iff their labels
  are equal (clause 1 of `D4.pairOK` at `js`).
* `output_mat_zero`: a matrix output vanishes when its input dart is neither at the node nor a pin
  edge; `leaf_parent`: the parent of a leaf of a layout with a node is a node.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Lists

theorem sideBlk_first (v : WWord d) : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < (sideBlk v).length),
    k₂ < (sideBlk v).length → k₁ < k₂ → k₂ = k₁ + 1 ∧ ((sideBlk v)[k₁]).2.1 = .oA := by
  unfold sideBlk
  split
  · intro k₁ k₂ h₁ h₂ hlt
    simp only [List.length_cons, List.length_nil] at h₁ h₂
    have : k₁ = 0 := by omega
    subst this
    exact ⟨by omega, rfl⟩
  · intro k₁ k₂ h₁ h₂ hlt
    simp only [List.length_cons, List.length_nil] at h₂
    omega
  · intro k₁ k₂ h₁ h₂ hlt
    simp only [List.length_nil] at h₂
    omega

/-- Two distinct side incidences of one word are consecutive `oA`, `oB` sides of a `CO` word. -/
theorem sideIncs_same : ∀ (ws : List (WWord d)), ws.Nodup →
    ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < (sideIncs ws).length) (h₂ : k₂ < (sideIncs ws).length),
      k₁ < k₂ → ((sideIncs ws)[k₁]).1 = ((sideIncs ws)[k₂]).1 →
      k₂ = k₁ + 1 ∧ ((sideIncs ws)[k₁]).2.1 = .oA
  | [], _, _, _, h₁, _, _, _ => by simp [sideIncs] at h₁
  | v :: ws, hnd, k₁, k₂, h₁, h₂, hlt, he => by
    have hcons : sideIncs (v :: ws) = sideBlk v ++ sideIncs ws := rfl
    have hblk : ∀ z ∈ sideBlk v, z.1 = v := by
      intro z hz
      unfold sideBlk at hz
      split at hz <;> simp at hz <;> rcases hz with rfl | rfl <;> rfl
    have htail : ∀ z ∈ sideIncs ws, z.1 ∈ ws := by
      intro z hz
      obtain ⟨v', hv', hzv, _⟩ := mem_sideIncs hz
      rw [hzv]; exact hv'
    have hnv : v ∉ ws := (List.nodup_cons.mp hnd).1
    have hlen : (sideIncs (v :: ws)).length = (sideBlk v).length + (sideIncs ws).length := by
      rw [hcons, List.length_append]
    simp only [hcons] at he ⊢
    by_cases hb₂ : k₂ < (sideBlk v).length
    · -- both in the block of `v`
      have hb₁ : k₁ < (sideBlk v).length := by omega
      rw [List.getElem_append_left hb₁]
      exact sideBlk_first v k₁ k₂ hb₁ hb₂ hlt
    · by_cases hb₁ : k₁ < (sideBlk v).length
      · exfalso
        push Not at hb₂
        rw [List.getElem_append_left hb₁, List.getElem_append_right hb₂] at he
        have h1 := hblk _ (List.getElem_mem hb₁)
        have hi2 : k₂ - (sideBlk v).length < (sideIncs ws).length := by omega
        have h2 := htail _ (List.getElem_mem hi2)
        rw [h1] at he
        rw [← he] at h2
        exact hnv h2
      · push Not at hb₁ hb₂
        rw [List.getElem_append_right hb₁, List.getElem_append_right hb₂] at he
        have ih := sideIncs_same ws (List.nodup_cons.mp hnd).2 (k₁ - (sideBlk v).length)
          (k₂ - (sideBlk v).length) (by omega) (by omega) (by omega) he
        refine ⟨by omega, ?_⟩
        rw [List.getElem_append_right hb₁]
        exact ih.2

theorem pairwise_or {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a
  | [], _, a, ha, _, _, _ => by simp at ha
  | c :: l, h, a, ha, b, hb, hab => by
    obtain ⟨hc, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (hc b hb')
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (hc a ha')
      · exact pairwise_or hl a ha' b hb' hab

end Lists

section Residual
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- Distinct words of a residual history have disjoint spans. -/
theorem words_sep (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hfin : r ∈ finals L p x (permanents x.P w)) {v v' : WWord d}
    (hv : v ∈ words r.work) (hv' : v' ∈ words r.work) (hne : v ≠ v') :
    v.e < v'.s ∨ v'.e < v.s := by
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hfin
  have hinv := (P3.layer_valid p x L w hr hg hfin).1
  have hp := P3.separated hinv.gap hinv.lohi
  have hp' : (words r.work).Pairwise (fun u v => u.e + L.block.g < v.s) := by
    unfold words
    refine List.Pairwise.filterMap _ ?_ hp
    intro a b hab u hu v hv
    cases a with
    | ob => simp at hu
    | wd a' =>
      cases b with
      | ob => simp at hv
      | wd b' =>
        simp only [Option.some.injEq] at hu hv
        subst hu hv
        exact hab
  rcases pairwise_or hp' v hv v' hv' hne with h | h
  · left; omega
  · right; omega

end Residual

section Slots
variable (x : Instc d) (w : Word d x.t)

/-- Two sides at one pivot have equal joint images iff their labels are equal. -/
theorem slot_iff (s : Source d x.t) (β : D3.Beta d x.t) {a b : Side d} (hp : a.piv = b.piv)
    (ht : a.piv < x.t) :
    D8.imageSlot x w s β a = D8.imageSlot x w s β b ↔ a.lab = b.lab := by
  constructor
  · intro he
    unfold D8.imageSlot at he
    have ht' : b.piv < x.t := hp ▸ ht
    rw [dif_pos ht, dif_pos ht'] at he
    simp only [Option.some.injEq] at he
    have hk : (⟨a.piv, ht⟩ : Fin x.t) = ⟨b.piv, ht'⟩ := Fin.ext hp
    rw [← hk] at he
    have hinj : Function.Injective
        (D2.sideSlot (slotL (letterAt w (⟨a.piv, ht⟩ : Fin x.t)))) := by
      obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by
        have := (slotL (letterAt w (⟨a.piv, ht⟩ : Fin x.t))).isLt; omega⟩
      subst hn
      exact Fin.succAbove_right_injective
    have he' := hinj (Fin.ext he)
    split_ifs at he' with hc
    · exact he'
    · exact (β _).injective he'
  · intro hl
    have hab : a = b := by cases a; cases b; simp_all
    rw [hab]

end Slots

section Output
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- A matrix output vanishes when its input is neither a dart at the node nor a pin edge. -/
theorem output_mat_zero (η : Ω L p x) (r : RowD) (D : D8.SlotD x.V d) (pins : D8.Mask d)
    (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ)
    (hch : r.ch = .mat)
    (hQ : D4.undart x (r.matIO.getD (0, 0)).2 ∉ SC.Cover.incTags x.P.GS (D8.zVD D z))
    (hpin : ∀ γ ∈ pins, D8.occEdgeD D γ ≠ D4.undart x (r.matIO.getD (0, 0)).2) :
    D8.output L p x η r D pins z pm R = 0 := by
  unfold D8.output
  simp only [hch]
  rw [if_neg hQ, if_neg (fun ⟨γ, hγ, he, _⟩ => hpin γ hγ he), mul_zero]

/-- The parent of a leaf of a tree with a node is a node. -/
theorem leaf_parent {n : ℕ} : ∀ (t : PTree n) (γ : SC.Proj.Pos n),
    γ ∈ SC.Proj.leaves t → γ ≠ [] → γ.dropLast ∈ SC.Proj.nodes t := by
  intro t
  induction t with
  | leaf => intro γ hγ hne'; simp [SC.Proj.leaves] at hγ; exact absurd hγ hne'
  | node ch ih =>
    intro γ hγ hne'
    cases γ with
    | nil => exact absurd rfl hne'
    | cons k δ =>
      have hδ := CompT11.N.mem_leaves_node_t11.mp hγ
      obtain ⟨k', δ', heq', hδ'⟩ := hδ
      cases heq'
      cases δ with
      | nil => simp [SC.Proj.nodes]
      | cons k₂ δ₂ =>
        change k :: (k₂ :: δ₂).dropLast ∈ SC.Proj.nodes (node ch)
        rw [CompT11.mem_nodes_cons_t11]
        exact ih k (k₂ :: δ₂) hδ' (by simp)

end Output

end CritFPTAS.CA1V2J.P7K.S6.G
end
