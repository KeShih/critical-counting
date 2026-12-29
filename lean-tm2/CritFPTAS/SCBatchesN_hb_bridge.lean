import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCBatchesStmtsHb
import CritFPTAS.snprobN_hbRes_hcMu

/-!
# SC-BATCHES node [HB-BRIDGE] `hb_bridge` (`SCBatchesStmts.lean:109`, `batches.md:174-184`, `heat.md` §4)

Proves all three parts of the graph-to-heat-tree (H1) bridge on a tree region `(I, r)` (representation
`hb_bridge_repr` unconditionally, omission `hb_bridge_omit` unconditionally, level bound
`hb_bridge_level` for all `b ≠ 0 ∨ lamLo ≤ lamc d`, and the combined theorem
`hb_bridge_of_ne_zero_or_le` / `hb_bridge_of_pos`), and proves `not_hbBridgeStmt : ¬ HbBridgeStmt d`
showing the frozen statement is false at the single degenerate case `b = 0 ∧ lamc d < lamLo` (where
`HBValid` is vacuous on `S = ∅` with `CH = 0`, while `0 ^ (0 : ℝ) = 1` on a zero-activity root).

Statement repair 2026-12-25 (`reports/SCBATCHES-design.md`): the node is now stated as
`HbBridgePosStmt` (`SCBatchesStmtsHb.lean`, `0 < b` before the level bound only), proved here as
`N.hb_bridge_proof` from the three parts.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N.hb_bridge_aux

open CritFPTAS CritFPTAS.SCBatches CritFPTAS.SCHeat CritFPTAS.SCAn.Poisson

/-! ### Path and slot-word mechanics -/

section paths

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma slotStep_slot (sl : Walks.SlotLabel G d) {y u : V} (h : G.Adj y u) :
    slotStep G d sl y (sl.slot y u) = u := by
  have hex : ∃ u', G.Adj y u' ∧ sl.slot y u' = sl.slot y u := ⟨u, h, rfl⟩
  unfold slotStep
  rw [dif_pos hex]
  exact sl.inj (Classical.choose_spec hex).1 h (Classical.choose_spec hex).2

lemma wlab_nil (sl : Walks.SlotLabel G d) (r : V) : wlab G d sl r [] = r := rfl

lemma wlab_cons (sl : Walks.SlotLabel G d) (r : V) (i : Fin (d + 1)) (z : Wd d) :
    wlab G d sl r (i :: z) = wlab G d sl (slotStep G d sl r i) z := rfl

lemma wlab_append (sl : Walks.SlotLabel G d) (r : V) (z₁ z₂ : Wd d) :
    wlab G d sl r (z₁ ++ z₂) = wlab G d sl (wlab G d sl r z₁) z₂ :=
  List.foldl_append

lemma pword_singleton (sl : Walks.SlotLabel G d) (r : V) : pword G d sl [r] = [] := rfl

lemma pword_cons_cons (sl : Walks.SlotLabel G d) (a b : V) (t : List V) :
    pword G d sl (a :: b :: t) = sl.slot a b :: pword G d sl (b :: t) := rfl

lemma pword_append_singleton (sl : Walks.SlotLabel G d) {γ : List V} (hγ : γ ≠ []) (r u : V) :
    pword G d sl (γ ++ [u]) = pword G d sl γ ++ [sl.slot (γ.getLastD r) u] := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      change sl.slot a b :: pword G d sl ((b :: t') ++ [u]) =
        sl.slot a b :: (pword G d sl (b :: t') ++ [sl.slot ((a :: b :: t').getLastD r) u])
      rw [ih (List.cons_ne_nil b t')]
      simp

lemma pword_length (sl : Walks.SlotLabel G d) {γ : List V} (hγ : γ ≠ []) :
    (pword G d sl γ).length = γ.length - 1 := by
  cases γ with
  | nil => exact absurd rfl hγ
  | cons a t =>
    simp [pword, List.length_zip]

lemma pword_dropLast (sl : Walks.SlotLabel G d) {γ : List V} (hγ : 2 ≤ γ.length) :
    pword G d sl γ.dropLast = (pword G d sl γ).dropLast := by
  have hne : γ ≠ [] := by intro h; rw [h] at hγ; simp at hγ
  have hdl : γ.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [pword_append_singleton G d sl hdl (γ.getLast hne) (γ.getLast hne), List.dropLast_concat]

lemma wlab_pword (sl : Walks.SlotLabel G d) :
    ∀ {γ : List V} {r : V}, γ.head? = some r → γ.IsChain G.Adj →
      wlab G d sl r (pword G d sl γ) = γ.getLastD r := by
  intro γ
  induction γ with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro r hhd hch
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases t with
    | nil => rfl
    | cons b t' =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.1 hch
      rw [pword_cons_cons, wlab_cons, slotStep_slot G d sl hab, ih rfl ht]
      simp [List.getLast?_eq_some_getLast (List.cons_ne_nil b t')]

lemma pword_inj (sl : Walks.SlotLabel G d) :
    ∀ {γ₁ γ₂ : List V} {r : V}, γ₁.head? = some r → γ₂.head? = some r →
      γ₁.IsChain G.Adj → γ₂.IsChain G.Adj →
      pword G d sl γ₁ = pword G d sl γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ with
  | nil => intro _ _ h; simp at h
  | cons a t₁ ih =>
    intro γ₂ r h1 h2 hc1 hc2 hp
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases γ₂ with
    | nil => simp at h2
    | cons a₂ t₂ =>
      simp only [List.head?_cons, Option.some.injEq] at h2
      subst h2
      cases t₁ with
      | nil =>
        cases t₂ with
        | nil => rfl
        | cons b₂ t₂' => simp [pword_singleton, pword_cons_cons] at hp
      | cons b₁ t₁' =>
        cases t₂ with
        | nil => simp [pword_singleton, pword_cons_cons] at hp
        | cons b₂ t₂' =>
          simp only [pword_cons_cons, List.cons.injEq] at hp
          obtain ⟨hab1, ht1⟩ := List.isChain_cons_cons.1 hc1
          obtain ⟨hab2, ht2⟩ := List.isChain_cons_cons.1 hc2
          have hb : b₁ = b₂ := sl.inj hab1 hab2 hp.1
          subst hb
          have := ih rfl rfl ht1 ht2 hp.2
          rw [this]

lemma mem_ipath {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔
      (γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj) ∧ ∀ y ∈ γ, y ∈ I := by
  simp [ipath, Walks.mem_pfrom]

lemma ne_nil_of_mem_ipath {I : Finset V} {r : V} {γ : List V} (h : γ ∈ ipath G I r) :
    γ ≠ [] :=
  Walks.ne_nil_of_head ((mem_ipath G).1 h).1.1

lemma getLastD_mem_of_mem_ipath {I : Finset V} {r : V} {γ : List V} (h : γ ∈ ipath G I r) :
    γ.getLastD r ∈ γ := by
  have hne := ne_nil_of_mem_ipath G h
  exact List.mem_of_getLast? ((Walks.getLastD_eq_iff hne).1 rfl)

lemma getLastD_mem_I {I : Finset V} {r : V} {γ : List V} (h : γ ∈ ipath G I r) :
    γ.getLastD r ∈ I :=
  ((mem_ipath G).1 h).2 _ (getLastD_mem_of_mem_ipath G h)

lemma prefix_mem_ipath {I : Finset V} {r : V} {γ γ₀ : List V}
    (hγ : γ ∈ ipath G I r) (hpre : γ₀ <+: γ) (hne : γ₀ ≠ []) : γ₀ ∈ ipath G I r := by
  obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
  obtain ⟨s, rfl⟩ := hpre
  rw [mem_ipath]
  refine ⟨⟨?_, (List.nodup_append.1 hnd).1, (List.isChain_append.1 hch).1⟩,
    fun y hy => hall y (List.mem_append_left s hy)⟩
  cases γ₀ with
  | nil => exact absurd rfl hne
  | cons a t => simpa using hhd

lemma singleton_mem_ipath {I : Finset V} {r : V} (hr : r ∈ I) : [r] ∈ ipath G I r := by
  rw [mem_ipath]
  exact ⟨⟨rfl, List.nodup_singleton r, List.isChain_singleton r⟩, by simpa using hr⟩

lemma pair_mem_ipath {I : Finset V} {r y : V} (hr : r ∈ I) (hy : y ∈ I) (hadj : G.Adj r y) :
    [r, y] ∈ ipath G I r := by
  rw [mem_ipath]
  refine ⟨⟨rfl, ?_, List.isChain_pair.2 hadj⟩, ?_⟩
  · simp [G.ne_of_adj hadj]
  · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> assumption

lemma append_mem_ipath {I : Finset V} {r u : V} {γ : List V}
    (hγ : γ ∈ ipath G I r) (huI : u ∈ I) (hu : u ∉ γ) (hadj : G.Adj (γ.getLastD r) u) :
    γ ++ [u] ∈ ipath G I r := by
  obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
  have hne := Walks.ne_nil_of_head hhd
  rw [mem_ipath]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · cases γ with
    | nil => exact absurd rfl hne
    | cons a t => simpa using hhd
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton u, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro h; exact hu (h ▸ ha)⟩
  · rw [List.isChain_append]
    refine ⟨hch, List.isChain_singleton u, fun a ha b hb => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
    have ha' : a = γ.getLastD r := ((Walks.getLastD_eq_iff hne).2 (Option.mem_def.1 ha)).symm
    rw [ha']; exact hadj
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hall y hy
    · simp only [List.mem_singleton] at hy; exact hy ▸ huI

end paths

/-! ### Tree-region geometry, `freeS`, and `HeatTree` -/

section treereg

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Predicate for a vertex in `I` being a free site under `σ`. -/
def isFree (lam : V → ℝ) (I : Finset V) (σ : V → Bool) (v : V) : Prop :=
  0 < lam v ∧ ∀ y, G.Adj v y → y ∉ I → σ y = false

lemma mem_freeS_iff (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V)
    (σ : V → Bool) (z : Wd d) :
    z ∈ freeS G d sl lam I r σ ↔
      ∃ γ ∈ ipath G I r, isFree G lam I σ (γ.getLastD r) ∧ pword G d sl γ = z := by
  simp [freeS, isFree, and_assoc]

lemma ipath_adj_iff {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d)
    {γ γ' : List V} (hγ : γ ∈ ipath G I r) (hγ' : γ' ∈ ipath G I r) :
    G.Adj (γ.getLastD r) (γ'.getLastD r) ↔
      (treeG (Fin (d + 1))).Adj (pword G d sl γ) (pword G d sl γ') := by
  have hback : ∀ {α β : List V}, α ∈ ipath G I r → β ∈ ipath G I r →
      ∀ i, pword G d sl β = pword G d sl α ++ [i] → G.Adj (α.getLastD r) (β.getLastD r) := by
    intro α β hα hβ i heq
    have hβne := ne_nil_of_mem_ipath G hβ
    have hlen : 2 ≤ β.length := by
      have h1 := pword_length G d sl hβne
      have h2 := congrArg List.length heq
      simp at h2; omega
    have hdlne : β.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hdlmem : β.dropLast ∈ ipath G I r :=
      prefix_mem_ipath G hβ (List.dropLast_prefix β) hdlne
    have hp : pword G d sl β.dropLast = pword G d sl α := by
      rw [pword_dropLast G d sl hlen, heq, List.dropLast_concat]
    have heqα : β.dropLast = α :=
      pword_inj G d sl ((mem_ipath G).1 hdlmem).1.1 ((mem_ipath G).1 hα).1.1
        ((mem_ipath G).1 hdlmem).1.2.2 ((mem_ipath G).1 hα).1.2.2 hp
    have hch := ((mem_ipath G).1 hβ).1.2.2
    rw [← List.dropLast_append_getLast hβne, heqα, List.isChain_append] at hch
    have hαne := ne_nil_of_mem_ipath G hα
    have hlast1 : α.getLast? = some (α.getLastD r) := (Walks.getLastD_eq_iff hαne).1 rfl
    have hlast2 : β.getLast hβne = β.getLastD r :=
      Option.some.inj ((List.getLast?_eq_some_getLast hβne).symm.trans
        ((Walks.getLastD_eq_iff hβne).1 rfl))
    rw [← hlast2]
    exact hch.2.2 (α.getLastD r) hlast1 (β.getLast hβne) rfl
  constructor
  · intro hadj
    set u := γ.getLastD r with hu
    set v := γ'.getLastD r with hv
    by_cases hvγ : v ∈ γ
    · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hvγ
      set γ₀ := l₁ ++ [v] with hγ₀
      have hpre : γ₀ <+: γ := by
        rw [hl]; exact ⟨l₂, by simp [hγ₀]⟩
      have hγ₀mem : γ₀ ∈ ipath G I r := prefix_mem_ipath G hγ hpre (by simp [hγ₀])
      have hγ₀last : γ₀.getLastD r = v := by simp [hγ₀]
      have hγ'eq : γ' = γ₀ := hT.uniq γ' hγ' γ₀ hγ₀mem (hv.symm.trans hγ₀last.symm)
      have hneuv : u ≠ v := G.ne_of_adj hadj
      have huγ₀ : u ∉ γ₀ := by
        have hnd := ((mem_ipath G).1 hγ).1.2.1
        rw [hl] at hnd
        have hlast_u : γ.getLast? = some u :=
          (Walks.getLastD_eq_iff (ne_nil_of_mem_ipath G hγ)).1 rfl
        have hl2ne : l₂ ≠ [] := by
          intro h2
          rw [hl, h2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])] at hlast_u
          simp at hlast_u
          exact hneuv hlast_u.symm
        have hu_l2 : u ∈ l₂ := by
          rw [hl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v l₂),
            List.getLast?_cons_of_ne_nil hl2ne] at hlast_u
          exact List.mem_of_getLast? hlast_u
        have hnd' : (γ₀ ++ l₂).Nodup := by simpa [hγ₀] using hnd
        exact fun h => (List.nodup_append.1 hnd').2.2 u h u hu_l2 rfl
      have hγ₀u : γ₀ ++ [u] ∈ ipath G I r :=
        append_mem_ipath G hγ₀mem (getLastD_mem_I G hγ) huγ₀ (by rw [hγ₀last]; exact hadj.symm)
      have hγeq : γ = γ₀ ++ [u] := hT.uniq γ hγ (γ₀ ++ [u]) hγ₀u (by simp [hu])
      right
      refine ⟨sl.slot v u, ?_⟩
      rw [hγeq, hγ'eq, pword_append_singleton G d sl (by simp [hγ₀]) r u, hγ₀last]
    · have hγv : γ ++ [v] ∈ ipath G I r :=
        append_mem_ipath G hγ (getLastD_mem_I G hγ') hvγ hadj
      have hγ'eq : γ' = γ ++ [v] := hT.uniq γ' hγ' (γ ++ [v]) hγv (by simp [hv])
      left
      refine ⟨sl.slot u v, ?_⟩
      rw [hγ'eq, pword_append_singleton G d sl (ne_nil_of_mem_ipath G hγ) r v, ← hu]
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact hback hγ hγ' i hi
    · exact (hback hγ' hγ i hi).symm

lemma wlab_mem_I_of_mem_freeS (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V)
    (σ : V → Bool) {z : Wd d} (hz : z ∈ freeS G d sl lam I r σ) :
    wlab G d sl r z ∈ I := by
  obtain ⟨γ, hγ, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 hz
  rw [wlab_pword G d sl ((mem_ipath G).1 hγ).1.1 ((mem_ipath G).1 hγ).1.2.2]
  exact getLastD_mem_I G hγ

lemma isFree_wlab_of_mem_freeS (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V)
    (σ : V → Bool) {z : Wd d} (hz : z ∈ freeS G d sl lam I r σ) :
    isFree G lam I σ (wlab G d sl r z) := by
  obtain ⟨γ, hγ, hf, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 hz
  rwa [wlab_pword G d sl ((mem_ipath G).1 hγ).1.1 ((mem_ipath G).1 hγ).1.2.2]

lemma wlab_injOn_freeS {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d) (σ : V → Bool) :
    Set.InjOn (wlab G d sl r) (freeS G d sl lam I r σ : Set (Wd d)) := by
  intro z₁ hz₁ z₂ hz₂ heq
  obtain ⟨γ₁, hγ₁, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z₁).1 hz₁
  obtain ⟨γ₂, hγ₂, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z₂).1 hz₂
  rw [wlab_pword G d sl ((mem_ipath G).1 hγ₁).1.1 ((mem_ipath G).1 hγ₁).1.2.2,
    wlab_pword G d sl ((mem_ipath G).1 hγ₂).1.1 ((mem_ipath G).1 hγ₂).1.2.2] at heq
  rw [hT.uniq γ₁ hγ₁ γ₂ hγ₂ heq]

lemma adj_iff_tree_freeS {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d) (σ : V → Bool)
    {z₁ z₂ : Wd d} (hz₁ : z₁ ∈ freeS G d sl lam I r σ) (hz₂ : z₂ ∈ freeS G d sl lam I r σ) :
    G.Adj (wlab G d sl r z₁) (wlab G d sl r z₂) ↔ (treeG (Fin (d + 1))).Adj z₁ z₂ := by
  obtain ⟨γ₁, hγ₁, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z₁).1 hz₁
  obtain ⟨γ₂, hγ₂, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z₂).1 hz₂
  rw [wlab_pword G d sl ((mem_ipath G).1 hγ₁).1.1 ((mem_ipath G).1 hγ₁).1.2.2,
    wlab_pword G d sl ((mem_ipath G).1 hγ₂).1.1 ((mem_ipath G).1 hγ₂).1.2.2]
  exact ipath_adj_iff G d hT sl hγ₁ hγ₂

lemma freeS_heatTree (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d) (σ : V → Bool) :
    HeatTree d lamLo (freeS G d sl lam I r σ) (fun z => lam (wlab G d sl r z)) where
  card_le := by simp
  branch v hv := by
    set T := univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ freeS G d sl lam I r σ) with hTdef
    rcases T.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
    · rw [hemp]; simp
    · have hi₀S : v ++ [i₀] ∈ freeS G d sl lam I r σ := (mem_filter.1 hi₀).2
      obtain ⟨γ₀, hγ₀, _, hp₀⟩ := (mem_freeS_iff G d sl lam I r σ _).1 hi₀S
      have hγ₀ne := ne_nil_of_mem_ipath G hγ₀
      have hvpos : 1 ≤ v.length := List.length_pos_of_ne_nil hv
      have hγ₀len : 3 ≤ γ₀.length := by
        have h1 := pword_length G d sl hγ₀ne
        have h2 := congrArg List.length hp₀
        simp at h2; omega
      set γp := γ₀.dropLast with hγpdef
      have hγplen : 2 ≤ γp.length := by simp [hγpdef]; omega
      have hγpne : γp ≠ [] := by intro h; rw [h] at hγplen; simp at hγplen
      have hγpmem : γp ∈ ipath G I r := prefix_mem_ipath G hγ₀ (List.dropLast_prefix γ₀) hγpne
      have hγpword : pword G d sl γp = v := by
        rw [hγpdef, pword_dropLast G d sl (by omega), hp₀, List.dropLast_concat]
      have hppne : γp.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      set u := γp.getLastD r with hudef
      set p := γp.dropLast.getLastD r with hpdef
      have hp_mem_γp : p ∈ γp := by
        have hp1 : p ∈ γp.dropLast :=
          List.mem_of_getLast? ((Walks.getLastD_eq_iff hppne).1 rfl)
        exact (List.dropLast_prefix γp).subset hp1
      have hp_adj : G.Adj u p := by
        have hch := ((mem_ipath G).1 hγpmem).1.2.2
        rw [← List.dropLast_append_getLast hγpne, List.isChain_append] at hch
        have hlast1 : γp.dropLast.getLast? = some p := (Walks.getLastD_eq_iff hppne).1 rfl
        have hlast2 : γp.getLast hγpne = u :=
          Option.some.inj ((List.getLast?_eq_some_getLast hγpne).symm.trans
            ((Walks.getLastD_eq_iff hγpne).1 rfl))
        rw [← hlast2]
        exact (hch.2.2 p hlast1 (γp.getLast hγpne) rfl).symm
      have hp_nbr : p ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u p).2 hp_adj
      have hsub : T ⊆ ((G.neighborFinset u).erase p).image (fun w => sl.slot u w) := by
        intro i hi
        have hiS : v ++ [i] ∈ freeS G d sl lam I r σ := (mem_filter.1 hi).2
        obtain ⟨γ, hγ, _, hpγ⟩ := (mem_freeS_iff G d sl lam I r σ _).1 hiS
        have hγne := ne_nil_of_mem_ipath G hγ
        have hγlen : 3 ≤ γ.length := by
          have h1 := pword_length G d sl hγne
          have h2 := congrArg List.length hpγ
          simp at h2; omega
        have hdlne : γ.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hdlmem : γ.dropLast ∈ ipath G I r :=
          prefix_mem_ipath G hγ (List.dropLast_prefix γ) hdlne
        have hdlword : pword G d sl γ.dropLast = v := by
          rw [pword_dropLast G d sl (by omega), hpγ, List.dropLast_concat]
        have hdleq : γ.dropLast = γp :=
          pword_inj G d sl ((mem_ipath G).1 hdlmem).1.1 ((mem_ipath G).1 hγpmem).1.1
            ((mem_ipath G).1 hdlmem).1.2.2 ((mem_ipath G).1 hγpmem).1.2.2 (hdlword.trans hγpword.symm)
        set w := γ.getLast hγne with hwdef
        have hγeq : γ = γp ++ [w] := by rw [← hdleq, List.dropLast_append_getLast hγne]
        have hadj_uw : G.Adj u w := by
          have hch := ((mem_ipath G).1 hγ).1.2.2
          rw [hγeq, List.isChain_append] at hch
          exact hch.2.2 u ((Walks.getLastD_eq_iff hγpne).1 rfl) w rfl
        have hw_notin : w ∉ γp := by
          have hnd := ((mem_ipath G).1 hγ).1.2.1
          rw [hγeq, List.nodup_append] at hnd
          intro h; exact hnd.2.2 w h w (List.mem_singleton_self w) rfl
        have hw_ne_p : w ≠ p := fun h => hw_notin (h ▸ hp_mem_γp)
        have hslot : sl.slot u w = i := by
          have hpw := pword_append_singleton G d sl hγpne r w
          rw [← hγeq, hpγ, hγpword] at hpw
          rw [hudef]
          simpa using hpw.symm
        exact mem_image.2 ⟨w, mem_erase.2 ⟨hw_ne_p, (SimpleGraph.mem_neighborFinset G u w).2 hadj_uw⟩,
          hslot⟩
      calc T.card ≤ (((G.neighborFinset u).erase p).image (fun w => sl.slot u w)).card :=
            card_le_card hsub
        _ ≤ ((G.neighborFinset u).erase p).card := card_image_le
        _ = (G.neighborFinset u).card - 1 := card_erase_of_mem hp_nbr
        _ = G.degree u - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ d := by have := hdeg u; omega
  lam_lo z hz := by
    have hf := isFree_wlab_of_mem_freeS G d sl lam I r σ hz
    have hI := wlab_mem_I_of_mem_freeS G d sl lam I r σ hz
    rcases hT.lam_ok _ hI with h0 | hok
    · exact absurd h0 hf.1.ne'
    · exact hok.1
  lam_hi z hz := by
    have hf := isFree_wlab_of_mem_freeS G d sl lam I r σ hz
    have hI := wlab_mem_I_of_mem_freeS G d sl lam I r σ hz
    rcases hT.lam_ok _ hI with h0 | hok
    · exact absurd h0 hf.1.ne'
    · exact hok.2

lemma obsW_norm_le (sl : Walks.SlotLabel G d) (r : V) (a0 : ℝ) (wv : V → ℝ)
    (hw_le : |a0| + ∑ y, |wv y| ≤ 1) :
    |a0| + ∑ i, |obsW G d sl r wv i| ≤ 1 := by
  have h1 : ∑ i : Fin (d + 1), |obsW G d sl r wv i| ≤ ∑ y ∈ G.neighborFinset r, |wv y| := by
    calc ∑ i, |obsW G d sl r wv i|
        ≤ ∑ i, ∑ y ∈ (G.neighborFinset r).filter (fun y => sl.slot r y = i), |wv y| :=
          sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      _ = ∑ y ∈ G.neighborFinset r, |wv y| :=
          Finset.sum_fiberwise (G.neighborFinset r) (fun y => sl.slot r y) (fun y => |wv y|)
  have h2 : ∑ y ∈ G.neighborFinset r, |wv y| ≤ ∑ y, |wv y| :=
    sum_le_univ_sum_of_nonneg fun y => abs_nonneg _
  linarith

lemma hbField_eq_at_free {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) {z : Wd d} (hz : z ∈ freeS G d sl lam I r σ) :
    hbField G d sl P lam I r a0 wv σ (wlab G d sl r z) =
      P (freeS G d sl lam I r σ) (fun z' => lam (wlab G d sl r z')) a0 (obsW G d sl r wv) z
        ((occW G d sl lam I r σ).erase z) := by
  unfold hbField
  refine Finset.sum_eq_single_of_mem z (mem_filter.2 ⟨hz, rfl⟩) fun z' hz' hne => ?_
  exfalso
  have hmem := mem_filter.1 hz'
  exact hne (wlab_injOn_freeS G d hT sl σ hmem.1 hz hmem.2)

lemma hbField_eq_zero_of_not_mem_image (sl : Walks.SlotLabel G d) (P : HBProv d)
    (lam : V → ℝ) (I : Finset V) (r : V) (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool)
    {ζ : V} (hζ : ζ ∉ (freeS G d sl lam I r σ).image (wlab G d sl r)) :
    hbField G d sl P lam I r a0 wv σ ζ = 0 := by
  unfold hbField
  refine Finset.sum_eq_zero fun z hz => ?_
  exfalso
  obtain ⟨hzS, heq⟩ := mem_filter.1 hz
  exact hζ (mem_image.2 ⟨z, hzS, heq⟩)

lemma mem_image_wlab_freeS_iff {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d) (σ : V → Bool) (v : V) :
    v ∈ (freeS G d sl lam I r σ).image (wlab G d sl r) ↔ v ∈ I ∧ isFree G lam I σ v := by
  constructor
  · intro hv
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    exact ⟨wlab_mem_I_of_mem_freeS G d sl lam I r σ hz,
      isFree_wlab_of_mem_freeS G d sl lam I r σ hz⟩
  · rintro ⟨hvI, hvf⟩
    obtain ⟨γ, hγ, hlast⟩ := hT.conn v hvI
    refine mem_image.2 ⟨pword G d sl γ,
      (mem_freeS_iff G d sl lam I r σ _).2 ⟨γ, hγ, hlast ▸ hvf, rfl⟩, ?_⟩
    rw [wlab_pword G d sl ((mem_ipath G).1 hγ).1.1 ((mem_ipath G).1 hγ).1.2.2, hlast]

end treereg

/-! ### Support properties, `hbRes = hD`, and spatial Markov factorization -/

section markov

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma hcWeight_nonneg (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (σ : V → Bool) :
    0 ≤ SCProb.hcWeight G lam σ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact prod_nonneg fun x _ => hlam x
  · exact le_rfl

lemma hcMu_pos_props {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) :
    0 < SCProb.hcWeight G lam σ ∧ 0 < (∑ τ, SCProb.hcWeight G lam τ) ∧
      IsIndep G (SCProb.occSet σ) ∧ ∀ v ∈ SCProb.occSet σ, 0 < lam v := by
  have hW0 := hcWeight_nonneg G lam hlam
  have hpos : 0 < SCProb.hcWeight G lam σ ∧ 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    unfold SCProb.hcMu at hσ
    rcases div_pos_iff.1 hσ with h | h
    · exact h
    · exact absurd h.1 (not_lt.2 (hW0 σ))
  have hind : IsIndep G (SCProb.occSet σ) := by
    by_contra h
    unfold SCProb.hcWeight at hpos
    rw [if_neg h] at hpos
    exact lt_irrefl 0 hpos.1
  have hlv : ∀ v ∈ SCProb.occSet σ, 0 < lam v := by
    intro v hv
    rcases (hlam v).eq_or_lt with h0 | hp
    · exfalso
      have hw : SCProb.hcWeight G lam σ = 0 := by
        unfold SCProb.hcWeight
        rw [if_pos hind]
        exact prod_eq_zero hv h0.symm
      rw [hw] at hpos; exact lt_irrefl 0 hpos.1
    · exact hp
  exact ⟨hpos.1, hpos.2, hind, hlv⟩

lemma occW_mem_indepSets {lamLo : ℝ} {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    occW G d sl lam I r σ ∈ indepSets (treeG (Fin (d + 1))) (freeS G d sl lam I r σ) := by
  have hind := (hcMu_pos_props G hlam hσ).2.2.1
  rw [mem_indepSets_iff]
  refine ⟨filter_subset _ _, fun z₁ hz₁ z₂ hz₂ hadj => ?_⟩
  obtain ⟨h1S, h1σ⟩ := mem_filter.1 hz₁
  obtain ⟨h2S, h2σ⟩ := mem_filter.1 hz₂
  have hGadj := (adj_iff_tree_freeS G d hT sl σ h1S h2S).2 hadj
  exact hind _ (mem_filter.2 ⟨mem_univ _, h1σ⟩) _ (mem_filter.2 ⟨mem_univ _, h2σ⟩) hGadj

lemma hbRes_eq_hD {lamLo : ℝ} {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) {z : Wd d} (hz : z ∈ freeS G d sl lam I r σ) :
    SCProb.hbRes (SCProb.hcMu G lam) (wlab G d sl r z) σ =
      hD (fun z' => lam (wlab G d sl r z')) z (occW G d sl lam I r σ) := by
  obtain ⟨_, _, hind, hlv⟩ := hcMu_pos_props G hlam hσ
  rw [SCProb.N.hbRes_hcMu G lam hlam σ hσ (wlab G d sl r z)]
  unfold hD hcD
  have hmem : z ∈ occW G d sl lam I r σ ↔ σ (wlab G d sl r z) = true := by
    simp [occW, hz]
  have hnbr : (∀ w ∈ SCProb.occSet σ, ¬ G.Adj (wlab G d sl r z) w) ↔
      (∀ z' ∈ occW G d sl lam I r σ, ¬ (treeG (Fin (d + 1))).Adj z z') := by
    constructor
    · intro h z' hz' hadj
      obtain ⟨hz'S, hz'σ⟩ := mem_filter.1 hz'
      exact h (wlab G d sl r z') (mem_filter.2 ⟨mem_univ _, hz'σ⟩)
        ((adj_iff_tree_freeS G d hT sl σ hz hz'S).2 hadj)
    · intro h w hw hadj
      have hwσ : σ w = true := (mem_filter.1 hw).2
      have hfz := isFree_wlab_of_mem_freeS G d sl lam I r σ hz
      have hwI : w ∈ I := by
        by_contra hwout
        have := hfz.2 w hadj hwout
        rw [hwσ] at this; exact absurd this (by decide)
      have hwf : isFree G lam I σ w := by
        refine ⟨hlv w hw, fun y hy _ => ?_⟩
        cases hσy : σ y
        · rfl
        · exact absurd hy (hind w hw y (mem_filter.2 ⟨mem_univ _, hσy⟩))
      obtain ⟨z', hz'S, hz'eq⟩ :=
        mem_image.1 ((mem_image_wlab_freeS_iff G d hT sl σ w).2 ⟨hwI, hwf⟩)
      have hz'occ : z' ∈ occW G d sl lam I r σ := mem_filter.2 ⟨hz'S, hz'eq.symm ▸ hwσ⟩
      have htree := (adj_iff_tree_freeS G d hT sl σ hz hz'S).1 (hz'eq.symm ▸ hadj)
      exact h z' hz'occ htree
  simp only [hmem, hnbr]

/-- Reconstruct a graph configuration from an interior word set `J` and exterior reference `σ`. -/
def cfgOf (sl : Walks.SlotLabel G d) (I : Finset V) (r : V) (σ : V → Bool)
    (J : Finset (Wd d)) : V → Bool :=
  fun v => if v ∈ I then decide (v ∈ J.image (wlab G d sl r)) else σ v

lemma cfgOf_occW {lamLo : ℝ} {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    cfgOf G d sl I r σ (occW G d sl lam I r σ) = σ := by
  obtain ⟨_, _, hind, hlv⟩ := hcMu_pos_props G hlam hσ
  funext v
  unfold cfgOf
  by_cases hvI : v ∈ I
  · rw [if_pos hvI]
    cases hσv : σ v
    · rw [decide_eq_false_iff_not]
      intro hv
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
      have := (mem_filter.1 hz).2
      rw [hσv] at this; exact Bool.false_ne_true this
    · rw [decide_eq_true_iff]
      have hv_occ : v ∈ SCProb.occSet σ := mem_filter.2 ⟨mem_univ _, hσv⟩
      have hvf : isFree G lam I σ v := by
        refine ⟨hlv v hv_occ, fun y hy _ => ?_⟩
        cases hσy : σ y
        · rfl
        · exact absurd hy (hind v hv_occ y (mem_filter.2 ⟨mem_univ _, hσy⟩))
      obtain ⟨z, hzS, rfl⟩ :=
        mem_image.1 ((mem_image_wlab_freeS_iff G d hT sl σ v).2 ⟨hvI, hvf⟩)
      exact mem_image.2 ⟨z, mem_filter.2 ⟨hzS, hσv⟩, rfl⟩
  · rw [if_neg hvI]

lemma obs_cfgOf {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d) (σ : V → Bool)
    (a0 : ℝ) (wv : V → ℝ) (hw_adj : ∀ y, wv y ≠ 0 → G.Adj r y)
    {J : Finset (Wd d)} (hJ : J ⊆ freeS G d sl lam I r σ) :
    a0 * SCCutsPre.occB r (cfgOf G d sl I r σ J) +
        ∑ y, wv y * SCCutsPre.occB y (cfgOf G d sl I r σ J) =
      (∑ y ∈ univ \ I, wv y * SCCutsPre.occB y σ) + linObs a0 (obsW G d sl r wv) J := by
  have hroot : SCCutsPre.occB r (cfgOf G d sl I r σ J) = ind [] J := by
    unfold SCCutsPre.occB cfgOf ind
    rw [if_pos hT.root_mem]
    have hiff : r ∈ J.image (wlab G d sl r) ↔ ([] : Wd d) ∈ J := by
      constructor
      · intro h
        obtain ⟨z, hzJ, hzr⟩ := mem_image.1 h
        obtain ⟨γ, hγ, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 (hJ hzJ)
        rw [wlab_pword G d sl ((mem_ipath G).1 hγ).1.1 ((mem_ipath G).1 hγ).1.2.2] at hzr
        have hγeq : γ = [r] :=
          hT.uniq γ hγ [r] (singleton_mem_ipath G hT.root_mem) hzr
        rwa [hγeq, pword_singleton] at hzJ
      · intro h
        exact mem_image.2 ⟨[], h, rfl⟩
    by_cases h : ([] : Wd d) ∈ J <;> simp [hiff, h]
  have hnbr_in : ∀ y ∈ I, G.Adj r y →
      SCCutsPre.occB y (cfgOf G d sl I r σ J) = ind [sl.slot r y] J := by
    intro y hyI hadj
    unfold SCCutsPre.occB cfgOf ind
    rw [if_pos hyI]
    have hiff : y ∈ J.image (wlab G d sl r) ↔ [sl.slot r y] ∈ J := by
      constructor
      · intro h
        obtain ⟨z, hzJ, hzy⟩ := mem_image.1 h
        obtain ⟨γ, hγ, _, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 (hJ hzJ)
        rw [wlab_pword G d sl ((mem_ipath G).1 hγ).1.1 ((mem_ipath G).1 hγ).1.2.2] at hzy
        have hγeq : γ = [r, y] :=
          hT.uniq γ hγ [r, y] (pair_mem_ipath G hT.root_mem hyI hadj) hzy
        rwa [hγeq, pword_cons_cons, pword_singleton] at hzJ
      · intro h
        refine mem_image.2 ⟨[sl.slot r y], h, ?_⟩
        rw [wlab_cons, slotStep_slot G d sl hadj, wlab_nil]
    by_cases h : [sl.slot r y] ∈ J <;> simp [hiff, h]
  have hnbr_out : ∀ y, y ∉ I → G.Adj r y → ind [sl.slot r y] J = 0 := by
    intro y hyI hadj
    unfold ind
    rw [if_neg]
    intro hmem
    obtain ⟨γ, hγ, _, hpγ⟩ := (mem_freeS_iff G d sl lam I r σ _).1 (hJ hmem)
    have hγne := ne_nil_of_mem_ipath G hγ
    have hlen : γ.length = 2 := by
      have h1 := pword_length G d sl hγne
      have h2 := congrArg List.length hpγ
      simp at h2; omega
    obtain ⟨hhd, _, hch⟩ := ((mem_ipath G).1 hγ).1
    match γ, hhd, hch, hlen, hpγ, hγ with
    | [a, y'], hhd, hch, _, hpγ, hγ =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst a
      have hadj' : G.Adj r y' := List.isChain_pair.1 hch
      simp only [pword_cons_cons, pword_singleton, List.cons.injEq, and_true] at hpγ
      have hy' : y' = y := sl.inj hadj' hadj hpγ
      have : y' ∈ I := ((mem_ipath G).1 hγ).2 y' (by simp)
      exact hyI (hy' ▸ this)
  have hsum_lin : ∑ i : Fin (d + 1), obsW G d sl r wv i * ind [i] J =
      ∑ y ∈ I, wv y * SCCutsPre.occB y (cfgOf G d sl I r σ J) := by
    have e1 : ∑ i : Fin (d + 1), obsW G d sl r wv i * ind [i] J =
        ∑ y ∈ G.neighborFinset r, wv y * ind [sl.slot r y] J := by
      unfold obsW
      simp_rw [sum_mul]
      rw [← Finset.sum_fiberwise (G.neighborFinset r) (fun y => sl.slot r y)
        (fun y => wv y * ind [sl.slot r y] J)]
      refine sum_congr rfl fun i _ => sum_congr rfl fun y hy => ?_
      rw [(mem_filter.1 hy).2]
    rw [e1, ← sum_filter_add_sum_filter_not (G.neighborFinset r) (fun y => y ∈ I)]
    have hzero : ∑ y ∈ (G.neighborFinset r).filter (fun y => y ∉ I),
        wv y * ind [sl.slot r y] J = 0 :=
      sum_eq_zero fun y hy => by
        obtain ⟨hn, ho⟩ := mem_filter.1 hy
        rw [hnbr_out y ho ((SimpleGraph.mem_neighborFinset G r y).1 hn), mul_zero]
    rw [hzero, add_zero]
    have hcongr : ∑ y ∈ (G.neighborFinset r).filter (fun y => y ∈ I),
        wv y * ind [sl.slot r y] J =
        ∑ y ∈ (G.neighborFinset r).filter (fun y => y ∈ I),
          wv y * SCCutsPre.occB y (cfgOf G d sl I r σ J) :=
      sum_congr rfl fun y hy => by
        obtain ⟨hn, hi⟩ := mem_filter.1 hy
        rw [hnbr_in y hi ((SimpleGraph.mem_neighborFinset G r y).1 hn)]
    rw [hcongr]
    refine Finset.sum_subset (fun y hy => (mem_filter.1 hy).2) fun y hyI hyn => ?_
    have hnadj : ¬ G.Adj r y := fun h => hyn (mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset G r y).2 h, hyI⟩)
    have hw0 : wv y = 0 := by by_contra h; exact hnadj (hw_adj y h)
    rw [hw0, zero_mul]
  have hsplit : ∑ y, wv y * SCCutsPre.occB y (cfgOf G d sl I r σ J) =
      (∑ y ∈ univ \ I, wv y * SCCutsPre.occB y σ) +
        ∑ y ∈ I, wv y * SCCutsPre.occB y (cfgOf G d sl I r σ J) := by
    rw [← sum_sdiff (subset_univ I)]
    congr 1
    refine sum_congr rfl fun y hy => ?_
    have hyo : y ∉ I := (mem_sdiff.1 hy).2
    simp [SCCutsPre.occB, cfgOf, hyo]
  unfold linObs
  rw [hroot, hsplit, ← hsum_lin]
  ring

lemma isIndep_union_iff (A B : Finset V) :
    IsIndep G (A ∪ B) ↔ IsIndep G A ∧ IsIndep G B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  constructor
  · intro h
    exact ⟨fun a ha b hb => h a (mem_union_left _ ha) b (mem_union_left _ hb),
      fun a ha b hb => h a (mem_union_right _ ha) b (mem_union_right _ hb),
      fun a ha b hb => h a (mem_union_left _ ha) b (mem_union_right _ hb)⟩
  · rintro ⟨hA, hB, hAB⟩ a ha b hb
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hA a ha b hb
    · exact hAB a ha b hb
    · exact fun h => hAB b hb a ha h.symm
    · exact hB a ha b hb

lemma fib_sum_eq {lamLo : ℝ} {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (F : (V → Bool) → ℝ) :
    ∑ τ, (if (∀ z ∈ univ \ I, τ z = σ z) then SCProb.hcWeight G lam τ * F τ else 0) =
      (∏ z ∈ SCProb.occSet σ \ I, lam z) *
        ∑ J : Cfg (freeS G d sl lam I r σ),
          wt (freeS G d sl lam I r σ) (fun z => lam (wlab G d sl r z)) J * F (cfgOf G d sl I r σ J.1) := by
  obtain ⟨_, _, hindσ, _⟩ := hcMu_pos_props G hlam hσ
  set S := freeS G d sl lam I r σ with hSdef
  set FI := S.image (wlab G d sl r) with hFIdef
  set E := SCProb.occSet σ \ I with hEdef
  set Wext := ∏ z ∈ E, lam z with hWextdef
  have hEind : IsIndep G E := fun a ha b hb =>
    hindσ a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1
  have hFI_sub_I : FI ⊆ I := fun v hv =>
    ((mem_image_wlab_freeS_iff G d hT sl σ v).1 hv).1
  -- Weight of any `τ` on the fibre
  have hwt_fib : ∀ τ : V → Bool, (∀ z ∈ univ \ I, τ z = σ z) →
      SCProb.hcWeight G lam τ =
        if SCProb.occSet τ ∩ I ∈ indepSets G FI then
          Wext * ∏ z ∈ SCProb.occSet τ ∩ I, lam z else 0 := by
    intro τ hτ
    have hocc_split : SCProb.occSet τ = (SCProb.occSet τ ∩ I) ∪ E := by
      ext z
      simp only [SCProb.occSet, mem_union, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, hEdef]
      by_cases hzI : z ∈ I
      · simp [hzI]
      · have hzout : z ∈ univ \ I := mem_sdiff.2 ⟨mem_univ z, hzI⟩
        simp [hzI, hτ z hzout]
    have hdisj : Disjoint (SCProb.occSet τ ∩ I) E := by
      rw [disjoint_left]
      intro z h1 h2
      exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
    unfold SCProb.hcWeight
    conv_lhs => rw [hocc_split, prod_union hdisj]
    by_cases hA : SCProb.occSet τ ∩ I ∈ indepSets G FI
    · obtain ⟨hAsub, hAind⟩ := (mem_indepSets_iff G).1 hA
      have hcross : ∀ a ∈ SCProb.occSet τ ∩ I, ∀ b ∈ E, ¬ G.Adj a b := by
        intro a ha b hb hadj
        have haf := ((mem_image_wlab_freeS_iff G d hT sl σ a).1 (hAsub ha)).2
        obtain ⟨hbσ, hbout⟩ := mem_sdiff.1 hb
        have hbf := haf.2 b hadj hbout
        have hbt : σ b = true := (mem_filter.1 hbσ).2
        rw [hbt] at hbf; exact absurd hbf (by decide)
      have hind_tot : IsIndep G ((SCProb.occSet τ ∩ I) ∪ E) :=
        (isIndep_union_iff G _ _).2 ⟨hAind, hEind, hcross⟩
      rw [if_pos hind_tot, if_pos hA]; ring
    · rw [if_neg hA]
      split_ifs with hind_tot
      · obtain ⟨hAind, _, hcross⟩ := (isIndep_union_iff G _ _).1 hind_tot
        have hnsub : ¬ (SCProb.occSet τ ∩ I ⊆ FI) := fun hsub =>
          hA ((mem_indepSets_iff G).2 ⟨hsub, hAind⟩)
        obtain ⟨v, hvA, hvFI⟩ := Finset.not_subset.1 hnsub
        have hvI : v ∈ I := (mem_inter.1 hvA).2
        have hvnf : ¬ isFree G lam I σ v := fun hf =>
          hvFI ((mem_image_wlab_freeS_iff G d hT sl σ v).2 ⟨hvI, hf⟩)
        have hlv0 : lam v = 0 := by
          rcases (hlam v).eq_or_lt with h0 | hpos
          · exact h0.symm
          · exfalso
            have hex : ∃ y, G.Adj v y ∧ y ∉ I ∧ σ y ≠ false := by
              by_contra hall; push Not at hall; exact hvnf ⟨hpos, hall⟩
            obtain ⟨y, hyadj, hyout, hyσ⟩ := hex
            have hyt : σ y = true := by cases h : σ y <;> simp [h] at hyσ ⊢
            exact hcross v hvA y (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hyt⟩, hyout⟩) hyadj
        rw [prod_eq_zero hvA hlv0, zero_mul]
      · rfl
  -- Restrict sum to good fibre configurations, then biject with `indepSets (treeG) S`
  set FibGood := univ.filter (fun τ : V → Bool =>
    (∀ z ∈ univ \ I, τ z = σ z) ∧ SCProb.occSet τ ∩ I ∈ indepSets G FI) with hFGdef
  have hL : ∑ τ, (if (∀ z ∈ univ \ I, τ z = σ z) then SCProb.hcWeight G lam τ * F τ else 0) =
      ∑ τ ∈ FibGood, (Wext * ∏ z ∈ SCProb.occSet τ ∩ I, lam z) * F τ := by
    rw [← sum_filter, hFGdef, ← sum_filter_add_sum_filter_not
      (univ.filter fun τ : V → Bool => ∀ z ∈ univ \ I, τ z = σ z)
      (fun τ => SCProb.occSet τ ∩ I ∈ indepSets G FI)]
    have hzero : ∑ τ ∈ (univ.filter fun τ : V → Bool => ∀ z ∈ univ \ I, τ z = σ z).filter
        (fun τ => SCProb.occSet τ ∩ I ∉ indepSets G FI), SCProb.hcWeight G lam τ * F τ = 0 :=
      sum_eq_zero fun τ hτ => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hτ
        rw [hwt_fib τ (mem_filter.1 h1).2, if_neg h2, zero_mul]
    rw [hzero, add_zero, filter_filter]
    refine sum_congr rfl fun τ hτ => ?_
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hτ
    rw [hwt_fib τ h1, if_pos h2]
  have hR : Wext * ∑ J : Cfg S, wt S (fun z => lam (wlab G d sl r z)) J * F (cfgOf G d sl I r σ J.1) =
      ∑ J ∈ indepSets (treeG (Fin (d + 1))) S,
        (Wext * ∏ z ∈ J, lam (wlab G d sl r z)) * F (cfgOf G d sl I r σ J) := by
    unfold wt hcWt
    rw [Finset.sum_coe_sort (indepSets (treeG (Fin (d + 1))) S)
      (fun J => (∏ z ∈ J, lam (wlab G d sl r z)) * F (cfgOf G d sl I r σ J)), mul_sum]
    refine sum_congr rfl fun J _ => by ring
  rw [hL, hR]
  symm
  refine Finset.sum_nbij' (fun J => cfgOf G d sl I r σ J)
    (fun τ => S.filter (fun z => τ (wlab G d sl r z) = true)) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hJS, hJind⟩ := (mem_indepSets_iff _).1 hJ
    refine mem_filter.2 ⟨mem_univ _, fun z hz => by simp [cfgOf, (mem_sdiff.1 hz).2], ?_⟩
    have hocc : SCProb.occSet (cfgOf G d sl I r σ J) ∩ I = J.image (wlab G d sl r) := by
      ext v
      simp only [SCProb.occSet, mem_inter, cfgOf]
      by_cases hvI : v ∈ I
      · simp [hvI]
      · simp only [hvI, and_false, false_iff]
        intro h
        exact hvI (hFI_sub_I (image_subset_image hJS h))
    rw [hocc, mem_indepSets_iff]
    refine ⟨image_subset_image hJS, fun a ha b hb hadj => ?_⟩
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.1 ha
    obtain ⟨z₂, hz₂, rfl⟩ := mem_image.1 hb
    exact hJind z₁ hz₁ z₂ hz₂ ((adj_iff_tree_freeS G d hT sl σ (hJS hz₁) (hJS hz₂)).1 hadj)
  · intro τ hτ
    obtain ⟨_, _, hA⟩ := mem_filter.1 hτ
    obtain ⟨hAsub, hAind⟩ := (mem_indepSets_iff G).1 hA
    rw [mem_indepSets_iff]
    refine ⟨filter_subset _ _, fun z₁ hz₁ z₂ hz₂ hadj => ?_⟩
    obtain ⟨h1S, h1τ⟩ := mem_filter.1 hz₁
    obtain ⟨h2S, h2τ⟩ := mem_filter.1 hz₂
    have h1A : wlab G d sl r z₁ ∈ SCProb.occSet τ ∩ I :=
      mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, h1τ⟩, wlab_mem_I_of_mem_freeS G d sl lam I r σ h1S⟩
    have h2A : wlab G d sl r z₂ ∈ SCProb.occSet τ ∩ I :=
      mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, h2τ⟩, wlab_mem_I_of_mem_freeS G d sl lam I r σ h2S⟩
    exact hAind _ h1A _ h2A ((adj_iff_tree_freeS G d hT sl σ h1S h2S).2 hadj)
  · intro J hJ
    obtain ⟨hJS, _⟩ := (mem_indepSets_iff _).1 hJ
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hzS, hcfg⟩
      have hzI := wlab_mem_I_of_mem_freeS G d sl lam I r σ hzS
      simp only [cfgOf, if_pos hzI, decide_eq_true_eq] at hcfg
      obtain ⟨z', hz'J, heq⟩ := mem_image.1 hcfg
      have := wlab_injOn_freeS G d hT sl σ (hJS hz'J) hzS heq
      exact this ▸ hz'J
    · intro hzJ
      refine ⟨hJS hzJ, ?_⟩
      have hzI := wlab_mem_I_of_mem_freeS G d sl lam I r σ (hJS hzJ)
      simp only [cfgOf, if_pos hzI, decide_eq_true_eq]
      exact mem_image_of_mem _ hzJ
  · intro τ hτ
    obtain ⟨_, hτout, hA⟩ := mem_filter.1 hτ
    obtain ⟨hAsub, _⟩ := (mem_indepSets_iff G).1 hA
    funext v
    unfold cfgOf
    by_cases hvI : v ∈ I
    · rw [if_pos hvI]
      cases hτv : τ v
      · rw [decide_eq_false_iff_not]
        intro h
        obtain ⟨z, hz, rfl⟩ := mem_image.1 h
        have := (mem_filter.1 hz).2
        rw [hτv] at this; exact Bool.false_ne_true this
      · rw [decide_eq_true_iff]
        have hvA : v ∈ SCProb.occSet τ ∩ I := mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, hτv⟩, hvI⟩
        obtain ⟨z, hzS, rfl⟩ := mem_image.1 (hAsub hvA)
        exact mem_image.2 ⟨z, mem_filter.2 ⟨hzS, hτv⟩, rfl⟩
    · rw [if_neg hvI]
      exact (hτout v (mem_sdiff.2 ⟨mem_univ v, hvI⟩)).symm
  · intro J hJ
    obtain ⟨hJS, _⟩ := (mem_indepSets_iff _).1 hJ
    have hocc : SCProb.occSet (cfgOf G d sl I r σ J) ∩ I = J.image (wlab G d sl r) := by
      ext v
      simp only [SCProb.occSet, mem_inter, cfgOf]
      by_cases hvI : v ∈ I
      · simp [hvI]
      · simp only [hvI, and_false, false_iff]
        intro h
        exact hvI (hFI_sub_I (image_subset_image hJS h))
    rw [hocc, Finset.prod_image ((wlab_injOn_freeS G d hT sl σ).mono (by exact_mod_cast hJS))]

lemma piB_eq_hcE {lamLo : ℝ} {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (sl : Walks.SlotLabel G d)
    (a0 : ℝ) (wv : V → ℝ) (hw_adj : ∀ y, wv y ≠ 0 → G.Adj r y)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    piB (SCProb.hcMu G lam) I
        (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
      (∑ y ∈ univ \ I, wv y * SCCutsPre.occB y σ) +
        hcE (freeS G d sl lam I r σ) (fun z => lam (wlab G d sl r z))
          (linObs a0 (obsW G d sl r wv)) := by
  obtain ⟨_, hZpos, _, hlv⟩ := hcMu_pos_props G hlam hσ
  set S := freeS G d sl lam I r σ
  set lamS : Wd d → ℝ := fun z => lam (wlab G d sl r z)
  set Zg := ∑ τ, SCProb.hcWeight G lam τ
  set Wext := ∏ z ∈ SCProb.occSet σ \ I, lam z
  set Cext := ∑ y ∈ univ \ I, wv y * SCCutsPre.occB y σ
  set g : (V → Bool) → ℝ := fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ
  have hWext : 0 < Wext := prod_pos fun z hz => hlv z (mem_sdiff.1 hz).1
  have hZt_pos : 0 < hcZ S lamS := by
    unfold hcZ
    have hemp : (∅ : Finset (Wd d)) ∈ indepSets (treeG (Fin (d + 1))) S :=
      (mem_indepSets_iff _).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty _)⟩
    have hnn : ∀ J : Cfg S, 0 ≤ wt S lamS J := fun J =>
      prod_nonneg fun z _ => hlam _
    have h1 : (1 : ℝ) ≤ ∑ J : Cfg S, wt S lamS J := by
      have := single_le_sum (f := fun J : Cfg S => wt S lamS J) (fun J _ => hnn J)
        (mem_univ (⟨∅, hemp⟩ : Cfg S))
      simpa [wt, hcWt] using this
    linarith
  have hnum : ∑ τ, (if (∀ z ∈ univ \ I, τ z = σ z) then SCProb.hcMu G lam τ * g τ else 0) =
      (Wext * ∑ J : Cfg S, wt S lamS J * g (cfgOf G d sl I r σ J.1)) / Zg := by
    rw [← fib_sum_eq G d hlam hT sl hσ g, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    unfold SCProb.hcMu
    split_ifs <;> ring
  have hden : ∑ τ, (if (∀ z ∈ univ \ I, τ z = σ z) then SCProb.hcMu G lam τ else 0) =
      (Wext * hcZ S lamS) / Zg := by
    have h1 := fib_sum_eq G d hlam hT sl hσ (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    rw [show hcZ S lamS = ∑ J : Cfg S, wt S lamS J from rfl, ← h1, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    unfold SCProb.hcMu
    split_ifs
    · rfl
    · simp
  have hobs : ∑ J : Cfg S, wt S lamS J * g (cfgOf G d sl I r σ J.1) =
      Cext * hcZ S lamS + ∑ J : Cfg S, wt S lamS J * linObs a0 (obsW G d sl r wv) J.1 := by
    have e : ∀ J : Cfg S, wt S lamS J * g (cfgOf G d sl I r σ J.1) =
        Cext * wt S lamS J + wt S lamS J * linObs a0 (obsW G d sl r wv) J.1 := fun J => by
      have hJS : J.1 ⊆ S := ((mem_indepSets_iff _).1 J.2).1
      simp only [g]
      rw [obs_cfgOf G d hT sl σ a0 wv hw_adj hJS]; ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum]; rfl
  unfold piB SCCutsPre.condE hcE
  rw [hnum, hden, div_div_div_cancel_right₀ hZpos.ne', mul_div_mul_left _ _ hWext.ne',
    hobs, add_div, mul_div_cancel_right₀ _ hZt_pos.ne']

end markov

/-! ### Proofs of the three parts of `HbBridgeStmt` -/

section parts

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Part 1 (representation): unconditional for all `lamLo > 0`, `b`, `CH`. -/
lemma hb_bridge_repr_aux {lamLo b CH : ℝ} (hdeg : ∀ v, G.degree v ≤ d + 1)
    (sl : Walks.SlotLabel G d) (P : HBProv d) (hP : HBValid d lamLo b CH P)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r)
    (a0 : ℝ) (wv : V → ℝ) (hw_adj : ∀ y, wv y ≠ 0 → G.Adj r y)
    (hw_le : |a0| + ∑ y, |wv y| ≤ 1)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    (a0 * SCCutsPre.occB r σ + ∑ y, wv y * SCCutsPre.occB y σ) -
        piB (SCProb.hcMu G lam) I
          (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
      ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * SCProb.hbRes (SCProb.hcMu G lam) ζ σ := by
  set S := freeS G d sl lam I r σ
  set lamS : Wd d → ℝ := fun z => lam (wlab G d sl r z)
  have hHT := freeS_heatTree G d hdeg hT sl σ
  have hobsW := obsW_norm_le G d sl r a0 wv hw_le
  have hJ : occW G d sl lam I r σ ∈ indepSets (treeG (Fin (d + 1))) S :=
    occW_mem_indepSets G d hlam hT sl hσ
  have hrep := (hP S lamS hHT a0 (obsW G d sl r wv) hobsW).1 ⟨occW G d sl lam I r σ, hJ⟩
  have hLHS : (a0 * SCCutsPre.occB r σ + ∑ y, wv y * SCCutsPre.occB y σ) -
      piB (SCProb.hcMu G lam) I
        (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
      linObs a0 (obsW G d sl r wv) (occW G d sl lam I r σ) -
        hcE S lamS (linObs a0 (obsW G d sl r wv)) := by
    have hσeq := obs_cfgOf G d hT sl σ a0 wv hw_adj
      (show occW G d sl lam I r σ ⊆ S from filter_subset _ _)
    rw [cfgOf_occW G d hlam hT sl hσ] at hσeq
    rw [hσeq, piB_eq_hcE G d hlam hT sl a0 wv hw_adj hσ]
    ring
  have hRHS : ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * SCProb.hbRes (SCProb.hcMu G lam) ζ σ =
      ∑ z ∈ S, P S lamS a0 (obsW G d sl r wv) z ((occW G d sl lam I r σ).erase z) *
        hD lamS z (occW G d sl lam I r σ) := by
    have hsub : S.image (wlab G d sl r) ⊆ I := fun v hv =>
      ((mem_image_wlab_freeS_iff G d hT sl σ v).1 hv).1
    rw [← Finset.sum_subset hsub (fun ζ _ hζ => by
      rw [hbField_eq_zero_of_not_mem_image G d sl P lam I r a0 wv σ hζ, zero_mul])]
    rw [Finset.sum_image (wlab_injOn_freeS G d hT sl σ)]
    refine sum_congr rfl fun z hz => ?_
    rw [hbField_eq_at_free G d hT sl P a0 wv σ hz, hbRes_eq_hD G d hlam hT sl hσ hz]
  rw [hLHS, hRHS, hrep]

/-- Part 2 (omission): unconditional. -/
lemma hb_bridge_omit_aux {lamLo : ℝ} {lam : V → ℝ}
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r)
    (sl : Walks.SlotLabel G d) (P : HBProv d) (a0 : ℝ) (wv : V → ℝ)
    (σ : V → Bool) {ζ : V} (hζ : ζ ∈ I) :
    hbField G d sl P lam I r a0 wv (Function.update σ ζ true) ζ =
      hbField G d sl P lam I r a0 wv (Function.update σ ζ false) ζ := by
  have hfree : freeS G d sl lam I r (Function.update σ ζ true) =
      freeS G d sl lam I r (Function.update σ ζ false) := by
    unfold freeS
    congr 1
    refine filter_congr fun γ _ => ?_
    refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ =>
      forall_congr' fun hyout => ?_
    have hne : y ≠ ζ := fun h => hyout (h ▸ hζ)
    simp [Function.update_of_ne hne]
  unfold hbField
  rw [hfree]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hzS, hzw⟩ := mem_filter.1 hz
  have hzS' : z ∈ freeS G d sl lam I r (Function.update σ ζ true) := hfree ▸ hzS
  congr 1
  ext z'
  simp only [mem_erase, occW, mem_filter]
  rw [hfree]
  refine and_congr_right fun hne => and_congr_right fun hz'S => ?_
  have hne_lab : wlab G d sl r z' ≠ ζ := by
    intro h
    exact hne (wlab_injOn_freeS G d hT sl (Function.update σ ζ false) hz'S hzS (h.trans hzw.symm))
  simp [Function.update_of_ne hne_lab]

/-- Part 3 (level bound) when `b ≠ 0`. -/
lemma hb_bridge_level_ne_zero {lamLo b CH : ℝ} (hb : b ≠ 0) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (sl : Walks.SlotLabel G d) (P : HBProv d) (hP : HBValid d lamLo b CH P)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r)
    (a0 : ℝ) (wv : V → ℝ) (hw_le : |a0| + ∑ y, |wv y| ≤ 1)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (k : ℕ) :
    ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b ≤
      CH := by
  classical
  set S := freeS G d sl lam I r σ
  set lamS : Wd d → ℝ := fun z => lam (wlab G d sl r z)
  have hHT := freeS_heatTree G d hdeg hT sl σ
  have hobsW := obsW_norm_le G d sl r a0 wv hw_le
  have hJ : occW G d sl lam I r σ ∈ indepSets (treeG (Fin (d + 1))) S :=
    occW_mem_indepSets G d hlam hT sl hσ
  have hbd := (hP S lamS hHT a0 (obsW G d sl r wv) hobsW).2 ⟨occW G d sl lam I r σ, hJ⟩ k
  have hsum_eq : ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
      ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b =
      ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k *
        |(d : ℝ) ^ k * P S lamS a0 (obsW G d sl r wv) z ((occW G d sl lam I r σ).erase z)| ^ b := by
    rw [← sum_filter_add_sum_filter_not ((ipath G I r).filter (fun γ => γ.length = k + 1))
      (fun γ => isFree G lam I σ (γ.getLastD r))]
    have hzero : ∑ γ ∈ ((ipath G I r).filter (fun γ => γ.length = k + 1)).filter
        (fun γ => ¬ isFree G lam I σ (γ.getLastD r)),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b = 0 :=
      sum_eq_zero fun γ hγ => by
        have hnf : ¬ isFree G lam I σ (γ.getLastD r) := (mem_filter.1 hγ).2
        have hnot : γ.getLastD r ∉ S.image (wlab G d sl r) := fun h =>
          hnf ((mem_image_wlab_freeS_iff G d hT sl σ _).1 h).2
        rw [hbField_eq_zero_of_not_mem_image G d sl P lam I r a0 wv σ hnot, mul_zero, abs_zero,
          Real.zero_rpow hb, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_nbij (fun γ => pword G d sl γ) ?_ ?_ ?_ ?_
    · intro γ hγ
      obtain ⟨hγ1, hgf⟩ := mem_filter.1 hγ
      obtain ⟨hγI, hlen⟩ := mem_filter.1 hγ1
      refine mem_filter.2 ⟨(mem_freeS_iff G d sl lam I r σ _).2 ⟨γ, hγI, hgf, rfl⟩, ?_⟩
      rw [pword_length G d sl (ne_nil_of_mem_ipath G hγI), hlen]; omega
    · intro γ₁ hγ₁ γ₂ hγ₂ heq
      have h1 := (mem_filter.1 (mem_filter.1 hγ₁).1).1
      have h2 := (mem_filter.1 (mem_filter.1 hγ₂).1).1
      exact pword_inj G d sl ((mem_ipath G).1 h1).1.1 ((mem_ipath G).1 h2).1.1
        ((mem_ipath G).1 h1).1.2.2 ((mem_ipath G).1 h2).1.2.2 heq
    · intro z hz
      obtain ⟨hzS, hzlen⟩ := mem_filter.1 hz
      obtain ⟨γ, hγI, hgf, rfl⟩ := (mem_freeS_iff G d sl lam I r σ z).1 hzS
      have hne := ne_nil_of_mem_ipath G hγI
      have hpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hne
      have hlen : γ.length = k + 1 := by
        have := pword_length G d sl hne; omega
      exact ⟨γ, mem_filter.2 ⟨mem_filter.2 ⟨hγI, hlen⟩, hgf⟩, rfl⟩
    · intro γ hγ
      obtain ⟨hγ1, hgf⟩ := mem_filter.1 hγ
      have hγI := (mem_filter.1 hγ1).1
      have hpS : pword G d sl γ ∈ S := (mem_freeS_iff G d sl lam I r σ _).2 ⟨γ, hγI, hgf, rfl⟩
      have hw : wlab G d sl r (pword G d sl γ) = γ.getLastD r :=
        wlab_pword G d sl ((mem_ipath G).1 hγI).1.1 ((mem_ipath G).1 hγI).1.2.2
      rw [← hw, hbField_eq_at_free G d hT sl P a0 wv σ hpS]
  rw [hsum_eq]
  exact hbd

/-- Cardinality of simple paths of length `m + 2` from `r` in a graph of max degree `≤ d + 1`. -/
lemma card_pfrom_len_le (hdeg : ∀ v, G.degree v ≤ d + 1) (r : V) :
    ∀ m : ℕ, ((Walks.pfrom G r).filter (fun γ => γ.length = m + 2)).card ≤ (d + 1) * d ^ m := by
  intro m
  induction m with
  | zero =>
    have hsub : (Walks.pfrom G r).filter (fun γ => γ.length = 2) ⊆
        (G.neighborFinset r).image (fun u => [r, u]) := by
      intro γ hγ
      obtain ⟨hp, hlen⟩ := mem_filter.1 hγ
      obtain ⟨hhd, _, hch⟩ := Walks.mem_pfrom.1 hp
      match γ, hhd, hch, hlen with
      | [a, u], hhd, hch, _ =>
        simp only [List.head?_cons, Option.some.injEq] at hhd; subst a
        exact mem_image.2 ⟨u, (SimpleGraph.mem_neighborFinset G r u).2 (List.isChain_pair.1 hch), rfl⟩
    calc ((Walks.pfrom G r).filter (fun γ => γ.length = 2)).card
        ≤ ((G.neighborFinset r).image (fun u => [r, u])).card := card_le_card hsub
      _ ≤ (G.neighborFinset r).card := card_image_le
      _ = G.degree r := SimpleGraph.card_neighborFinset_eq_degree G r
      _ ≤ (d + 1) * d ^ 0 := by simpa using hdeg r
  | succ m ih =>
    set Prev := (Walks.pfrom G r).filter (fun γ => γ.length = m + 2)
    have hsub : (Walks.pfrom G r).filter (fun γ => γ.length = m + 3) ⊆
        Prev.biUnion (fun γp =>
          ((G.neighborFinset (γp.getLastD r)).erase (γp.dropLast.getLastD r)).image
            (fun w => γp ++ [w])) := by
      intro γ hγ
      obtain ⟨hp, hlen⟩ := mem_filter.1 hγ
      obtain ⟨hhd, hnd, hch⟩ := Walks.mem_pfrom.1 hp
      have hne : γ ≠ [] := Walks.ne_nil_of_head hhd
      set γp := γ.dropLast with hγpdef
      have hγplen : γp.length = m + 2 := by simp [hγpdef, hlen]
      have hγpne : γp ≠ [] := by intro h; rw [h] at hγplen; simp at hγplen
      have hppne : γp.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hγpmem : γp ∈ Prev := by
        refine mem_filter.2 ⟨Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩, hγplen⟩
        · obtain ⟨s, hs⟩ := List.dropLast_prefix γ
          cases h : γ.dropLast with
          | nil => exact absurd h hγpne
          | cons a t => rw [hγpdef, h]; rw [← hs, h] at hhd; simpa using hhd
        · exact hnd.sublist (List.dropLast_prefix γ).sublist
        · obtain ⟨s, hs⟩ := List.dropLast_prefix γ
          rw [← hs] at hch
          exact (List.isChain_append.1 hch).1
      set w := γ.getLast hne
      have hγeq : γ = γp ++ [w] := (List.dropLast_append_getLast hne).symm
      have hadj_uw : G.Adj (γp.getLastD r) w := by
        rw [hγeq, List.isChain_append] at hch
        exact hch.2.2 _ ((Walks.getLastD_eq_iff hγpne).1 rfl) w rfl
      have hw_notin : w ∉ γp := by
        rw [hγeq, List.nodup_append] at hnd
        intro h; exact hnd.2.2 w h w (List.mem_singleton_self w) rfl
      have hp_mem : γp.dropLast.getLastD r ∈ γp :=
        (List.dropLast_prefix γp).subset
          (List.mem_of_getLast? ((Walks.getLastD_eq_iff hppne).1 rfl))
      have hw_ne_p : w ≠ γp.dropLast.getLastD r := fun h => hw_notin (h ▸ hp_mem)
      exact mem_biUnion.2 ⟨γp, hγpmem, mem_image.2 ⟨w,
        mem_erase.2 ⟨hw_ne_p, (SimpleGraph.mem_neighborFinset G _ _).2 hadj_uw⟩, hγeq.symm⟩⟩
    have hfib : ∀ γp ∈ Prev,
        (((G.neighborFinset (γp.getLastD r)).erase (γp.dropLast.getLastD r)).image
          (fun w => γp ++ [w])).card ≤ d := by
      intro γp hγp
      obtain ⟨hp, hlen⟩ := mem_filter.1 hγp
      obtain ⟨hhd, _, hch⟩ := Walks.mem_pfrom.1 hp
      have hγpne : γp ≠ [] := Walks.ne_nil_of_head hhd
      have hppne : γp.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hadj : G.Adj (γp.getLastD r) (γp.dropLast.getLastD r) := by
        rw [← List.dropLast_append_getLast hγpne, List.isChain_append] at hch
        have hlast : γp.getLast hγpne = γp.getLastD r :=
          Option.some.inj ((List.getLast?_eq_some_getLast hγpne).symm.trans
            ((Walks.getLastD_eq_iff hγpne).1 rfl))
        rw [← hlast]
        exact (hch.2.2 _ ((Walks.getLastD_eq_iff hppne).1 rfl) _ rfl).symm
      have hp_nbr : γp.dropLast.getLastD r ∈ G.neighborFinset (γp.getLastD r) :=
        (SimpleGraph.mem_neighborFinset G _ _).2 hadj
      calc (((G.neighborFinset (γp.getLastD r)).erase (γp.dropLast.getLastD r)).image
            (fun w => γp ++ [w])).card
          ≤ ((G.neighborFinset (γp.getLastD r)).erase (γp.dropLast.getLastD r)).card :=
            card_image_le
        _ = (G.neighborFinset (γp.getLastD r)).card - 1 := card_erase_of_mem hp_nbr
        _ = G.degree (γp.getLastD r) - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ d := by have := hdeg (γp.getLastD r); omega
    calc ((Walks.pfrom G r).filter (fun γ => γ.length = m + 3)).card
        ≤ (Prev.biUnion _).card := card_le_card hsub
      _ ≤ ∑ γp ∈ Prev, (((G.neighborFinset (γp.getLastD r)).erase (γp.dropLast.getLastD r)).image
            (fun w => γp ++ [w])).card := card_biUnion_le
      _ ≤ ∑ _γp ∈ Prev, d := sum_le_sum hfib
      _ = Prev.card * d := by simp
      _ ≤ ((d + 1) * d ^ m) * d := Nat.mul_le_mul_right d ih
      _ = (d + 1) * d ^ (m + 1) := by ring

/-- Part 3 (level bound) when `b = 0` and `lamLo ≤ lamc d`. -/
lemma hb_bridge_level_zero_of_le (hd : 2 ≤ d) {lamLo CH : ℝ} (hle : lamLo ≤ lamc d)
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (sl : Walks.SlotLabel G d) (P : HBProv d) (hP : HBValid d lamLo 0 CH P)
    (lam : V → ℝ) (I : Finset V) (r : V) (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) (k : ℕ) :
    ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ (0 : ℝ) ≤
      CH := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp only [Real.rpow_zero, mul_one, sum_const, nsmul_eq_mul]
  cases k with
  | zero =>
    have hcard : ((ipath G I r).filter (fun γ => γ.length = 1)).card ≤ 1 := by
      have hsub : (ipath G I r).filter (fun γ => γ.length = 1) ⊆ {[r]} := by
        intro γ hγ
        obtain ⟨hγI, hlen⟩ := mem_filter.1 hγ
        have hhd := ((mem_ipath G).1 hγI).1.1
        match γ, hhd, hlen with
        | [a], hhd, _ => simp at hhd; subst hhd; exact mem_singleton_self _
      exact (card_le_card hsub).trans (by simp)
    have h1CH : (1 : ℝ) ≤ CH := by
      have hHT : HeatTree d lamLo ({[]} : Finset (Wd d)) (fun _ => lamc d) :=
        heatTree_root (by simp) hle
      have hemp : (∅ : Finset (Wd d)) ∈ indepSets (treeG (Fin (d + 1))) ({[]} : Finset (Wd d)) :=
        (mem_indepSets_iff _).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty _)⟩
      have hbd := (hP {[]} (fun _ => lamc d) hHT 0 (fun _ => 0) (by simp)).2 ⟨∅, hemp⟩ 0
      have hlev : level ({[]} : Finset (Wd d)) 0 = {[]} := by ext z; simp [level]
      rw [hlev] at hbd
      simpa using hbd
    have hcardR : (((ipath G I r).filter (fun γ => γ.length = 1)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    simpa using hcardR.trans h1CH
  | succ m =>
    have hcard : ((ipath G I r).filter (fun γ => γ.length = m + 2)).card ≤ (d + 1) * d ^ m := by
      have hsub : (ipath G I r).filter (fun γ => γ.length = m + 2) ⊆
          (Walks.pfrom G r).filter (fun γ => γ.length = m + 2) :=
        filter_subset_filter _ (filter_subset _ _)
      exact (card_le_card hsub).trans (card_pfrom_len_le G d hdeg r m)
    have hcardR : (((ipath G I r).filter (fun γ => γ.length = m + 2)).card : ℝ) ≤
        ((d : ℝ) + 1) * (d : ℝ) ^ m := by exact_mod_cast hcard
    have hCH : ((d : ℝ) + 1) * (d : ℝ)⁻¹ ≤ CH := by
      set S1 : Finset (Wd d) := univ.image (fun i : Fin (d + 1) => [i])
      have hHT : HeatTree d lamLo S1 (fun _ => lamc d) := {
        card_le := by simp
        branch := fun v hv => by
          have hemp : univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ S1) = ∅ := by
            ext i
            simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, S1, mem_image]
            rintro ⟨j, hj⟩
            have := congrArg List.length hj
            simp at this
            exact hv this
          rw [hemp]; simp
        lam_lo := fun _ _ => hle
        lam_hi := fun _ _ => le_rfl
      }
      have hemp : (∅ : Finset (Wd d)) ∈ indepSets (treeG (Fin (d + 1))) S1 :=
        (mem_indepSets_iff _).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty _)⟩
      have hbd := (hP S1 (fun _ => lamc d) hHT 0 (fun _ => 0) (by simp)).2 ⟨∅, hemp⟩ 1
      have hlev : level S1 1 = S1 := by
        ext z
        simp only [level, mem_filter, and_iff_left_iff_imp, S1, mem_image, mem_univ, true_and]
        rintro ⟨i, rfl⟩; rfl
      have hS1card : S1.card = d + 1 := by
        rw [card_image_of_injective _ (fun i j h => by simpa using h)]
        simp
      rw [hlev] at hbd
      simp only [pow_one, Real.rpow_zero, mul_one, sum_const, hS1card, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at hbd
      exact hbd
    calc (((ipath G I r).filter (fun γ => γ.length = m + 1 + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (m + 1)
        ≤ (((d : ℝ) + 1) * (d : ℝ) ^ m) * ((d : ℝ)⁻¹) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = ((d : ℝ) + 1) * (d : ℝ)⁻¹ := by
          rw [pow_succ, inv_pow]; field_simp
      _ ≤ CH := hCH

end parts

end CritFPTAS.SCBatches.N.hb_bridge_aux

namespace CritFPTAS.SCBatches.N

open CritFPTAS CritFPTAS.SCBatches

/-- Part 1 of `[HB-BRIDGE]` (`SCBatchesStmts.lean:116`, `batches.md:174`): unconditional
heat-bath representation on a tree region. -/
theorem hb_bridge_repr {d : ℕ} (hd : 2 ≤ d) (lamLo b CH : ℝ) (hlo : 0 < lamLo)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v)
    (I : Finset V) (r : V) (hT : TreeReg G d lamLo lam I r)
    (a0 : ℝ) (wv : V → ℝ) (hw_adj : ∀ y, wv y ≠ 0 → G.Adj r y)
    (hw_le : |a0| + ∑ y, |wv y| ≤ 1) (σ : V → Bool) (hσ : 0 < SCProb.hcMu G lam σ) :
    (a0 * SCCutsPre.occB r σ + ∑ y, wv y * SCCutsPre.occB y σ) -
        piB (SCProb.hcMu G lam) I
          (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
      ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * SCProb.hbRes (SCProb.hcMu G lam) ζ σ :=
  hb_bridge_aux.hb_bridge_repr_aux G d hdeg sl P hP hlam hT a0 wv hw_adj hw_le hσ

/-- Part 2 of `[HB-BRIDGE]` (`SCBatchesStmts.lean:121`, `batches.md:184`): unconditional
omission of the tested spin. -/
theorem hb_bridge_omit {d : ℕ} (lamLo : ℝ)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ)
    (I : Finset V) (r : V) (hT : TreeReg G d lamLo lam I r)
    (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) (ζ : V) (hζ : ζ ∈ I) :
    hbField G d sl P lam I r a0 wv (Function.update σ ζ true) ζ =
      hbField G d sl P lam I r a0 wv (Function.update σ ζ false) ζ :=
  hb_bridge_aux.hb_bridge_omit_aux G d hT sl P a0 wv σ hζ

/-- Part 3 of `[HB-BRIDGE]` (`SCBatchesStmts.lean:124`, `batches.md:174`): level bound for all
`b ≠ 0 ∨ lamLo ≤ lamc d`. -/
theorem hb_bridge_level {d : ℕ} (hd : 2 ≤ d) (lamLo b CH : ℝ) (hlo : 0 < lamLo)
    (hb_or : b ≠ 0 ∨ lamLo ≤ lamc d)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d) (P : HBProv d)
    (hP : HBValid d lamLo b CH P) (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v)
    (I : Finset V) (r : V) (hT : TreeReg G d lamLo lam I r)
    (a0 : ℝ) (wv : V → ℝ) (hw_le : |a0| + ∑ y, |wv y| ≤ 1)
    (σ : V → Bool) (hσ : 0 < SCProb.hcMu G lam σ) (k : ℕ) :
    ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b ≤
      CH := by
  rcases hb_or with hb | hle
  · exact hb_bridge_aux.hb_bridge_level_ne_zero G d hb hdeg sl P hP hlam hT a0 wv hw_le hσ k
  · by_cases hb0 : b = 0
    · subst hb0
      exact hb_bridge_aux.hb_bridge_level_zero_of_le G d hd hle hdeg sl P hP lam I r a0 wv σ k
    · exact hb_bridge_aux.hb_bridge_level_ne_zero G d hb0 hdeg sl P hP hlam hT a0 wv hw_le hσ k

/-- Full `[HB-BRIDGE]` (`SCBatchesStmts.lean:109`) under the sharp necessary and sufficient side
condition `b ≠ 0 ∨ lamLo ≤ lamc d`. -/
theorem hb_bridge_of_ne_zero_or_le {d : ℕ} (hd : 2 ≤ d) :
    ∀ (lamLo b CH : ℝ), 0 < lamLo → (b ≠ 0 ∨ lamLo ≤ lamc d) →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
        HBValid d lamLo b CH P → ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v) →
        ∀ (I : Finset V) (r : V), TreeReg G d lamLo lam I r →
        ∀ (a0 : ℝ) (wv : V → ℝ), (∀ y, wv y ≠ 0 → G.Adj r y) → |a0| + ∑ y, |wv y| ≤ 1 →
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          (a0 * SCCutsPre.occB r σ + ∑ y, wv y * SCCutsPre.occB y σ) -
              piB (SCProb.hcMu G lam) I
                (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
            ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * SCProb.hbRes (SCProb.hcMu G lam) ζ σ) ∧
        (∀ σ : V → Bool, ∀ ζ ∈ I,
          hbField G d sl P lam I r a0 wv (Function.update σ ζ true) ζ =
            hbField G d sl P lam I r a0 wv (Function.update σ ζ false) ζ) ∧
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ k : ℕ,
          ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b ≤
              CH) :=
  fun lamLo b CH hlo hbor V _ _ G _ hdeg sl P hP lam hlam I r hT a0 wv hw_adj hw_le =>
    ⟨fun σ hσ => hb_bridge_repr hd lamLo b CH hlo V G hdeg sl P hP lam hlam I r hT a0 wv hw_adj hw_le σ hσ,
      fun σ ζ hζ => hb_bridge_omit lamLo V G sl P lam I r hT a0 wv σ ζ hζ,
      fun σ hσ k => hb_bridge_level hd lamLo b CH hlo hbor V G hdeg sl P hP lam hlam I r hT a0 wv hw_le σ hσ k⟩

/-- Full `[HB-BRIDGE]` for every `0 < b` (covers all consumers of `HbBridgeStmt`). -/
theorem hb_bridge_of_pos {d : ℕ} (hd : 2 ≤ d) :
    ∀ (lamLo b CH : ℝ), 0 < lamLo → 0 < b →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
        HBValid d lamLo b CH P → ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v) →
        ∀ (I : Finset V) (r : V), TreeReg G d lamLo lam I r →
        ∀ (a0 : ℝ) (wv : V → ℝ), (∀ y, wv y ≠ 0 → G.Adj r y) → |a0| + ∑ y, |wv y| ≤ 1 →
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          (a0 * SCCutsPre.occB r σ + ∑ y, wv y * SCCutsPre.occB y σ) -
              piB (SCProb.hcMu G lam) I
                (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
            ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * SCProb.hbRes (SCProb.hcMu G lam) ζ σ) ∧
        (∀ σ : V → Bool, ∀ ζ ∈ I,
          hbField G d sl P lam I r a0 wv (Function.update σ ζ true) ζ =
            hbField G d sl P lam I r a0 wv (Function.update σ ζ false) ζ) ∧
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ k : ℕ,
          ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b ≤
              CH) :=
  fun lamLo b CH hlo hb => hb_bridge_of_ne_zero_or_le hd lamLo b CH hlo (Or.inl hb.ne')

/-- Formal disproof of the frozen `HbBridgeStmt d` (`SCBatchesStmts.lean:109`) at the degenerate
parameters `lamLo = lamc d + 1`, `b = 0`, `CH = 0`, `G = ⊥` on `Unit`, `lam = 0`, `I = {()}`, `k = 0`. -/
theorem not_hbBridgeStmt {d : ℕ} (hd : 2 ≤ d) : ¬ HbBridgeStmt d := by
  intro H
  have hlc : 0 < lamc d := lamc_pos hd
  have hlo : 0 < lamc d + 1 := by linarith
  let G : SimpleGraph Unit := ⊥
  have hdeg : ∀ v : Unit, G.degree v ≤ d + 1 := fun _ => by simp [G]
  let sl : Walks.SlotLabel G d := ⟨fun _ _ => 0, fun h => by simp [G] at h⟩
  let P : HBProv d := fun _ _ _ _ _ _ => 0
  have hP : HBValid d (lamc d + 1) 0 0 P := by
    intro S lam hT a0 w _
    have hS : S = ∅ := by
      ext z
      simp only [notMem_empty, iff_false]
      intro hz
      have h1 := hT.lam_lo z hz
      have h2 := hT.lam_hi z hz
      linarith
    subst hS
    constructor
    · intro I
      have hI : I.1 = ∅ := subset_empty.1 ((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1
      have hsub : Subsingleton (SCHeat.Cfg (∅ : Finset (Wd d))) :=
        ⟨fun a b => Subtype.ext (by
          have ha := subset_empty.1 ((SCAn.Poisson.mem_indepSets_iff _).1 a.2).1
          have hb := subset_empty.1 ((SCAn.Poisson.mem_indepSets_iff _).1 b.2).1
          rw [ha, hb])⟩
      have hZ : SCHeat.hcZ (∅ : Finset (Wd d)) lam = 1 := by
        unfold SCHeat.hcZ SCHeat.wt SCAn.Poisson.hcWt
        rw [Fintype.sum_subsingleton _ I, hI]; simp
      have hE : SCHeat.hcE (∅ : Finset (Wd d)) lam (SCHeat.linObs a0 w) =
          SCHeat.linObs a0 w ∅ := by
        unfold SCHeat.hcE
        rw [hZ, div_one, Fintype.sum_subsingleton _ I]
        simp [SCHeat.wt, SCAn.Poisson.hcWt, hI]
      rw [hI, hE, sub_self, sum_empty]
    · intro _ k; simp [SCHeat.level]
  let lam : Unit → ℝ := fun _ => 0
  let I : Finset Unit := {()}
  have hT : TreeReg G d (lamc d + 1) lam I () := by
    refine ⟨mem_singleton_self (), ?_, ?_, fun _ _ => Or.inl rfl⟩
    · intro y hy
      rw [mem_singleton.1 hy]
      exact ⟨[()], by simp [ipath, Walks.mem_pfrom, I], rfl⟩
    · intro γ hγ γ' hγ' _
      have h1 : ∀ l ∈ ipath G I (), l = [()] := by
        intro l hl
        simp only [ipath, mem_filter, Walks.mem_pfrom, I, mem_singleton] at hl
        obtain ⟨⟨hhd, hnd, _⟩, _⟩ := hl
        match l, hhd, hnd with
        | [()], _, _ => rfl
        | () :: () :: _, _, hnd => simp at hnd
      rw [h1 γ hγ, h1 γ' hγ']
  have h3 := (H (lamc d + 1) 0 0 hlo Unit G hdeg sl P hP lam (fun _ => le_rfl) I () hT 0
    (fun _ => 0) (fun _ h => absurd rfl h) (by simp)).2.2
  let σ : Unit → Bool := fun _ => false
  have hσ : 0 < SCProb.hcMu G lam σ := by
    unfold SCProb.hcMu SCProb.hcWeight
    have hocc : SCProb.occSet σ = ∅ := by ext x; simp [SCProb.occSet, σ]
    have h1 : (if IsIndep G (SCProb.occSet σ) then ∏ z ∈ SCProb.occSet σ, lam z else 0) = 1 := by
      have hind : IsIndep G (∅ : Finset Unit) := fun x hx => absurd hx (notMem_empty _)
      rw [hocc, if_pos hind]; simp
    have hsum : (∑ τ : Unit → Bool,
        if IsIndep G (SCProb.occSet τ) then ∏ z ∈ SCProb.occSet τ, lam z else 0) = 1 := by
      rw [Fintype.sum_eq_single σ]
      · exact h1
      · intro τ hτ
        have ht : τ () = true := by
          cases h : τ ()
          · exfalso; apply hτ; funext u; cases u; exact h
          · rfl
        split_ifs
        · exact prod_eq_zero (i := ()) (by simp [SCProb.occSet, ht]) rfl
        · rfl
    rw [h1, hsum]; norm_num
  have hle := h3 σ hσ 0
  have hfil : (ipath G I ()).filter (fun γ => γ.length = 0 + 1) = {[()]} := by
    ext l
    simp only [mem_filter, mem_singleton, ipath, Walks.mem_pfrom, I]
    constructor
    · rintro ⟨⟨⟨hhd, _, _⟩, _⟩, hlen⟩
      match l, hhd, hlen with
      | [()], _, _ => rfl
    · rintro rfl; simp
  rw [hfil, sum_singleton] at hle
  simp at hle
  linarith

/-- **[HB-BRIDGE] node proof** for the repaired statement `HbBridgePosStmt` (`SCBatchesStmtsHb.lean`):
representation and omission unconditionally, the level bound for `0 < b`. -/
theorem hb_bridge_proof {d : ℕ} (hd : 2 ≤ d) : HbBridgePosStmt d :=
  fun lamLo b CH hlo V _ _ G _ hdeg sl P hP lam hlam I r hT a0 wv hw_adj hw_le =>
    ⟨fun σ hσ => hb_bridge_repr hd lamLo b CH hlo V G hdeg sl P hP lam hlam I r hT a0 wv hw_adj hw_le σ hσ,
      fun σ ζ hζ => hb_bridge_omit lamLo V G sl P lam I r hT a0 wv σ ζ hζ,
      fun hb σ hσ k =>
        hb_bridge_level hd lamLo b CH hlo (Or.inl hb.ne') V G hdeg sl P hP lam hlam I r hT a0 wv hw_le σ hσ k⟩

/-- The repaired statement implies the variant with `0 < b` in front of all three parts
(the type of `hb_bridge_of_pos`). -/
theorem hbBridgePos_front {d : ℕ} (H : HbBridgePosStmt d) :
    ∀ (lamLo b CH : ℝ), 0 < lamLo → 0 < b →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (sl : Walks.SlotLabel G d) (P : HBProv d),
        HBValid d lamLo b CH P → ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v) →
        ∀ (I : Finset V) (r : V), TreeReg G d lamLo lam I r →
        ∀ (a0 : ℝ) (wv : V → ℝ), (∀ y, wv y ≠ 0 → G.Adj r y) → |a0| + ∑ y, |wv y| ≤ 1 →
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
          (a0 * SCCutsPre.occB r σ + ∑ y, wv y * SCCutsPre.occB y σ) -
              piB (SCProb.hcMu G lam) I
                (fun τ => a0 * SCCutsPre.occB r τ + ∑ y, wv y * SCCutsPre.occB y τ) σ =
            ∑ ζ ∈ I, hbField G d sl P lam I r a0 wv σ ζ * SCProb.hbRes (SCProb.hcMu G lam) ζ σ) ∧
        (∀ σ : V → Bool, ∀ ζ ∈ I,
          hbField G d sl P lam I r a0 wv (Function.update σ ζ true) ζ =
            hbField G d sl P lam I r a0 wv (Function.update σ ζ false) ζ) ∧
        (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ k : ℕ,
          ∑ γ ∈ (ipath G I r).filter (fun γ => γ.length = k + 1),
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * hbField G d sl P lam I r a0 wv σ (γ.getLastD r)| ^ b ≤
              CH) :=
  fun lamLo b CH hlo hb V _ _ G _ hdeg sl P hP lam hlam I r hT a0 wv hw_adj hw_le =>
    have h := H lamLo b CH hlo V G hdeg sl P hP lam hlam I r hT a0 wv hw_adj hw_le
    ⟨h.1, h.2.1, h.2.2 hb⟩

end CritFPTAS.SCBatches.N
