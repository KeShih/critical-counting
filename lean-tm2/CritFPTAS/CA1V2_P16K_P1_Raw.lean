import CritFPTAS.CA1V2_P16K_P1_Graph

/-!
# P16K-P1 (p16k-P1). Exact weights and owner times of unlinked pieces

* `rawExact_append_unlinked`: the exact D8 weight (`altAgy.rawExact`) is multiplicative over
  two unlinked sub-placements: disjoint matrix output darts and no reading relation either way.
  The only global coupling of `rawExact` is `D8.stoppedProb` through `P7.deliveries`; a reader of
  one side sees zero `D8.massAt` from the emissions of an unread side (`stoppedProb_union`).
* `keep_pairwise`: inside a placement of `D8.placements` no two parts have centred owners at the
  same time (the restricted sources are centred inside pairwise separated block spans).
* `flatMap_perm_of_pairwise`, `perm_flatten_comps`: the owner lists of the components of a
  placement concatenate, in any order of the components, to the owner list of the placement.

No `sorry`, no new axioms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P1
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open CritFPTAS.CA1V2J.P16.altAgy
open private unitStoppedRows_eq_listProd scalar_append
  from CritFPTAS.CA1V2_P16_alt_agy_W2_Sites
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Multiplicativity of `rawExact` over unlinked pieces -/

section Raw
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)

theorem deliveries_append (c₁ c₂ : List (Part d x.t)) :
    P7.deliveries x w (c₁ ++ c₂) = P7.deliveries x w c₁ ∪ P7.deliveries x w c₂ := by
  ext lab
  rw [mem_union, mem_deliveries, mem_deliveries, mem_deliveries]
  simp only [List.mem_append]
  constructor
  · rintro ⟨J, hJ | hJ, hl⟩
    · exact Or.inl ⟨J, hJ, hl⟩
    · exact Or.inr ⟨J, hJ, hl⟩
  · rintro (⟨J, hJ, hl⟩ | ⟨J, hJ, hl⟩)
    · exact ⟨J, Or.inl hJ, hl⟩
    · exact ⟨J, Or.inr hJ, hl⟩

theorem ordered_append (c₁ c₂ : List (Part d x.t)) :
    P7.ordered x (c₁ ++ c₂) = P7.ordered x c₁ ++ P7.ordered x c₂ := by
  unfold P7.ordered
  exact List.flatMap_append

/-- Emissions with zero mass at every root do not change the stop probabilities. -/
theorem stoppedProb_union (L : Plan d) (a : D8.Request x) (D₁ D₂ : D8.Labels x)
    (B : D8.Mask d) (h0 : ∀ zz ∈ D8.roots L x a, ∀ j ∈ D₂, D8.massAt L x a zz j = 0) :
    D8.stoppedProb L x a (D₁ ∪ D₂) B = D8.stoppedProb L x a D₁ B := by
  unfold D8.stoppedProb
  refine Finset.prod_congr rfl fun zz hz => ?_
  have hs : ∑ j ∈ D₁ ∪ D₂, D8.massAt L x a zz j = ∑ j ∈ D₁, D8.massAt L x a zz j := by
    refine (Finset.sum_subset subset_union_left fun j hj hj1 => ?_).symm
    rcases mem_union.mp hj with h1 | h2
    · exact (hj1 h1).elim
    · exact h0 zz hz j h2
  simp only [hs]

variable (η : D6.Sample (plan hd Q ε h) p x) (v : ℂ)

theorem unitStoppedRows_append_unlinked {c₁ c₂ : List (Part d x.t)}
    (h₁ : ¬ Reads hd Q ε h x w c₁ c₂) (h₂ : ¬ Reads hd Q ε h x w c₂ c₁) :
    altAgy.unitStoppedRows L₀ p x w (c₁ ++ c₂) hd η v =
      altAgy.unitStoppedRows L₀ p x w c₁ hd η v * altAgy.unitStoppedRows L₀ p x w c₂ hd η v := by
  rw [unitStoppedRows_eq_listProd, unitStoppedRows_eq_listProd, unitStoppedRows_eq_listProd,
    ordered_append, List.map_append, List.prod_append, deliveries_append]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg List.prod (List.map_congr_left fun e he => ?_)
    by_cases hact : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e
    · rw [if_pos hact, if_pos hact]
      refine congrArg (HMul.hMul (altAgy.unitFixedRow L₀ p x w hd η e))
        (Finset.sum_congr rfl fun B _ => ?_)
      rw [stoppedProb_union x L₀ _ _ _ B fun zz hz j hj => ?_]
      by_contra hne
      exact h₁ ⟨e, he, hact.2.1, zz, hz, j, hj, hne⟩
    · rw [if_neg hact, if_neg hact]
  · refine congrArg List.prod (List.map_congr_left fun e he => ?_)
    by_cases hact : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e
    · rw [if_pos hact, if_pos hact]
      refine congrArg (HMul.hMul (altAgy.unitFixedRow L₀ p x w hd η e))
        (Finset.sum_congr rfl fun B _ => ?_)
      rw [union_comm, stoppedProb_union x L₀ _ _ _ B fun zz hz j hj => ?_]
      by_contra hne
      exact h₂ ⟨e, he, hact.2.1, zz, hz, j, hj, hne⟩
    · rw [if_neg hact, if_neg hact]

variable (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z : ℂ) (θ : Fin x.t → Fin m)

/-- **Exact multiplicativity of the D8 weight over unlinked pieces.** -/
theorem rawExact_append_unlinked {c₁ c₂ : List (Part d x.t)}
    (hdj : Disjoint (matDarts x c₁) (matDarts x c₂))
    (h₁ : ¬ Reads hd Q ε h x w c₁ c₂) (h₂ : ¬ Reads hd Q ε h x w c₂ c₁) :
    rawExact hd Q ε h p x w η a u z v θ (c₁ ++ c₂) =
      rawExact hd Q ε h p x w η a u z v θ c₁ * rawExact hd Q ε h p x w η a u z v θ c₂ := by
  classical
  have hnd : (P7.Matrix.darts x (P7.matrixRows x (c₁ ++ c₂))).Nodup ↔
      (P7.Matrix.darts x (P7.matrixRows x c₁)).Nodup ∧
      (P7.Matrix.darts x (P7.matrixRows x c₂)).Nodup := by
    rw [darts_matrixRows_append, List.nodup_append]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, fun b hb b' hb' hbb => ?_⟩
      subst hbb
      exact disjoint_left.mp hdj (List.mem_toFinset.mpr hb) (List.mem_toFinset.mpr hb')
  have hu : D8.uGrade (c₁ ++ c₂) = D8.uGrade c₁ + D8.uGrade c₂ := by
    simp [D8.uGrade, List.map_append, List.sum_append]
  have hz : D8.zGrade (c₁ ++ c₂) = D8.zGrade c₁ + D8.zGrade c₂ := by
    simp [D8.zGrade, List.map_append, List.sum_append]
  have hmon : mon (D8.uGrade (c₁ ++ c₂)) u = mon (D8.uGrade c₁) u * mon (D8.uGrade c₂) u := by
    rw [hu]; unfold mon; simp [pow_add]; ring
  have hout : Readers.outer L₀ p x w (c₁ ++ c₂) η a =
      Readers.outer L₀ p x w c₁ η a * Readers.outer L₀ p x w c₂ η a := by
    simp [Readers.outer, List.map_append, List.prod_append]
  have hsc := scalar_append Q L₀ p x w θ c₁ c₂
  have hus := unitStoppedRows_append_unlinked hd Q ε h p x w η v h₁ h₂
  unfold rawExact
  rw [hmon, hz, pow_add, hout, hsc, hus]
  simp only [hnd]
  by_cases h1 : (P7.Matrix.darts x (P7.matrixRows x c₁)).Nodup <;>
  by_cases h2 : (P7.Matrix.darts x (P7.matrixRows x c₂)).Nodup
  · simp [h1, h2]; ring
  all_goals simp [h1, h2]

/-- The same up to a permutation and elementwise `PartEquiv`, from `¬ Linked`. -/
theorem rawExact_mul_of_unlinked {c c₁ c₂ c₁' c₂' : List (Part d x.t)}
    (hp : c.Perm (c₁' ++ c₂'))
    (hf₁ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₁' c₁)
    (hf₂ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₂' c₂)
    (hnl : ¬ Linked hd Q ε h x w c₁ c₂) :
    rawExact hd Q ε h p x w η a u z v θ c =
      rawExact hd Q ε h p x w η a u z v θ c₁ * rawExact hd Q ε h p x w η a u z v θ c₂ := by
  have hfp : Disjoint (footprint' L₀ x c₁) (footprint' L₀ x c₂) := by
    by_contra hc; exact hnl (Or.inl hc)
  have hdj := ((disjoint_footprint'_iff L₀ x c₁ c₂).mp hfp).2
  have h₁ : ¬ Reads hd Q ε h x w c₁ c₂ := fun hr => hnl (Or.inr (Or.inl hr))
  have h₂ : ¬ Reads hd Q ε h x w c₂ c₁ := fun hr => hnl (Or.inr (Or.inr hr))
  rw [rawExact_perm hd Q ε h p x w η a u z v θ hp,
    listForall2_rawExact hd Q ε h p x w η a u z v θ (List.rel_append hf₁ hf₂),
    rawExact_append_unlinked hd Q ε h p x w η v a u z θ hdj h₁ h₂]

end Raw

/-! ## 2. Owner times inside a placement -/

section Owners
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements (plan hd Q ε h) p x w)

/-- The kept (centred) owner labels of one part at a time. -/
def keepAt (L : Plan d) (A : Part d x.t) (k : Fin x.t) : List (D2.Row d) :=
  Copies.keep (ReplayScale.collect A.hist.src (ReplayScale.spans L p A.hist) k)

theorem keep_owners_flatMap (L : Plan d) (c : List (Part d x.t)) (k : Fin x.t) :
    Copies.keep (ReplayScale.owners L p c k) = c.flatMap fun A => keepAt p x L A k := by
  induction c with
  | nil => rfl
  | cons A c ih => rw [keep_owners_cons, ih, List.flatMap_cons]; rfl

theorem keep_entry_nil {s : Source d x.t} {k : Fin x.t} (hk : k ∉ s.centered) :
    Copies.keep (ReplayScale.entry s k) = [] := by
  unfold ReplayScale.entry
  rw [if_neg hk]
  split <;> rfl

theorem keep_collect_nil {s : Source d x.t} {k : Fin x.t} (hk : k ∉ s.centered)
    (zs : List D4.Span) : Copies.keep (ReplayScale.collect s zs k) = [] := by
  unfold ReplayScale.collect
  induction zs with
  | nil => rfl
  | cons zz zs ih =>
    rw [List.flatMap_cons, keep_append, ih]
    split
    · rw [keep_entry_nil x hk]; rfl
    · rfl

theorem mem_centered_of_keep {s : Source d x.t} {zs : List D4.Span} {k : Fin x.t}
    (hne : Copies.keep (ReplayScale.collect s zs k) ≠ []) : k ∈ s.centered := by
  by_contra hk
  exact hne (keep_collect_nil x hk zs)

theorem centered_restrictTo (g R : ℕ) (a : Replay d x.t) (B : D4.Block d) :
    (D4.restrictTo g R a B).src.centered = a.src.centered.filter fun k => D4.inside B.span k.val :=
  rfl

/-- **No two parts of a placement own the same time** (centred owners lie inside the pairwise
separated block spans of the placement). -/
theorem keep_pairwise (hx : OK (L₀).K ε p x) (i : Fin (C₀).length) (k : Fin x.t) :
    ((C₀).get i).Pairwise fun A B => keepAt p x L₀ A k = [] ∨ keepAt p x L₀ B k = [] := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨ePl, hePl⟩ := P21.Occurrence.placements L₀ p x w hr hg
  rw [← hePl i]
  obtain ⟨bs, gi, hgv, hlay⟩ := W2.placed_layout hd Q ε h p x w (ePl i)
  have hpw := (W2.pairwise_of_grouped hd L₀ p x hr hg w gi).1
  have hlen : ((ePl i).val.2).length = bs.length := by
    have := congrArg List.length hlay
    simpa only [List.length_map] using this
  have hhist : ∀ (n : ℕ) (hn : n < ((ePl i).val.2).length),
      (((ePl i).val.2)[n]).hist = D4.restrictTo (L₀).block.g p.R
        (P21.Path.replayAt L₀ p x (permanents x.P w) (ePl i).val.1) (bs[n]'(hlen ▸ hn)) := by
    intro n hn
    have h1 := congrArg (fun l => l[n]?) hlay
    simp only [List.getElem?_map] at h1
    rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (hlen ▸ hn)] at h1
    simpa using h1
  have hin : ∀ (n : ℕ) (hn : n < ((ePl i).val.2).length),
      keepAt p x L₀ ((ePl i).val.2)[n] k ≠ [] →
        (bs[n]'(hlen ▸ hn)).span.1 ≤ k.val ∧ k.val ≤ (bs[n]'(hlen ▸ hn)).span.2 := by
    intro n hn hne
    have hc := mem_centered_of_keep x hne
    rw [hhist n hn, centered_restrictTo] at hc
    have := (Finset.mem_filter.mp hc).2
    simpa [D4.inside] using this
  rw [List.pairwise_iff_getElem]
  intro n n' hn hn' hnn'
  by_contra hcon
  push Not at hcon
  have h1 := hin n hn hcon.1
  have h2 := hin n' hn' hcon.2
  have h3 := (List.pairwise_iff_getElem.mp hpw) n n' (hlen ▸ hn) (hlen ▸ hn') hnn'
  omega

end Owners

/-! ## 3. Concatenating owner lists over components -/

section Concat

theorem pairwise_forall_of_symm {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a)
    {l : List α} (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    R a b := by
  have : Std.Symm R := ⟨hR⟩
  exact hl.forall ha hb hab

/-- With at most one nonempty image, `flatMap` is invariant under permutations. -/
theorem flatMap_perm_of_pairwise {α β : Type*} (f : α → List β) {l l' : List α}
    (hp : l.Perm l') (hl : l.Pairwise fun a b => f a = [] ∨ f b = []) :
    l.flatMap f = l'.flatMap f := by
  induction hp with
  | nil => rfl
  | cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ih (List.pairwise_cons.mp hl).2]
  | swap a b l =>
    have hba : f b = [] ∨ f a = [] := (List.pairwise_cons.mp hl).1 a List.mem_cons_self
    simp only [List.flatMap_cons]
    rcases hba with h1 | h1 <;> simp [h1]
  | trans h₁ _ ih₁ ih₂ =>
    rw [ih₁ hl, ih₂ ((List.Perm.pairwise_iff (fun {a b} h' => h'.symm) h₁).mp hl)]

theorem flatten_map_flatMap {α β γ : Type*} (g : γ → List α) (f : α → List β) (l : List γ) :
    (l.map fun T => (g T).flatMap f).flatten = (l.map g).flatten.flatMap f := by
  induction l with
  | nil => rfl
  | cons T l ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_append, ih]

theorem sum_map_ite_unique {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] (n : ℕ)
    (hnd : l.Nodup)
    (a₀ : α) (ha₀ : a₀ ∈ l) (hP : P a₀) (huniq : ∀ a ∈ l, P a → a = a₀) :
    (l.map fun a => if P a then n else 0).sum = n := by
  induction l with
  | nil => cases ha₀
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    obtain ⟨hbl, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha₀ with rfl | ha
    · rw [if_pos hP]
      have h0 : (l.map fun a => if P a then n else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        rw [if_neg]
        intro hPa
        exact hbl ((huniq a (List.mem_cons_of_mem _ ha) hPa) ▸ ha)
      rw [h0, add_zero]
    · have hPb : ¬ P b := by
        intro hPb
        have := huniq b List.mem_cons_self hPb
        subst this
        exact hbl ha
      rw [if_neg hPb, zero_add]
      exact ih hnd' ha fun a ha' hPa => huniq a (List.mem_cons_of_mem _ ha') hPa

end Concat

section ConcatComps
variable {d m : ℕ} {hd : 2 ≤ d} {Q : Quadrature d m} {ε : ℝ} {h : 0 < ε} {x : Instc d}
  {w : Word d x.t}

/-- Concatenating the components of `c` along any enumeration of `comps c` is a permutation
of `c`. -/
theorem perm_flatten_comps (c : List (Part d x.t)) (Ts : List (Finset (Fin (x.t + 1))))
    (hnd : Ts.Nodup) (hTs : ∀ T, T ∈ Ts ↔ T ∈ comps hd Q ε h x w c) :
    (Ts.map fun T => c.filter (selT hd Q ε h x T)).flatten.Perm c := by
  rw [List.perm_iff_count]
  intro A
  rw [List.count_flatten, List.map_map]
  by_cases hA : A ∈ c
  · have hfun : ((fun l => List.count A l) ∘ fun T => c.filter (selT hd Q ε h x T)) =
        fun T => if selT hd Q ε h x T A = true then List.count A c else 0 := by
      funext T
      simp only [Function.comp]
      split
      · rename_i hs; exact List.count_filter hs
      · rename_i hs
        exact List.count_eq_zero_of_not_mem fun hm => hs (List.mem_filter.mp hm).2
    rw [hfun]
    obtain ⟨T₀, hT₀, hs₀⟩ := exists_comp (w := w) hA
    exact sum_map_ite_unique Ts _ _ hnd T₀ ((hTs T₀).mpr hT₀) hs₀ fun T hT hs =>
      selT_unique ((hTs T).mp hT) hT₀ hs hs₀
  · rw [List.count_eq_zero_of_not_mem hA]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hy
    exact List.count_eq_zero_of_not_mem fun hm => hA (List.mem_filter.mp hm).1

end ConcatComps

end CritFPTAS.CA1V2J.P16.P16K.P1
end
