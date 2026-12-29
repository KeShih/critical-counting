import CritFPTAS.CA1V2_P7K_S6_g_I

/-!
# CA-1 v2, P7K, Step 6, piece 6g4 `Roles` (proved)

`roles_proof : Roles hd Q ε h p x` (frozen in CA1V2_P7K_S6_g_I.lean). For every choice `c`, exactly
one grouping of `r` has the roles of `c` (its stretch words are the D words choosing their link):
`P7.Stretch.final_sum` (CA1V2_P7_Stretches.lean:191) with `f ≡ 1` and the link indicator as `u`
gives `Σ_bs weight = 1`, and `weight bs` is the indicator of `roleOK bs c` (`weight_ind`,
`roleOK_iff`), using the words of a grouping (`group_words`: every word occurs once, stretch words
are D words) and the separation of the words of a residual history (`words_nodup`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## The sum over a list of side conditions -/

section Abstract
variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Q]
  (n : ι → ℕ) (isMat : ∀ k, Fin (n k) → Bool) (out inp : ∀ k, Fin (n k) → Q)
  (f : ∀ k, Fin (n k) → ℂ)

theorem list_sum_finset {β α : Type} (l : List β) (s : Finset α) (g : β → α → ℂ) :
    (l.map fun b => ∑ i ∈ s, g b i).sum = ∑ i ∈ s, (l.map fun b => g b i).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

omit [DecidableEq Q] in
open Classical in
/-- If every choice satisfies exactly one of the side conditions `P b`, the expansions with the
conditions `P b ∧ P₀` add up to the expansion with `P₀`. -/
theorem sum_choiceSumP {β : Type} (l : List β) (P : β → (∀ k, Fin (n k)) → Prop)
    (P₀ : (∀ k, Fin (n k)) → Prop) (R : ι → ι → Prop)
    (hP : ∀ c, (l.map fun b => if P b c then (1 : ℂ) else 0).sum = 1) :
    (l.map fun b => choiceSumP n isMat out inp f (fun c => P b c ∧ P₀ c) R).sum =
      choiceSumP n isMat out inp f P₀ R := by
  unfold choiceSumP
  rw [list_sum_finset]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [list_sum_finset]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [List.sum_map_mul_left]
  congr 1
  rw [list_sum_finset]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  by_cases hA : Adm n isMat out inp J π c ∧ P₀ c ∧ ∀ k (hk : k ∈ J), ¬ R k (π ⟨k, hk⟩).1
  · rw [if_pos hA]
    refine (congrArg List.sum (List.map_congr_left
      (g := fun b => (∏ k, f k (c k)) * if P b c then (1 : ℂ) else 0) fun b _ => ?_)).trans ?_
    · by_cases hb : P b c
      · rw [if_pos ⟨hA.1, ⟨hb, hA.2.1⟩, hA.2.2⟩, if_pos hb, mul_one]
      · rw [if_neg fun h => hb h.2.1.1, if_neg hb, mul_zero]
    · rw [List.sum_map_mul_left, hP c, mul_one]
  · rw [if_neg hA]
    exact List.sum_eq_zero fun y hy => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact if_neg fun h => hA ⟨h.1, h.2.1.2, h.2.2⟩

end Abstract

/-! ## The words of a grouping -/

section Words

/-- The words of a block, in order. -/
def blockWords (b : D4.Block d) : List (WWord d) :=
  b.stretch ++ match b.terminal with
    | .wd v => [v]
    | .ob .. => []

theorem wallBlocks_words {t : ℕ} (g : ℕ) (a : Replay d t) (lo hi : ℕ) (att : List (Rec d))
    (ws : List (WWord d)) (hlo : lo ≤ t) :
    (D4.wallBlocks g a lo hi att ws).flatMap blockWords = ws ∧
      ∀ b ∈ D4.wallBlocks g a lo hi att ws, ∀ v ∈ b.stretch, v ∈ ws := by
  unfold D4.wallBlocks
  cases hw : ws with
  | nil =>
    split
    · simp
    · rename_i z zs _
      refine ⟨?_, ?_⟩
      · simp only [List.flatMap_cons, blockWords, D4.sliceItem, List.append_nil, List.nil_append]
        simp [List.flatMap_map, blockWords]
      · intro b hb v hv
        simp only [List.mem_cons, List.mem_map] at hb
        rcases hb with rfl | ⟨u, _, rfl⟩ <;> simp at hv
  | cons v vs =>
    obtain ⟨z, zs, hz, _⟩ := P7.Stretch.first_wall a g lo hi hlo
    simp only [List.isEmpty_cons, Bool.not_false, hz]
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_cons, blockWords, D4.sliceItem, List.append_nil]
      simp [List.flatMap_map, blockWords]
    · intro b hb u hu
      simp only [List.mem_cons, List.mem_map] at hb
      rcases hb with rfl | ⟨y, _, rfl⟩
      · exact hu
      · simp at hu

/-- Every word of the work list occurs once in a grouping; stretch words are D words. -/
theorem group_words {t : ℕ} (g : ℕ) (a : Replay d t) :
    ∀ (xs : List (Item d)) (ws : List (WWord d)), (∀ y ∈ xs, y.lo ≤ t) →
      (∀ v ∈ ws, v.st.cdPiv.isSome = true) →
      ∀ bs ∈ D4.group g a xs ws, bs.flatMap blockWords = ws ++ words xs ∧
        ∀ b ∈ bs, ∀ v ∈ b.stretch, v.st.cdPiv.isSome = true
  | [], ws, _, hws => by
    intro bs hbs
    rw [D4.group] at hbs
    split at hbs
    · rename_i he
      rw [List.mem_singleton.mp hbs]
      have : ws = [] := List.isEmpty_iff.mp he
      subst this
      simp [words]
    · simp at hbs
  | .ob lo hi att :: rest, ws, hlo, hws => by
    intro bs hbs
    rw [D4.group] at hbs
    obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp hbs
    have hw := wallBlocks_words g a lo hi att ws (hlo _ List.mem_cons_self)
    have ih := group_words g a rest [] (fun y hy => hlo y (List.mem_cons_of_mem _ hy))
      (by simp) bs' hbs'
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_append, hw.1, ih.1]
      simp [words]
    · intro b hb v hv
      rcases List.mem_append.mp hb with hb | hb
      · exact hws v (hw.2 b hb v hv)
      · exact ih.2 b hb v hv
  | .wd w :: rest, ws, hlo, hws => by
    intro bs hbs
    have hlo' : ∀ y ∈ rest, y.lo ≤ t := fun y hy => hlo y (List.mem_cons_of_mem _ hy)
    rw [D4.group] at hbs
    split at hbs
    · simp at hbs
    · have hclose : ∀ bs ∈ (D4.group g a rest []).map (⟨ws, .wd w⟩ :: ·),
          bs.flatMap blockWords = ws ++ words (.wd w :: rest) ∧
            ∀ b ∈ bs, ∀ v ∈ b.stretch, v.st.cdPiv.isSome = true := by
        intro bs hbs
        obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp hbs
        have ih := group_words g a rest [] hlo' (by simp) bs' hbs'
        refine ⟨?_, ?_⟩
        · rw [List.flatMap_cons, ih.1]
          simp [blockWords, words]
        · intro b hb v hv
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hws v hv
          · exact ih.2 b hb v hv
      split at hbs
      · rename_i hcd
        rcases List.mem_append.mp hbs with hbs | hbs
        · exact hclose bs hbs
        · have ih := group_words g a rest (ws ++ [w]) hlo'
            (fun v hv => by
              rcases List.mem_append.mp hv with hv | hv
              · exact hws v hv
              · rw [List.mem_singleton.mp hv]; exact hcd) bs hbs
          refine ⟨?_, ih.2⟩
          rw [ih.1]
          simp [words]
      · exact hclose bs hbs

end Words

/-! ## The weight of a grouping with the link indicator -/

section Weight
variable {t : ℕ} (a : Replay d t) (Lk : WWord d → Prop)

open Classical in
/-- The link indicator. -/
def ind (v : WWord d) : ℂ := if Lk v then 1 else 0

theorem ind_mul (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then (1 : ℂ) else 0) * if B then 1 else 0) = if A ∧ B then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

open Classical in
theorem chain_ind (ws : List (WWord d)) (j : ℕ) :
    P7.Stretch.chain (fun v _ => ind Lk v) ws j = if ∀ v ∈ ws, Lk v then 1 else 0 := by
  induction ws with
  | nil => simp [P7.Stretch.chain]
  | cons v vs ih =>
    rw [P7.Stretch.chain, ih]
    change ((if Lk v then (1 : ℂ) else 0) * if ∀ v ∈ vs, Lk v then 1 else 0) = _
    rw [ind_mul]
    exact if_congr (by simp) rfl rfl

open Classical in
theorem block_ind (b : D4.Block d) :
    P7.Stretch.block a (fun _ => 1) (fun v _ => ind Lk v) b =
      if (∀ v ∈ b.stretch, Lk v) ∧
          (∀ v, b.terminal = .wd v → v.st.cdPiv.isSome = true → ¬ Lk v) then 1 else 0 := by
  unfold P7.Stretch.block
  rw [chain_ind]
  cases ht : b.terminal with
  | ob lo hi att =>
    dsimp only
    rw [mul_one]
    exact if_congr (by simp) rfl rfl
  | wd v =>
    dsimp only
    unfold P7.Stretch.close
    dsimp only
    by_cases hc : v.st.cdPiv.isSome = true <;> by_cases hl : Lk v <;>
      by_cases h1 : ∀ u ∈ b.stretch, Lk u <;> simp [hc, hl, h1, ind]

open Classical in
/-- With `f ≡ 1` and the link indicator, `weight` is the indicator of the roles. -/
theorem weight_ind (bs : List (D4.Block d)) :
    P7.Stretch.weight a (fun _ => 1) (fun v _ => ind Lk v) bs =
      if (∀ b ∈ bs, ∀ v ∈ b.stretch, Lk v) ∧
          (∀ b ∈ bs, ∀ v, b.terminal = .wd v → v.st.cdPiv.isSome = true → ¬ Lk v) then 1
      else 0 := by
  induction bs with
  | nil => simp [P7.Stretch.weight]
  | cons b bs ih =>
    unfold P7.Stretch.weight at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, block_ind, ind_mul]
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

end Weight

/-! ## The roles of a residual grouping -/

section Residual
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The words of a residual history are separated, hence distinct. -/
theorem words_nodup (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {r : Replay d x.t}
    (hfin : r ∈ finals L p x (permanents x.P w)) : (words r.work).Nodup := by
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hfin
  have hv := (P3.layer_valid p x L w hr hg hfin).1
  have hp := P3.separated hv.gap hv.lohi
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
  refine hp'.imp_of_mem ?_
  intro u v hu _ huv he
  subst he
  have hle : u.s ≤ u.e := by
    have hm : Item.wd u ∈ r.work := by
      unfold words at hu
      obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hu
      cases it with
      | wd v' => simp only [Option.some.injEq] at he; subst he; exact hit
      | ob => simp at he
    exact hv.lohi _ hm
  omega

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- **6g4 `Roles` holds.** -/
theorem roles_proof : Roles hd Q ε h p x := by
  classical
  intro hx w _ r hr σ _ js _ u φ
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hnd := words_nodup L₀ p x w hR hg hfin
  have hlo : ∀ y ∈ r.work, y.lo ≤ x.t := by
    have hfin' := hfin
    change r ∈ P3.layer L₀ p x w (rounds L₀ p x (permanents x.P w)) at hfin'
    have hv := (P3.layer_valid p x L₀ w hR hg hfin').1
    intro y hy
    exact (hv.lohi y hy).trans (P7.Stretch.bounds_layer hR hg hfin' y hy)
  let ws := words r.work
  have hdnd : (dirIncs ws).Nodup := hnd.filter _
  -- the link predicate of a choice
  unfold GroupChoiceF ChoiceSumF ChoiceSumP
  refine sum_choiceSumP _ _ _ _ _ _ (fun bs c => roleOK x w bs c) _ _ fun c => ?_
  let Lk : WWord d → Prop := fun v => ∃ k : Fin (dirIncs ws).length,
    (dirIncs ws).get k = v ∧ (rowAt x w c (.inr k)).1.ch = .stop
  have hLk : ∀ k : Fin (dirIncs ws).length,
      Lk ((dirIncs ws).get k) ↔ (rowAt x w c (.inr k)).1.ch = .stop := by
    intro k
    refine ⟨fun ⟨k', hk', hs⟩ => ?_, fun hs => ⟨k, rfl, hs⟩⟩
    have : k' = k := (List.Nodup.get_inj_iff hdnd).mp hk'
    subst this
    exact hs
  have hfs := P7.Stretch.final_sum (fun _ => (1 : ℂ)) (fun v _ => ind Lk v) L₀ p x w r hR hg hfin
  have h1 : ((words r.work).map fun _ => (1 : ℂ)).prod = 1 := by simp
  rw [h1] at hfs
  refine Eq.trans ?_ hfs
  refine congrArg List.sum (List.map_congr_left fun bs hbs => ?_)
  rw [weight_ind]
  obtain ⟨hwords, hcd⟩ := group_words (L₀).block.g r r.work [] hlo (by simp) bs hbs
  simp only [List.nil_append] at hwords
  -- membership in the words of the grouping
  have hmemw : ∀ v, v ∈ ws ↔ ∃ b ∈ bs, v ∈ blockWords b := by
    intro v
    change v ∈ words r.work ↔ _
    rw [← hwords, List.mem_flatMap]
  have hnd' : (bs.flatMap blockWords).Nodup := by rw [hwords]; exact hnd
  -- a word cannot be both a stretch word and a terminal of the grouping
  have hsep : ∀ b ∈ bs, ∀ b' ∈ bs, ∀ v ∈ b.stretch, b'.terminal = .wd v → False := by
    intro b hb b' hb' v hv ht
    -- count occurrences in the flattened word list
    have h1 : v ∈ blockWords b := List.mem_append_left _ hv
    have h2 : v ∈ blockWords b' := by simp [blockWords, ht]
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hb
    by_cases hbb : b = b'
    · subst hbb
      have hnb : (blockWords b).Nodup := by
        have := hnd'
        rw [hl, List.flatMap_append, List.flatMap_cons] at this
        exact (List.nodup_append.mp (List.nodup_append.mp this).2.1).1
      unfold blockWords at hnb
      rw [ht] at hnb
      exact (List.nodup_append.mp hnb).2.2 v hv v (List.mem_singleton_self _) rfl
    · -- b and b' occupy different positions of `bs`
      have hcount : 2 ≤ (bs.flatMap blockWords).count v := by
        rw [List.count_flatMap,
          show (List.count v ∘ blockWords) = fun b => (blockWords b).count v from rfl]
        have hb0 : 1 ≤ (blockWords b).count v := List.count_pos_iff.mpr h1
        have hb1 : 1 ≤ (blockWords b').count v := List.count_pos_iff.mpr h2
        have hsum : ((bs.map (fun b => (blockWords b).count v))).sum ≥
            (blockWords b).count v + (blockWords b').count v := by
          have hb'' : b' ∈ l₁ ++ l₂ := by
            rw [hl] at hb'
            rcases List.mem_append.mp hb' with h | h
            · exact List.mem_append_left _ h
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h.symm hbb
              · exact List.mem_append_right _ h
          rw [hl, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          have := List.le_sum_of_mem (List.mem_map_of_mem
            (f := fun b => (blockWords b).count v) hb'')
          rw [List.map_append, List.sum_append] at this
          omega
        omega
      have := List.nodup_iff_count_le_one.mp hnd' v
      omega
  have hiff : roleOK x w bs c ↔ ((∀ b ∈ bs, ∀ v ∈ b.stretch, Lk v) ∧
      (∀ b ∈ bs, ∀ v, b.terminal = .wd v → v.st.cdPiv.isSome = true → ¬ Lk v)) := by
    refine ⟨fun hrole => ?_, fun hcond => ?_⟩
    · refine ⟨fun b hb v hv => ?_, fun b hb v ht hc hL => ?_⟩
      · have hm : v ∈ ws := (hmemw v).mpr ⟨b, hb, List.mem_append_left _ hv⟩
        have hd' : v ∈ dirIncs ws := List.mem_filter.mpr ⟨hm, hcd b hb v hv⟩
        obtain ⟨k, hk⟩ := List.get_of_mem hd'
        rw [← hk]
        exact (hLk k).mpr ((hrole k).mpr (by rw [hk]; exact List.mem_flatMap.mpr ⟨b, hb, hv⟩))
      · obtain ⟨k, hk, hs⟩ := hL
        have hm := (hrole k).mp hs
        obtain ⟨b', hb', hv'⟩ := List.mem_flatMap.mp hm
        rw [hk] at hv'
        exact hsep b' hb' b hb v hv' ht
    · obtain ⟨h1, h2⟩ := hcond
      intro k
      constructor
      · intro hs
        have hL : Lk ((dirIncs ws).get k) := (hLk k).mpr hs
        have hm : (dirIncs ws).get k ∈ ws := (List.mem_filter.mp (List.get_mem _ _)).1
        obtain ⟨b, hb, hv⟩ := (hmemw _).mp hm
        unfold blockWords at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact List.mem_flatMap.mpr ⟨b, hb, hv⟩
        · cases ht : b.terminal with
          | ob => rw [ht] at hv; simp at hv
          | wd v' =>
            rw [ht] at hv
            have he : (dirIncs ws).get k = v' := List.mem_singleton.mp hv
            have hcdk : ((dirIncs ws).get k).st.cdPiv.isSome = true := by
              have hmem : (dirIncs ws).get k ∈ dirIncs ws := List.get_mem _ _
              unfold dirIncs at hmem
              exact (List.mem_filter.mp hmem).2
            rw [he] at hcdk hL
            exact absurd hL (h2 b hb v' ht hcdk)
      · intro hm
        obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp hm
        exact (hLk k).mp (h1 b hb _ hv)
  by_cases hA : roleOK x w bs c
  · rw [if_pos hA, if_pos (hiff.mp hA)]
  · rw [if_neg hA, if_neg (fun h => hA (hiff.mpr h))]

end Residual

end CritFPTAS.CA1V2J.P7K.S6.G
end
