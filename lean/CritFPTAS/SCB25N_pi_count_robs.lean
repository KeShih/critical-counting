import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `pi_count_robs` (`proof/interpolation.md:91`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset CritFPTAS.SC.Phi

private lemma bareRun_wordPref {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) : ∀ {t : ℕ} (w : Word d t) (hw : (P.bareRun w).isSome = true)
    {s : ℕ} (hs : s ≤ t), (P.bareRun (wordPref w s hs)).isSome = true
  | 0, w, hw, s, hs => by
    have hs0 : s = 0 := by omega
    subst s
    rwa [wordPref_self]
  | t + 1, w, hw, s, hs => by
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · rwa [wordPref_self]
    · have hs' : s ≤ t := by omega
      have htail : (P.bareRun (Fin.tail w)).isSome = true := by
        have heq : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
        rw [heq] at hw
        exact P.bareLive_closed t (Fin.tail w) (w 0) hw
      have heq : wordPref w s hs = wordPref (Fin.tail w) s hs' := by
        funext i
        simp only [wordPref, Fin.tail]
        congr 1
        ext
        simp
        omega
      rw [heq]
      exact bareRun_wordPref P (Fin.tail w) htail hs'

private lemma bareRun_visited_mono {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) {i s : ℕ} (his : i ≤ s) (hs : s ≤ t)
    {bsi bs : BareState V} (hbi : P.bareRun (wordPref w i (his.trans hs)) = some bsi)
    (hbs : P.bareRun (wordPref w s hs) = some bs) : bsi.visited ⊆ bs.visited := by
  induction s generalizing bs with
  | zero =>
    have hi0 : i = 0 := by omega
    subst i
    rw [hbi, Option.some.injEq] at hbs
    subst bs
    exact subset_rfl
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le his with rfl | hlt
    · rw [hbi, Option.some.injEq] at hbs
      subst bs
      exact subset_rfl
    · have hnext := hbs
      rw [wordPref_succ w s hs, P.bareRun_ext] at hnext
      obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.1 hnext
      obtain ⟨u, hu, huS, hnv, rfl⟩ := P.bdc_step hstep
      exact (ih (show i ≤ s by omega) (show s ≤ t by omega) hbi hbs0).trans
        (subset_insert u bs0.visited)

private lemma bareState_wordPref {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    {s : ℕ} (hs : s ≤ t) :
    ∃ bs, P.bareRun (wordPref w s hs) = some bs ∧ bs.cur = bareVtx P w s ∧
      bs.pred = if s = 0 then none else some (bareVtx P w (s - 1)) := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (bareRun_wordPref P w hw hs)
  have hcur : bs.cur = bareVtx P w s := by
    unfold bareVtx
    rw [dif_pos hs, hbs]
  refine ⟨bs, hbs, hcur, ?_⟩
  by_cases hs0 : s = 0
  · subst s
    have h0 : P.bareRun (wordPref w 0 hs) = some ⟨{P.root}, P.root, none⟩ := by
      rw [wordPref_zero]
      rfl
    rw [h0, Option.some.injEq] at hbs
    subst bs
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hnext := hbs
    rw [wordPref_succ w k hs, P.bareRun_ext] at hnext
    obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.1 hnext
    obtain ⟨u, hu, huS, hnv, rfl⟩ := P.bdc_step hstep
    change some bs0.cur = some (bareVtx P w k)
    congr 1
    unfold bareVtx
    rw [dif_pos (show k ≤ t by omega), hbs0]

private lemma bareVtx_mem_S {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    {s : ℕ} (hs : s ≤ t) : bareVtx P w s ∈ P.S := by
  obtain ⟨bs, hbs, hcur, -⟩ := bareState_wordPref P w hw hs
  obtain ⟨hcv, hvS⟩ := P.bdc_inv _ bs hbs
  rw [← hcur]
  exact hvS hcv

private lemma bareVtx_mem_visited {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    {i s : ℕ} (his : i ≤ s) (hs : s ≤ t) {bs : BareState V}
    (hbs : P.bareRun (wordPref w s hs) = some bs) : bareVtx P w i ∈ bs.visited := by
  have hi : i ≤ t := his.trans hs
  obtain ⟨bsi, hbi⟩ := Option.isSome_iff_exists.1 (bareRun_wordPref P w hw hi)
  have hsub := bareRun_visited_mono P w his hs hbi hbs
  have hcur : bsi.cur = bareVtx P w i := by
    unfold bareVtx
    rw [dif_pos hi, hbi]
  rw [← hcur]
  exact hsub (P.bdc_inv _ bsi hbi).1

private lemma bareVtx_ne_of_lt {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    {i j : ℕ} (hij : i < j) (hj : j ≤ t) : bareVtx P w i ≠ bareVtx P w j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (bareRun_wordPref P w hw hj)
  have hnext := hbs
  rw [wordPref_succ w k hj, P.bareRun_ext] at hnext
  obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.1 hnext
  obtain ⟨u, hu, huS, hnv, rfl⟩ := P.bdc_step hstep
  have hcur : u = bareVtx P w (k + 1) := by
    unfold bareVtx
    rw [dif_pos hj, hbs]
  have hv := bareVtx_mem_visited P w hw (show i ≤ k by omega) (show k ≤ t by omega) hbs0
  intro heq
  apply hnv
  rw [hcur, ← heq]
  exact hv

private lemma bareVtx_inj {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    (i j : ℕ) (hi : i ≤ t) (hj : j ≤ t) (heq : bareVtx P w i = bareVtx P w j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq' | hgt
  · exact absurd heq (bareVtx_ne_of_lt P w hw hlt hj)
  · exact heq'
  · exact absurd heq.symm (bareVtx_ne_of_lt P w hw hgt hi)

private lemma bareClose_one_of_slot {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) {bs : BareState V}
    (hb : P.bareRun w = some bs) {s : Fin d}
    (hbad : match P.slots bs.cur bs.pred s with
      | none => True
      | some u => u ∉ P.S ∨ u ∈ bs.visited) : P.bareClose 1 w := by
  intro hall
  let ℓ : Letter d := ((1 : Equiv.Perm (Fin d)), s)
  have h1 := (hall ℓ).1
  have hr : P.bareRun (ext w ℓ) = none := by
    rw [P.bareRun_ext, hb, Option.bind_some]
    unfold DirectedProblem.bareStep
    cases hs : P.slots bs.cur bs.pred s with
    | none => simp [ℓ, hs]
    | some u =>
      rw [hs] at hbad
      have hcond : ¬ (u ∈ P.S ∧ u ∉ bs.visited) := by tauto
      simp [ℓ, hs, hcond]
  have hlive : (P.bareRun (ext w ℓ)).isSome = true := h1
  rw [hr] at hlive
  simp at hlive

private lemma bareClose_two_of_slots {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) {bs : BareState V}
    (hb : P.bareRun w = some bs) {s₁ s₂ : Fin d} {r u : V}
    (hs₁ : P.slots bs.cur bs.pred s₁ = some r) (hrS : r ∈ P.S) (hrV : r ∉ bs.visited)
    (hs₂ : P.slots r (some bs.cur) s₂ = some u) (huV : u ∈ bs.visited) :
    P.bareClose 2 w := by
  intro hall
  let ℓ₁ : Letter d := ((1 : Equiv.Perm (Fin d)), s₁)
  let ℓ₂ : Letter d := ((1 : Equiv.Perm (Fin d)), s₂)
  have h1 := ((hall ℓ₁).2 ℓ₂).1
  have hr1 : P.bareRun (ext w ℓ₁) = some ⟨insert r bs.visited, r, some bs.cur⟩ := by
    rw [P.bareRun_ext, hb, Option.bind_some]
    simp [DirectedProblem.bareStep, ℓ₁, hs₁, hrS, hrV]
  have hr2 : P.bareRun (ext (ext w ℓ₁) ℓ₂) = none := by
    rw [P.bareRun_ext, hr1, Option.bind_some]
    simp [DirectedProblem.bareStep, ℓ₂, hs₂, huV]
  have hlive : (P.bareRun (ext (ext w ℓ₁) ℓ₂)).isSome = true := h1
  rw [hr2] at hlive
  simp at hlive

private lemma bareClose_two_of_one {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (h : P.bareClose 1 w) : P.bareClose 2 w := by
  intro hall
  apply h
  exact DirectedProblem.allLive_mono P.bareLiveP 1 1 t w hall

private lemma bareClose_of_edge {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    {i s : ℕ} (hgap : i + 2 ≤ s) (hs : s ≤ t)
    (hadj : P.GS.Adj (bareVtx P w i) (bareVtx P w s)) :
    P.bareClose 2 (wordPref w s hs) := by
  obtain ⟨bs, hbs, hcur, hpred⟩ := bareState_wordPref P w hw hs
  have hi : i ≤ t := by omega
  have hvS := bareVtx_mem_S P w hw hi
  have hv := bareVtx_mem_visited P w hw (show i ≤ s by omega) hs hbs
  have hinj := bareVtx_inj P w hw
  have hpne : bs.pred ≠ some (bareVtx P w i) := by
    rw [hpred, if_neg (show s ≠ 0 by omega)]
    intro heq
    have heq' := Option.some.inj heq
    have := hinj (s - 1) i (by omega) hi heq'
    omega
  obtain ⟨-, -, -, -, hroot, hpadj⟩ := SCGreen.bare_path_mass_spec P _ bs hbs
  obtain ⟨q, hq⟩ := P.slot_cover bs.cur bs.pred (bareVtx P w i) hvS
    (by rw [hcur]; exact hadj.1.symm) hpne hroot (fun x hx => (hpadj x hx).1)
  apply bareClose_two_of_one P
  exact bareClose_one_of_slot P _ hbs (by rw [hq]; exact Or.inr hv)

private lemma bareClose_of_common {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    {i j : ℕ} (hij : i < j) (hj : j ≤ t) (x : V)
    (hxi : P.GS.Adj (bareVtx P w i) x) (hxj : P.GS.Adj (bareVtx P w j) x)
    (hxprev : x ≠ bareVtx P w (j - 1)) :
    P.bareClose 2 (wordPref w j hj) := by
  obtain ⟨bs, hbs, hcur, hpred⟩ := bareState_wordPref P w hw hj
  have hi : i ≤ t := by omega
  have hvS := bareVtx_mem_S P w hw hi
  have hv := bareVtx_mem_visited P w hw hij.le hj hbs
  have hxS : x ∈ P.S := hxj.2.2
  have hpne : bs.pred ≠ some x := by
    rw [hpred, if_neg (show j ≠ 0 by omega)]
    intro heq
    exact hxprev (Option.some.inj heq).symm
  obtain ⟨-, -, -, -, hroot, hpadj⟩ := SCGreen.bare_path_mass_spec P _ bs hbs
  obtain ⟨q₁, hq₁⟩ := P.slot_cover bs.cur bs.pred x hxS
    (by rw [hcur]; exact hxj.1) hpne hroot (fun y hy => (hpadj y hy).1)
  by_cases hxV : x ∈ bs.visited
  · apply bareClose_two_of_one P
    exact bareClose_one_of_slot P _ hbs (by rw [hq₁]; exact Or.inr hxV)
  · have hinj := bareVtx_inj P w hw
    have hpne₂ : some bs.cur ≠ some (bareVtx P w i) := by
      intro heq
      have heq' : bareVtx P w j = bareVtx P w i := hcur.symm.trans (Option.some.inj heq)
      have := hinj j i hj hi heq'
      omega
    obtain ⟨q₂, hq₂⟩ := P.slot_cover x (some bs.cur) (bareVtx P w i) hvS hxi.1.symm hpne₂
      (by simp) (fun y hy => by
        have hy' : bs.cur = y := Option.some.inj hy
        subst y
        rw [hcur]
        exact hxj.1.symm)
    exact bareClose_two_of_slots P _ hbs hq₁ hxS hxV hq₂ hv

/-- Proof of node `pi_count_robs` (`proof/interpolation.md:91`). -/
theorem pi_count_robs_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (hd : 1 ≤ d) (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    (missBare P w).card ≤ Robs P w ∧ (laterEndsBare P w).card ≤ 2 * Robs P w := by
  classical
  let bad : Finset ℕ := (range (t + 1)).filter fun s =>
    ∃ h : s ≤ t, P.bareClose 2 (wordPref w s h)
  have hR : Robs P w = bad.card := by
    unfold Robs bad
    rw [Finset.card_filter, ← Finset.sum_attach (range (t + 1))
      (fun s => if ∃ h : s ≤ t, P.bareClose 2 (wordPref w s h) then 1 else 0)]
    refine sum_congr rfl fun s _ => ?_
    simp [Nat.lt_succ_iff.mp (mem_range.mp s.2)]
  have mem_bad : ∀ {s : ℕ} (hs : s ≤ t), P.bareClose 2 (wordPref w s hs) → s ∈ bad := by
    intro s hs hc
    exact mem_filter.2 ⟨mem_range.2 (by omega), ⟨hs, hc⟩⟩
  have hmiss : missBare P w ⊆ bad := by
    intro i hi
    simp only [missBare, mem_filter, mem_Icc] at hi
    obtain ⟨⟨hi1, hit⟩, q, hq⟩ := hi
    have hi_le : i ≤ t := by omega
    apply mem_bad hi_le
    obtain ⟨bs, hbs, hcur, hpred⟩ := bareState_wordPref P w hw hi_le
    apply bareClose_two_of_one P
    apply bareClose_one_of_slot P _ hbs (s := q)
    rw [hcur, hpred, if_neg (show i ≠ 0 by omega)]
    cases hs : P.slots (bareVtx P w i) (some (bareVtx P w (i - 1))) q with
    | none => trivial
    | some u =>
      rw [hs] at hq
      exact Or.inl hq
  have hlater : laterEndsBare P w ⊆ bad ∪ bad.image (· + 1) := by
    intro j hj
    simp only [laterEndsBare, mem_filter, mem_range] at hj
    obtain ⟨hjt, i, hi, hident⟩ := hj
    have hj_le : j ≤ t := by omega
    have hij : i < j := hi
    obtain ⟨hne, hedge | ⟨x, hxi, hxj, hxnat⟩⟩ := hident
    · have hgap : i + 2 ≤ j := by omega
      exact mem_union_left _ (mem_bad hj_le (bareClose_of_edge P w hw hgap hj_le hedge.2))
    · by_cases hxprev : x = bareVtx P w (j - 1)
      · have hgapj : i + 2 ≤ j := by
          by_contra h
          have hjeq : j = i + 1 := by omega
          have hxi' := hxi
          have hxeq : x = bareVtx P w i := by rw [hxprev, hjeq]; simp
          rw [hxeq] at hxi'
          exact P.GS.loopless.irrefl _ hxi'
        have hgap : i + 2 ≤ j - 1 := by
          by_contra h
          have hjeq : j = i + 2 := by omega
          apply hxnat
          left
          refine ⟨hjeq, ?_⟩
          rw [hxprev]
          congr 1
          omega
        have hjm : j - 1 ≤ t := by omega
        have hadj : P.GS.Adj (bareVtx P w i) (bareVtx P w (j - 1)) := by rwa [← hxprev]
        apply mem_union_right
        rw [mem_image]
        exact ⟨j - 1, mem_bad hjm (bareClose_of_edge P w hw hgap hjm hadj), by omega⟩
      · exact mem_union_left _
          (mem_bad hj_le (bareClose_of_common P w hw hij hj_le x hxi hxj hxprev))
  rw [hR]
  refine ⟨card_le_card hmiss, ?_⟩
  calc
    (laterEndsBare P w).card ≤ (bad ∪ bad.image (· + 1)).card := card_le_card hlater
    _ ≤ bad.card + (bad.image (· + 1)).card := card_union_le _ _
    _ ≤ bad.card + bad.card := Nat.add_le_add_left card_image_le _
    _ = 2 * bad.card := by ring

end CritFPTAS.SCB25
