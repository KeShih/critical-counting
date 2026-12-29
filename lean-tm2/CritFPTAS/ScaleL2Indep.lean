import CritFPTAS.ScaleL2Green

/-!
# Lemma 2 (round 6, prover round 2): L2-INDEP

`l2_indep_proof` (= `l2_indep` in `ScaleL2Geo`): two launch letters selecting the same slot `a`,
with the target slot `b` later in both, give the same clean value. The two continuations are
twins (`ScaleEntry.Twin`: same position, residual sets agreeing off the roots other than `a`), and
the root `z` of `b` is present in both (`TwinZ`). Before the entry the roots are out of sight
(`en_twin_*`); after an entry into the tree of `b` the explorations from the tree stay inside the
tree (they stop at the absent launch vertex), where the two residual sets agree
(`seen_twin_tree`, `twin_tree_lW`); elsewhere the value is zero in both (`atW_far_zero`).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Explorations from a vertex of the tree of `b` see the same in two residual sets that agree on
the tree and both miss the launch vertex. -/
theorem seen_twin_tree {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b : Fin d}
    {R₁ R₂ : Finset V} (hag : ∀ k y, k + 2 ≤ n → P.InTree st b k y → (y ∈ R₁ ↔ y ∈ R₂))
    (hv₁ : st.cur ∉ R₁) (hv₂ : st.cur ∉ R₂) (hR₁ : R₁ ⊆ P.S) (hR₂ : R₂ ⊆ P.S) :
    ∀ (q : List (Fin d)) (k : ℕ) (x : V) (px : Option V), k + q.length + 2 ≤ n →
      P.InTree st b k x → x ∈ P.S → P.seen R₁ x px q = P.seen R₂ x px q
  | [], _, _, _, _, _, _ => rfl
  | i :: rest, k, x, px, hq, hx, hxS => by
    simp only [seen]
    cases hs : P.slots x px i with
    | none => rfl
    | some u =>
      simp only
      simp only [List.length_cons] at hq
      have hadj : P.G.Adj x u := (P.slot_adj _ _ _ _ hs).1
      by_cases h1 : u ∈ R₁
      · have huS : u ∈ P.S := hR₁ h1
        have huv : u ≠ st.cur := fun h => hv₁ (h ▸ h1)
        rcases P.l2_nbr hb (by omega) hx huS huv hadj with ⟨hk1, h⟩ | h
        · rw [if_pos h1, if_pos ((hag _ u (by omega) h).1 h1)]
          exact seen_twin_tree hb hag hv₁ hv₂ hR₁ hR₂ rest (k - 1) u (some x) (by omega) h huS
        · rw [if_pos h1, if_pos ((hag _ u (by omega) h).1 h1)]
          exact seen_twin_tree hb hag hv₁ hv₂ hR₁ hR₂ rest (k + 1) u (some x) (by omega) h huS
      · have h2 : u ∉ R₂ := by
          intro h2
          have huS : u ∈ P.S := hR₂ h2
          have huv : u ≠ st.cur := fun h => hv₂ (h ▸ h2)
          rcases P.l2_nbr hb (by omega) hx huS huv hadj with ⟨_, h⟩ | h
          · exact h1 ((hag _ u (by omega) h).2 h2)
          · exact h1 ((hag _ u (by omega) h).2 h2)
        rw [if_neg h1, if_neg h2]

/-- Rows in the tree of `b` whose residual sets agree on the tree have the same weights. -/
theorem twin_tree_lW (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {b : Fin d}
    {r R M : ℕ} (hRr : R ≤ r) (hMr : M + 1 ≤ r) {t' : ℕ} {w₁ w₂ : Word d t'}
    {st₁ st₂ : WalkState V} (hr₁ : P.run w₁ = some st₁) (hr₂ : P.run w₂ = some st₂)
    (hcur : st₁.cur = st₂.cur) (hpred : st₁.pred = st₂.pred)
    (hag : ∀ k y, k + 2 ≤ n → P.InTree st b k y → (y ∈ st₁.R ↔ y ∈ st₂.R))
    (hv₁ : st.cur ∉ st₁.R) (hv₂ : st.cur ∉ st₂.R) {k : ℕ} (hk : k + r + 2 ≤ n)
    (hx : P.InTree st b k st₁.cur) (ℓ : Letter d) :
    (P.toTree hd).lW R M w₁ ℓ = (P.toTree hd).lW R M w₂ ℓ := by
  have I₁ := P.run_inv w₁ st₁ hr₁
  have I₂ := P.run_inv w₂ st₂ hr₂
  have hseen : ∀ q : List (Fin d), q.length ≤ r →
      P.seen st₁.R st₁.cur st₁.pred q = P.seen st₂.R st₂.cur st₂.pred q := by
    intro q hq
    rw [← hcur, ← hpred]
    exact P.seen_twin_tree hb hag hv₁ hv₂ I₁.sub I₂.sub q k st₁.cur st₁.pred (by omega) hx
      (I₁.sub I₁.cur_mem)
  have hA := P.loc_agree_of_track hd P r st₁ st₂ (fun q hq => by rw [hseen q hq])
    (fun q q' hq hq' => by rw [hseen q hq, hseen q' hq']) r t' t' w₁ w₂ st₁ st₂ [] [] hr₁ hr₂
    (P.loc_track_start st₁) (P.loc_track_start st₂) (by simp) (by simp)
  exact (P.toTree hd).lW_agree (P.toTree hd) hRr hMr w₁ w₂ hA ℓ

/-- Twins in which the root `z` of `b` has the same status. -/
structure TwinZ (st : WalkState V) (a : Fin d) (z : V) {t' : ℕ} (w₁ w₂ : Word d t')
    (st₁ st₂ : WalkState V) : Prop where
  tw : P.Twin st a w₁ w₂ st₁ st₂
  zag : z ∈ st₁.R ↔ z ∈ st₂.R

theorem twinZ_vout₂ {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (hn : 1 ≤ n) {a : Fin d} {z : V}
    {t' : ℕ} {w₁ w₂ : Word d t'} {st₁ st₂ : WalkState V} (h : P.TwinZ st a z w₁ w₂ st₁ st₂) :
    st.cur ∉ st₂.R := fun hm =>
  h.tw.vout ((h.tw.res _ (P.en_cur_not_inner hb a (k := 0) (by omega))).2 hm)

/-- Twins agree on the tree of `b`. -/
theorem twinZ_agree {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {a b : Fin d} {z : V}
    (hz : P.Xat st [b] z) {t' : ℕ} {w₁ w₂ : Word d t'} {st₁ st₂ : WalkState V}
    (h : P.TwinZ st a z w₁ w₂ st₁ st₂) :
    ∀ k y, k + 2 ≤ n → P.InTree st b k y → (y ∈ st₁.R ↔ y ∈ st₂.R) := by
  intro k y hk ⟨p, hp, hX⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [List.length_eq_zero_iff.1 hp] at hX
    rw [P.en_Xat_unique st hX hz]; exact h.zag
  · refine h.tw.res y ?_
    rintro ⟨j, -, p', hp', hX'⟩
    have := hb.inj _ _ (by simp; omega) (by simp; omega) y hX' hX
    have := congrArg List.length this
    simp at this; omega

/-- **Twin step** with agreeing target. -/
theorem twinZ_step {st : WalkState V} {a : Fin d} {z : V} {t' : ℕ} {w₁ w₂ : Word d t'}
    {st₁ st₂ : WalkState V} (h : P.TwinZ st a z w₁ w₂ st₁ st₂) (ℓ : Letter d)
    (htgt : ∀ u, P.slots st₁.cur st₁.pred (ℓ.1 ℓ.2) = some u → (u ∈ st₁.R ↔ u ∈ st₂.R)) :
    (P.live (ext w₁ ℓ) ↔ P.live (ext w₂ ℓ)) ∧ ∀ st₁' st₂', P.run (ext w₁ ℓ) = some st₁' →
      P.run (ext w₂ ℓ) = some st₂' → P.TwinZ st a z (ext w₁ ℓ) (ext w₂ ℓ) st₁' st₂' := by
  have hT := h.tw
  have hr₁ : P.run (ext w₁ ℓ) = P.step st₁ ℓ := by rw [P.run_ext, hT.run₁]; rfl
  have hr₂ : P.run (ext w₂ ℓ) = P.step st₂ ℓ := by rw [P.run_ext, hT.run₂]; rfl
  have hE : P.earlier st₁ ℓ.1 ℓ.2 = P.earlier st₂ ℓ.1 ℓ.2 := by
    unfold earlier; rw [hT.cur, hT.pred]
  have hsl : P.slots st₂.cur st₂.pred (ℓ.1 ℓ.2) = P.slots st₁.cur st₁.pred (ℓ.1 ℓ.2) := by
    rw [hT.cur, hT.pred]
  cases hu : P.slots st₁.cur st₁.pred (ℓ.1 ℓ.2) with
  | none =>
    have h1 : P.step st₁ ℓ = none := by unfold step; rw [hu]
    have h2 : P.step st₂ ℓ = none := by unfold step; rw [hsl, hu]
    refine ⟨?_, fun st₁' st₂' h' _ => ?_⟩
    · unfold live; rw [hr₁, hr₂, h1, h2]
    · rw [hr₁, h1] at h'; cases h'
  | some u =>
    have hiff := htgt u hu
    have h1 : P.step st₁ ℓ = if u ∈ st₁.R then some ⟨(st₁.R.erase st₁.cur) \
        P.earlier st₁ ℓ.1 ℓ.2, u, some st₁.cur⟩ else none := by unfold step; rw [hu]
    have h2 : P.step st₂ ℓ = if u ∈ st₂.R then some ⟨(st₂.R.erase st₁.cur) \
        P.earlier st₁ ℓ.1 ℓ.2, u, some st₁.cur⟩ else none := by
      unfold step; rw [hsl, hu, ← hE, ← hT.cur]
    refine ⟨?_, fun st₁' st₂' hs₁ hs₂ => ?_⟩
    · unfold live; rw [hr₁, hr₂, h1, h2]
      by_cases hR : u ∈ st₁.R
      · rw [if_pos hR, if_pos (hiff.1 hR)]; rfl
      · rw [if_neg hR, if_neg (fun h => hR (hiff.2 h))]
    · have hR : u ∈ st₁.R := by
        by_contra hR; rw [hr₁, h1, if_neg hR] at hs₁; cases hs₁
      have hs₁' := hs₁
      have hs₂' := hs₂
      rw [hr₁, h1, if_pos hR] at hs₁
      rw [hr₂, h2, if_pos (hiff.1 hR)] at hs₂
      cases hs₁; cases hs₂
      have hres' : ∀ x, (x ∈ st₁.R ↔ x ∈ st₂.R) →
          (x ∈ (st₁.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2 ↔
            x ∈ (st₂.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2) := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_erase, hx]
      refine ⟨⟨hs₁', hs₂', rfl, rfl, fun x hx => hres' x (hT.res x hx), fun x hx => ?_, ?_⟩,
        hres' z h.zag⟩
      · rw [P.en_eraseTime_live w₁ ℓ _ _ hT.run₁ hs₁', P.en_eraseTime_live w₂ ℓ _ _ hT.run₂ hs₂',
          hT.era x hx]
        have e : (x ∈ st₁.R ∧ x ∉ (st₁.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2) ↔
            (x ∈ st₂.R ∧ x ∉ (st₂.R.erase st₁.cur) \ P.earlier st₁ ℓ.1 ℓ.2) := by
          rw [hT.res x hx, hres' x (hT.res x hx)]
        simp only [e]
      · intro h'; exact hT.vout (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h').1)

/-- Targets of a row in the tree of `b` have the same status in twins. -/
theorem twinZ_tgt_tree {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {a b : Fin d} {z : V}
    (hz : P.Xat st [b] z) {t' : ℕ} {w₁ w₂ : Word d t'} {st₁ st₂ : WalkState V}
    (h : P.TwinZ st a z w₁ w₂ st₁ st₂) {k : ℕ} (hk : k + 3 ≤ n) (hx : P.InTree st b k st₁.cur)
    (ℓ : Letter d) :
    ∀ u, P.slots st₁.cur st₁.pred (ℓ.1 ℓ.2) = some u → (u ∈ st₁.R ↔ u ∈ st₂.R) := by
  intro u hu
  have I₁ := P.run_inv w₁ st₁ h.tw.run₁
  have I₂ := P.run_inv w₂ st₂ h.tw.run₂
  have hv₂ := P.twinZ_vout₂ hb (by omega) h
  by_cases huS : u ∈ P.S
  · by_cases huv : u = st.cur
    · subst huv; exact ⟨fun h' => absurd h' h.tw.vout, fun h' => absurd h' hv₂⟩
    · rcases P.l2_nbr hb (by omega) hx huS huv (P.slot_adj _ _ _ _ hu).1 with ⟨_, h'⟩ | h'
      · exact P.twinZ_agree hb hz h _ u (by omega) h'
      · exact P.twinZ_agree hb hz h _ u (by omega) h'
  · exact ⟨fun h' => absurd (I₁.sub h') huS, fun h' => absurd (I₂.sub h') huS⟩

/-- After the entry: twins have the same exact-time value at `z`. -/
theorem indep_post (hd : 2 ≤ d) (R M : ℕ) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {a b : Fin d} {z : V} (hz : P.Xat st [b] z) {B : ℕ} (hn : B + (R + M + 1) + 3 ≤ n) :
    ∀ m, m ≤ B → ∀ (t' : ℕ) (w₁ w₂ : Word d t') (st₁ st₂ : WalkState V),
      P.TwinZ st a z w₁ w₂ st₁ st₂ →
        P.atW ((P.toTree hd).lFac R M) {z} (fun _ _ => 1) m t' w₁ =
          P.atW ((P.toTree hd).lFac R M) {z} (fun _ _ => 1) m t' w₂ := by
  classical
  have hzT : ∀ y ∈ ({z} : Set V), P.InTree st b 0 y := fun y hy => by
    rw [Set.mem_singleton_iff.1 hy]; exact ⟨[], rfl, hz⟩
  intro m
  induction m with
  | zero =>
    intro _ t' w₁ w₂ st₁ st₂ h
    simp only [atW, h.tw.run₁, h.tw.run₂, h.tw.cur]
  | succ m ih =>
    intro hm t' w₁ w₂ st₁ st₂ h
    have hv₂ := P.twinZ_vout₂ hb (by omega) h
    by_cases hin : ∃ k, k ≤ m + 1 ∧ P.InTree st b k st₁.cur
    · obtain ⟨k, hk, hx⟩ := hin
      rw [P.atW_succ_of_run h.tw.run₁, P.atW_succ_of_run h.tw.run₂]
      congr 1; funext ℓ
      have hl : (P.toTree hd).lFac R M t' w₁ ℓ = (P.toTree hd).lFac R M t' w₂ ℓ :=
        P.twin_tree_lW hd hb (r := R + M + 1) (by omega) (by omega) h.tw.run₁ h.tw.run₂ h.tw.cur
          h.tw.pred (P.twinZ_agree hb hz h) h.tw.vout hv₂ (k := k) (by omega) hx ℓ
      rw [hl]
      congr 1
      obtain ⟨hiff, hT'⟩ := P.twinZ_step h ℓ (P.twinZ_tgt_tree hb hz h (k := k) (by omega) hx ℓ)
      by_cases h1 : P.live (ext w₁ ℓ)
      · obtain ⟨s₁, hs₁⟩ := (P.en_live_iff _).1 h1
        obtain ⟨s₂, hs₂⟩ := (P.en_live_iff _).1 (hiff.1 h1)
        exact ih (by omega) _ _ _ _ _ (hT' s₁ s₂ hs₁ hs₂)
      · rw [P.atW_dead _ _ _ _ _ h1, P.atW_dead _ _ _ _ _ (fun h' => h1 (hiff.2 h'))]
    · push Not at hin
      have hfar : P.Far st b (m + 1 + 0 + 1) st₁.cur := fun k hk hk' => hin k (by omega) hk'
      have hfar₂ : P.Far st b (m + 1 + 0 + 1) st₂.cur := by rw [← h.tw.cur]; exact hfar
      rw [P.atW_far_zero (P.lFac_nonneg hd R M) hb hzT _ (m + 1) (by omega) _ _ _ h.tw.run₁
          h.tw.vout hfar,
        P.atW_far_zero (P.lFac_nonneg hd R M) hb hzT _ (m + 1) (by omega) _ _ _ h.tw.run₂ hv₂
          hfar₂]

/-- Before the entry: twins have the same clean value. -/
theorem indep_pre (hd : 2 ≤ d) (R M : ℕ) {st : WalkState V} {n : ℕ} (hb : P.Ball st n)
    {a b : Fin d} {z : V} (hz : P.Xat st [b] z) {B : ℕ} (hB1 : 1 ≤ B) (hRB : R ≤ B)
    (hMB : M + 1 ≤ B) (hn : B + (R + M + 1) + 3 ≤ n) :
    ∀ (k t' : ℕ) (w₁ w₂ : Word d t') (st₁ st₂ : WalkState V), P.TwinZ st a z w₁ w₂ st₁ st₂ →
      P.preW ((P.toTree hd).lFac R M) (P.inner st a B)
          (fun _ => P.atW ((P.toTree hd).lFac R M) {z} (fun _ _ => 1) B) k t' w₁ =
        P.preW ((P.toTree hd).lFac R M) (P.inner st a B)
          (fun _ => P.atW ((P.toTree hd).lFac R M) {z} (fun _ _ => 1) B) k t' w₂ := by
  classical
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro t' w₁ w₂ st₁ st₂ h
    rw [P.preW_succ_of_run h.tw.run₁, P.preW_succ_of_run h.tw.run₂, ← h.tw.cur]
    by_cases hin : st₁.cur ∈ P.inner st a B
    · rw [if_pos hin, if_pos hin]
      exact P.indep_post hd R M hb hz hn B le_rfl t' w₁ w₂ st₁ st₂ h
    · rw [if_neg hin, if_neg hin]
      congr 1; funext ℓ
      have I₁ := P.run_inv w₁ st₁ h.tw.run₁
      show (P.toTree hd).lW R M w₁ ℓ * _ = (P.toTree hd).lW R M w₂ ℓ * _
      rw [P.en_twin_lW hd hb a (by omega) hRB hMB h.tw hin ℓ]
      congr 1
      have htgt : ∀ u, P.slots st₁.cur st₁.pred (ℓ.1 ℓ.2) = some u →
          (u ∈ st₁.R ↔ u ∈ st₂.R) := fun u hu =>
        h.tw.res u (P.en_target_not_root hb a hB1 (by omega) (I₁.sub I₁.cur_mem)
          (fun hc => h.tw.vout (hc ▸ I₁.cur_mem)) hin hu)
      obtain ⟨hiff, hT'⟩ := P.twinZ_step h ℓ htgt
      by_cases h1 : P.live (ext w₁ ℓ)
      · obtain ⟨s₁, hs₁⟩ := (P.en_live_iff _).1 h1
        obtain ⟨s₂, hs₂⟩ := (P.en_live_iff _).1 (hiff.1 h1)
        exact ih _ _ _ _ _ (hT' s₁ s₂ hs₁ hs₂)
      · rw [P.preW_dead _ _ _ _ _ h1, P.preW_dead _ _ _ _ _ (fun h' => h1 (hiff.2 h'))]

/-- **L2-INDEP, proof.** -/
theorem l2_indep_proof (hd : 2 ≤ d) (R M B Nf : ℕ) (hR : 1 ≤ R) (hB : 2 * (R + M + 1) + 4 ≤ B)
    (hN : 2 * B + 4 ≤ Nf / 3) {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (st : WalkState V) (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w)
    (ℓ₁ ℓ₂ : Letter d) (b : Fin d) (ha : ℓ₁.1 ℓ₁.2 = ℓ₂.1 ℓ₂.2) (hb : b ≠ ℓ₁.1 ℓ₁.2)
    (h₁ : ℓ₁.2 < ℓ₁.1.symm b) (h₂ : ℓ₂.2 < ℓ₂.1.symm b) :
    P.cleanL hd R M B (fun _ _ => 1) w ℓ₁ b = P.cleanL hd R M B (fun _ _ => 1) w ℓ₂ b := by
  classical
  have hball := P.en_ball hd Nf w st hst hfar
  obtain ⟨z, hzR, hzX⟩ := hball.pres [b] (by simp; omega)
  have hz := P.l2_root_slot hzX
  unfold cleanL
  rw [hst]
  simp only [hz]
  rw [ha]
  have hlive : P.live (ext w ℓ₁) ↔ P.live (ext w ℓ₂) := by
    unfold live; rw [P.run_ext, P.run_ext, hst]
    simp only [Option.bind_some]
    unfold step; rw [ha]
    cases P.slots st.cur st.pred (ℓ₂.1 ℓ₂.2) with
    | none => rfl
    | some u => by_cases hu : u ∈ st.R <;> simp [hu]
  by_cases hl : P.live (ext w ℓ₁)
  · obtain ⟨s₁, hs₁⟩ := (P.en_live_iff _).1 hl
    obtain ⟨s₂, hs₂⟩ := (P.en_live_iff _).1 (hlive.1 hl)
    have hstep₁ : P.step st ℓ₁ = some s₁ := by rw [P.run_ext, hst] at hs₁; exact hs₁
    have hstep₂ : P.step st ℓ₂ = some s₂ := by rw [P.run_ext, hst] at hs₂; exact hs₂
    have hT := P.en_twin_launch w hst ℓ₁ ℓ₂ ha s₁ s₂ hstep₁ hstep₂
    rw [ha] at hT
    have hzin : ∀ (ℓ : Letter d) (s : WalkState V), P.step st ℓ = some s →
        ℓ.2 < ℓ.1.symm b → z ∈ s.R := by
      intro ℓ s hs hlt
      obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, hzR⟩, fun hE => ?_⟩
      · intro hzc
        have := hball.inj [b] [] (by simp; omega) (by simp) z hzX ((P.en_Xat_nil st z).2 hzc)
        simp at this
      · obtain ⟨j, hj, hjz⟩ := P.mem_earlier.1 hE
        have := P.slot_inj _ _ _ _ _ hjz hz
        have hj' : j = ℓ.1.symm b := by rw [← this]; simp
        rw [hj'] at hj; exact absurd hj (not_lt.2 hlt.le)
    have hTZ : P.TwinZ st (ℓ₂.1 ℓ₂.2) z (ext w ℓ₁) (ext w ℓ₂) s₁ s₂ :=
      ⟨hT, ⟨fun _ => hzin ℓ₂ s₂ hstep₂ h₂, fun _ => hzin ℓ₁ s₁ hstep₁ h₁⟩⟩
    exact P.indep_pre hd R M hball hzX (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ hTZ
  · rw [P.preW_dead _ _ _ _ _ hl, P.preW_dead _ _ _ _ _ (fun h => hl (hlive.2 h))]

end DirectedProblem

end CritFPTAS
