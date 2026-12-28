import CritFPTAS.ScaleL2Route

/-!
# Lemma 2 (round 6, prover round 2): proof of L2-H

`l2_hlow_proof` (= `l2_hlow` in `ScaleL2Geo`): at a far launch, `H ≥ (1 - qr)` times the average
over letters of the clean values (`cleanL` for later targets, `cleanE` for earlier ones).

* `route_endpoint_labAbs`: on the inward route, at the endpoint of level `e ∈ {1, 2}` (the root
  `z` of the tree, resp. the depth-one vertex), whose parent is the obstruction erased at the
  launch, the labelled absorption is exactly `1 - qr` (`l2_endpoint_labAbs`);
* `hlow_entry`: at the first entry into the marked trees, `(1 - qr)` times the clean entry value is
  at most `absProb` (only the tree of the entry contributes; along its inward route the endpoint
  absorption is `1 - qr`);
* `hlow_pre`: the same through the walk up to the first entry.
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem preW_zero (g : Factor d) (Mk : Set V) :
    ∀ (k t' : ℕ) (w' : Word d t'), P.preW g Mk (fun _ _ _ => 0) k t' w' = 0
  | 0, _, _ => rfl
  | k + 1, t', w' => by
    classical
    cases hr : P.run w' with
    | none => simp [preW, hr]
    | some st' =>
      rw [P.preW_succ_of_run hr]
      split_ifs
      · rfl
      · simp only [preW_zero g Mk k, mul_zero]; unfold avgL; simp

theorem take_succ_eq {qf : List (Fin d)} {e : ℕ} (he : e < qf.length) :
    qf.take (e + 1) = qf.take e ++ [qf[e]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem he]; rfl

/-- **Endpoint absorption on the route.** -/
theorem route_endpoint_labAbs (hd : 2 ≤ d) (R M : ℕ) (hR : 1 ≤ R) {st : WalkState V} {n : ℕ}
    (hb : P.Ball st n) {qf : List (Fin d)} {B e t : ℕ} (he : 1 ≤ e) (heq : e + 1 ≤ qf.length)
    (hMB : e + 1 + M ≤ B) (hn : e + M + 2 ≤ n) {t' : ℕ} {w' : Word d t'} {st' : WalkState V}
    (hR' : P.RouteInv st qf 2 B (e - 1) t e w' st') :
    P.labAbs hd R M (fun s => s = t) t' w' = 1 - qd d * l2r d := by
  have hlen : (qf.take e).length = e := by simp; omega
  have hq : qf.take e ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
  have hsucc := take_succ_eq (qf := qf) (e := e) (by omega)
  obtain ⟨y, hy, hyX⟩ := hR'.pred (by omega)
  rw [hsucc] at hyX
  obtain ⟨par, -, hpar⟩ := hb.pres (qf.take (e - 1)) (by simp; omega)
  have hdl : (qf.take e).dropLast = qf.take (e - 1) := by
    have := l2_dropLast_take qf (e - 1) (by omega)
    rwa [show e - 1 + 1 = e by omega] at this
  obtain ⟨hparR, hera⟩ := hR'.obs par hpar
  refine P.l2_endpoint_labAbs hd R M hR hb hq (K := M) le_rfl (by rw [hlen]; omega) hR'.run hR'.cur
    hy hyX (by rw [hdl]; exact hpar) hparR hera ?_
  intro i hi p' hp' x hx
  refine hR'.pres _ (by simp; omega) (by simp; omega) ?_ ?_ x hx
  · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    cases qf with
    | nil => simp at heq
    | cons c qf' => simp
  · rw [hsucc]
    intro hpre
    rw [List.prefix_append_right_inj] at hpre
    exact hi (List.cons_prefix_cons.1 hpre).1.symm

/-- The clean entry value of `l2_hlow` at the launch letter `ℓ` (roots `zb`). -/
noncomputable def hlowE (hd : 2 ≤ d) (R M B : ℕ) (st : WalkState V) (zb : Fin d → V)
    (ℓ : Letter d) : Fn d := fun t' w' =>
  ∑ b : Fin d, if b = ℓ.1 ℓ.2 then 0 else if ℓ.2 < ℓ.1.symm b then
    P.atW ((P.toTree hd).lFac R M) {zb b} (fun _ _ => 1) B t' w'
  else P.atW ((P.toTree hd).lFac R M) {x | ∃ i : Fin d, P.Xat st [b, i] x} (fun _ _ => 1) (B - 1) t' w'

/-- **At the first entry.** -/
theorem hlow_entry (hd : 2 ≤ d) (R M B : ℕ) (hR : 1 ≤ R) (hMB : M + 3 ≤ B) {st : WalkState V}
    {n : ℕ} (hb : P.Ball st n) (hBn : 2 * B + 4 ≤ n) {t : ℕ} (ℓ : Letter d) (zb : Fin d → V)
    (hzb : ∀ b, P.Xat st [b] (zb b)) (st₁ : WalkState V)
    (hzE : ∀ b, ℓ.1.symm b < ℓ.2 → zb b ∉ st₁.R)
    {t' : ℕ} {w' : Word d t'} {st' st'' : WalkState V} (hP : P.Pre st (ℓ.1 ℓ.2) B t w' st')
    (hA : P.PresAll st (ℓ.1 ℓ.2) B st'.R) (hsub : st'.R ⊆ st₁.R) {ℓ' : Letter d}
    (hstep : P.step st' ℓ' = some st'') (hin : st''.cur ∈ P.inner st (ℓ.1 ℓ.2) B)
    (j : ℕ) (hj : P.S.card ≤ t' + 1 + j) :
    (1 - qd d * l2r d) * P.hlowE hd R M B st zb ℓ (t' + 1) (ext w' ℓ') ≤
      P.absProb hd R M (fun s => s = t) j (t' + 1) (ext w' ℓ') := by
  classical
  set a := ℓ.1 ℓ.2 with ha
  set c := 1 - qd d * l2r d with hc
  have I := P.run_inv w' st' hP.run
  have hrun'' : P.run (ext w' ℓ') = some st'' := by rw [P.run_ext, hP.run]; exact hstep
  have hcv : st'.cur ≠ st.cur := fun h => hP.vout (h ▸ I.cur_mem)
  obtain ⟨u, hu, -, hst''⟩ := P.step_eq_some hstep
  have hcur'' : st''.cur = u := by rw [hst'']
  have hfar : ∀ b, b ≠ a → P.Far st b B st''.cur := fun b hba => by
    rw [hcur'']
    exact P.l2_far_entry hb hba (by omega) hP.out (I.sub I.cur_mem) hcv (P.slot_adj _ _ _ _ hu).1
  obtain ⟨b₀, hb₀a, p₀, hp₀, hX⟩ := hin
  have hp₀B : p₀.length = B := by
    by_contra hne
    exact hfar b₀ hb₀a p₀.length (by omega) ⟨p₀, rfl, hX⟩
  have hA'' := P.l2_presAll_step hb (by omega) (by omega) hP hA ℓ' hstep
  have hv'' : st.cur ∉ st''.R := fun h => hP.vout ((P.en_step_sub hstep).1 h)
  have hsub'' : st''.R ⊆ st₁.R := (P.en_step_sub hstep).1.trans hsub
  have heraV : P.eraseTime (ext w' ℓ') st.cur = some t := by
    rw [P.en_eraseTime_out w' ℓ' st' hP.run _ hP.vout]
    rcases hP.lab st.cur (Or.inl rfl) with h | h
    · exact absurd h hP.vout
    · exact h.2
  -- the other trees do not contribute
  have hzero : ∀ b, b ≠ b₀ → (if b = a then (0 : ℝ) else if ℓ.2 < ℓ.1.symm b then
      P.atW ((P.toTree hd).lFac R M) {zb b} (fun _ _ => 1) B (t' + 1) (ext w' ℓ')
    else P.atW ((P.toTree hd).lFac R M) {x | ∃ i : Fin d, P.Xat st [b, i] x} (fun _ _ => 1) (B - 1)
      (t' + 1) (ext w' ℓ')) = 0 := by
    intro b hbb
    have hF := P.far_other hb hbb hX (by omega)
    rw [hp₀B] at hF
    split_ifs
    · rfl
    · exact P.atW_far_zero (P.lFac_nonneg hd R M) hb (h := 0)
        (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact ⟨[], rfl, hzb b⟩) _ B (by omega)
        _ _ _ hrun'' hv'' hF
    · exact P.atW_far_zero (P.lFac_nonneg hd R M) hb (h := 1)
        (fun y hy => by obtain ⟨i, hi⟩ := hy; exact ⟨[i], rfl, hi⟩) _ (B - 1) (by omega)
        _ _ _ hrun'' hv'' (by rw [show B - 1 + 1 + 1 = B + 1 by omega]; exact hF)
  unfold hlowE
  rw [Finset.sum_eq_single b₀ (fun b _ hbb => hzero b hbb) (fun h => absurd (Finset.mem_univ _) h),
    if_neg hb₀a]
  -- the route of the entry
  have hqf : (b₀ :: p₀).length = B + 1 := by simp [hp₀B]
  have hroute : ∀ h, (∀ x, P.Xat st ((b₀ :: p₀).take h) x →
      x ∉ st''.R ∧ P.eraseTime (ext w' ℓ') x = some t) →
      P.RouteInv st (b₀ :: p₀) 2 B h t (B + 1) (ext w' ℓ') st'' := by
    intro h hobs
    refine ⟨hrun'', by rw [List.take_of_length_le (by omega)]; exact hX, fun h' => by omega,
      ?_, hv'', hobs⟩
    intro q' hlo hhi hhd _ x hx
    cases q' with
    | nil => simp at hlo
    | cons c' p =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      rw [hhd] at hx
      exact hA'' b₀ hb₀a p (by simp at hlo; omega) (by simp at hhi; omega) x hx
  have hfuel : P.S.card ≤ (t' + 1) + j := by omega
  by_cases hlt : ℓ.2 < ℓ.1.symm b₀
  · rw [if_pos hlt]
    have hR' := hroute 0 (fun x hx => by
      rw [List.take_zero, P.en_Xat_nil] at hx; subst hx; exact ⟨hv'', heraV⟩)
    rw [← P.atW_smul]
    refine le_trans ?_ (P.absProb_ge_atW hd R M _ {zb b₀} B j _ _ hfuel)
    refine P.atW_route_le (P.lFac_nonneg hd R M) hb (b := b₀) (qf := b₀ :: p₀) (lo := 2) (Lmax := B)
      (h := 0) (t := t) rfl (by omega) (by omega) (e := 1) le_rfl (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact ⟨[], rfl, hzb b₀⟩)
      (fun x hx => by
        rw [show (b₀ :: p₀).take 1 = [b₀] from rfl] at hx
        exact Set.mem_singleton_iff.2 (P.en_Xat_unique st hx (hzb b₀))) _ _ ?_ B
      (by omega) _ _ _ (by rw [show 1 + B = B + 1 by omega]; exact hR')
    intro t₂ w₂ st₂ hR₂
    rw [P.route_endpoint_labAbs hd R M hR hb le_rfl (by omega) (by omega) (by omega) hR₂, mul_one]
  · rw [if_neg hlt]
    have hlt' : ℓ.1.symm b₀ < ℓ.2 := by
      rcases lt_or_gt_of_ne (fun h : ℓ.1.symm b₀ = ℓ.2 => hb₀a (by
          rw [ha, ← h, Equiv.apply_symm_apply])) with h | h
      · exact h
      · exact absurd h hlt
    have hzR : zb b₀ ∉ st'.R := fun h => hzE b₀ hlt' (hsub h)
    have hR' := hroute 1 (fun x hx => by
      rw [show (b₀ :: p₀).take 1 = [b₀] from rfl] at hx
      have hx' := P.en_Xat_unique st hx (hzb b₀)
      subst hx'
      refine ⟨fun h => hzR ((P.en_step_sub hstep).1 h), ?_⟩
      rw [P.en_eraseTime_out w' ℓ' st' hP.run _ hzR]
      rcases hP.lab (zb b₀) (Or.inr ⟨b₀, hb₀a, [], by simp, hzb b₀⟩) with h | h
      · exact absurd h hzR
      · exact h.2)
    obtain ⟨i₁, p₁, rfl⟩ : ∃ i₁ p₁, p₀ = i₁ :: p₁ := by
      cases p₀ with
      | nil => simp at hp₀B; omega
      | cons i₁ p₁ => exact ⟨i₁, p₁, rfl⟩
    rw [← P.atW_smul]
    refine le_trans ?_ (P.absProb_ge_atW hd R M _ {x | ∃ i : Fin d, P.Xat st [b₀, i] x} (B - 1) j
      _ _ hfuel)
    refine P.atW_route_le (P.lFac_nonneg hd R M) hb (b := b₀) (qf := b₀ :: i₁ :: p₁) (lo := 2)
      (Lmax := B) (h := 1) (t := t) rfl
      (by simp at hp₀B ⊢; omega) (by omega) (e := 2) (by omega) (fun y hy => by obtain ⟨i, hi⟩ := hy; exact ⟨[i], rfl, hi⟩)
      (fun x hx => by
        rw [show (b₀ :: i₁ :: p₁).take 2 = [b₀, i₁] from rfl] at hx
        exact ⟨i₁, hx⟩) _ _ ?_ (B - 1)
      (by simp at hp₀B ⊢; omega) _ _ _ (by rw [show 2 + (B - 1) = B + 1 by omega]; exact hR')
    intro t₂ w₂ st₂ hR₂
    rw [P.route_endpoint_labAbs hd R M hR hb (e := 2) (by omega) (by simp at hp₀B ⊢; omega)
      (by omega) (by omega) hR₂, mul_one]

/-- **Before the first entry.** -/
theorem hlow_pre (hd : 2 ≤ d) (R M B : ℕ) (hR : 1 ≤ R) (hMB : M + 3 ≤ B) {st : WalkState V}
    {n : ℕ} (hb : P.Ball st n) (hBn : 2 * B + 4 ≤ n) {t : ℕ} (ℓ : Letter d) (zb : Fin d → V)
    (hzb : ∀ b, P.Xat st [b] (zb b)) (st₁ : WalkState V)
    (hzE : ∀ b, ℓ.1.symm b < ℓ.2 → zb b ∉ st₁.R) :
    ∀ (k t' : ℕ) (w' : Word d t') (st' : WalkState V), P.Pre st (ℓ.1 ℓ.2) B t w' st' →
      P.PresAll st (ℓ.1 ℓ.2) B st'.R → st'.R ⊆ st₁.R → P.S.card ≤ t' + k →
        P.preW ((P.toTree hd).lFac R M) (P.inner st (ℓ.1 ℓ.2) B)
          (fun _ t'' w'' => (1 - qd d * l2r d) * P.hlowE hd R M B st zb ℓ t'' w'') k t' w' ≤
        P.absProb hd R M (fun s => s = t) k t' w' := by
  classical
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; simp [preW, absProb]
  | succ k ih =>
    intro t' w' st' hP hA hsub hk
    have hw : P.live w' := (P.en_live_iff w').2 ⟨st', hP.run⟩
    rw [P.preW_succ_of_run hP.run, if_neg hP.out, P.absProb_live_succ hd R M _ hw]
    have h1 : avgL (fun ℓ' => (P.toTree hd).lFac R M t' w' ℓ' *
        P.preW ((P.toTree hd).lFac R M) (P.inner st (ℓ.1 ℓ.2) B)
          (fun _ t'' w'' => (1 - qd d * l2r d) * P.hlowE hd R M B st zb ℓ t'' w'') k (t' + 1)
          (ext w' ℓ')) ≤
        avgL (fun ℓ' => (P.toTree hd).lW R M w' ℓ' *
          P.absProb hd R M (fun s => s = t) k (t' + 1) (ext w' ℓ')) := by
      refine am_avgL_mono fun ℓ' => mul_le_mul_of_nonneg_left ?_ (P.ab_lW_nonneg hd R M w' ℓ')
      by_cases hl : P.live (ext w' ℓ')
      · obtain ⟨st'', hst''⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st' ℓ' = some st'' := by
          rw [P.run_ext, hP.run] at hst''; exact hst''
        by_cases hin : st''.cur ∈ P.inner st (ℓ.1 ℓ.2) B
        · cases k with
          | zero => simp only [preW]; exact P.ab_absProb_nonneg hd R M _ _ _ _
          | succ k =>
            rw [P.preW_succ_of_run hst'', if_pos hin]
            exact P.hlow_entry hd R M B hR hMB hb hBn ℓ zb hzb st₁ hzE hP hA hsub hstep hin
              (k + 1) (by omega)
        · exact ih (t' + 1) (ext w' ℓ') st''
            (P.en_pre_step hb _ (by omega) (by omega) hP ℓ' hstep hin)
            (P.l2_presAll_step hb (by omega) (by omega) hP hA ℓ' hstep)
            ((P.en_step_sub hstep).1.trans hsub) (by omega)
      · rw [P.preW_dead _ _ _ k _ hl, P.ab_absProb_dead hd R M _ k _ _ hl]
    linarith [P.labAbs_nonneg hd R M (fun s => s = t) w' hw]

/-- **L2-H, proof.** -/
theorem l2_hlow_proof (hd : 2 ≤ d) (R M B Nf : ℕ) (hR : 1 ≤ R) (hB : 2 * (R + M + 1) + 4 ≤ B)
    (hN : 2 * B + 4 ≤ Nf / 3) {V : Type} [DecidableEq V] (P : DirectedProblem V d) {t : ℕ}
    (w : Word d t) (st : WalkState V) (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) :
    (1 - qd d * l2r d) * avgL (fun ℓ : Letter d => ∑ b : Fin d,
      (if b = ℓ.1 ℓ.2 then 0 else if ℓ.2 < ℓ.1.symm b then P.cleanL hd R M B (fun _ _ => 1) w ℓ b
        else P.cleanE hd R M B (fun _ _ => 1) w ℓ b)) ≤ P.HPot hd R M t w := by
  classical
  have hball := P.en_ball hd Nf w st hst hfar
  have hroot : ∀ b : Fin d, ∃ z, P.Xat st [b] z := fun b => by
    obtain ⟨z, -, hz⟩ := hball.pres [b] (by simp; omega); exact ⟨z, hz⟩
  choose zb hzb using hroot
  have hsl : ∀ b, P.slots st.cur st.pred b = some (zb b) := fun b => P.l2_root_slot (hzb b)
  have hw : P.live w := (P.en_live_iff w).2 ⟨st, hst⟩
  have I := P.run_inv w st hst
  obtain ⟨j, hj⟩ : ∃ j, P.S.card = j + 1 := ⟨P.S.card - 1, by
    have := Finset.card_pos.2 ⟨_, I.cur_mem⟩; have := I.card; omega⟩
  have hfR : (P.toTree hd).FullR R w := P.loc_fullR_mono hd R Nf (by omega) w hfar
  have hl1 : ∀ ℓ, (P.toTree hd).lW R M w ℓ = 1 := fun ℓ => by
    unfold DeletionTree.lW; rw [if_pos hfR]
  unfold HPot
  rw [hj, P.absProb_live_succ hd R M _ hw]
  simp only [hl1, one_mul]
  rw [← am_avgL_smul]
  refine le_trans ?_ (le_add_of_nonneg_left (P.labAbs_nonneg hd R M _ w hw))
  refine am_avgL_mono fun ℓ => ?_
  have hterm : ∀ b, (if b = ℓ.1 ℓ.2 then 0 else if ℓ.2 < ℓ.1.symm b then
      P.cleanL hd R M B (fun _ _ => 1) w ℓ b else P.cleanE hd R M B (fun _ _ => 1) w ℓ b) =
      P.preW ((P.toTree hd).lFac R M) (P.inner st (ℓ.1 ℓ.2) B)
        (fun _ t' w' => if b = ℓ.1 ℓ.2 then 0 else if ℓ.2 < ℓ.1.symm b then
          P.atW ((P.toTree hd).lFac R M) {zb b} (fun _ _ => 1) B t' w'
        else P.atW ((P.toTree hd).lFac R M) {x | ∃ i : Fin d, P.Xat st [b, i] x} (fun _ _ => 1)
          (B - 1) t' w') P.S.card (t + 1) (ext w ℓ) := by
    intro b
    by_cases hba : b = ℓ.1 ℓ.2
    · simp only [if_pos hba]; exact (P.preW_zero _ _ _ _ _).symm
    · simp only [if_neg hba]
      by_cases hlt : ℓ.2 < ℓ.1.symm b
      · simp only [if_pos hlt]; unfold cleanL; rw [hst]; simp only [hsl b]
      · simp only [if_neg hlt]; unfold cleanE; rw [hst]
  simp only [hterm]
  rw [← P.preW_sum, ← P.preW_smul]
  have hfu := P.preW_fuel ((P.toTree hd).lFac R M) (P.inner st (ℓ.1 ℓ.2) B)
    (fun t' w' => (1 - qd d * l2r d) * ∑ b : Fin d, (if b = ℓ.1 ℓ.2 then 0 else
      if ℓ.2 < ℓ.1.symm b then P.atW ((P.toTree hd).lFac R M) {zb b} (fun _ _ => 1) B t' w'
      else P.atW ((P.toTree hd).lFac R M) {x | ∃ i : Fin d, P.Xat st [b, i] x} (fun _ _ => 1)
        (B - 1) t' w')) j (t + 1) (ext w ℓ) (by omega)
  rw [← hj] at hfu
  rw [hfu]
  by_cases hl' : P.live (ext w ℓ)
  · obtain ⟨st₁, hst₁⟩ := (P.en_live_iff _).1 hl'
    have hstep : P.step st ℓ = some st₁ := by rw [P.run_ext, hst] at hst₁; exact hst₁
    have hzE : ∀ b, ℓ.1.symm b < ℓ.2 → zb b ∉ st₁.R := by
      intro b hb
      obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hstep
      intro hm
      refine (Finset.mem_sdiff.1 hm).2 (P.mem_earlier.2 ⟨ℓ.1.symm b, hb, ?_⟩)
      simp [hsl b]
    exact P.hlow_pre hd R M B hR (by omega) hball (by omega) ℓ zb hzb st₁ hzE j (t + 1) (ext w ℓ)
      st₁ (P.en_pre_launch hball (by omega) w hst ℓ st₁ hstep)
      (P.l2_presAll_launch hball (by omega) w hst ℓ st₁ hstep) subset_rfl (by omega)
  · rw [P.preW_dead _ _ _ _ _ hl', P.ab_absProb_dead hd R M _ _ _ _ hl']

end DirectedProblem

end CritFPTAS
