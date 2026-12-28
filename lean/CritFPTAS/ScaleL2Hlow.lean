import CritFPTAS.ScaleL2Endpt

/-!
# Lemma 2 (round 6): lower bounds for the new absorption `H` (toward L2-H)

* `labAbs`: the labelled absorption mass of a row (`absorb` if `LabelledBy`, else `0`);
* `absProb_ge_atW`, `absProb_ge_atW2`: `absProb` dominates the exact-time values with terminal
  `labAbs` (one target set, resp. two target sets at consecutive offsets), with saturating fuel;
* `absProb_ge_preW`: the same through the walk up to the first entry;
* `preW_fuel`: fuel past `|S|` changes nothing for `preW` with a fuel-independent entry value.
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

open Classical in
/-- The labelled absorption mass of a row. -/
noncomputable def labAbs (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) : Fn d := fun t w =>
  if P.LabelledBy w sel then P.absorb hd R M t w else 0

theorem absProb_live_succ (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) {j t : ℕ} {w : Word d t}
    (hw : P.live w) : P.absProb hd R M sel (j + 1) t w =
      P.labAbs hd R M sel t w + avgL (fun ℓ => (P.toTree hd).lW R M w ℓ *
        P.absProb hd R M sel j (t + 1) (ext w ℓ)) := by
  rw [P.ab_absProb_succ, if_pos hw]; rfl

theorem labAbs_nonneg (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) {t : ℕ} (w : Word d t)
    (hw : P.live w) : 0 ≤ P.labAbs hd R M sel t w := by
  classical
  unfold labAbs; split_ifs
  · exact (P.ab_absorb_mem hd R M w hw).1
  · exact le_rfl

theorem l2_avg_lw_absProb_nonneg (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) (j t : ℕ) (w : Word d t) :
    0 ≤ avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M sel j (t + 1) (ext w ℓ)) :=
  am_avgL_nonneg fun ℓ => mul_nonneg (P.ab_lW_nonneg hd R M w ℓ) (P.ab_absProb_nonneg hd R M sel _ _ _)

theorem l2_live_fuel {j t' : ℕ} {w' : Word d t'} (hw : P.live w') (h : P.S.card ≤ t' + j) :
    ∃ j', j = j' + 1 := by
  rcases j with _ | j'
  · exact absurd hw (P.en_not_live_of_le w' (by omega))
  · exact ⟨j', rfl⟩

open Classical in
theorem atW_succ_of_run {g : Factor d} {T : Set V} {F : Fn d} {m t' : ℕ} {w' : Word d t'}
    {st' : WalkState V} (hr : P.run w' = some st') :
    P.atW g T F (m + 1) t' w' = avgL (fun ℓ => g t' w' ℓ * P.atW g T F m (t' + 1) (ext w' ℓ)) := by
  rw [atW.eq_2, hr]

open Classical in
theorem preW_succ_of_run {g : Factor d} {Mk : Set V} {E : ℕ → Fn d} {k t' : ℕ} {w' : Word d t'}
    {st' : WalkState V} (hr : P.run w' = some st') :
    P.preW g Mk E (k + 1) t' w' = if st'.cur ∈ Mk then E (k + 1) t' w'
      else avgL (fun ℓ => g t' w' ℓ * P.preW g Mk E k (t' + 1) (ext w' ℓ)) := by
  rw [preW.eq_2, hr]

/-- `absProb` dominates the exact-time value with terminal `labAbs`. -/
theorem absProb_ge_atW (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) (T : Set V) :
    ∀ (m j t' : ℕ) (w' : Word d t'), P.S.card ≤ t' + j →
      P.atW ((P.toTree hd).lFac R M) T (P.labAbs hd R M sel) m t' w' ≤
        P.absProb hd R M sel j t' w' := by
  classical
  intro m
  induction m with
  | zero =>
    intro j t' w' hj
    by_cases hw : P.live w'
    · obtain ⟨st', hr⟩ := (P.en_live_iff w').1 hw
      obtain ⟨j', rfl⟩ := P.l2_live_fuel hw hj
      rw [P.absProb_live_succ hd R M sel hw]
      have h0 := P.l2_avg_lw_absProb_nonneg hd R M sel j' t' w'
      simp only [atW, hr]
      split_ifs
      · linarith
      · linarith [P.labAbs_nonneg hd R M sel w' hw]
    · rw [P.atW_dead _ _ _ 0 _ hw]; exact P.ab_absProb_nonneg hd R M sel _ _ _
  | succ m ih =>
    intro j t' w' hj
    by_cases hw : P.live w'
    · obtain ⟨st', hr⟩ := (P.en_live_iff w').1 hw
      obtain ⟨j', rfl⟩ := P.l2_live_fuel hw hj
      rw [P.absProb_live_succ hd R M sel hw]
      simp only [atW, hr]
      have h1 : avgL (fun ℓ => (P.toTree hd).lFac R M t' w' ℓ *
          P.atW ((P.toTree hd).lFac R M) T (P.labAbs hd R M sel) m (t' + 1) (ext w' ℓ)) ≤
          avgL (fun ℓ => (P.toTree hd).lW R M w' ℓ * P.absProb hd R M sel j' (t' + 1) (ext w' ℓ)) :=
        am_avgL_mono fun ℓ => mul_le_mul_of_nonneg_left (ih j' (t' + 1) (ext w' ℓ) (by omega))
          (P.ab_lW_nonneg hd R M w' ℓ)
      linarith [P.labAbs_nonneg hd R M sel w' hw]
    · rw [P.atW_dead _ _ _ _ _ hw]; exact P.ab_absProb_nonneg hd R M sel _ _ _

/-- `absProb` dominates two exact-time values at consecutive offsets. -/
theorem absProb_ge_atW2 (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) (T₁ T₂ : Set V) :
    ∀ (m j t' : ℕ) (w' : Word d t'), P.S.card ≤ t' + j →
      P.atW ((P.toTree hd).lFac R M) T₁ (P.labAbs hd R M sel) m t' w' +
        P.atW ((P.toTree hd).lFac R M) T₂ (P.labAbs hd R M sel) (m + 1) t' w' ≤
          P.absProb hd R M sel j t' w' := by
  classical
  intro m
  induction m with
  | zero =>
    intro j t' w' hj
    by_cases hw : P.live w'
    · obtain ⟨st', hr⟩ := (P.en_live_iff w').1 hw
      obtain ⟨j', rfl⟩ := P.l2_live_fuel hw hj
      rw [P.absProb_live_succ hd R M sel hw]
      have h1 : P.atW ((P.toTree hd).lFac R M) T₂ (P.labAbs hd R M sel) 1 t' w' ≤
          avgL (fun ℓ => (P.toTree hd).lW R M w' ℓ * P.absProb hd R M sel j' (t' + 1) (ext w' ℓ)) := by
        simp only [atW, hr]
        exact am_avgL_mono fun ℓ => mul_le_mul_of_nonneg_left
          (P.absProb_ge_atW hd R M sel T₂ 0 j' (t' + 1) (ext w' ℓ) (by omega)) (P.ab_lW_nonneg hd R M w' ℓ)
      have h2 : P.atW ((P.toTree hd).lFac R M) T₁ (P.labAbs hd R M sel) 0 t' w' ≤
          P.labAbs hd R M sel t' w' := by
        simp only [atW, hr]
        split_ifs
        · exact le_rfl
        · exact P.labAbs_nonneg hd R M sel w' hw
      linarith
    · rw [P.atW_dead _ _ _ 0 _ hw, P.atW_dead _ _ _ 1 _ hw, add_zero]
      exact P.ab_absProb_nonneg hd R M sel _ _ _
  | succ m ih =>
    intro j t' w' hj
    by_cases hw : P.live w'
    · obtain ⟨st', hr⟩ := (P.en_live_iff w').1 hw
      obtain ⟨j', rfl⟩ := P.l2_live_fuel hw hj
      rw [P.absProb_live_succ hd R M sel hw, P.atW_succ_of_run hr, P.atW_succ_of_run hr]
      rw [← am_avgL_add]
      have h1 : avgL (fun ℓ => (P.toTree hd).lFac R M t' w' ℓ *
          P.atW ((P.toTree hd).lFac R M) T₁ (P.labAbs hd R M sel) m (t' + 1) (ext w' ℓ) +
          (P.toTree hd).lFac R M t' w' ℓ *
          P.atW ((P.toTree hd).lFac R M) T₂ (P.labAbs hd R M sel) (m + 1) (t' + 1) (ext w' ℓ)) ≤
          avgL (fun ℓ => (P.toTree hd).lW R M w' ℓ * P.absProb hd R M sel j' (t' + 1) (ext w' ℓ)) := by
        refine am_avgL_mono fun ℓ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (ih j' (t' + 1) (ext w' ℓ) (by omega))
          (P.ab_lW_nonneg hd R M w' ℓ)
      linarith [P.labAbs_nonneg hd R M sel w' hw]
    · rw [P.atW_dead _ _ _ _ _ hw, P.atW_dead _ _ _ _ _ hw, add_zero]
      exact P.ab_absProb_nonneg hd R M sel _ _ _

/-- `absProb` dominates the first-entry walk with an entry value dominated by `absProb`. -/
theorem absProb_ge_preW (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) (Mk : Set V) (E : Fn d)
    (hE : ∀ (j t' : ℕ) (w' : Word d t'), P.S.card ≤ t' + j → E t' w' ≤ P.absProb hd R M sel j t' w') :
    ∀ (j t' : ℕ) (w' : Word d t'), P.S.card ≤ t' + j →
      P.preW ((P.toTree hd).lFac R M) Mk (fun _ => E) j t' w' ≤ P.absProb hd R M sel j t' w' := by
  classical
  intro j
  induction j with
  | zero => intro t' w' _; simp [preW, absProb]
  | succ j ih =>
    intro t' w' hj
    by_cases hw : P.live w'
    · obtain ⟨st', hr⟩ := (P.en_live_iff w').1 hw
      simp only [preW, hr]
      split_ifs with hin
      · exact hE (j + 1) t' w' hj
      · rw [P.absProb_live_succ hd R M sel hw]
        have h1 : avgL (fun ℓ => (P.toTree hd).lFac R M t' w' ℓ *
            P.preW ((P.toTree hd).lFac R M) Mk (fun _ => E) j (t' + 1) (ext w' ℓ)) ≤
            avgL (fun ℓ => (P.toTree hd).lW R M w' ℓ * P.absProb hd R M sel j (t' + 1) (ext w' ℓ)) :=
          am_avgL_mono fun ℓ => mul_le_mul_of_nonneg_left (ih (t' + 1) (ext w' ℓ) (by omega))
            (P.ab_lW_nonneg hd R M w' ℓ)
        linarith [P.labAbs_nonneg hd R M sel w' hw]
    · rw [P.preW_dead _ _ _ _ _ hw]; exact P.ab_absProb_nonneg hd R M sel _ _ _

/-- Fuel past `|S|` changes nothing for `preW` with a fuel-independent entry value. -/
theorem preW_fuel (g : Factor d) (Mk : Set V) (E : Fn d) :
    ∀ (k t' : ℕ) (w' : Word d t'), P.S.card ≤ t' + k →
      P.preW g Mk (fun _ => E) (k + 1) t' w' = P.preW g Mk (fun _ => E) k t' w'
  | 0, t', w', h => by
    have hw : ¬ P.live w' := P.en_not_live_of_le w' (by omega)
    rw [P.preW_dead _ _ _ _ _ hw]; rfl
  | k + 1, t', w', h => by
    classical
    cases hr : P.run w' with
    | none =>
      have hw : ¬ P.live w' := by unfold live; rw [hr]; simp
      rw [P.preW_dead _ _ _ _ _ hw, P.preW_dead _ _ _ _ _ hw]
    | some st' =>
      rw [P.preW_succ_of_run hr, P.preW_succ_of_run hr]
      split_ifs
      · rfl
      · congr 1; funext ℓ
        rw [preW_fuel g Mk E k (t' + 1) (ext w' ℓ) (by omega)]

/-! ## Endpoint rows of the clean routes -/

/-- **Slots at an endpoint.** At a state at the end of `q` entered from the child `q ++ [i₀]`, the
slots are: one slot towards the parent (the end of `q.dropLast`), and one slot towards each other
child `q ++ [i]`, `i ≠ i₀`. -/
theorem l2_endpoint_slots {st : WalkState V} {n : ℕ} (hb : P.Ball st n) {q : List (Fin d)}
    (hq : q ≠ []) (hqn : q.length + 2 ≤ n) {i₀ : Fin d} {t' : ℕ} {w' : Word d t'}
    {st' : WalkState V} (hr : P.run w' = some st') (hcur : P.Xat st q st'.cur) {y : V}
    (hy : st'.pred = some y) (hyX : P.Xat st (q ++ [i₀]) y) {par : V}
    (hpar : P.Xat st q.dropLast par) :
    ∃ j₀, P.slots st'.cur st'.pred j₀ = some par ∧ ∀ j, j ≠ j₀ →
      ∃ i x, i ≠ i₀ ∧ P.slots st'.cur st'.pred j = some x ∧ P.Xat st (q ++ [i]) x := by
  classical
  have I := P.run_inv w' st' hr
  have hne : Nonempty V := ⟨st.cur⟩
  have hparS : par ∈ P.S := hb.sub (P.en_Xat_mem' hb hpar)
  obtain ⟨z₀, pz₀, y₀, hz₀, hsl₀, -, -, -⟩ := P.en_Xat_last st hq hcur
  have hXz₀ : P.Xat st q.dropLast z₀ := (P.en_Xat_seenSt st _ _).2 ⟨pz₀, hz₀⟩
  have hz₀par : z₀ = par := P.en_Xat_unique st hXz₀ hpar
  subst hz₀par
  have hadjp : P.G.Adj st'.cur z₀ := (P.slot_adj _ _ _ _ hsl₀).1.symm
  have hyp : st'.pred ≠ some z₀ := by
    rw [hy]; intro h; cases h
    exact P.l2_Xat_ne_of_len hb (by simp; omega) (by simp; omega) (by simp; omega) hyX hpar rfl
  obtain ⟨j₀, hj₀⟩ := P.slot_cover st'.cur st'.pred z₀ hparS hadjp hyp (fun h => I.root h) I.adj
  have hex : ∀ i : Fin d, i ≠ i₀ → ∃ j x, P.slots st'.cur st'.pred j = some x ∧
      P.Xat st (q ++ [i]) x := by
    intro i hi
    obtain ⟨x', hsl, hX', hx'R⟩ := P.l2_child_slot hb hq (by omega) hcur hpar i
    have hadj : P.G.Adj st'.cur x' := (P.slot_adj _ _ _ _ hsl).1
    have hxy : st'.pred ≠ some x' := by
      rw [hy]; intro h; cases h
      have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hyX hX'
      simp at this; exact hi this.symm
    obtain ⟨j, hj⟩ := P.slot_cover st'.cur st'.pred x' (hb.sub hx'R) hadj hxy (fun h => I.root h) I.adj
    exact ⟨j, x', hj, hX'⟩
  choose! f c hfc using hex
  set Iset := (univ : Finset (Fin d)).erase i₀ with hIset
  have hmem : ∀ i, i ∈ Iset → i ≠ i₀ := fun i hi => (Finset.mem_erase.1 hi).1
  have hinj : Set.InjOn f Iset := by
    intro i hi i' hi' hii
    have h1 := (hfc i (hmem i hi)).1
    have h2 := (hfc i' (hmem i' hi')).1
    rw [hii, h2] at h1
    have hcc := Option.some.inj h1
    have h3 := (hfc i (hmem i hi)).2
    rw [← hcc] at h3
    have := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) h3 (hfc i' (hmem i' hi')).2
    simpa using this
  have hj₀f : j₀ ∉ Iset.image f := by
    intro h
    obtain ⟨i, hi, hfi⟩ := Finset.mem_image.1 h
    have h1 := (hfc i (hmem i hi)).1
    rw [hfi, hj₀] at h1
    have hcc := Option.some.inj h1
    have h3 := (hfc i (hmem i hi)).2
    rw [← hcc] at h3
    exact P.l2_Xat_ne_of_len hb (by simp; omega) (by simp; omega) (by simp; omega) h3 hpar rfl
  have hcard : (insert j₀ (Iset.image f)).card = d := by
    rw [Finset.card_insert_of_notMem hj₀f, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have := Fin.pos i₀
    omega
  have huniv : insert j₀ (Iset.image f) = univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
  refine ⟨j₀, hj₀, fun j hj => ?_⟩
  have hjm : j ∈ insert j₀ (Iset.image f) := by rw [huniv]; exact Finset.mem_univ _
  rcases Finset.mem_insert.1 hjm with h | h
  · exact absurd h hj
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact ⟨i, c i, hmem i hi, (hfc i (hmem i hi)).1, (hfc i (hmem i hi)).2⟩

/-- **Endpoint absorption.** At a state at the end of `q` entered from the child `q ++ [i₀]`, whose
parent (the end of `q.dropLast`) was erased at the launch `t`, and whose other child subtrees are
present to depth `K ≥ M`, the labelled absorption (label `t`) is exactly `1 - qr`. -/
theorem l2_endpoint_labAbs (hd : 2 ≤ d) (R M : ℕ) (hR : 1 ≤ R) {st : WalkState V} {n : ℕ}
    (hb : P.Ball st n) {q : List (Fin d)} (hq : q ≠ []) {K : ℕ} (hMK : M ≤ K)
    (hqn : q.length + K + 2 ≤ n) {i₀ : Fin d} {t' : ℕ} {w' : Word d t'} {st' : WalkState V}
    (hr : P.run w' = some st') (hcur : P.Xat st q st'.cur) {y : V} (hy : st'.pred = some y)
    (hyX : P.Xat st (q ++ [i₀]) y) {par : V} (hpar : P.Xat st q.dropLast par)
    (hparR : par ∉ st'.R) {t : ℕ} (hera : P.eraseTime w' par = some t)
    (hpres : ∀ i, i ≠ i₀ → ∀ p' : List (Fin d), p'.length ≤ K → ∀ x,
      P.Xat st (q ++ i :: p') x → x ∈ st'.R) :
    P.labAbs hd R M (fun s => s = t) t' w' = 1 - qd d * l2r d := by
  classical
  have I := P.run_inv w' st' hr
  have hw' : P.live w' := (P.en_live_iff w').1 |> fun _ => (P.en_live_iff w').2 ⟨st', hr⟩
  obtain ⟨j₀, hj₀, hoth⟩ := P.l2_endpoint_slots hb hq (by omega) hr hcur hy hyX hpar
  have hrun : ∀ ℓ : Letter d, P.run (ext w' ℓ) = P.step st' ℓ := fun ℓ => by rw [P.run_ext, hr]; rfl
  -- liveness of the children
  have hfail : ∀ (π : Equiv.Perm (Fin d)) (j : Fin d), ¬ (P.toTree hd).live (ext w' (π, j)) ↔ π j = j₀ := by
    intro π j
    show ¬ P.live (ext w' (π, j)) ↔ π j = j₀
    unfold live; rw [hrun]
    constructor
    · intro h
      by_contra hne
      obtain ⟨i, x, hi, hsl, hX⟩ := hoth (π j) hne
      have hxR : x ∈ st'.R := hpres i hi [] (by simp) x (by simpa using hX)
      apply h; unfold step; simp [hsl, hxR]
    · intro h
      unfold step; simp [h, hj₀, hparR]
  have hfull : ∀ (π : Equiv.Perm (Fin d)) (j : Fin d), (P.toTree hd).live (ext w' (π, j)) →
      (P.toTree hd).FullR M (ext w' (π, j)) := by
    intro π j hl
    have hne : π j ≠ j₀ := fun h => (hfail π j).2 h hl
    obtain ⟨i, x, hi, hsl, hX⟩ := hoth (π j) hne
    have hxR : x ∈ st'.R := hpres i hi [] (by simp) x (by simpa using hX)
    set st'' : WalkState V := ⟨(st'.R.erase st'.cur) \ P.earlier st' π j, x, some st'.cur⟩
    have hrun'' : P.run (ext w' (π, j)) = some st'' := by
      rw [hrun]; unfold step; simp [hsl, hxR, st'']
    refine P.loc_fullR_mono hd M K hMK _ (P.l2_down_full hd hb K (q ++ [i]) (by simp)
      (by simp; omega) _ st'' hrun'' hX ⟨st'.cur, rfl, by simpa using hcur⟩ ?_)
    intro p'' hp'' x' hx'
    have hx'₀ : x' ∈ st'.R := hpres i hi p'' hp'' x' (by simpa using hx')
    refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨?_, hx'₀⟩, fun hE => ?_⟩
    · exact P.l2_Xat_ne_of_len hb (by simp; omega) (by omega) (by simp) hx' hcur
    · obtain ⟨m, hm, hmx⟩ := P.mem_earlier.1 hE
      by_cases hmj : π m = j₀
      · rw [hmj, hj₀] at hmx
        cases hmx
        exact P.l2_Xat_ne_of_len hb (by simp; omega) (by simp; omega) (by simp; omega) hx' hpar rfl
      · obtain ⟨i', x₂, -, hsl₂, hX₂⟩ := hoth (π m) hmj
        rw [hsl₂] at hmx
        cases hmx
        have h3 := P.l2_Xat_inj hb (by simp; omega) (by simp; omega) hx' hX₂
        simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
          List.cons.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        have hxx : x' = x := P.en_Xat_unique st (by simpa using hX₂) hX
        subst hxx
        have := π.injective (P.slot_inj _ _ _ _ _ hsl₂ hsl)
        exact absurd this (ne_of_lt hm)
  have habs := (P.toTree hd).endpoint_absorb hd R M hR w' hw' j₀ hfail hfull
  -- the label
  have hfs : P.failedSlots st' = {j₀} := by
    ext j
    simp only [failedSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      obtain ⟨i, x, hi, hsl, hX⟩ := hoth j hne
      have hxR : x ∈ st'.R := hpres i hi [] (by simp) x (by simpa using hX)
      rw [hsl] at h; simp [hxR] at h
    · rintro rfl
      rw [hj₀]; simp [hparR]
  have hlab : P.LabelledBy w' (fun s => s = t) := ⟨st', j₀, par, t, hr, hfs, hj₀, hera, rfl⟩
  unfold labAbs
  rw [if_pos hlab]
  unfold absorb
  rw [habs]; rfl

end DirectedProblem

end CritFPTAS
