import CritFPTAS.InterSwitch

/-!
# §4 of `intersection.md`, first fact: many common vertices force many marks

Fix the first path `P`. Along a simple trajectory `Q` (exposed one step at a time), a step from
the dart `(a, b)` to `c` is
* a *type (i) trial* if `ab` is an edge of `P` (the walk runs along `P`); it *succeeds* (ends a
  mark) unless `bc` is an edge of `P`: at most one of the `≤ d` continuations fails;
* a *type (ii) trial* if `ab` is not an edge of `P` and `b` has two `P`-neighbours; it *succeeds*
  (starts a mark) if `bc` is an edge of `P`: at least two of the `≤ d` continuations succeed.
Common vertices other than the two ends of `Q` and the two ends of `P` are trials
(`common_le_trials`), and successes of either type are at most the number `k` of marks (falls and
rises of the run decomposition of `Q`, `fall_le_k`, `rise_le_k`). The potentials
`β^{T_i} 2^{-S_i}` (`β = 1 + 1/(2d)`) are supermartingales (`walkMass_le_pot`), which gives the
binomial tails.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.IntersectionBound

open CritFPTAS.Intersection Finset

section PathNbrs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbours of `v` along `P`. -/
noncomputable def pnb (P : List V) (v : V) : Finset V := univ.filter (fun w => s(v, w) ∈ edgesL P)

theorem mem_pnb {P : List V} {v w : V} : w ∈ pnb P v ↔ s(v, w) ∈ edgesL P := by
  simp [pnb]

theorem pnb_card_aux : ∀ (P : List V), P.Nodup → ∀ v : V,
    (pnb P v).card ≤ 2 ∧ (P.head? = some v → (pnb P v).card ≤ 1)
  | [], _, v => by simp [pnb, edgesL_nil]
  | [a], _, v => by simp [pnb, edgesL_single]
  | a :: b :: P', hnd, v => by
    have hnd' : (b :: P').Nodup := (List.nodup_cons.1 hnd).2
    have ha : a ∉ b :: P' := (List.nodup_cons.1 hnd).1
    obtain ⟨ih1, ih2⟩ := pnb_card_aux (b :: P') hnd' v
    by_cases hva : v = a
    · have hsub : pnb (a :: b :: P') v ⊆ {b} := by
        intro w hw
        rw [mem_pnb, edgesL_cons_cons, List.mem_cons] at hw
        rcases hw with h | h
        · rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, _⟩
          · simp [h2]
          · exfalso; apply ha; rw [← hva, h1]; exact List.mem_cons_self
        · exfalso; apply ha; rw [← hva]; exact (mem_of_mem_edgesL h).1
      have := card_le_card hsub
      rw [card_singleton] at this
      exact ⟨by omega, fun _ => this⟩
    · have hhead : ¬ (a :: b :: P').head? = some v := by
        simp only [List.head?_cons, Option.some.injEq]; exact fun h => hva h.symm
      by_cases hvb : v = b
      · have hsub : pnb (a :: b :: P') v ⊆ insert a (pnb (b :: P') v) := by
          intro w hw
          rw [mem_pnb, edgesL_cons_cons, List.mem_cons] at hw
          rcases hw with h | h
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 hva
            · simp [h2]
          · exact mem_insert_of_mem (mem_pnb.2 h)
        have h1 := card_le_card hsub
        have h2 := card_insert_le a (pnb (b :: P') v)
        have h3 := ih2 (by simp [hvb])
        exact ⟨by omega, fun h => absurd h hhead⟩
      · have hsub : pnb (a :: b :: P') v ⊆ pnb (b :: P') v := by
          intro w hw
          rw [mem_pnb, edgesL_cons_cons, List.mem_cons] at hw
          rcases hw with h | h
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hva
            · exact absurd h1 hvb
          · exact mem_pnb.2 h
        exact ⟨(card_le_card hsub).trans ih1, fun h => absurd h hhead⟩

/-- A vertex has at most two neighbours along a vertex-simple path. -/
theorem card_pnb_le {P : List V} (hP : P.Nodup) (v : V) : (pnb P v).card ≤ 2 :=
  (pnb_card_aux P hP v).1

theorem getElem_mem_edgesL (P : List V) (j : ℕ) (h : j + 1 < P.length) :
    s(P[j], P[j + 1]) ∈ edgesL P := by
  have hl : j < (edgesL P).length := by rw [length_edgesL]; omega
  have : (edgesL P)[j] = s(P[j], P[j + 1]) := by
    simp [edgesL, List.getElem_zipWith, List.getElem_tail]
  rw [← this]
  exact List.getElem_mem hl

/-- An internal vertex of a vertex-simple path has two neighbours along it. -/
theorem two_le_card_pnb {P : List V} (hP : P.Nodup) {v : V} (hv : v ∈ P)
    (hh : P.head? ≠ some v) (hl : P.getLast? ≠ some v) : 2 ≤ (pnb P v).card := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
  have hj0 : j ≠ 0 := by
    rintro rfl
    apply hh
    cases P with
    | nil => simp at hj
    | cons a P => simp
  have hj1 : j + 1 ≠ P.length := by
    intro he
    apply hl
    rw [List.getLast?_eq_getElem?]
    simp only [List.getElem?_eq_getElem (show P.length - 1 < P.length by omega)]
    congr 2; omega
  have h1 : P[j - 1] ∈ pnb P P[j] := by
    rw [mem_pnb, Sym2.eq_swap]
    have := getElem_mem_edgesL P (j - 1) (by omega)
    simpa [show j - 1 + 1 = j by omega] using this
  have h2 : P[j + 1] ∈ pnb P P[j] := by
    rw [mem_pnb]
    exact getElem_mem_edgesL P j (by omega)
  have hne : P[j - 1] ≠ P[j + 1] := by
    intro he
    have := (List.Nodup.getElem_inj_iff hP).1 he
    omega
  have : ({P[j - 1], P[j + 1]} : Finset V) ⊆ pnb P P[j] := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact h1
    · exact h2
  have := card_le_card this
  rw [card_pair hne] at this
  exact this

end PathNbrs

section Counts

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cnt_le_add3 {p q r t : V → V → V → Bool}
    (h : ∀ a b c, p a b c = true → q a b c = true ∨ r a b c = true ∨ t a b c = true) :
    ∀ Q : List V, cnt p Q ≤ cnt q Q + cnt r Q + cnt t Q
  | a :: b :: c :: l => by
    simp only [cnt]
    have ih := cnt_le_add3 h (b :: c :: l)
    have hp := h a b c
    cases hp' : p a b c <;> cases hq : q a b c <;> cases hr : r a b c <;> cases ht : t a b c <;>
      simp_all <;> omega
  | [] => by simp [cnt]
  | [_] => by simp [cnt]
  | [_, _] => by simp [cnt]

theorem cnt_mono {p q : V → V → V → Bool} (h : ∀ a b c, p a b c = true → q a b c = true) :
    ∀ Q : List V, cnt p Q ≤ cnt q Q
  | a :: b :: c :: l => by
    simp only [cnt]
    have ih := cnt_mono h (b :: c :: l)
    have hp := h a b c
    cases hp' : p a b c <;> cases hq : q a b c <;> simp_all; omega
  | [] => by simp [cnt]
  | [_] => by simp [cnt]
  | [_, _] => by simp [cnt]

theorem cnt_mid_aux (X : Finset V) : ∀ Q : List V, Q.Nodup →
    cnt (fun _ b _ => decide (b ∈ X)) Q ≤ (X ∩ Q.tail.toFinset).card
  | a :: b :: c :: l, hnd => by
    have e0 : cnt (fun _ b _ => decide (b ∈ X)) (a :: b :: c :: l) =
        (if b ∈ X then 1 else 0) + cnt (fun _ b _ => decide (b ∈ X)) (b :: c :: l) := by
      simp only [cnt, decide_eq_true_eq]
    rw [e0, List.tail_cons]
    have ih := cnt_mid_aux X (b :: c :: l) (List.nodup_cons.1 hnd).2
    rw [List.tail_cons] at ih
    have hb : b ∉ (c :: l).toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
    rw [List.toFinset_cons (a := b)]
    by_cases hbX : b ∈ X
    · rw [inter_insert_of_mem hbX, card_insert_of_notMem (fun h => hb (mem_inter.1 h).2),
        if_pos hbX]
      omega
    · rw [inter_insert_of_notMem hbX, if_neg hbX]
      omega
  | [], _ => by simp [cnt]
  | [_], _ => by simp [cnt]
  | [_, _], _ => by simp [cnt]

/-- In a vertex-simple walk, the middle vertices lying in `X` are at most `|X|`. -/
theorem cnt_mid_le (X : Finset V) {Q : List V} (hQ : Q.Nodup) :
    cnt (fun _ b _ => decide (b ∈ X)) Q ≤ X.card :=
  (cnt_mid_aux X Q hQ).trans (card_le_card inter_subset_left)

theorem common_aux (X : Finset V) : ∀ (Q' : List V) (a : V),
    (X ∩ (a :: Q').toFinset).card ≤
      (if a ∈ X then 1 else 0) + 1 + cnt (fun _ b _ => decide (b ∈ X)) (a :: Q')
  | [], a => by
    have h0 : (X ∩ [a].toFinset).card ≤ 1 :=
      (card_le_card inter_subset_right).trans (by simp)
    have e : cnt (fun _ b _ => decide (b ∈ X)) [a] = 0 := rfl
    omega
  | b :: Q'', a => by
    have ih := common_aux X Q'' b
    have h1 : (X ∩ (a :: b :: Q'').toFinset).card ≤
        (if a ∈ X then 1 else 0) + (X ∩ (b :: Q'').toFinset).card := by
      rw [List.toFinset_cons (a := a)]
      by_cases ha : a ∈ X
      · rw [inter_insert_of_mem ha, if_pos ha]
        have := card_insert_le a (X ∩ (b :: Q'').toFinset)
        omega
      · rw [inter_insert_of_notMem ha, if_neg ha]; omega
    cases Q'' with
    | nil =>
      have h2 : (X ∩ [b].toFinset).card ≤ 1 :=
        (card_le_card inter_subset_right).trans (by simp)
      have e : cnt (fun _ b _ => decide (b ∈ X)) [a, b] = 0 := rfl
      omega
    | cons c l =>
      have e : cnt (fun _ b _ => decide (b ∈ X)) (a :: b :: c :: l) =
          (if b ∈ X then 1 else 0) + cnt (fun _ b _ => decide (b ∈ X)) (b :: c :: l) := by
        simp only [cnt, decide_eq_true_eq]
      omega

theorem common_le_mid (P Q : List V) :
    common P Q ≤ 2 + cnt (fun _ b _ => decide (b ∈ P.toFinset)) Q := by
  unfold common
  cases Q with
  | nil => simp
  | cons a Q' =>
    have := common_aux P.toFinset Q' a
    split_ifs at this <;> omega

/-! ### Counting along the edges -/

/-- The number of consecutive pairs of a list satisfying `φ`. -/
def cntE (φ : Sym2 V → Sym2 V → Bool) : List (Sym2 V) → ℕ
  | e :: e' :: l => (if φ e e' then 1 else 0) + cntE φ (e' :: l)
  | _ => 0

theorem cnt_eq_cntE (φ : Sym2 V → Sym2 V → Bool) :
    ∀ Q : List V, cnt (fun a b c => φ s(a, b) s(b, c)) Q = cntE φ (edgesL Q)
  | a :: b :: c :: l => by
    rw [cnt, edgesL_cons_cons, edgesL_cons_cons, cntE, ← edgesL_cons_cons,
      cnt_eq_cntE φ (b :: c :: l)]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl

theorem cntE_append_le (φ : Sym2 V → Sym2 V → Bool) (b : ℕ) :
    ∀ (l₁ l₂ : List (Sym2 V)), (∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, φ x y = true → 1 ≤ b) →
      cntE φ (l₁ ++ l₂) ≤ cntE φ l₁ + cntE φ l₂ + b
  | [], l₂, _ => by simp [cntE]
  | [x], [], _ => by simp [cntE]
  | [x], y :: l₂, h => by
    simp only [List.singleton_append, cntE]
    have := h x (by simp) y (by simp)
    split_ifs with hφ
    · have := this hφ; omega
    · omega
  | x :: x' :: l₁, l₂, h => by
    simp only [List.cons_append, cntE]
    have ih := cntE_append_le φ b (x' :: l₁) l₂ (by
      intro u hu v hv
      exact h u (by simpa [List.getLast?_cons_cons] using hu) v hv)
    simp only [List.cons_append] at ih
    omega

theorem cntE_eq_zero (φ : Sym2 V → Sym2 V → Bool) :
    ∀ (l : List (Sym2 V)), (∀ x ∈ l, ∀ y ∈ l, φ x y = false) → cntE φ l = 0
  | e :: e' :: l, h => by
    simp only [cntE, h e (by simp) e' (by simp), Bool.false_eq_true, if_false, zero_add]
    exact cntE_eq_zero φ (e' :: l) (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy))
  | [], _ => rfl
  | [_], _ => rfl

variable (D : Sym2 V → Prop) [DecidablePred D]

/-- Rises (a non-`D` edge followed by a `D` edge) of a glued run decomposition: at most the number
of marks. -/
theorem RunDec.rise_le {ws : List (List V)} (h : RunDec D ws) :
    2 * cntE (fun e e' => decide (¬ D e ∧ D e')) (edgesL (glue ws)) + 1 ≤ ws.length := by
  induction h with
  | single w _ hwD =>
    rw [glue_single, cntE_eq_zero _ _ (fun x hx y hy => by simp [hwD y hy])]
    simp
  | cons w m ws hw0 hwD hm hmD hj1 hj2 hint hr ih =>
    rw [glue_cons_cons_edges w m ws hw0 hm hj1 hj2 hr.ne_nil]
    have e1 := cntE_append_le (fun e e' => decide (¬ D e ∧ D e')) 1 (edgesL w)
      (edgesL m ++ edgesL (glue ws)) (fun _ _ _ _ _ => le_refl 1)
    have e2 := cntE_append_le (fun e e' => decide (¬ D e ∧ D e')) 0 (edgesL m)
      (edgesL (glue ws)) (fun x hx y _ hxy => by
        have := hmD x (List.mem_of_getLast? hx)
        simp [this] at hxy)
    have z1 := cntE_eq_zero (fun e e' => decide (¬ D e ∧ D e')) (edgesL w)
      (fun x hx y hy => by simp [hwD y hy])
    have z2 := cntE_eq_zero (fun e e' => decide (¬ D e ∧ D e')) (edgesL m)
      (fun x hx y hy => by simp [hmD x hx])
    simp only [List.length_cons]
    omega

theorem RunDec.fall_le {ws : List (List V)} (h : RunDec D ws) :
    2 * cntE (fun e e' => decide (D e ∧ ¬ D e')) (edgesL (glue ws)) + 1 ≤ ws.length := by
  induction h with
  | single w _ hwD =>
    rw [glue_single, cntE_eq_zero _ _ (fun x hx y hy => by simp [hwD x hx])]
    simp
  | cons w m ws hw0 hwD hm hmD hj1 hj2 hint hr ih =>
    rw [glue_cons_cons_edges w m ws hw0 hm hj1 hj2 hr.ne_nil]
    have e1 := cntE_append_le (fun e e' => decide (D e ∧ ¬ D e')) 0 (edgesL w)
      (edgesL m ++ edgesL (glue ws)) (fun x hx y _ hxy => by
        have := hwD x (List.mem_of_getLast? hx)
        simp [this] at hxy)
    have e2 := cntE_append_le (fun e e' => decide (D e ∧ ¬ D e')) 1 (edgesL m)
      (edgesL (glue ws)) (fun _ _ _ _ _ => le_refl 1)
    have z1 := cntE_eq_zero (fun e e' => decide (D e ∧ ¬ D e')) (edgesL w)
      (fun x hx y hy => by simp [hwD x hx])
    have z2 := cntE_eq_zero (fun e e' => decide (D e ∧ ¬ D e')) (edgesL m)
      (fun x hx y hy => by simp [hmD y hy])
    simp only [List.length_cons]
    omega

end Counts

section Decomp

variable {V : Type*}

/-- An index-wise run decomposition is a `RunDec`. -/
theorem runDec_of_getElem (D : Sym2 V → Prop) : ∀ (ws : List (List V)),
    ws.length % 2 = 1 →
    (∀ j (h : 2 * j < ws.length), ws[2 * j] ≠ [] ∧ ∀ e ∈ edgesL ws[2 * j], ¬ D e) →
    (∀ j (h : 2 * j + 1 < ws.length), 2 ≤ ws[2 * j + 1].length ∧ ∀ e ∈ edgesL ws[2 * j + 1], D e) →
    Consec ws →
    (∀ m (h : m < ws.length), 0 < m → m + 1 < ws.length → 2 ≤ ws[m].length) →
    RunDec D ws
  | [], h, _, _, _, _ => by simp at h
  | [w], _, hp, _, _, _ => RunDec.single w (hp 0 (by simp)).1 (hp 0 (by simp)).2
  | [_, _], h, _, _, _, _ => by simp at h
  | w :: m :: w' :: ws, h, hp, hm, hc, hi => by
    have hc1 := List.isChain_cons_cons.1 hc
    have hc2 := List.isChain_cons_cons.1 hc1.2
    have hw' : w' ≠ [] := by simpa using (hp 1 (by simp)).1
    refine RunDec.cons w m (w' :: ws) (hp 0 (by simp)).1 (hp 0 (by simp)).2 (hm 0 (by simp)).1
      (hm 0 (by simp)).2 hc1.1 ?_ ?_ ?_
    · rw [head?_glue_cons _ _ hw']; exact hc2.1
    · intro w₁ m₁ r hws
      simp only [List.cons.injEq] at hws
      obtain ⟨rfl, rfl⟩ := hws
      exact hi 2 (by simp) (by omega) (by simp)
    · apply runDec_of_getElem D (w' :: ws)
      · simp only [List.length_cons] at h ⊢; omega
      · intro j hj
        have := hp (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
        simpa [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] using this
      · intro j hj
        have := hm (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
        simpa [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring] using this
      · exact hc2.2
      · intro m' hm' h0 h1
        have := hi (m' + 2) (by simp only [List.length_cons] at hm' ⊢; omega) (by omega)
          (by simp only [List.length_cons] at h1 ⊢; omega)
        simpa using this

variable [Fintype V] [DecidableEq V]

/-- The segments of `Q` in a valid decomposition form a run decomposition for the edges of `P`. -/
theorem runDec_segs_true {dp : DPair V} (hv : dp.Valid) :
    RunDec (fun e => e ∈ edgesL (dp.join false)) (dp.segs true) := by
  apply runDec_of_getElem
  · rw [DPair.segs_length]; omega
  · intro j hj
    rw [DPair.segs_getElem, DPair.seg_even]
    refine ⟨hv.pc_ne _ _, fun e he => hv.maximal true _ e he⟩
  · intro j hj
    rw [DPair.segs_getElem, DPair.seg_odd]
    refine ⟨hv.mkAlong_len true _, fun e he => ?_⟩
    rw [DPair.mkAlong_Q, DPair.mem_edgesL_markFrom] at he
    exact hv.mrk_edges_join false _ e he
  · exact hv.segs_consec true
  · exact hv.segs_interior true

/-- Rises and falls of the `P`-edges along `Q` are at most the number of marks. -/
theorem rise_fall_le_k {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ []) (hPn : P.Nodup)
    (hQn : Q.Nodup) :
    cntE (fun e e' => decide (¬ e ∈ edgesL P ∧ e' ∈ edgesL P)) (edgesL Q) ≤ (decomp P Q).k ∧
      cntE (fun e e' => decide (e ∈ edgesL P ∧ ¬ e' ∈ edgesL P)) (edgesL Q) ≤ (decomp P Q).k := by
  obtain ⟨hv, hjP, hjQ⟩ := decomp_spec (exists_decomp P Q hP hQ hPn hQn)
  have hr := runDec_segs_true hv
  rw [hjP] at hr
  have hlen := DPair.segs_length (decomp P Q) true
  have h1 := RunDec.rise_le (fun e => e ∈ edgesL P) hr
  have h2 := RunDec.fall_le (fun e => e ∈ edgesL P) hr
  have hg : glue ((decomp P Q).segs true) = Q := hjQ
  rw [hg, hlen] at h1 h2
  constructor <;> omega

end Decomp

section Potential

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Type (i) trial: the walk arrives along an edge of `P`. -/
def tr1 (P : List V) (a b _c : V) : Bool := decide (s(a, b) ∈ edgesL P)

/-- Type (i) success: it then leaves `P` (the mark ends). -/
def su1 (P : List V) (a b c : V) : Bool := decide (s(a, b) ∈ edgesL P ∧ ¬ s(b, c) ∈ edgesL P)

/-- Type (ii) trial: the walk arrives along a non-`P` edge at a vertex with two `P`-neighbours. -/
noncomputable def tr2 (P : List V) (a b _c : V) : Bool :=
  decide (¬ s(a, b) ∈ edgesL P ∧ 2 ≤ (pnb P b).card)

/-- Type (ii) success: it then takes an edge of `P` (a mark starts). -/
noncomputable def su2 (P : List V) (a b c : V) : Bool :=
  decide ((¬ s(a, b) ∈ edgesL P ∧ 2 ≤ (pnb P b).card) ∧ s(b, c) ∈ edgesL P)

/-- The step weight `β` at a failed trial, `β/2` at a success, `1` elsewhere. -/
noncomputable def stepW (β : ℝ) (t u : V → V → V → Bool) (a b c : V) : ℝ :=
  if t a b c then (if u a b c then β / 2 else β) else 1

theorem prodG_stepW (β : ℝ) (t u : V → V → V → Bool)
    (htu : ∀ a b c, u a b c = true → t a b c = true) :
    ∀ Q : List V, prodG (stepW β t u) Q = β ^ cnt t Q * (1 / 2 : ℝ) ^ cnt u Q
  | a :: b :: c :: l => by
    simp only [prodG, cnt]
    rw [prodG_stepW β t u htu (b :: c :: l)]
    unfold stepW
    have h := htu a b c
    cases ht : t a b c <;> cases hu : u a b c <;> simp_all [pow_add] <;> ring
  | [] => by simp [prodG, cnt]
  | [_] => by simp [prodG, cnt]
  | [_, _] => by simp [prodG, cnt]

theorem sum_stepW (β : ℝ) (N : Finset V) (c : V → Prop) [DecidablePred c] :
    ∑ w ∈ N, (if c w then β / 2 else β) = β * N.card - β / 2 * (N.filter c).card := by
  have : ∀ w ∈ N, (if c w then β / 2 else β) = β - (if c w then β / 2 else 0) := by
    intro w _; split_ifs <;> ring
  rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
    nsmul_eq_mul]
  ring

variable {d : ℕ}

/-- The step weights of both trial types sum to at most `d` over the continuations. -/
theorem stepW_sum_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V}
    (hP : IsSPath G P) {u v : V} (huv : G.Adj u v) :
    ∑ w ∈ nbr G u v, stepW (1 + 1 / (2 * d)) (tr1 P) (su1 P) u v w ≤ d ∧
      ∑ w ∈ nbr G u v, stepW (1 + 1 / (2 * d)) (tr2 P) (su2 P) u v w ≤ d := by
  set β : ℝ := 1 + 1 / (2 * d) with hβ
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : ((nbr G u v).card : ℝ) ≤ d := by exact_mod_cast card_nbr_le hdeg huv
  have hβ0 : 0 ≤ β := by positivity
  have hE : ∀ w, s(v, w) ∈ edgesL P → G.Adj v w := fun w hw =>
    (SimpleGraph.mem_edgeSet G).1 (edges_of_isChain_adj G hP.2.2 _ hw)
  constructor
  · by_cases h1 : s(u, v) ∈ edgesL P
    · have hc : ∀ w ∈ nbr G u v, stepW β (tr1 P) (su1 P) u v w =
          if ¬ s(v, w) ∈ edgesL P then β / 2 else β := by
        intro w _; simp [stepW, tr1, su1, h1]
      rw [sum_congr rfl hc, sum_stepW]
      -- at most one continuation stays on `P`
      have hfail : ((nbr G u v).filter (fun w => ¬ ¬ s(v, w) ∈ edgesL P)).card ≤ 1 := by
        have hsub : (nbr G u v).filter (fun w => ¬ ¬ s(v, w) ∈ edgesL P) ⊆ (pnb P v).erase u := by
          intro w hw
          obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
          rw [mem_erase, mem_pnb]
          exact ⟨(mem_nbr.1 hw1).2, not_not.1 hw2⟩
        have hu : u ∈ pnb P v := by rw [mem_pnb, Sym2.eq_swap]; exact h1
        have := card_le_card hsub
        rw [card_erase_of_mem hu] at this
        have := card_pnb_le hP.2.1 v
        omega
      have hall : ((nbr G u v).filter (fun w => ¬ s(v, w) ∈ edgesL P)).card +
          ((nbr G u v).filter (fun w => ¬ ¬ s(v, w) ∈ edgesL P)).card = (nbr G u v).card :=
        card_filter_add_card_filter_not _
      have hfR : (((nbr G u v).filter (fun w => ¬ ¬ s(v, w) ∈ edgesL P)).card : ℝ) ≤ 1 := by
        exact_mod_cast hfail
      have hallR : (((nbr G u v).filter (fun w => ¬ s(v, w) ∈ edgesL P)).card : ℝ) +
          (((nbr G u v).filter (fun w => ¬ ¬ s(v, w) ∈ edgesL P)).card : ℝ) =
            ((nbr G u v).card : ℝ) := by exact_mod_cast hall
      -- `β |N| - β/2 (|N| - f) = β/2 (|N| + f) ≤ β (d + 1)/2 ≤ d`
      have key : β * (d + 1) / 2 ≤ d := by
        rw [hβ]; field_simp; nlinarith
      nlinarith
    · have hc : ∀ w ∈ nbr G u v, stepW β (tr1 P) (su1 P) u v w = 1 := by
        intro w _; simp [stepW, tr1, h1]
      rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, mul_one]
      exact hN
  · by_cases h2 : ¬ s(u, v) ∈ edgesL P ∧ 2 ≤ (pnb P v).card
    · have hc : ∀ w ∈ nbr G u v, stepW β (tr2 P) (su2 P) u v w =
          if s(v, w) ∈ edgesL P then β / 2 else β := by
        intro w _; simp [stepW, tr2, su2, h2]
      rw [sum_congr rfl hc, sum_stepW]
      have hsub : pnb P v ⊆ (nbr G u v).filter (fun w => s(v, w) ∈ edgesL P) := by
        intro w hw
        rw [mem_pnb] at hw
        refine mem_filter.2 ⟨mem_nbr.2 ⟨hE w hw, ?_⟩, hw⟩
        rintro rfl
        exact h2.1 (by rw [Sym2.eq_swap]; exact hw)
      have h2c : (2 : ℝ) ≤ ((nbr G u v).filter (fun w => s(v, w) ∈ edgesL P)).card := by
        have := (card_le_card hsub)
        exact_mod_cast h2.2.trans this
      have key : β * (d - 1) ≤ d := by
        rw [hβ]; field_simp; nlinarith
      nlinarith
    · have hc : ∀ w ∈ nbr G u v, stepW β (tr2 P) (su2 P) u v w = 1 := by
        intro w _
        unfold stepW tr2
        rw [decide_eq_false h2]
        simp
      rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, mul_one]
      exact hN

end Potential

theorem ends_card_le {V : Type*} [DecidableEq V] (P : List V) :
    (P.head?.toFinset ∪ P.getLast?.toFinset).card ≤ 2 := by
  have h1 : P.head?.toFinset.card ≤ 1 := by cases P.head? <;> simp
  have h2 : P.getLast?.toFinset.card ≤ 1 := by cases P.getLast? <;> simp
  have := card_union_le P.head?.toFinset P.getLast?.toFinset
  omega

/-- **§4, first fact** (`many_marks`), with `β = 1 + 1/(2d)`, `L = log β`, `c' = L/(4 log 2)`,
`c = L/4`, `C = 2 e^{2L}`. -/
theorem many_marks_gen (d : ℕ) (hd : 2 ≤ d) : ∃ c' c C : ℝ, 0 < c' ∧ 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∀ (P : List V), IsSPath G P → ∀ (u₀ u₁ : V) (l h : ℕ), 1 ≤ l →
        walkMass G d u₀ u₁ l (fun Q => h ≤ common P Q ∧ ((decomp P Q).k : ℝ) < c' * h) ≤
          C * Real.exp (-c * h) := by
  set β : ℝ := 1 + 1 / (2 * d) with hβ
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ1 : 1 < β := by
    rw [hβ]; have : 0 < 1 / (2 * (d : ℝ)) := by positivity
    linarith
  have hβ0 : 0 < β := by linarith
  set L := Real.log β with hL
  have hL0 : 0 < L := Real.log_pos hβ1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨L / (4 * Real.log 2), L / 4, 2 * Real.exp (2 * L), by positivity, by positivity,
    by positivity, ?_⟩
  intro V _ _ G _ hdeg P hP u₀ u₁ l h hl
  set c' := L / (4 * Real.log 2) with hc'
  have hc'0 : 0 < c' := by positivity
  let E₁ : List V → Prop := fun Q =>
    (h : ℝ) - 4 ≤ 2 * (cnt (tr1 P) Q : ℝ) ∧ (cnt (su1 P) Q : ℝ) < c' * h
  let E₂ : List V → Prop := fun Q =>
    (h : ℝ) - 4 ≤ 2 * (cnt (tr2 P) Q : ℝ) ∧ (cnt (su2 P) Q : ℝ) < c' * h
  have hsplit := walkMass_le_add (G := G) d u₀ u₁ l
    (fun Q => h ≤ common P Q ∧ ((decomp P Q).k : ℝ) < c' * h) E₁ E₂ (by
    rintro Q hQ ⟨hcom, hk⟩
    obtain ⟨hs, -, -⟩ := mem_wbase.1 hQ
    set ends := P.head?.toFinset ∪ P.getLast?.toFinset with hends
    have m1 := common_le_mid P Q
    have m2 := cnt_le_add3 (p := fun _ b _ => decide (b ∈ P.toFinset)) (q := tr1 P) (r := tr2 P)
      (t := fun _ b _ => decide (b ∈ ends)) (by
        intro a b c hb
        simp only [decide_eq_true_eq, List.mem_toFinset] at hb
        by_cases h1 : s(a, b) ∈ edgesL P
        · left; simp [tr1, h1]
        · by_cases h3 : b ∈ ends
          · right; right; simpa using h3
          · right; left
            have hh : P.head? ≠ some b := by
              intro he; apply h3; rw [hends]; simp [he]
            have hl' : P.getLast? ≠ some b := by
              intro he; apply h3; rw [hends]; simp [he]
            simp [tr2, h1, two_le_card_pnb hP.2.1 hb hh hl']) Q
    have m3 := cnt_mid_le ends hs.2.1
    have m4 : ends.card ≤ 2 := ends_card_le P
    obtain ⟨hr, hf⟩ := rise_fall_le_k hP.1 hs.1 hP.2.1 hs.2.1
    have s1 : cnt (su1 P) Q ≤ (decomp P Q).k :=
      (cnt_eq_cntE (fun e e' => decide (e ∈ edgesL P ∧ ¬ e' ∈ edgesL P)) Q).trans_le hf
    have s2 : cnt (su2 P) Q ≤ (decomp P Q).k := by
      refine le_trans (cnt_mono (q := fun a b c =>
        (fun e e' => decide (¬ e ∈ edgesL P ∧ e' ∈ edgesL P)) s(a, b) s(b, c)) ?_ Q) ?_
      · intro a b c hu
        simp only [su2, decide_eq_true_eq] at hu
        simp [hu.1.1, hu.2]
      · exact (cnt_eq_cntE (fun e e' => decide (¬ e ∈ edgesL P ∧ e' ∈ edgesL P)) Q).trans_le hr
    have hcomR : (h : ℝ) ≤ 4 + cnt (tr1 P) Q + cnt (tr2 P) Q := by
      have : h ≤ 4 + cnt (tr1 P) Q + cnt (tr2 P) Q := by omega
      exact_mod_cast this
    have s1R : (cnt (su1 P) Q : ℝ) < c' * h := lt_of_le_of_lt (by exact_mod_cast s1) hk
    have s2R : (cnt (su2 P) Q : ℝ) < c' * h := lt_of_le_of_lt (by exact_mod_cast s2) hk
    by_cases h12 : (h : ℝ) - 4 ≤ 2 * (cnt (tr1 P) Q : ℝ)
    · exact Or.inl ⟨h12, s1R⟩
    · refine Or.inr ⟨?_, s2R⟩
      linarith)
  -- the potential bound for each event
  set θ := Real.exp (L * ((h : ℝ) - 4) / 2 - c' * h * Real.log 2) with hθ
  have hθ0 : 0 < θ := Real.exp_pos _
  have hpow : ∀ T S : ℕ, β ^ T * (1 / 2 : ℝ) ^ S = Real.exp (T * L - S * Real.log 2) := by
    intro T S
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, hL, Real.exp_log hβ0,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow, div_eq_mul_inv]
  have hbound : ∀ (t u : V → V → V → Bool), (∀ a b c, u a b c = true → t a b c = true) →
      (∀ a b, G.Adj a b → ∑ w ∈ nbr G a b, stepW β t u a b w ≤ d) →
      walkMass G d u₀ u₁ l (fun Q => (h : ℝ) - 4 ≤ 2 * (cnt t Q : ℝ) ∧ (cnt u Q : ℝ) < c' * h) ≤
        1 / θ := by
    intro t u htu hsum
    apply walkMass_le_pot (by omega) (g := stepW β t u) (fun a b c => by
      unfold stepW; split_ifs <;> positivity) hsum hθ0 u₀ u₁ hl
    rintro Q - ⟨hT, hS⟩
    rw [prodG_stepW β t u htu, hpow]
    apply Real.exp_le_exp.2
    have h1 : L * ((h : ℝ) - 4) / 2 ≤ (cnt t Q : ℝ) * L := by nlinarith
    have h2 : (cnt u Q : ℝ) * Real.log 2 ≤ c' * h * Real.log 2 :=
      mul_le_mul_of_nonneg_right hS.le hl2.le
    linarith
  have hb1 := hbound (tr1 P) (su1 P) (fun a b c hu => by
      simp only [su1, decide_eq_true_eq] at hu; simp [tr1, hu.1])
    (fun a b hab => (stepW_sum_le hd hdeg hP hab).1)
  have hb2 := hbound (tr2 P) (su2 P) (fun a b c hu => by
      simp only [su2, decide_eq_true_eq] at hu; simp [tr2, hu.1.1, hu.1.2])
    (fun a b hab => (stepW_sum_le hd hdeg hP hab).2)
  refine le_trans hsplit (le_trans (add_le_add hb1 hb2) (le_of_eq ?_))
  rw [hθ, one_div, ← Real.exp_neg, ← two_mul, mul_assoc (2 : ℝ), ← Real.exp_add]
  congr 2
  rw [hc']
  field_simp
  ring

end CritFPTAS.IntersectionBound
