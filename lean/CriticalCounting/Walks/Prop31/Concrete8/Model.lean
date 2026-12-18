import CriticalCounting.Walks.Prop31.Concrete8.Defs

/-!
# Concrete8/Model: comparisons on the query tree — stops, `CmpHyp`, `TrialSub`, nonzero stops

Lane L15. Paper (§8, "Comparing two recursions", tex 627–629, and B3 (1.1), §1.4, S8.6, S8.12):

> At a common fixed failure one may simply stop with zero. … A blocked endpoint gives zero.
> Under (eq:trial) within the prior range described above …

and B3 §1.4: "At any retained row the list has `b ≤ 3S`" (here: kept rows have every strict prefix of
cost `≤ 6S`, the second cutoff of L8's `FinalWin`, so every prior `D` used with cost
`b(D) ≤ V + 94S` stays admissible along the kept rows: `b(D ∪ E_q) ≤ V + 100S`).

## Statements
* `hstop_false_iff`, `hstop_her`, `hstop_of_base`: hereditary stops.
* `Yfam_zero_of_mem`, `Yfam_zero_of_dead`: deleted or dead rows have angle `0`.
* **`cmpHyp_C`**: L8's `CmpHyp` for `Glue.cmpOf … (keepC …) stop` whenever the stop rule stops every
  dead row, every row whose vertex is in one of the priors, and every row with a prefix of cost `> 6S`.
* `sdiff_runL_sub` (emissions of a prefix lie in `{u₀} ∪ ⋃_{strict prefixes} N[v_r]`),
  **`trialSub_C`**: L8's `TrialSub` for the angle family of an admissible prior with `b(D) ≤ V + 94S`
  (Glue `trialSub_sysOf`; this discharges Glue's `hcost`).
* **`nzStop_le_ind`** (classification of nonzero stops, B3 S8.12/S8.13): at a first stop of
  `hstop (baseCmp c n B)` for the pair `(Y^{D₁}, Y^{D₂})` with `D₁ ⊆ D₂`, `D₁ ⊆ B ⊆ D₁ ∪ T`, the
  angles can only differ if the row hits `T` before `D₁` or is a cutoff row.

## Deviations
None (the constants `6S`, `94S` are this lane's bookkeeping of B3's H-range).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift Transport Sec8

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Hereditary stops -/

lemma hstop_true_iff {B : List (Fin d) → Prop} {y : List (Fin d)} :
    hstop B y = true ↔ ∃ k ≤ y.length, B (y.take k) := by
  unfold hstop hered; simp

lemma hstop_false_iff {B : List (Fin d) → Prop} {y : List (Fin d)} :
    hstop B y = false ↔ ∀ k ≤ y.length, ¬ B (y.take k) := by
  unfold hstop hered; simp

lemma hstop_of_base {B : List (Fin d) → Prop} {y : List (Fin d)} (h : B y) : hstop B y = true :=
  hstop_true_iff.mpr ⟨y.length, le_rfl, by simpa using h⟩

lemma hstop_her {B : List (Fin d) → Prop} {y : List (Fin d)} (i : Fin d)
    (h : hstop B y = true) : hstop B (y ++ [i]) = true := by
  obtain ⟨k, hk, hB⟩ := hstop_true_iff.mp h
  refine hstop_true_iff.mpr ⟨k, by simp; omega, ?_⟩
  rwa [List.take_append_of_le_length hk]

lemma hstop_mono {B B' : List (Fin d) → Prop} (h : ∀ y, B y → B' y) {y : List (Fin d)}
    (hy : hstop B y = true) : hstop B' y = true := by
  obtain ⟨k, hk, hB⟩ := hstop_true_iff.mp hy
  exact hstop_true_iff.mpr ⟨k, hk, h _ hB⟩

/-! ### Rows -/

section Rows

variable (P : PortNumbering G d) (st : HState V d)

lemma rowV_eq_some {y : List (Fin d)} {v : V} :
    rowV P st y = some v ↔ ∃ s, runL P st y = some s ∧ s.x = v := by
  unfold rowV; simp [Option.map_eq_some_iff]

lemma VIn_iff {B : Finset V} {y : List (Fin d)} :
    VIn P st B y ↔ ∃ s, runL P st y = some s ∧ s.x ∈ B := by
  unfold VIn
  constructor
  · rintro ⟨v, hv, hB⟩
    obtain ⟨s, hs, rfl⟩ := (rowV_eq_some P st).mp hv
    exact ⟨s, hs, hB⟩
  · rintro ⟨s, hs, hB⟩
    exact ⟨s.x, (rowV_eq_some P st).mpr ⟨s, hs, rfl⟩, hB⟩

lemma VIn_mono {B B' : Finset V} (h : B ⊆ B') {y : List (Fin d)} (hy : VIn P st B y) :
    VIn P st B' y := by
  obtain ⟨v, hv, hB⟩ := hy; exact ⟨v, hv, h hB⟩

/-- Live rows of a good start have length `< |V|`. -/
lemma length_lt_of_live (hst : P.Good st) {y : List (Fin d)} {s : HState V d}
    (hy : runL P st y = some s) : y.length < Fintype.card V := by
  have h1 : runL P st (List.ofFn y.get) = some s := by rwa [List.ofFn_get]
  rw [runL_ofFn] at h1
  exact lt_of_lt_of_le (P.runF_lt_card hst h1) (card_le_univ _)

/-- Rows of length `≥ |V|` are dead. -/
lemma dead_of_length (hst : P.Good st) {y : List (Fin d)} (hy : Fintype.card V ≤ y.length) :
    Dead P st y := by
  unfold Dead
  rcases h : runL P st y with _ | s
  · rfl
  · exact absurd (length_lt_of_live P st hst h) (by omega)

end Rows

/-! ### Angles at deleted and dead rows -/

section Zero

variable (P : PortNumbering G d) {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (st : HState V d)
  (keep : List (Fin d) → Bool) (sl : ℕ)

lemma Yfam_zero_of_mem {D : Finset V} {y : List (Fin d)} {s : HState V d}
    (hs : runL P st y = some s) (hx : s.x ∈ D) : Yfam P Dw st D keep sl y = 0 := by
  funext a
  simp only [Yfam, angL, hs, Pi.zero_apply]
  split_ifs
  · simp only [hcAngle]
    rw [if_neg]
    simp [hx]
  · rfl

lemma Yfam_zero_of_dead {D : Finset V} {y : List (Fin d)} (hs : runL P st y = none) :
    Yfam P Dw st D keep sl y = 0 := by
  funext a
  simp only [Yfam, angL, hs, Pi.zero_apply]
  split_ifs <;> rfl

/-- **Classification of nonzero stops** (B3 S8.12, S8.13): at a first stop of the base rule
`baseCmp c n B` (all strict prefixes unstopped), the pair `(Y^{D₁}, Y^{D₂})`, `D₁ ⊆ D₂`,
`D₁ ⊆ B ⊆ D₁ ∪ T`, can only differ if the row hits `T` before `D₁` or is a cutoff row; this holds
for every continuation `x`. -/
theorem nzStop_le_ind (hst : P.Good st) {Sst : Finset V} {n : ℕ} (hn : Fintype.card V ≤ n) {c : ℝ}
    {D₁ D₂ B T : Finset V} (h12 : D₁ ⊆ D₂) (h1B : D₁ ⊆ B) (hBT : B ⊆ D₁ ∪ T)
    (stop : List (Fin d) → Bool) {r : List (Fin d)}
    (hpre : ∀ k < r.length, ¬ baseCmp P st Sst c n B (r.take k))
    (hr : baseCmp P st Sst c n B r) (x : List (Fin d)) :
    nzStop (cmpOf P Dw st D₁ D₂ keep stop sl) r ≤
      ind (Hit P st T D₁ (r ++ x) ∨ Cut P st Sst c (r ++ x)) := by
  have hind0 : 0 ≤ ind (Hit P st T D₁ (r ++ x) ∨ Cut P st Sst c (r ++ x)) := by
    unfold ind; split_ifs <;> norm_num
  unfold nzStop
  split_ifs with hYY
  · exact hind0
  -- the angles differ: the row is live and its vertex is not in `D₁`
  rcases hs : runL P st r with _ | s
  · exact absurd (by
      simp only [cmpOf, Yfam_zero_of_dead P Dw st keep sl hs]) hYY
  have hx1 : s.x ∉ D₁ := fun hx => hYY (by
    simp only [cmpOf, Yfam_zero_of_mem P Dw st keep sl hs hx,
      Yfam_zero_of_mem P Dw st keep sl hs (h12 hx)])
  have htake : (r ++ x).take r.length = r := by simp
  have hgoal : Hit P st T D₁ (r ++ x) ∨ Cut P st Sst c (r ++ x) := by
    rcases hr with hD | hV | hC | hL
    · exact absurd hD (by unfold Dead; rw [hs]; simp)
    · obtain ⟨s', hs', hB⟩ := (VIn_iff P st).mp hV
      rw [hs] at hs'; cases hs'
      have hT : s.x ∈ T := by
        rcases mem_union.mp (hBT hB) with h | h
        · exact absurd h hx1
        · exact h
      left
      refine ⟨r.length, by simp, ?_, fun k' hk' => ?_⟩
      · rw [htake]; exact (VIn_iff P st).mpr ⟨s, hs, hT⟩
      · rw [List.take_append_of_le_length hk']
        rcases lt_or_eq_of_le hk' with hk' | rfl
        · intro hV'
          exact hpre k' hk' (Or.inr (Or.inl (VIn_mono P st h1B hV')))
        · rw [List.take_length]
          intro hV'
          obtain ⟨s'', hs'', h1⟩ := (VIn_iff P st).mp hV'
          rw [hs] at hs''; cases hs''
          exact hx1 h1
    · right
      refine ⟨r.length, by simp, ?_, ?_⟩
      · rw [htake]; simp [rowV, hs]
      · rw [htake]; exact hC
    · exact absurd (length_lt_of_live P st hst hs) (by omega)
  unfold ind; rw [if_pos hgoal]

/-- Row-level classification of nonzero stops: at a base stop of `baseCmp c n B`, `B ⊆ D₁ ∪ T`,
`D₁ ⊆ D₂`, the angles can only differ at a live row whose vertex avoids `D₁` and is in `T` or is a
cutoff row. -/
theorem nzStop_cases (hst : P.Good st) {Sst : Finset V} {n : ℕ} (hn : Fintype.card V ≤ n) {c : ℝ}
    {D₁ D₂ B T : Finset V} (h12 : D₁ ⊆ D₂) (hBT : B ⊆ D₁ ∪ T)
    (stop : List (Fin d) → Bool) {r : List (Fin d)}
    (hr : baseCmp P st Sst c n B r) (hnz : nzStop (cmpOf P Dw st D₁ D₂ keep stop sl) r ≠ 0) :
    ∃ s, runL P st r = some s ∧ s.x ∉ D₁ ∧ (s.x ∈ T ∨ CutAt P st Sst c r) := by
  unfold nzStop at hnz
  split_ifs at hnz with hYY
  · exact absurd rfl hnz
  rcases hs : runL P st r with _ | s
  · exact absurd (by simp only [cmpOf, Yfam_zero_of_dead P Dw st keep sl hs]) hYY
  have hx1 : s.x ∉ D₁ := fun hx => hYY (by
    simp only [cmpOf, Yfam_zero_of_mem P Dw st keep sl hs hx,
      Yfam_zero_of_mem P Dw st keep sl hs (h12 hx)])
  refine ⟨s, rfl, hx1, ?_⟩
  rcases hr with hD | hV | hC | hL
  · exact absurd hD (by unfold Dead; rw [hs]; simp)
  · obtain ⟨s', hs', hB⟩ := (VIn_iff P st).mp hV
    rw [hs] at hs'; cases hs'
    rcases mem_union.mp (hBT hB) with h | h
    · exact absurd h hx1
    · exact Or.inl h
  · exact Or.inr hC
  · exact absurd (length_lt_of_live P st hst hs) (by omega)

end Zero

/-! ### Events determined at a row -/

section RowEvents

variable (P : PortNumbering G d) (st : HState V d)

/-- A row hitting `T` (avoiding `B` up to it) makes `Hit T B` hold for every continuation. -/
lemma hit_of_row {T B : Finset V} {r : List (Fin d)} {s : HState V d}
    (hpre : ∀ k < r.length, ¬ VIn P st B (r.take k)) (hs : runL P st r = some s) (hT : s.x ∈ T)
    (hB : s.x ∉ B) (x : List (Fin d)) : Hit P st T B (r ++ x) := by
  refine ⟨r.length, by simp, ?_, fun k' hk' => ?_⟩
  · rw [List.take_left']
    · exact (VIn_iff P st).mpr ⟨s, hs, hT⟩
    · rfl
  · rw [List.take_append_of_le_length hk']
    rcases lt_or_eq_of_le hk' with hk' | rfl
    · exact hpre k' hk'
    · rw [List.take_length]
      intro hV
      obtain ⟨s', hs', h1⟩ := (VIn_iff P st).mp hV
      rw [hs] at hs'; cases hs'
      exact hB h1

/-- A live cutoff row makes `Cut c` hold for every continuation. -/
lemma cut_of_row {Sst : Finset V} {c : ℝ} {r : List (Fin d)} {s : HState V d}
    (hs : runL P st r = some s) (hC : CutAt P st Sst c r) (x : List (Fin d)) :
    Cut P st Sst c (r ++ x) := by
  refine ⟨r.length, by simp, ?_, ?_⟩
  · rw [List.take_left']
    · simp [rowV, hs]
    · rfl
  · rw [List.take_left']
    · exact hC
    · rfl

end RowEvents

/-! ### Setting-C hypotheses for the comparisons -/

section Cmp

variable (P : PortNumbering G d) {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : κ → Type}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (st : HState V d)
  (Sst : Finset V) (S : ℝ)

lemma CutAt_mono {c c' : ℝ} (hcc : c ≤ c') {y : List (Fin d)} (h : CutAt P st Sst c' y) :
    CutAt P st Sst c y := fun hA => h (hA.mono (fun _ => le_rfl) hcc)

/-- **`CmpHyp` for the concrete comparisons** (Glue `cmpHyp_of`): every unstopped row is live,
its vertex avoids both priors, and no prefix (incl. itself) has cost `> 6S`. -/
theorem cmpHyp_C (hd : 2 ≤ d) (hst : P.Good st) (D₁ D₂ : Finset V) (stop : List (Fin d) → Bool)
    (sl : ℕ)
    (hstop : ∀ p, stop p = false → ¬ Dead P st p ∧ ¬ VIn P st (D₁ ∪ D₂) p ∧
      ∀ k ≤ p.length, ¬ CutAt P st Sst (6 * S) (p.take k)) :
    CmpHyp (cmpOf P Dw st D₁ D₂ (keepC P st Sst S) stop sl) := by
  refine cmpHyp_of P hd Dw hst D₁ D₂ _ stop sl fun p hp => ?_
  obtain ⟨hdead, hV, hcut⟩ := hstop p hp
  refine ⟨?_, fun i => ?_, ?_⟩
  · unfold keepC; simp only [decide_eq_true_eq]
    exact fun k hk => hcut k hk.le
  · unfold keepC; simp only [decide_eq_true_eq]
    intro k hk
    have hk' : k ≤ p.length := by simp at hk; omega
    rw [List.take_append_of_le_length hk']
    exact hcut k hk'
  · rcases hs : runL P st p with _ | s
    · exact absurd hs hdead
    · refine ⟨s, rfl, fun h => hV ?_, fun h => hV ?_⟩
      · exact (VIn_iff P st).mpr ⟨s, hs, mem_union_left _ h⟩
      · exact (VIn_iff P st).mpr ⟨s, hs, mem_union_right _ h⟩

/-- Unstopped rows of a hereditary base stop `baseCmp c n B ∨ Q` with `c ≤ 6S`. -/
lemma hstop_baseCmp_false {c : ℝ} (hc : c ≤ 6 * S) {n : ℕ} {B : Finset V}
    {Q : List (Fin d) → Prop} {p : List (Fin d)}
    (hp : hstop (fun r => baseCmp P st Sst c n B r ∨ Q r) p = false) :
    ¬ Dead P st p ∧ ¬ VIn P st B p ∧ ∀ k ≤ p.length, ¬ CutAt P st Sst (6 * S) (p.take k) := by
  have h := hstop_false_iff.mp hp
  have hp' := h p.length le_rfl
  rw [List.take_length] at hp'
  refine ⟨fun hD => hp' (Or.inl (Or.inl hD)), fun hV => hp' (Or.inl (Or.inr (Or.inl hV))),
    fun k hk hC => h k hk (Or.inl (Or.inr (Or.inr (Or.inl (CutAt_mono P st Sst hc hC)))))⟩

end Cmp

/-! ### Emissions along a prefix and admissibility of the kept rows -/

section Trial

variable (P : PortNumbering G d)

/-- One departure erases only the departing vertex and some of its neighbours. -/
lemma child_sdiff_sub {s c : HState V d} {k : Fin d} (h : P.child s k = some c) :
    s.S \ c.S ⊆ HardCore.Geometry.nbhd G s.x := by
  obtain ⟨-, -, hS⟩ := Join.child_eq_some (P := P) h
  rw [hS]
  intro a ha
  obtain ⟨haS, hnot⟩ := mem_sdiff.mp ha
  unfold HardCore.Geometry.nbhd
  rw [mem_insert, SimpleGraph.mem_neighborFinset]
  by_cases hax : a = s.x
  · exact Or.inl hax
  · right
    have : a ∈ (((P.slots s).take k).filterMap id).toFinset := by
      by_contra hc
      exact hnot (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hax, haS⟩, hc⟩)
    have h2 : a ∈ ((P.slots s).filterMap id).toFinset := by
      simp only [List.mem_toFinset, List.mem_filterMap, id] at this ⊢
      obtain ⟨o, ho, hoa⟩ := this
      exact ⟨o, List.mem_of_mem_take ho, hoa⟩
    obtain ⟨k', hk⟩ := (P.mem_slots_somes s a).mp h2
    exact Join.adj_of_slotNbr (P := P) hk

lemma rowV_take_mem_rowList (st : HState V d) {q : List (Fin d)} {k : ℕ} (hk : k ≤ q.length)
    {v : V} (hv : rowV P st (q.take k) = some v) : v ∈ rowList P st q := by
  unfold rowList
  exact List.mem_filterMap.mpr ⟨k, List.mem_range.mpr (by omega), hv⟩

lemma one_le_nbW_of_mem {l : List V} {v z : V} (hv : v ∈ l)
    (hz : z ∈ HardCore.Geometry.nbhd G v) : 1 ≤ Geom.nbW G l z := by
  unfold Geom.nbW
  have : 0 < l.countP (fun w => decide (z ∈ HardCore.Geometry.nbhd G w)) :=
    List.countP_pos_iff.mpr ⟨v, hv, by simpa using hz⟩
  exact_mod_cast this

/-- **Emissions of a prefix**: every vertex of `S_*` not alive after the prefix `q` is the initial
predecessor `u₀` or lies in the closed neighbourhood of a strict-prefix row. -/
theorem sdiff_runL_sub {Sst : Finset V} {st : HState V d} {u₀ : V} (hS : st.S = Sst.erase u₀) :
    ∀ (q : List (Fin d)) {sq : HState V d}, runL P st q = some sq → ∀ z ∈ Sst \ sq.S,
      z = u₀ ∨ ∃ k < q.length, ∃ v, rowV P st (q.take k) = some v ∧
        z ∈ HardCore.Geometry.nbhd G v := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro sq hsq z hz
    simp only [runL_nil, Option.some.injEq] at hsq
    subst hsq
    rw [hS] at hz
    obtain ⟨hz1, hz2⟩ := mem_sdiff.mp hz
    left; by_contra h; exact hz2 (mem_erase.mpr ⟨h, hz1⟩)
  | append_singleton q i ih =>
    intro sq' hsq' z hz
    rw [runL_append] at hsq'
    rcases hq : runL P st q with _ | sq
    · rw [hq] at hsq'; cases hsq'
    rw [hq, Option.bind_some] at hsq'
    have hc : P.child sq i = some sq' := by
      rw [runL_cons] at hsq'
      rcases h : P.child sq i with _ | c
      · rw [h] at hsq'; cases hsq'
      · rw [h, Option.bind_some, runL_nil] at hsq'; rw [hsq']
    by_cases hzq : z ∈ sq.S
    · right
      refine ⟨q.length, by simp, sq.x, ?_, child_sdiff_sub P hc (mem_sdiff.mpr
        ⟨hzq, (mem_sdiff.mp hz).2⟩)⟩
      rw [List.take_left']
      · simp [rowV, hq]
      · rfl
    · rcases ih hq z (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, hzq⟩) with h | ⟨k, hk, v, hv, hzv⟩
      · exact Or.inl h
      · right
        refine ⟨k, by simp; omega, v, ?_, hzv⟩
        rwa [List.take_append_of_le_length hk.le]

variable {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ} {σw : Fin m → Dart V d} {qw : Fin m → V}
  {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- The cost of a prior enlarged by the emissions of a kept prefix (Glue's `hcost`). -/
theorem cost_kept {st : HState V d} {u₀ : V} (hdir : DirStart P Sst st u₀) {D : Finset V}
    (hu₀ : u₀ ∈ D) {S Vb : ℝ} (hS : 0 ≤ S) (hD : AccLe G d Sst (indS D) (Vb + 94 * S))
    (q : List (Fin d)) {sq : HState V d} (hk : keepC P st Sst S q = true)
    (hq : runL P st q = some sq) :
    AccLe G d Sst (indS (D ∪ (Sst \ sq.S))) (Vb + 100 * S) := by
  have hkq : ∀ k < q.length, ¬ CutAt P st Sst (6 * S) (q.take k) := by
    unfold keepC at hk; simpa using hk
  rcases Nat.eq_zero_or_pos q.length with h0 | hpos
  · -- the empty prefix: only the initial predecessor is not alive
    have hq0 : q = [] := List.eq_nil_of_length_eq_zero h0
    subst hq0
    refine hD.mono (fun z => ?_) (by linarith)
    unfold indS
    by_cases hz : z ∈ D ∪ (Sst \ sq.S)
    · rw [if_pos hz]
      rcases mem_union.mp hz with h | h
      · rw [if_pos h]
      · rcases sdiff_runL_sub P hdir.2.2 [] hq z h with rfl | ⟨k, hk, _⟩
        · rw [if_pos hu₀]
        · simp at hk
    · rw [if_neg hz]; split_ifs <;> norm_num
  · -- the parent row has cost `≤ 6S`
    have hpar : AccLe G d Sst (Geom.nbW G (rowList P st (q.take (q.length - 1)))) (6 * S) := by
      have := hkq (q.length - 1) (by omega)
      unfold CutAt at this; exact not_not.mp this
    refine (hD.add hpar).mono (fun z => ?_) (by linarith)
    have hnb0 : 0 ≤ Geom.nbW G (rowList P st (q.take (q.length - 1))) z := by
      unfold Geom.nbW; positivity
    unfold indS
    by_cases hz : z ∈ D ∪ (Sst \ sq.S)
    · rw [if_pos hz]
      rcases mem_union.mp hz with h | h
      · rw [if_pos h]; linarith
      · rcases sdiff_runL_sub P hdir.2.2 q hq z h with rfl | ⟨k, hk, v, hv, hzv⟩
        · rw [if_pos hu₀]; linarith
        · have hmem : v ∈ rowList P st (q.take (q.length - 1)) := by
            refine rowV_take_mem_rowList P st (k := k) (by simp; omega) ?_
            rwa [List.take_take, min_eq_left (by omega)]
          have := one_le_nbW_of_mem hmem hzv
          split_ifs <;> linarith
    · rw [if_neg hz]; split_ifs <;> linarith

/-- **`TrialSub` for the concrete angle families** (Glue `trialSub_sysOf` with `hcost` from
`cost_kept`): an admissible prior `D` (containing the initial predecessor and the word
predecessors) of cost `b(D) ≤ V_b + 94S`. -/
theorem trialSub_C {α S Vb β : ℝ} (hα : 0 < α) (sl : ℕ) (hS : 0 ≤ S)
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S sl Vb β) {st : HState V d} {u₀ : V}
    (hdir : DirStart P Sst st u₀) {D : Finset V} (hu₀ : u₀ ∈ D) (hq : ∀ j, qw j ∈ D)
    (hD : AccLe G d Sst (indS D) (Vb + 94 * S)) :
    TrialSub (liftSysL6 (rhoS_pos ρ) sl hα)
      (Yfam P (sysOf P Sst ℓ σw qw ρ).Dw st D (keepC P st Sst S) sl) β := by
  refine trialSub_sysOf P Sst hα sl hT ⟨⟨u₀, hdir, hu₀⟩, hq⟩ _ (fun q r h => ?_)
    (fun q sq hk hsq => cost_kept P hdir hu₀ hS hD q hk hsq)
  unfold keepC at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  intro k hk
  have := h k (by simp; omega)
  rwa [List.take_append_of_le_length (by omega)] at this

end Trial

end CriticalCounting.Walks.Prop31.Concrete8
