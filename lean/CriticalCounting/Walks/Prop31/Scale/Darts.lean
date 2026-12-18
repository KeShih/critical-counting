import CriticalCounting.Walks.Prop31.Top.Nominal

/-!
# Walks/Prop31/Scale/Darts: the erasure form of the ordered deletion rule (B1 S1–S3, P4)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2 and §3
"Histories" (`paper/critical-counting-walks.tex`):

> At each step choose uniformly one of the `d` ordered nonreverse slots, including missing slots.
> Erase the departing vertex and all earlier physical neighbors. A missing edge or an unavailable
> arrival kills the history.

and §4 "Restoring legality": "a virtual readout on their union of erasures, adding all fixed
predecessors".  Blueprint `B1-sec4.md`, §1.3 and statements S1–S3, precision item P4.

## Formalization

* `drt P β v j`: the nominal darts of the letter word `v` from an arbitrary start
  `β : Option (Dart V d)` (`none` = the dummy, absorbing); positions beyond the length repeat the
  endpoint; `dEnd` is the endpoint.  `ndart_eq_drt`: L1's `ndart` is `drt` from the query dart.
  `drt_shift`: darts of a sub-block of a word are the darts of the block from the dart at its start.
* `er P β k`: the erasure of the departure through slot `k` from `β = (x, ι)`: the vertex `x` and
  its neighbours on the earlier slots.  It does not depend on the alive set.
* `stepEr`, `erUp P β v j` (erasures of the first `j` steps), `wErase` (all erasures of the word).
* `Live P S β v`: every arrival is present, lies in `S` and is not erased by the steps so far.
* **S1** `childSet_eq`: `childSet s k = s.S \ er (s.x, s.inc) k`; `runF_isSome_iff`,
  `runF_of_live`: `runF ⟨S, x, ι⟩ ℓ v` is live iff `Live S (some (x, ι)) v`, and then it is the
  state `⟨S \ wErase, endpoint⟩`.
* **S2** `Live.mono`: liveness is monotone in the alive set.
* **S3** `rd_eq_readSet`: on live words the readout `rd` is `readSet` of the erasure set
  `{u₀} ∪ wErase` at the terminal dart, for the current set `S_* = S₀ ∪ {u₀}`.
* **P4** `hcAngle_mem`, `angTuple_mem_realBox`, `norm_readSet_le`: every virtual angle tuple lies
  in the box `[0, A₀]^d`, so `|readSet| ≤ 1` whenever `|f| ≤ 1` on a set containing the box.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### Nominal darts from an arbitrary start -/

/-- The nominal darts of the letter word `v` from the start `β`; positions beyond the length
repeat the endpoint. -/
def drt (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) : ℕ → Option (Dart V d)
  | 0 => β
  | j + 1 => if h : j < ℓ then nstep P (drt β v j) (v ⟨j, h⟩) else drt β v j

/-- The endpoint of the word. -/
def dEnd (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) : Option (Dart V d) := drt P β v ℓ

section drt

variable {ℓ : ℕ} (β : Option (Dart V d)) (v : Word d ℓ)

@[simp] lemma drt_zero : drt P β v 0 = β := rfl

lemma drt_succ {j : ℕ} (h : j < ℓ) : drt P β v (j + 1) = nstep P (drt P β v j) (v ⟨j, h⟩) := by
  simp only [drt, dif_pos h]

lemma drt_succ_of_le {j : ℕ} (h : ℓ ≤ j) : drt P β v (j + 1) = drt P β v j := by
  simp only [drt, dif_neg (not_lt.2 h)]

lemma drt_none (j : ℕ) : drt P none v j = none := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : j < ℓ
    · rw [drt_succ P none v h, ih]; rfl
    · rw [drt_succ_of_le P none v (not_lt.1 h), ih]

/-- The dummy is absorbing. -/
lemma drt_eq_none_mono {i : ℕ} (h : drt P β v i = none) : ∀ j, i ≤ j → drt P β v j = none := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    by_cases hj : j < ℓ
    · rw [drt_succ P β v hj, ih]; rfl
    · rw [drt_succ_of_le P β v (not_lt.1 hj), ih]

lemma drt_of_le {j : ℕ} (h : ℓ ≤ j) : drt P β v j = dEnd P β v := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [drt_succ_of_le P β v hj, ih]

end drt

/-- The darts up to position `j` only depend on the letters before `j`. -/
lemma drt_congr (β : Option (Dart V d)) {ℓ ℓ' : ℕ} {v : Word d ℓ} {v' : Word d ℓ'} (j : ℕ) :
    j ≤ ℓ → j ≤ ℓ' → (∀ i (h : i < ℓ) (h' : i < ℓ'), i < j → v ⟨i, h⟩ = v' ⟨i, h'⟩) →
      drt P β v j = drt P β v' j := by
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro h1 h2 h
    rw [drt_succ P β v (by omega), drt_succ P β v' (by omega),
      ih (by omega) (by omega) (fun i hi hi' hij => h i hi hi' (by omega)),
      h j (by omega) (by omega) (by omega)]

/-- Darts of a sub-block: if `v` reads the letters of `w` at the positions `p, …, p + ℓ − 1`, then
the dart of `w` at `p + i` is the dart of `v` at `i` from the dart of `w` at `p`. -/
lemma drt_shift (β : Option (Dart V d)) {t ℓ p : ℕ} (w : Word d t) (v : Word d ℓ)
    (hp : p + ℓ ≤ t) (hv : ∀ i (h : i < ℓ), v ⟨i, h⟩ = w ⟨p + i, by omega⟩) (i : ℕ) :
    i ≤ ℓ → drt P β w (p + i) = drt P (drt P β w p) v i := by
  induction i with
  | zero => intro; rfl
  | succ i ih =>
    intro hi
    rw [← add_assoc, drt_succ P β w (by omega), drt_succ P _ v (by omega), ih (by omega),
      hv i (by omega)]

/-- L1's nominal darts of the query are `drt` from the query dart. -/
lemma ndart_eq_drt (st : HState V d) {t : ℕ} (w : Word d t) (j : ℕ) :
    ndart P st w j = drt P (some (st.x, st.inc)) w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : j < t
    · rw [ndart_succ P st w j h, drt_succ P _ w h, ih]
    · rw [ndart_succ_of_ge P st w j (not_lt.1 h), drt_succ_of_le P _ w (not_lt.1 h), ih]

/-! ### Erasures -/

/-- The erasure of the departure through slot `k` from the dart `β = (x, ι)`: the departing
vertex `x` and its neighbours on the earlier slots. -/
def er (β : Dart V d) (k : Fin d) : Finset V :=
  insert β.1 ((univ.filter fun k' : Fin d => k' < k).biUnion
    fun k' => (P.nbr β.1 (β.2.succAbove k')).toFinset)

/-- Erasure of a departure from an optional dart (nothing from the dummy). -/
def erO : Option (Dart V d) → Fin d → Finset V
  | none, _ => ∅
  | some β, k => er P β k

/-- The erasure of step `i` of the word (empty beyond its length). -/
def stepEr (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) (i : ℕ) : Finset V :=
  if h : i < ℓ then erO P (drt P β v i) (v ⟨i, h⟩) else ∅

/-- Erasures of the first `j` steps. -/
def erUp (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) (j : ℕ) : Finset V :=
  (range j).biUnion (stepEr P β v)

/-- All erasures of the word. -/
def wErase (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) : Finset V := erUp P β v ℓ

lemma mem_er_self (β : Dart V d) (k : Fin d) : β.1 ∈ er P β k := mem_insert_self _ _

lemma mem_er {β : Dart V d} {k : Fin d} {y : V} :
    y ∈ er P β k ↔ y = β.1 ∨ ∃ k' : Fin d, k' < k ∧ P.nbr β.1 (β.2.succAbove k') = some y := by
  simp [er, Option.mem_toFinset]

lemma card_er_le (β : Dart V d) (k : Fin d) : (er P β k).card ≤ d := by
  unfold er
  refine (card_insert_le _ _).trans ?_
  have h1 : ((univ.filter fun k' : Fin d => k' < k).biUnion
      fun k' => (P.nbr β.1 (β.2.succAbove k')).toFinset).card ≤
      (univ.filter fun k' : Fin d => k' < k).card := by
    refine card_biUnion_le.trans ?_
    calc ∑ k' ∈ univ.filter fun k' : Fin d => k' < k, (P.nbr β.1 (β.2.succAbove k')).toFinset.card
        ≤ ∑ _k' ∈ univ.filter fun k' : Fin d => k' < k, 1 := by
          refine sum_le_sum fun k' _ => ?_
          rcases P.nbr β.1 (β.2.succAbove k') with _ | y <;> simp
      _ = _ := by simp
  have h2 : (univ.filter fun k' : Fin d => k' < k).card ≤ k := by
    have : (univ.filter fun k' : Fin d => k' < k) = Finset.Iio k := by ext; simp
    rw [this, Fin.card_Iio]
  have := k.isLt
  omega

lemma stepEr_of_lt (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) {i : ℕ} (h : i < ℓ) :
    stepEr P β v i = erO P (drt P β v i) (v ⟨i, h⟩) := by
  simp only [stepEr, dif_pos h]

lemma erUp_zero (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) : erUp P β v 0 = ∅ := by
  simp [erUp]

lemma erUp_succ (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) (j : ℕ) :
    erUp P β v (j + 1) = erUp P β v j ∪ stepEr P β v j := by
  simp only [erUp, range_add_one, biUnion_insert]
  exact union_comm _ _

lemma mem_erUp {β : Option (Dart V d)} {ℓ : ℕ} {v : Word d ℓ} {j : ℕ} {y : V} :
    y ∈ erUp P β v j ↔ ∃ i, i < j ∧ y ∈ stepEr P β v i := by
  simp [erUp]

lemma erUp_mono (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) {j j' : ℕ} (h : j ≤ j') :
    erUp P β v j ⊆ erUp P β v j' := fun y hy => by
  obtain ⟨i, hi, hy⟩ := (mem_erUp P).1 hy
  exact (mem_erUp P).2 ⟨i, by omega, hy⟩

/-- The step erasures up to `j` only depend on the letters before `j`. -/
lemma stepEr_congr (β : Option (Dart V d)) {ℓ ℓ' : ℕ} {v : Word d ℓ} {v' : Word d ℓ'} {j : ℕ}
    (h1 : j ≤ ℓ) (h2 : j ≤ ℓ')
    (h : ∀ i (h : i < ℓ) (h' : i < ℓ'), i < j → v ⟨i, h⟩ = v' ⟨i, h'⟩) {i : ℕ} (hi : i < j) :
    stepEr P β v i = stepEr P β v' i := by
  rw [stepEr_of_lt P β v (by omega), stepEr_of_lt P β v' (by omega),
    drt_congr P β i (by omega) (by omega) (fun i' hi1 hi2 _ => h i' hi1 hi2 (by omega)),
    h i (by omega) (by omega) hi]

lemma erUp_congr (β : Option (Dart V d)) {ℓ ℓ' : ℕ} {v : Word d ℓ} {v' : Word d ℓ'} {j : ℕ}
    (h1 : j ≤ ℓ) (h2 : j ≤ ℓ')
    (h : ∀ i (h : i < ℓ) (h' : i < ℓ'), i < j → v ⟨i, h⟩ = v' ⟨i, h'⟩) :
    erUp P β v j = erUp P β v' j :=
  biUnion_congr rfl fun i hi => stepEr_congr P β h1 h2 h (mem_range.1 hi)

/-- Step erasures of a sub-block. -/
lemma stepEr_shift (β : Option (Dart V d)) {t ℓ p : ℕ} (w : Word d t) (v : Word d ℓ)
    (hp : p + ℓ ≤ t) (hv : ∀ i (h : i < ℓ), v ⟨i, h⟩ = w ⟨p + i, by omega⟩) {i : ℕ} (hi : i < ℓ) :
    stepEr P β w (p + i) = stepEr P (drt P β w p) v i := by
  rw [stepEr_of_lt P β w (by omega), stepEr_of_lt P _ v hi, drt_shift P β w v hp hv i hi.le,
    hv i hi]

/-! ### Liveness -/

/-- Liveness from the alive set `S`: every arrival is present, lies in `S`, and is not erased by
the steps up to its own departure. -/
def Live (S : Finset V) (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) : Prop :=
  ∀ i, i < ℓ → ∃ y : Dart V d, drt P β v (i + 1) = some y ∧ y.1 ∈ S ∧ y.1 ∉ erUp P β v (i + 1)

/-- **S2**: liveness is monotone in the alive set. -/
lemma Live.mono {S S' : Finset V} (hS : S ⊆ S') {β : Option (Dart V d)} {ℓ : ℕ} {v : Word d ℓ}
    (h : Live P S β v) : Live P S' β v := fun i hi =>
  let ⟨y, h1, h2, h3⟩ := h i hi
  ⟨y, h1, hS h2, h3⟩

lemma Live.drt_isSome {S : Finset V} {x : Dart V d} {ℓ : ℕ} {v : Word d ℓ}
    (h : Live P S (some x) v) (j : ℕ) : (drt P (some x) v j).isSome := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · by_cases hjl : j ≤ ℓ
    · obtain ⟨y, hy, -⟩ := h (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hy
      rw [hy]; rfl
    · rw [drt_of_le P _ v (by omega)]
      rcases Nat.eq_zero_or_pos ℓ with h0 | hl
      · subst h0; rfl
      · obtain ⟨y, hy, -⟩ := h (ℓ - 1) (by omega)
        rw [show ℓ - 1 + 1 = ℓ by omega] at hy
        unfold dEnd; rw [hy]; rfl

/-! ### S1: the ordered deletion rule in erasure form -/

lemma mem_take_slots (s : HState V d) (k : Fin d) (y : V) :
    y ∈ (((P.slots s).take k).filterMap id).toFinset ↔
      ∃ k' : Fin d, k' < k ∧ P.slotNbr s k' = some y := by
  simp only [List.mem_toFinset, List.mem_filterMap, id, PortNumbering.slots]
  constructor
  · rintro ⟨a, ha, hay⟩
    obtain ⟨j, hj, hja⟩ := List.mem_take_iff_getElem.1 ha
    simp only [List.length_ofFn] at hj
    refine ⟨⟨j, by omega⟩, Fin.mk_lt_of_lt_val (by omega), ?_⟩
    rw [← hja, List.getElem_ofFn] at hay
    simpa using hay
  · rintro ⟨k', hk', hy⟩
    refine ⟨P.slotNbr s k', List.mem_take_iff_getElem.2 ⟨k', ?_, ?_⟩, hy⟩
    · simp only [List.length_ofFn]; exact lt_min hk' k'.isLt
    · rw [List.getElem_ofFn]

/-- **S1(a)**: the alive set of a child is the alive set minus the erasure of the departure. -/
theorem childSet_eq (s : HState V d) (k : Fin d) :
    P.childSet s k = s.S \ er P (s.x, s.inc) k := by
  ext y
  simp only [PortNumbering.childSet, mem_sdiff, mem_erase, mem_take_slots, mem_er,
    PortNumbering.slotNbr]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, by rintro (h | h); exacts [h1 h, h3 h]⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨fun h => h3 (Or.inl h), h2⟩, fun h => h3 (Or.inr h)⟩

/-- **S1(a)**: the child in erasure form. -/
theorem child_eq (s : HState V d) (k : Fin d) :
    P.child s k = (P.nbr s.x (s.inc.succAbove k)).bind fun c =>
      if c ∈ s.S \ er P (s.x, s.inc) k then
        some ⟨s.S \ er P (s.x, s.inc) k, c, P.backPort c s.x⟩ else none := by
  simp only [PortNumbering.child, PortNumbering.slotNbr, childSet_eq]

/-- **S1(b)**, both directions at once. -/
theorem runF_spec (S : Finset V) (x : V) (ι : Fin (d + 1)) (ℓ : ℕ) (v : Word d ℓ) :
    (Live P S (some (x, ι)) v →
      P.runF ⟨S, x, ι⟩ ℓ v = (drt P (some (x, ι)) v ℓ).map
        fun β => (⟨S \ wErase P (some (x, ι)) v, β.1, β.2⟩ : HState V d)) ∧
    (¬ Live P S (some (x, ι)) v → P.runF ⟨S, x, ι⟩ ℓ v = none) := by
  induction ℓ with
  | zero =>
    refine ⟨fun _ => ?_, fun h => absurd (fun i hi => absurd hi (Nat.not_lt_zero i)) h⟩
    simp [PortNumbering.runF, wErase, erUp]
  | succ ℓ ih =>
    set β₀ : Option (Dart V d) := some (x, ι)
    set v₀ : Word d ℓ := Fin.init v
    set k : Fin d := v (Fin.last ℓ)
    have hag : ∀ i (h : i < ℓ + 1) (h' : i < ℓ), v ⟨i, h⟩ = v₀ ⟨i, h'⟩ := fun i _ _ => rfl
    have hagree : ∀ (j i : ℕ) (h : i < ℓ + 1) (h' : i < ℓ), i < j → v ⟨i, h⟩ = v₀ ⟨i, h'⟩ :=
      fun _ i h h' _ => hag i h h'
    have hdrt : drt P β₀ v ℓ = drt P β₀ v₀ ℓ := drt_congr P β₀ ℓ (by omega) le_rfl (hagree ℓ)
    have herUp : erUp P β₀ v ℓ = erUp P β₀ v₀ ℓ := erUp_congr P β₀ (by omega) le_rfl (hagree ℓ)
    have hlive : Live P S β₀ v ↔ Live P S β₀ v₀ ∧ ∃ y : Dart V d,
        drt P β₀ v (ℓ + 1) = some y ∧ y.1 ∈ S ∧ y.1 ∉ erUp P β₀ v (ℓ + 1) := by
      constructor
      · intro h
        refine ⟨fun i hi => ?_, h ℓ (by omega)⟩
        obtain ⟨y, h1, h2, h3⟩ := h i (by omega)
        refine ⟨y, ?_, h2, ?_⟩
        · rw [← drt_congr P β₀ (i + 1) (by omega) (by omega) (hagree (i + 1))]; exact h1
        · rw [← erUp_congr P β₀ (j := i + 1) (by omega) (by omega) (hagree (i + 1))]; exact h3
      · rintro ⟨h, hl⟩ i hi
        rcases Nat.lt_or_ge i ℓ with hi' | hi'
        · obtain ⟨y, h1, h2, h3⟩ := h i hi'
          refine ⟨y, ?_, h2, ?_⟩
          · rw [drt_congr P β₀ (i + 1) (by omega) (by omega) (hagree (i + 1))]; exact h1
          · rw [erUp_congr P β₀ (j := i + 1) (by omega) (by omega) (hagree (i + 1))]; exact h3
        · obtain rfl : i = ℓ := by omega
          exact hl
    have hrun : P.runF ⟨S, x, ι⟩ (ℓ + 1) v =
        (P.runF ⟨S, x, ι⟩ ℓ v₀).bind fun s' => P.child s' k := rfl
    by_cases h0 : Live P S β₀ v₀
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P h0 ℓ)
      have hr0 := (ih v₀).1 h0
      rw [hb, Option.map_some] at hr0
      have hdv : drt P β₀ v (ℓ + 1) = nstep P (some b) k := by
        rw [drt_succ P β₀ v (Nat.lt_succ_self ℓ), hdrt, hb]; rfl
      have hEv : erUp P β₀ v (ℓ + 1) = wErase P β₀ v₀ ∪ er P b k := by
        rw [erUp_succ, herUp, stepEr_of_lt P β₀ v (Nat.lt_succ_self ℓ), hdrt, hb]; rfl
      rw [hrun, hr0, Option.bind_some, child_eq]
      simp only at hdv hEv ⊢
      rcases hc : P.nbr b.1 (b.2.succAbove k) with _ | c
      · have hn : drt P β₀ v (ℓ + 1) = none := by
          rw [hdv]; simp [nstep, Sample.nom, hc]
        refine ⟨fun h => ?_, fun _ => rfl⟩
        obtain ⟨y, hy, -⟩ := (hlive.1 h).2
        rw [hn] at hy; cases hy
      · have hs : drt P β₀ v (ℓ + 1) = some (c, P.backPort c b.1) := by
          rw [hdv]; simp [nstep, Sample.nom, hc]
        simp only [Option.bind_some]
        have hiff : Live P S β₀ v ↔ c ∈ (S \ wErase P β₀ v₀) \ er P b k := by
          rw [hlive, hs, hEv]
          simp only [Option.some.injEq, exists_eq_left', mem_sdiff, mem_union, not_or]
          tauto
        have hset : (S \ wErase P β₀ v₀) \ er P b k = S \ wErase P β₀ v := by
          rw [sdiff_sdiff_left]; unfold wErase; rw [hEv]; rfl
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [if_pos (hiff.1 h), hs, Option.map_some, hset]
        · rw [if_neg (fun h' => h (hiff.2 h'))]
    · have hr0 := (ih v₀).2 h0
      refine ⟨fun h => absurd (hlive.1 h).1 h0, fun _ => ?_⟩
      rw [hrun, hr0]; rfl

/-- **S1(b)**: liveness of a run. -/
theorem runF_isSome_iff (S : Finset V) (x : V) (ι : Fin (d + 1)) {ℓ : ℕ} (v : Word d ℓ) :
    (P.runF ⟨S, x, ι⟩ ℓ v).isSome ↔ Live P S (some (x, ι)) v := by
  by_cases h : Live P S (some (x, ι)) v
  · refine ⟨fun _ => h, fun _ => ?_⟩
    rw [(runF_spec P S x ι ℓ v).1 h, Option.isSome_map]
    exact Live.drt_isSome P h ℓ
  · rw [(runF_spec P S x ι ℓ v).2 h]; simp [h]

/-- **S1(b)**: the state of a live run. -/
theorem runF_of_live {S : Finset V} {x : V} {ι : Fin (d + 1)} {ℓ : ℕ} {v : Word d ℓ}
    (h : Live P S (some (x, ι)) v) :
    P.runF ⟨S, x, ι⟩ ℓ v = (drt P (some (x, ι)) v ℓ).map
      fun β => (⟨S \ wErase P (some (x, ι)) v, β.1, β.2⟩ : HState V d) :=
  (runF_spec P S x ι ℓ v).1 h

/-! ### P4: virtual angles lie in the box -/

lemma hcZ_mono {lam : ℝ} (hlam : 0 ≤ lam) {S T : Finset V} (h : S ⊆ T) :
    hcZ G lam S ≤ hcZ G lam T := by
  unfold hcZ
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powerset_mono.2 h))
    fun I _ _ => pow_nonneg hlam _

/-- Every hard-core angle (at any set, any site) lies in `[0, A₀]`. -/
lemma hcAngle_mem (hd : 2 ≤ d) (S : Finset V) (v : V) :
    0 ≤ hcAngle G (lamC d) S v ∧ hcAngle G (lamC d) S v ≤ A0 d := by
  have hlam := (lamC_pos hd).le
  unfold hcAngle
  split_ifs with hv
  · refine ⟨Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _), ?_⟩
    unfold A0
    refine Real.arsinh_le_arsinh.2 (Real.sqrt_le_sqrt ?_)
    unfold hcOdds
    have hZ := hcZ_pos (G := G) hlam (S.erase v)
    rw [div_le_iff₀ hZ]
    refine mul_le_mul_of_nonneg_left ?_ hlam
    refine hcZ_mono hlam fun y hy => ?_
    simp only [delNbhd, mem_sdiff, mem_insert, not_or] at hy
    exact mem_erase.2 ⟨hy.2.1, hy.1⟩
  · exact ⟨le_rfl, A0_nonneg d⟩

/-- The virtual angle tuple of an erasure set `X` at the dart `β`, for the current set `S_*`:
slot `i` carries the angle of its prospective child `c` in `S_* \ (X ∪ er β i)` (`0` for a
missing slot). -/
def angTuple (Sstar X : Finset V) (β : Dart V d) : Fin d → ℝ := fun i =>
  match P.nbr β.1 (β.2.succAbove i) with
  | none => 0
  | some c => hcAngle G (lamC d) (Sstar \ (X ∪ er P β i)) c

/-- The virtual readout of an erasure set at an optional terminal dart (`0` at the dummy). -/
def readSet (Sstar : Finset V) (f : (Fin d → ℂ) → ℂ) : Option (Dart V d) → Finset V → ℂ
  | none, _ => 0
  | some β, X => f (ofRealVec (angTuple P Sstar X β))

lemma angTuple_mem_realBox (hd : 2 ≤ d) (Sstar X : Finset V) (β : Dart V d) :
    angTuple P Sstar X β ∈ realBox d := by
  intro i
  unfold angTuple
  rcases P.nbr β.1 (β.2.succAbove i) with _ | c
  · exact ⟨le_rfl, A0_nonneg d⟩
  · exact hcAngle_mem hd _ c

/-- **P4**: `|readSet| ≤ 1` for every erasure set. -/
lemma norm_readSet_le (hd : 2 ≤ d) {U : Set (Fin d → ℂ)}
    (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) {f : (Fin d → ℂ) → ℂ} (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1)
    (Sstar : Finset V) (β : Option (Dart V d)) (X : Finset V) :
    ‖readSet P Sstar f β X‖ ≤ 1 := by
  rcases β with _ | β
  · simp [readSet]
  · exact hf1 _ (hU _ (angTuple_mem_realBox P hd Sstar X β))

/-! ### S3: the readout on live words -/

lemma hcAngle_of_not_mem {lam : ℝ} {S : Finset V} {v : V} (h : v ∉ S) : hcAngle G lam S v = 0 := by
  simp [hcAngle, h]

/-- **S3**: on a live word the readout is the virtual readout of `{u₀} ∪ (erasures)` at the
terminal dart. -/
theorem rd_eq_readSet (st : HState V d) {u₀ : V} (hs : P.Good st) (hu : P.nbr st.x st.inc = some u₀)
    {t : ℕ} (f : (Fin d → ℂ) → ℂ) {w : Word d t} (hw : (P.runF st t w).isSome) :
    rd P st t f w = readSet P (insert u₀ st.S) f (drt P (some (st.x, st.inc)) w t)
      (insert u₀ (wErase P (some (st.x, st.inc)) w)) := by
  have hu0 : u₀ ∉ st.S := hs.2 u₀ hu
  obtain ⟨S, x, ι⟩ := st
  have hlive : Live P S (some (x, ι)) w := (runF_isSome_iff P S x ι w).1 hw
  have hrun := runF_of_live P hlive
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hlive t)
  rw [hb, Option.map_some] at hrun
  rw [rd_of_live P _ f hw, hb]
  simp only [readSet]
  congr 2
  funext i
  simp only [childAngles]
  rw [Hist.pull_Y]
  simp only [Hist.Y, PortNumbering.Yt, PortNumbering.runF_snoc, hrun, Option.bind_some, child_eq]
  unfold angTuple
  rcases hc : P.nbr b.1 (b.2.succAbove i) with _ | c
  · rfl
  · simp only [Option.bind_some]
    have hset : (S \ wErase P (some (x, ι)) w) \ er P b i =
        insert u₀ S \ (insert u₀ (wErase P (some (x, ι)) w) ∪ er P b i) := by
      ext y
      simp only [mem_sdiff, mem_insert, mem_union, not_or]
      constructor
      · rintro ⟨⟨hyS, hyE⟩, hyer⟩
        exact ⟨Or.inr hyS, ⟨fun h => hu0 (h ▸ hyS), hyE⟩, hyer⟩
      · rintro ⟨hyS, ⟨hyu, hyE⟩, hyer⟩
        exact ⟨⟨hyS.resolve_left hyu, hyE⟩, hyer⟩
    split_ifs with hm
    · simp only [PortNumbering.stAngle]; rw [hset]
    · simp only [PortNumbering.stAngle]
      rw [← hset, hcAngle_of_not_mem hm]

end CriticalCounting.Walks.Prop31.Scale
