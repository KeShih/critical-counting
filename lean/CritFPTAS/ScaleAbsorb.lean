import CritFPTAS.ScaleLemma1
import CritFPTAS.ScaleLocal
import CritFPTAS.ScaleEntry

/-!
# HYP-M specification, part 4: absorption potentials and first entries (scale.md §3)

Sources: `proof/scale.md` lines 57–83, `paper/parts/balance.tex` §"sec:absorb", Lemma `lem:entry`.
Reviews: V1 §3 "§3 Absorption bookkeeping", S-2 §3.3.

Graph structure is needed here (this is why these nodes live on `DirectedProblem`):
* the **labels** of absorptions refer to the departure that first erased a missing target, which is
  not visible in an abstract `DeletionTree`;
* the **marked trees** of a far launch are trees of the residual graph.

## Definitions (scale.md lines 59–69)

The `l`-weighted substochastic law: from a live row `w`, the letter `ℓ` has weight
`avgL`-mass times `l(w, ℓ)` (zero on failed moves); the defect `a(w) = 1 - E_ℓ l(w, ℓ)` is the
absorption mass at `w`. If the row has exactly one failed slot and its target `u` is a vertex that
was erased at an earlier departure `s` (possibly `u` departed itself at time `s`), the absorption at
`w` carries the label `s`; otherwise it is unlabelled. `absProb sel` is the probability of eventual
absorption with a label satisfying `sel`, computed by backward recursion (fuel `|S|` suffices:
there is no live history of length `|S|`). Then
`h(w) = absProb (· < t)` (labels strictly before the current departure `t = |w|`),
`H(w) = absProb (· = t)` (labelled by the current departure).
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/- `eraseTime` is defined in `ScaleEntry`. -/

/-- Slots of the current row whose move fails (empty slot or target outside the residual set). -/
def failedSlots (st : WalkState V) : Finset (Fin d) :=
  univ.filter (fun j => (P.slots st.cur st.pred j).elim true (fun u => !decide (u ∈ st.R)) = true)

/-- The row `w` has exactly one failed slot, its target was erased at a departure `s` along the
history, and `sel s` holds (scale.md line 61). -/
def LabelledBy {t : ℕ} (w : Word d t) (sel : ℕ → Prop) : Prop :=
  ∃ (st : WalkState V) (j : Fin d) (u : V) (s : ℕ), P.run w = some st ∧ P.failedSlots st = {j} ∧
    P.slots st.cur st.pred j = some u ∧ P.eraseTime w u = some s ∧ sel s

/-- Absorption mass `a = 1 - E l` at a row. -/
noncomputable def absorb (hd : 2 ≤ d) (R M : ℕ) : Fn d := fun _ w =>
  1 - avgL ((P.toTree hd).lW R M w)

open Classical in
/-- Probability, under the `l`-weighted law, of eventual absorption with a label in `sel`, within
the next `k` rows. -/
noncomputable def absProb (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    if P.live w then
      (if P.LabelledBy w sel then P.absorb hd R M t w else 0) +
        avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * absProb hd R M sel k (t + 1) (ext w ℓ))
    else 0

/-- `h`: eventual absorption labelled strictly before the current departure. -/
noncomputable def hPot (hd : 2 ≤ d) (R M : ℕ) : Fn d := fun t w =>
  P.absProb hd R M (fun s => s < t) P.S.card t w

/-- `H`: eventual absorption labelled by the current departure. -/
noncomputable def HPot (hd : 2 ≤ d) (R M : ℕ) : Fn d := fun t w =>
  P.absProb hd R M (fun s => s = t) P.S.card t w

open Classical in
/-- `a_old`: labelled absorption mass at the current row. -/
noncomputable def aOld (hd : 2 ≤ d) (R M : ℕ) : Fn d := fun t w =>
  if P.LabelledBy w (fun s => s < t) then P.absorb hd R M t w else 0

/-- Labels are unique. -/
theorem ab_label_unique {t : ℕ} (w : Word d t) {s₁ s₂ : ℕ} (h₁ : P.LabelledBy w (fun s => s = s₁))
    (h₂ : P.LabelledBy w (fun s => s = s₂)) : s₁ = s₂ := by
  obtain ⟨st, j, u, s, hr, hf, hs, he, rfl⟩ := h₁
  obtain ⟨st', j', u', s', hr', hf', hs', he', rfl⟩ := h₂
  rw [hr] at hr'; obtain rfl := Option.some.inj hr'
  rw [hf] at hf'; obtain rfl := Finset.singleton_inj.1 hf'
  rw [hs] at hs'; obtain rfl := Option.some.inj hs'
  rw [he] at he'; exact Option.some.inj he'

theorem ab_label_iff {t : ℕ} (w : Word d t) (sel : ℕ → Prop) :
    P.LabelledBy w sel ↔ ∃ s, P.LabelledBy w (fun s' => s' = s) ∧ sel s := by
  constructor
  · rintro ⟨st, j, u, s, hr, hf, hs, he, hsel⟩
    exact ⟨s, ⟨st, j, u, s, hr, hf, hs, he, rfl⟩, hsel⟩
  · rintro ⟨s, ⟨st, j, u, s', hr, hf, hs, he, rfl⟩, hsel⟩
    exact ⟨st, j, u, s', hr, hf, hs, he, hsel⟩

theorem ab_label_split {t : ℕ} (w : Word d t) (t₀ : ℕ) :
    (P.LabelledBy w (fun s => s < t₀ + 1) ↔ P.LabelledBy w (fun s => s < t₀) ∨
      P.LabelledBy w (fun s => s = t₀)) ∧
    ¬ (P.LabelledBy w (fun s => s < t₀) ∧ P.LabelledBy w (fun s => s = t₀)) := by
  constructor
  · rw [P.ab_label_iff w (fun s => s < t₀ + 1), P.ab_label_iff w (fun s => s < t₀),
      P.ab_label_iff w (fun s => s = t₀)]
    constructor
    · rintro ⟨s, hs, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
      · exact Or.inl ⟨s, hs, h⟩
      · exact Or.inr ⟨s, hs, h⟩
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      · exact ⟨s, hs, by omega⟩
      · exact ⟨s, hs, by omega⟩
  · rintro ⟨h1, h2⟩
    rw [P.ab_label_iff] at h1 h2
    obtain ⟨s, hs, hlt⟩ := h1
    obtain ⟨s', hs', rfl⟩ := h2
    have := P.ab_label_unique w hs hs'
    omega

theorem ab_label_now {t : ℕ} (w : Word d t) : ¬ P.LabelledBy w (fun s => s = t) := by
  rintro ⟨st, j, u, s, -, -, -, he, rfl⟩
  have := P.ab_eraseTime_lt w u s he
  omega

theorem ab_lW_nonneg (hd : 2 ≤ d) (R M : ℕ) {t : ℕ} (w : Word d t) (ℓ : Letter d) :
    0 ≤ (P.toTree hd).lW R M w ℓ := by
  unfold DeletionTree.lW; split_ifs <;> positivity

theorem ab_absorb_mem (hd : 2 ≤ d) (R M : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) :
    0 ≤ P.absorb hd R M t w ∧ P.absorb hd R M t w ≤ 1 := by
  have h0 : 0 ≤ avgL ((P.toTree hd).lW R M w) := am_avgL_nonneg fun ℓ => P.ab_lW_nonneg hd R M w ℓ
  have h1 : avgL ((P.toTree hd).lW R M w) ≤ 1 := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · have e : (P.toTree hd).lW 0 M w = fun _ => 1 := by
        funext ℓ; unfold DeletionTree.lW; rw [if_pos (show (P.toTree hd).FullR 0 w from trivial)]
      rw [e, am_avgL_const hd]
    · obtain ⟨C₁, -, hrow⟩ := lW_row hd
      have h2 := (hrow R M _ hR (P.toTree hd) t w hw).2.2.1
      have h3 := am_var_eq hd ((P.toTree hd).lW R M w)
      have h4 : 0 ≤ avgL (fun ℓ => ((P.toTree hd).lW R M w ℓ - avgL ((P.toTree hd).lW R M w)) ^ 2) :=
        am_avgL_nonneg fun ℓ => sq_nonneg _
      nlinarith
  unfold absorb
  constructor <;> linarith

theorem ab_absProb_nonneg (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) :
    ∀ (k t : ℕ) (w : Word d t), 0 ≤ P.absProb hd R M sel k t w
  | 0, _, _ => le_rfl
  | k + 1, t, w => by
    simp only [absProb]
    split_ifs with hw hl
    · exact add_nonneg (P.ab_absorb_mem hd R M w hw).1 (am_avgL_nonneg fun ℓ =>
        mul_nonneg (P.ab_lW_nonneg hd R M w ℓ) (ab_absProb_nonneg hd R M sel k _ _))
    · exact add_nonneg le_rfl (am_avgL_nonneg fun ℓ =>
        mul_nonneg (P.ab_lW_nonneg hd R M w ℓ) (ab_absProb_nonneg hd R M sel k _ _))
    · exact le_rfl

theorem ab_absProb_le_one (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) :
    ∀ (k t : ℕ) (w : Word d t), P.absProb hd R M sel k t w ≤ 1
  | 0, _, _ => zero_le_one
  | k + 1, t, w => by
    simp only [absProb]
    split_ifs with hw hl
    · have h1 : avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M sel k (t + 1) (ext w ℓ)) ≤
          avgL ((P.toTree hd).lW R M w) := am_avgL_mono fun ℓ =>
        mul_le_of_le_one_right (P.ab_lW_nonneg hd R M w ℓ) (ab_absProb_le_one hd R M sel k _ _)
      unfold absorb; linarith
    · have h1 : avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M sel k (t + 1) (ext w ℓ)) ≤
          avgL ((P.toTree hd).lW R M w) := am_avgL_mono fun ℓ =>
        mul_le_of_le_one_right (P.ab_lW_nonneg hd R M w ℓ) (ab_absProb_le_one hd R M sel k _ _)
      have := P.ab_absorb_mem hd R M w hw
      unfold absorb at this; linarith
    · exact zero_le_one

theorem ab_absProb_split (hd : 2 ≤ d) (R M t₀ : ℕ) :
    ∀ (k t : ℕ) (w : Word d t), P.absProb hd R M (fun s => s < t₀ + 1) k t w =
      P.absProb hd R M (fun s => s < t₀) k t w + P.absProb hd R M (fun s => s = t₀) k t w
  | 0, _, _ => by simp [absProb]
  | k + 1, t, w => by
    classical
    have hind : (if P.LabelledBy w (fun s => s < t₀ + 1) then P.absorb hd R M t w else 0) =
        (if P.LabelledBy w (fun s => s < t₀) then P.absorb hd R M t w else 0) +
          (if P.LabelledBy w (fun s => s = t₀) then P.absorb hd R M t w else 0) := by
      obtain ⟨hiff, hdis⟩ := P.ab_label_split w t₀
      by_cases h1 : P.LabelledBy w (fun s => s < t₀)
      · have h2 : ¬ P.LabelledBy w (fun s => s = t₀) := fun h => hdis ⟨h1, h⟩
        rw [if_pos (hiff.2 (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : P.LabelledBy w (fun s => s = t₀)
        · rw [if_pos (hiff.2 (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (fun h => (hiff.1 h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
    have havg : avgL (fun ℓ => (P.toTree hd).lW R M w ℓ *
        P.absProb hd R M (fun s => s < t₀ + 1) k (t + 1) (ext w ℓ)) =
        avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M (fun s => s < t₀) k (t + 1) (ext w ℓ)) +
        avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M (fun s => s = t₀) k (t + 1) (ext w ℓ)) := by
      rw [← am_avgL_add]; congr 1; funext ℓ
      rw [ab_absProb_split hd R M t₀ k (t + 1) (ext w ℓ), mul_add]
    by_cases hw : P.live w
    · simp only [absProb, if_pos hw]
      rw [hind, havg]; ring
    · simp only [absProb, if_neg hw]; ring

open Classical in
theorem ab_absProb_succ (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) (k t : ℕ) (w : Word d t) :
    P.absProb hd R M sel (k + 1) t w = if P.live w then
      (if P.LabelledBy w sel then P.absorb hd R M t w else 0) +
        avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M sel k (t + 1) (ext w ℓ))
    else 0 := rfl

theorem ab_absProb_fuel (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) :
    ∀ (k t : ℕ) (w : Word d t), P.S.card ≤ t + k →
      P.absProb hd R M sel (k + 1) t w = P.absProb hd R M sel k t w
  | 0, t, w, h => by
    have hw : ¬ P.live w := (P.toTree hd).not_live_of_le (by omega) w
    simp only [absProb, if_neg hw]
  | k + 1, t, w, h => by
    rw [P.ab_absProb_succ hd R M sel (k + 1) t w, P.ab_absProb_succ hd R M sel k t w]
    by_cases hw : P.live w
    · rw [if_pos hw, if_pos hw]
      congr 2; funext ℓ
      rw [ab_absProb_fuel hd R M sel k (t + 1) (ext w ℓ) (by omega)]
    · rw [if_neg hw, if_neg hw]

/-- **ABS-ID** (scale.md (3), balance.tex eq:absorption): at every live row
`E[l_i h_i] = h + H - a_old`, `0 ≤ a_old ≤ a`, `0 ≤ h, H` and `h + H ≤ 1`. -/
theorem absorption_identity (hd : 2 ≤ d) (R M : ℕ) {t : ℕ} (w : Word d t) (hw : P.live w) :
    avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.hPot hd R M (t + 1) (ext w ℓ)) =
      P.hPot hd R M t w + P.HPot hd R M t w - P.aOld hd R M t w ∧
    0 ≤ P.aOld hd R M t w ∧ P.aOld hd R M t w ≤ P.absorb hd R M t w ∧
    0 ≤ P.hPot hd R M t w ∧ 0 ≤ P.HPot hd R M t w ∧ P.hPot hd R M t w + P.HPot hd R M t w ≤ 1 := by
  classical
  have htK : t < P.S.card := by
    by_contra h
    exact (P.toTree hd).not_live_of_le (by omega) w hw
  obtain ⟨K', hK'⟩ : ∃ K', P.S.card = K' + 1 := ⟨P.S.card - 1, by omega⟩
  have ha := P.ab_absorb_mem hd R M w hw
  have hcard : ∀ (sel : ℕ → Prop) (t' : ℕ) (w' : Word d t'), P.absProb hd R M sel P.S.card t' w' =
      P.absProb hd R M sel (K' + 1) t' w' := fun sel t' w' => by rw [hK']
  have hfuel : ∀ (sel : ℕ → Prop) ℓ, P.absProb hd R M sel P.S.card (t + 1) (ext w ℓ) =
      P.absProb hd R M sel K' (t + 1) (ext w ℓ) := by
    intro sel ℓ
    rw [hcard]
    exact P.ab_absProb_fuel hd R M sel K' (t + 1) (ext w ℓ) (by omega)
  have hh : P.hPot hd R M t w = (if P.LabelledBy w (fun s => s < t) then P.absorb hd R M t w else 0) +
      avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M (fun s => s < t) K' (t + 1) (ext w ℓ)) := by
    simp only [hPot]; rw [hcard, P.ab_absProb_succ, if_pos hw]
  have hH : P.HPot hd R M t w =
      avgL (fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M (fun s => s = t) K' (t + 1) (ext w ℓ)) := by
    simp only [HPot]; rw [hcard, P.ab_absProb_succ, if_pos hw, if_neg (P.ab_label_now w), zero_add]
  have hchild : ∀ ℓ, P.hPot hd R M (t + 1) (ext w ℓ) =
      P.absProb hd R M (fun s => s < t) K' (t + 1) (ext w ℓ) +
        P.absProb hd R M (fun s => s = t) K' (t + 1) (ext w ℓ) := by
    intro ℓ
    simp only [hPot]
    rw [P.ab_absProb_split hd R M t, hfuel, hfuel]
  have hsum : P.hPot hd R M t w + P.HPot hd R M t w =
      P.absProb hd R M (fun s => s < t + 1) P.S.card t w := by
    simp only [hPot, HPot]; rw [P.ab_absProb_split hd R M t]
  refine ⟨?_, ?_, ?_, P.ab_absProb_nonneg hd R M _ _ _ _, P.ab_absProb_nonneg hd R M _ _ _ _, ?_⟩
  · have e : (fun ℓ => (P.toTree hd).lW R M w ℓ * P.hPot hd R M (t + 1) (ext w ℓ)) =
        fun ℓ => (P.toTree hd).lW R M w ℓ * P.absProb hd R M (fun s => s < t) K' (t + 1) (ext w ℓ) +
          (P.toTree hd).lW R M w ℓ * P.absProb hd R M (fun s => s = t) K' (t + 1) (ext w ℓ) := by
      funext ℓ; rw [hchild, mul_add]
    rw [e, am_avgL_add, hh, hH]
    simp only [aOld]
    ring
  · simp only [aOld]; split_ifs
    · exact ha.1
    · exact le_rfl
  · simp only [aOld]; split_ifs
    · exact le_rfl
    · exact ha.1
  · rw [hsum]; exact P.ab_absProb_le_one hd R M _ _ _ _

/-! ## First entries into the marked trees (scale.md lines 74–83) -/

/- `markedSet`, `hitProb` and `entryProb` are defined in `ScaleEntry`. -/

/-- Letters selecting slot `j₀` (a nonempty set). -/
def selLetters (j₀ : Fin d) : Finset (Letter d) := univ.filter (fun ℓ => ℓ.1 ℓ.2 = j₀)

theorem selLetters_nonempty (j₀ : Fin d) : (selLetters j₀).Nonempty :=
  ⟨(1, j₀), by simp [selLetters]⟩

/-- `E_h = E_u max_{S,S'} |h(u,S) - h(u,S')|` (scale.md line 78): for each selected slot, the
spread of `h` at the child over the letters selecting it (they differ in the erased set `S`),
averaged over the slot. -/
noncomputable def ehSpread (hd : 2 ≤ d) (R M : ℕ) : Fn d := fun t w =>
  (1 / (d : ℝ)) * ∑ j₀ : Fin d,
    ((selLetters j₀).sup' (selLetters_nonempty j₀) (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ)) -
      (selLetters j₀).inf' (selLetters_nonempty j₀) (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ)))

/-! ## The coupling of continuations with different erased sets (scale.md lines 76–80) -/

theorem ab_absProb_dead (hd : 2 ≤ d) (R M : ℕ) (sel : ℕ → Prop) :
    ∀ (k t : ℕ) (w : Word d t), ¬ P.live w → P.absProb hd R M sel k t w = 0
  | 0, _, _, _ => rfl
  | k + 1, t, w, h => by rw [P.ab_absProb_succ, if_neg h]

/-- Twin states have the same failed slots. -/
theorem ab_failedSlots_twin {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ}
    (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n) {t' : ℕ} {w₁ w₂ : Word d t'} {st₁ st₂ : WalkState V}
    (hT : P.Twin st j₀ w₁ w₂ st₁ st₂) (hout : st₁.cur ∉ P.inner st j₀ B) :
    P.failedSlots st₁ = P.failedSlots st₂ := by
  have I := P.run_inv w₁ st₁ hT.run₁
  ext j
  simp only [failedSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hT.cur, ← hT.pred]
  cases hs : P.slots st₁.cur st₁.pred j with
  | none => rfl
  | some u =>
    have hu := P.en_target_not_root hb j₀ hB1 hBn (I.sub I.cur_mem)
      (fun h => hT.vout (h ▸ I.cur_mem)) hout hs
    simp only [Option.elim_some, hT.res u hu]

/-- Twin states carry the same labels. -/
theorem ab_label_twin {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d) {B : ℕ}
    (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n) {t' : ℕ} {w₁ w₂ : Word d t'} {st₁ st₂ : WalkState V}
    (hT : P.Twin st j₀ w₁ w₂ st₁ st₂) (hout : st₁.cur ∉ P.inner st j₀ B) (sel : ℕ → Prop) :
    P.LabelledBy w₁ sel ↔ P.LabelledBy w₂ sel := by
  have I := P.run_inv w₁ st₁ hT.run₁
  have hF := P.ab_failedSlots_twin hb j₀ hB1 hBn hT hout
  have hroot : ∀ j u, P.slots st₁.cur st₁.pred j = some u → u ∉ P.inner st j₀ 0 := fun j u hs =>
    P.en_target_not_root hb j₀ hB1 hBn (I.sub I.cur_mem) (fun h => hT.vout (h ▸ I.cur_mem)) hout hs
  constructor
  · rintro ⟨s₀, j, u, s, hr, hf, hs, he, hsel⟩
    rw [hT.run₁] at hr; cases hr
    refine ⟨st₂, j, u, s, hT.run₂, hF ▸ hf, by rw [← hT.cur, ← hT.pred]; exact hs, ?_, hsel⟩
    rw [← hT.era u (hroot j u hs)]; exact he
  · rintro ⟨s₀, j, u, s, hr, hf, hs, he, hsel⟩
    rw [hT.run₂] at hr; cases hr
    have hs' : P.slots st₁.cur st₁.pred j = some u := by rw [hT.cur, hT.pred]; exact hs
    refine ⟨st₁, j, u, s, hT.run₁, hF.symm ▸ hf, hs', ?_, hsel⟩
    rw [hT.era u (hroot j u hs')]; exact he

/-- **The `E_h` coupling** (scale.md lines 76–80): continuations with different erased sets have
absorption values differing by at most the `l`-weighted probability of entering the marked trees. -/
theorem ab_absProb_twin (hd : 2 ≤ d) {st : WalkState V} {n : ℕ} (hb : P.Ball st n) (j₀ : Fin d)
    {B : ℕ} (hB1 : 1 ≤ B) (hBn : B + 1 ≤ n) {R M : ℕ} (hRB : R ≤ B) (hMB : M + 1 ≤ B)
    (sel : ℕ → Prop) : ∀ (k t' : ℕ) (w₁ w₂ : Word d t') (st₁ st₂ : WalkState V),
      P.Twin st j₀ w₁ w₂ st₁ st₂ →
      |P.absProb hd R M sel k t' w₁ - P.absProb hd R M sel k t' w₂| ≤
        P.hitW ((P.toTree hd).lFac R M) (P.inner st j₀ B) k t' w₁
  | 0, _, _, _, _, _, _ => by simp [absProb, hitW]
  | k + 1, t', w₁, w₂, st₁, st₂, hT => by
    classical
    rw [P.en_hitW_succ _ _ k t' w₁ st₁ hT.run₁]
    by_cases hin : st₁.cur ∈ P.inner st j₀ B
    · rw [if_pos hin]
      have h1 := P.ab_absProb_nonneg hd R M sel (k + 1) t' w₁
      have h2 := P.ab_absProb_nonneg hd R M sel (k + 1) t' w₂
      have h3 := P.ab_absProb_le_one hd R M sel (k + 1) t' w₁
      have h4 := P.ab_absProb_le_one hd R M sel (k + 1) t' w₂
      rw [abs_le]; constructor <;> linarith
    · rw [if_neg hin]
      have hw₁ : P.live w₁ := (P.en_live_iff w₁).2 ⟨st₁, hT.run₁⟩
      have hw₂ : P.live w₂ := (P.en_live_iff w₂).2 ⟨st₂, hT.run₂⟩
      have hlW := P.en_twin_lW hd hb j₀ hBn hRB hMB hT hin
      have hab : P.absorb hd R M t' w₁ = P.absorb hd R M t' w₂ := by
        unfold absorb; congr 1; congr 1; funext ℓ; exact hlW ℓ
      rw [P.ab_absProb_succ, P.ab_absProb_succ, if_pos hw₁, if_pos hw₂, hab]
      have hlab : (if P.LabelledBy w₁ sel then P.absorb hd R M t' w₂ else 0) =
          (if P.LabelledBy w₂ sel then P.absorb hd R M t' w₂ else 0) := by
        rw [if_congr (P.ab_label_twin hb j₀ hB1 hBn hT hin sel) rfl rfl]
      rw [hlab, add_sub_add_left_eq_sub, ← am_avgL_sub]
      refine le_trans (le_of_eq_of_le (by rfl) ?_) (le_refl _)
      unfold avgL
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ _ => ?_)
      have hl0 := P.ab_lW_nonneg hd R M w₁ ℓ
      rw [hlW ℓ, ← mul_sub, abs_mul, abs_of_nonneg (by rw [← hlW ℓ]; exact hl0)]
      show (P.toTree hd).lW R M w₂ ℓ * _ ≤ (P.toTree hd).lW R M w₁ ℓ * _
      rw [← hlW ℓ]
      refine mul_le_mul_of_nonneg_left ?_ hl0
      obtain ⟨hl, hT'⟩ := P.en_twin_step hb j₀ hB1 hBn hT hin ℓ
      by_cases h1 : P.live (ext w₁ ℓ)
      · obtain ⟨s₁, hs₁⟩ := (P.en_live_iff _).1 h1
        obtain ⟨s₂, hs₂⟩ := (P.en_live_iff _).1 (hl.1 h1)
        exact ab_absProb_twin hd hb j₀ hB1 hBn hRB hMB sel k _ _ _ _ _ (hT' s₁ s₂ hs₁ hs₂)
      · rw [P.ab_absProb_dead hd R M sel k _ _ h1,
          P.ab_absProb_dead hd R M sel k _ _ (fun h => h1 (hl.2 h)), sub_zero, abs_zero]
        exact le_of_eq (P.en_hitW_dead _ _ _ _ _ h1).symm

theorem ab_avgL_slot (hd : 2 ≤ d) (f : Fin d → ℝ) :
    avgL (fun ℓ : Letter d => f (ℓ.1 ℓ.2)) = (1 / (d : ℝ)) * ∑ j, f j := by
  classical
  have e : (fun ℓ : Letter d => f (ℓ.1 ℓ.2)) =
      fun ℓ => ∑ j, f j * (if ℓ.1 ℓ.2 = j then (1 : ℝ) else 0) := by
    funext ℓ
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e]
  have hsum : avgL (fun ℓ : Letter d => ∑ j, f j * (if ℓ.1 ℓ.2 = j then (1 : ℝ) else 0)) =
      ∑ j, f j * avgL (fun ℓ : Letter d => if ℓ.1 ℓ.2 = j then (1 : ℝ) else 0) := by
    unfold avgL
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [hsum]
  simp only [avgL_slot_ind hd]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **`E_h` is bounded by the `l`-weighted first entry** at a far launch. -/
theorem ab_ehSpread_le (hd : 2 ≤ d) (Nf : ℕ) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (hfar : (P.toTree hd).FullR Nf w) {B : ℕ} (hB1 : 1 ≤ B)
    (hBn : B + 1 ≤ Nf / 3) {R M : ℕ} (hRB : R ≤ B) (hMB : M + 1 ≤ B) :
    P.ehSpread hd R M t w ≤ avgL (fun ℓ => P.hitW ((P.toTree hd).lFac R M)
      (P.inner st (ℓ.1 ℓ.2) B) P.S.card (t + 1) (ext w ℓ)) := by
  classical
  have hb := P.en_ball hd Nf w st hst hfar
  have hlive : ∀ ℓ, P.live (ext w ℓ) := by
    have h1 := P.loc_fullR_mono hd 1 Nf (by omega) w hfar
    intro ℓ; exact (h1 ℓ).1
  have hstep : ∀ ℓ, ∃ st₁, P.step st ℓ = some st₁ := by
    intro ℓ
    obtain ⟨st₁, h⟩ := (P.en_live_iff _).1 (hlive ℓ)
    rw [P.run_ext, hst] at h
    exact ⟨st₁, h⟩
  set H : Fin d → ℝ := fun j₀ => P.hitW ((P.toTree hd).lFac R M) (P.inner st j₀ B) P.S.card (t + 1)
    (ext w ((1 : Equiv.Perm (Fin d)), j₀)) with hH
  have hsel0 : ∀ j₀ : Fin d, ((1 : Equiv.Perm (Fin d)), j₀).1 ((1 : Equiv.Perm (Fin d)), j₀).2 = j₀ :=
    fun j₀ => rfl
  -- twins
  have htwin : ∀ ℓ ℓ' : Letter d, ℓ.1 ℓ.2 = ℓ'.1 ℓ'.2 → ∃ st₁ st₂,
      P.Twin st (ℓ.1 ℓ.2) (ext w ℓ) (ext w ℓ') st₁ st₂ := by
    intro ℓ ℓ' h
    obtain ⟨st₁, h₁⟩ := hstep ℓ
    obtain ⟨st₂, h₂⟩ := hstep ℓ'
    exact ⟨st₁, st₂, P.en_twin_launch w hst ℓ ℓ' h st₁ st₂ h₁ h₂⟩
  have hHeq : ∀ ℓ : Letter d, P.hitW ((P.toTree hd).lFac R M) (P.inner st (ℓ.1 ℓ.2) B) P.S.card
      (t + 1) (ext w ℓ) = H (ℓ.1 ℓ.2) := by
    intro ℓ
    obtain ⟨st₁, st₂, hT⟩ := htwin ℓ ((1 : Equiv.Perm (Fin d)), ℓ.1 ℓ.2) (hsel0 _).symm
    exact P.en_twin_hitW hd hb _ hB1 (by omega) hRB hMB _ _ _ _ _ _ hT
  have hdiff : ∀ ℓ ℓ' : Letter d, ℓ.1 ℓ.2 = ℓ'.1 ℓ'.2 →
      P.hPot hd R M (t + 1) (ext w ℓ) - P.hPot hd R M (t + 1) (ext w ℓ') ≤ H (ℓ.1 ℓ.2) := by
    intro ℓ ℓ' h
    obtain ⟨st₁, st₂, hT⟩ := htwin ℓ ℓ' h
    have := P.ab_absProb_twin hd hb _ hB1 (by omega) hRB hMB (fun s => s < t + 1) P.S.card (t + 1)
      _ _ _ _ hT
    rw [← hHeq ℓ]
    exact le_trans (le_abs_self _) this
  have hspread : ∀ j₀ : Fin d,
      (selLetters j₀).sup' (selLetters_nonempty j₀) (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ)) -
        (selLetters j₀).inf' (selLetters_nonempty j₀) (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ)) ≤
        H j₀ := by
    intro j₀
    obtain ⟨ℓ₁, hℓ₁, e₁⟩ := Finset.exists_mem_eq_sup' (selLetters_nonempty j₀)
      (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ))
    obtain ⟨ℓ₂, hℓ₂, e₂⟩ := Finset.exists_mem_eq_inf' (selLetters_nonempty j₀)
      (fun ℓ => P.hPot hd R M (t + 1) (ext w ℓ))
    simp only [selLetters, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ₁ hℓ₂
    rw [e₁, e₂]
    have := hdiff ℓ₁ ℓ₂ (by rw [hℓ₁, hℓ₂])
    rwa [hℓ₁] at this
  unfold ehSpread
  rw [show (fun ℓ => P.hitW ((P.toTree hd).lFac R M) (P.inner st (ℓ.1 ℓ.2) B) P.S.card (t + 1)
      (ext w ℓ)) = fun ℓ : Letter d => H (ℓ.1 ℓ.2) from funext hHeq, ab_avgL_slot hd]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₀ _ => hspread j₀) (by positivity)

end DirectedProblem

/-- **ENTRY** (scale.md line 74, balance.tex Lemma `lem:entry`, first half): for each depth `B`,
far launches (far at any sufficiently large scale `Nf`) have uniformly summable entry
probabilities, from any prefix. -/
theorem entry_sum {d : ℕ} (hd : 2 ≤ d) (B : ℕ) : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ Nf : ℕ, N₀ ≤ Nf →
    ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.liveP ((P.toTree hd).onFull Nf (P.entryProb B)) C :=
  entry_sum_core hd B

/-- **EH** (scale.md lines 76–83, balance.tex Lemma `lem:entry`, second half): with `B = 4M + 20`,
the spreads `E_h` have uniformly summable sums over far launches (coupling of the continuations for
different erased sets up to first entry, then the forced extension and the two-endpoint supremum of
`L` from `scale_lemma1_moments`). The constant may depend on `M`. -/
theorem eh_sum {d : ℕ} (hd : 2 ≤ d) : ∀ R : ℕ, ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ Nf : ℕ, N₀ ≤ Nf → ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      UnifRem P.liveP ((P.toTree hd).onFull Nf (P.ehSpread hd R M)) C := by
  classical
  intro R
  obtain ⟨C₁, hC₁⟩ := scale_lemma1_moments hd 1 one_pos one_lt_two
  obtain ⟨M₁, hM₁⟩ := hC₁ R
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨lmin, hlmin, hlow⟩ := s1_lW_lower hd
  set gmin : ℝ := min 1 lmin with hgmin
  have hgmin0 : 0 < gmin := lt_min one_pos hlmin
  have hgmin1 : gmin ≤ 1 := min_le_left _ _
  set B : ℕ := R + M + 2 with hB
  have hK : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    exact_mod_cast this
  set c : ℝ := gmin / ((d.factorial * d : ℕ) : ℝ) with hc
  have hc0 : 0 < c := div_pos hgmin0 hK
  refine ⟨c⁻¹ ^ (B + 1) * max C₁ 0, 3 * (B + 2), fun Nf hNf V _ P => ?_⟩
  have hn : B + 1 ≤ Nf / 3 := by omega
  have hg : ∀ t (w : Word d t) (ℓ : Letter d), 0 ≤ (P.toTree hd).lFac R M t w ℓ :=
    fun t w ℓ => P.ab_lW_nonneg hd R M w ℓ
  have hglive : ∀ t (w : Word d t) ℓ, P.live w → P.live (ext w ℓ) →
      gmin ≤ (P.toTree hd).lFac R M t w ℓ := by
    intro t w ℓ _ hl
    show gmin ≤ (P.toTree hd).lW R M w ℓ
    by_cases hF : (P.toTree hd).FullR R w
    · unfold DeletionTree.lW; rw [if_pos hF]; exact hgmin1
    · exact le_trans (min_le_right _ _) (hlow R M _ (P.toTree hd) t w ℓ hF hl)
  have hpt : ∀ t (w : Word d t), P.liveP t w →
      (P.toTree hd).onFull Nf (P.ehSpread hd R M) t w ≤
        c⁻¹ ^ (B + 1) * P.yW ((P.toTree hd).lFac R M) t w := by
    intro t w hw
    unfold DeletionTree.onFull
    split_ifs with hfar
    · obtain ⟨st, hst⟩ := (P.en_live_iff w).1 hw
      have hb := P.en_ball hd Nf w st hst hfar
      refine le_trans (P.ab_ehSpread_le hd Nf w st hst hfar (B := B) (by omega) hn (by omega)
        (by omega)) ?_
      unfold DirectedProblem.yW
      rw [← am_avgL_smul]
      refine am_avgL_mono fun ℓ => ?_
      by_cases hl : P.live (ext w ℓ)
      · obtain ⟨st₁, hst₁⟩ := (P.en_live_iff _).1 hl
        have hstep : P.step st ℓ = some st₁ := by rw [P.run_ext, hst] at hst₁; exact hst₁
        have hpre := P.en_pre_launch hb (B := B) (by omega) w hst ℓ st₁ hstep
        have h := P.en_hit_le_fail hd hb (ℓ.1 ℓ.2) (B := B) (by omega) hn hg hgmin0 hgmin1 hglive
          t P.S.card (t + 1) (ext w ℓ) st₁ hpre
        rwa [show P.S.card + B + 1 = P.S.card + (B + 1) by omega, P.en_failW_sat] at h
      · rw [P.en_hitW_dead _ _ _ _ _ hl]
        exact mul_nonneg (by positivity) (P.en_failW_nonneg hg _ _ _ _)
    · exact mul_nonneg (by positivity) (P.en_yW_nonneg hg t w)
  intro k t0 w0
  refine le_trans (s1_remSum_mono P.liveP 0 (fun t _ w hw => hpt t w hw) k t0 w0 (Nat.zero_le _)) ?_
  rw [s1_remSum_smul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hw0 : P.live w0
  · refine le_trans (P.en_remSum_yW_le hd hg k t0 w0) (le_trans ?_ (le_max_left _ _))
    have h := (hM₁ M hM P.S.card (P.toTree hd) t0 w0 hw0 (k + P.S.card + 1)).2
    have e : (fun t w s => stepProd ((P.toTree hd).lFac R M) t w s ^ (1 : ℝ)) =
        fun t w s => stepProd ((P.toTree hd).lFac R M) t w s := by
      funext t w s; exact Real.rpow_one _
    rw [e] at h
    exact h
  · rw [s1_remSum_dead P.liveP _ w0 hw0]
    exact le_max_right _ _

end CritFPTAS
