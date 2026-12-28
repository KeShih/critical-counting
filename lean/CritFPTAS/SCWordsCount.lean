import CritFPTAS.d6phiFinal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SC-WORDS: the (W3) description count machinery and the description sets (`SCWordsCount`)

Obligation `scwords` (spin-core cluster SC-WORDS). Design log: `reports/SCWORDS-design.md`.
This module is **sorry-free**: definitions and proved lemmas only. The frozen node statements and
the targets are in `SCWordsNodes.lean`.

## Source

`proof/words.md` §1 (`words.md:27–32`): "There is a fixed `θ<d^{-1/2}` such that, for every `η>0`,
the number of descriptions and the sum of absolute coefficient bounds times the sup norms of their
functions are bounded, respectively, by `C_η^{1+k} e^{ηl}`, `C_η^{1+k} e^{ηl}θ^l`. Here the count
excludes translations and the positions of participating permanent obstacles." §5 (`words.md:132–134`):
"A continuation, apart from its length, records only the success or exhaustion alternative and
boundedly many choices at the end … With `O(1+k)` nonnegative lengths of total `l` the number of
allocations is bounded by `C_η^{1+k} e^{ηl}`, by bounding coefficients of a product of geometric series
at `e^{-η}` … The lengths at these possibly nonconstant choices thus use disjoint positions of the
original intervals and consumed gaps. Their sum is at most `C(1+k)+l`. Using `1+m≤C_η e^{ηm}` and
decreasing `η` in each separate allocation proves (W3)."

## Contents

* §§1–5, 7 (**promoted verbatim** from the probe module `Probe3W3XCount.lean`, sha256
  `d8f40cce…`, W3X track of probe round 3; only the namespace changed): description trees `DTree`,
  their leaves `leaves`, `StageOK`, `atLen`, `count`; the Kraft potential `kraft_le_one`;
  `desc_count`; the constant `Ceta`, `one_le_Ceta`, `Ceta_le` (`C_η ≤ 162·D·Cv·A²·e^{C₀/2}·η^{-5}`);
  `w3_count`, `w3_count_exists`, `w3_coef`; the non-vacuity tree `exTree` (`exTree_count`: `Cv·A·(D·l+1)`
  descriptions at every `l ≤ M`). The first argument of `leaves`/`count` is the **position multiplier**
  `D` of a nonconstant choice (`D·m + 1` options in a working interval of length `m`); the probe called
  it `d`, but it is only a natural number and may be chosen as `max d ((d-1)^2)` (W3X-lean §2.5).
* §8 (promoted, then made **unconditional**): `sum_len_le_of_disjoint`, and `w3_pos`: (T), (N2), (N),
  (C) for the actual final free words of the root state machine, now proved from the **root**
  theorems `CritFPTAS.SC.Phi.lemmaN`, `lemmaC`, `lemmaT_word`, `lemmaC_bound` (`d6phiFinal`), where the
  probe had them as hypotheses (`w3_pos_root`); `prod_pos_le`.
* §9 (new): the description sets `descSet`, `attSet` (normalized final free words and attached pieces of
  degree `k` and continuation length `l`), the path hypotheses `PathHyps` of a description tree, and the
  span clause `span_free`, `span_att`, `descSet_span`.

Reused (exact names): `CritFPTAS.SC.Phi.{WWord, Rec, Rec.span, Item, InitOK, finals, words, attached,
WWord.shift, Inv, final_facts, lemmaN, lemmaC, lemmaT_word, lemmaC_bound, mem_words}` (root); the
whole proved content of `CritFPTAS.Probe3W3X` §§1–5, 7, 8 (`Probe3W3XCount.lean`, not in the root;
promoted here).
-/

namespace CritFPTAS.SC.Words

open Real

/-! ## 1. Description trees -/

/-- A description tree (see the module docstring). Children are indexed by `ℕ`; only the indices
below the arity are used. -/
inductive DTree
  | leaf (c : ℝ)
  | orig (n : ℕ) (kids : ℕ → DTree)
  | stage (n : ℕ) (kids : ℕ → DTree)
  | run (M : ℕ) (kids : ℕ → DTree)
  | pos (m : ℕ) (kids : ℕ → DTree)

/-- The data accumulated along a root-to-leaf path. -/
structure LeafRec where
  /-- product of the originals-data arities (D1) -/
  ao : ℕ
  /-- number of stage records (D2) -/
  ns : ℕ
  /-- number of (integrated) runs (D3) -/
  nr : ℕ
  /-- total continuation length `l` (sum of the run lengths, re-traversals included) -/
  len : ℕ
  /-- number of nonconstant position choices (D4) -/
  np : ℕ
  /-- sum of the working-interval lengths `Σ_j |W_j|` -/
  ws : ℕ
  /-- coefficient times sup norm of the description -/
  cf : ℝ

/-- The leaves of a description tree, with multiplicity one per root-to-leaf path. -/
def leaves (d : ℕ) : DTree → List LeafRec
  | .leaf c => [⟨1, 0, 0, 0, 0, 0, c⟩]
  | .orig n k => (List.range n).flatMap fun i =>
      (leaves d (k i)).map fun p => { p with ao := n * p.ao }
  | .stage n k => (List.range n).flatMap fun i =>
      (leaves d (k i)).map fun p => { p with ns := p.ns + 1 }
  | .run M k => (List.range (M + 1)).flatMap fun a =>
      (leaves d (k a)).map fun p => { p with nr := p.nr + 1, len := a + p.len }
  | .pos m k => (List.range (d * m + 1)).flatMap fun i =>
      (leaves d (k i)).map fun p => { p with np := p.np + 1, ws := m + p.ws }

/-- Every stage node has at most `A` options ("one bounded-alphabet record per stage"). -/
def StageOK (A : ℕ) : DTree → Prop
  | .leaf _ => True
  | .orig _ k => ∀ i, StageOK A (k i)
  | .stage n k => n ≤ A ∧ ∀ i, StageOK A (k i)
  | .run _ k => ∀ i, StageOK A (k i)
  | .pos _ k => ∀ i, StageOK A (k i)

/-- The descriptions at continuation length `l`. -/
def atLen (d : ℕ) (t : DTree) (l : ℕ) : List LeafRec := (leaves d t).filter fun p => p.len = l

/-- The number of descriptions at continuation length `l`. -/
def count (d : ℕ) (t : DTree) (l : ℕ) : ℕ := (atLen d t l).length

/-! ## 2. List helpers -/

theorem sum_flatMap_map {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_range_le_mul (n : ℕ) (f : ℕ → ℝ) (c : ℝ) (h : ∀ i < n, f i ≤ c) :
    ((List.range n).map f).sum ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have := ih (fun i hi => h i (by omega))
    have h' := h n (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast; linarith

theorem one_sub_mul_geom (x : ℝ) (n : ℕ) :
    (1 - x) * ((List.range n).map fun a => x ^ a).sum = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, mul_add, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

theorem list_sum_le_sum {α : Type*} (L : List α) (f g : α → ℝ) (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem list_sum_nonneg {α : Type*} (L : List α) (f : α → ℝ) (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum := by
  have := list_sum_le_sum L (fun _ => 0) f h
  simpa using this

/-- `#(filter) · w₀ ≤ Σ w` when `w ≥ 0` and `w ≥ w₀` on the filtered elements. -/
theorem length_filter_mul_le {α : Type*} (L : List α) (P : α → Bool) (w : α → ℝ) (w₀ : ℝ)
    (h0 : ∀ a ∈ L, 0 ≤ w a) (h1 : ∀ a ∈ L, P a = true → w₀ ≤ w a) :
    ((L.filter P).length : ℝ) * w₀ ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun b hb => h0 b (by simp [hb])) (fun b hb hP => h1 b (by simp [hb]) hP)
    by_cases hPa : P a = true
    · simp only [List.filter_cons, hPa, if_true, List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      have := h1 a (by simp) hPa
      linarith
    · simp only [List.filter_cons, hPa, List.map_cons, List.sum_cons]
      simp only [Bool.false_eq_true, if_false]
      have := h0 a (by simp)
      linarith

theorem sum_filter_le {α : Type*} (L : List α) (P : α → Bool) (w : α → ℝ)
    (h0 : ∀ a ∈ L, 0 ≤ w a) : ((L.filter P).map w).sum ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun b hb => h0 b (by simp [hb]))
    by_cases hPa : P a = true
    · simp only [List.filter_cons, hPa, if_true, List.map_cons, List.sum_cons]; linarith
    · simp only [List.filter_cons, hPa, Bool.false_eq_true, if_false, List.map_cons,
        List.sum_cons]
      have := h0 a (by simp); linarith

/-! ## 3. The Kraft potential -/

/-- The weight of a leaf: `x^{len} x^{ws} (1−x)^{nr} (η/d)^{np} / (ao · A^{ns})`. -/
noncomputable def wt (d A : ℕ) (x η : ℝ) (p : LeafRec) : ℝ :=
  x ^ p.len * x ^ p.ws * (1 - x) ^ p.nr * (η / d) ^ p.np / (p.ao * (A : ℝ) ^ p.ns)

theorem leaves_ao_pos {d : ℕ} : ∀ t : DTree, ∀ p ∈ leaves d t, 1 ≤ p.ao
  | .leaf c => by intro p hp; simp [leaves] at hp; subst hp; simp
  | .orig n k => by
    intro p hp
    simp only [leaves, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨i, hi, q, hq, rfl⟩ := hp
    have := leaves_ao_pos (k i) q hq
    show 1 ≤ n * q.ao
    nlinarith
  | .stage n k => by
    intro p hp
    simp only [leaves, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨i, _, q, hq, rfl⟩ := hp
    exact leaves_ao_pos (k i) q hq
  | .run M k => by
    intro p hp
    simp only [leaves, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨i, _, q, hq, rfl⟩ := hp
    exact leaves_ao_pos (k i) q hq
  | .pos m k => by
    intro p hp
    simp only [leaves, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨i, _, q, hq, rfl⟩ := hp
    exact leaves_ao_pos (k i) q hq

theorem wt_nonneg {d A : ℕ} {x η : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η) (p : LeafRec) :
    0 ≤ wt d A x η p := by
  unfold wt
  have : 0 ≤ 1 - x := by linarith
  positivity

/-- The position-node cost: `(d m + 1)(η/d) e^{−ηm} ≤ 1` for `0 < η ≤ d` (`1 + m ≤ C_η e^{ηm}`,
`words.md:129`). -/
theorem pos_cost_le {d : ℕ} {η : ℝ} (hd : 1 ≤ d) (hη : 0 < η) (hηd : η ≤ d) (m : ℕ) :
    ((d * m + 1 : ℕ) : ℝ) * (exp (-η) ^ m * (η / d)) ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : exp (-η) ^ m = exp (-(η * m)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [he]
  have hexp := Real.add_one_le_exp (η * m)
  have hpos := Real.exp_pos (η * m)
  have key : ((d * m + 1 : ℕ) : ℝ) * (η / d) ≤ exp (η * m) := by
    push_cast
    have : ((d : ℝ) * m + 1) * (η / d) = η * m + η / d := by field_simp
    rw [this]
    have : η / d ≤ 1 := by rw [div_le_one hd']; exact hηd
    linarith
  calc ((d * m + 1 : ℕ) : ℝ) * (exp (-(η * m)) * (η / d))
      = (((d * m + 1 : ℕ) : ℝ) * (η / d)) * exp (-(η * m)) := by ring
    _ ≤ exp (η * m) * exp (-(η * m)) := by
        apply mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem node_sum (L : List ℕ) (g : ℕ → List LeafRec) (upd : ℕ → LeafRec → LeafRec)
    (w : LeafRec → ℝ) (fac : ℕ → ℝ) (hupd : ∀ i p, w (upd i p) = fac i * w p) :
    ((L.flatMap fun i => (g i).map (upd i)).map w).sum =
      (L.map fun i => fac i * ((g i).map w).sum).sum := by
  rw [sum_flatMap_map]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  exact hupd i p

theorem wt_orig (d A : ℕ) (x η : ℝ) (n : ℕ) (p : LeafRec) :
    wt d A x η { p with ao := n * p.ao } = (1 / n) * wt d A x η p := by
  simp only [wt]; push_cast; ring

theorem wt_stage (d A : ℕ) (x η : ℝ) (p : LeafRec) :
    wt d A x η { p with ns := p.ns + 1 } = (1 / A) * wt d A x η p := by
  simp only [wt, pow_succ]; ring

theorem wt_run (d A : ℕ) (x η : ℝ) (a : ℕ) (p : LeafRec) :
    wt d A x η { p with nr := p.nr + 1, len := a + p.len } = ((1 - x) * x ^ a) * wt d A x η p := by
  simp only [wt, pow_succ, pow_add]; ring

theorem wt_pos (d A : ℕ) (x η : ℝ) (m : ℕ) (p : LeafRec) :
    wt d A x η { p with np := p.np + 1, ws := m + p.ws } = (x ^ m * (η / d)) * wt d A x η p := by
  simp only [wt, pow_succ, pow_add]; ring

/-- Children with potential `≤ 1` and nonnegative factors: `Σ fac·Φ ≤ Σ fac`. -/
theorem node_le (L : List ℕ) (fac Φ : ℕ → ℝ) (hfac : ∀ i ∈ L, 0 ≤ fac i)
    (hΦ : ∀ i ∈ L, Φ i ≤ 1) : (L.map fun i => fac i * Φ i).sum ≤ (L.map fac).sum := by
  apply list_sum_le_sum
  intro i hi
  have := hfac i hi
  have := hΦ i hi
  nlinarith

/-- **Kraft inequality for description trees**: `Σ_leaves wt ≤ 1`, for every `0 < η ≤ d`. -/
theorem kraft_le_one {d A : ℕ} {η : ℝ} (hd : 1 ≤ d) (hη : 0 < η) (hηd : η ≤ d) :
    ∀ t : DTree, StageOK A t → ((leaves d t).map (wt d A (exp (-η)) η)).sum ≤ 1
  | .leaf c => by intro _; simp [leaves, wt]
  | .orig n k => by
    intro hst
    simp only [leaves]
    rw [node_sum _ _ _ _ (fun _ => 1 / (n : ℝ)) (fun i p => wt_orig d A _ η n p)]
    refine le_trans (node_le _ _ _ (fun i _ => by positivity)
      (fun i _ => kraft_le_one hd hη hηd (k i) (hst i))) ?_
    have := sum_range_le_mul n (fun _ => 1 / (n : ℝ)) (1 / n) (fun _ _ => le_rfl)
    refine le_trans this ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      rw [mul_one_div_cancel this]
  | .stage n k => by
    intro hst
    obtain ⟨hnA, hst⟩ := hst
    simp only [leaves]
    rw [node_sum _ _ _ _ (fun _ => 1 / (A : ℝ)) (fun i p => wt_stage d A _ η p)]
    refine le_trans (node_le _ _ _ (fun i _ => by positivity)
      (fun i _ => kraft_le_one hd hη hηd (k i) (hst i))) ?_
    have := sum_range_le_mul n (fun _ => 1 / (A : ℝ)) (1 / A) (fun _ _ => le_rfl)
    refine le_trans this ?_
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp
    · have hA : (0 : ℝ) < A := by exact_mod_cast h
      rw [mul_one_div, div_le_one hA]; exact_mod_cast hnA
  | .run M k => by
    intro hst
    have hx0 := (Real.exp_pos (-η)).le
    have hx1 : exp (-η) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    simp only [leaves]
    rw [node_sum _ _ _ _ (fun a => (1 - exp (-η)) * exp (-η) ^ a) (fun a p => wt_run d A _ η a p)]
    refine le_trans (node_le _ _ _ (fun a _ => by have : 0 ≤ 1 - exp (-η) := by linarith
                                                  positivity)
      (fun a _ => kraft_le_one hd hη hηd (k a) (hst a))) ?_
    rw [List.sum_map_mul_left, one_sub_mul_geom]
    have : 0 ≤ exp (-η) ^ (M + 1) := pow_nonneg hx0 _
    linarith
  | .pos m k => by
    intro hst
    have hx0 := (Real.exp_pos (-η)).le
    simp only [leaves]
    rw [node_sum _ _ _ _ (fun _ => exp (-η) ^ m * (η / d)) (fun i p => wt_pos d A _ η m p)]
    refine le_trans (node_le _ _ _ (fun i _ => by positivity)
      (fun i _ => kraft_le_one hd hη hηd (k i) (hst i))) ?_
    refine le_trans (sum_range_le_mul _ _ _ (fun _ _ => le_rfl)) ?_
    exact pos_cost_le hd hη hηd m

/-! ## 4. The count at a fixed rate -/

/-- **The description count, general form**: if every description at length `l` has
`ao ≤ Fo`, `ns ≤ S`, `nr ≤ R`, `np ≤ P`, `ws ≤ W`, then
`count · x^l x^W (1−x)^R (η/d)^P / (Fo A^S) ≤ 1` with `x = e^{−η}`, for every `0 < η ≤ d`. -/
theorem desc_count {d A : ℕ} {η : ℝ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hη : 0 < η) (hηd : η ≤ d)
    (t : DTree) (hst : StageOK A t) (l : ℕ) (Fo : ℝ) (S R P W : ℕ)
    (hpath : ∀ p ∈ atLen d t l, (p.ao : ℝ) ≤ Fo ∧ p.ns ≤ S ∧ p.nr ≤ R ∧ p.np ≤ P ∧ p.ws ≤ W) :
    (count d t l : ℝ) * (exp (-η) ^ l * exp (-η) ^ W * (1 - exp (-η)) ^ R * (η / d) ^ P /
      (Fo * (A : ℝ) ^ S)) ≤ 1 := by
  set x := exp (-η) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hxdef, Real.exp_lt_one_iff]; linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hηd' : 0 < η / d := div_pos hη hd'
  have hηd1 : η / d ≤ 1 := by rw [div_le_one hd']; exact hηd
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  refine le_trans (length_filter_mul_le (leaves d t) (fun p => decide (p.len = l))
    (wt d A x η) _ (fun p _ => wt_nonneg hx0.le hx1.le hη.le p) ?_) (kraft_le_one hd hη hηd t hst)
  intro p hp hl
  have hl' : p.len = l := by simpa using hl
  have hpl : p ∈ atLen d t l := by simp [atLen, hp, hl']
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpath p hpl
  have hao : (1 : ℝ) ≤ p.ao := by exact_mod_cast leaves_ao_pos t p hp
  have hden : (0 : ℝ) < p.ao * (A : ℝ) ^ p.ns := by positivity
  have hdenle : (p.ao : ℝ) * (A : ℝ) ^ p.ns ≤ Fo * (A : ℝ) ^ S :=
    mul_le_mul h1 (pow_le_pow_right₀ hA' h2) (by positivity) (by linarith)
  unfold wt
  rw [hl']
  apply div_le_div₀ (by positivity) _ hden hdenle
  have e1 : x ^ W ≤ x ^ p.ws := pow_le_pow_of_le_one hx0.le hx1.le h5
  have e2 : (1 - x) ^ R ≤ (1 - x) ^ p.nr := pow_le_pow_of_le_one (by linarith) (by linarith) h3
  have e3 : (η / d) ^ P ≤ (η / d) ^ p.np := pow_le_pow_of_le_one hηd'.le hηd1 h4
  have hxl : 0 ≤ x ^ l := by positivity
  have p1 : 0 ≤ (1 - x) ^ R := pow_nonneg (by linarith) _
  have p2 : 0 ≤ (η / d) ^ P := by positivity
  have p3 : 0 ≤ x ^ W := by positivity
  calc x ^ l * x ^ W * (1 - x) ^ R * (η / d) ^ P
      ≤ x ^ l * x ^ p.ws * (1 - x) ^ R * (η / d) ^ P := by gcongr
    _ ≤ x ^ l * x ^ p.ws * (1 - x) ^ p.nr * (η / d) ^ P := by gcongr
    _ ≤ x ^ l * x ^ p.ws * (1 - x) ^ p.nr * (η / d) ^ p.np := by gcongr

/-! ## 5. (W3) for every `η` -/

/-- **The (W3) constant** `C_η = Cv·A²·(2d/η)·e^{ηC₀/2} / (1 − e^{−η/2})⁴` (derivation B §2.3 N6,
derivation A §2.7, after `η ↦ η/2`). -/
noncomputable def Ceta (d Cv A C0 : ℕ) (η : ℝ) : ℝ :=
  Cv * (A : ℝ) ^ 2 * (2 * d / η) * exp (η * C0 / 2) / (1 - exp (-(η / 2))) ^ 4

theorem one_le_Ceta {d Cv A C0 : ℕ} {η : ℝ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hCv : 1 ≤ Cv)
    (hη : 0 < η) (hη1 : η ≤ 1) : 1 ≤ Ceta d Cv A C0 η := by
  unfold Ceta
  have hx0 : 0 < exp (-(η / 2)) := Real.exp_pos _
  have hx1 : exp (-(η / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hb : 0 < (1 - exp (-(η / 2))) ^ 4 := pow_pos (by linarith) 4
  have hb1 : (1 - exp (-(η / 2))) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [le_div_iff₀ hb]
  have hCv' : (1 : ℝ) ≤ Cv := by exact_mod_cast hCv
  have hA' : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hA)
  have hd2 : (1 : ℝ) ≤ 2 * d / η := by
    rw [le_div_iff₀ hη]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hG : (1 : ℝ) ≤ exp (η * C0 / 2) := Real.one_le_exp (by positivity)
  have h1 : (1 : ℝ) ≤ Cv * (A : ℝ) ^ 2 * (2 * d / η) * exp (η * C0 / 2) := by
    have := mul_le_mul hCv' hA' zero_le_one (by linarith)
    have := mul_le_mul this hd2 zero_le_one (by positivity)
    have := mul_le_mul this hG zero_le_one (by positivity)
    simpa using this
  nlinarith

/-- **(W3) for every `η ∈ (0,1]`, with integrated runs** (derivation A §2.7 (W3∀)(a); derivation
B §2.3): every description tree of a degree-`k` final word whose descriptions at length `l` satisfy
the named path hypotheses has at most `C_η^{1+k} e^{ηl}` descriptions at length `l`. The constant
`C_η = Ceta d Cv A C0 η` depends only on `(d, Cv, A, C₀, η)`. -/
theorem w3_count {d Cv A C0 : ℕ} {η : ℝ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hCv : 1 ≤ Cv)
    (hη : 0 < η) (hη1 : η ≤ 1) (k l : ℕ) (t : DTree) (hst : StageOK A t)
    (hD1 : ∀ p ∈ atLen d t l, p.ao ≤ Cv ^ k)
    (hT : ∀ p ∈ atLen d t l, p.ns ≤ 2 * k)
    (hN2 : ∀ p ∈ atLen d t l, p.nr ≤ 2 * p.ns)
    (hN : ∀ p ∈ atLen d t l, p.np ≤ k)
    (hC : ∀ p ∈ atLen d t l, p.ws ≤ C0 * k + l) :
    (count d t l : ℝ) ≤ Ceta d Cv A C0 η ^ (1 + k) * exp (η * l) := by
  have hη2 : 0 < η / 2 := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hη2d : η / 2 ≤ d := by linarith
  have H := desc_count (A := A) hd hA hη2 hη2d t hst l ((Cv : ℝ) ^ k) (2 * k) (4 * k) k
    (C0 * k + l) (fun p hp => ⟨by exact_mod_cast hD1 p hp, hT p hp,
      by have := hN2 p hp; have := hT p hp; omega, hN p hp, hC p hp⟩)
  set a := exp (-(η / 2)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by rw [ha, Real.exp_lt_one_iff]; linarith
  have hb : 0 < 1 - a := by linarith
  have hCvk : (0 : ℝ) < (Cv : ℝ) ^ k * (A : ℝ) ^ (2 * k) := by
    have : (0 : ℝ) < Cv := by exact_mod_cast (show 0 < Cv by omega)
    have : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
    positivity
  set w₀ := a ^ l * a ^ (C0 * k + l) * (1 - a) ^ (4 * k) * (η / 2 / d) ^ k /
    ((Cv : ℝ) ^ k * (A : ℝ) ^ (2 * k)) with hw₀
  have hw₀pos : 0 < w₀ := by
    have : 0 < η / 2 / d := by positivity
    positivity
  -- `C_η^k e^{ηl} w₀ = 1`
  have hpow : ∀ n : ℕ, a ^ n = exp (-(η / 2) * n) := by
    intro n; rw [ha, ← Real.exp_nat_mul]; ring_nf
  have hG : exp (η * C0 / 2) ^ k * a ^ (C0 * k) = 1 := by
    rw [hpow, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp
  have hE : exp (η * l) * (a ^ l * a ^ l) = 1 := by
    rw [hpow, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have hdη : (2 * d / η) ^ k * (η / 2 / d) ^ k = 1 := by
    rw [← mul_pow]
    have : 2 * (d : ℝ) / η * (η / 2 / d) = 1 := by field_simp
    rw [this, one_pow]
  have hkey : Ceta d Cv A C0 η ^ k * exp (η * l) * w₀ = 1 := by
    have hb4 : ((1 - a) ^ 4) ^ k ≠ 0 := by positivity
    calc Ceta d Cv A C0 η ^ k * exp (η * l) * w₀
        = ((Cv : ℝ) ^ k * (A : ℝ) ^ (2 * k) / ((Cv : ℝ) ^ k * (A : ℝ) ^ (2 * k))) *
            ((2 * d / η) ^ k * (η / 2 / d) ^ k) * (exp (η * C0 / 2) ^ k * a ^ (C0 * k)) *
            (exp (η * l) * (a ^ l * a ^ l)) * ((1 - a) ^ (4 * k) / ((1 - a) ^ 4) ^ k) := by
          rw [hw₀]; unfold Ceta; rw [← ha]
          rw [div_pow, mul_pow, mul_pow, mul_pow, pow_mul, pow_add, pow_mul]
          field_simp
          ring
      _ = 1 := by
          rw [div_self hCvk.ne', hdη, hG, hE, ← pow_mul, div_self (by positivity)]
          ring
  have hcount : (count d t l : ℝ) ≤ Ceta d Cv A C0 η ^ k * exp (η * l) := by
    have H' : (count d t l : ℝ) * w₀ ≤ 1 := by
      have e : exp (-(η / 2)) ^ l * exp (-(η / 2)) ^ (C0 * k + l) *
          (1 - exp (-(η / 2))) ^ (4 * k) * (η / 2 / d) ^ k / ((Cv : ℝ) ^ k * (A : ℝ) ^ (2 * k)) =
          w₀ := by rw [hw₀]
      rw [← e]; exact H
    have : (count d t l : ℝ) * w₀ ≤ (Ceta d Cv A C0 η ^ k * exp (η * l)) * w₀ := by
      rw [hkey]; exact H'
    exact le_of_mul_le_mul_right this hw₀pos
  have hC1 := one_le_Ceta (C0 := C0) hd hA hCv hη hη1
  calc (count d t l : ℝ) ≤ Ceta d Cv A C0 η ^ k * exp (η * l) := hcount
    _ ≤ Ceta d Cv A C0 η ^ (1 + k) * exp (η * l) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact pow_le_pow_right₀ hC1 (by omega)

/-- **The constant is polynomial in `1/η`**: `C_η ≤ 162·d·Cv·A²·e^{C₀/2}·η^{−5}` for `η ∈ (0,1]`
(derivation A §2.7: `C(d,g)·η^{−5}`; derivation B §2.5: `162·d·C_o A² … η^{−5}`). -/
theorem Ceta_le {d Cv A C0 : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Ceta d Cv A C0 η ≤ 162 * d * Cv * (A : ℝ) ^ 2 * exp ((C0 : ℝ) / 2) / η ^ 5 := by
  unfold Ceta
  have hx := Real.add_one_le_exp (η / 2)
  have hepos := Real.exp_pos (η / 2)
  have hinv : exp (-(η / 2)) = 1 / exp (η / 2) := by rw [Real.exp_neg, one_div]
  have h1 : η / 3 ≤ 1 - exp (-(η / 2)) := by
    rw [hinv, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hepos]
    nlinarith
  have hη3 : 0 < η / 3 := by linarith
  have h4 : (η / 3) ^ 4 ≤ (1 - exp (-(η / 2))) ^ 4 := pow_le_pow_left₀ hη3.le h1 4
  have hG : exp (η * C0 / 2) ≤ exp ((C0 : ℝ) / 2) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ C0 := by positivity
    nlinarith
  have hnum : 0 ≤ (Cv : ℝ) * (A : ℝ) ^ 2 * (2 * d / η) * exp (η * C0 / 2) := by positivity
  calc (Cv : ℝ) * (A : ℝ) ^ 2 * (2 * d / η) * exp (η * C0 / 2) / (1 - exp (-(η / 2))) ^ 4
      ≤ (Cv : ℝ) * (A : ℝ) ^ 2 * (2 * d / η) * exp ((C0 : ℝ) / 2) / (η / 3) ^ 4 := by
        apply div_le_div₀ (by positivity) _ (by positivity) h4
        gcongr
    _ = 162 * d * Cv * (A : ℝ) ^ 2 * exp ((C0 : ℝ) / 2) / η ^ 5 := by
        field_simp
        ring

/-- **(W3) for every `η > 0`, constant first** (W-1 of derivation B; SC-WORDS form of derivation
A §4): for every `η > 0` there is `C ≥ 1`, chosen before `k`, `l` and the tree, with
`count ≤ C^{1+k} e^{ηl}` for every description tree satisfying the named hypotheses. -/
theorem w3_count_exists {d Cv A C0 : ℕ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hCv : 1 ≤ Cv) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧ ∀ (k l : ℕ) (t : DTree), StageOK A t →
      (∀ p ∈ atLen d t l, p.ao ≤ Cv ^ k) → (∀ p ∈ atLen d t l, p.ns ≤ 2 * k) →
      (∀ p ∈ atLen d t l, p.nr ≤ 2 * p.ns) → (∀ p ∈ atLen d t l, p.np ≤ k) →
      (∀ p ∈ atLen d t l, p.ws ≤ C0 * k + l) →
      (count d t l : ℝ) ≤ C ^ (1 + k) * exp (η * l) := by
  intro η hη
  have hm : 0 < min η 1 := lt_min hη one_pos
  refine ⟨Ceta d Cv A C0 (min η 1), one_le_Ceta hd hA hCv hm (min_le_right _ _), ?_⟩
  intro k l t hst h1 h2 h3 h4 h5
  refine le_trans (w3_count hd hA hCv hm (min_le_right _ _) k l t hst h1 h2 h3 h4 h5) ?_
  apply mul_le_mul_of_nonneg_left _ (by
    have := one_le_Ceta (C0 := C0) hd hA hCv hm (min_le_right _ _); positivity)
  apply Real.exp_le_exp.mpr
  have : (0 : ℝ) ≤ l := by positivity
  nlinarith [min_le_left η 1]

theorem list_sum_le_length_mul {α : Type*} (L : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ a ∈ L, f a ≤ B) : (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih (fun b hb => h b (by simp [hb]))
    have := h a (by simp)
    push_cast; linarith

/-- **(W3)(b), the coefficient sum** (derivation A §2.8; derivation B §2.4 K4): if every description
at length `l` has `|coef|·‖fun‖ ≤ Ko^k · Kst^{stages} · Krun^{runs} · θ^{l}` (K4: the originals'
coefficients, a bounded constant per stage, the integrated run bound `K_run θ^a` per run, see
`runFactor_abs_le`), then `Σ |coef|·‖fun‖ ≤ C_η^{1+k} e^{ηl} (Ko Kst² Krun⁴)^k θ^l`. -/
theorem w3_coef {d Cv A C0 : ℕ} {η : ℝ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hCv : 1 ≤ Cv)
    (hη : 0 < η) (hη1 : η ≤ 1) (k l : ℕ) (t : DTree) (hst : StageOK A t)
    (hD1 : ∀ p ∈ atLen d t l, p.ao ≤ Cv ^ k)
    (hT : ∀ p ∈ atLen d t l, p.ns ≤ 2 * k)
    (hN2 : ∀ p ∈ atLen d t l, p.nr ≤ 2 * p.ns)
    (hN : ∀ p ∈ atLen d t l, p.np ≤ k)
    (hC : ∀ p ∈ atLen d t l, p.ws ≤ C0 * k + l)
    {θ Ko Kst Krun : ℝ} (hθ : 0 ≤ θ) (hKo : 0 ≤ Ko) (hKst : 1 ≤ Kst) (hKrun : 1 ≤ Krun)
    (hK4 : ∀ p ∈ atLen d t l, |p.cf| ≤ Ko ^ k * Kst ^ p.ns * Krun ^ p.nr * θ ^ p.len) :
    ((atLen d t l).map fun p => |p.cf|).sum ≤
      Ceta d Cv A C0 η ^ (1 + k) * exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * θ ^ l) := by
  have hB : ∀ p ∈ atLen d t l, |p.cf| ≤ (Ko * Kst ^ 2 * Krun ^ 4) ^ k * θ ^ l := by
    intro p hp
    have hlen : p.len = l := by
      simp only [atLen, List.mem_filter, decide_eq_true_eq] at hp; exact hp.2
    have h1 := hK4 p hp
    have hs : Kst ^ p.ns ≤ Kst ^ (2 * k) := pow_le_pow_right₀ hKst (hT p hp)
    have hr : Krun ^ p.nr ≤ Krun ^ (4 * k) :=
      pow_le_pow_right₀ hKrun (by have := hN2 p hp; have := hT p hp; omega)
    rw [hlen] at h1
    calc |p.cf| ≤ Ko ^ k * Kst ^ p.ns * Krun ^ p.nr * θ ^ l := h1
      _ ≤ Ko ^ k * Kst ^ (2 * k) * Krun ^ (4 * k) * θ ^ l := by gcongr
      _ = (Ko * Kst ^ 2 * Krun ^ 4) ^ k * θ ^ l := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hc := w3_count hd hA hCv hη hη1 k l t hst hD1 hT hN2 hN hC
  have hB0 : 0 ≤ (Ko * Kst ^ 2 * Krun ^ 4) ^ k * θ ^ l := by
    have : 0 ≤ Kst := by linarith
    have : 0 ≤ Krun := by linarith
    positivity
  calc ((atLen d t l).map fun p => |p.cf|).sum
      ≤ ((atLen d t l).length : ℝ) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * θ ^ l) :=
        list_sum_le_length_mul _ _ _ hB
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hB0

/-! ## 7. Non-vacuity: a tree with unbounded continuation lengths satisfying all hypotheses -/

/-- One original (degree `k = 1`, `Cv` options), one stage record (`A` options), one integrated run
of any length `a ≤ M`, then one position choice in a working interval of length `a` (the run's own
span), then a leaf. -/
def exTree (Cv A M : ℕ) : DTree :=
  .orig Cv fun _ => .stage A fun _ => .run M fun a => .pos a fun _ => .leaf 1

theorem exTree_hyps (d Cv A M l : ℕ) :
    StageOK A (exTree Cv A M) ∧ ∀ p ∈ atLen d (exTree Cv A M) l,
      p.ao ≤ Cv ^ 1 ∧ p.ns ≤ 2 * 1 ∧ p.nr ≤ 2 * p.ns ∧ p.np ≤ 1 ∧ p.ws ≤ 0 * 1 + l := by
  refine ⟨by simp [exTree, StageOK], ?_⟩
  intro p hp
  simp only [atLen, exTree, leaves, List.mem_filter, List.mem_flatMap, List.mem_range,
    List.mem_map, List.mem_singleton, decide_eq_true_eq] at hp
  obtain ⟨⟨i, _, q, ⟨j, _, r, ⟨a, _, s, ⟨b, _, u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩ := hp
  subst hu
  simp only [pow_one] at hl ⊢
  omega

theorem sum_range_indicator (n l c : ℕ) (hl : l < n) :
    ((List.range n).map fun a => if a = l then c else 0).sum = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    rcases Nat.lt_or_ge l n with h | h
    · rw [ih h]; simp; omega
    · have hln : l = n := by omega
      subst hln
      have h0 : ((List.range l).map fun a => if a = l then c else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        simp [show a ≠ l by omega]
      rw [h0]; simp

theorem sum_range_const (n c : ℕ) : ((List.range n).map fun _ => c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; ring

/-- **Non-vacuity**: `exTree` satisfies all hypotheses of `w3_count` at `k = 1` and has
`Cv·A·(d·l+1)` descriptions at every length `l ≤ M` (unbounded in `l`). -/
theorem exTree_count (d Cv A M l : ℕ) (hl : l ≤ M) :
    count d (exTree Cv A M) l = Cv * A * (d * l + 1) := by
  unfold count atLen
  rw [← List.countP_eq_length_filter]
  simp only [exTree, leaves, List.countP_flatMap, List.countP_map, List.countP_cons,
    List.countP_nil, Function.comp_def, add_zero, zero_add]
  have hin : ∀ a : ℕ, ((List.range (d * a + 1)).map fun _ =>
      (if decide (a = l) = true then 1 else 0 : ℕ)).sum = if a = l then d * l + 1 else 0 := by
    intro a
    rw [sum_range_const]
    by_cases h : a = l
    · subst h; simp
    · simp [h]
  simp only [hin]
  rw [sum_range_indicator (M + 1) l (d * l + 1) (by omega), sum_range_const, sum_range_const]
  ring

/-! ## 8. Bridge to the root state machine (d6phi): hypotheses (N) and (C) for actual words -/

/-- The union of the intervals of a list. -/
def ivUnion (L : List (ℕ × ℕ)) : Finset ℕ := L.foldr (fun I acc => Finset.Icc I.1 I.2 ∪ acc) ∅

theorem mem_ivUnion {L : List (ℕ × ℕ)} {x : ℕ} : x ∈ ivUnion L ↔ ∃ J ∈ L, J.1 ≤ x ∧ x ≤ J.2 := by
  induction L with
  | nil => simp [ivUnion]
  | cons I L ih =>
    simp only [ivUnion, List.foldr_cons, Finset.mem_union, Finset.mem_Icc, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | ⟨J, hJ, h⟩)
      · exact ⟨I, Or.inl rfl, h⟩
      · exact ⟨J, Or.inr hJ, h⟩
    · rintro ⟨J, rfl | hJ, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨J, hJ, h⟩

/-- **Disjoint working intervals in the span have total length at most the span** (the step
"The lengths at these possibly nonconstant choices thus use disjoint positions", `words.md:129`). -/
theorem sum_len_le_of_disjoint (L : List (ℕ × ℕ)) (s e : ℕ)
    (hp : L.Pairwise fun I J => I.2 < J.1 ∨ J.2 < I.1)
    (hin : ∀ I ∈ L, s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ e) :
    (L.map fun I => I.2 + 1 - I.1).sum ≤ e + 1 - s := by
  have key : ∀ L : List (ℕ × ℕ), (L.Pairwise fun I J => I.2 < J.1 ∨ J.2 < I.1) →
      (L.map fun I => I.2 + 1 - I.1).sum = (ivUnion L).card := by
    intro L hp
    induction L with
    | nil => simp [ivUnion]
    | cons I L ih =>
      rw [List.pairwise_cons] at hp
      have hdis : Disjoint (Finset.Icc I.1 I.2) (ivUnion L) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_Icc] at hx
        obtain ⟨J, hJ, h⟩ := mem_ivUnion.mp hx'
        rcases hp.1 J hJ with h' | h' <;> omega
      have e : ivUnion (I :: L) = Finset.Icc I.1 I.2 ∪ ivUnion L := rfl
      rw [e, Finset.card_union_of_disjoint hdis, Nat.card_Icc, ← ih hp.2]
      simp only [List.map_cons, List.sum_cons]
  have hsub : ivUnion L ⊆ Finset.Icc s e := by
    intro x hx
    obtain ⟨J, hJ, h⟩ := mem_ivUnion.mp hx
    have := hin J hJ
    rw [Finset.mem_Icc]; omega
  rw [key L hp]
  calc (ivUnion L).card ≤ (Finset.Icc s e).card := Finset.card_le_card hsub
    _ = e + 1 - s := Nat.card_Icc s e


open CritFPTAS.SC.Phi in
/-- **(T), (N2), (N) and (C) for the actual final free words of the root state machine** (W-L
Theorem T, Lemma N, Lemma C; `words.md:132–134`): every final free word `w` has at most `2k_w` stages,
at most two runs per stage, at most `k_w` working intervals, of total length at most
`(c₁+g+4)·k_w + l_w`. **Proved** from the root theorems `lemmaN`, `lemmaC`, `lemmaT_word`,
`lemmaC_bound` (the probe's `w3_pos_root` had them as hypotheses). -/
theorem w3_pos {d g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ w ∈ words f, w.stg ≤ 2 * w.deg ∧ w.rn ≤ 2 * w.stg ∧ w.wint.length ≤ w.deg ∧
      (w.wint.map fun I => I.2 + 1 - I.1).sum ≤ (c₁ + g + 4) * w.deg + w.l := by
  intro w hw
  obtain ⟨hpw, hin, hlen⟩ := lemmaN hc hg hf w hw
  have hC := lemmaC hc hg hf
  have hT := (lemmaT_word hc hg hf).1 w hw
  have hB := (lemmaC_bound hc hg hf).1 w hw
  obtain ⟨-, -, -, hNdeg, -⟩ := hC.1 w hw
  have hsum := sum_len_le_of_disjoint w.wint w.s w.e hpw hin
  have hspan : w.span = w.e + 1 - w.s := rfl
  refine ⟨by omega, hT.2.1, le_trans hlen hNdeg, ?_⟩
  omega

theorem prod_pos_le {d : ℕ} {η : ℝ} (hd : 1 ≤ d) (hη : 0 < η) (hηd : η ≤ d) (L : List ℕ) :
    (L.map fun m => ((d * m + 1 : ℕ) : ℝ)).prod ≤ ((d : ℝ) / η) ^ L.length * exp (η * L.sum) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hone : ∀ m : ℕ, ((d * m + 1 : ℕ) : ℝ) ≤ (d : ℝ) / η * exp (η * m) := by
    intro m
    have h := pos_cost_le hd hη hηd m
    have he : exp (-η) ^ m = exp (-(η * m)) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [he] at h
    have hpos := Real.exp_pos (η * m)
    have hinv : exp (-(η * m)) * exp (η * m) = 1 := by rw [← Real.exp_add]; simp
    have : ((d * m + 1 : ℕ) : ℝ) * (η / d) ≤ exp (η * m) := by
      have := mul_le_mul_of_nonneg_right h hpos.le
      calc ((d * m + 1 : ℕ) : ℝ) * (η / d)
          = ((d * m + 1 : ℕ) : ℝ) * (exp (-(η * m)) * (η / d)) * exp (η * m) := by
            rw [show ((d * m + 1 : ℕ) : ℝ) * (exp (-(η * m)) * (η / d)) * exp (η * m) =
              ((d * m + 1 : ℕ) : ℝ) * (η / d) * (exp (-(η * m)) * exp (η * m)) by ring, hinv,
              mul_one]
        _ ≤ 1 * exp (η * m) := this
        _ = exp (η * m) := one_mul _
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    calc ((d * m + 1 : ℕ) : ℝ) * η = ((d * m + 1 : ℕ) : ℝ) * (η / d) * d := by field_simp
      _ ≤ exp (η * m) * d := mul_le_mul_of_nonneg_right this hd'.le
      _ = d * exp (η * m) := by ring
  induction L with
  | nil => simp
  | cons m L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    have h0 : (0 : ℝ) ≤ ((d * m + 1 : ℕ) : ℝ) := by positivity
    calc ((d * m + 1 : ℕ) : ℝ) * (L.map fun m => ((d * m + 1 : ℕ) : ℝ)).prod
        ≤ ((d : ℝ) / η * exp (η * m)) * (((d : ℝ) / η) ^ L.length * exp (η * L.sum)) :=
          mul_le_mul (hone m) ih (by
            apply List.prod_nonneg; intro x hx
            simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; positivity)
            (by positivity)
      _ = ((d : ℝ) / η) ^ (L.length + 1) * exp (η * ((m + L.sum : ℕ) : ℝ)) := by
          rw [pow_succ]; push_cast; rw [mul_add, Real.exp_add]; ring


/-! ## 9. The description sets of (W3) and the span clause -/

section Desc

open CritFPTAS.SC.Phi

variable {d : ℕ}

/-- **The description of a free word** (`words.md:31`: "the count excludes translations"): the
record translated so that its span starts at `0` (`WWord.shift`, root). -/
def descOf (w : WWord d) : WWord d := w.shift (-(w.s : ℤ))

/-- Translating an attached piece (positions only; the description `hist` is relative). -/
def recShift (δ : ℤ) (r : Rec d) : Rec d :=
  let wi := r.wint.map fun I => ((I.1 + δ).toNat, (I.2 + δ).toNat)
  { r with s := (r.s + δ).toNat, e := (r.e + δ).toNat, wint := wi }

/-- The description of an attached piece: translated to start at `0` (`words.md:31`: "the count
excludes … the positions of participating permanent obstacles"). -/
def attDescOf (r : Rec d) : Rec d := recShift (-(r.s : ℤ)) r

/-- **The (W3) descriptions of free words** of input degree `k` and continuation length `l`: the
normalized final free words of the root reduction (`finals`), over every initial configuration
(`InitOK`, one original placement of pivots §4 with the end sentinels and the gap rule). -/
def descSet (g c₁ k l : ℕ) : Set (WWord d) :=
  {D | ∃ (c f : List (Item d)) (w : WWord d), InitOK g c₁ c ∧ some f ∈ finals g c ∧ w ∈ words f ∧
    w.deg = k ∧ w.l = l ∧ descOf w = D}

/-- **The (W3) descriptions of attached pieces** of input degree `k` and continuation length `l`
("Their treatment is in §5", `words.md:32`; "All offsets within the chosen pieces have the allocation
bound already used in (W3)", `words.md:140`). -/
def attSet (g c₁ k l : ℕ) : Set (Rec d) :=
  {D | ∃ (c f : List (Item d)) (r : Rec d), InitOK g c₁ c ∧ some f ∈ finals g c ∧ r ∈ attached f ∧
    r.deg = k ∧ r.l = l ∧ attDescOf r = D}

end Desc

/-- **The path hypotheses of a description tree at `(k, l)`** (W3X-lean §2.1 table; derivation B
§2.3 N1–N5), checked at the leaves of continuation length `l`: (D1) originals' data `ao ≤ Cv^k`;
(T) at most `2k` stage records; (N2) at most two runs per stage; (N) at most `k` nonconstant position
choices; (C) total working-interval length at most `C₀k + l`. -/
def PathHyps (Dp Cv C0 k l : ℕ) (t : DTree) : Prop :=
  ∀ p ∈ atLen Dp t l, p.ao ≤ Cv ^ k ∧ p.ns ≤ 2 * k ∧ p.nr ≤ 2 * p.ns ∧ p.np ≤ k ∧
    p.ws ≤ C0 * k + l

section Span

open CritFPTAS.SC.Phi

variable {d : ℕ}

/-- **The span clause of (W3), free words** (`words.md:27`: "Besides the permanent set, at most
`C(1+k)+l` positions are used"; W-L Lemma C; PROBE3-SYNTHESIS §4.4 row 52: `C₀ = c1WL + 2g + 4`):
`span ≤ (c₁+2g+4)·k + l`, with coefficient `1` on `l`. **Proved** from the root `lemmaC_bound`. -/
theorem span_free {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) : ∀ w ∈ words f, w.span ≤ (c₁ + 2 * g + 4) * w.deg + w.l := by
  intro w hw
  obtain ⟨h1, -⟩ := (lemmaC_bound hc hg hf).1 w hw
  have e : (c₁ + 2 * g + 4) * w.deg = (c₁ + g + 4) * w.deg + g * w.deg := by ring
  omega

/-- **The span clause of (W3), attached pieces** ("For an attached piece that connects two obstacles
… the constant becomes `c_1 + 2g + 4`", W-L Lemma C). **Proved** from the root `lemmaC_bound`. -/
theorem span_att {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) : ∀ r ∈ attached f, r.span ≤ (c₁ + 2 * g + 4) * r.deg + r.l :=
  (lemmaC_bound hc hg hf).2

/-- The span clause on the normalized descriptions: every `D ∈ descSet g c₁ k l` starts at `0` and
has `span ≤ (c₁+2g+4)·k + l`. -/
theorem descSet_span {g c₁ k l : ℕ} (hg : 2 ≤ g) {D : WWord d} (hD : D ∈ descSet g c₁ k l) :
    D.s = 0 ∧ D.span ≤ (c₁ + 2 * g + 4) * k + l := by
  obtain ⟨c, f, w, hc, hf, hw, hk, hl, rfl⟩ := hD
  have hinv := final_facts hc hg hf
  have hle : w.s ≤ w.e := hinv.lohi (Item.wd w) (by
    unfold words at hw
    obtain ⟨it, hit, h⟩ := List.mem_filterMap.mp hw
    cases it with
    | ob a b att => simp at h
    | wd x => simp at h; rw [← h]; exact hit)
  have hsp := span_free hc hg hf w hw
  rw [hk, hl] at hsp
  have hs : (descOf w).s = 0 := by
    show ((w.s : ℤ) + -(w.s : ℤ)).toNat = 0; simp
  refine ⟨hs, ?_⟩
  have he : (descOf w).e = w.e - w.s := by
    show ((w.e : ℤ) + -(w.s : ℤ)).toNat = w.e - w.s; omega
  have : (descOf w).span = (descOf w).e + 1 - (descOf w).s := rfl
  have hw' : w.span = w.e + 1 - w.s := rfl
  omega

/-- The counters of a free-word description: degree `k`, length `l`, at most `2k` stages and at most
two runs per stage (root Lemma T through `w3_pos`). -/
theorem descSet_counters {g c₁ k l : ℕ} (hg : 2 ≤ g) {D : WWord d} (hD : D ∈ descSet g c₁ k l) :
    D.deg = k ∧ D.l = l ∧ D.stg ≤ 2 * k ∧ D.rn ≤ 2 * D.stg := by
  obtain ⟨c, f, w, hc, hf, hw, hk, hl, rfl⟩ := hD
  obtain ⟨h1, h2, -, -⟩ := w3_pos hc hg hf w hw
  exact ⟨hk, hl, by rw [← hk]; exact h1, h2⟩

/-- The counters of an attached-piece description (root Lemma T and Lemma C for attached pieces). -/
theorem attSet_counters {g c₁ k l : ℕ} (hg : 2 ≤ g) {D : Rec d} (hD : D ∈ attSet g c₁ k l) :
    D.deg = k ∧ D.l = l ∧ D.stg ≤ 2 * k ∧ D.rn ≤ 2 * D.stg := by
  obtain ⟨c, f, r, hc, hf, hr, hk, hl, rfl⟩ := hD
  obtain ⟨h1, h2, -⟩ := (lemmaT_word hc hg hf).2 r hr
  obtain ⟨-, -, -, h4, -⟩ := (lemmaC hc hg hf).2 r hr
  refine ⟨hk, hl, ?_, h2⟩
  show r.stg ≤ 2 * k
  omega

end Span

end CritFPTAS.SC.Words
