import CriticalCounting.Walks.Prop31.Geom.Partition
import CriticalCounting.Walks.Prop31.Geom.HazardRev
import CriticalCounting.Walks.Prop31.Geom.Words

/-!
# Lemmas 5.1–5.2: raw mass at each length, accessibility `b`, and the sub-interval corollary

Paper (§5, Lemma 5.2): "except on raw mass `e^{-L⁴}` at each length"; (§9) "Exceptional `ξ` in
either direction have mass `e^{-cL⁴}` even after summing over starting points and lengths";
(§4, eq:green) `b(D) = max_x (G D)(x)`; blueprint B3, I-52: "the same holds for every subinterval
`I' ⊆ I` with `J' = J ∩ I'`".

## Results

* `rawMass_finset_union`: union bound for raw masses.
* Raw mass at each length `t` (for every simple start `q`, `d ≥ 2`, `L ≥ 2 + log(n+2)`, `c₀ ≥ 0`):
  - `pathBound_raw`, `pathBound_pred_raw`: Lemma 5.1's path bound;
  - `hazard_raw`: (eq:hazard) forward; `hazard_rev_raw`: (eq:hazard) reversed;
  - `goodWord_raw`: the good event (path bound and (eq:distant)).
  Each has raw mass `≤ e^{-c₀L⁴}` at every length (`partition_raw` is in `Partition.lean`).
* `bAcc G d S A = max_{x ∈ S} Σ_z G_S(x,z) A(z)` (`0` if `S = ∅`), the accessibility `b_S(A)` in the
  current graph `G[S]`, with `le_bAcc`, `bAcc_le`, `bAcc_mono`, `bAcc_add`, `bAcc_nonneg`, and I-51
  stated with it (`pathBound_words_bAcc`).
* `PartitionOK.sub`: the window bound of (eq:partition) holds on every sub-index-set of a piece.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Raw masses -/

theorem rawMass_mono (hd : 1 ≤ d) (q : List V) (t : ℕ) {A B : List V → Prop}
    [DecidablePred A] [DecidablePred B] (h : ∀ l ∈ ext G t q, A l → B l) :
    rawMass G d q t A ≤ rawMass G d q t B := by
  unfold rawMass
  refine sum_le_sum fun l hl => ?_
  by_cases ha : A l
  · rw [if_pos ha, if_pos (h l hl ha)]
  · rw [if_neg ha]; split_ifs; exact runW_nonneg hd q l; exact le_rfl

theorem rawMass_finset_union (hd : 1 ≤ d) (q : List V) (t : ℕ) {ι : Type*} (s : Finset ι)
    (E : ι → List V → Prop) [∀ i, DecidablePred (E i)] (A : List V → Prop) [DecidablePred A]
    (h : ∀ l ∈ ext G t q, A l → ∃ i ∈ s, E i l) :
    rawMass G d q t A ≤ ∑ i ∈ s, rawMass G d q t (E i) := by
  unfold rawMass
  rw [sum_comm]
  refine sum_le_sum fun l hl => ?_
  have hw := runW_nonneg hd q l
  split_ifs with ha
  · obtain ⟨i, hi, he⟩ := h l hl ha
    have := single_le_sum (f := fun i => if E i l then runW d q l else 0)
      (fun _ _ => by split_ifs <;> simp [hw]) hi
    simpa [he] using this
  · exact sum_nonneg fun _ _ => by split_ifs <;> simp [hw]

/-- **Lemma 5.1 path bound, raw mass at each length.** -/
theorem pathBound_raw (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    (t : ℕ) :
    rawMass G d q t (fun l => ∃ y, pathConst d * (c₀ + 2) * L ^ 5 < profile G d (word q l) y) ≤
      exp (-(c₀ * L ^ 4)) := by
  refine le_trans (rawMass_le_runProb (by omega) hdeg hq t _ _ ?_) (pathBound hd hdeg hq hL hc₀)
  intro l₁ hl₁ ⟨y, hy⟩ s l hl
  refine ⟨y, lt_of_lt_of_le hy ?_⟩
  rw [word_prefix hq hl₁ hl]
  exact profile_take_le G d _ _ y

/-- **Lemma 5.1 path bound with the predecessor, raw mass at each length.** -/
theorem pathBound_pred_raw (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V}
    {p : List V} (hq : x :: p ∈ SP G) {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L)
    (hc₀ : 0 ≤ c₀) (t : ℕ) :
    rawMass G d (x :: p) t (fun l => ∃ y,
      pathConst d * (c₀ + 2) * L ^ 5 + p.length * cmax d < profile G d l.reverse y) ≤
      exp (-(c₀ * L ^ 4)) := by
  refine le_trans (rawMass_le_runProb (by omega) hdeg hq t _ _ ?_)
    (pathBound_pred hd hdeg hq hL hc₀)
  intro l₁ _ ⟨y, hy⟩ s l hl
  refine ⟨y, lt_of_lt_of_le hy ?_⟩
  have hdrop : l.drop s = l₁ := drop_of_mem_ext hl
  have hsplit : l = l.take s ++ l₁ := by
    conv_lhs => rw [← List.take_append_drop s l]
    rw [hdrop]
  rw [hsplit, List.reverse_append, profile_append]
  refine le_add_of_nonneg_right ?_
  rw [profile_eq_chg]
  exact chg_nonneg (fun z => nbCharge_nonneg y z) _

/-- **(eq:hazard), raw mass at each length.** -/
theorem hazard_raw (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (t : ℕ) :
    rawMass G d q t (fun l => ∃ w : ℕ, 1 ≤ w ∧ (c₀ + 4) * L ^ 4 * w < hzSum G d q w l) ≤
      exp (-(c₀ * L ^ 4)) := by
  refine le_trans (rawMass_le_runProb hd hdeg hq t _ _ ?_) (hazard hd hdeg hq hL hc₀)
  intro l₁ hl₁ ⟨w, hw, hbig⟩ s l hl
  exact ⟨w, hw, lt_of_lt_of_le hbig (hzSum_mono_ext hd hdeg hq hl₁ hl w)⟩

/-- **(eq:hazard) for the reversed word, raw mass at each length.** -/
theorem hazard_rev_raw (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    (t : ℕ) :
    rawMass G d q t (fun l => ∃ w : ℕ, 1 ≤ w ∧ (c₀ + 7) * L ^ 4 * w < hzRevSum G d q w l) ≤
      exp (-(c₀ * L ^ 4)) := by
  have hL2 := two_le_L hL
  set n := Fintype.card V
  set β := c₀ * L ^ 4 + 6 * L with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdd : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ hd0]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcover := rawMass_finset_union (G := G) hd q t (Ico 1 n)
    (fun w l => (w : ℝ) * (β + 1) < hzRevSum G d q w l)
    (fun l => ∃ w : ℕ, 1 ≤ w ∧ (c₀ + 7) * L ^ 4 * w < hzRevSum G d q w l) ?_
  · refine hcover.trans ?_
    calc ∑ w ∈ Ico 1 n, rawMass G d q t (fun l => (w : ℝ) * (β + 1) < hzRevSum G d q w l)
        ≤ ∑ w ∈ Ico 1 n, ((d : ℝ) + 1) / d * (w * (n : ℝ) ^ 2 * exp (-β)) :=
          sum_le_sum fun w hw => hazard_rev_w_raw hd hdeg hq t (mem_Ico.1 hw).1 hβ0
      _ ≤ ∑ _w ∈ Ico 1 n, 2 * ((n : ℝ) * (n : ℝ) ^ 2 * exp (-β)) := by
          refine sum_le_sum fun w hw => ?_
          have : (w : ℝ) ≤ n := by exact_mod_cast (mem_Ico.1 hw).2.le
          gcongr
      _ ≤ (n : ℝ) * (2 * ((n : ℝ) * (n : ℝ) ^ 2 * exp (-β))) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (show (Ico 1 n).card ≤ n by simp)
      _ = exp (-(c₀ * L ^ 4)) * (2 * exp (-((2 : ℕ) * L)) *
            ((n : ℝ) ^ 4 * exp (-((4 : ℕ) * L)))) := by
          rw [hβ, show -(c₀ * L ^ 4 + 6 * L) = -(c₀ * L ^ 4) + (-((2 : ℕ) * L) + -((4 : ℕ) * L)) by
            push_cast; ring, exp_add, exp_add]
          ring
      _ ≤ exp (-(c₀ * L ^ 4)) * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (pow_mul_exp_le hL 4) (by positivity)
            (by norm_num)) (exp_pos _).le
          have : 2 ≤ exp ((2 : ℕ) * L) := by
            have := add_one_le_exp ((2 : ℕ) * L); push_cast at this ⊢; nlinarith
          rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)]; linarith
      _ = _ := by ring
  · intro l hl ⟨w, hw, hbig⟩
    have hle := hzRevSum_le_card hd hq hl w
    have hL4 : (1 : ℝ) ≤ (c₀ + 7) * L ^ 4 := by
      have : (16 : ℝ) ≤ L ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
      nlinarith
    have hwn : w < n := by
      have : (w : ℝ) < n := by
        have hw' : (w : ℝ) ≤ (c₀ + 7) * L ^ 4 * w :=
          le_mul_of_one_le_left (Nat.cast_nonneg w) hL4
        linarith
      exact_mod_cast this
    refine ⟨w, mem_Ico.2 ⟨hw, hwn⟩, ?_⟩
    have h1 := thr_le (c₀ := c₀) hL2 (by norm_num : (0 : ℝ) ≤ 6) w
    rw [show c₀ + 6 + 1 = c₀ + 7 by ring] at h1
    show (w : ℝ) * (β + 1) < hzRevSum G d q w l
    rw [hβ]
    exact lt_of_le_of_lt h1 hbig

/-- The good event (path bound and (eq:distant)) at each length. -/
theorem goodWord_raw (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    (t : ℕ) :
    rawMass G d q t (fun l => ¬ GoodWord G d c₀ L (word q l)) ≤ exp (-(c₀ * L ^ 4)) := by
  refine le_trans (rawMass_le_runProb (by omega) hdeg hq t _ _ ?_) (goodWord hd hdeg hq hL hc₀)
  intro l₁ hl₁ hbad s l hl hgood
  apply hbad
  rw [word_prefix hq hl₁ hl]
  exact ⟨fun y => (profile_take_le G d _ _ y).trans (hgood.1 y),
    fun k hk => (pairSum_take_le G d _ _ _ _).trans (hgood.2 k hk)⟩

/-! ### Accessibility in the current graph -/

variable (G d) in
/-- `b_S(A) = max_{x ∈ S} Σ_z G_S(x,z) A(z)` in the current graph `G[S]` (`0` if `S = ∅`). -/
def bAcc (S : Finset V) (A : V → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun x => ∑ z, green (onSet G S) d x z * A z) else 0

lemma le_bAcc {S : Finset V} {x : V} (hx : x ∈ S) (A : V → ℝ) :
    ∑ z, green (onSet G S) d x z * A z ≤ bAcc G d S A := by
  unfold bAcc
  rw [dif_pos ⟨x, hx⟩]
  exact le_sup' (fun x => ∑ z, green (onSet G S) d x z * A z) hx

lemma bAcc_le {S : Finset V} {A : V → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (h : ∀ x ∈ S, ∑ z, green (onSet G S) d x z * A z ≤ P) : bAcc G d S A ≤ P := by
  unfold bAcc
  split_ifs with hS
  · exact sup'_le hS _ h
  · exact hP

lemma exists_of_lt_bAcc {S : Finset V} {A : V → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (h : P < bAcc G d S A) : ∃ x ∈ S, P < ∑ z, green (onSet G S) d x z * A z := by
  by_contra hne
  push Not at hne
  exact absurd h (not_lt.2 (bAcc_le hP hne))

lemma bAcc_mono {S : Finset V} {A A' : V → ℝ} (hA : ∀ z, A z ≤ A' z) :
    bAcc G d S A ≤ bAcc G d S A' := by
  unfold bAcc
  split_ifs with hS
  · refine sup'_le hS _ fun x hx => le_trans ?_ (le_sup' _ hx)
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hA z) (green_nonneg _ _)
  · exact le_rfl

lemma bAcc_add {S : Finset V} (A A' : V → ℝ) :
    bAcc G d S (fun z => A z + A' z) ≤ bAcc G d S A + bAcc G d S A' := by
  unfold bAcc
  split_ifs with hS
  · refine sup'_le hS _ fun x hx => ?_
    simp only [mul_add, sum_add_distrib]
    exact add_le_add (le_sup' (fun x => ∑ z, green (onSet G S) d x z * A z) hx)
      (le_sup' (fun x => ∑ z, green (onSet G S) d x z * A' z) hx)
  · simp

lemma bAcc_nonneg {S : Finset V} {A : V → ℝ} (hA : ∀ z, 0 ≤ A z) : 0 ≤ bAcc G d S A := by
  unfold bAcc
  split_ifs with hS
  · obtain ⟨x, hx⟩ := hS
    exact le_trans (sum_nonneg fun z _ => mul_nonneg (green_nonneg _ _) (hA z))
      (le_sup' (fun x => ∑ z, green (onSet G S) d x z * A z) hx)
  · exact le_rfl

/-- **I-51 with `b_S`**: `d^{-t} #{w : SA ∧ b_S(1_{N[q]} + Σ_{i≤t} 1_{N[x_i]}) > thr} ≤ e^{-c₀L⁴}`. -/
theorem pathBound_words_bAcc (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {P : CriticalCounting.PortNumbering G d}
    (hinj : ∀ v i j u, P.nbr v i = some u → P.nbr v j = some u → i = j)
    {x q : V} {ι : Fin (d + 1)} (hq : P.nbr x ι = some q) {S : Finset V} (hx : x ∈ S) {L c₀ : ℝ}
    (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) (t : ℕ) :
    ((d : ℝ) ^ t)⁻¹ * ((univ.filter fun w : Fin t → Fin d =>
        SimpleAlive P x ι q S t w ∧
          pathConst d * (c₀ + 2) * L ^ 5 + cmax d < bAcc G d S (nbW G (nomPath P x ι q t w))).card
        : ℝ) ≤ exp (-(c₀ * L ^ 4)) := by
  refine le_trans ?_ (pathBound_words hd hdeg hinj hq hx hL hc₀ t)
  have hthr : 0 ≤ pathConst d * (c₀ + 2) * L ^ 5 + cmax d := by
    have := pathConst_pos d; have := cmax_nonneg d; have := two_le_L hL; positivity
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun w hw => ?_)) (by positivity)
  rw [mem_filter] at hw ⊢
  obtain ⟨-, hSA, hb⟩ := hw
  exact ⟨mem_univ _, hSA, exists_of_lt_bAcc hthr hb⟩

/-! ### Sub-intervals of a piece -/

/-- The window bound of (eq:partition) on a piece passes to every sub-index-set `I' ⊆ I`
(in particular to `I' ∖ J'` with `J' = J ∩ I'` for a sub-interval `I'`). -/
theorem window_sub {w : List V} {b c : ℕ} {I I' : Finset ℕ} (hII' : I' ⊆ I) {y : V} {ε : ℝ}
    (h : ∑ i ∈ I.filter (fun i => Far b c i), greenN G d y (nbAt G w i) ≤ ε) :
    ∑ i ∈ I'.filter (fun i => Far b c i), greenN G d y (nbAt G w i) ≤ ε :=
  le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hII')
    fun _ _ _ => sum_nonneg fun _ _ => green_nonneg _ _) h

/-! ### Larger cutoffs `b ≥ b₀` -/

/-- The distant-pair sum decreases when the cutoff grows. -/
lemma pairSum_anti_b {b b' : ℕ} (hbb : b ≤ b') (R : ℕ) (w : List V) :
    pairSum G d b' R w ≤ pairSum G d b R w := by
  unfold pairSum
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hnn : 0 ≤ ∑ u ∈ nbAt G w i, ∑ v ∈ nbAt G w j, greenLe G d R u v :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => greenS_nonneg _ _ _
  by_cases h' : b' < i - j ∨ b' < j - i
  · rw [if_pos h', if_pos (h'.imp (fun h => by omega) (fun h => by omega))]
  · rw [if_neg h']; split_ifs
    · exact hnn
    · exact le_rfl

/-- **(eq:distant) for every cutoff `b ≥ ⌈2L⌉`** (e.g. the paper's `b₀ = ⌈C_Δ L⌉` with
`n d^{-⌊b₀/2⌋} ≤ 1`, which holds for `b₀ = ⌈4L⌉`). -/
theorem distant_ge (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) {b : ℕ}
    (hb : b0 L ≤ b) :
    runProb G d q (fun l => ∃ k : ℕ, 2 ^ k ≤ 4 * Fintype.card V ∧
      distConst d * (c₀ + 3) ^ 2 * L ^ 9 * 2 ^ k < pairSum G d b (4 * 2 ^ k) (word q l)) ≤
      exp (-(c₀ * L ^ 4)) := by
  refine le_trans (runProb_mono (by omega) hdeg hq ?_) (distant hd hdeg hq hL hc₀)
  intro t l _ ⟨k, hk, hbig⟩
  exact ⟨k, hk, lt_of_lt_of_le hbig (pairSum_anti_b hb _ _)⟩

end CriticalCounting.Walks.Prop31.Geom
