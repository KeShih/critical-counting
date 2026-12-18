import CriticalCounting.Walks.Prop31.Geom.Distant
import CriticalCounting.HardCore.Geometry.StoppedG5

/-!
# Walks paper, Lemma 5.2, the partition (eq:partition) off mass `e^{-c₀L⁴}`

Paper (§5):

> **Lemma 5.2.** For any inverse polynomial `ε₀` in `L`, except on raw mass `e^{-L⁴}` at each
> length, a simple word `(X_i)` admits a partition into at most `P` intervals `I`. For each `y`
> one can remove a subinterval `J ⊆ I` of `O_Δ(L)` indices so that
>   `G(y, N_{I∖J}) ≤ ε₀`,   `N_i = N[X_i]`,   `N_K = (N_i)_{i∈K}`.              (eq:partition)
>
> Proof (end). Divide (eq:distant) by `r` and sum over dyadic scales. Split greedily [...] Fix one
> piece `I`. [...] Long scales thus cost at most `ε₀/2`. For `u_i = G_{<r₀}(y,N_i)` [...] averaging
> the center with weights `u_i` gives an interval of radius `b₀` outside which the sum is at most
> `ε₀/2`. This proves (eq:partition).

## What is proved

* `PartitionOK G d b K₀ ε w`: the word `w` is cut into `K ≤ K₀` consecutive intervals
  `[a_k, a_{k+1})` covering `[0, |w|)`, and for every interval and every `y` some centre `c` has
  `#{i ∈ I : |i-c| ≤ b} ≤ 2b+1` and `Σ_{i ∈ I, |i-c| > b} G(y, N_i) ≤ ε` (the list
  `N_{I∖J}` with multiplicity, `J = {i ∈ I : |i - c| ≤ b}` a subinterval of `I`).
* `partition`: **(eq:partition)**: for every `c₀ ≥ 0`, `L ≥ 2 + log(n+2)` and simple start,
  except on stopped mass `e^{-c₀L⁴}`, *every prefix* of the walk's word satisfies, for *every*
  `ε ∈ (0,1]`, `PartitionOK G d b₀ (1 + partCoeff d · Ppart d c₀ L · L⁴ · ε⁻³) ε`, with `b₀ = ⌈2L⌉`
  and `Ppart d c₀ L = P₁ + P₂ = pathConst d (c₀+3) L⁵ + distConst d (c₀+4)² L⁹`. For an inverse
  polynomial `ε₀ = L^{-m}` the number of intervals is `≤ 1 + partCoeff d · Ppart · L^{4+3m}`.
* `partition_raw`: the same at each length for the raw mass (the paper's "raw mass at each
  length").

## Proof and deviations

The deterministic part is the old (G5) of the compact paper, `Geometry.windows_of_tests`
(greedy split, long-scale contradiction, centre averaging), applied to the good event
`GoodWord` of `Distant.lean`; the count is bounded explicitly here (`windowCost_le`).
The interval count is `O(Ppart · L⁴ · ε⁻³)` — polynomial in `L` for inverse polynomial `ε`, as in
the paper's proof, but not literally the same polynomial `P` as the other bounds.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The partition statement of (eq:partition) for a word `w`. -/
def PartitionOK (G : SimpleGraph V) [DecidableRel G.Adj] (d b : ℕ) (K₀ ε : ℝ) (w : List V) :
    Prop :=
  ∃ (K : ℕ) (a : ℕ → ℕ), (K : ℝ) ≤ K₀ ∧ a 0 = 0 ∧ a K = w.length ∧ (∀ k < K, a k < a (k + 1)) ∧
    ∀ k < K, ∀ y, ∃ c,
      ((Ico (a k) (a (k + 1))).filter (fun i => ¬ Far b c i)).card ≤ 2 * b + 1 ∧
      ∑ i ∈ (Ico (a k) (a (k + 1))).filter (fun i => Far b c i),
        greenN G d y (nbAt G w i) ≤ ε

/-- `Ppart = P₁ + P₂`. -/
def Ppart (d : ℕ) (c₀ L : ℝ) : ℝ := P1 d c₀ L + P2 d c₀ L

/-- The count coefficient: `K_d (8u + 8 + 12v)` with `u = 256 H_d (d+1)/d`,
`v = 128 H_d (d+1)(d+2)/d`. -/
def partCoeff (d : ℕ) : ℝ :=
  bubbleConst d * (8 * (256 * ptConst d * ((d : ℝ) + 1) / d) + 8 +
    12 * (128 * ptConst d * ((d : ℝ) + 1) * ((d : ℝ) + 2) / d))

/-- **Explicit count**: `windowCost ≤ 1 + partCoeff d · P · L⁴ · ε⁻³` for `0 < ε ≤ 1`. -/
theorem windowCost_le {n : ℕ} (hn : 1 ≤ n) {L P ε : ℝ} (hL : 2 + log ((n : ℝ) + 2) ≤ L)
    (hP : 0 ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    windowCost d n (b0 L) (ptConst d) (bubbleConst d * ell n) P ε ≤
      1 + partCoeff d * P * L ^ 4 * (ε⁻¹) ^ 3 := by
  have hL2 := two_le_L hL
  have hL0 : 0 ≤ L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set X := ε⁻¹ with hX
  have hX1 : 1 ≤ X := by rw [hX]; exact (one_le_inv₀ hε).2 hε1
  have hX0 : 0 ≤ X := by linarith
  set H := ptConst d
  have hH := (ptConst_pos d).le
  set u := 256 * H * ((d : ℝ) + 1) / d
  set v := 128 * H * ((d : ℝ) + 1) * ((d : ℝ) + 2) / d
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  set t := (Nat.log 2 n : ℝ) + 1 with ht
  have hlog : log (2 * (n : ℝ)) ≤ L := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      log_le_log hn0 (by linarith : (n : ℝ) ≤ n + 2)]
  have ht2 : t ≤ 2 * L := (natLog_succ_le n hn).trans (by linarith)
  have ht0 : 0 ≤ t := by positivity
  have hb : 2 * (b0 L : ℝ) + 1 ≤ 6 * L := by have := b0_le hL0; linarith
  have hβ : bubbleConst d * ell n ≤ bubbleConst d * L :=
    mul_le_mul_of_nonneg_left (ell_le_L hL) (bubbleConst_pos d).le
  have hL1 : 1 ≤ L := by linarith
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hX23 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hbr : u * t ^ 3 * X ^ 2 + 8 * X ^ 2 + v * (2 * (b0 L : ℝ) + 1) * t * X ^ 3 ≤
      (8 * u + 8 + 12 * v) * L ^ 3 * X ^ 3 := by
    have h1 : u * t ^ 3 * X ^ 2 ≤ 8 * u * L ^ 3 * X ^ 3 := by
      have : t ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ ht0 ht2 3
      calc u * t ^ 3 * X ^ 2 ≤ u * (2 * L) ^ 3 * X ^ 3 := by gcongr
        _ = 8 * u * L ^ 3 * X ^ 3 := by ring
    have h2 : 8 * X ^ 2 ≤ 8 * L ^ 3 * X ^ 3 := by
      calc 8 * X ^ 2 ≤ 8 * 1 * X ^ 3 := by linarith
        _ ≤ 8 * L ^ 3 * X ^ 3 := by gcongr
    have h3 : v * (2 * (b0 L : ℝ) + 1) * t * X ^ 3 ≤ 12 * v * L ^ 3 * X ^ 3 := by
      calc v * (2 * (b0 L : ℝ) + 1) * t * X ^ 3 ≤ v * (6 * L) * (2 * L) * X ^ 3 := by gcongr
        _ = 12 * v * L ^ 2 * X ^ 3 := by ring
        _ ≤ 12 * v * L ^ 3 * X ^ 3 := by gcongr
    linarith
  calc 1 + P * (bubbleConst d * ell n) *
        (u * t ^ 3 * X ^ 2 + 8 * X ^ 2 + v * (2 * (b0 L : ℝ) + 1) * t * X ^ 3)
      ≤ 1 + P * (bubbleConst d * L) * ((8 * u + 8 + 12 * v) * L ^ 3 * X ^ 3) := by
        have := (bubbleConst_pos d).le
        have h0 : 0 ≤ P * (bubbleConst d * L) := by positivity
        gcongr
    _ = 1 + partCoeff d * P * L ^ 4 * X ^ 3 := by
        simp only [partCoeff, u, v, H]; ring

/-- The good event gives the partition, deterministically, for every prefix and tolerance. -/
theorem partitionOK_of_good (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {L c₀ : ℝ}
    (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) {w : List V}
    (hw : GoodWord G d c₀ L w) (hn : 1 ≤ Fintype.card V) (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    PartitionOK G d (b0 L) (1 + partCoeff d * Ppart d c₀ L * L ^ 4 * (ε⁻¹) ^ 3) ε (w.take m) := by
  have hd1 : 1 ≤ d := by omega
  have hP1 : 0 ≤ P1 d c₀ L := by
    unfold P1; have := pathConst_pos d; have := two_le_L hL; positivity
  have hP2 : 0 ≤ P2 d c₀ L := by
    unfold P2 distConst; have := pathConst_pos d; have := lagLoss_nonneg' d
    have := two_le_L hL; positivity
  have hready := windows_of_tests hd1 hdeg (ptConst_pos d)
    (mul_pos (bubbleConst_pos d) (ell_pos _)) (add_nonneg hP1 hP2)
    (greenJ_le hd hdeg) (bubble hd hdeg) (w := w) (b := b0 L)
    (fun y => (hw.1 y).trans (le_add_of_nonneg_right hP2))
    (fun k _ hk => (hw.2 k hk).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hP1) (by positivity))) m
  obtain ⟨K, a, hK, ha0, haK, hinc, hcent⟩ := hready.2.2 ε hε
  exact ⟨K, a, hK.trans (windowCost_le hn hL (add_nonneg hP1 hP2) hε hε1), ha0, haK, hinc, hcent⟩

/-- **(eq:partition)**: for every `c₀ ≥ 0`, `L ≥ 2 + log(n+2)` and simple start, except on
stopped mass `e^{-c₀L⁴}`, every prefix of the walk's word admits, for every `ε ∈ (0,1]`, a
partition into at most `1 + partCoeff d · Ppart d c₀ L · L⁴ · ε⁻³` intervals with, for every `y`,
a removable window of `≤ 2b₀+1` indices (`b₀ = ⌈2L⌉`) outside which `Σ_i G(y,N_i) ≤ ε`. -/
theorem partition (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    runProb G d q (fun l => ¬ ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      PartitionOK G d (b0 L) (1 + partCoeff d * Ppart d c₀ L * L ^ 4 * (ε⁻¹) ^ 3) ε
        ((word q l).take m)) ≤ exp (-(c₀ * L ^ 4)) := by
  have hn : 1 ≤ Fintype.card V := by
    obtain ⟨x, _, _⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
    exact Fintype.card_pos_iff.2 ⟨x⟩
  refine le_trans (runProb_mono (by omega) hdeg hq ?_) (goodWord hd hdeg hq hL hc₀)
  intro t l _ hbad hgood
  exact hbad fun m ε hε hε1 => partitionOK_of_good hd hdeg hL hc₀ hgood hn m hε hε1

/-- The chronological word of a state is a prefix of the word of any extension. -/
lemma word_prefix {q l₁ l : List V} (hq : q ∈ SP G) {t s : ℕ} (hl₁ : l₁ ∈ ext G t q)
    (hl : l ∈ ext G s l₁) : word q l₁ = (word q l).take (t + 1) := by
  obtain ⟨x, p, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
  have hl' := ext_trans hl₁ hl
  have e1 := (ScoreStopped.stem_of_ext hq hl₁).2
  have e2 := (ScoreStopped.stem_of_ext hq hl').2
  have hlen1 : (word (x :: p) l₁).length = t + 1 := by
    have := (mem_spaths.1 (ScoreStopped.stem_of_ext hq hl₁).1).1
    simpa using this
  have hdrop : l.drop s = l₁ := drop_of_mem_ext hl
  have hsplit : l = l.take s ++ l₁ := by
    conv_lhs => rw [← List.take_append_drop s l]
    rw [hdrop]
  have h3 : (word (x :: p) l).reverse ++ p =
      (l.take s ++ (word (x :: p) l₁).reverse) ++ p := by
    rw [e2, List.append_assoc, e1]; exact hsplit
  have h4 := List.append_cancel_right h3
  have h5 := congrArg List.reverse h4
  simp only [List.reverse_reverse, List.reverse_append] at h5
  rw [h5, ← hlen1, List.take_left]

/-- **(eq:partition) at each length (raw mass)**: the raw mass at length `t` of the states whose
word fails the partition statement is at most `e^{-c₀L⁴}`. -/
theorem partition_raw (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    (t : ℕ) :
    rawMass G d q t (fun l => ¬ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      PartitionOK G d (b0 L) (1 + partCoeff d * Ppart d c₀ L * L ^ 4 * (ε⁻¹) ^ 3) ε
        (word q l)) ≤ exp (-(c₀ * L ^ 4)) := by
  refine le_trans (rawMass_le_runProb (by omega) hdeg hq t _ _ ?_) (partition hd hdeg hq hL hc₀)
  intro l₁ hl₁ hbad s l hl hall
  apply hbad
  intro ε hε hε1
  rw [word_prefix hq hl₁ hl]
  exact hall _ ε hε hε1

end CriticalCounting.Walks.Prop31.Geom
