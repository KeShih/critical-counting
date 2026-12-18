import CriticalCounting.Walks.Prop31.Geom.PathBound
import CriticalCounting.HardCore.Walk.StoppedG4

/-!
# Walks paper, Lemma 5.2, distant pairs (eq:distant) off mass `e^{-c₀L⁴}`

Paper (§5, proof of Lemma 5.2):

> Let `b₀ = ⌈C_Δ L⌉` with `n d^{-⌊b₀/2⌋} ≤ 1`. For `r = 1, 2, 4, …` up to `4n` we have, summing
> over both lists with multiplicity, outside the stated exception,
>   `Σ_{|i-j| > b₀} G_{≤4r}(N_i, N_j) ⪯ r`.                                   (eq:distant)
> Neighborhoods cost a constant and two extra steps. [...] Sum `d^{-(i-k)}` geometrically and use
> (eq:hazard).

## What is proved

* `distant`: for every `c₀ ≥ 0` and `L ≥ 2 + log(n+2)`, from every simple start, with
  `b₀ = ⌈2L⌉` (`b0 L`), except on mass `e^{-c₀L⁴}`: for every `k` with `2^k ≤ 4n`,
  `pairSum G d b₀ (4·2^k) (word) ≤ distConst d · (c₀+3)² · L⁹ · 2^k`, where (old definition)
  `pairSum G d b R w = Σ_{|i-j|>b} Σ_{u ∈ N_i, v ∈ N_j} G_{≤R}(u,v)` (both lists with multiplicity).
* `goodWord`: the conjunction of the path bound (`b(A) ≤ P₁`) and (eq:distant) (`≤ P₂ r`) fails
  with probability at most `e^{-c₀L⁴}`.

## Proof and deviations

The deterministic half and the stopping argument are the old `PreSlot.stopped_lag_tail`
(`Walk/StoppedG4.lean`: on a profile-good word the pair sum at scale `r` exceeds
`lagThreshold d r M u` with stopped probability at most `|S| e^{-u}`, for *every* `u`; its proof
is the paper's retreat/first-hit argument, with the hazard sum controlled by an anytime entropy
bound on the raw slot tape). Here it is fed with `u = c₀L⁴ + 2L` and with the profile bound
`M = pathConst d (c₀+3) L⁵` of `PathBound.lean` (at `c₀+1`), instead of the old `e^{-AL}`
tails. `b₀ = ⌈2L⌉` satisfies the old cutoff `d^{-b₀} n ≤ 1`, which is weaker than the paper's
`n d^{-⌊b₀/2⌋} ≤ 1` requirement on `C_Δ`; any `b₀` is `O(L)` as in the paper.
Constants: `distConst d = 26 · lagLoss d · pathConst d`, `lagLoss d = (d+2)²(d+(d+1)/d)²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry
open CriticalCounting.HardCore.Walk.PreSlot (lagThreshold lagLoss lagGain stopped_lag_tail safeLag
  tested)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- A port numbering exists (the existence half of `Wiring.portsOf`). -/
lemma has_ports' (hdeg : ∀ v, G.degree v ≤ d + 1) : Nonempty (CriticalCounting.PortNumbering G d) := by
  refine ⟨⟨fun v i => if h : (i : ℕ) < (G.neighborFinset v).card then
    some ((G.neighborFinset v).equivFin.symm ⟨i, h⟩).1 else none, ?_⟩⟩
  intro v u
  constructor
  · intro hadj
    have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
    set j := (G.neighborFinset v).equivFin ⟨u, hu⟩ with hj
    have hjd : (j : ℕ) < d + 1 :=
      lt_of_lt_of_le j.isLt (by rw [G.card_neighborFinset_eq_degree]; exact hdeg v)
    refine ⟨⟨j, hjd⟩, ?_⟩
    rw [dif_pos j.isLt]
    simp only [hj, Fin.eta, Equiv.symm_apply_apply]
  · rintro ⟨i, hi⟩
    split_ifs at hi with h
    · cases hi
      exact (G.mem_neighborFinset v _).mp ((G.neighborFinset v).equivFin.symm ⟨i, h⟩).2

/-- `b₀ = ⌈2L⌉`. -/
def b0 (L : ℝ) : ℕ := ⌈2 * L⌉₊

/-- The cutoff `d^{-b₀} n ≤ 1`. -/
lemma cutoff_b0 (hd : 2 ≤ d) {n : ℕ} {L : ℝ} (hL : 2 + log ((n : ℝ) + 2) ≤ L) :
    ((d : ℝ)⁻¹) ^ b0 L * n ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : (1 : ℝ) / 2 ≤ log d := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have he := log_le_log (by norm_num : (0 : ℝ) < 2) hd'
    norm_num at ht
    linarith
  have hpow : log ((n : ℝ) + 2) ≤ log ((d : ℝ) ^ b0 L) := by
    rw [log_pow]
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (b0 L))
    have hb : 2 * L ≤ (b0 L : ℝ) := Nat.le_ceil _
    linarith
  rw [inv_pow]
  refine (inv_mul_le_iff₀ (by positivity : 0 < (d : ℝ) ^ b0 L)).2 ?_
  rw [mul_one]
  exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((Real.log_le_log_iff (by positivity) (by positivity)).1 hpow)

lemma b0_le {L : ℝ} (hL : 0 ≤ L) : (b0 L : ℝ) ≤ 2 * L + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

lemma lagLoss_nonneg' (d : ℕ) : 0 ≤ lagLoss d := mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The old threshold is linear: `lagThreshold d r M u ≤ 26 lagLoss(d) M (u+1) r`. -/
lemma lagThreshold_le (hd : 2 ≤ d) {r : ℕ} (hr : 1 ≤ r) {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    lagThreshold d r M u ≤ 26 * lagLoss d * M * (u + 1) * r := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hdd : (d : ℝ) / (d - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hll := lagLoss_nonneg' d
  have h42 : ((4 * r + 2 : ℕ) : ℝ) ≤ 6 * r := by push_cast; linarith
  have hg : lagGain d M * (((4 * r + 2 : ℕ) : ℝ) * (u + 1)) ≤
      lagLoss d * 2 * M * (6 * r * (u + 1)) := by
    unfold lagGain
    apply mul_le_mul _ (mul_le_mul_of_nonneg_right h42 (by linarith)) (by positivity)
      (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdd hll) hM
  unfold lagThreshold
  have h1 : lagLoss d * M ≤ lagLoss d * M * ((u + 1) * r) :=
    le_mul_of_one_le_right (mul_nonneg hll hM) (by nlinarith)
  nlinarith

/-- The constant of (eq:distant): `distConst d = 26 · lagLoss d · pathConst d`. -/
def distConst (d : ℕ) : ℝ := 26 * lagLoss d * pathConst d

lemma pathConst_pos (d : ℕ) : 0 < pathConst d := by
  unfold pathConst; have := bubbleConst_pos d; positivity

lemma scale_lt {n k : ℕ} (hk : 2 ^ k ≤ 4 * n) : k ∈ range (n + 3) := by
  rw [mem_range]
  by_contra! h
  have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
  rw [pow_add, show 2 ^ 3 = (8 : ℕ) by norm_num] at hpow
  have := @Nat.lt_two_pow_self n
  omega

lemma card_tested_le (n : ℕ) : ((tested n).card : ℝ) ≤ n + 3 := by
  have : (tested n).card ≤ n + 3 :=
    (card_image_le (s := range (n + 3)) (f := fun k => (2 : ℕ) ^ k)).trans_eq (card_range _)
  exact_mod_cast this

lemma add_three_le_exp {n : ℕ} {L : ℝ} (hL : 2 + log ((n : ℝ) + 2) ≤ L) :
    (n : ℝ) + 3 ≤ exp L := by
  have h1 : exp (2 + log ((n : ℝ) + 2)) = exp 2 * ((n : ℝ) + 2) := by
    rw [exp_add, exp_log (by positivity)]
  have h2 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
  have h3 := exp_le_exp.2 hL
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **(eq:distant)**: for every `c₀ ≥ 0` and `L ≥ 2 + log(n+2)`, from every simple start, except
on mass `e^{-c₀L⁴}`, for every dyadic `r = 2^k ≤ 4n`:
`Σ_{|i-j|>b₀} G_{≤4r}(N_i, N_j) ≤ distConst d · (c₀+3)² · L⁹ · r` with `b₀ = ⌈2L⌉`. -/
theorem distant (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    runProb G d q (fun l => ∃ k : ℕ, 2 ^ k ≤ 4 * Fintype.card V ∧
      distConst d * (c₀ + 3) ^ 2 * L ^ 9 * 2 ^ k < pairSum G d (b0 L) (4 * 2 ^ k) (word q l)) ≤
      exp (-(c₀ * L ^ 4)) := by
  have hd1 : 1 ≤ d := by omega
  have hL2 := two_le_L hL
  set n := Fintype.card V
  set M := pathConst d * ((c₀ + 1) + 2) * L ^ 5 with hM
  have hM0 : 0 ≤ M := by have := pathConst_pos d; positivity
  set u := c₀ * L ^ 4 + 2 * L with hu
  have hu0 : 0 ≤ u := by positivity
  obtain ⟨P⟩ := has_ports' (G := G) hdeg
  have hlag := stopped_lag_tail hd hdeg P hq (cutoff_b0 hd hL) (tested n) hM0 u
  have hpath := pathBound hd hdeg hq hL (by linarith : 0 ≤ c₀ + 1)
  have hL4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- the threshold comparison
  have hthr : ∀ r : ℕ, 1 ≤ r →
      lagThreshold d r M u ≤ distConst d * (c₀ + 3) ^ 2 * L ^ 9 * r := by
    intro r hr
    refine (lagThreshold_le hd hr hM0 hu0).trans ?_
    have hu1 : u + 1 ≤ (c₀ + 3) * L ^ 4 := by rw [hu]; nlinarith
    have hll := lagLoss_nonneg' d
    have hpc := pathConst_pos d
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc 26 * lagLoss d * M * (u + 1) * r
        ≤ 26 * lagLoss d * M * ((c₀ + 3) * L ^ 4) * r := by gcongr
      _ = distConst d * (c₀ + 3) ^ 2 * L ^ 9 * r := by
          rw [hM, distConst]; ring
  refine (runProb_union hd1 hdeg hq _ _ _ ?_).trans (add_le_add hpath hlag) |>.trans ?_
  · intro t l hl ⟨k, hk, hbig⟩
    by_cases hp : ∃ y, pathConst d * ((c₀ + 1) + 2) * L ^ 5 < profile G d (word q l) y
    · exact Or.inl hp
    · right
      push Not at hp
      refine ⟨hp, 2 ^ k, mem_image.2 ⟨k, scale_lt hk, rfl⟩, ?_⟩
      have h1 := hthr (2 ^ k) (Nat.one_le_two_pow)
      push_cast at h1 ⊢
      exact lt_of_le_of_lt h1 hbig
  · -- arithmetic
    have hS := card_tested_le n
    have hE := add_three_le_exp hL
    calc exp (-((c₀ + 1) * L ^ 4)) + ((tested n).card : ℝ) * exp (-u)
        ≤ exp (-(c₀ * L ^ 4)) * exp (-L) + exp L * (exp (-(c₀ * L ^ 4)) * exp (-(2 * L))) := by
          gcongr
          · rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
          · exact hS.trans hE
          · rw [hu, ← exp_add]; exact le_of_eq (by ring_nf)
      _ = exp (-(c₀ * L ^ 4)) * (2 * exp (-L)) := by
          have : exp L * exp (-(2 * L)) = exp (-L) := by rw [← exp_add]; ring_nf
          rw [← this]; ring
      _ ≤ exp (-(c₀ * L ^ 4)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          have : 2 ≤ exp L := by linarith [add_one_le_exp L]
          rw [exp_neg, mul_inv_le_iff₀ (exp_pos L)]; linarith
      _ = _ := mul_one _

/-- The profile bound used in the good event: `P₁ = pathConst d (c₀+3) L⁵`. -/
def P1 (d : ℕ) (c₀ L : ℝ) : ℝ := pathConst d * (c₀ + 3) * L ^ 5

/-- The distant-pair bound used in the good event: `P₂ = distConst d (c₀+4)² L⁹`. -/
def P2 (d : ℕ) (c₀ L : ℝ) : ℝ := distConst d * (c₀ + 4) ^ 2 * L ^ 9

/-- The good event of Lemmas 5.1–5.2 for a word: `b(A) ≤ P₁` and (eq:distant) with `P₂`. -/
def GoodWord (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (c₀ L : ℝ) (w : List V) : Prop :=
  (∀ y, profile G d w y ≤ P1 d c₀ L) ∧
    ∀ k : ℕ, 2 ^ k ≤ 4 * Fintype.card V →
      pairSum G d (b0 L) (4 * 2 ^ k) w ≤ P2 d c₀ L * 2 ^ k

/-- **The good event fails with probability at most `e^{-c₀L⁴}`** (path bound and (eq:distant)
at `c₀ + 1`, each `≤ e^{-(c₀+1)L⁴}`). -/
theorem goodWord (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    runProb G d q (fun l => ¬ GoodWord G d c₀ L (word q l)) ≤ exp (-(c₀ * L ^ 4)) := by
  have hd1 : 1 ≤ d := by omega
  have hL2 := two_le_L hL
  have h1 := pathBound hd hdeg hq hL (by linarith : 0 ≤ c₀ + 1)
  have h2 := distant hd hdeg hq hL (by linarith : 0 ≤ c₀ + 1)
  refine (runProb_union hd1 hdeg hq _ _ _ ?_).trans (add_le_add h1 h2) |>.trans ?_
  · intro t l _ hng
    unfold GoodWord at hng
    by_cases hp : ∀ y, profile G d (word q l) y ≤ P1 d c₀ L
    · right
      have := not_and.1 hng hp
      push Not at this
      obtain ⟨k, hk, hbig⟩ := this
      refine ⟨k, hk, ?_⟩
      unfold P2 at hbig
      rw [show c₀ + 1 + 3 = c₀ + 4 by ring]
      exact hbig
    · left
      push Not at hp
      obtain ⟨y, hy⟩ := hp
      refine ⟨y, ?_⟩
      unfold P1 at hy
      rw [show c₀ + 1 + 2 = c₀ + 3 by ring]
      exact hy
  · have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith)
    have h : exp (-((c₀ + 1) * L ^ 4)) ≤ exp (-(c₀ * L ^ 4)) * exp (-1) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    have he : 2 * exp (-1) ≤ 1 := by
      have : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      rw [exp_neg, mul_inv_le_iff₀ (exp_pos 1)]; linarith
    nlinarith [exp_pos (-(c₀ * L ^ 4))]

end CriticalCounting.Walks.Prop31.Geom
