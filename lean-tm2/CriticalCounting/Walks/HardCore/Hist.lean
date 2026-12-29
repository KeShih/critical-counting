import CriticalCounting.HardCore.History
import CriticalCounting.Walks.HardCore.Rows

/-!
# Walks/HardCore/Hist: histories of a directed query and the push identity (3.3)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3,
paragraph "Histories" (`paper/critical-counting-walks.tex`, before Proposition 3.1):

> Start a directed query at time zero, removing any earlier fixed deletions from the graph except
> for its predecessor, kept as a vacant site. The nominal chain chooses a uniform nonreverse slot,
> ignoring earlier deletions. A missing slot goes to a dummy. A history is live until a missing or
> erased arrival. A directed root which has already been erased has value zero and needs no
> computation. Let `µ_t` be the live subprobability on histories at depth `t`. At `H = n + 1`
> there are none. A function `g` of the next history pulls back through slot `i` to `g_i`, with
> zero for a failed slot. Then
>   `(1/d) ∑_i ‖g_i‖²_{2,µ_t} = ‖g‖²_{2,µ_{t+1}}`.                                        (3.3)
> On live histories let `Y_t = F(y)`, where `y_i` are the pulls of `Y_{t+1}`.

## Formalization

A directed query is a port numbering `P : PortNumbering G d` and a state `s : HState V d`
(alive set, current vertex, incoming port) with `P.Good s` (the vertex is alive, its predecessor
erased); see `HardCore/History.lean`.

* `Word d t = Fin t → Fin d`: a history of depth `t` is its slot word.  It is live iff
  `P.runF s t w` is `some` (`HardCore/History.lean`).
* `Hist.mu P s t w = d^{-t} · 1[live]`: the live subprobability `µ_t`.
* `Hist.dart P s w j` (`j : Fin (t + 1)`): the incoming dart (vertex, incoming port) of the state
  reached after the first `j` letters, `none` once the history is dead.  Position `0` is the dart
  of the query itself (`dart_zero`).
* `Hist.pull P s i g w = g (w·i)` if the child `w·i` is live, else `0`.
* `Hist.push` (**(3.3)**): `(∑_i ‖pull_i g‖²_{µ_t}) / d = ‖g‖²_{µ_{t+1}}`.
* `Hist.Y P s t w`: the true angle along the word (`0` on dead words); `Hist.Y_eq_angF`: on live
  words `Y_t = F(pull_1 Y_{t+1}, …, pull_d Y_{t+1})`; `Hist.Y_mem`: `0 ≤ Y_t < 2`.
* `Hist.mu_eq_zero_of_card_le`: no live history at depth `t ≥ |S|` (in particular at
  `H = n + 1`); `Hist.mu_zero`: `µ_0` is one atom of mass one; `Hist.sum_mu_le_one`.
* `Hist.l2_angF_pull_sub_le`: (3.2) and (3.3) combined,
  `‖F(pull f) − F(pull g)‖_{µ_t} ≤ ‖f − g‖_{µ_{t+1}}`.
* Generic facts on the weighted norm `l2` of `Walks/HardCore/Rows.lean` (triangle inequality,
  monotonicity, support).

## Deviations

* "Erased earlier deletions" are encoded in the alive set `s.S` of the state; the predecessor is
  vacant by `P.Good s`.  The "dummy" target of a missing slot is not represented: a missing slot
  kills the history (its child is `none`), which is all the live law sees.
* The paper's `H = n + 1` is replaced by any `t ≥ |S|` (`|S| ≤ n`).
* Darts are pairs (vertex, incoming port) rather than directed edges; for a port numbering
  without repeated neighbours these determine each other.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-! ### The weighted `L²` norm -/

section L2

variable {Ω : Type*} [Fintype Ω]

lemma l2_nonneg (ω f : Ω → ℝ) : 0 ≤ l2 ω f := sqrt_nonneg _

lemma l2_sq {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) (f : Ω → ℝ) : l2 ω f ^ 2 = ∑ o, ω o * f o ^ 2 :=
  sq_sqrt (sum_nonneg fun o _ => mul_nonneg (hω o) (sq_nonneg _))

/-- Weighted Cauchy–Schwarz. -/
lemma sum_mul_le_l2_mul_l2 {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) (f g : Ω → ℝ) :
    ∑ o, ω o * (f o * g o) ≤ l2 ω f * l2 ω g := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun o => √(ω o) * f o) (fun o => √(ω o) * g o)
  simp only [mul_pow, sq_sqrt (hω _)] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun o _ => ?_
  rw [show √(ω o) * f o * (√(ω o) * g o) = (√(ω o) * √(ω o)) * (f o * g o) by ring,
    mul_self_sqrt (hω o)]

/-- Minkowski's inequality for `l2`. -/
lemma l2_add_le {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) (f g : Ω → ℝ) :
    l2 ω (fun o => f o + g o) ≤ l2 ω f + l2 ω g := by
  have hcs := sum_mul_le_l2_mul_l2 hω f g
  calc l2 ω (fun o => f o + g o) ≤ √((l2 ω f + l2 ω g) ^ 2) := by
        apply sqrt_le_sqrt
        have e : ∑ o, ω o * (f o + g o) ^ 2
            = ∑ o, ω o * f o ^ 2 + 2 * ∑ o, ω o * (f o * g o) + ∑ o, ω o * g o ^ 2 := by
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun o _ => by ring
        rw [e, ← l2_sq hω f, ← l2_sq hω g]
        nlinarith [hcs]
    _ = l2 ω f + l2 ω g := sqrt_sq (add_nonneg (l2_nonneg _ _) (l2_nonneg _ _))

lemma l2_congr {ω : Ω → ℝ} {f g : Ω → ℝ} (h : ∀ o, ω o ≠ 0 → f o = g o) : l2 ω f = l2 ω g := by
  unfold l2
  congr 1
  refine sum_congr rfl fun o _ => ?_
  by_cases ho : ω o = 0
  · simp [ho]
  · rw [h o ho]

lemma l2_mono {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) {f g : Ω → ℝ}
    (h : ∀ o, ω o ≠ 0 → |f o| ≤ |g o|) : l2 ω f ≤ l2 ω g := by
  unfold l2
  apply sqrt_le_sqrt
  refine sum_le_sum fun o _ => ?_
  by_cases ho : ω o = 0
  · simp [ho]
  · apply mul_le_mul_of_nonneg_left _ (hω o)
    rw [← sq_abs (f o), ← sq_abs (g o)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h o ho) 2

lemma l2_sub_le {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) (f g h : Ω → ℝ) :
    l2 ω (fun o => f o - h o) ≤ l2 ω (fun o => f o - g o) + l2 ω (fun o => g o - h o) := by
  have := l2_add_le hω (fun o => f o - g o) (fun o => g o - h o)
  simpa only [sub_add_sub_cancel] using this

lemma l2_neg (ω f : Ω → ℝ) : l2 ω (fun o => -f o) = l2 ω f := by
  unfold l2; simp only [neg_sq]

lemma l2_sub_comm (ω f g : Ω → ℝ) : l2 ω (fun o => f o - g o) = l2 ω (fun o => g o - f o) := by
  unfold l2; congr 1; exact sum_congr rfl fun o _ => by ring

lemma l2_zero (ω : Ω → ℝ) : l2 ω (fun _ => 0) = 0 := by simp [l2]

/-- A pointwise bound `|f| ≤ c` on the support gives `‖f‖_ω ≤ c √(ω(1))`. -/
lemma l2_le_of_abs_le {ω : Ω → ℝ} (hω : ∀ o, 0 ≤ ω o) {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ o, ω o ≠ 0 → |f o| ≤ c) : l2 ω f ≤ c * √(∑ o, ω o) := by
  unfold l2
  rw [← sqrt_sq hc, ← sqrt_mul (sq_nonneg _)]
  apply sqrt_le_sqrt
  rw [mul_sum]
  refine sum_le_sum fun o _ => ?_
  by_cases ho : ω o = 0
  · simp [ho]
  · rw [mul_comm (c ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (hω o)
    rw [← sq_abs (f o)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h o ho) 2

end L2

/-! ### Words, darts, the live law -/

/-- A history of depth `t`: its slot word. -/
abbrev Word (d t : ℕ) := Fin t → Fin d

/-- A dart: (vertex, incoming port). -/
abbrev Dart (V : Type*) (d : ℕ) := V × Fin (d + 1)

/-- Sum over the extensions of words by one letter. -/
lemma sum_snoc {d : ℕ} {M : Type*} [AddCommMonoid M] {t : ℕ} (f : Word d (t + 1) → M) :
    ∑ w : Word d t, ∑ i : Fin d, f (Fin.snoc w i) = ∑ w : Word d (t + 1), f w := by
  rw [← (Fin.snocEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The prefix of length `j ≤ t`. -/
def pre {d t : ℕ} (w : Word d t) (j : ℕ) (hj : j ≤ t) : Word d j := fun k => w (Fin.castLE hj k)

lemma pre_self {d t : ℕ} (w : Word d t) : pre w t le_rfl = w := by
  funext k; simp [pre]

namespace Hist

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The live subprobability `µ_t`: mass `d^{-t}` on each live word of length `t`. -/
def mu (t : ℕ) (w : Word d t) : ℝ := if (P.runF s t w).isSome then ((d : ℝ)⁻¹) ^ t else 0

/-- The incoming dart at position `j` (after `j` letters); `none` once dead. -/
def dart {t : ℕ} (w : Word d t) (j : Fin (t + 1)) : Option (Dart V d) :=
  (P.runF s j (pre w j (Nat.lt_succ_iff.mp j.isLt))).map fun st => (st.x, st.inc)

/-- Pull back through slot `i`: `g (w·i)` if the child is live, `0` for a failed slot. -/
def pull {t : ℕ} (i : Fin d) (g : Word d (t + 1) → ℝ) (w : Word d t) : ℝ :=
  if (P.runF s (t + 1) (Fin.snoc w i)).isSome then g (Fin.snoc w i) else 0

/-- The true angle along a word (`0` on a dead word). -/
def Y (t : ℕ) (w : Word d t) : ℝ := P.Yt G (lamC d) s t w

/-! #### Liveness -/

lemma isSome_of_snoc {t : ℕ} {w : Word d t} {i : Fin d}
    (h : (P.runF s (t + 1) (Fin.snoc w i)).isSome) : (P.runF s t w).isSome := by
  rw [PortNumbering.runF_snoc] at h
  rcases h0 : P.runF s t w with _ | st
  · rw [h0] at h; simp at h
  · rfl

/-- Prefixes of live words are live. -/
lemma isSome_pre : ∀ {t : ℕ} (w : Word d t) (j : ℕ) (hj : j ≤ t),
    (P.runF s t w).isSome → (P.runF s j (pre w j hj)).isSome := by
  intro t
  induction t with
  | zero =>
    intro w j hj _
    obtain rfl : j = 0 := by omega
    simp [PortNumbering.runF]
  | succ t ih =>
    intro w j hj h
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · have h1 : (P.runF s t (Fin.init w)).isSome := by
        simp only [PortNumbering.runF] at h
        rcases h0 : P.runF s t (Fin.init w) with _ | st
        · rw [h0] at h; simp at h
        · rfl
      have := ih (Fin.init w) j (by omega) h1
      have e : pre (Fin.init w) j (by omega) = pre w j hj := by
        funext k; simp only [pre, Fin.init]; congr 1
      rwa [e] at this
    · obtain rfl : j = t + 1 := by omega
      rwa [pre_self]

/-! #### The live law -/

lemma mu_nonneg (t : ℕ) (w : Word d t) : 0 ≤ mu P s t w := by
  unfold mu; split_ifs <;> positivity

lemma mu_eq_zero_iff {t : ℕ} {w : Word d t} (hd : 0 < d) :
    mu P s t w = 0 ↔ (P.runF s t w).isSome = false := by
  unfold mu
  have : ((d : ℝ)⁻¹) ^ t ≠ 0 := by positivity
  cases h : (P.runF s t w).isSome
  · simp
  · rw [if_pos rfl]
    exact ⟨fun h' => absurd h' this, fun h' => by cases h'⟩

lemma mu_zero (w : Word d 0) : mu P s 0 w = 1 := by
  simp [mu, PortNumbering.runF]

/-- `µ_0` is one atom of mass one: `‖f‖_{µ_0} = |f(root)|`. -/
lemma l2_mu_zero (w₀ : Word d 0) (f : Word d 0 → ℝ) : l2 (mu P s 0) f = |f w₀| := by
  unfold l2
  rw [Fintype.sum_unique, mu_zero, one_mul, sqrt_sq_eq_abs]
  congr 1
  exact congrArg f (Subsingleton.elim _ _)

/-- No live history at depth `t ≥ |S|`. -/
lemma mu_eq_zero_of_card_le (hs : P.Good s) {t : ℕ} (ht : s.S.card ≤ t) (w : Word d t) :
    mu P s t w = 0 := by
  unfold mu
  rw [if_neg]
  intro h
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp h
  have := P.runF_lt_card hs hst
  omega

lemma sum_mu_le_one (hd : 0 < d) (t : ℕ) : ∑ w, mu P s t w ≤ 1 := by
  calc ∑ w, mu P s t w ≤ ∑ _w : Word d t, ((d : ℝ)⁻¹) ^ t :=
        sum_le_sum fun w _ => by unfold mu; split_ifs <;> [exact le_rfl; positivity]
    _ = 1 := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]

/-! #### Pulls -/

lemma pull_sub {t : ℕ} (i : Fin d) (f g : Word d (t + 1) → ℝ) (w : Word d t) :
    pull P s i (fun v => f v - g v) w = pull P s i f w - pull P s i g w := by
  unfold pull; split_ifs <;> simp

lemma pull_add {t : ℕ} (i : Fin d) (f g : Word d (t + 1) → ℝ) (w : Word d t) :
    pull P s i (fun v => f v + g v) w = pull P s i f w + pull P s i g w := by
  unfold pull; split_ifs <;> simp

lemma pull_mul {t : ℕ} (i : Fin d) (f g : Word d (t + 1) → ℝ) (w : Word d t) :
    pull P s i (fun v => f v * g v) w = pull P s i f w * pull P s i g w := by
  unfold pull; split_ifs <;> simp

lemma pull_const_mul {t : ℕ} (i : Fin d) (a : ℝ) (f : Word d (t + 1) → ℝ) (w : Word d t) :
    pull P s i (fun v => a * f v) w = a * pull P s i f w := by
  unfold pull; split_ifs <;> simp

lemma pull_sum {t : ℕ} {ι : Type*} (S : Finset ι) (i : Fin d) (f : ι → Word d (t + 1) → ℝ)
    (w : Word d t) : pull P s i (fun v => ∑ k ∈ S, f k v) w = ∑ k ∈ S, pull P s i (f k) w := by
  unfold pull; split_ifs <;> simp

lemma pull_zero {t : ℕ} (i : Fin d) (w : Word d t) : pull P s i (fun _ => 0) w = 0 := by
  unfold pull; split_ifs <;> rfl

/-- **(3.3)**: `(1/d) ∑_i ‖g_i‖²_{2,µ_t} = ‖g‖²_{2,µ_{t+1}}`. -/
theorem push (hd : 0 < d) {t : ℕ} (g : Word d (t + 1) → ℝ) :
    (∑ i, l2 (mu P s t) (pull P s i g) ^ 2) / d = l2 (mu P s (t + 1)) g ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp_rw [l2_sq (mu_nonneg P s _)]
  have key : ∀ (w : Word d t) (i : Fin d), mu P s t w * pull P s i g w ^ 2
      = d * (mu P s (t + 1) (Fin.snoc w i) * g (Fin.snoc w i) ^ 2) := by
    intro w i
    unfold pull
    by_cases h : (P.runF s (t + 1) (Fin.snoc w i)).isSome
    · have h0 := isSome_of_snoc P s h
      simp only [mu, h, h0, if_true]
      rw [pow_succ ((d : ℝ)⁻¹) t]
      calc _ = ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ)⁻¹ ^ t * g (Fin.snoc w i) ^ 2) := by
            rw [mul_inv_cancel₀ hd0, one_mul]
        _ = _ := by ring
    · simp only [mu, h]
      simp
  rw [sum_comm]
  simp_rw [key, ← mul_sum]
  rw [sum_snoc (fun v => mu P s (t + 1) v * g v ^ 2)]
  field_simp

/-! #### Darts -/

lemma dart_zero {t : ℕ} (w : Word d t) : dart P s w 0 = some (s.x, s.inc) := by
  simp [dart, PortNumbering.runF]

lemma dart_last {t : ℕ} (w : Word d t) :
    dart P s w (Fin.last t) = (P.runF s t w).map fun st => (st.x, st.inc) := by
  simp only [dart, Fin.val_last]
  rw [pre_self]

/-- Extending a word does not change its earlier darts. -/
lemma dart_snoc_castSucc {t : ℕ} (w : Word d t) (i : Fin d) (j : Fin (t + 1)) :
    dart P s (Fin.snoc w i : Word d (t + 1)) j.castSucc = dart P s w j := by
  unfold dart
  have e : pre (Fin.snoc w i : Word d (t + 1)) (j.castSucc : ℕ)
      (Nat.lt_succ_iff.mp j.castSucc.isLt) = pre w j (Nat.lt_succ_iff.mp j.isLt) := by
    funext k
    simp only [pre]
    have : (Fin.castLE (Nat.lt_succ_iff.mp j.castSucc.isLt) k : Fin (t + 1))
        = (Fin.castLE (Nat.lt_succ_iff.mp j.isLt) k).castSucc := Fin.ext rfl
    rw [this, Fin.snoc_castSucc]
  rw [e]
  rfl

lemma dart_isSome {t : ℕ} {w : Word d t} (h : (P.runF s t w).isSome) (j : Fin (t + 1)) :
    (dart P s w j).isSome := by
  unfold dart
  rw [Option.isSome_map]
  exact isSome_pre P s w j _ h

/-! #### True angles -/

lemma Y_of_none {t : ℕ} {w : Word d t} (h : P.runF s t w = none) : Y P s t w = 0 := by
  simp [Y, PortNumbering.Yt, h, PortNumbering.stAngle]

lemma pull_Y {t : ℕ} (i : Fin d) (w : Word d t) :
    pull P s i (Y P s (t + 1)) w = Y P s (t + 1) (Fin.snoc w i) := by
  unfold pull
  split_ifs with h
  · rfl
  · rw [Y_of_none P s (Option.not_isSome_iff_eq_none.mp h)]

/-- On live words, `Y_t = F(y)` with `y_i` the pulls of `Y_{t+1}`. -/
theorem Y_eq_angF (hd : 2 ≤ d) (hs : P.Good s) {t : ℕ} {w : Word d t}
    (hw : (P.runF s t w).isSome) :
    Y P s t w = angF (lamC d) (fun i => pull P s i (Y P s (t + 1)) w) := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hw
  simp_rw [pull_Y]
  exact P.Yt_gibbs (lamC_pos hd).le hs hst

lemma Y_mem (hd : 2 ≤ d) (hs : P.Good s) {t : ℕ} (w : Word d t) :
    0 ≤ Y P s t w ∧ Y P s t w < 2 := by
  by_cases hw : (P.runF s t w).isSome
  · rw [Y_eq_angF P s hd hs hw]; exact angF_mem_Ico hd _
  · rw [Y_of_none P s (Option.not_isSome_iff_eq_none.mp hw)]; norm_num

/-! #### Contraction in the live law -/

/-- (3.2) and (3.3) combined: `‖F(pull f) − F(pull g)‖_{µ_t} ≤ ‖f − g‖_{µ_{t+1}}`. -/
theorem l2_angF_pull_sub_le (hd : 2 ≤ d) {t : ℕ} (f g : Word d (t + 1) → ℝ) :
    l2 (mu P s t) (fun w => angF (lamC d) (fun i => pull P s i f w)
        - angF (lamC d) (fun i => pull P s i g w))
      ≤ l2 (mu P s (t + 1)) (fun w => f w - g w) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hμ := mu_nonneg P s
  rw [← sqrt_sq (l2_nonneg _ (fun w => f w - g w)), ← push P s (by omega)]
  unfold l2
  apply sqrt_le_sqrt
  simp_rw [sq_sqrt (sum_nonneg fun w _ => mul_nonneg (hμ t w) (sq_nonneg _))]
  rw [sum_comm, sum_div]
  refine sum_le_sum fun w _ => ?_
  have h := angF_sq_sub_le hd (fun i => pull P s i g w) (fun i => pull P s i f w)
  simp_rw [pull_sub]
  calc mu P s t w * (angF (lamC d) (fun i => pull P s i f w)
        - angF (lamC d) (fun i => pull P s i g w)) ^ 2
      ≤ mu P s t w * ((∑ i, (pull P s i f w - pull P s i g w) ^ 2) / d) :=
        mul_le_mul_of_nonneg_left h (hμ t w)
    _ = (∑ i, mu P s t w * (pull P s i f w - pull P s i g w) ^ 2) / d := by
        rw [mul_div_assoc', mul_sum]

end Hist

end CriticalCounting.Walks.HardCore
