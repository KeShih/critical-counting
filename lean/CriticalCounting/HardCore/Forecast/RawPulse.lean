import CriticalCounting.HardCore.Forecast.RawSpike
import CriticalCounting.HardCore.Forecast.LiftedPulse
import CriticalCounting.HardCore.Forecast.Slot

/-!
# Physical raw column via the transported log-vacancy stack

This is a conditional quantitative transfer at the empty spike. The
fixed extra prior H is in the FIELD, not the child map. Nothing is
discarded on the basis of latent or fresh erasures, and every hypothesis
on an external draw is restricted to positive mass. Fresh hit, smooth
multiplier and remote costs are separate. The pulse stack is the squared
norm of the exact ordered sum at U16, *not* a sum of squared increments.

Integration notes (review). Status: an exact conditional one-level transfer at the empty spike. It is not a proof of (U14) and has no cost model. raw_column: for d ≥ 2, a finite normalised product law μ, α > 0, B, C ≥ 0, ordered lists with (L j a).toFinset = J j a, and any static `tested` satisfying Trials, it proves raw_n(columnCost μ α k (unionChange J (atRow P H ·))) ≤ B·X + C·d²·W + m·crude(m,k,α)·ε. Here X bounds raw_n of the fresh-hit mass Σ_j Pr_j[st.x ∈ J_j], W bounds raw_{n+1} of logCost (the column of the exact ordered (U16) log-pulse sums at the children, at the same order k), and ε bounds the raw mass of untested rows (set tested on dead slots to true, otherwise dead mass is charged to ε). The fixed prior H is in the field only: step P is the uncut child map (Forecast/Slot). The left side is exactly the hcol premise of RawSpike.raw_top/root_union with child := step P and F := atRow P H. So, with horizon n+1, top_{k+1}(unionField J (atRow P H s)) ≤ α²(BX + Cd²W + m·crude·ε)/(k+1)². That composition, and the RootCap glue (H = ∅, s = start P st, μ = passing, J = erasures with lists from LiftedPulse.trace_set, probe J (some st) = unionField J (atRow P ∅ (start P st ·)) propositionally), are not written. RootCap/PositiveStack.Frozen then need this at every restarted root, every positive-mass frozen assignment and every grade k+1 ≤ R, with one W. Weight-bearing inputs, none proved: (i) Trials-B is cost(unionField J (atRow P H t)) = Σ_{j≤k} top_j of the row field, including top_0 = F_t(∅)² ≤ 4. This is the order-≤k (I) stack pointwise at every tested row, not an 'endpoint' bound, and B = crude is the trivial choice. (ii) Trials-C (Mult) is the plus-lifted multiplier bound for sec(input(H∪U), input(H∪U∪J)) on Scoped vectors. It is unproved, and even 0 < sec ≤ 1/2 is not proved; it must be independent of m. (iii) X, W and ε. W is the same-order column of the ℓ-transformed children's field one level deeper, so this transfer reduces neither order nor depth and cannot be iterated (factor C·d²). W needs an independent transport estimate ((U17)–(U23)). The route (sec multiplier, Cauchy–Schwarz over the d children) differs from the paper's conversion (inverse divided difference of ℓ, κ-corrected telescoping), and may lose the cross-child cancellation. (iv) crude(m,k,α) ≤ 4Σ_{j≤k}(4mα²)^j/(j!)² grows with m and k. A bound independent of m needs ε ≲ 1/(m·crude), comparable to PhysicalRoots' τ ≈ e^{-Ω((R+1)L)}. Note the name clash: W here is not RootCap's or Frozen's W, and ε is not the D.2 tolerance. Closes: the algebraic angle-to-log-pulse step of the U14 ⇒ (I) chain at δ_∅, with hits, multiplier and omitted rows kept separate and no factor in the length of a fresh word. Still open: everything listed in (i)–(iv), the root_union/RootCap glue, and (U14) itself.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-raw-pulse (sha256 59557237...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset Seeds Triangular RawRowTrial RawSpike

variable {m k d : ℕ} {Ω : Fin m → Type*} {α B C : ℝ}

section Charges

variable [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}

/-- A single emission response tested at the empty spike. -/
def cost (μ : ∀ i, Ω i → ℝ) (α : ℝ) (k : ℕ) (g : Vertex Ω) : ℝ :=
  energy μ (PositiveStack.cuts m k) (plus (weight α) g (spike Ω))

theorem cost_nonneg (hμ : ∀ i a, 0 ≤ μ i a) (α : ℝ) (k : ℕ) (g : Vertex Ω) :
    0 ≤ cost μ α k g := by
  unfold cost energy total pexp
  exact sum_nonneg fun T _ => sum_nonneg fun x _ =>
    mul_nonneg (pmass_nonneg hμ x) (sq_nonneg (plus (weight α) g (spike Ω) T x))

theorem cost_neg (μ : ∀ i, Ω i → ℝ) (α : ℝ) (k : ℕ) (g : Vertex Ω) :
    cost μ α k (-g) = cost μ α k g := by
  simp only [cost, energy, total, plus_spike, diff, Pi.neg_apply, mul_neg,
    sum_neg_distrib, neg_sq]

theorem cost_zero (μ : ∀ i, Ω i → ℝ) (α : ℝ) (k : ℕ) :
    cost μ α k 0 = 0 := by simp [cost, energy, total, plus_spike, diff, pexp]

theorem cost_sum (hμ : ∀ i a, 0 ≤ μ i a) (α : ℝ) (k : ℕ) (g : Fin d → Vertex Ω) :
    cost μ α k (∑ i, g i) ≤ (d : ℝ) * ∑ i, cost μ α k (g i) := by
  have he (T : Finset (Fin m)) (x : Vec Ω) :
      plus (weight α) (∑ i, g i) (spike Ω) T x =
        ∑ i, plus (weight α) (g i) (spike Ω) T x := by
    simp only [plus_spike, diff, Finset.sum_apply, mul_sum]
    rw [sum_comm]
  unfold cost energy total
  calc
    _ ≤ ∑ T ∈ PositiveStack.cuts m k, pexp μ (fun x =>
        (d : ℝ) * ∑ i, (plus (weight α) (g i) (spike Ω) T x)^2) := by
      refine sum_le_sum fun T _ => pexp_mono hμ fun x => ?_
      change (plus (weight α) (∑ i, g i) (spike Ω) T x)^2 ≤ _
      rw [he]
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d))
        (fun _ => (1 : ℝ)) (fun i => plus (weight α) (g i) (spike Ω) T x)
    _ = _ := by
      simp only [pexp_const_mul, pexp_sum, ← mul_sum]
      rw [sum_comm]

/-- Crude finite cost of one response of modulus at most two. -/
def crude (m k : ℕ) (α : ℝ) : ℝ :=
  ∑ T ∈ PositiveStack.cuts m k, (weight α T.card * (2 ^ T.card * 2))^2

theorem crude_nonneg (m k : ℕ) (α : ℝ) : 0 ≤ crude m k α :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cost_crude (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hα : 0 < α) {g : Vertex Ω} (hg : ∀ T x, |g T x| ≤ 2) (k : ℕ) :
    cost μ α k g ≤ crude m k α := by
  unfold cost energy total crude
  refine sum_le_sum fun T _ => ?_
  refine le_trans ?_ (pexp_const h1 ((weight α T.card * (2 ^ T.card * 2))^2)).le
  refine pexp_mono hμ fun x => ?_
  have hd : |diff g T ∅ x| ≤ 2 ^ T.card * 2 := by
    unfold diff
    calc
      _ ≤ ∑ _I ∈ T.powerset, (2 : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => ?_)
        simpa [abs_mul, abs_pow] using hg (∅ ∪ I) x
      _ = _ := by simp [card_powerset]
  change (plus (weight α) g (spike Ω) T x)^2 ≤ _
  rw [plus_spike, ← sq_abs (weight α T.card * _)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [abs_mul, abs_of_pos (weight_pos hα T.card)]
  exact mul_le_mul_of_nonneg_left hd (weight_pos hα T.card).le

/-- The multiplier hypothesis is only on the scoped activation space. -/
def Mult (μ : ∀ i, Ω i → ℝ) (α : ℝ) (k : ℕ) (C : ℝ) (f : Vertex Ω) : Prop :=
  ∀ u, Scoped u →
    energy μ (PositiveStack.cuts m k) (plus (weight α) f u) ≤
      C * energy μ (PositiveStack.cuts m k) u

theorem cost_product (hα : 0 < α) {f g : Vertex Ω} (hf : Mult μ α k C f)
    (hg : Scoped g) : cost μ α k (f * g) ≤ C * cost μ α k g := by
  unfold cost
  rw [plus_mul (fun n => (weight_pos hα n).ne')]
  exact hf _ (Scoped.plus (c := weight α) hg (by intro T x y _; rfl))

/-- Uniform smallness on a restricted support, never a claim of
uniformity under an exponentially unlikely bridge. -/
theorem charge (hμ : ∀ i a, 0 ≤ μ i a)
    {A : External Ω} {b : ∀ i, Ω i → ℝ} {Z : Fin d → External Ω}
    (h : ∀ j a, 0 < μ j a → cost μ α k (A j a) ≤
      B * b j a + C * ∑ i, cost μ α k (Z i j a)) :
    columnCost μ α k A ≤ B * (∑ j, ∑ a, μ j a * b j a) +
      C * ∑ i, columnCost μ α k (Z i) := by
  change (∑ j, ∑ a, μ j a * cost μ α k (A j a)) ≤
    B * (∑ j, ∑ a, μ j a * b j a) + C * ∑ i, ∑ j, ∑ a, μ j a * cost μ α k (Z i j a)
  calc
    _ ≤ ∑ j, ∑ a, μ j a * (B * b j a + C * ∑ i, cost μ α k (Z i j a)) := by
      refine sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
      rcases (hμ j a).eq_or_lt with hz | hp
      · rw [← hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (h j a hp) hp.le
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun j _ =>
          sum_congr rfl fun a _ => mul_left_comm _ _ _
      · rw [sum_comm (s := (univ : Finset (Fin d))) (t := (univ : Finset (Fin m)))]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun i _ =>
          sum_congr rfl fun a _ => mul_left_comm _ _ _

end Charges

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (P : PortNumbering G d) (H : Finset V)
  (J : ∀ j, Ω j → Finset V) (L : ∀ j, Ω j → List V)

/-- H, including any frozen lower-grade data, is *not* part of step. -/
def atRow (t : Slot P) (U : Finset V) : ℝ :=
  value G (lamC d) t.val (H ∪ U)

/-- Exact ordered log pulse before any trajectory/screen restriction. -/
def logWord (t : Slot P) : External Ω :=
  fun j a => unionField J (fun U => scan G (lamC d) t.val (H ∪ U) (L j a))

def factor (st : HState V d) (j : Fin m) (a : Ω j) : Vertex Ω :=
  unionField J (fun U => multiplier P (lamC d) st (L j a) (H ∪ U))

def hit (t : Slot P) (j : Fin m) (a : Ω j) : ℝ :=
  match t.val with
  | none => 0
  | some st => if st.x ∈ J j a then 1 else 0

omit [Fintype V] [DecidableRel G.Adj] in
theorem hit_nonneg (t : Slot P) (j : Fin m) (a : Ω j) : 0 ≤ hit P J t j a := by
  unfold hit
  cases t.val with
  | none => exact le_rfl
  | some st => by_cases h : st.x ∈ J j a <;> simp [h]

theorem log_scoped (t : Slot P) (j : Fin m) (a : Ω j) :
    Scoped (∑ i, logWord P H J L (step P t i) j a) := by
  intro T x y he
  have hu : T.biUnion (fun u => J u (x u)) = T.biUnion (fun u => J u (y u)) :=
    biUnion_congr rfl (fun u hu => congrArg (J u) (he u hu))
  simp only [Finset.sum_apply, logWord, unionField, hu]

theorem response_eq (hd : 2 ≤ d) (hl : ∀ j a, (L j a).toFinset = J j a)
    {t : Slot P} {st : HState V d} (ht : t.val = some st) (j : Fin m) (a : Ω j) :
    unionChange J (atRow P H t) j a =
      if st.x ∈ J j a then -(unionField J (atRow P H t)) else
        factor P H J L st j a * ∑ i, logWord P H J L (step P t i) j a := by
  funext T x
  let U := T.biUnion fun i => J i (x i)
  have h := value_change P (lamC_pos hd).le (t.property st ht) (H ∪ U) (L j a)
  rw [hl j a, union_left_comm (J j a) H U] at h
  by_cases hh : st.x ∈ J j a
  · rw [if_pos hh] at h ⊢
    simpa only [unionChange, unionField, atRow, ht, Pi.neg_apply, U] using h
  · rw [if_neg hh] at h ⊢
    simpa only [unionChange, unionField, atRow, ht, Pi.mul_apply, factor, Finset.sum_apply,
      logWord, step, Option.bind_some, U] using h

theorem row_mem (hd : 2 ≤ d) (t : Slot P) (U : Finset V) :
    0 ≤ atRow P H t U ∧ atRow P H t U ≤ 2 := by
  unfold atRow
  cases ht : t.val with
  | none => simp [value]
  | some st =>
    rw [value_eq P (lamC_pos hd).le (t.property st ht)]
    unfold input
    rw [← outer_sum]
    by_cases hh : st.x ∈ H ∪ U
    · simp [alive, hh]
    · rw [alive, if_neg hh, one_mul]
      exact ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩

theorem response_bounded (hd : 2 ≤ d) (t : Slot P) (j : Fin m) (a : Ω j)
    (T : Finset (Fin m)) (x : Vec Ω) :
    |unionChange J (atRow P H t) j a T x| ≤ 2 := by
  let U := T.biUnion fun i => J i (x i)
  have he := row_mem P H hd t (J j a ∪ U)
  have hf := row_mem P H hd t U
  change |atRow P H t (J j a ∪ U) - atRow P H t U| ≤ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [∀ j, Fintype (Ω j)] {μ : ∀ j, Ω j → ℝ}

/-- This is an endpoint and smooth-factor trial on admitted static
states only. Neither trial assumes smallness on omitted prefixes. -/
def Trials (μ : ∀ j, Ω j → ℝ) (α : ℝ) (k : ℕ) (B C : ℝ)
    (tested : Slot P → Bool) : Prop :=
  ∀ t : Slot P, tested t = true → ∀ st, t.val = some st →
    cost μ α k (unionField J (atRow P H t)) ≤ B ∧
    ∀ j a, 0 < μ j a → st.x ∉ J j a → Mult μ α k C (factor P H J L st j a)

def hitMass (μ : ∀ j, Ω j → ℝ) (t : Slot P) : ℝ :=
  ∑ j, ∑ a, μ j a * hit P J t j a

def logCost (μ : ∀ j, Ω j → ℝ) (α : ℝ) (k : ℕ) (t : Slot P) : ℝ :=
  columnCost μ α k (logWord P H J L t)

omit [Fintype V] [DecidableRel G.Adj] in
theorem hitMass_nonneg (hμ : ∀ i a, 0 ≤ μ i a) (t : Slot P) :
    0 ≤ hitMass P J μ t :=
  sum_nonneg fun j _ => sum_nonneg fun a _ => mul_nonneg (hμ j a) (hit_nonneg P J t j a)

theorem logCost_nonneg (hμ : ∀ i a, 0 ≤ μ i a) (α : ℝ) (k : ℕ) (t : Slot P) :
    0 ≤ logCost P H J L μ α k t := by
  change 0 ≤ ∑ j, ∑ a, μ j a * cost μ α k (logWord P H J L t j a)
  exact sum_nonneg fun j _ => sum_nonneg fun a _ =>
    mul_nonneg (hμ j a) (cost_nonneg hμ α k (logWord P H J L t j a))

variable {tested : Slot P → Bool}

theorem admitted (hd : 2 ≤ d) (hμ : ∀ i a, 0 ≤ μ i a)
    (hl : ∀ j a, (L j a).toFinset = J j a) (hα : 0 < α)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : Trials P H J L μ α k B C tested) (t : Slot P) (ht : tested t = true) :
    columnCost μ α k (unionChange J (atRow P H t)) ≤
      B * hitMass P J μ t + (C * d) * ∑ i, logCost P H J L μ α k (step P t i) := by
  refine charge hμ (b := hit P J t) (Z := fun i => logWord P H J L (step P t i)) ?_
  intro j a ha
  have hh := mul_nonneg hB (hit_nonneg P J t j a)
  have hs : 0 ≤ (C * d) * ∑ i, cost μ α k (logWord P H J L (step P t i) j a) :=
    mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (sum_nonneg fun i _ =>
      cost_nonneg hμ α k _)
  cases he : t.val with
  | none =>
    have hz : unionChange J (atRow P H t) j a = 0 := by
      funext T x
      simp [unionChange, unionField, atRow, he, value]
    rw [hz, cost_zero]
    exact add_nonneg hh hs
  | some st =>
    obtain ⟨hb,hc⟩ := h t ht st he
    rw [response_eq P H J L hd hl he]
    by_cases hp : st.x ∈ J j a
    · rw [if_pos hp, cost_neg]
      apply le_add_of_le_of_nonneg _ hs
      simpa [hit, he, hp] using hb
    · rw [if_neg hp]
      apply le_add_of_nonneg_of_le hh
      refine (cost_product hα (hc j a ha hp) (log_scoped P H J L t j a)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cost_sum hμ α k _) hC

theorem omitted (hd : 2 ≤ d) (hμ : ∀ i a, 0 ≤ μ i a)
    (h1 : ∀ i, ∑ a, μ i a = 1) (hα : 0 < α) (k : ℕ) (t : Slot P) :
    columnCost μ α k (unionChange J (atRow P H t)) ≤ (m : ℝ) * crude m k α := by
  calc
    _ ≤ ∑ j : Fin m, ∑ a, μ j a * crude m k α := by
      refine sum_le_sum fun j _ => sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (cost_crude hμ h1 hα (response_bounded P H J hd t j a) k) (hμ j a)
    _ = _ := by simp [← sum_mul, h1]

def missed {S : Type*} (tested : S → Bool) (t : S) : ℝ := if tested t then 0 else 1

theorem pointwise (hd : 2 ≤ d) (hμ : ∀ i a, 0 ≤ μ i a)
    (h1 : ∀ i, ∑ a, μ i a = 1) (hl : ∀ j a, (L j a).toFinset = J j a)
    (hα : 0 < α) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : Trials P H J L μ α k B C tested) (t : Slot P) :
    columnCost μ α k (unionChange J (atRow P H t)) ≤
      B * hitMass P J μ t + (C * d) * (∑ i, logCost P H J L μ α k (step P t i)) +
      ((m : ℝ) * crude m k α) * missed tested t := by
  by_cases ht : tested t = true
  · simpa only [missed, if_pos ht, mul_zero, add_zero] using
      admitted P H J L hd hμ hl hα hB hC h t ht
  · rw [missed, if_neg ht, mul_one]
    apply le_add_of_nonneg_of_le _ (omitted P H J hd hμ h1 hα k t)
    exact add_nonneg (mul_nonneg hB (hitMass_nonneg P J hμ t))
      (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _))
        (sum_nonneg fun i _ => logCost_nonneg P H J L hμ α k _))

private theorem raw_scale {S : Type*} (child : S → Fin d → S) (r : ℝ) (f : S → ℝ)
    (n : ℕ) (s : S) :
    raw child (fun t => r * f t) n s = r * raw child f n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih => simp only [raw, ih, AngularLoss.slotAvg_mul, mul_add]

/-- Empty-spike U14 with explicit physical premises. B,C are squared
constants. X bounds the raw fresh-hit intensity, W the transported
ordered log stack, and ε the remote raw mass. The static tree and H
are identical across the three inputs; no hypothesis conditions on
survival or deletes a latent type after making a fresh draw. -/
theorem raw_column (hd : 2 ≤ d) (hμ : ∀ i a, 0 ≤ μ i a)
    (h1 : ∀ i, ∑ a, μ i a = 1) (hl : ∀ j a, (L j a).toFinset = J j a)
    (hα : 0 < α) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : Trials P H J L μ α k B C tested)
    (n : ℕ) (s : Slot P) {X W ε : ℝ}
    (hx : raw (step P) (hitMass P J μ) n s ≤ X)
    (hw : raw (step P) (logCost P H J L μ α k) (n+1) s ≤ W)
    (he : raw (step P) (missed tested) n s ≤ ε) :
    raw (step P) (fun t => columnCost μ α k (unionChange J (atRow P H t))) n s ≤
      B * X + C * (d : ℝ)^2 * W + ((m : ℝ) * crude m k α) * ε := by
  have hr := raw_mono (step P) (pointwise P H J L hd hμ h1 hl hα hB hC h) n s
  rw [raw_add, raw_add, raw_scale, raw_scale, raw_scale, raw_children (step P) hd] at hr
  refine hr.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx hB) ?_)
    (mul_le_mul_of_nonneg_left he (mul_nonneg (Nat.cast_nonneg _) (crude_nonneg _ _ _))))
  rw [← mul_assoc, mul_assoc C (d : ℝ) (d : ℝ), ← sq (d : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ (logCost_nonneg P H J L hμ α k s)).trans hw)
    (mul_nonneg hC (sq_nonneg _))

end CriticalCounting.ForecastSwap.LiftedPulse
