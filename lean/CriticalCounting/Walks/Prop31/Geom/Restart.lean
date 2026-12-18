import CriticalCounting.Walks.Prop31.Geom.RunTree
import CriticalCounting.HardCore.Walk.ScoreExpectation

/-!
# Markov restarts for additive charges of the raw walk

Paper, proof of Lemma 5.1 (last paragraph):

> Charge each visit to `z` the value `G(y, N[z])`. For fixed `y` its expected total from `x` is
> bounded by `Σ_z G(x,z) G(y,N[z]) ≲ ℓ` [...]. After each increase of twice this bound restart the
> estimate, dropping earlier restrictions. The overshoot is bounded. Each additional increase
> costs probability at most `1/2`. Take a union over `y`.

and §9.2 ("For visits to `D_p` the expected remaining number from any raw prefix is bounded by
`b(D_p)` before internal failure. Markov restarts thus give at most `P` such visits except on mass
`e^{-cL⁴}`").

## What is proved

For a charge `c : V → ℝ` with `0 ≤ c ≤ c_max` such that the expected remaining charge from every
raw prefix is at most `M` (`runSum G d p c ≤ M` for every simple state `p`; in particular whenever
`Σ_z G(x,z) c(z) ≤ M` for every `x`, by the old `runSum_le_green`):

* `restart`: `Pr[Σ_{i ≤ t} c(X_i) > 2e(M + c_max)(u + 2)] ≤ e^{-u}` for every real `u`, from every
  simple start.
* `restart_green`: the same under `∀ x, Σ_z G(x,z) c(z) ≤ M` ("`b(c) ≤ M`").

## Deviation (method only)

The paper's restart/doubling argument is replaced by the equivalent exponential-moment bound
(Khasminskii's lemma): with `θ = 1/(2e(M + c_max))` and `a = 2eθ`, the stopped expectation of
`exp(θ · charge)` from a state with current vertex `x` is at most `e^{θ c(x)}(1 + a·(expected future
charge))`, by induction over the tree of simple paths (`expMoment_le`); Markov's inequality then
gives the tail. The threshold is linear in `u`, exactly as the doubling argument gives.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The charge `Σ_{v ∈ w} c(v)` of a list (with multiplicity). -/
def chg (c : V → ℝ) (w : List V) : ℝ := (w.map c).sum

lemma chg_cons (c : V → ℝ) (x : V) (w : List V) : chg c (x :: w) = c x + chg c w := by
  simp [chg]

lemma chg_append (c : V → ℝ) (u w : List V) : chg c (u ++ w) = chg c u + chg c w := by
  simp [chg]

lemma chg_nonneg {c : V → ℝ} (hc : ∀ z, 0 ≤ c z) (w : List V) : 0 ≤ chg c w := by
  induction w with
  | nil => simp [chg]
  | cons x w ih => rw [chg_cons]; exact add_nonneg (hc x) ih

/-! ### Linear facts -/

lemma runExp_const_mul (q : List V) (a : ℝ) (F : List V → ℝ) :
    runExp G d q (fun l => a * F l) = a * runExp G d q F := by
  unfold runExp
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by ring

lemma runExp_add_const {q : List V} (hq : q ∈ SP G) (a : ℝ) (F : List V → ℝ) :
    runExp G d q (fun l => a + F l) = a + runExp G d q F := by
  have h1 : runExp G d q (fun l => a + F l) =
      runExp G d q (fun _ => a) + runExp G d q F := by
    unfold runExp
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [h1, runExp_const hq]

/-! ### Words of children -/

/-- The word of a child state: `word (x :: p) l = x :: word r l` for `l` extending a child `r`. -/
lemma word_child {x : V} {p r l : List V} (hq : x :: p ∈ SP G) (hr : r ∈ step G (x :: p))
    {t : ℕ} (hl : l ∈ ext G t r) : word (x :: p) l = x :: word r l := by
  obtain ⟨v, p', w, hvp, -, -, rfl⟩ := mem_step.1 hr
  obtain ⟨rfl, rfl⟩ := List.cons.inj hvp
  have hr1 : (w :: x :: p) ∈ HardCore.Walk.ext G 1 (x :: p) := by rw [Visits.ext_one]; exact hr
  have hl' : l ∈ HardCore.Walk.ext G (1 + t) (x :: p) := ext_trans hr1 hl
  have hrSP : (w :: x :: p) ∈ SP G := mem_SP_of_mem_ext hq hr1
  have h1 := (ScoreStopped.stem_of_ext hq hl').2
  have h2 := (ScoreStopped.stem_of_ext hrSP hl).2
  have h3 : (word (x :: p) l).reverse ++ p = ((word (w :: x :: p) l).reverse ++ [x]) ++ p := by
    rw [h1, List.append_assoc]; exact h2.symm
  have h4 := List.append_cancel_right h3
  have h5 := congrArg List.reverse h4
  simpa using h5

lemma word_self (x : V) (p : List V) : word (x :: p) (x :: p) = [x] := by
  simp [word]

/-- `runSum` as the stopped expectation of the charge of the word. -/
lemma runSum_eq_runExp {q : List V} (hq : q ∈ SP G) (c : V → ℝ) :
    runSum G d q c = runExp G d q (fun l => chg c (word q l)) := by
  rw [← ScoreExpectation.runExp_score_eq_runSum hq c]
  refine runExp_congr fun t l _ => ?_
  simp [ScoreExp.score, chg, List.sum_reverse]

/-- One-step recursion of the expected charge. -/
lemma runSum_step (hd : 1 ≤ d) {x : V} {p : List V} (hq : x :: p ∈ SP G) (c : V → ℝ) :
    runSum G d (x :: p) c =
      c x + (slots d (x :: p))⁻¹ * ∑ r ∈ step G (x :: p), runSum G d r c := by
  have hs := slots_pos hd (x :: p)
  rw [runSum_eq_runExp hq, runExp_step hq, word_self, chg_cons]
  have hchild : ∀ r ∈ step G (x :: p), runExp G d r (fun l => chg c (word (x :: p) l)) =
      c x + runSum G d r c := by
    intro r hr
    have hrSP : r ∈ SP G := mem_SP_of_mem_ext hq (by rw [Visits.ext_one]; exact hr)
    rw [runSum_eq_runExp hrSP, ← runExp_add_const hrSP]
    refine runExp_congr fun t l hl => ?_
    rw [word_child hq hr hl, chg_cons]
  rw [sum_congr rfl hchild, sum_add_distrib, sum_const, nsmul_eq_mul]
  simp only [chg, List.map_nil, List.sum_nil, add_zero]
  field_simp
  ring

lemma runSum_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ}
    (hc : ∀ z, 0 ≤ c z) {q : List V} (hq : q ∈ SP G) : 0 ≤ runSum G d q c := by
  rw [runSum_eq_runExp hq]
  exact runExp_nonneg hd hdeg hq fun _ _ _ => chg_nonneg hc _

/-! ### The exponential moment -/

private lemma exp_le_one_add (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : exp x ≤ 1 + exp 1 * x := by
  have h1 := add_one_le_exp (-x)
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have h3 : (1 - x) * exp x ≤ 1 := by nlinarith [exp_pos x]
  have h4 : exp x ≤ exp 1 := exp_le_exp.2 hx1
  nlinarith

/-- The scalar inequality of one step. -/
private lemma scalar_step {θ cm M a c' f : ℝ} (hθ : 0 ≤ θ) (hθcm : θ * cm ≤ 1)
    (ha : a = 2 * exp 1 * θ) (haM : a * M ≤ 1) (hc0 : 0 ≤ c') (hc1 : c' ≤ cm)
    (hf0 : 0 ≤ f) (hf1 : f ≤ M) :
    exp (θ * c') * (1 + a * f) ≤ 1 + a * (c' + f) := by
  have hx1 : θ * c' ≤ 1 := (mul_le_mul_of_nonneg_left hc1 hθ).trans hθcm
  have he := exp_le_one_add (θ * c') (mul_nonneg hθ hc0) hx1
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have haf : a * f ≤ 1 := (mul_le_mul_of_nonneg_left hf1 ha0).trans haM
  have h1 : exp (θ * c') * (1 + a * f) ≤ (1 + exp 1 * (θ * c')) * (1 + a * f) :=
    mul_le_mul_of_nonneg_right he (by positivity)
  have h2 : exp 1 * (θ * c') * (a * f) ≤ exp 1 * (θ * c') :=
    mul_le_of_le_one_right (by positivity) haf
  have h3 : a * c' = 2 * (exp 1 * (θ * c')) := by rw [ha]; ring
  nlinarith

/-- **The exponential moment along the tree** (Khasminskii's lemma). -/
theorem expMoment_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) {cm M θ a : ℝ} (hcm : ∀ z, c z ≤ cm) (hθ : 0 ≤ θ)
    (hθcm : θ * cm ≤ 1) (ha : a = 2 * exp 1 * θ) (haM : a * M ≤ 1)
    (hTot : ∀ p ∈ SP G, runSum G d p c ≤ M) :
    ∀ k : ℕ, ∀ (x : V) (p : List V), x :: p ∈ SP G → Fintype.card V ≤ k + (x :: p).length →
      runExp G d (x :: p) (fun l => exp (θ * chg c (word (x :: p) l))) ≤
        exp (θ * c x) * (1 + a * (runSum G d (x :: p) c - c x)) := by
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  -- the core step, given the bound at every child
  have core : ∀ (x : V) (p : List V), x :: p ∈ SP G →
      (∀ w : V, (w :: x :: p) ∈ step G (x :: p) →
        runExp G d (w :: x :: p) (fun l => exp (θ * chg c (word (w :: x :: p) l))) ≤
          exp (θ * c w) * (1 + a * (runSum G d (w :: x :: p) c - c w))) →
      runExp G d (x :: p) (fun l => exp (θ * chg c (word (x :: p) l))) ≤
        exp (θ * c x) * (1 + a * (runSum G d (x :: p) c - c x)) := by
    intro x p hq hch
    have hs := slots_pos hd (x :: p)
    have hsi : 0 ≤ (slots d (x :: p))⁻¹ := (inv_pos.2 hs).le
    rw [runExp_step hq, word_self, runSum_step hd hq, add_sub_cancel_left]
    have hchild : ∀ r ∈ step G (x :: p),
        runExp G d r (fun l => exp (θ * chg c (word (x :: p) l))) ≤
          exp (θ * c x) * (1 + a * runSum G d r c) := by
      intro r hr
      obtain ⟨v, p', w, hvp, -, -, rfl⟩ := mem_step.1 hr
      obtain ⟨rfl, rfl⟩ := List.cons.inj hvp
      have hrSP : (w :: x :: p) ∈ SP G :=
        mem_SP_of_mem_ext hq (by rw [Visits.ext_one]; exact hr)
      have he : runExp G d (w :: x :: p) (fun l => exp (θ * chg c (word (x :: p) l))) =
          exp (θ * c x) *
            runExp G d (w :: x :: p) (fun l => exp (θ * chg c (word (w :: x :: p) l))) := by
        rw [← runExp_const_mul]
        refine runExp_congr fun t l hl => ?_
        rw [word_child hq hr hl, chg_cons, mul_add, exp_add]
      rw [he]
      refine (mul_le_mul_of_nonneg_left (hch w hr) (exp_pos _).le).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have hT := runSum_step hd hrSP c
      have hfut0 : 0 ≤ runSum G d (w :: x :: p) c - c w := by
        rw [hT, add_sub_cancel_left]
        exact mul_nonneg (inv_pos.2 (slots_pos hd _)).le
          (sum_nonneg fun r' hr' => runSum_nonneg hd hdeg hc0
            (mem_SP_of_mem_ext hrSP (by rw [Visits.ext_one]; exact hr')))
      have hfut1 : runSum G d (w :: x :: p) c - c w ≤ M := by
        linarith [hTot _ hrSP, hc0 w]
      have := scalar_step hθ hθcm ha haM (hc0 w) (hcm w) hfut0 hfut1
      rwa [add_sub_cancel] at this
    calc (1 - ((step G (x :: p)).card : ℝ) / slots d (x :: p)) * exp (θ * chg c [x]) +
          (slots d (x :: p))⁻¹ * ∑ r ∈ step G (x :: p),
            runExp G d r (fun l => exp (θ * chg c (word (x :: p) l)))
        ≤ (1 - ((step G (x :: p)).card : ℝ) / slots d (x :: p)) * exp (θ * c x) +
          (slots d (x :: p))⁻¹ * ∑ r ∈ step G (x :: p),
            exp (θ * c x) * (1 + a * runSum G d r c) := by
          have hcx : chg c [x] = c x := by simp [chg]
          rw [hcx]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum hchild) hsi)
      _ = exp (θ * c x) * (1 + a * ((slots d (x :: p))⁻¹ *
            ∑ r ∈ step G (x :: p), runSum G d r c)) := by
          rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          field_simp
          ring
  intro k
  induction k with
  | zero =>
    intro x p hq hk
    refine core x p hq fun w hw => ?_
    exfalso
    have : ext G 1 (x :: p) = ∅ := ext_eq_empty hq (by simp at hk ⊢; omega)
    rw [Visits.ext_one] at this
    rw [this] at hw
    exact Finset.notMem_empty _ hw
  | succ k ih =>
    intro x p hq hk
    refine core x p hq fun w hw => ?_
    exact ih w (x :: p) (mem_SP_of_mem_ext hq (by rw [Visits.ext_one]; exact hw))
      (by simp at hk ⊢; omega)

/-- **Markov restarts.** If the expected remaining charge from every simple state is at most
`M > 0` and `0 ≤ c ≤ c_max`, then from every simple start
`Pr[Σ_{i ≤ t} c(X_i) > 2e(M + c_max)(u + 2)] ≤ e^{-u}`. -/
theorem restart (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) {cm M : ℝ} (hcm0 : 0 ≤ cm) (hcm : ∀ z, c z ≤ cm) (hM : 0 < M)
    (hTot : ∀ p ∈ SP G, runSum G d p c ≤ M) {q : List V} (hq : q ∈ SP G) (u : ℝ) :
    runProb G d q (fun l => 2 * exp 1 * (M + cm) * (u + 2) < chg c (word q l)) ≤ exp (-u) := by
  obtain ⟨x, p, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
  set K := M + cm with hK
  have hK0 : 0 < K := by linarith
  have he1 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  set θ := (2 * exp 1 * K)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  set a := 2 * exp 1 * θ with ha
  have haK : a = K⁻¹ := by rw [ha, hθ]; field_simp
  have hθcm : θ * cm ≤ 1 := by
    rw [hθ, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have haM : a * M ≤ 1 := by
    rw [haK, inv_mul_le_iff₀ hK0]; linarith
  have hmom := expMoment_le hd hdeg hc0 hcm hθ0.le hθcm ha haM hTot (Fintype.card V) x p hq
    (by omega)
  -- the moment at the start is at most `2e`
  have hstart : exp (θ * c x) * (1 + a * (runSum G d (x :: p) c - c x)) ≤ exp 1 * 2 := by
    have h1 : exp (θ * c x) ≤ exp 1 :=
      exp_le_exp.2 ((mul_le_mul_of_nonneg_left (hcm x) hθ0.le).trans hθcm)
    have h2 : a * (runSum G d (x :: p) c - c x) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith [hTot _ hq, hc0 x]) (by positivity)).trans haM
    have h3 : 0 ≤ a * (runSum G d (x :: p) c - c x) := by
      refine mul_nonneg (by positivity) ?_
      rw [runSum_step hd hq, add_sub_cancel_left]
      exact mul_nonneg (inv_pos.2 (slots_pos hd _)).le
        (sum_nonneg fun r hr => runSum_nonneg hd hdeg hc0
          (mem_SP_of_mem_ext hq (by rw [Visits.ext_one]; exact hr)))
    exact mul_le_mul h1 (by linarith) (by linarith) (exp_pos _).le
  set τ := 2 * exp 1 * K * (u + 2) with hτ
  have hθτ : θ * τ = u + 2 := by rw [hθ, hτ]; field_simp
  calc runProb G d (x :: p) (fun l => τ < chg c (word (x :: p) l))
      ≤ runExp G d (x :: p) (fun l => exp (-(θ * τ)) * exp (θ * chg c (word (x :: p) l))) := by
        refine runProb_le_runExp hd hdeg hq _ (fun _ _ _ => by positivity) fun t l _ hl => ?_
        rw [← exp_add, one_le_exp_iff]
        have := mul_lt_mul_of_pos_left hl hθ0
        linarith
    _ = exp (-(θ * τ)) * runExp G d (x :: p) (fun l => exp (θ * chg c (word (x :: p) l))) :=
        runExp_const_mul _ _ _
    _ ≤ exp (-(θ * τ)) * (exp 1 * 2) :=
        mul_le_mul_of_nonneg_left (hmom.trans hstart) (exp_pos _).le
    _ = exp (-u) * (2 * exp (-1)) := by
        rw [hθτ]
        have h1 : exp (-(u + 2)) = exp (-u) * exp (-1) * exp (-1) := by
          rw [← exp_add, ← exp_add]; ring_nf
        have h2 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
        rw [h1]
        calc exp (-u) * exp (-1) * exp (-1) * (exp 1 * 2)
            = exp (-u) * exp (-1) * 2 * (exp (-1) * exp 1) := by ring
          _ = _ := by rw [h2]; ring
    _ ≤ exp (-u) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        rw [exp_neg]
        rw [mul_inv_le_iff₀ (exp_pos 1)]; linarith
    _ = exp (-u) := mul_one _

/-- **Markov restarts, Green form**: if `Σ_z G(x,z) c(z) ≤ M` for every `x` ("`b(c) ≤ M`"), then
from every simple start `Pr[Σ_{i ≤ t} c(X_i) > 2e(M + c_max)(u + 2)] ≤ e^{-u}`. -/
theorem restart_green (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {c : V → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) {cm M : ℝ} (hcm0 : 0 ≤ cm) (hcm : ∀ z, c z ≤ cm) (hM : 0 < M)
    (hb : ∀ x, ∑ z, green G d x z * c z ≤ M) {q : List V} (hq : q ∈ SP G) (u : ℝ) :
    runProb G d q (fun l => 2 * exp 1 * (M + cm) * (u + 2) < chg c (word q l)) ≤ exp (-u) := by
  refine restart hd hdeg hc0 hcm0 hcm hM (fun p hp => ?_) hq u
  obtain ⟨x, p', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hp)
  exact (ScoreExpectation.runSum_le_green hd hp c hc0).trans (hb x)

end CriticalCounting.Walks.Prop31.Geom
