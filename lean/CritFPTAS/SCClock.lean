import CritFPTAS.SCClockHC
import CritFPTAS.SCClockGrid

/-!
# CLOCK-DISCRETE, part 3: Bernoulli-ε thinning in place of rate-one clocks (exact identities)

Spin-core shared node CLOCK-DISCRETE (`reports/simplify/SPINCORE-SIMPLIFIED.md` §3.3; design log
`reports/SCCLOCK-design.md`). It replaces the continuous rate-one announcement clocks of
`proof/clocks.md` §§2, 4, 6, 10, `proof/levels.md` §4.1 (N10) and `proof/observations.md` §3 by a
discrete-time experiment on a finite probability space, so that no continuous-time calculus
(Dynkin formula, compensators, Gronwall in expectation) is needed.

**The experiment** (`G1-clocks.md` §6): "Fix `ε ∈ (0,1)`. At each step `k → k+1`, each occupied and not
yet announced site (in the observed set `B`) is announced independently with probability `ε`."
Here `σ` is drawn from the hard-core law on `G[S]` at activities `a` (`gibbs`), a record is the list of
newly announced sets, most recent first (`recW`, one factor `stepW` per step), and `recordProb r` is
the probability of the record `r`.

**Targets** (all exact, all on concrete objects; hypotheses only `M.Valid` = `0 ≤ a`, `0 ≤ ε ≤ 1`,
and, where needed, that the announced set is independent in `G[S]`):
* `posterior_eq` (T1, item 1 of `G1-clocks.md` §6): "The posterior given `F_k` is hard-core on
  `H − N[A_k]` at activities `a(1−ε)^k` on `B` (`a` elsewhere). It depends on `F_k` only through the
  announced set `A_k`." Stated as `P(σ = I, record = r) = P(record = r) · π_{A_k,k}(I)`.
* `recordProb_cons`, `sum_recs_succ`, `sum_recordProb` (T2, Markov property and tower rule): the
  record evolves by the explicit kernel `transProb`; `transProb_eq` is its closed form.
* `margLaw_eq` (T3): "`P(A_k = A) = ∏_{v∈A} a_v(1−(1−ε)^k) · Z_{H−N[A]}(a(1−ε)^k)/Z_H(a)`".
* `announce_rate` (T4, item 2): "`P(z announced at k+1 | F_k) = ε p_k(z)`".
* `postE_mix`, `postCov_total` (T5, item 3): "`m_k = E[σ|F_k]` is a martingale, and
  `Cov(σ|F_k) = E[Cov(σ|F_{k+1})|F_k] + Q_k` with `Q_k = Cov(m_{k+1}|F_k)`".
* `postE_pin` (PIN at the posterior level): `E[σ_z f | F_k] = p_k(z) · E_{A_k ∪ {z}, k}[f]`.
* `actK_eq_exp` (GRID link): the posterior activities are `a e^{-t_k}` at `t_k = gridT ε k`.

The quantitative statements (two or more announcements, `Q_k = ε C P^{-1} C + O(ε²)`, the
announcement count) are in `SCClockEst.lean`.

Reuse: `CritFPTAS.indepSets`, `CritFPTAS.IsIndep`, `CritFPTAS.delN` (main line); the weighted layer
`SCClockHC.lean`; Mathlib `Finset.sum_pow_mul_eq_add_pow`, `Finset.prod_add`.
-/

namespace CritFPTAS.SCClock

open Finset

/-- Data of the discrete clock experiment: the graph `G` with the vertex set `S` of `H = G[S]`, the
observed (clocked) sites `B`, the initial activities `a`, and the per-step announcement
probability `ε`. -/
structure ClockData (V : Type*) where
  G : SimpleGraph V
  decAdj : DecidableRel G.Adj
  S : Finset V
  B : Finset V
  a : V → ℝ
  ε : ℝ

attribute [instance] ClockData.decAdj

/-- The announced set of a record (a list of newly announced sets, most recent first). -/
def annSet {V : Type*} [DecidableEq V] : List (Finset V) → Finset V
  | [] => ∅
  | N :: r => annSet r ∪ N

namespace ClockData

variable {V : Type*} [DecidableEq V] (M : ClockData V)

/-- The elementary hypotheses: nonnegative activities and `0 ≤ ε ≤ 1`. -/
structure Valid : Prop where
  a_nonneg : ∀ v, 0 ≤ M.a v
  eps_nonneg : 0 ≤ M.ε
  eps_le_one : M.ε ≤ 1

/-- Activities after `k` steps: `a(1-ε)^k` on `B`, `a` elsewhere. -/
noncomputable def actK (k : ℕ) (v : V) : ℝ := if v ∈ M.B then M.a v * (1 - M.ε) ^ k else M.a v

/-- The available set `S - N[A]`. -/
def avail (A : Finset V) : Finset V := M.S.filter (fun u => u ∉ A ∧ ∀ v ∈ A, ¬ M.G.Adj v u)

/-- One thinning step: given the occupied set `I` and the announced set `A`, the probability that
the newly announced set is `N` (each site of `(I ∩ B) \ A` independently with probability `ε`). -/
noncomputable def stepW (I A N : Finset V) : ℝ :=
  if N ⊆ (I ∩ M.B) \ A then M.ε ^ N.card * (1 - M.ε) ^ (((I ∩ M.B) \ A) \ N).card else 0

/-- Conditional probability of the record `r` given `σ = I`. -/
noncomputable def recW (I : Finset V) : List (Finset V) → ℝ
  | [] => 1
  | N :: r => recW I r * M.stepW I (annSet r) N

/-- All records of length `k` with entries in `B` (the support of the record law). -/
def recs : ℕ → Finset (List (Finset V))
  | 0 => {[]}
  | k + 1 => (M.B.powerset ×ˢ recs k).image (fun p => p.1 :: p.2)

/-- The hard-core (Gibbs) law of `σ` on `G[S]` at activities `a`. -/
noncomputable def gibbs (I : Finset V) : ℝ :=
  if I ∈ indepSets M.G M.S then (∏ v ∈ I, M.a v) / Zw M.G M.a M.S else 0

/-- Probability of the record `r`. -/
noncomputable def recordProb (r : List (Finset V)) : ℝ :=
  ∑ I ∈ indepSets M.G M.S, M.gibbs I * M.recW I r

/-- The posterior law `π_{A,k}`: `A` occupied, `I \ A` hard-core on `S - N[A]` at activities
`actK k`. -/
noncomputable def postLaw (A : Finset V) (k : ℕ) (I : Finset V) : ℝ :=
  if A ⊆ I ∧ I ∈ indepSets M.G M.S then
    (∏ v ∈ I \ A, M.actK k v) / Zw M.G (M.actK k) (M.avail A) else 0

/-- Posterior expectation. -/
noncomputable def postE (A : Finset V) (k : ℕ) (f : Finset V → ℝ) : ℝ :=
  ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * f I

/-- Posterior occupancy `p_k(x)` (= the posterior mean `m_k(x)`). -/
noncomputable def postMean (A : Finset V) (k : ℕ) (x : V) : ℝ := M.postE A k (occ x)

/-- Posterior covariance `C_k(x,y)`. -/
noncomputable def postCov (A : Finset V) (k : ℕ) (x y : V) : ℝ :=
  M.postE A k (fun I => occ x I * occ y I) - M.postMean A k x * M.postMean A k y

/-- The one-step kernel: the probability that the next newly announced set is `N`, given that the
posterior is `π_{A,k}`. -/
noncomputable def transProb (A : Finset V) (k : ℕ) (N : Finset V) : ℝ :=
  ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * M.stepW I A N

/-- `Π_k = ∑_{z ∈ B \ A} p_k(z)`, the total announcement rate divided by `ε`. -/
noncomputable def unannOcc (A : Finset V) (k : ℕ) : ℝ := ∑ z ∈ M.B \ A, M.postMean A k z

/-- `Q_k(x,y) = Cov(m_{k+1}(x), m_{k+1}(y) | F_k)`. -/
noncomputable def quadVar (A : Finset V) (k : ℕ) (x y : V) : ℝ :=
  ∑ N ∈ M.B.powerset, M.transProb A k N *
    ((M.postMean (A ∪ N) (k + 1) x - M.postMean A k x) *
      (M.postMean (A ∪ N) (k + 1) y - M.postMean A k y))

/-- The law of the announced set after `k` steps (`G1-clocks.md` §6 item 1). -/
noncomputable def margLaw (A : Finset V) (k : ℕ) : ℝ :=
  if A ⊆ M.B ∧ A ∈ indepSets M.G M.S then
    (∏ v ∈ A, M.a v * (1 - (1 - M.ε) ^ k)) * Zw M.G (M.actK k) (M.avail A) / Zw M.G M.a M.S
  else 0

/-! ### Elementary facts (proved) -/

variable {M}

theorem actK_zero : M.actK 0 = M.a := by
  funext v; unfold actK; split_ifs <;> simp

theorem actK_succ (k : ℕ) : M.actK (k + 1) = disc (M.actK k) M.B M.ε := by
  funext v
  by_cases h : v ∈ M.B <;> simp only [actK, disc, h, if_true, if_false, pow_succ] <;> ring

theorem actK_nonneg (hM : M.Valid) (k : ℕ) (v : V) : 0 ≤ M.actK k v := by
  unfold actK
  have h1 : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
  split_ifs
  · exact mul_nonneg (hM.a_nonneg v) (pow_nonneg h1 k)
  · exact hM.a_nonneg v

/-- **GRID link.** At step `k` the posterior activities are `a e^{-t_k}` on `B`, `t_k = gridT ε k`. -/
theorem actK_eq_exp (hε1 : M.ε < 1) (k : ℕ) (v : V) :
    M.actK k v = if v ∈ M.B then M.a v * Real.exp (-(gridT M.ε k)) else M.a v := by
  unfold actK; rw [one_sub_pow_eq_exp_gridT hε1]

theorem mem_avail {A : Finset V} {u : V} :
    u ∈ M.avail A ↔ u ∈ M.S ∧ u ∉ A ∧ ∀ v ∈ A, ¬ M.G.Adj v u := by
  unfold avail; simp

theorem avail_empty : M.avail ∅ = M.S := by
  ext u; simp [mem_avail]

theorem avail_insert (A : Finset V) (z : V) : M.avail (insert z A) = delN M.G (M.avail A) z := by
  ext u
  simp only [mem_avail, delN, mem_filter, mem_erase, mem_insert, forall_eq_or_imp, not_or]
  tauto

theorem length_of_mem_recs {k : ℕ} {r : List (Finset V)} (h : r ∈ M.recs k) : r.length = k := by
  induction k generalizing r with
  | zero => simp [recs] at h; simp [h]
  | succ k ih =>
    simp only [recs, mem_image, mem_product] at h
    obtain ⟨⟨N, r'⟩, ⟨_, hr'⟩, rfl⟩ := h
    simp [ih hr']

/-! ### Stated nodes and targets -/

/-! ### Helpers (proved after the freeze) -/

omit [DecidableEq V] in
theorem isIndep_mono {I J : Finset V} (h : J ⊆ I) (hI : IsIndep M.G I) : IsIndep M.G J :=
  fun x hx y hy => hI x (h hx) y (h hy)

theorem sdiff_mem_indep_avail {A I : Finset V} (hAI : A ⊆ I) (hI : I ∈ indepSets M.G M.S) :
    I \ A ∈ indepSets M.G (M.avail A) := by
  rw [mem_indepSets] at hI ⊢
  refine ⟨fun u hu => ?_, isIndep_mono sdiff_subset hI.2⟩
  rw [mem_sdiff] at hu
  rw [mem_avail]
  exact ⟨hI.1 hu.1, hu.2, fun v hv => hI.2 v (hAI hv) u hu.1⟩

theorem union_mem_indep {A J : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hJ : J ∈ indepSets M.G (M.avail A)) : A ∪ J ∈ indepSets M.G M.S := by
  rw [mem_indepSets] at hA hJ ⊢
  have hJ' : ∀ u ∈ J, u ∈ M.S ∧ u ∉ A ∧ ∀ v ∈ A, ¬ M.G.Adj v u :=
    fun u hu => mem_avail.mp (hJ.1 hu)
  refine ⟨union_subset hA.1 (fun u hu => (hJ' u hu).1), ?_⟩
  intro x hx y hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hA.2 x hx y hy
  · exact (hJ' y hy).2.2 x hx
  · exact fun h => (hJ' x hx).2.2 y hy h.symm
  · exact hJ.2 x hx y hy

theorem disjoint_of_mem_avail {A J : Finset V} (hJ : J ∈ indepSets M.G (M.avail A)) :
    Disjoint J A := by
  rw [disjoint_left]
  intro u huJ huA
  exact (mem_avail.mp ((mem_indepSets.mp hJ).1 huJ)).2.1 huA

/-- Product-Bernoulli total mass. -/
theorem bern_sum (C : Finset V) (ε : ℝ) :
    ∑ N ∈ C.powerset, ε ^ N.card * (1 - ε) ^ (C \ N).card = 1 := by
  rw [show (∑ N ∈ C.powerset, ε ^ N.card * (1 - ε) ^ (C \ N).card) =
      ∑ N ∈ C.powerset, ε ^ N.card * (1 - ε) ^ (C.card - N.card) from
    sum_congr rfl fun N hN => by rw [card_sdiff_of_subset (mem_powerset.mp hN)]]
  rw [sum_pow_mul_eq_add_pow]
  simp

/-- Product-Bernoulli one-site marginal. -/
theorem bern_sum_mem (C : Finset V) (ε : ℝ) {z : V} (hz : z ∈ C) :
    ∑ N ∈ C.powerset, (if z ∈ N then ε ^ N.card * (1 - ε) ^ (C \ N).card else 0) = ε := by
  set C' := C.erase z with hC'
  have hzC' : z ∉ C' := notMem_erase z C
  have hC : C = insert z C' := (insert_erase hz).symm
  rw [hC, sum_powerset_insert hzC']
  have h1 : ∑ t ∈ C'.powerset, (if z ∈ t then ε ^ t.card * (1 - ε) ^ (insert z C' \ t).card
      else 0) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have : z ∉ t := fun h => hzC' (mem_powerset.mp ht h)
    simp [this]
  rw [h1, zero_add]
  have h2 : ∀ t ∈ C'.powerset, (if z ∈ insert z t then
      ε ^ (insert z t).card * (1 - ε) ^ (insert z C' \ insert z t).card else 0) =
      ε * (ε ^ t.card * (1 - ε) ^ (C' \ t).card) := by
    intro t ht
    have hzt : z ∉ t := fun h => hzC' (mem_powerset.mp ht h)
    rw [if_pos (mem_insert_self z t), card_insert_of_notMem hzt, insert_sdiff_insert,
      sdiff_insert_of_notMem hzC']
    ring
  rw [sum_congr rfl h2, ← mul_sum, bern_sum, mul_one]

/-- Restricting the record kernel sum to subsets of the candidate set. -/
theorem sum_powerset_stepW (I A : Finset V) (g : Finset V → ℝ → ℝ) (hg : ∀ N, g N 0 = 0) :
    ∑ N ∈ M.B.powerset, g N (M.stepW I A N) =
      ∑ N ∈ ((I ∩ M.B) \ A).powerset,
        g N (M.ε ^ N.card * (1 - M.ε) ^ (((I ∩ M.B) \ A) \ N).card) := by
  have hCB : (I ∩ M.B) \ A ⊆ M.B := fun u hu => (mem_inter.mp (mem_sdiff.mp hu).1).2
  rw [← sum_subset (powerset_mono.mpr hCB)]
  · refine sum_congr rfl fun N hN => ?_
    unfold stepW; rw [if_pos (mem_powerset.mp hN)]
  · intro N _ hN
    unfold stepW; rw [if_neg (fun h => hN (mem_powerset.mpr h)), hg]

/-- **POST-HC** (bridge to the weighted layer). For an independent announced set `A ⊆ S`, the
posterior expectation is a hard-core expectation on `S - N[A]` at activities `actK k`.

Source: `clocks.md` §2, "remove the announcing vertices and their neighbors, assigning the
corresponding fixed spins. On the available graph the activities are multiplied by `e^{-t}`." -/
theorem postE_eq_hcE (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (f : Finset V → ℝ) :
    M.postE A k f = hcE M.G (M.actK k) (M.avail A) (fun J => f (A ∪ J)) := by
  unfold postE hcE
  rw [sum_div]
  have hL : ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * f I =
      ∑ I ∈ (indepSets M.G M.S).filter (fun I => A ⊆ I),
        (∏ v ∈ I \ A, M.actK k v) * f I / Zw M.G (M.actK k) (M.avail A) := by
    rw [sum_filter]
    refine sum_congr rfl fun I hI => ?_
    unfold postLaw
    by_cases hAI : A ⊆ I
    · rw [if_pos ⟨hAI, hI⟩, if_pos hAI]; ring
    · rw [if_neg (fun h => hAI h.1), if_neg hAI, zero_mul]
  rw [hL]
  refine sum_bij' (fun I _ => I \ A) (fun J _ => A ∪ J) ?_ ?_ ?_ ?_ ?_
  · intro I hI; rw [mem_filter] at hI; exact sdiff_mem_indep_avail hI.2 hI.1
  · intro J hJ; rw [mem_filter]; exact ⟨union_mem_indep hA hJ, subset_union_left⟩
  · intro I hI; rw [mem_filter] at hI; exact union_sdiff_of_subset hI.2
  · intro J hJ; rw [union_sdiff_left]; exact sdiff_eq_self_of_disjoint (disjoint_of_mem_avail hJ)
  · intro I hI; rw [mem_filter] at hI; dsimp only; rw [union_sdiff_of_subset hI.2]

/-- Helper: a posterior with an independent announced set is a probability law. -/
theorem sum_postLaw (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    ∑ I ∈ indepSets M.G M.S, M.postLaw A k I = 1 := by
  have h := postE_eq_hcE hM hA k (fun _ => 1)
  simp only [postE, mul_one] at h
  rw [h, hcE_const (actK_nonneg hM k)]

/-- **BERN** (total mass of one thinning step). -/
theorem sum_stepW (hM : M.Valid) (I A : Finset V) :
    ∑ N ∈ M.B.powerset, M.stepW I A N = 1 := by
  have := sum_powerset_stepW (M := M) I A (fun _ x => x) (fun _ => rfl)
  rw [this, bern_sum]

/-- **BERN-z** (one site of one thinning step): a site is announced with probability `ε` if it is a
candidate, never otherwise. -/
theorem sum_stepW_mem (hM : M.Valid) (I A : Finset V) {z : V} (hz : z ∈ M.B) :
    ∑ N ∈ M.B.powerset, (if z ∈ N then M.stepW I A N else 0) =
      if z ∈ I ∧ z ∉ A then M.ε else 0 := by
  have := sum_powerset_stepW (M := M) I A (fun N x => if z ∈ N then x else 0)
    (fun N => by simp)
  rw [this]
  by_cases hzI : z ∈ I ∧ z ∉ A
  · rw [if_pos hzI]
    exact bern_sum_mem _ _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzI.1, hz⟩, hzI.2⟩)
  · rw [if_neg hzI]
    refine sum_eq_zero fun N hN => ?_
    have : z ∉ N := by
      intro h
      have h' := mem_sdiff.mp (mem_powerset.mp hN h)
      exact hzI ⟨(mem_inter.mp h'.1).1, h'.2⟩
    rw [if_neg this]

/-- Helper: the closed form of the one-step kernel. -/
noncomputable def transCl (A : Finset V) (k : ℕ) (N : Finset V) : ℝ :=
  if N ⊆ M.B ∩ M.avail A ∧ IsIndep M.G N then
    M.ε ^ N.card * (∏ v ∈ N, M.actK k v) * Zw M.G (M.actK (k + 1)) (M.avail (A ∪ N)) /
      Zw M.G (M.actK k) (M.avail A)
  else 0

/-- Helper: the one-step Bayes identity with the closed-form kernel. -/
theorem stepW_closed (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (I N : Finset V) :
    M.postLaw A k I * M.stepW I A N = M.transCl A k N * M.postLaw (A ∪ N) (k + 1) I := by
  unfold postLaw
  by_cases hI : A ⊆ I ∧ I ∈ indepSets M.G M.S
  swap
  · rw [if_neg hI, zero_mul]
    have : ¬ (A ∪ N ⊆ I ∧ I ∈ indepSets M.G M.S) :=
      fun h => hI ⟨subset_union_left.trans h.1, h.2⟩
    rw [if_neg this, mul_zero]
  rw [if_pos hI]
  obtain ⟨hAI, hIS⟩ := hI
  unfold stepW
  by_cases hN : N ⊆ (I ∩ M.B) \ A
  swap
  · rw [if_neg hN, mul_zero]
    by_cases hAN : A ∪ N ⊆ I
    · have : ¬ (N ⊆ M.B ∩ M.avail A ∧ IsIndep M.G N) := by
        rintro ⟨hNB, _⟩
        apply hN
        intro u hu
        have huB := (mem_inter.mp (hNB hu)).1
        have huA := (mem_avail.mp (mem_inter.mp (hNB hu)).2).2.1
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hAN (mem_union_right _ hu), huB⟩, huA⟩
      unfold transCl; rw [if_neg this, zero_mul]
    · rw [if_neg (fun h => hAN h.1), mul_zero]
  rw [if_pos hN]
  have hNI : N ⊆ I := fun u hu => (mem_inter.mp (mem_sdiff.mp (hN hu)).1).1
  have hIA := sdiff_mem_indep_avail hAI hIS
  have hNav : N ⊆ M.B ∩ M.avail A := by
    intro u hu
    have h1 := mem_sdiff.mp (hN hu)
    exact mem_inter.mpr ⟨(mem_inter.mp h1.1).2,
      (mem_indepSets.mp hIA).1 (mem_sdiff.mpr ⟨hNI hu, h1.2⟩)⟩
  have hNi : IsIndep M.G N := isIndep_mono hNI (mem_indepSets.mp hIS).2
  have hAN : A ∪ N ⊆ I := union_subset hAI hNI
  unfold transCl
  rw [if_pos ⟨hNav, hNi⟩, if_pos ⟨hAN, hIS⟩]
  have hZ := (Zw_pos (G := M.G) (actK_nonneg hM k) (M.avail A)).ne'
  have hZ' := (Zw_pos (G := M.G) (actK_nonneg hM (k + 1)) (M.avail (A ∪ N))).ne'
  have hNsub : N ⊆ I \ A := fun u hu => mem_sdiff.mpr ⟨hNI hu, (mem_sdiff.mp (hN hu)).2⟩
  have hrest : (I \ A) \ N = I \ (A ∪ N) := by rw [sdiff_sdiff_left]; rfl
  have hcard : ((I ∩ M.B) \ A) \ N = (I \ (A ∪ N)) ∩ M.B := by
    ext u; simp only [mem_sdiff, mem_inter, mem_union]; tauto
  have hprod : (∏ v ∈ I \ A, M.actK k v) * (1 - M.ε) ^ (((I ∩ M.B) \ A) \ N).card =
      (∏ v ∈ N, M.actK k v) * ∏ v ∈ I \ (A ∪ N), M.actK (k + 1) v := by
    rw [← prod_sdiff hNsub, hrest, actK_succ, prod_disc, hcard]
    ring
  calc (∏ v ∈ I \ A, M.actK k v) / Zw M.G (M.actK k) (M.avail A) *
        (M.ε ^ N.card * (1 - M.ε) ^ (((I ∩ M.B) \ A) \ N).card)
      = M.ε ^ N.card * ((∏ v ∈ I \ A, M.actK k v) * (1 - M.ε) ^ (((I ∩ M.B) \ A) \ N).card) /
          Zw M.G (M.actK k) (M.avail A) := by ring
    _ = M.ε ^ N.card * ((∏ v ∈ N, M.actK k v) * ∏ v ∈ I \ (A ∪ N), M.actK (k + 1) v) /
          Zw M.G (M.actK k) (M.avail A) := by rw [hprod]
    _ = _ := by field_simp

/-- Helper: the kernel equals its closed form. -/
theorem transProb_eq_transCl (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (N : Finset V) : M.transProb A k N = M.transCl A k N := by
  unfold transProb
  rw [sum_congr rfl fun I _ => stepW_closed hM hA k I N, ← mul_sum]
  by_cases hN : N ⊆ M.B ∩ M.avail A ∧ IsIndep M.G N
  · have hNm : N ∈ indepSets M.G (M.avail A) :=
      mem_indepSets.mpr ⟨fun u hu => (mem_inter.mp (hN.1 hu)).2, hN.2⟩
    rw [sum_postLaw hM (union_mem_indep hA hNm), mul_one]
  · unfold transCl; rw [if_neg hN, zero_mul]

/-- **TRANS-CLOSED** (closed form of the one-step kernel). For an independent `A ⊆ S`,
`P(N_{k+1} = N | F_k) = ε^{|N|} ∏_{v∈N} a_k(v) · Z_{S-N[A∪N]}(a_{k+1}) / Z_{S-N[A]}(a_k)` for
independent `N ⊆ B ∩ (S - N[A])`, and `0` otherwise. -/
theorem transProb_eq (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (N : Finset V) :
    M.transProb A k N =
      if N ⊆ M.B ∩ M.avail A ∧ IsIndep M.G N then
        M.ε ^ N.card * (∏ v ∈ N, M.actK k v) * Zw M.G (M.actK (k + 1)) (M.avail (A ∪ N)) /
          Zw M.G (M.actK k) (M.avail A)
      else 0 := by
  rw [transProb_eq_transCl hM hA]; rfl

/-- **POST-STEP** (one-step Bayes rule). For an independent `A ⊆ S`:
`π_{A,k}(I) · P(N | I, A) = P(N | F_k) · π_{A ∪ N, k+1}(I)`.

Source: `G1-clocks.md` §6 item 1 (the posterior after one more step is again of the same form). -/
theorem postLaw_step (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (I N : Finset V) :
    M.postLaw A k I * M.stepW I A N = M.transProb A k N * M.postLaw (A ∪ N) (k + 1) I := by
  rw [transProb_eq_transCl hM hA]; exact stepW_closed hM hA k I N

theorem sum_gibbs (hM : M.Valid) : ∑ I ∈ indepSets M.G M.S, M.gibbs I = 1 := by
  have hZ := (Zw_pos (G := M.G) hM.a_nonneg M.S).ne'
  unfold gibbs
  rw [sum_congr rfl fun I hI => if_pos hI, ← sum_div]
  exact div_self hZ

theorem recW_ne_zero {I : Finset V} :
    ∀ {r : List (Finset V)}, M.recW I r ≠ 0 → annSet r ⊆ I ∩ M.B
  | [], _ => by simp [annSet]
  | N :: r, h => by
    simp only [recW] at h
    have ih := recW_ne_zero (left_ne_zero_of_mul h)
    have h2 := right_ne_zero_of_mul h
    unfold stepW at h2
    split_ifs at h2 with hN
    · exact union_subset ih (hN.trans sdiff_subset)
    · exact absurd rfl h2

theorem annSet_valid_aux {r : List (Finset V)} (h : M.recordProb r ≠ 0) :
    annSet r ∈ indepSets M.G M.S ∧ annSet r ⊆ M.B := by
  obtain ⟨I, hI, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hr := recW_ne_zero (right_ne_zero_of_mul hne)
  rw [mem_indepSets] at hI ⊢
  exact ⟨⟨fun u hu => hI.1 (mem_inter.mp (hr hu)).1,
    isIndep_mono (fun u hu => (mem_inter.mp (hr hu)).1) hI.2⟩, fun u hu => (mem_inter.mp (hr hu)).2⟩

/-- **T1 (POST): the posterior.** For every record `r` (of length `k = r.length`) and every
configuration `I`: `P(σ = I, record = r) = P(record = r) · π_{A_k, k}(I)` with `A_k = annSet r`.

Source: `G1-clocks.md` §6 item 1, "The posterior given `F_k` is hard-core on `H − N[A_k]` at
activities `a(1−ε)^k` on `B` (`a` elsewhere). It depends on `F_k` only through the announced set
`A_k`."; `clocks.md` §2, "Given the observed record through `t`, remove the announcing vertices and
their neighbors … On the available graph the activities are multiplied by `e^{-t}`. This is
immediate from the likelihood of no ring." -/
theorem posterior_eq (hM : M.Valid) (r : List (Finset V)) (I : Finset V) :
    M.gibbs I * M.recW I r = M.recordProb r * M.postLaw (annSet r) r.length I := by
  induction r generalizing I with
  | nil =>
    have h1 : M.recordProb [] = 1 := by
      unfold recordProb; simp only [recW, mul_one]; exact sum_gibbs hM
    simp only [recW, mul_one, h1, one_mul, List.length_nil, annSet]
    unfold gibbs postLaw
    rw [actK_zero, avail_empty, sdiff_empty]
    simp [empty_subset]
  | cons N r ih =>
    have hrec : M.recordProb (N :: r) = M.recordProb r * M.transProb (annSet r) r.length N := by
      have : M.recordProb (N :: r) = ∑ I ∈ indepSets M.G M.S,
          M.gibbs I * (M.recW I r * M.stepW I (annSet r) N) := rfl
      rw [this, transProb, mul_sum]
      refine sum_congr rfl fun I _ => ?_
      rw [← mul_assoc, ih I, mul_assoc]
    show M.gibbs I * (M.recW I r * M.stepW I (annSet r) N) =
      M.recordProb (N :: r) * M.postLaw (annSet r ∪ N) (r.length + 1) I
    rw [← mul_assoc, ih I, hrec]
    by_cases h0 : M.recordProb r = 0
    · simp [h0]
    · obtain ⟨hA, _⟩ := annSet_valid_aux h0
      rw [mul_assoc, postLaw_step hM hA]
      ring

/-- **T2 (Markov property).** `P(record = N :: r) = P(record = r) · P(N_{k+1} = N | F_k)`. -/
theorem recordProb_cons (hM : M.Valid) (N : Finset V) (r : List (Finset V)) :
    M.recordProb (N :: r) = M.recordProb r * M.transProb (annSet r) r.length N := by
  have : M.recordProb (N :: r) = ∑ I ∈ indepSets M.G M.S,
      M.gibbs I * M.recW I r * M.stepW I (annSet r) N := by
    unfold recordProb; refine sum_congr rfl fun I _ => ?_; simp only [recW]; ring
  rw [this, transProb, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [posterior_eq hM r I]; ring

/-- **TOWER.** `E[F(record_{k+1})] = E[ ∑_N P(N | F_k) F(N :: record_k) ]`. -/
theorem sum_recs_succ (hM : M.Valid) (k : ℕ) (F : List (Finset V) → ℝ) :
    ∑ r ∈ M.recs (k + 1), M.recordProb r * F r =
      ∑ r ∈ M.recs k, M.recordProb r *
        ∑ N ∈ M.B.powerset, M.transProb (annSet r) k N * F (N :: r) := by
  simp only [recs]
  rw [sum_image]
  · rw [sum_product_right]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum]
    refine sum_congr rfl fun N _ => ?_
    rw [recordProb_cons hM, length_of_mem_recs hr]
    ring
  · intro p _ q _ h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2

/-- Helper: the kernel is a probability law (for an independent announced set). -/
theorem sum_transProb_aux (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    ∑ N ∈ M.B.powerset, M.transProb A k N = 1 := by
  unfold transProb
  rw [sum_comm]
  rw [sum_congr rfl fun I _ => by rw [← mul_sum, sum_stepW hM, mul_one]]
  exact sum_postLaw hM hA k

/-- **TOTAL.** The record law is a probability law on `recs k`. -/
theorem sum_recordProb (hM : M.Valid) (k : ℕ) : ∑ r ∈ M.recs k, M.recordProb r = 1 := by
  induction k with
  | zero =>
    simp only [recs, sum_singleton]
    unfold recordProb; simp only [recW, mul_one]; exact sum_gibbs hM
  | succ k ih =>
    have h := sum_recs_succ hM k (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← ih]
    refine sum_congr rfl fun r _ => ?_
    by_cases h0 : M.recordProb r = 0
    · simp [h0]
    · rw [sum_transProb_aux hM (annSet_valid_aux h0).1 k, mul_one]

/-- **VALID.** A record of positive probability has an independent announced set inside `B ∩ S`. -/
theorem annSet_valid (hM : M.Valid) {r : List (Finset V)} (h : M.recordProb r ≠ 0) :
    annSet r ∈ indepSets M.G M.S ∧ annSet r ⊆ M.B := by
  exact annSet_valid_aux h

/-- Helper (MARG, per configuration): for every test function `Φ` of the announced set,
`∑_{r ∈ recs k} P(r | σ = I) Φ(A_k(r)) = ∑_{A ⊆ I ∩ B} (1-q^k)^{|A|} q^{k|(I∩B)∖A|} Φ(A)`,
`q = 1 - ε`: each candidate is announced by step `k` independently with probability `1 - q^k`. -/
theorem sum_recs_recW_mul (I : Finset V) :
    ∀ (k : ℕ) (Φ : Finset V → ℝ), ∑ r ∈ M.recs k, M.recW I r * Φ (annSet r) =
      ∑ A ∈ (I ∩ M.B).powerset,
        (1 - (1 - M.ε) ^ k) ^ A.card * ((1 - M.ε) ^ k) ^ ((I ∩ M.B) \ A).card * Φ A
  | 0, Φ => by
    simp only [recs, sum_singleton, recW, annSet, one_mul, pow_zero, sub_self, one_pow, mul_one]
    rw [sum_eq_single (∅ : Finset V)]
    · simp
    · intro A _ hA
      rw [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hA)), zero_mul]
    · intro h; exact absurd (empty_mem_powerset _) h
  | k + 1, Φ => by
    set q := 1 - M.ε with hq
    set C := I ∩ M.B with hC
    -- one step: sum over the last newly announced set
    have hstep : ∑ r ∈ M.recs (k + 1), M.recW I r * Φ (annSet r) =
        ∑ r ∈ M.recs k, M.recW I r *
          (∑ N ∈ M.B.powerset, M.stepW I (annSet r) N * Φ (annSet r ∪ N)) := by
      simp only [recs]
      rw [sum_image]
      · rw [sum_product_right]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun N _ => ?_
        simp only [recW, annSet]
        ring
      · intro p _ q' _ h
        simp only [List.cons.injEq] at h
        exact Prod.ext h.1 h.2
    have hIH := sum_recs_recW_mul I k
      (fun A' => ∑ N ∈ M.B.powerset, M.stepW I A' N * Φ (A' ∪ N))
    beta_reduce at hIH
    rw [hstep, hIH]
    -- expand the inner step sum over subsets of the remaining candidates
    have hinner : ∀ A' ∈ C.powerset,
        ∑ N ∈ M.B.powerset, M.stepW I A' N * Φ (A' ∪ N) =
          ∑ A ∈ C.powerset.filter (fun A => A' ⊆ A),
            M.ε ^ (A \ A').card * q ^ (C \ A).card * Φ A := by
      intro A' hA'
      have hA'C := mem_powerset.mp hA'
      rw [sum_powerset_stepW (M := M) I A' (fun N x => x * Φ (A' ∪ N)) (fun N => by simp)]
      refine sum_bij' (fun N _ => A' ∪ N) (fun A _ => A \ A') ?_ ?_ ?_ ?_ ?_
      · intro N hN
        have hN' := mem_powerset.mp hN
        rw [mem_filter, mem_powerset]
        exact ⟨union_subset hA'C (hN'.trans sdiff_subset), subset_union_left⟩
      · intro A hA
        rw [mem_filter, mem_powerset] at hA
        exact mem_powerset.mpr (sdiff_subset_sdiff hA.1 (le_refl _))
      · intro N hN
        have hN' := mem_powerset.mp hN
        have hdisj : Disjoint N A' := by
          rw [disjoint_left]; intro u hu hu'; exact (mem_sdiff.mp (hN' hu)).2 hu'
        rw [union_sdiff_left, sdiff_eq_self_of_disjoint hdisj]
      · intro A hA
        rw [mem_filter] at hA
        exact union_sdiff_of_subset hA.2
      · intro N hN
        have hN' := mem_powerset.mp hN
        have hdisj : Disjoint N A' := by
          rw [disjoint_left]; intro u hu hu'; exact (mem_sdiff.mp (hN' hu)).2 hu'
        rw [union_sdiff_left, sdiff_eq_self_of_disjoint hdisj]
        have : (C \ A') \ N = C \ (A' ∪ N) := by rw [sdiff_sdiff_left]; rfl
        rw [this]
    rw [sum_congr rfl fun A' hA' => by rw [hinner A' hA']]
    simp_rw [mul_sum]
    rw [sum_comm' (t' := C.powerset) (s' := fun A => A.powerset)]
    swap
    · intro A' A
      simp only [mem_powerset, mem_filter]
      constructor
      · rintro ⟨_, hA, hA'A⟩; exact ⟨hA'A, hA⟩
      · rintro ⟨hA'A, hA⟩; exact ⟨hA'A.trans hA, hA, hA'A⟩
    refine sum_congr rfl fun A hA => ?_
    have hAC := mem_powerset.mp hA
    -- `|C \ A'| = |C \ A| + |A \ A'|`
    have hcard : ∀ A' ∈ A.powerset, (C \ A').card = (C \ A).card + (A \ A').card := by
      intro A' hA'
      have hA'A := mem_powerset.mp hA'
      rw [card_sdiff_of_subset (hA'A.trans hAC), card_sdiff_of_subset hAC,
        card_sdiff_of_subset hA'A]
      have h1 := card_le_card hA'A
      have h2 := card_le_card hAC
      omega
    have hterm : ∀ A' ∈ A.powerset,
        (1 - q ^ k) ^ A'.card * (q ^ k) ^ (C \ A').card *
            (M.ε ^ (A \ A').card * q ^ (C \ A).card * Φ A) =
          (q ^ (k + 1)) ^ (C \ A).card * Φ A *
            ((1 - q ^ k) ^ A'.card * (q ^ k * M.ε) ^ (A.card - A'.card)) := by
      intro A' hA'
      rw [hcard A' hA', ← card_sdiff_of_subset (mem_powerset.mp hA'), pow_add, mul_pow,
        pow_succ, mul_pow]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_pow_mul_eq_add_pow]
    have e : 1 - q ^ k + q ^ k * M.ε = 1 - q ^ (k + 1) := by rw [hq]; ring
    rw [e]
    ring

/-- **T3 (MARG): the law of the announced set.**

Source: `G1-clocks.md` §6 item 1, "`P(A_k = A) = ∏_{v∈A} a_v(1−(1−ε)^k) · Z_{H−N[A]}(a(1−ε)^k)/Z_H(a)`". -/
theorem margLaw_eq (hM : M.Valid) (k : ℕ) (A : Finset V) :
    ∑ r ∈ (M.recs k).filter (fun r => annSet r = A), M.recordProb r = M.margLaw A k := by
  set q := 1 - M.ε with hq
  -- reduce to the per-configuration identity
  have h1 : ∑ r ∈ (M.recs k).filter (fun r => annSet r = A), M.recordProb r =
      ∑ I ∈ indepSets M.G M.S, M.gibbs I *
        (if A ⊆ I ∩ M.B then (1 - q ^ k) ^ A.card * (q ^ k) ^ ((I ∩ M.B) \ A).card else 0) := by
    rw [sum_filter]
    have : ∀ r ∈ M.recs k, (if annSet r = A then M.recordProb r else 0) =
        ∑ I ∈ indepSets M.G M.S, M.gibbs I *
          (M.recW I r * (if annSet r = A then (1 : ℝ) else 0)) := by
      intro r _; unfold recordProb; split_ifs <;> simp
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun I _ => ?_
    rw [← mul_sum]
    have h2 := sum_recs_recW_mul (M := M) I k (fun A'' => if A'' = A then (1 : ℝ) else 0)
    beta_reduce at h2
    rw [h2]
    congr 1
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' (I ∩ M.B).powerset A]
    simp only [mem_powerset]
    rfl
  rw [h1]
  unfold margLaw
  by_cases hA : A ⊆ M.B ∧ A ∈ indepSets M.G M.S
  · rw [if_pos hA]
    have hAS := hA.2
    have hZ := (Zw_pos (G := M.G) hM.a_nonneg M.S).ne'
    have hZA := (Zw_pos (G := M.G) (actK_nonneg hM k) (M.avail A)).ne'
    -- `∑_{I ⊇ A} ∏_{I∖A} a_k = Zw(S − N[A], a_k)`
    have hsumA : ∑ I ∈ indepSets M.G M.S,
        (if A ⊆ I then ∏ v ∈ I \ A, M.actK k v else 0) = Zw M.G (M.actK k) (M.avail A) := by
      have h := sum_postLaw hM hAS k
      have e : ∑ I ∈ indepSets M.G M.S, M.postLaw A k I =
          (∑ I ∈ indepSets M.G M.S, (if A ⊆ I then ∏ v ∈ I \ A, M.actK k v else 0)) /
            Zw M.G (M.actK k) (M.avail A) := by
        rw [sum_div]
        refine sum_congr rfl fun I hI => ?_
        unfold postLaw
        by_cases hAI : A ⊆ I
        · rw [if_pos ⟨hAI, hI⟩, if_pos hAI]
        · rw [if_neg (fun h => hAI h.1), if_neg hAI, zero_div]
      rw [e, div_eq_one_iff_eq hZA] at h
      exact h
    -- termwise
    have hterm : ∀ I ∈ indepSets M.G M.S, M.gibbs I *
        (if A ⊆ I ∩ M.B then (1 - q ^ k) ^ A.card * (q ^ k) ^ ((I ∩ M.B) \ A).card else 0) =
        ((1 - q ^ k) ^ A.card * (∏ v ∈ A, M.a v) / Zw M.G M.a M.S) *
          (if A ⊆ I then ∏ v ∈ I \ A, M.actK k v else 0) := by
      intro I hI
      have hiff : A ⊆ I ∩ M.B ↔ A ⊆ I :=
        ⟨fun h => h.trans inter_subset_left, fun h => subset_inter h hA.1⟩
      by_cases hAI : A ⊆ I
      · rw [if_pos (hiff.mpr hAI), if_pos hAI]
        unfold gibbs
        rw [if_pos hI]
        have hprod : ∏ v ∈ I \ A, M.actK k v =
            (∏ v ∈ I \ A, M.a v) * (q ^ k) ^ ((I ∩ M.B) \ A).card := by
          have hk : ∀ v, M.actK k v = M.a v * (if v ∈ M.B then q ^ k else 1) := by
            intro v; unfold actK; split_ifs <;> ring
          simp only [hk]
          rw [prod_mul_distrib, prod_ite_mem, prod_const]
          have hs : (I \ A) ∩ M.B = (I ∩ M.B) \ A := by
            ext u; simp only [mem_inter, mem_sdiff]; tauto
          rw [hs]
        rw [hprod, ← prod_sdiff hAI]
        field_simp
      · rw [if_neg (fun h => hAI (hiff.mp h)), if_neg hAI, mul_zero, mul_zero]
    rw [sum_congr rfl hterm, ← mul_sum, hsumA, prod_mul_distrib, prod_const]
    field_simp
    simp only [hq]
    ring
  · rw [if_neg hA]
    refine sum_eq_zero fun I hI => ?_
    rw [if_neg, mul_zero]
    intro hAI
    apply hA
    have hAI' : A ⊆ I := hAI.trans inter_subset_left
    exact ⟨hAI.trans inter_subset_right, mem_indepSets.mpr ⟨hAI'.trans (mem_indepSets.mp hI).1,
      isIndep_mono hAI' (mem_indepSets.mp hI).2⟩⟩

/-- **T4 (RATE): the announcement rate.** For `z ∈ B \ A`:
`P(z announced at step k+1 | F_k) = ε p_k(z)`.

Source: `G1-clocks.md` §6 item 2, "`P(z announced at k+1 | F_k) = ε p_k(z)`"; `clocks.md` §2, "This is
the predictable rate of the next announcement at `z`". -/
theorem announce_rate (hM : M.Valid) (A : Finset V) (k : ℕ) {z : V} (hz : z ∈ M.B) (hzA : z ∉ A) :
    ∑ N ∈ M.B.powerset, (if z ∈ N then M.transProb A k N else 0) = M.ε * M.postMean A k z := by
  have h : ∀ N ∈ M.B.powerset, (if z ∈ N then M.transProb A k N else 0) =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (if z ∈ N then M.stepW I A N else 0) := by
    intro N _; unfold transProb; split_ifs <;> simp
  rw [sum_congr rfl h, sum_comm]
  unfold postMean postE
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_sum, sum_stepW_mem hM I A hz]
  unfold occ
  by_cases hzI : z ∈ I <;> simp [hzI, hzA]
  ring

/-- The one-step kernel is a probability law (for an independent announced set). -/
theorem sum_transProb (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    ∑ N ∈ M.B.powerset, M.transProb A k N = 1 := by
  exact sum_transProb_aux hM hA k

/-- **T5a (MIX): the posterior is the mixture of the next posteriors.** In particular every
posterior expectation `E[f | F_k]` is a martingale in `k`.

Source: `G1-clocks.md` §6 item 3, "`m_k = E[σ|F_k]` is a martingale"; `observations.md` §3, "For a fixed
`h` the conditional exponential moment in `L_t(h)` is a martingale"; `levels.md` §4.1, "By the entropy
chain rule for the next ring". -/
theorem postE_mix (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (f : Finset V → ℝ) :
    M.postE A k f = ∑ N ∈ M.B.powerset, M.transProb A k N * M.postE (A ∪ N) (k + 1) f := by
  unfold postE
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_congr rfl fun N _ => by rw [← mul_assoc, ← postLaw_step hM hA k I N]]
  rw [← sum_mul, ← mul_sum, sum_stepW hM, mul_one]

/-- **T5b (TOTCOV): the law of total covariance.**
`Cov(σ|F_k) = E[Cov(σ|F_{k+1})|F_k] + Q_k`, `Q_k = Cov(m_{k+1}|F_k)`.

Source: `G1-clocks.md` §6 item 3, "`Cov(σ|F_k) = E[Cov(σ|F_{k+1})|F_k] + Q_k` with
`Q_k = Cov(m_{k+1}|F_k)`. This is exact (law of total covariance)." -/
theorem postCov_total (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (x y : V) :
    M.postCov A k x y =
      ∑ N ∈ M.B.powerset, M.transProb A k N * M.postCov (A ∪ N) (k + 1) x y +
        M.quadVar A k x y := by
  have hxy := postE_mix hM hA k (fun I => occ x I * occ y I)
  have hx := postE_mix hM hA k (occ x)
  have hy := postE_mix hM hA k (occ y)
  have h1 := sum_transProb_aux hM hA k
  unfold postCov quadVar
  unfold postMean
  rw [hxy, ← sum_add_distrib]
  set mx := M.postE A k (occ x)
  set my := M.postE A k (occ y)
  have e : ∀ N ∈ M.B.powerset,
      M.transProb A k N * (M.postE (A ∪ N) (k + 1) (fun I => occ x I * occ y I) -
          M.postE (A ∪ N) (k + 1) (occ x) * M.postE (A ∪ N) (k + 1) (occ y)) +
        M.transProb A k N * ((M.postE (A ∪ N) (k + 1) (occ x) - mx) *
          (M.postE (A ∪ N) (k + 1) (occ y) - my)) =
      M.transProb A k N * M.postE (A ∪ N) (k + 1) (fun I => occ x I * occ y I) -
        my * (M.transProb A k N * M.postE (A ∪ N) (k + 1) (occ x)) -
        mx * (M.transProb A k N * M.postE (A ∪ N) (k + 1) (occ y)) +
        mx * my * M.transProb A k N := by
    intro N _; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← hx, ← hy, h1]
  ring

/-- **PIN (posterior level).** For an independent `A ⊆ S` and `z ∉ A`:
`E_{A,k}[σ_z f] = p_k(z) · E_{A ∪ {z}, k}[f]`; i.e. conditioning on `σ_z = 1` is announcing `z`
without the activity discount.

Source: `clocks.md` §4, "the occupancy martingale has jump `C_t(·,z)/p_t(z)` at an announcement";
`clocks.md` §6.1, "If `z` is announced and the pivot survives, its multiplicative change in `p_v` is
`1+U_v(z)`". -/
theorem postE_pin (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {z : V}
    (hzA : z ∉ A) (f : Finset V → ℝ) :
    M.postE A k (fun I => occ z I * f I) = M.postMean A k z * M.postE (insert z A) k f := by
  by_cases hzav : z ∈ M.avail A
  · have hz1 : ({z} : Finset V) ∈ indepSets M.G (M.avail A) := by
      rw [mem_indepSets]
      refine ⟨singleton_subset_iff.mpr hzav, fun x hx y hy => ?_⟩
      rw [mem_singleton] at hx hy
      subst hx; subst hy; exact M.G.irrefl
    have hA' : insert z A ∈ indepSets M.G M.S := by
      have := union_mem_indep hA hz1
      rwa [union_comm, ← insert_eq] at this
    have hocc : ∀ J, occ z (A ∪ J) = occ z J := by
      intro J; unfold occ; simp [hzA]
    rw [postE_eq_hcE hM hA, postMean, postE_eq_hcE hM hA, postE_eq_hcE hM hA', avail_insert]
    simp only [hocc]
    rw [hcE_occ_mul (actK_nonneg hM k) hzav]
    unfold hcOcc
    congr 1
    congr 1
    funext J
    rw [insert_union, ← union_insert]
  · have hz0 : ∀ I ∈ indepSets M.G M.S, M.postLaw A k I * occ z I = 0 := by
      intro I hI
      unfold postLaw
      split_ifs with h
      · have hzI : z ∉ I := by
          intro hzI
          exact hzav ((mem_indepSets.mp (sdiff_mem_indep_avail h.1 h.2)).1
            (mem_sdiff.mpr ⟨hzI, hzA⟩))
        simp [occ, hzI]
      · simp
    have hm : M.postMean A k z = 0 := by
      unfold postMean postE; exact sum_eq_zero hz0
    rw [hm, zero_mul]
    unfold postE
    refine sum_eq_zero fun I hI => ?_
    rw [← mul_assoc, hz0 I hI, zero_mul]

end ClockData

end CritFPTAS.SCClock
