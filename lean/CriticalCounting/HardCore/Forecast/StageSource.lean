import CriticalCounting.HardCore.Forecast.StageCost

/-!
# D.2: source terms for a fixed pair of comparisons

Deterministic masks can overlap each other and the latent mask. On a
fixed input u, the total lifted mask acts by u at an erased pivot and
by a common latent test away from erasures. Only differences between
these two possibilities are charged. No survival normalization or
union over restart histories occurs here.

Integration notes (review). Status: sound and conditional; read-only review, no Lean run. This is the per-stage source step of D.2 for one fixed target and one sign, in raw form. raw_mask_source and mask_sources_at_piece are unconditional apart from TestBound on working live rows. Take the actual mask common ∪ (emissions before i) ∪ L₀, the modified mask with L₁ in place of L₀, and the reference refMask (common plus emissions strictly before J), with ToTarget i J, i ∈ J, emit k ⊆ N_k and L₀, L₁ ⊆ N_i. Then the raw all-length, all-repetition occupation of either mask source from a start with G(x, ⋃_J N) < a is ≤ ((1+β)‖u‖)²·a. The bound follows directly from raw_collect: the Green sum already counts every visit, so no first-hit decomposition and no M_δ factor are needed. This uses ToTarget.mask and refMask from StageCost. testedMask models the lifted total mask on a fixed u: the identity at a deterministic erasure (a unital lift) and otherwise a latent test common to all three charts, as in the paper's 'the three charts differ only by fixed masks in N_I'. TestBound only asks for some vector m; in a real normed space it amounts to ‖u−v‖ ≤ (1+β)‖u‖. It is the per-row form of (A1), which the paper obtains from (A1) on each subtree from its own start (D_v(u) ≤ Cβ‖u‖). fixed_trial_via_comparisons is conditional on two explicit (A4e) inputs. hpair is the clipped raw slot mean of X−D, bounded by C·(source(actual, modified) + end₀). href is the clipped raw slot mean of D−R J, bounded by C·(source(actual, reference) + end₁). The intended objects are X = K̃⁰(y,y′)u, D = K̃⁰(y,y)u and R J = K̃⁰(z_J,z_J)u. Under these, raw fixedBill ≤ 2d[C(Ma+end₀) + C(Ma+end₁)], the shape of StageCost's hfixed. The paper proves (A4e) in D.2 'Changing a shared row' from (A4), (A1), (A3b/c), (U1), (U6) and backward (T1)–(T3) at p = 2. None of these are formalized, and X, D, R here are arbitrary. end₀ and end₁ are free reals, so the two inputs are informative only with a separate uniform bound on the ends. The paper's bound is O(e^{−A′L})‖u‖² via (A1) at artificial ends, which is open. Closes: the source/visit half of StageCost's hfixed content ('pre-crossing O(a) hit bound, post-crossing visit bound, O(1) lifted-mask cost'). It also closes the square-triangle split through K̃⁰(y,y). Still open: both (A4e) comparisons; the end-term bound; the adjoint sign and summing both signs into D′_v; a composition theorem producing hfixed, uniform in J, z and n; the R-ratio extra perturbation; the positive-side two-way recursion with Θ^{2ϑ}; summing over targets; (H1), (H1b) as stated, (H2); the bare-to-erasure transfer; and the RawClock tail. normVia duplicates Mathlib's norm_sub_le_norm_sub_add_norm_sub. raw_scale duplicates RawPulse.raw_scale and RawClock.raw_const_factor. D.2 is not proved; the (A1)–(A4e) row is unchanged. No cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-stage-source (sha256 9f645d79...); rechecked here.
-/

noncomputable section
open Finset
open scoped Classical

namespace CriticalCounting.ForecastSwap.LiftedPulse
open HardCore.Geometry RawRowTrial AngularLoss
open HardCore.Walk (green)

variable {E : Type*} [SeminormedAddCommGroup E]
  {Z V : Type} {d : ℕ} {β C : ℝ}

private lemma normVia (u m v : E) : ‖u - v‖ ≤ ‖u - m‖ + ‖m - v‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (u - m) (m - v)

/-- A numerical projection with complementary norm at most one,
perturbed by at most β on this test. No operator uniformity is needed. -/
def TestBound (u v : E) (β : ℝ) : Prop :=
  ∃ m : E, ‖u - m‖ ≤ ‖u‖ ∧ ‖m - v‖ ≤ β * ‖u‖

theorem TestBound.le {u v : E} (h : TestBound u v β) :
    ‖u - v‖ ^ 2 ≤ ((1+β)*‖u‖)^2 := by
  obtain ⟨m, hm, hp⟩ := h
  have hh := (normVia u m v).trans (add_le_add hm hp)
  rw [add_mul, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hh _

variable [DecidableEq V]

def testedMask (A : Finset V) (x : V) (u v : E) : E :=
  if x ∈ A then u else v

theorem TestBound.mask {u v : E} (h : TestBound u v β) (A B : Finset V) (x : V) :
    ‖testedMask B x u v - testedMask A x u v‖ ^ 2 ≤ ((1+β)*‖u‖)^2 := by
  unfold testedMask
  split_ifs
  · simpa using sq_nonneg ((1+β)*‖u‖)
  · exact h.le
  · rw [norm_sub_rev]; exact h.le
  · simpa using sq_nonneg ((1+β)*‖u‖)

variable {G : SimpleGraph V} (P : PortNumbering G d)

/-- The order is second minus first. At a common deterministic hit
the difference vanishes even in the presence of a latent hit. -/
def maskSource (view : Z → Slot P) (work : Z → Prop)
    (u : E) (latent : Z → E) (A B : Z → Finset V) (z : Z) : ℝ :=
  if work z then
    ((view z).val.map fun s =>
      ‖testedMask (B z) s.x u (latent z) - testedMask (A z) s.x u (latent z)‖^2).getD 0
  else 0

variable [Fintype V] [DecidableRel G.Adj]

/-- The entire raw source occupation, including repetitions and all
lengths in the working part of a comparison, is bounded directly by
the Green sum on S. The working predicate can encode an earlier stop. -/
theorem raw_mask_source (hinj : P.PortInj)
    (child : Z → Fin d → Z) (view : Z → Slot P)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (work : Z → Prop) (u : E) (latent : Z → E) (A B : Z → Finset V)
    (S : Finset V) (hAB : ∀ z x, x ∉ S → (x ∈ A z ↔ x ∈ B z))
    (htest : ∀ z, work z → (view z).val ≠ none → TestBound u (latent z) β)
    (n : ℕ) (z : Z) {s : HState V d} (hs : (view z).val = some s) :
    raw child (maskSource P view work u latent A B) n z ≤
      ((1+β)*‖u‖)^2 * greenN G d s.x S := by
  let M := ((1+β)*‖u‖)^2
  let g : V → ℝ := fun x => if x ∈ S then M else 0
  have hg (x : V) : 0 ≤ g x := by
    unfold g M
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hrow (y : Z) : maskSource P view work u latent A B y ≤ collect P g (view y) := by
    cases ht : (view y).val with
    | none => simp [maskSource, collect, ht]
    | some t =>
      by_cases hw : work y
      · by_cases hx : t.x ∈ S
        · have hb := (htest y hw (by simp [ht])).mask (A y) (B y) t.x
          simpa [maskSource, collect, g, M, hw, ht, hx] using hb
        · simp [maskSource, collect, g, hw, ht, hx, testedMask, hAB y t.x hx]
      · simpa [maskSource, collect, ht, hw] using hg t.x
  have hsum : raw child (maskSource P view work u latent A B) n z ≤
      raw (step P) (collect P g) n (view z) := by
    clear hs
    induction n generalizing z with
    | zero => exact le_rfl
    | succ n ih =>
      rw [raw, raw]
      refine add_le_add (hrow z) (slotAvg_mono fun j => ?_)
      rw [← hstep]
      exact ih _
  refine hsum.trans ((raw_collect P hinj g hg n (view z) hs).trans ?_)
  simp only [g, mul_ite, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul]
  exact (mul_comm _ _).le

/-- For target i, the only extra labels beyond the common history
and all emissions before i are contained in Nᵢ. -/
def localMask (common : Z → Finset V) (emit : ℕ → Finset V) (i : ℕ)
    (extra : Finset V) (z : Z) : Finset V :=
  common z ∪ (range i).biUnion emit ∪ extra

/-- The two comparisons are (actual, modified actual) and
(actual, reference). The first and second work predicates and
horizons may differ. Both use the same input and latent mask. -/
theorem mask_sources_at_piece (hinj : P.PortInj)
    (child : Z → Fin d → Z) (view : Z → Slot P)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (work₀ work₁ : Z → Prop) (u : E) (latent : Z → E)
    (htest : ∀ z, (work₀ z ∨ work₁ z) → (view z).val ≠ none → TestBound u (latent z) β)
    (N : ℕ → Finset V) {i : ℕ} {J : Finset ℕ} (hJ : ToTarget i J) (hi : i ∈ J)
    (common : Z → Finset V) (emit : ℕ → Finset V) (hem : ∀ k < i, emit k ⊆ N k)
    (L₀ L₁ : Finset V) (h₀ : L₀ ⊆ N i) (h₁ : L₁ ⊆ N i)
    (n₀ n₁ : ℕ) (z : Z) {s : HState V d} (hs : (view z).val = some s)
    {a : ℝ} (ha : greenN G d s.x (J.biUnion N) < a) :
    let A := localMask common emit i L₀
    let B := localMask common emit i L₁
    let R := fun t => refMask (common t) emit i J
    raw child (maskSource P view work₀ u latent A B) n₀ z ≤ ((1+β)*‖u‖)^2 * a ∧
    raw child (maskSource P view work₁ u latent A R) n₁ z ≤ ((1+β)*‖u‖)^2 * a := by
  have ha' := mul_le_mul_of_nonneg_left ha.le (sq_nonneg ((1+β)*‖u‖))
  constructor
  · refine (raw_mask_source P hinj child view hstep work₀ u latent _ _ (J.biUnion N)
      ?_ (fun y hy => htest y (Or.inl hy)) n₀ z hs).trans ha'
    intro y x hx
    exact (hJ.mask hi (common y) emit N hem L₀ h₀ hx).trans
      (hJ.mask hi (common y) emit N hem L₁ h₁ hx).symm
  · refine (raw_mask_source P hinj child view hstep work₁ u latent _ _ (J.biUnion N)
      ?_ (fun y hy => htest y (Or.inr hy)) n₁ z hs).trans ha'
    intro y x hx
    exact hJ.mask hi (common y) emit N hem L₀ h₀ hx

section SlotCharges

/-- Unnormalized sum of slot differences for one sign and one vector. -/
def slotSq (X Y : Z → Fin d → E) (z : Z) : ℝ :=
  ∑ j, ‖X z j - Y z j‖^2

/-- Slot mean clipped only at the common transport cutoff. -/
def clippedMean (view : Z → Slot P) (clock : Z → ℝ) (T : ℝ)
    (X Y : Z → Fin d → E) (z : Z) : ℝ :=
  if (view z).val ≠ none ∧ clock z ≤ T then slotSq X Y z / d else 0

private lemma slotSq_triangle (X D Y : Z → Fin d → E) (z : Z) :
    slotSq X Y z ≤ 2 * (slotSq X D z + slotSq D Y z) := by
  unfold slotSq
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (normVia (X z j) (D z j) (Y z j)) 2
  exact h.trans (by nlinarith only [sq_nonneg (‖X z j - D z j‖ - ‖D z j - Y z j‖)])

private lemma raw_scale (child : Z → Fin d → Z) (r : ℝ) (f : Z → ℝ)
    (n : ℕ) (z : Z) :
    raw child (fun t => r * f t) n z = r * raw child f n z := by
  induction n generalizing z with
  | zero => simp [raw]
  | succ n ih => simp only [raw, ih, slotAvg_mul, mul_add]

variable {I : Finset ℕ}

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
theorem fixedBill_via_mean (hd : 2 ≤ d)
    (child : Z → Fin d → Z) (view : Z → Slot P) (clock : Z → ℝ) (T : ℝ)
    (X D : Z → Fin d → E) (R : PieceTag I → Z → Fin d → E)
    {i : ℕ} {J : PieceTag I} (hi : i ∈ J.val) (n : ℕ) (z : Z) :
    raw child (fixedBill P i view clock T (fun J => slotSq X (R J)) J) n z ≤
      (2:ℝ) * d * (raw child (clippedMean P view clock T X D) n z +
        raw child (clippedMean P view clock T D (R J)) n z) := by
  have hrow (y : Z) : fixedBill P i view clock T (fun J => slotSq X (R J)) J y ≤
      (2:ℝ) * d * (clippedMean P view clock T X D y + clippedMean P view clock T D (R J) y) := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    by_cases h : (view y).val ≠ none ∧ clock y ≤ T
    · rw [fixedBill, if_pos ⟨hi,h⟩, clippedMean, if_pos h, clippedMean, if_pos h,
        mul_assoc, mul_add, mul_div_cancel₀ _ hd', mul_div_cancel₀ _ hd']
      exact slotSq_triangle X D (R J) y
    · simp only [fixedBill, clippedMean, h, and_false, if_false, add_zero, mul_zero, le_refl]
  have hs := raw_mono child hrow n z
  rw [raw_scale, raw_add] at hs
  exact hs

end SlotCharges

variable {I : Finset ℕ}

/-- The fixed-reference input to paid_stage_cost, for one sign.
hpair and href are the two *unproved* analytic comparisons (A4e)
after dropping the nonnegative costs off the transport window.
Their source trials extend separately. Each endpoint is paid once. -/
theorem fixed_trial_via_comparisons (hd : 2 ≤ d) (hinj : P.PortInj)
    (child : Z → Fin d → Z) (view : Z → Slot P)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (clock : Z → ℝ) (T : ℝ)
    (X D : Z → Fin d → E) (R : PieceTag I → Z → Fin d → E)
    (work₀ work₁ : Z → Prop) (u : E) (latent : Z → E)
    (htest : ∀ t, (work₀ t ∨ work₁ t) → (view t).val ≠ none → TestBound u (latent t) β)
    (w : List V) {i : ℕ} {J : PieceTag I} (hJ : ToTarget i J.val) (hi : i ∈ J.val)
    (common : Z → Finset V) (emit : ℕ → Finset V) (hem : ∀ k < i, emit k ⊆ nbAt G w k)
    (L₀ L₁ : Finset V) (h₀ : L₀ ⊆ nbAt G w i) (h₁ : L₁ ⊆ nbAt G w i)
    (n n₀ n₁ : ℕ) (z : Z) {s : HState V d} (hs : (view z).val = some s)
    {a : ℝ} (ha : greenN G d s.x (J.val.biUnion (nbAt G w)) < a)
    (hC : 0 ≤ C) (end₀ end₁ : ℝ)
    (hpair : raw child (clippedMean P view clock T X D) n z ≤
      C * (raw child (maskSource P view work₀ u latent
        (localMask common emit i L₀) (localMask common emit i L₁)) n₀ z + end₀))
    (href : raw child (clippedMean P view clock T D (R J)) n z ≤
      C * (raw child (maskSource P view work₁ u latent
        (localMask common emit i L₀) (fun t => refMask (common t) emit i J.val)) n₁ z + end₁)) :
    raw child (fixedBill P i view clock T (fun J => slotSq X (R J)) J) n z ≤
      (2:ℝ) * d * (C * (((1+β)*‖u‖)^2 * a + end₀) + C * (((1+β)*‖u‖)^2 * a + end₁)) := by
  obtain ⟨hA, hB⟩ := mask_sources_at_piece P hinj child view hstep work₀ work₁ u latent
    htest (nbAt G w) hJ hi common emit hem L₀ L₁ h₀ h₁ n₀ n₁ z hs ha
  refine (fixedBill_via_mean P hd child view clock T X D R hi n z).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (hpair.trans (mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) hC))
    (href.trans (mul_le_mul_of_nonneg_left (add_le_add hB le_rfl) hC))

end CriticalCounting.ForecastSwap.LiftedPulse
