import CriticalCounting.HardCore.Forecast.ReadoutBudget

/-!
# An absolute triangular estimate on positive-mass fibers

Input (I) is a grade bound for one normalized coordinate, at each retained
assignment in the support. No coefficient identity or estimate at a
zero-probability atom is required. The plus-side absolute stack at height R
costs at most R(R+1) times the squared bound per grade. Consequently the
empty-spike readout has squared energy at most twice the squared family
constant if d² R(R+1) times the per-grade bound is at most one half.

The last step keeps the base draw fixed through the entire stack. A bad
base is charged by the elementary 2^R difference bound under the same
product law. Neither good bases nor jointly valid histories are used as
a conditioning event.

Integration notes (review). Scope: this is a generic finite product-law result and is not instantiated to BranchMixed. For any product law μ (entries nonnegative, each factor summing to 1), take fields Y : base → Finset (Fin m) → draw → σ, coordinates z : Fin d → σ → ℝ, and a StableFamily univ z ℱ M with G ∈ ℱ R. Then mixed_of_frozen proves c_R² Σ_{|Q|=R} pairSq μ (row (x ↦ G∘Y x) Q) ≤ 2M² + penalty(m,R,α,M)·τ, where penalty = C(m,R)(c_R 2^R M)². This is the left side of BranchMixed.Mixed, with the same μ for the base and the second draw. The weight-bearing hypotheses are: (a) each z_i∘Y x is Scoped, i.e. at input T it depends only on y_T; (b) Frozen holds at every positive-mass base x outside `bad`, namely for every |T| ≤ R, every positive-mass second draw and every grade 1 ≤ k ≤ R, c_k² Σ_{|Q|=k, Q∩T=∅, |T∪Q|≤R} E_fresh|∂_Q(z_i∘Y x)(T)|² ≤ W; (c) d²R(R+1)W ≤ 1/2; (d) the μ-mass of `bad` is at most τ. Frozen is the per-input stack hypothesis that the paper derives from the order induction (I) at frozen priors. It is not (I) itself, which is stated at T = ∅ and averaged over p. Frozen is pointwise in the base and in the T-assignment, and uniform in the grade. With the paper's b_k = αL^{C1/2}/k, smallness costs R² where the paper loses (log R)²; this is absorbed by an inverse-polynomial α, at the price of a larger cutoff. Proved: the absolute plus-side stack with uniform allocation, energy(step f u) ≤ (R+1)R W·energy(u) for Scoped u. It is required only at positive-mass atoms, unlike TriangularStack.FiberBound. Also proved: energy(env_n) ≤ 2 for all n; the per-base top-grade bound 2M² (good_top, via majorize and plus_spike, which repeats per base the step in ReadoutBudget.cost_of_majorant); and the crude 2^R bound at bad bases. This closes TriangularReadout's 'absolute stack bound / envelope norm' item in the scalar StableFamily substitute, not the paper's operator Cauchy/Neumann form. For this route it supersedes the envelope budget K of tail_of_majorant. Still open: the instantiation μ = passing P s t r E c and Y x T y = values c x T y in Cube d (field_mem, plus a Scoped lemma), with ℱ, z = coord N and M = magnitude from ContourFamily.common_family; Frozen for the physical virtual field (order induction (I), physical column estimate, erasure-indicator bounds, passing-law density transfer, unary score screens); a concrete `bad` (score > U) and its passing-law mass τ, which must be about e^{-Ω((R+1)L)} to pay the penalty; and parameters with D.C = 2M² + penalty·τ meeting the Allocation budget at h = L^{O(1)}. There is no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-positive-stack (sha256 c4f2a228...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap.PositiveStack

open Finset Seeds Triangular

variable {m d : ℕ} {Ω : Fin m → Type*} {α W : ℝ} {R : ℕ}

def cuts (m R : ℕ) : Finset (Finset (Fin m)) :=
  univ.filter fun A => A.card ≤ R

/-- Absolute values apply only to the off-diagonal coefficients. -/
def step (α : ℝ) (f u : Vertex Ω) : Vertex Ω := fun A y =>
  ∑ T ∈ lower A, |coeff (weight α) f A T y| * u T y

theorem factor_abs (hα : 0 < α) (f : Vertex Ω)
    {A T : Finset (Fin m)} (hT : T ∈ lower A) (x : Vec Ω) :
    |coeff (weight α) f A T x| =
      scale (fun _ => 1) T A * |scaled α (fun _ => 1) f T A x| := by
  have he := weight_ratio hα T.card (A.card - T.card)
  rw [Nat.add_sub_of_le (card_le_card (lower_subset hT))] at he
  unfold coeff scale scaled
  rw [he, div_one, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
  ring

theorem row_bound (hα : 0 < α) (f u : Vertex Ω)
    {A : Finset (Fin m)} (hA : A ∈ cuts m R) (x : Vec Ω) :
    step α f u A x ^ 2 ≤ ((R : ℝ) + 1) *
      ∑ T ∈ lower A, column (scaled α (fun _ => 1) f) u T A x ^ 2 := by
  let a := fun T => scale (fun _ => 1) T A
  let b := fun T => |scaled α (fun _ => 1) f T A x| * u T x
  have he : step α f u A x = ∑ T ∈ lower A, a T * b T := by
    refine sum_congr rfl fun T hT => ?_
    rw [factor_abs hα f hT, mul_assoc]
  have ha : ∑ T ∈ lower A, a T ^ 2 ≤ (R : ℝ) + 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => sq_nonneg _)) ?_
    unfold a
    rw [scale_row]
    have hh : (A.card : ℝ) ≤ R := by exact_mod_cast (mem_filter.mp hA).2
    simpa using add_le_add_left hh (1 : ℝ)
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq (lower A) a b).trans ?_
  simp only [b, column, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

variable [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}

/-- The normalized-coordinate content of the frozen-root input (I). -/
def Frozen (μ : ∀ i, Ω i → ℝ) (R : ℕ) (α W : ℝ) (f : Vertex Ω) : Prop :=
  ∀ T ∈ cuts m R, ∀ x, 0 < pmass μ x → ∀ k ∈ Icc 1 R,
    gradeCost μ (cuts m R) α f T x k ≤ W

/-- A supported assignment may be evaluated with an independent draw
away from T, never with another law. -/
theorem fiber_bound {f : Vertex Ω} (hf : Frozen μ R α W f)
    {T : Finset (Fin m)} (hT : T ∈ cuts m R) {x : Vec Ω} (hx : 0 < pmass μ x) :
    fiberSq μ (cuts m R) (scaled α (fun _ => 1) f) T x ≤ (R : ℝ) * W := by
  have hJ : ∀ A ∈ upper (cuts m R) T, A.card - T.card ∈ Icc 1 R := by
    intro A hA
    obtain ⟨ha, ht⟩ := mem_filter.mp hA
    exact mem_Icc.mpr ⟨grade_pos ht, (Nat.sub_le _ _).trans (mem_filter.mp ha).2⟩
  rw [scaled_fiber α (fun _ => 1) f T x hJ]
  calc
    _ ≤ ∑ _k ∈ Icc 1 R, W := sum_le_sum fun k hk => by simpa using hf T hT x hx k hk
    _ = (R : ℝ) * W := by simp [Nat.card_Icc]

theorem step_bound (hα : 0 < α) (hμ : ∀ i z, 0 ≤ μ i z) (h1 : ∀ i, ∑ z, μ i z = 1)
    {f u : Vertex Ω} (hf : Frozen μ R α W f) (hu : Scoped u) :
    energy μ (cuts m R) (step α f u) ≤
      (((R : ℝ) + 1) * (R * W)) * energy μ (cuts m R) u := by
  let D := scaled α (fun _ => 1) f
  let S := cuts m R
  rw [mul_assoc]
  calc
    _ ≤ ((R : ℝ) + 1) * edgeEnergy μ S (column D u) := by
      rw [edgeEnergy_row (S := S) h1 (cut_down R)]
      unfold energy total
      rw [mul_sum]
      refine sum_le_sum fun A hA => ?_
      rw [← pexp_const_mul]
      exact pexp_mono hμ (row_bound hα f u hA)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (R : ℝ) + 1)
      unfold edgeEnergy energy total
      rw [mul_sum]
      refine sum_le_sum fun T hT => ?_
      rw [← pexp_const_mul]
      refine sum_le_sum fun x _ => ?_
      rcases (pmass_nonneg hμ x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ hx.le
      rw [column_fiber hu]
      exact mul_le_mul_of_nonneg_right (fiber_bound hf hT hx) (sq_nonneg _)

def env (α : ℝ) (Z : Fin d → Vertex Ω) :=
  envelope (weight α) univ Z (spike Ω)

theorem spike_energy (h1 : ∀ i, ∑ z, μ i z = 1) (R : ℕ) :
    energy μ (cuts m R) (spike Ω) = 1 := by
  unfold energy total
  rw [sum_eq_single_of_mem ∅ (by simp [cuts])]
  · simp [spike, pexp_const h1]
  · intro A _ h
    simp [spike, h, pexp_const h1]

omit [∀ i, Fintype (Ω i)] in
theorem env_point (Z : Fin d → Vertex Ω) (n : ℕ) (A : Finset (Fin m)) (x : Vec Ω) :
    env α Z (n + 1) A x ^ 2 ≤ spike Ω A x ^ 2 +
      (d : ℝ) * ∑ i, step α (Z i) (env α Z n) A x ^ 2 := by
  have he : env α Z (n + 1) A x = |spike Ω A x| +
      ∑ i, step α (Z i) (env α Z n) A x := by
    unfold env
    rw [envelope]
    rfl
  rw [he]
  by_cases hA : A = ∅
  · subst A
    simp [spike, step, lower]
  · simpa [spike, hA] using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) (fun _ => (1 : ℝ))
      (fun i => step α (Z i) (env α Z n) A x)

theorem env_succ (hμ : ∀ i z, 0 ≤ μ i z) (h1 : ∀ i, ∑ z, μ i z = 1)
    (Z : Fin d → Vertex Ω) (R n : ℕ) :
    energy μ (cuts m R) (env α Z (n + 1)) ≤ 1 +
      (d : ℝ) * ∑ i, energy μ (cuts m R) (step α (Z i) (env α Z n)) := by
  refine (total_mono hμ (S := cuts m R)
    (f := fun A x => env α Z (n + 1) A x ^ 2)
    (g := fun A x => spike Ω A x ^ 2 + (d : ℝ) * ∑ i, step α (Z i) (env α Z n) A x ^ 2)
    (fun A _ => env_point Z n A)).trans_eq ?_
  rw [← spike_energy h1 R]
  have hAdd (f g : Vec Ω → ℝ) : pexp μ (fun x => f x + g x) = pexp μ f + pexp μ g := by
    simp only [pexp, mul_add, sum_add_distrib]
  unfold energy total
  simp_rw [hAdd, pexp_const_mul, pexp_sum]
  rw [sum_add_distrib, ← mul_sum]
  exact congrArg (fun z => energy μ (cuts m R) (spike Ω) + (d : ℝ) * z) sum_comm

/-- A common norm bound for all readout levels; the input tested at every
coordinate is the same envelope, without any per-row choice of a test. -/
theorem env_bound (hα : 0 < α) (hμ : ∀ i z, 0 ≤ μ i z) (h1 : ∀ i, ∑ z, μ i z = 1)
    {Z : Fin d → Vertex Ω} (hZ : ∀ i, Scoped (Z i)) (hW : 0 ≤ W)
    (small : (d : ℝ)^2 * (((R : ℝ) + 1) * (R * W)) ≤ 1 / 2)
    (hI : ∀ i, Frozen μ R α W (Z i)) (n : ℕ) :
    energy μ (cuts m R) (env α Z n) ≤ 2 := by
  induction n with
  | zero =>
    have h : env α Z 0 = spike Ω := by
      funext A x
      by_cases he : A = ∅ <;> simp [env, envelope, spike, he]
    rw [h, spike_energy h1]
    norm_num
  | succ n ih =>
    let B := ((R : ℝ) + 1) * (R * W)
    have hu : Scoped (env α Z n) :=
      scoped_envelope (c := weight α) (fun i _ => hZ i) (fun _ _ _ _ => rfl) n
    refine (env_succ hμ h1 Z R n).trans ?_
    calc
      _ ≤ 1 + (d : ℝ) * ∑ _i : Fin d, B * 2 := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_)
          (Nat.cast_nonneg _))
        exact (step_bound hα hμ h1 (hI i) hu).trans
          (mul_le_mul_of_nonneg_left ih (by positivity))
      _ = 1 + 2 * ((d : ℝ)^2 * B) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ 2 := by change (d : ℝ)^2 * B ≤ 1 / 2 at small; linarith

/-- Squared mass of the top-grade derivatives for a *fixed* base. -/
def top (μ : ∀ i, Ω i → ℝ) (α : ℝ) (R : ℕ) (f : Vertex Ω) : ℝ :=
  ∑ A ∈ (univ : Finset (Fin m)).powersetCard R,
    pexp μ (fun y => (weight α R * diff f A ∅ y)^2)

theorem pair_eq (F : Vec Ω → Vertex Ω) (α : ℝ) (R : ℕ) :
    (weight α R)^2 * (∑ Q ∈ (univ : Finset (Fin m)).powersetCard R,
      pairSq μ (row F Q)) = pexp μ (fun x => top μ α R (F x)) := by
  unfold pairSq row top pexp
  simp only [Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun Q _ => sum_congr rfl fun y _ => ?_
  ring

variable {σ : Type*} {z : Fin d → σ → ℝ} {ℱ : ℕ → (σ → ℝ) → Prop}
  {M : ℝ} {G : σ → ℝ}

theorem good_top (hα : 0 < α) (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hs : StableFamily univ z ℱ M) (hG : ℱ R G) (Y : Finset (Fin m) → Vec Ω → σ)
    (hY : ∀ i, Scoped (readout Y (z i))) (hW : 0 ≤ W)
    (small : (d : ℝ)^2 * (((R : ℝ) + 1) * (R * W)) ≤ 1 / 2)
    (hI : ∀ i, Frozen μ R α W (readout Y (z i))) :
    top μ α R (readout Y G) ≤ M^2 * 2 := by
  let u := env α (fun i => readout Y (z i)) R
  have hu : energy μ (cuts m R) u ≤ 2 := env_bound hα hμ h1 hY hW small hI R
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg M))
  unfold top energy total
  rw [mul_sum]
  let K := (univ : Finset (Fin m)).powersetCard R
  have hK : K ⊆ cuts m R := by
    intro A hA
    exact mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hA).2.le⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hK ?_)
  · refine sum_le_sum fun Q hQ => ?_
    rw [← pexp_const_mul]
    refine pexp_mono hμ fun y => ?_
    have he := hs.majorize (fun k => (weight_pos hα k).ne') Y (spike Ω) R G hG Q
      (mem_powersetCard.mp hQ).2.le y
    rw [plus_spike, (mem_powersetCard.mp hQ).2] at he
    have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, mul_pow M] at hsq
    exact hsq
  · exact fun A _ _ => mul_nonneg (sq_nonneg M)
      (sum_nonneg fun x _ => mul_nonneg (pmass_nonneg hμ x) (sq_nonneg _))

def penalty (m R : ℕ) (α M : ℝ) : ℝ :=
  (m.choose R : ℝ) * (weight α R * (2 ^ R * M))^2

theorem bad_top (hα : 0 < α) (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    {f : Vertex Ω} (hf : ∀ T y, |f T y| ≤ M) (R : ℕ) :
    top μ α R f ≤ penalty m R α M := by
  let K := (univ : Finset (Fin m)).powersetCard R
  calc
    _ ≤ ∑ _A ∈ K, (weight α R * (2 ^ R * M))^2 := by
      refine sum_le_sum fun A hA => ?_
      have he : A.card = R := (mem_powersetCard.mp hA).2
      refine le_trans ?_ (pexp_const h1 ((weight α R * (2 ^ R * M))^2)).le
      refine pexp_mono hμ fun y => ?_
      have hd : |diff f A ∅ y| ≤ 2 ^ R * M := by
        unfold diff
        calc
          _ ≤ ∑ _I ∈ A.powerset, M := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => ?_)
            simpa [abs_mul, abs_pow] using hf (∅ ∪ I) y
          _ = _ := by simp [card_powerset, he]
      rw [← sq_abs (weight α R * _)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_of_pos (weight_pos hα R)]
      exact mul_le_mul_of_nonneg_left hd (weight_pos hα R).le
    _ = _ := by simp [K, penalty, card_powersetCard]

/-- Fixed-draw derivative hypothesis (I) to integrated observable bound (II).
The analytic family and the positive-mass grade bounds are inputs. Every
base uses the same original μ, including in the exceptional term. -/
theorem mixed_of_frozen (hα : 0 < α) (hμ : ∀ i a, 0 ≤ μ i a)
    (h1 : ∀ i, ∑ a, μ i a = 1) (hs : StableFamily univ z ℱ M) (hG : ℱ R G)
    (Y : Vec Ω → Finset (Fin m) → Vec Ω → σ)
    (hY : ∀ x i, Scoped (readout (Y x) (z i))) (hW : 0 ≤ W)
    (small : (d : ℝ)^2 * (((R : ℝ) + 1) * (R * W)) ≤ 1 / 2)
    (bad : Vec Ω → Prop) [DecidablePred bad] {τ : ℝ}
    (hbad : pexp μ (fun x => if bad x then 1 else 0) ≤ τ)
    (hI : ∀ x, 0 < pmass μ x → ¬ bad x → ∀ i, Frozen μ R α W (readout (Y x) (z i))) :
    (weight α R)^2 * (∑ Q ∈ (univ : Finset (Fin m)).powersetCard R,
      pairSq μ (row (fun x => readout (Y x) G) Q)) ≤ M^2 * 2 + penalty m R α M * τ := by
  have hp : 0 ≤ penalty m R α M := by unfold penalty; positivity
  let ind := fun x => if bad x then (1 : ℝ) else 0
  rw [pair_eq]
  calc
    _ ≤ pexp μ (fun x => M^2 * 2 + penalty m R α M * ind x) := by
      refine sum_le_sum fun x _ => ?_
      rcases (pmass_nonneg hμ x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ hx.le
      by_cases hb : bad x
      · have ha := bad_top (f := readout (Y x) G) hα hμ h1
          (fun I y => hs.bounded R G hG (Y x I y)) R
        simpa only [ind, if_pos hb, mul_one] using
          ha.trans (le_add_of_nonneg_left (by positivity : 0 ≤ M^2 * 2))
      · simpa only [ind, if_neg hb, mul_zero, add_zero] using
          good_top hα hμ h1 hs hG (Y x) (hY x) hW small (hI x hx hb)
    _ = M^2 * 2 + penalty m R α M * pexp μ ind := by
      have hAdd (f g : Vec Ω → ℝ) : pexp μ (fun x => f x + g x) = pexp μ f + pexp μ g := by
        simp only [pexp, mul_add, sum_add_distrib]
      rw [hAdd, pexp_const h1, pexp_const_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad hp)

end CriticalCounting.ForecastSwap.PositiveStack
