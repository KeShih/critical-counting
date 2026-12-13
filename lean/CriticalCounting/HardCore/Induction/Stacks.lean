import CriticalCounting.HardCore.Forecast.AllStart

/-!
# Toward steps 3–4: a two-sign stack estimate on the raw static tree

Paper (Appendix E, "Triangular algebra"): *"Suppose for every fixed `T, χ_T`, `1 ≤ k ≤ s − |T|`,
`c_k² Σ_p P(p) Σ_{|Q|=k, Q∩T=∅} E_Q |∂_Q f_p(T)|² ≤ b_k²`. Then for both signs and any one fixed
`u`, `(Σ_p P(p) ‖(f̃_p^± − M_{f_p}) u‖²)^{1/2} ≤ Σ_{k=1}^s b_k ‖u‖`. [...] For an erasure indicator
`J_z`, `|∂_Q J_z(T)| ≤ Π_{i∈Q} 1{z ∈ A_i}`. Thus `b_k² ≤ c_k² s̄(z)^k/k!` [...]. This gives
`‖J̃_z^± − J_z‖ ≤ Cα √s̄(z)` for `α sup s̄ ≤ 1/2`"* — the erasure bound (U13).
*"Order induction. [...] To check its stack hypothesis for diagonal `k ≥ 1`, freeze `T, χ_T`. [...]
Apply the induction hypothesis to the remaining groups at that prior [...]. Thus `b_k = α L^{C1/2}/k`
verifies the stack estimate for both signs; for `q = 1` the perturbation vanishes."*
Dependency table, steps 3 and 4.

## Contents

* `raw_stack`: the two-sign stack estimate summed over the raw static tree (`RawRowTrial.raw`,
  the paper's `Σ_p P(p)`), from grade bounds required **only at positive-mass atoms** and only
  after the tree sum. The minus sign is the genuine adjoint `adjPert` (`pair_adjPert`). This removes
  the two restrictions recorded for `TriangularStack.derivative_stacks` (a finite weighted node set
  instead of the raw tree, and `FiberBound` also at zero-mass atoms).

Not in this module (planned by the lane, not written; the connection dropped): the `Σ_k b_k` form,
grade zero (step 3), (A1) from `AllStart.Grades` (step 4) and the erasure-indicator bound (U13).
`raw_stack` is not used downstream yet.

The statement is for one fixed input vector, as in the paper. No cost model.
-/

noncomputable section

namespace CriticalCounting.HardCore.Induction

open Finset Seeds Triangular RawRowTrial ForecastSwap

/-! ## Raw tree sums commute with integration -/

section Raw

variable {d : ℕ} {S : Type*} (child : S → Fin d → S)

theorem raw_const_mul (c : ℝ) (g : S → ℝ) (n : ℕ) (s : S) :
    raw child (fun u => c * g u) n s = c * raw child g n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih => simp only [raw, ih, AngularLoss.slotAvg_mul, mul_add]

theorem raw_zero (n : ℕ) (s : S) : raw child (fun _ => (0 : ℝ)) n s = 0 := by
  have h := raw_const_mul child 0 (fun _ => (1 : ℝ)) n s
  simp only [zero_mul] at h
  exact h

theorem raw_one (f : S → ℝ) (s : S) : raw child f 1 s = f s := by
  simp [raw, AngularLoss.slotAvg]

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]

theorem raw_total (μ : ∀ i, Ω i → ℝ) (S0 : Finset (Finset (Fin m))) (F : S → Vertex Ω)
    (n : ℕ) (s : S) :
    raw child (fun u => total μ S0 (F u)) n s =
      total μ S0 (fun T x => raw child (fun u => F u T x) n s) := by
  unfold total pexp
  rw [raw_sum child S0 (fun T u => ∑ x, pmass μ x * F u T x) n s]
  refine sum_congr rfl fun T _ => ?_
  rw [raw_sum child univ (fun x u => pmass μ x * F u T x) n s]
  exact sum_congr rfl fun x _ => raw_const_mul child _ _ n s

end Raw

section Stack

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}

theorem total_mono_pos (hμ : ∀ i a, 0 ≤ μ i a) {S0 : Finset (Finset (Fin m))}
    {f g : Vertex Ω} (h : ∀ T ∈ S0, ∀ x, 0 < pmass μ x → f T x ≤ g T x) :
    total μ S0 f ≤ total μ S0 g := by
  refine sum_le_sum fun T hT => sum_le_sum fun x _ => ?_
  rcases (pmass_nonneg hμ x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h T hT x hx) hx.le

theorem total_const_mul (c : ℝ) (S0 : Finset (Finset (Fin m))) (f : Vertex Ω) :
    total μ S0 (fun T x => c * f T x) = c * total μ S0 f := by
  unfold total
  rw [mul_sum]
  exact sum_congr rfl fun T _ => pexp_const_mul c (f T)

/-- The minus-sign perturbation: the adjoint of the off-diagonal plus lift (`pair_adjPert`). -/
def adjPert (μ : ∀ i, Ω i → ℝ) (S0 : Finset (Finset (Fin m))) (α : ℝ) (f v : Vertex Ω) :
    Vertex Ω := fun T x =>
  ∑ A ∈ upper S0 T, fresh μ T x (fun y => coeff (weight α) f A T y * v A y)

theorem adjPert_eq {S0 : Finset (Finset (Fin m))} {α : ℝ} (hα : 0 < α) {β : ℕ → ℝ}
    (hβ : ∀ k, 0 < k → β k ≠ 0) (f v : Vertex Ω) :
    columnStar μ S0 (scaled α β f) (rows (scale β) v) = adjPert μ S0 α f v := by
  funext T x
  unfold columnStar adjPert
  refine sum_congr rfl fun A hA => ?_
  have hT : T ∈ lower A := (mem_filter.mp hA).2
  unfold fresh
  refine congrArg (pexp μ) (funext fun y => ?_)
  have hs := card_le_card (lower_subset hT)
  have he := weight_ratio hα T.card (A.card - T.card)
  rw [Nat.add_sub_of_le hs] at he
  have hn := hβ _ (grade_pos hT)
  have hp : 0 < (A.card.choose (A.card - T.card) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le A.card T.card)
  have hr := (Real.sqrt_pos.mpr hp).ne'
  unfold rows scale scaled coeff
  rw [he]
  field_simp

/-- The minus sign is the true adjoint of the plus-sign perturbation on scoped inputs. -/
theorem pair_adjPert (h1 : ∀ i, ∑ a, μ i a = 1) {S0 : Finset (Finset (Fin m))} (hS : Down S0)
    {α : ℝ} (hα : 0 < α) (f : Vertex Ω) {u : Vertex Ω} (hu : Scoped u) (v : Vertex Ω) :
    pair μ S0 (plus (weight α) f u - f * u) v = pair μ S0 u (adjPert μ S0 α f v) := by
  have hβ : ∀ k, 0 < k → (fun _ => (1 : ℝ)) k ≠ 0 := fun _ _ => one_ne_zero
  rw [plus_factor hα hβ, factor_adjoint h1 hS _ _ hu, adjPert_eq hα hβ]

theorem sum_range_eq_Icc (f : ℕ → ℝ) (h0 : f 0 = 0) (q : ℕ) :
    ∑ k ∈ range (q + 1), f k = ∑ k ∈ Icc 1 q, f k := by
  induction q with
  | zero => simp [h0]
  | succ q ih =>
    rw [sum_range_succ, ih, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ q + 1),
      sum_insert (by simp)]
    ring

variable {d : ℕ} {S : Type*} (child : S → Fin d → S)

/-- **The two-sign stack estimate on the raw tree**, for an arbitrary grade allocation `β`.
Grade bounds are needed only at positive-mass atoms, after summing over the tree. -/
theorem raw_stack (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1) {α : ℝ} (hα : 0 < α)
    (q : ℕ) (β : ℕ → ℝ) (hβ : ∀ k, 0 < k → β k ≠ 0) (hβ0 : β 0 = 0)
    (hrow : ∑ k ∈ Icc 1 q, β k ^ 2 ≤ 1) (f : S → Vertex Ω) (c : ℕ → ℝ)
    (hc : ∀ k ∈ Icc 1 q, 0 ≤ c k) (n : ℕ) (s : S)
    (hgr : ∀ T ∈ PositiveStack.cuts m q, ∀ x, 0 < pmass μ x → ∀ k ∈ Icc 1 q,
      raw child (fun u => gradeCost μ (PositiveStack.cuts m q) α (f u) T x k) n s ≤ c k) :
    (∀ w : Vertex Ω, Scoped w →
      raw child (fun u => energy μ (PositiveStack.cuts m q)
        (plus (weight α) (f u) w - f u * w)) n s ≤
        (∑ k ∈ Icc 1 q, c k / β k ^ 2) * energy μ (PositiveStack.cuts m q) w) ∧
    (∀ v : Vertex Ω,
      raw child (fun u => energy μ (PositiveStack.cuts m q)
        (adjPert μ (PositiveStack.cuts m q) α (f u) v)) n s ≤
        (∑ k ∈ Icc 1 q, c k / β k ^ 2) * energy μ (PositiveStack.cuts m q) v) := by
  set Sq := PositiveStack.cuts m q with hSq
  have hS : Down Sq := cut_down q
  have hrows : ∀ A ∈ Sq, ∑ k ∈ range (A.card + 1), β k ^ 2 ≤ 1 := by
    intro A hA
    have hA' : A.card ≤ q := (mem_filter.mp hA).2
    calc ∑ k ∈ range (A.card + 1), β k ^ 2 ≤ ∑ k ∈ range (q + 1), β k ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
            (fun _ _ _ => sq_nonneg _)
      _ = ∑ k ∈ Icc 1 q, β k ^ 2 := sum_range_eq_Icc _ (by simp [hβ0]) q
      _ ≤ 1 := hrow
  have hJ : ∀ T ∈ Sq, ∀ A ∈ upper Sq T, A.card - T.card ∈ Icc 1 q := by
    intro T _ A hA
    obtain ⟨ha, ht⟩ := mem_filter.mp hA
    exact mem_Icc.mpr ⟨grade_pos ht, (Nat.sub_le _ _).trans (mem_filter.mp ha).2⟩
  set B2 := ∑ k ∈ Icc 1 q, c k / β k ^ 2 with hB2
  have hfib : ∀ T ∈ Sq, ∀ x, 0 < pmass μ x →
      raw child (fun u => fiberSq μ Sq (scaled α β (f u)) T x) n s ≤ B2 := by
    intro T hT x hx
    have he : (fun u => fiberSq μ Sq (scaled α β (f u)) T x) =
        fun u => ∑ k ∈ Icc 1 q, (β k ^ 2)⁻¹ * gradeCost μ Sq α (f u) T x k := by
      funext u
      rw [scaled_fiber α β (f u) T x (hJ T hT)]
      exact sum_congr rfl fun k _ => by ring
    rw [he, raw_sum child (Icc 1 q) (fun k u => (β k ^ 2)⁻¹ * gradeCost μ Sq α (f u) T x k)]
    refine sum_le_sum fun k hk => ?_
    rw [raw_const_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hgr T hT x hx k hk) (sq_nonneg _)
  constructor
  · intro w hw
    calc raw child (fun u => energy μ Sq (plus (weight α) (f u) w - f u * w)) n s
        ≤ raw child (fun u => total μ Sq
            (fun T x => fiberSq μ Sq (scaled α β (f u)) T x * w T x ^ 2)) n s := by
          refine raw_mono child (fun u => ?_) n s
          rw [plus_factor hα hβ]
          refine (rowsStar_contract hμ h1 hS (scale_bounded hrows) _).trans_eq ?_
          unfold edgeEnergy
          exact congrArg (total μ Sq) (funext fun T => funext fun x => column_fiber hw _ T x)
      _ = total μ Sq (fun T x =>
            raw child (fun u => fiberSq μ Sq (scaled α β (f u)) T x) n s * w T x ^ 2) := by
          rw [raw_total]
          refine congrArg (total μ Sq) (funext fun T => funext fun x => ?_)
          rw [mul_comm, ← raw_const_mul]
          exact congrArg (fun g => raw child g n s) (funext fun u => mul_comm _ _)
      _ ≤ total μ Sq (fun T x => B2 * w T x ^ 2) :=
          total_mono_pos hμ fun T hT x hx =>
            mul_le_mul_of_nonneg_right (hfib T hT x hx) (sq_nonneg _)
      _ = B2 * energy μ Sq w := total_const_mul B2 Sq (fun T x => w T x ^ 2)
  · intro v
    have hfS : ∀ T x, 0 ≤ fiberSq μ Sq (rows (scale β) v) T x :=
      fun T x => fiberSq_nonneg hμ _ T x
    calc raw child (fun u => energy μ Sq (adjPert μ Sq α (f u) v)) n s
        ≤ raw child (fun u => total μ Sq (fun T x =>
            fiberSq μ Sq (scaled α β (f u)) T x * fiberSq μ Sq (rows (scale β) v) T x)) n s := by
          refine raw_mono child (fun u => ?_) n s
          rw [← adjPert_eq hα hβ]
          exact total_mono hμ fun T _ x => columnStar_fiber hμ _ _ T x
      _ = total μ Sq (fun T x => raw child (fun u => fiberSq μ Sq (scaled α β (f u)) T x) n s *
            fiberSq μ Sq (rows (scale β) v) T x) := by
          rw [raw_total]
          refine congrArg (total μ Sq) (funext fun T => funext fun x => ?_)
          rw [mul_comm, ← raw_const_mul]
          exact congrArg (fun g => raw child g n s) (funext fun u => mul_comm _ _)
      _ ≤ total μ Sq (fun T x => B2 * fiberSq μ Sq (rows (scale β) v) T x) :=
          total_mono_pos hμ fun T hT x hx =>
            mul_le_mul_of_nonneg_right (hfib T hT x hx) (hfS T x)
      _ = B2 * edgeEnergy μ Sq (rows (scale β) v) := total_const_mul B2 Sq _
      _ ≤ B2 * energy μ Sq v := by
          have hB : 0 ≤ B2 := sum_nonneg fun k hk => div_nonneg (hc k hk) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (rows_contract hμ h1 hS (scale_bounded hrows) v) hB

end Stack

end CriticalCounting.HardCore.Induction
