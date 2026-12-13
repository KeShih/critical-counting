import CriticalCounting.HardCore.Forecast.AllStart
import CriticalCounting.HardCore.Forecast.RawPulse
import CriticalCounting.HardCore.Forecast.ScoreDefs

/-!
# Scoped multipliers and the activation gate

Unlike a readout at the empty spike, a multiplier acts on arbitrary
cylindrical input. The diagonal input and the lower-grade part of the
envelope need not have disjoint supports. Splitting their square costs
two, and changes the smallness threshold to one quarter. The last part
computes the exact grade cost of a single Boolean availability gate
from the same independent word law used by the smooth coordinates.

Integration notes (review). Status: sound, read-only review. This is a reduction for one side hypothesis of PulseColumns.columns_of_transport; it is not a discharge. Proved: scoped_energy, the envelope norm for arbitrary Scoped input u. It gives energy(envelope_n) ≤ 4·energy(u) on cuts m R for every n, given p coordinate fields that are Scoped and Frozen μ R α W and p²(R+1)RW ≤ 1/4. The diagonal |u| and the lower-grade sum may overlap; the square split costs 2, hence 4 and 1/4 in place of PositiveStack.env_bound's 2 and 1/2 at the spike. This closes TriangularReadout's open 'absolute stack bound / envelope norm' item for general scoped input. stable_mult then gives RawPulse.Mult μ α R (4M²) (readout Y G) for G at level R of a StableFamily univ z ℱ M. That is the shape of hmult, with C = 4M² independent of m and R. The gate part (gate_diff exact; gate_top ≤ (β²X)^k; gate_frozen: Frozen with W = β²X when intensity J μ v ≤ X, X ≥ 0, β²X ≤ 1) handles the Boolean factor alive(b.x, H∪U) of RawPulse.factor. Its hypothesis follows from hX via SlotCapacity.green_site. Not proved, so hmult remains a hypothesis: (a) a StableFamily, with M independent of m, containing (g,y,y′) ↦ g·sec(Σℓ(y_i), Σℓ(y′_i)) with a Boolean coordinate and cube-valued fields Y on every activation and draw; even 0 < sec ≤ 1/2 is open (RawPulse (ii)). (b) Pointwise Frozen bounds for the 2d child-value coordinates at the enlarged priors H∪emissions(T) and H∪l.toFinset∪emissions(T) (child-tuple charge bounds; normalization by the cube radius). Grades q gives raw-summed bounds that are pointwise only at an Allowed root. (c) Smallness (2d+1)²q(q+1)W ≤ 1/4 with W ≥ β²·max(X,K). This is stronger than columns_of_transport's hsmall (Rβ²K ≤ 1) by a factor of about 4(2d+1)²(R+1), the R² loss already recorded in PositiveStack. Duplication: envelope_split, energy_env_succ and scoped_energy parallel PositiveStack.env_point, env_succ and env_bound; the spike case is not recovered with the sharper constant. No progress on hlog or (U14). No cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-scoped-multiplier (sha256 f6fd8f11...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset Seeds Triangular PositiveStack

section Envelope

variable {m p R : ℕ} {Ω : Fin m → Type*} {α W : ℝ}

theorem envelope_split (Z : Fin p → Vertex Ω) (u : Vertex Ω)
    (n : ℕ) (A : Finset (Fin m)) (x : Vec Ω) :
    envelope (weight α) univ Z u (n+1) A x ^ 2 ≤
      2 * u A x ^ 2 + (2 * (p : ℝ)) *
        ∑ i, PositiveStack.step α (Z i) (envelope (weight α) univ Z u n) A x ^ 2 := by
  let a := fun i => PositiveStack.step α (Z i) (envelope (weight α) univ Z u n) A x
  have he : envelope (weight α) univ Z u (n+1) A x = |u A x| + ∑ i, a i := by
    rw [envelope]; rfl
  have hc : (∑ i, a i)^2 ≤ (p : ℝ) * ∑ i, a i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin p)) (fun _ => (1 : ℝ)) a
  rw [he]
  calc
    _ ≤ 2 * |u A x| ^ 2 + 2 * (∑ i, a i)^2 := by
      nlinarith only [sq_nonneg (|u A x| - ∑ i, a i)]
    _ ≤ 2 * u A x ^ 2 + (2 * (p : ℝ)) * ∑ i, a i ^ 2 := by
      rw [sq_abs, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num))

variable [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}

theorem energy_env_succ (hμ : ∀ i a, 0 ≤ μ i a) (Z : Fin p → Vertex Ω)
    (u : Vertex Ω) (R n : ℕ) :
    energy μ (cuts m R) (envelope (weight α) univ Z u (n+1)) ≤
      2 * energy μ (cuts m R) u +
      (2 * (p : ℝ)) * ∑ i, energy μ (cuts m R)
        (PositiveStack.step α (Z i) (envelope (weight α) univ Z u n)) := by
  refine (total_mono hμ (S := cuts m R)
    (f := fun A x => envelope (weight α) univ Z u (n+1) A x ^ 2)
    (g := fun A x => 2 * u A x ^ 2 + (2 * (p : ℝ)) *
      ∑ i, PositiveStack.step α (Z i) (envelope (weight α) univ Z u n) A x ^ 2)
    (fun A _ => envelope_split Z u n A)).trans_eq ?_
  have hAdd (f g : Vec Ω → ℝ) : pexp μ (fun x => f x + g x) = pexp μ f + pexp μ g := by
    simp only [pexp, mul_add, sum_add_distrib]
  unfold energy total
  simp_rw [hAdd, pexp_const_mul, pexp_sum]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact congrArg (fun z => 2 * energy μ (cuts m R) u + (2 * (p : ℝ)) * z) sum_comm

/-- A single test is used through all coordinates and all grades. -/
theorem scoped_energy (hα : 0 < α) (hμ : ∀ i a, 0 ≤ μ i a)
    (h1 : ∀ i, ∑ a, μ i a = 1)
    {Z : Fin p → Vertex Ω} (hZ : ∀ i, Scoped (Z i)) (hW : 0 ≤ W)
    (small : (p : ℝ)^2 * (((R : ℝ)+1) * (R*W)) ≤ 1 / 4)
    (hI : ∀ i, Frozen μ R α W (Z i))
    {u : Vertex Ω} (hu : Scoped u) (n : ℕ) :
    energy μ (cuts m R) (envelope (weight α) univ Z u n) ≤
      4 * energy μ (cuts m R) u := by
  have hE : 0 ≤ energy μ (cuts m R) u := by
    unfold energy total pexp
    exact sum_nonneg fun T _ => sum_nonneg fun x _ =>
      mul_nonneg (pmass_nonneg hμ x) (sq_nonneg (u T x))
  induction n with
  | zero =>
    have he : energy μ (cuts m R) (envelope (weight α) univ Z u 0) =
        energy μ (cuts m R) u := by simp only [energy, total, envelope, sq_abs]
    rw [he]
    linarith only [hE]
  | succ n ih =>
    let B := ((R : ℝ)+1) * (R*W)
    let E := energy μ (cuts m R) u
    have hv : Scoped (envelope (weight α) univ Z u n) :=
      scoped_envelope (fun i _ => hZ i) hu n
    refine (energy_env_succ hμ Z u R n).trans ?_
    calc
      _ ≤ 2 * E + (2 * (p : ℝ)) * ∑ _i : Fin p, B * (4 * E) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity))
        exact (step_bound hα hμ h1 (hI i) hv).trans
          (mul_le_mul_of_nonneg_left ih (by positivity))
      _ = (2 + 8 * ((p : ℝ)^2 * B)) * E := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ 4 * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        change (p : ℝ)^2 * B ≤ 1 / 4 at small
        linarith only [small]

/-- Uniform on the scoped, total-degree-truncated activation space. -/
theorem stable_mult (hα : 0 < α) (hμ : ∀ i a, 0 ≤ μ i a)
    (h1 : ∀ i, ∑ a, μ i a = 1)
    {σ : Type*} {z : Fin p → σ → ℝ} {ℱ : ℕ → (σ → ℝ) → Prop} {M : ℝ}
    {F : σ → ℝ} (hs : StableFamily univ z ℱ M) (hF : ℱ R F)
    (Y : Finset (Fin m) → Vec Ω → σ) (hZ : ∀ i, Scoped (readout Y (z i)))
    (hW : 0 ≤ W) (small : (p : ℝ)^2 * (((R : ℝ)+1) * (R*W)) ≤ 1 / 4)
    (hI : ∀ i, Frozen μ R α W (readout Y (z i))) :
    Mult μ α R (M^2 * 4) (readout Y F) := by
  intro u hu
  have h := scoped_energy hα hμ h1 hZ hW small hI hu R
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg M))
  unfold energy total
  rw [mul_sum]
  refine sum_le_sum fun A hA => ?_
  rw [← pexp_const_mul]
  refine pexp_mono hμ fun y => ?_
  have he := hs.majorize (fun k => (weight_pos hα k).ne') Y u R F hF A (mem_filter.mp hA).2 y
  have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs, mul_pow M] at hsq
  exact hsq

end Envelope

section Gate

variable {m : ℕ} {Ω : Fin m → Type*}

/-- The unordered, collision-free sub-sum is dominated by the full
ordered product. No control of the number of coordinates is needed. -/
theorem subset_moment {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (s : Finset (Fin m)) (k : ℕ) :
    (∑ Q ∈ s.powersetCard k, ∏ i ∈ Q, p i) ≤ (∑ i ∈ s, p i)^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      have he : (∅ : Finset (Fin m)).powersetCard (k+1) = ∅ := by
        ext Q
        simp [mem_powersetCard]
        rintro rfl
        simp
      simp [he]
  | @insert a s ha ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hc (Q : Finset (Fin m)) (hQ : Q ∈ s.powersetCard k) : a ∉ Q :=
        fun h => ha ((mem_powersetCard.mp hQ).1 h)
      have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert a)) := by
        refine disjoint_left.mpr fun Q hQ hi => ?_
        obtain ⟨T, _, rfl⟩ := mem_image.mp hi
        exact ha ((mem_powersetCard.mp hQ).1 (mem_insert_self _ _))
      have hi : Set.InjOn (fun Q : Finset (Fin m) => insert a Q) ↑(s.powersetCard k) := by
        intro Q hQ T hT he
        simpa only [erase_insert (hc _ hQ), erase_insert (hc _ hT)] using
          congrArg (fun D : Finset (Fin m) => D.erase a) he
      have hs : 0 ≤ ∑ i ∈ s, p i := sum_nonneg fun i _ => hp i
      rw [powersetCard_succ_insert ha, sum_union hd, sum_image hi, sum_insert ha]
      calc
        _ ≤ (∑ i ∈ s, p i)^(k+1) + p a * (∑ i ∈ s, p i)^k := by
          refine add_le_add (ih _) ?_
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih k) (hp a))
          rw [mul_sum]
          exact le_of_eq (sum_congr rfl fun Q hQ => prod_insert (hc Q hQ))
        _ = (p a + ∑ i ∈ s, p i) * (∑ i ∈ s, p i)^k := by rw [pow_succ]; ring
        _ ≤ _ := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hs (le_add_of_nonneg_left (hp a)) _) (add_nonneg (hp a) hs)

variable {V : Type*} [DecidableEq V] (J : ∀ j, Ω j → Finset V) (v : V)

/-- The physical Boolean gate, defined on the full word product. -/
def gate (H : Finset V) : Vertex Ω :=
  RawSpike.unionField J (fun U => alive v (H ∪ U))

theorem gate_diff (H : Finset V) (Q T : Finset (Fin m)) (x : Vec Ω) :
    diff (gate J v H) Q T x = gate J v H T x *
      ∏ i ∈ Q, -(if v ∈ J i (x i) then (1 : ℝ) else 0) := by
  induction Q using Finset.induction_on generalizing T with
  | empty => simp
  | @insert a Q ha ih =>
    rw [diff_insert _ ha, ih, ih, prod_insert ha]
    by_cases hh : v ∈ J a (x a)
    · have he : gate J v H (insert a T) x = 0 := by
        simp [gate, RawSpike.unionField, alive, hh]
      rw [he, if_pos hh]
      ring
    · have he : gate J v H (insert a T) x = gate J v H T x := by
        simp [gate, RawSpike.unionField, alive, hh]
      rw [he, if_neg hh]
      ring

variable [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}

theorem joint_hits (h1 : ∀ i, ∑ a, μ i a = 1) (Q : Finset (Fin m)) :
    pexp μ (fun x => ∏ i ∈ Q, if v ∈ J i (x i) then (1 : ℝ) else 0) =
      ∏ i ∈ Q, ∑ a, μ i a * (if v ∈ J i a then 1 else 0) := by
  let g : ∀ i, Ω i → ℝ := fun i a => if v ∈ J i a then 1 else 0
  let f : ∀ i, Ω i → ℝ := fun i a => if i ∈ Q then g i a else 1
  have he (x : Vec Ω) : (∏ i ∈ Q, g i (x i)) = ∏ i, f i (x i) :=
    (prod_ite_mem_eq Q (fun i => g i (x i))).symm
  change pexp μ (fun x => ∏ i ∈ Q, g i (x i)) = ∏ i ∈ Q, ∑ a, μ i a * g i a
  simp_rw [he]
  rw [pexp_prod, ← prod_ite_mem_eq Q]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ Q <;> simp [f, hi, h1]

theorem gate_top (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (H : Finset V) (β : ℝ) (k : ℕ) {X : ℝ} (hx : intensity J μ v ≤ X) :
    top μ β k (gate J v H) ≤ (β^2 * X)^k := by
  let p : Fin m → ℝ := fun i => ∑ a, μ i a * (if v ∈ J i a then 1 else 0)
  have hp (i) : 0 ≤ p i := sum_nonneg fun a _ =>
    mul_nonneg (hμ i a) (by split <;> norm_num)
  calc
    _ ≤ ∑ Q ∈ (univ : Finset (Fin m)).powersetCard k,
          (weight β k)^2 * ∏ i ∈ Q, p i := by
      refine sum_le_sum fun Q _ => ?_
      unfold p
      rw [← joint_hits J v h1, ← pexp_const_mul]
      refine pexp_mono hμ fun x => ?_
      rw [mul_pow, gate_diff, mul_pow, ← prod_pow]
      have hg : (gate J v H ∅ x)^2 ≤ 1 := by
        simp only [gate, RawSpike.unionField, alive]
        split <;> norm_num
      have hi (i : Fin m) :
          (-(if v ∈ J i (x i) then (1 : ℝ) else 0))^2 =
            (if v ∈ J i (x i) then (1 : ℝ) else 0) := by split <;> norm_num
      simp_rw [hi]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (prod_nonneg fun i _ => by split <;> norm_num) hg) (sq_nonneg _)
    _ ≤ (β^k)^2 * X^k := by
      rw [← mul_sum]
      have hsum : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => hp i
      refine mul_le_mul ?_ ((subset_moment hp univ k).trans (pow_le_pow_left₀ hsum hx k))
        (sum_nonneg fun Q _ => prod_nonneg fun i _ => hp i) (sq_nonneg _)
      rw [weight_sq]
      exact div_le_self (sq_nonneg _) (by exact_mod_cast Nat.factorial_pos k)
    _ = _ := by rw [mul_pow, pow_right_comm]

/-- The grade estimate is uniform over all frozen atoms; the marker
of the latent assignment does not have to be valid or probable. -/
theorem gate_frozen (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (H : Finset V) (β : ℝ) (R : ℕ) {X : ℝ} (hx : intensity J μ v ≤ X)
    (hX : 0 ≤ X) (hsmall : β^2 * X ≤ 1) :
    Frozen μ R β (β^2 * X) (gate J v H) := by
  intro T _ z _ k hk
  let H' := H ∪ T.biUnion fun j => J j (z j)
  have he (A : Finset (Fin m)) (y : Vec Ω) :
      diff (gate J v H) (A \ T) T (keep T z y) =
        1 * diff (gate J v H') (A \ T) ∅ y := by
    rw [one_mul]
    refine sum_congr rfl fun I hI => ?_
    have hi := mem_powerset.mp hI
    have ht : T.biUnion (fun j => J j (keep T z y j)) = T.biUnion (fun j => J j (z j)) :=
      biUnion_congr rfl (fun j hj => congrArg (J j) (if_pos hj))
    have hu : I.biUnion (fun j => J j (keep T z y j)) = I.biUnion (fun j => J j (y j)) :=
      biUnion_congr rfl (fun j hj => congrArg (J j) (if_neg (mem_sdiff.mp (hi hj)).2))
    simp only [gate, RawSpike.unionField, H', empty_union, union_biUnion, ht, hu, union_assoc]
  have hc := ForecastLayers.Dyadic.Branch.Physical.grade_top hμ β 1 R k _ _ T z he
  rw [one_pow, one_mul] at hc
  exact hc.trans ((gate_top J v hμ h1 H' β k hx).trans
    (pow_le_of_le_one (mul_nonneg (sq_nonneg _) hX) hsmall (Nat.ne_of_gt (mem_Icc.mp hk).1)))

end Gate

end CriticalCounting.ForecastSwap.LiftedPulse
