import CritFPTAS.AHPivotData

/-!
# APPROXHYP M1, nodes V3ID, V4LAW, V5: the algebraic identities of `pivots.md` §1

Design: `formalization/reports/APPROXHYP-design.md` §2.6 (V3ID, V4LAW, V5), `reports/V4-interpolation.md`
F4–F6 (verified there numerically). Log: §6.7.

Sources (verbatim):

* (V3) `proof/pivots.md:28–32`: "At the origin it is one. With `c_*=(1−d^{−2})^{−1}`, at `ζ=1` it
  gives `c_* U𝒞(1,x,w)=H(x,w)` (V3). Indeed all pivots are forced vacant by the initial and
  successive transition factors. Their multiplier is `(1−p₀)^{−1}q^{1−t}=q^{−t}/c_*`, and at a vacant
  pivot `Y_s/q=X_{r(s)}`. Repeated addresses are evaluated with the same spin and separate scalar
  normalizations."
* (V4) `proof/pivots.md:34–40`: "For fixed interpolation bits, the first two factors in (V2),
  including the entire product over `i<t`, make a probability density relative to the formal
  stationary chain on the pivot sites. Under this density the joint law of the path spins is
  `a_i=(1−B_{i−1})I_i` (V4), where `I` is a single independent stationary chain as in (R3). … These
  statements prove (V4) by induction, including nonnegativity on histories of positive probability."
* (V5) `proof/pivots.md:42–46`: "On an ordinary side attachment at row `i`, factor its edge indicator
  with its side multiplier as `q^{a_i}ℓ_{y_s}(σ_{r(s)})` on this conditional support. Here
  `y_s=p₀+v'_s+(1−w_s)(1−B_{i−1})(I_i−p₀)` (V5)."

## Main statements (frozen)

* `v3_id` — (V3) as an identity of real polynomials in `(x, w)`, on every history and every
  priority draw: `C(c_* U) · 𝒞(1, x, w) = H(x, w)` (both sides vanish on failed bare paths; at `t = 0`
  both are `1`).
* `v4_law` — (V4) for arbitrary window indicators `B ∈ {0,1}^t` (V4 F5 checked it exhaustively for
  `d ≤ 4`, `R ≤ 3`, `t ≤ 6`; the inductive argument of `pivots.md:38` does not use the window
  structure of `B`): `statLaw(a) · chainDensity(a, B) = P(((1 − B_k) I_k)_k = a)` for `I` the
  stationary chain.
* `v4_density` — the corollary stated in the source: the first two factors are a probability density
  relative to the stationary chain, nonnegative on every configuration.
* `v5_side` — (V5), all eight cases of `(B_{i−1}, I_i, σ_{r(s)}) ∈ {0,1}³`, complex `v'`.

Status: `v5_side` is proved; `v4_density` is proved from `v4_law` with the proved helpers
`statLaw_nonneg`, `chainInit_stationary` (stationarity, `p₀ = p(1−p₀)`), `statLaw_cons`,
`statLaw_sum`; `v3_id` and `v4_law` are proved (proof round 1, design §6.7.2): `v3_id` by the
telescoping `chainDensity_one` at `B ≡ 1` and `cstar_mul_eq`; `v4_law` by the forward
(hidden-Markov) induction `maskFwd_eq` of `pivots.md:38`.
-/

namespace CritFPTAS.AH

open Finset MvPolynomial

/-! ### Helpers for (V3) (proved) -/

/-- (V3) helper: the telescoping product of the transition factors at `B ≡ 1`. -/
theorem chain_telescope {d : ℕ} (hd : 2 ≤ d) (a : ℕ → ℝ) :
    ∀ n : ℕ, (∀ i ≤ n, a i * a i = a i) →
      (1 - a 0) * ∏ k ∈ range n, (1 + (pd d * (1 - a k) - a (k + 1)) / qd d) =
        (qd d)⁻¹ ^ n * ∏ k ∈ range (n + 1), (1 - a k)
  | 0, _ => by simp
  | n + 1, h => by
    have hq : qd d ≠ 0 := (qd_pos hd).ne'
    have hpq := pd_add_qd (d := d) (by omega)
    rw [prod_range_succ, ← mul_assoc, chain_telescope hd a n (fun i hi => h i (by omega)),
      prod_range_succ _ (n + 1), pow_succ]
    have hn := h n (by omega)
    rw [prod_range_succ]
    field_simp
    have : pd d = 1 - qd d := by linarith
    rw [this]
    linear_combination (∏ x ∈ range n, (1 - a x)) * (1 - qd d) * hn


theorem aeval_bitW_one (x : Bool) :
    aeval (R := ℝ) ![(1 : MvPolynomial (Fin 2) ℝ), X 0, X 1] (bitW x) = if x then 1 else 0 := by
  cases x <;> simp [bitW]

theorem winB_true {N R : ℕ} {k : ℕ} (hk : k + R ≤ N) :
    winB R (boolSeq (fun _ : Fin N => true)) k = 1 := by
  unfold winB
  refine Finset.prod_eq_one fun q hq => ?_
  have : k + q < N := by have := Finset.mem_range.1 hq; omega
  simp [boolSeq, this]

theorem cWin_one (d : ℕ) (a B : ℕ → ℝ) (k : ℕ) (hB : B (k + 1) = 1) : cWin d a B k = 1 := by
  unfold cWin; rw [hB]; simp

theorem spinV_idem {V : Type*} [DecidableEq V] (I : Finset V) (v : V) :
    spinV I v * spinV I v = spinV I v := by
  unfold spinV; split_ifs <;> norm_num

/-- (V3) helper: at `B ≡ 1` on `[0, t)` the chain density collapses to
`(1−p₀)⁻¹ q^{1−t} ∏ (1 − a_i)`. -/
theorem chainDensity_one {d : ℕ} (hd : 2 ≤ d) {t : ℕ} (ht : 1 ≤ t) (a B : ℕ → ℝ)
    (ha : ∀ i, a i * a i = a i) (hB : ∀ i < t, B i = 1) :
    chainDensity d t a B = (1 - p0 d)⁻¹ * (qd d)⁻¹ ^ (t - 1) * ∏ i ∈ range t, (1 - a i) := by
  have hp0 : 1 - p0 d ≠ 0 := by have := p0_lt_one (d := d) (by omega); linarith
  unfold chainDensity
  rw [hB 0 (by omega)]
  have hc : ∀ k ∈ range (t - 1), cWin d a B k = 1 := fun k hk =>
    cWin_one d a B k (hB (k + 1) (by have := Finset.mem_range.1 hk; omega))
  rw [Finset.prod_congr rfl (fun k hk => by rw [hc k hk, one_mul])]
  have h1 : (1 + 1 * (p0 d - a 0) / (1 - p0 d)) = (1 - p0 d)⁻¹ * (1 - a 0) := by
    field_simp; ring
  rw [h1, mul_assoc, chain_telescope hd a (t - 1) (fun i _ => ha i), Nat.sub_add_cancel ht]
  ring


theorem aeval_sideFac_one {d : ℕ} (hd : 2 ≤ d) (D E σ : ℝ) :
    aeval (R := ℝ) ![(1 : MvPolynomial (Fin 2) ℝ), X 0, X 1] (sideFac (d := d) 1 0 D E σ) =
      1 + (C (p0 d) + C D * X 0 + C E * X 1) * C ((1 - σ) / qd d - 1) := by
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  have hpq := pd_add_qd (d := d) (by omega)
  have e : (pd d * (1 - 0) - σ) / qd d = (1 - σ) / qd d - 1 := by
    field_simp; linarith
  simp only [sideFac, e, map_add, map_mul, map_one, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
    sub_self, C_0, zero_mul, add_zero, one_mul]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero]
  ring

/-- **(V3)** (`pivots.md:28–32`; V4 F4): `c_* U 𝒞(1, x, w) = H(x, w)` identically, as real
polynomials in `(x, w)`; `ζ ↦ 1`, `x ↦ X 0`, `w ↦ X 1`. -/
theorem v3_id {V : Type*} [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d) (hd : 2 ≤ d)
    (Qd : Quadrature d m) (R : ℕ) (Dp : V → ℝ) (rb bexp : ℕ) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) :
    C (cstar d * P.dampU Dp rb bexp t w) *
        aeval (R := ℝ) ![(1 : MvPolynomial (Fin 2) ℝ), X 0, X 1] (Cpoly P Qd R t w ρ) =
      Hpoly P Qd Dp rb bexp t w ρ := by
  have hcs : cstar d * (1 - p0 d)⁻¹ * qd d = 1 := cstar_mul_eq hd
  have hcs0 : cstar d ≠ 0 := by intro h; rw [h] at hcs; simp at hcs
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hb : (P.bareRun w).isSome := by simp [DirectedProblem.bareRun]
    unfold Cpoly Hpoly
    rw [if_pos rfl, if_pos hb]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, aeval_C,
      MvPolynomial.algebraMap_eq]
    rw [← map_sum, sum_gibbsW P hd, ← C_mul, ← C_mul]
    congr 1
    field_simp
  by_cases hw : (P.bareRun w).isSome
  swap
  · simp [Cpoly, Hpoly, hw, ht.ne']
  unfold Cpoly Hpoly
  rw [if_neg ht.ne', if_pos hw, if_pos hw]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul (aeval (R := ℝ) ![(1 : MvPolynomial (Fin 2) ℝ), X 0, X 1]),
    map_sum (aeval (R := ℝ) ![(1 : MvPolynomial (Fin 2) ℝ), X 0, X 1]),
    Finset.sum_eq_single (fun _ => true)]
  rotate_left
  · intro b _ hb
    obtain ⟨q, hq⟩ : ∃ q, b q = false := by
      by_contra h
      exact hb (funext fun q => by simpa using (not_exists.1 h) q)
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ q) (by rw [aeval_bitW_one, hq]; rfl),
      zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  simp only [map_mul, map_prod, aeval_bitW_one, if_true, Finset.prod_const_one, one_mul]
  -- the window indicators are one
  set B1 := winB R (boolSeq (fun _ : Fin (t + R) => true)) with hB1
  have hB1k : ∀ k : ℕ, k < t → B1 k = 1 := fun k hk => winB_true (by omega)
  set a : ℕ → ℝ := fun i => if h : i < t then spinV I (pivAt P w ⟨i, h⟩) else 0 with ha
  have haa : ∀ i, a i * a i = a i := by
    intro i; simp only [ha]; split_ifs
    · exact spinV_idem _ _
    · simp
  have hcd := chainDensity_one hd ht a B1 haa hB1k
  have hprod : ∏ i ∈ range t, (1 - a i) = ∏ k : Fin t, (1 - spinV I (pivAt P w k)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [ha, k.isLt]
  rw [cIntegrand]
  simp only [map_mul, map_prod, aeval_C, MvPolynomial.algebraMap_eq]
  rw [← hB1, ← ha, hcd, hprod]
  by_cases hall : ∀ k : Fin t, spinV I (pivAt P w k) = 0
  · have h1 : ∏ k : Fin t, (1 - spinV I (pivAt P w k)) = 1 :=
      Finset.prod_eq_one fun k _ => by rw [hall k, sub_zero]
    have hside : ∀ k : Fin t, ∀ s ∈ sideSlots (letterAt w k),
        aeval (R := ℝ) ![(1 : MvPolynomial (Fin 2) ℝ), X 0, X 1]
          (sideFac (d := d) (B1 k) (spinV I (pivAt P w k)) (Qd.node (ρ (Fin.rev k)) - p0 d)
            (markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k))) (spinO I (slotAt P w k s))) =
        1 + (C (p0 d) + C (Qd.node (ρ (Fin.rev k)) - p0 d) * X 0 +
            C (markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k))) * X 1) *
          C (Xsp (d := d) I (slotAt P w k s)) := by
      intro k s _
      rw [hB1k k k.isLt, hall k, aeval_sideFac_one hd]
      rfl
    rw [Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl (hside k), h1, mul_one,
      ← map_prod C (fun x => 1 - spinV I (pivAt P w x)), h1, map_one, mul_one]
    have e : cstar d * (1 - p0 d)⁻¹ = (qd d)⁻¹ := by
      field_simp at hcs ⊢; linarith
    have hpow : (qd d)⁻¹ ^ t = (qd d)⁻¹ ^ (t - 1) * (qd d)⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel ht]
    have key : cstar d * P.dampU Dp rb bexp t w * (gibbsW P I * ((1 - p0 d)⁻¹ * (qd d)⁻¹ ^ (t - 1))) =
        P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t * gibbsW P I := by
      rw [hpow, ← e]; ring
    simp only [← mul_assoc]
    rw [← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_mul]
    congr 2
    rw [← key]; ring
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hk1 : spinV I (pivAt P w k) = 1 := by
      unfold spinV at hk ⊢; split_ifs at hk ⊢ <;> simp_all
    have h0 : ∏ k : Fin t, (1 - spinV I (pivAt P w k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk1, sub_self])
    rw [h0, ← map_prod C (fun x => 1 - spinV I (pivAt P w x)), h0]
    simp

/-! ### Helpers for (V4) (proved): the forward (hidden-Markov) induction of `pivots.md:38` -/

/-- `0/1` as a real number. -/
def b2r (x : Bool) : ℝ := if x then 1 else 0

theorem b2r_idem (x : Bool) : b2r x * b2r x = b2r x := by cases x <;> simp [b2r]

/-- Extension of a finite Boolean sequence by `false`. -/
def extB {t : ℕ} (a : Fin t → Bool) : ℕ → Bool := fun i => if h : i < t then a ⟨i, h⟩ else false

theorem extB_coe {t : ℕ} (a : Fin t → Bool) (k : Fin t) : extB a k = a k := by
  unfold extB; rw [dif_pos k.isLt]

theorem boolSeq_eq_b2r {t : ℕ} (a : Fin t → Bool) : boolSeq a = fun i => b2r (extB a i) := by
  funext i; unfold boolSeq b2r extB; split_ifs <;> simp_all

/-- The tail sum of (V1) at the transition `k → k+1`, without the factor `1 − B(k+1)`. -/
noncomputable def winS (d : ℕ) (a B : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ range k, (-(pd d)) ^ (k - r) * (a r - p0 d) * (1 - B r) * ∏ j ∈ Ioc r k, B j

/-- The posterior occupation of the hidden site `k` given the masked sites `0, …, k` (V4
induction): `a_k` at an unmasked site, `p₀ + Σ_r (−p)^{k−r}(a_r − p₀) …` at a masked one. -/
noncomputable def postP (d : ℕ) (a B : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - B k) * a k + B k * (p0 d + winS d a B k)

theorem cWin_eq_winS (d : ℕ) (a B : ℕ → ℝ) (k : ℕ) :
    cWin d a B k = B (k + 1) + (1 - B (k + 1)) * (p0 d * B k + winS d a B k) := by
  unfold cWin winS
  rw [← Finset.sum_mul]
  ring

theorem winS_succ (d : ℕ) (a B : ℕ → ℝ) (k : ℕ) :
    winS d a B (k + 1) = B (k + 1) * (-(pd d)) * (winS d a B k + (a k - p0 d) * (1 - B k)) := by
  unfold winS
  rw [Finset.sum_range_succ, Nat.Ioc_succ_singleton, Finset.prod_singleton,
    Nat.add_sub_cancel_left, pow_one, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ k := (Finset.mem_range.1 hr).le
    rw [Finset.prod_Ioc_succ_top hr', show k + 1 - r = (k - r) + 1 by omega, pow_succ]
    ring
  · ring

theorem winS_idem (d : ℕ) (a B : ℕ → ℝ) (k : ℕ) (hB : B k * B k = B k) :
    B k * winS d a B k = winS d a B k := by
  unfold winS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hk : k ∈ Ioc r k := Finset.mem_Ioc.2 ⟨Finset.mem_range.1 hr, le_rfl⟩
  rw [← Finset.mul_prod_erase _ _ hk]
  linear_combination ((-(pd d)) ^ (k - r) * (a r - p0 d) * (1 - B r) *
    ∏ x ∈ (Ioc r k).erase k, B x) * hB

/-- The posterior update at a masked site: `π' = p(1 − π)` (the one-step stationary chain). -/
theorem postP_succ (d : ℕ) (hd : 2 ≤ d) (a B : ℕ → ℝ) (k : ℕ) (hB : B k * B k = B k)
    (hB' : B (k + 1) * B (k + 1) = B (k + 1)) :
    postP d a B (k + 1) = (1 - B (k + 1)) * a (k + 1) +
      B (k + 1) * (pd d * (1 - postP d a B k)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : p0 d = pd d * (1 - p0 d) := by
    unfold p0 pd; field_simp; ring
  have hS := winS_idem d a B k hB
  unfold postP
  rw [winS_succ]
  linear_combination B (k + 1) * hp0 + B (k + 1) * pd d * hS +
    (-(pd d) * (winS d a B k + (a k - p0 d) * (1 - B k))) * hB'

/-- The one-step identity of the (V4) induction, on all Boolean cases. -/
theorem v4_step_identity {d : ℕ} (hd : 2 ≤ d) (β α β' x z : Bool) (Pa S : ℝ)
    (hS : b2r β * S = S) (hPa : β = true → α = true → Pa = 0) :
    (if x = (!β' && z) then (1 : ℝ) else 0) *
        ∑ u : Bool, Pa * (if u then (1 - b2r β) * b2r α + b2r β * (p0 d + S)
          else 1 - ((1 - b2r β) * b2r α + b2r β * (p0 d + S))) * chainTrans d u z =
      Pa * chainTrans d α x *
        (1 + (b2r β' + (1 - b2r β') * (p0 d * b2r β + S)) *
          (pd d * (1 - b2r α) - b2r x) / qd d) *
        (if z then (1 - b2r β') * b2r x +
            b2r β' * (pd d * (1 - ((1 - b2r β) * b2r α + b2r β * (p0 d + S))))
          else 1 - ((1 - b2r β') * b2r x +
            b2r β' * (pd d * (1 - ((1 - b2r β) * b2r α + b2r β * (p0 d + S)))))) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) ≠ 0 := by linarith
  have h2 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [Fintype.sum_bool]
  cases β
  · have hS0 : S = 0 := by simpa [b2r] using hS.symm
    subst hS0
    cases α <;> cases β' <;> cases x <;> cases z <;>
      simp only [b2r, chainTrans, pd, qd, p0, Bool.not_true, Bool.not_false, Bool.true_and,
        Bool.false_and, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;> field_simp <;> ring
  · cases α
    · cases β' <;> cases x <;> cases z <;>
        simp only [b2r, chainTrans, pd, qd, p0, Bool.not_true, Bool.not_false, Bool.true_and,
          Bool.false_and, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;> field_simp <;> ring
    · rw [hPa rfl rfl]; simp


/-- The one-step identity in the form used by the induction. -/
theorem v4_step {d : ℕ} (hd : 2 ≤ d) (β α β' x z : Bool) (Pa S π π' c : ℝ)
    (hS : b2r β * S = S) (hPa : β = true → α = true → Pa = 0)
    (hπ : π = (1 - b2r β) * b2r α + b2r β * (p0 d + S))
    (hπ' : π' = (1 - b2r β') * b2r x + b2r β' * (pd d * (1 - π)))
    (hc : c = b2r β' + (1 - b2r β') * (p0 d * b2r β + S)) :
    (if x = (!β' && z) then (1 : ℝ) else 0) *
        ∑ u : Bool, Pa * (if u then π else 1 - π) * chainTrans d u z =
      Pa * chainTrans d α x * (1 + c * (pd d * (1 - b2r α) - b2r x) / qd d) *
        (if z then π' else 1 - π') := by
  subst hπ' hc hπ
  exact v4_step_identity hd β α β' x z Pa S hS hPa

/-- The base identity of the (V4) induction (one site), on all Boolean cases. -/
theorem v4_base_identity {d : ℕ} (hd : 2 ≤ d) (β α z : Bool) :
    (if α = (!β && z) then chainInit d z else 0) =
      chainInit d α * (1 + b2r β * (p0 d - b2r α) / (1 - p0 d)) *
        (if z then (1 - b2r β) * b2r α + b2r β * (p0 d + 0)
          else 1 - ((1 - b2r β) * b2r α + b2r β * (p0 d + 0))) := by
  have h4 : 1 - p0 d ≠ 0 := by have := p0_lt_one (d := d) (by omega); linarith
  cases β <;> cases α <;> cases z <;>
    simp only [b2r, chainInit, Bool.not_true, Bool.not_false, Bool.true_and,
      Bool.false_and, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;>
    field_simp <;> ring

/-- `statLaw` along `Fin.snoc`. -/
theorem statLaw_snoc (d t : ℕ) (I : Fin (t + 1) → Bool) (y : Bool) :
    statLaw d (t + 2) (Fin.snoc I y) = statLaw d (t + 1) I * chainTrans d (I (Fin.last t)) y := by
  simp only [statLaw]
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc I y : Fin (t + 2) → Bool) 0 = I 0 := by
    rw [show (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc from rfl, Fin.snoc_castSucc]
  rw [h0, mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

/-- The forward variable of the (V4) induction: the joint law of the masked stationary chain on the
sites `0, …, t` and of the last hidden site. -/
noncomputable def maskFwd (d t : ℕ) (Bs A : ℕ → Bool) (z : Bool) : ℝ :=
  ∑ I : Fin (t + 1) → Bool,
    if (∀ k : Fin (t + 1), A k = (!Bs k && I k)) ∧ I (Fin.last t) = z then statLaw d (t + 1) I
    else 0

theorem chainDensity_succ (d t : ℕ) (a B : ℕ → ℝ) :
    chainDensity d (t + 2) a B = chainDensity d (t + 1) a B *
      (1 + cWin d a B t * (pd d * (1 - a t) - a (t + 1)) / qd d) := by
  unfold chainDensity
  rw [show t + 2 - 1 = t + 1 by omega, show t + 1 - 1 = t by omega, Finset.prod_range_succ]
  ring

theorem maskFwd_eq {d : ℕ} (hd : 2 ≤ d) (Bs A : ℕ → Bool) : ∀ (t : ℕ) (z : Bool),
    maskFwd d t Bs A z = statLaw d (t + 1) (fun k => A k) *
      chainDensity d (t + 1) (fun i => b2r (A i)) (fun i => b2r (Bs i)) *
      (if z then postP d (fun i => b2r (A i)) (fun i => b2r (Bs i)) t
        else 1 - postP d (fun i => b2r (A i)) (fun i => b2r (Bs i)) t)
  | 0, z => by
    unfold maskFwd
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun y => if A 0 = (!Bs 0 && y) ∧ y = z then chainInit d y else 0)]
    · rw [Fintype.sum_bool]
      have hb := v4_base_identity hd (Bs 0) (A 0) z
      simp only [statLaw, chainDensity, postP, winS, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one, Finset.range_zero, Finset.sum_empty, zero_tsub, Nat.add_sub_cancel,
        Fin.val_zero] at hb ⊢
      rw [← hb]
      cases z <;> simp
    · intro I
      simp only [Equiv.funUnique_apply, statLaw, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      have hI : ∀ k : Fin 1, I k = I default := fun k => by rw [Subsingleton.elim k default]
      have hc : (∀ k : Fin (0 + 1), A k = (!Bs k && I default)) ↔ A 0 = (!Bs 0 && I default) :=
        ⟨fun h => h 0, fun h k => by obtain rfl : k = 0 := Fin.fin_one_eq_zero k; exact h⟩
      simp only [hI, hc]
  | t + 1, z => by
    have IH := maskFwd_eq hd Bs A t
    set Pa := statLaw d (t + 1) (fun k => A k) *
      chainDensity d (t + 1) (fun i => b2r (A i)) (fun i => b2r (Bs i)) with hPa
    set π := postP d (fun i => b2r (A i)) (fun i => b2r (Bs i)) t with hπ
    -- the recursion of the forward variable
    have hrec : maskFwd d (t + 1) Bs A z = (if A (t + 1) = (!Bs (t + 1) && z) then (1 : ℝ) else 0) *
        ∑ u : Bool, maskFwd d t Bs A u * chainTrans d u z := by
      unfold maskFwd
      rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool) (fun p => if (∀ k : Fin (t + 2),
        A k = (!Bs k && (Fin.snoc p.2 p.1 : Fin (t + 2) → Bool) k)) ∧
          (Fin.snoc p.2 p.1 : Fin (t + 2) → Bool) (Fin.last (t + 1)) = z then
          statLaw d (t + 2) (Fin.snoc p.2 p.1) else 0) _ (fun p => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I0 _ => ?_
      have hcond : ∀ y, (∀ k : Fin (t + 2), A k = (!Bs k && (Fin.snoc I0 y : Fin (t + 2) → Bool) k))
          ↔ (∀ k : Fin (t + 1), A k = (!Bs k && I0 k)) ∧ A (t + 1) = (!Bs (t + 1) && y) := by
        intro y
        rw [Fin.forall_fin_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      simp only [hcond, Fin.snoc_last, statLaw_snoc]
      rw [Fintype.sum_bool, Fintype.sum_bool]
      by_cases hc : ∀ k : Fin (t + 1), A k = (!Bs k && I0 k)
      · cases I0 (Fin.last t) <;> cases z <;> simp [hc]
      · simp [hc]
    rw [hrec]
    simp_rw [IH]
    have hA : (fun k : Fin (t + 2) => A k) = Fin.snoc (fun k : Fin (t + 1) => A k) (A (t + 1)) := by
      funext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
    have hS : b2r (Bs t) * winS d (fun i => b2r (A i)) (fun i => b2r (Bs i)) t =
        winS d (fun i => b2r (A i)) (fun i => b2r (Bs i)) t :=
      winS_idem d _ (fun i => b2r (Bs i)) t (b2r_idem _)
    have hPa0 : Bs t = true → A t = true → Pa = 0 := by
      intro hB hA'
      have h0 : ∀ u, maskFwd d t Bs A u = 0 := by
        intro u
        unfold maskFwd
        refine Finset.sum_eq_zero fun I _ => if_neg ?_
        rintro ⟨h, -⟩
        have := h (Fin.last t)
        simp [hB, hA'] at this
      have h1 := IH true
      have h2 := IH false
      rw [h0] at h1 h2
      simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
      linear_combination -h1 - h2
    rw [hA, statLaw_snoc, chainDensity_succ,
      postP_succ d hd _ _ t (b2r_idem _) (b2r_idem _)]
    rw [v4_step hd (Bs t) (A t) (Bs (t + 1)) (A (t + 1)) z Pa _ π _ _ hS hPa0 rfl rfl
      (cWin_eq_winS d (fun i => b2r (A i)) (fun i => b2r (Bs i)) t)]
    simp only [Fin.val_last, hPa]
    ring

/-- **(V4)** (`pivots.md:34–40`; V4 F5): for any window indicators `B` and any pivot configuration
`a`, the stationary-chain law of `a` times the density of the first two factors of (V2) equals the
probability that the masked stationary chain `((1 − B_k) I_k)_k` equals `a`. -/
theorem v4_law {d : ℕ} (hd : 2 ≤ d) {t : ℕ} (B a : Fin t → Bool) :
    statLaw d t a * chainDensity d t (boolSeq a) (boolSeq B) =
      ∑ I : Fin t → Bool, if (∀ k, a k = (!B k && I k)) then statLaw d t I else 0 := by
  cases t with
  | zero => simp [statLaw, chainDensity, boolSeq]
  | succ n =>
    have hext : ∀ (f : Fin (n + 1) → Bool), (fun k : Fin (n + 1) => extB f k) = f := by
      intro f; funext k; exact extB_coe f k
    have hsum : (∑ I : Fin (n + 1) → Bool, if (∀ k, a k = (!B k && I k)) then statLaw d (n + 1) I
        else 0) = maskFwd d n (extB B) (extB a) true + maskFwd d n (extB B) (extB a) false := by
      unfold maskFwd
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hc : (∀ k : Fin (n + 1), extB a k = (!extB B k && I k)) ↔
          (∀ k, a k = (!B k && I k)) := by
        simp only [extB_coe]
      simp only [hc]
      cases I (Fin.last n) <;> simp
    rw [hsum, maskFwd_eq hd, maskFwd_eq hd, hext, boolSeq_eq_b2r, boolSeq_eq_b2r]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring

/-! ### The formal stationary chain is a probability law (proved helpers) -/

theorem chainInit_nonneg {d : ℕ} (hd : 2 ≤ d) (x : Bool) : 0 ≤ chainInit d x := by
  have h1 := p0_lt_one (d := d) (by omega)
  have h0 := p0_pos d
  unfold chainInit; split_ifs <;> linarith

theorem chainTrans_nonneg {d : ℕ} (hd : 2 ≤ d) (x y : Bool) : 0 ≤ chainTrans d x y := by
  have hq := (qd_pos hd).le
  have hp : 0 ≤ pd d := by unfold pd; positivity
  unfold chainTrans; split_ifs <;> linarith

theorem statLaw_nonneg {d : ℕ} (hd : 2 ≤ d) : ∀ (t : ℕ) (a : Fin t → Bool), 0 ≤ statLaw d t a
  | 0, _ => by simp [statLaw]
  | t + 1, a => by
    unfold statLaw
    exact mul_nonneg (chainInit_nonneg hd _)
      (Finset.prod_nonneg fun k _ => chainTrans_nonneg hd _ _)

/-- Stationarity of the formal chain: `Σ_x init(x) trans(x, y) = init(y)`. -/
theorem chainInit_stationary {d : ℕ} (hd : 2 ≤ d) (y : Bool) :
    ∑ x : Bool, chainInit d x * chainTrans d x y = chainInit d y := by
  have hpq := pd_add_qd (d := d) (by omega)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : p0 d = pd d * (1 - p0 d) := by
    unfold p0 pd; field_simp; ring
  rw [Fintype.sum_bool]
  cases y <;> simp only [chainInit, chainTrans, if_true, if_false, Bool.false_eq_true]
  · linear_combination hp0 + (1 - p0 d) * hpq
  · linear_combination -hp0

theorem statLaw_cons {d : ℕ} (t : ℕ) (x : Bool) (a : Fin (t + 1) → Bool) :
    statLaw d (t + 2) (Fin.cons x a) =
      chainInit d x * chainTrans d x (a 0) * ∏ k : Fin t, chainTrans d (a k.castSucc) (a k.succ) := by
  simp only [statLaw]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_succ]
  rw [show (Fin.cons x a : Fin (t + 2) → Bool) 1 = a 0 from rfl, mul_assoc]
  congr 2

theorem statLaw_sum {d : ℕ} (hd : 2 ≤ d) : ∀ t : ℕ, ∑ a : Fin t → Bool, statLaw d t a = 1
  | 0 => by simp [statLaw]
  | 1 => by
    have h1 := p0_lt_one (d := d) (by omega)
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun x => chainInit d x)
      (fun a => by simp [statLaw])]
    simp [chainInit]
  | t + 2 => by
    rw [← statLaw_sum hd (t + 1)]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => statLaw d (t + 2)
      (Fin.cons p.1 p.2)) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [statLaw_cons]
    rw [← Finset.sum_mul, chainInit_stationary hd]
    rfl
/-- **(V4), density form** (`pivots.md:34`, "make a probability density relative to the formal
stationary chain", and `:40`, "including nonnegativity"). -/
theorem v4_density {d : ℕ} (hd : 2 ≤ d) {t : ℕ} (B : Fin t → Bool) :
    (∀ a : Fin t → Bool, 0 ≤ statLaw d t a * chainDensity d t (boolSeq a) (boolSeq B)) ∧
      ∑ a : Fin t → Bool, statLaw d t a * chainDensity d t (boolSeq a) (boolSeq B) = 1 := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [v4_law hd B a]
    exact Finset.sum_nonneg fun I _ => by
      split_ifs
      · exact statLaw_nonneg hd t I
      · exact le_rfl
  · simp_rw [v4_law hd B]
    rw [Finset.sum_comm, ← statLaw_sum hd t]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp_rw [← funext_iff]
    rw [Finset.sum_ite_eq' Finset.univ (fun k => !B k && I k) (fun _ => statLaw d t I)]
    simp


/-- `0/1` as a complex number. -/
def b2c (x : Bool) : ℂ := if x then 1 else 0

/-- **(V5)** (`pivots.md:42–46`; V4 F6): with `a = (1 − B) I` (the conditional support of (V4)),
`w' = v'/(1−p₀)` and `y = p₀ + v' + (1 − w')(1 − B)(I − p₀)`, the edge indicator `1 − aσ` times the
slot factor of (V2) equals `q^a ℓ_y(σ)`, `ℓ_y(σ) = 1 + y X(σ)`, `X(σ) = (1−σ)/q − 1`. -/
theorem v5_side {d : ℕ} (hd : 2 ≤ d) (B I σ : Bool) (v : ℂ) :
    (1 - b2c (!B && I) * b2c σ) *
        (1 + (b2c B * ((p0 d : ℂ) + v) + (1 - b2c B) * (v / (1 - (p0 d : ℂ)))) *
          (((pd d : ℂ) * (1 - b2c (!B && I)) - b2c σ) / (qd d : ℂ))) =
      (qd d : ℂ) ^ (if (!B && I) then 1 else 0) *
        (1 + ((p0 d : ℂ) + v + (1 - v / (1 - (p0 d : ℂ))) * (1 - b2c B) * (b2c I - (p0 d : ℂ))) *
          ((1 - b2c σ) / (qd d : ℂ) - 1)) := by
  have hq : (qd d : ℂ) ≠ 0 := by exact_mod_cast (qd_pos hd).ne'
  have hp0 : (1 - (p0 d : ℂ)) ≠ 0 := by
    have := p0_lt_one (d := d) (by omega)
    intro h
    have h' : ((1 - p0 d : ℝ) : ℂ) = 0 := by push_cast; exact h
    have : (1 - p0 d : ℝ) = 0 := by exact_mod_cast h'
    linarith
  have hpq : (pd d : ℂ) = 1 - (qd d : ℂ) := by
    have := pd_add_qd (d := d) (by omega)
    have h2 : (pd d : ℂ) + (qd d : ℂ) = 1 := by exact_mod_cast this
    linear_combination h2
  cases B <;> cases I <;> cases σ <;> simp only [b2c, Bool.not_false, Bool.not_true,
    Bool.true_and, Bool.false_and, if_true, if_false, Bool.false_eq_true] <;>
    field_simp <;> rw [hpq] at * <;> ring_nf

end CritFPTAS.AH
