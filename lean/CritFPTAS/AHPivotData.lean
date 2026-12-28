import CritFPTAS.AHAug
import CritFPTAS.AHBias
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# APPROXHYP M1, nodes D3 (H) and D4 (𝒞): the polynomials of (I1) and (V1)–(V2)

Design: `formalization/reports/APPROXHYP-design.md` §1.2 S1, §2.5 D3–D4, §2.6, §5 item 2. Log: §6.7.

Sources (verbatim):

* `proof/interpolation.md:16–22`: "Let `P` denote the set of departed vertices. For any site `r` put
  `X_r=(1−σ_r)/q−1`, using `σ_r=0` on a dummy, and put `ℓ_a(σ_r)=1+aX_r`. Define
  `H(x,w)=U q^{−t} E_G[1_{σ_P=0} ∏_i ℓ_{u_i(x,w)}(σ_{r(i)})]` (I1). Use zero on failed bare paths. On
  a live path `H(1,1)=UA`, since forcing a vacancy twice leaves the same constraint, with both factors
  of `1/q` retained."
* `proof/pivots.md:3–8`: "Use a bare simple path with `t≥1` departed pivots `v_1,…,v_t`, activity
  `λ=λ_c` and original Gibbs spins `σ`. Let `a_i=σ_{v_i}`. Each unselected forward slot `s` has a
  separate index even at a defect, an owner `k(s)=i` and a spin address `r(s)` with spin zero for a
  dummy. Put `F_i=p(1−a_i)−a_{i+1}` (`1≤i<t`), `Y_s=p(1−a_{k(s)})−σ_{r(s)}`, `p=1/d`, `q=1−p`. Use
  `p₀=1/(d+1)`, `v'_s=xD_s+wE_s`, `w_s=v'_s/(1−p₀)` for the directions in (I1)."
* `proof/pivots.md:12–19`: "Introduce an independent family of raw bits with parameter `ζ` on the
  integers from `1−R` through `t−1`, and let `B_i` indicate all ones on the window `[i−R+1,i]`. This
  includes `B_0`. The integer `R` is a large fixed constant. Set
  `c_i=B_i+(1−B_i)p₀B_{i−1}+Σ_{r=1}^{i−1}(−p)^{i−r}(a_r−p₀)(1−B_{r−1})(∏_{j=r}^{i−1}B_j)(1−B_i)` (V1).
  Use the following polynomial, averaging over the original Gibbs spins and these new bits, with
  complex `ζ` interpreted by the polynomial rule."
* `proof/pivots.md:20–27`: "`𝒞(ζ,x,w)=E[(1+B_0(p₀−a_1)/(1−p₀)) ∏_{i<t}(1+c_iF_i/q)
  ∏_s(1+[B_{k(s)−1}(p₀+v'_s)+(1−B_{k(s)−1})w_s]Y_s/q)]` (V2)."
* `proof/pivots.md:111`: "The empty path uses the scalar one."
* `proof/algorithm.md:9`: "Ignoring the deletions of earlier neighbors gives the bare path
  experiment. We stop a bare path at its first missing or repeated arrival."

## Indexing (all definitions)

Lean words list the most recent letter first.  Here **chronological** indices are used:
`k : Fin t` is the `k`-th departure (`k = 0` the root departure), i.e. the source's pivot `v_{k+1}`,
with Lean departure index `Fin.rev k`, letter `w (Fin.rev k)` and priority node `ρ (Fin.rev k)`.
The bare state before that departure is `bareRun` of the prefix `stepHist t w (Fin.rev k)` (of length
`k`).  In this indexing (checked exhaustively in exact arithmetic for `d ≤ 4`, `t ≤ 6`, design §6.7):

* source `a_i ↦ a k` with `k = i − 1`; source `B_i ↦ B i` (same index, `0 ≤ i ≤ t−1`);
* source `c_i` (the transition `i → i+1`) `↦ cWin d a B (i − 1)`, so
  `cWin d a B k = B(k+1) + (1−B(k+1)) p₀ B k + Σ_{r<k} (−p)^{k−r}(a r − p₀)(1 − B r)(∏_{r<j≤k} B j)(1−B(k+1))`;
* source `F_i ↦ p(1 − a k) − a(k+1)`; the slot factor of the owner `k(s) = i` uses `B_{i−1} ↦ B k`.
* Raw bits: the source positions `1−R, …, t−1` are the indices `0, …, t+R−2` of `b : Fin (t+R) → Bool`
  (`B k = ∏_{q<R} b(k+q)`); the last index `t+R−1` is never read, and its Bernoulli(`ζ`) average is
  `ζ + (1 − ζ) = 1` as a polynomial, so the extra bit changes nothing.

## Definitions (sorry-free)

* Generic (graph-free): `cWin` (V1), `chainDensity` (the first two factors of (V2)), `boolSeq`,
  `winB`, the formal stationary chain `chainInit`, `chainTrans`, `statLaw`.
* Bare departure data: `bareAt`, `pivAt`, `slotAt`, `letterAt`, `sideSlots` (the `d−1` unselected
  forward slots, dummies included); spins `spinV`, `spinO` (dummy `= 0`), `Xsp` (`X_r`), Gibbs weights
  `gibbsW I = λ_c^{|I|}/Z(G[S])` over `indepSets P.G P.S`.
* `Hpoly P Qd Dp rb bexp t w ρ : MvPolynomial (Fin 2) ℝ` — `H(x,w)` of (I1), variables `x = X 0`,
  `w = X 1`; `0` on failed bare paths.
* `Cpoly P Qd R t w ρ : MvPolynomial (Fin 3) ℝ` — `𝒞(ζ,x,w)` of (V2), variables `ζ = X 0`,
  `x = X 1`, `w = X 2`, the bits averaged by the polynomial rule (multilinear extension); `0` on failed
  bare paths; at `t = 0` the constant `c_*⁻¹` (so that `c_* U 𝒞 = 1`, "the empty path uses the scalar
  one").
* `evalC2`, `evalC3` (evaluation at complex points), `monoIdx` (the exponent of `ζ^a x^b w^e`).

## Main statements (frozen)

* `Hpoly_eval_one_one` (D3, `interpolation.md:22`): `H(1,1) = UA` on live paths.
* `Cpoly_eval_zero` (D4, `pivots.md:28`, "At the origin it is one"), for `R ≥ 1`, `t ≥ 1` (proved).

Proved helpers: `sum_gibbsW`, `winB_false`, `cWin_zero`, `chainDensity_zero`.

`Hpoly_eval_one_one` is proved (proof round 1, design §6.7.2) by the run induction
`prod_factor_one` (each departure contributes `q^{−i}` and the vacancy of its pivot and earlier slots,
`step_factor_one`; `S ∖ R` is the union of these, via `step_eq_some`, `live_bare`), the bridge
`sum_gibbsW_indicator` (`Σ_I gibbsW I · 1{E I} = hardcoreProb`), and `Aw_eq_gibbs` (FT-1).  The
earlier-slot count reuses `AHGibbs.card_filter_lt_fin`.
-/

namespace CritFPTAS.AH

open Finset MvPolynomial

/-! ## Generic pieces (graph-free) -/

section Generic

variable (d : ℕ)

/-- **(V1)** in chronological indexing: the window coefficient of the transition `k → k+1`
(source `c_{k+1}`). -/
noncomputable def cWin (a B : ℕ → ℝ) (k : ℕ) : ℝ :=
  B (k + 1) + (1 - B (k + 1)) * p0 d * B k +
    ∑ r ∈ range k, (-(pd d)) ^ (k - r) * (a r - p0 d) * (1 - B r) * (∏ j ∈ Ioc r k, B j) *
      (1 - B (k + 1))

/-- **The first two factors of (V2)** (`pivots.md:22–23`), chronological indexing:
`(1 + B_0(p₀ − a_1)/(1−p₀)) ∏_{i<t} (1 + c_i F_i/q)`. -/
noncomputable def chainDensity (t : ℕ) (a B : ℕ → ℝ) : ℝ :=
  (1 + B 0 * (p0 d - a 0) / (1 - p0 d)) *
    ∏ k ∈ range (t - 1), (1 + cWin d a B k * (pd d * (1 - a k) - a (k + 1)) / qd d)

/-- A finite `0/1` sequence as a real sequence on `ℕ` (`0` beyond its length). -/
def boolSeq {t : ℕ} (a : Fin t → Bool) : ℕ → ℝ :=
  fun i => if h : i < t then (if a ⟨i, h⟩ then 1 else 0) else 0

/-- Window indicators `B_k = ∏_{q<R} bit(k+q)` (`pivots.md:12`: all ones on `[k−R+1, k]` in source
positions, `[k, k+R)` in bit indices). -/
noncomputable def winB (R : ℕ) (bits : ℕ → ℝ) (k : ℕ) : ℝ := ∏ q ∈ range R, bits (k + q)

/-- The formal stationary chain on the pivots (`pivots.md:34`, (R3)): initial occupation `p₀`. -/
noncomputable def chainInit (x : Bool) : ℝ := if x then p0 d else 1 - p0 d

/-- The formal stationary chain: an occupied site is followed by a vacancy, a vacancy by an
occupation with probability `p`. -/
noncomputable def chainTrans (x y : Bool) : ℝ :=
  if x then (if y then 0 else 1) else (if y then pd d else qd d)

/-- The law of the formal stationary chain on `t` pivot sites. -/
noncomputable def statLaw : (t : ℕ) → (Fin t → Bool) → ℝ
  | 0, _ => 1
  | t + 1, a => chainInit d (a 0) * ∏ k : Fin t, chainTrans d (a k.castSucc) (a k.succ)

end Generic

/-! ## Bare departure data, spins and Gibbs weights -/

section Path

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The bare state before the chronological departure `k` (`k = 0` the root departure). -/
def bareAt {t : ℕ} (w : Word d t) (k : Fin t) : Option (BareState V) :=
  P.bareRun (stepHist t w (Fin.rev k)).2

/-- The departed pivot `v_{k+1}` (the root on a failed prefix, never read there). -/
def pivAt {t : ℕ} (w : Word d t) (k : Fin t) : V :=
  match bareAt P w k with
  | some bs => bs.cur
  | none => P.root

/-- The spin address `r(s)` of the forward slot `s` at the chronological departure `k`
(`none` = dummy). -/
def slotAt {t : ℕ} (w : Word d t) (k : Fin t) (s : Fin d) : Option V :=
  match bareAt P w k with
  | some bs => P.slots bs.cur bs.pred s
  | none => none

/-- The raw letter of the chronological departure `k`. -/
def letterAt {t : ℕ} (w : Word d t) (k : Fin t) : Letter d := w (Fin.rev k)

/-- The `d − 1` unselected forward slots at a departure with letter `ℓ` (dummies included). -/
def sideSlots (ℓ : Letter d) : Finset (Fin d) := univ.filter (fun s => s ≠ ℓ.1 ℓ.2)

/-- The spin `σ_v` of `v` in the configuration (independent set) `I`. -/
def spinV (I : Finset V) (v : V) : ℝ := if v ∈ I then 1 else 0

/-- The spin at an address (`σ = 0` on a dummy). -/
def spinO (I : Finset V) : Option V → ℝ
  | none => 0
  | some v => spinV I v

/-- `X_r = (1 − σ_r)/q − 1` (`interpolation.md:17`). -/
noncomputable def Xsp (I : Finset V) (o : Option V) : ℝ := (1 - spinO I o) / qd d - 1

/-- The hard-core Gibbs weight `λ_c^{|I|}/Z(G[S])` of an independent set `I ⊆ S`. -/
noncomputable def gibbsW (I : Finset V) : ℝ := lamc d ^ I.card / Z P.G (lamc d) P.S

/-- **`H(x,w)` of (I1)** (`interpolation.md:19–22`), as a real polynomial in `x = X 0`, `w = X 1`:
`U q^{−t} Σ_I gibbsW(I) 1{σ_P = 0} ∏_{departures k} ∏_{unselected slots s}
(1 + (p₀ + x D + w E) X_{r(s)})`, `D = ρ_k − p₀`, `E = M_s − ρ_k`; zero on failed bare paths. -/
noncomputable def Hpoly {m : ℕ} (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp : ℕ) :
    (t : ℕ) → Word d t → (Fin t → Fin m) → MvPolynomial (Fin 2) ℝ :=
  fun t w ρ =>
    if (P.bareRun w).isSome then
      C (P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t) *
        ∑ I ∈ indepSets P.G P.S,
          C (gibbsW P I * ∏ k : Fin t, (1 - spinV I (pivAt P w k))) *
            ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
              (1 + (C (p0 d) + C (Qd.node (ρ (Fin.rev k)) - p0 d) * X 0 +
                  C (markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k))) * X 1) *
                C (Xsp (d := d) I (slotAt P w k s)))
    else 0

/-- The Bernoulli(`ζ`) weight of one raw bit, `ζ = X 0` ("the polynomial rule"). -/
noncomputable def bitW (x : Bool) : MvPolynomial (Fin 3) ℝ := if x then X 0 else 1 - X 0

/-- The slot factor of (V2): `1 + [B(p₀ + v') + (1 − B) v'/(1−p₀)] (p(1 − a) − σ)/q` with
`v' = x D + w E` (`x = X 1`, `w = X 2`). -/
noncomputable def sideFac (Bk ak D E σ : ℝ) : MvPolynomial (Fin 3) ℝ :=
  1 + (C Bk * (C (p0 d) + (C D * X 1 + C E * X 2)) +
      C (1 - Bk) * (C (1 - p0 d)⁻¹ * (C D * X 1 + C E * X 2))) *
    C ((pd d * (1 - ak) - σ) / qd d)

/-- The integrand of (V2) for the configuration `I` and the raw bits `b`. -/
noncomputable def cIntegrand {m : ℕ} (Qd : Quadrature d m) (R : ℕ) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (I : Finset V) (b : Fin (t + R) → Bool) : MvPolynomial (Fin 3) ℝ :=
  C (chainDensity d t (fun i => if h : i < t then spinV I (pivAt P w ⟨i, h⟩) else 0)
      (winB R (boolSeq b))) *
    ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
      sideFac (d := d) (winB R (boolSeq b) k) (spinV I (pivAt P w k))
        (Qd.node (ρ (Fin.rev k)) - p0 d) (markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k)))
        (spinO I (slotAt P w k s))

/-- **`𝒞(ζ,x,w)` of (V2)** (`pivots.md:20–27`), as a real polynomial in `ζ = X 0`, `x = X 1`,
`w = X 2`: the Gibbs average and the Bernoulli(`ζ`) average of the raw bits (multilinear extension)
of `cIntegrand`; zero on failed bare paths; the constant `c_*⁻¹` on the empty path. -/
noncomputable def Cpoly {m : ℕ} (Qd : Quadrature d m) (R : ℕ) :
    (t : ℕ) → Word d t → (Fin t → Fin m) → MvPolynomial (Fin 3) ℝ :=
  fun t w ρ =>
    if t = 0 then C (cstar d)⁻¹
    else if (P.bareRun w).isSome then
      ∑ I ∈ indepSets P.G P.S, C (gibbsW P I) *
        ∑ b : Fin (t + R) → Bool, (∏ q, bitW (b q)) * cIntegrand P Qd R w ρ I b
    else 0

end Path

/-- Evaluation of a polynomial in `(x, w)` at complex points. -/
noncomputable def evalC2 (x y : ℂ) (p : MvPolynomial (Fin 2) ℝ) : ℂ := aeval ![x, y] p

/-- Evaluation of a polynomial in `(ζ, x, w)` at complex points. -/
noncomputable def evalC3 (ζ x y : ℂ) (p : MvPolynomial (Fin 3) ℝ) : ℂ := aeval ![ζ, x, y] p

/-- The exponent of the monomial `ζ^a x^b w^e`, `α = (a, b, e)`. -/
noncomputable def monoIdx (α : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 α.1 + Finsupp.single 1 α.2.1 + Finsupp.single 2 α.2.2

section Helpers

/-- The Gibbs weights sum to one. -/
theorem sum_gibbsW {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (hd : 2 ≤ d) :
    ∑ I ∈ indepSets P.G P.S, gibbsW P I = 1 := by
  unfold gibbsW
  rw [← Finset.sum_div]
  exact div_self (Z_pos (G := P.G) (lamc_pos hd).le P.S).ne'

/-- All window indicators vanish on the all-zero bit string (`R ≥ 1`). -/
theorem winB_false {N R : ℕ} (hR : 1 ≤ R) (k : ℕ) :
    winB R (boolSeq (fun _ : Fin N => false)) k = 0 := by
  unfold winB
  refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : 0 < R)) ?_
  simp [boolSeq]

theorem cWin_zero (d : ℕ) (a : ℕ → ℝ) (k : ℕ) : cWin d a (fun _ => 0) k = 0 := by
  unfold cWin
  simp only [sub_zero, mul_zero, zero_add, add_zero]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hk : k ∈ Ioc r k := Finset.mem_Ioc.2 ⟨Finset.mem_range.1 hr, le_rfl⟩
  rw [Finset.prod_eq_zero hk rfl]
  ring

theorem chainDensity_zero (d t : ℕ) (a : ℕ → ℝ) : chainDensity d t a (fun _ => 0) = 1 := by
  unfold chainDensity
  simp [cWin_zero]

end Helpers

section HOne

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The earlier-slot product at a departure (`interpolation.md:22`, "with both factors of `1/q`
retained"): the marks select the earlier slots, each contributing `(1 − σ)/q`. -/
theorem side_prod_mark (hd : 2 ≤ d) (I : Finset V) (cur : V) (pred : Option V) (ℓ : Letter d) :
    ∏ s ∈ sideSlots ℓ, (1 + markOf ℓ s * Xsp (d := d) I (P.slots cur pred s)) =
      (qd d)⁻¹ ^ (ℓ.2 : ℕ) *
        ∏ j ∈ univ.filter (fun j : Fin d => j < ℓ.2), (1 - spinO I (P.slots cur pred (ℓ.1 j))) := by
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  have h1 : ∀ s ∈ sideSlots ℓ, (1 + markOf ℓ s * Xsp (d := d) I (P.slots cur pred s)) =
      if ℓ.1.symm s < ℓ.2 then (qd d)⁻¹ * (1 - spinO I (P.slots cur pred s)) else 1 := by
    intro s _
    unfold markOf Xsp
    split_ifs
    · field_simp; ring
    · ring
  rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : (sideSlots ℓ).filter (fun s => ℓ.1.symm s < ℓ.2) =
      (univ.filter (fun j : Fin d => j < ℓ.2)).map ℓ.1.toEmbedding := by
    ext s
    simp only [sideSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨ℓ.1.symm s, h, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨fun h => ?_, by simpa using hj⟩
      have := ℓ.1.injective h
      rw [this] at hj
      exact lt_irrefl _ hj
  rw [hfilt, Finset.prod_map, Finset.prod_mul_distrib, Finset.prod_const, card_filter_lt_fin]
  rfl

/-- The earlier-slot vacancy product is the indicator that `I` avoids the earlier slots. -/
theorem prod_earlier_indicator (I : Finset V) (st : WalkState V) (π : Equiv.Perm (Fin d))
    (i : Fin d) :
    ∏ j ∈ univ.filter (fun j : Fin d => j < i), (1 - spinO I (P.slots st.cur st.pred (π j))) =
      if Disjoint I (P.earlier st π i) then 1 else 0 := by
  have hdis : Disjoint I (P.earlier st π i) ↔
      ∀ j ∈ univ.filter (fun j : Fin d => j < i), ∀ v, P.slots st.cur st.pred (π j) = some v →
        v ∉ I := by
    unfold DirectedProblem.earlier
    rw [Finset.disjoint_biUnion_right]
    refine forall₂_congr fun j _ => ?_
    constructor
    · intro h v hv hvI
      rw [hv] at h
      exact Finset.disjoint_left.1 h hvI (by simp)
    · intro h
      cases hs : P.slots st.cur st.pred (π j) with
      | none => simp
      | some v => simpa using h v hs
  by_cases hD : Disjoint I (P.earlier st π i)
  · rw [if_pos hD]
    refine Finset.prod_eq_one fun j hj => ?_
    cases hs : P.slots st.cur st.pred (π j) with
    | none => simp [spinO]
    | some v => simp [spinO, spinV, hdis.1 hD j hj v hs]
  · rw [if_neg hD]
    obtain ⟨j, hj, v, hs, hvI⟩ : ∃ j ∈ univ.filter (fun j : Fin d => j < i), ∃ v,
        P.slots st.cur st.pred (π j) = some v ∧ v ∈ I := by
      by_contra hc
      push Not at hc
      exact hD (hdis.2 fun j hj v hv => hc j hj v hv)
    exact Finset.prod_eq_zero hj (by simp [spinO, spinV, hs, hvI])

/-- The factor of one departure at `x = w = 1`: the pivot vacancy times the marked slot product. -/
theorem step_factor_one (hd : 2 ≤ d) (I : Finset V) (st : WalkState V) (ℓ : Letter d) :
    (1 - spinV I st.cur) *
        ∏ s ∈ sideSlots ℓ, (1 + markOf ℓ s * Xsp (d := d) I (P.slots st.cur st.pred s)) =
      (qd d)⁻¹ ^ (ℓ.2 : ℕ) *
        (if st.cur ∉ I ∧ Disjoint I (P.earlier st ℓ.1 ℓ.2) then 1 else 0) := by
  rw [side_prod_mark P hd, prod_earlier_indicator P I st ℓ.1 ℓ.2]
  unfold spinV
  by_cases h1 : st.cur ∈ I <;> by_cases h2 : Disjoint I (P.earlier st ℓ.1 ℓ.2) <;> simp [h1, h2]

theorem bareAt_castSucc {t : ℕ} (w : Word d (t + 1)) (k : Fin t) :
    bareAt P w k.castSucc = bareAt P (Fin.tail w) k := by
  unfold bareAt
  rw [Fin.rev_castSucc, stepHist_succ]

theorem bareAt_last {t : ℕ} (w : Word d (t + 1)) :
    bareAt P w (Fin.last t) = P.bareRun (Fin.tail w) := by
  unfold bareAt
  rw [Fin.rev_last, stepHist_zero]

theorem letterAt_castSucc {t : ℕ} (w : Word d (t + 1)) (k : Fin t) :
    letterAt w k.castSucc = letterAt (Fin.tail w) k := by
  unfold letterAt
  rw [Fin.rev_castSucc]
  rfl

theorem letterAt_last {t : ℕ} (w : Word d (t + 1)) : letterAt w (Fin.last t) = w 0 := by
  unfold letterAt
  rw [Fin.rev_last]

theorem pivAt_castSucc {t : ℕ} (w : Word d (t + 1)) (k : Fin t) :
    pivAt P w k.castSucc = pivAt P (Fin.tail w) k := by
  unfold pivAt; rw [bareAt_castSucc]

theorem slotAt_castSucc {t : ℕ} (w : Word d (t + 1)) (k : Fin t) (s : Fin d) :
    slotAt P w k.castSucc s = slotAt P (Fin.tail w) k s := by
  unfold slotAt; rw [bareAt_castSucc]

/-- **The run induction for `H(1,1)`**: on a live history, the product over the departures of the
pivot vacancies and the marked slot factors is `q^{−e} 1{I ∩ (S ∖ R) = ∅}` (for `I ⊆ S`). -/
theorem prod_factor_one (hd : 2 ≤ d) : ∀ (t : ℕ) (w : Word d t) (st : WalkState V),
    P.run w = some st → ∀ I : Finset V, I ⊆ P.S →
      ∏ k : Fin t, ((1 - spinV I (pivAt P w k)) *
        ∏ s ∈ sideSlots (letterAt w k), (1 + markOf (letterAt w k) s *
          Xsp (d := d) I (slotAt P w k s))) =
      (qd d)⁻¹ ^ earlierCount w * (if Disjoint I (P.S \ st.R) then 1 else 0)
  | 0, w, st, h, I, hI => by
    have h0 : P.run w = some ⟨P.S, P.root, none⟩ := by simp [DirectedProblem.run]
    rw [h0, Option.some.injEq] at h
    subst h
    simp [earlierCount]
  | t + 1, w, st, h, I, hI => by
    have h' : (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) = some st := h
    obtain ⟨st', h0, hs⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨bs, hbs, hcur, hpred, -⟩ := P.live_bare (Fin.tail w) st' h0
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
    rw [Fin.prod_univ_castSucc]
    simp_rw [pivAt_castSucc, letterAt_castSucc, slotAt_castSucc]
    rw [prod_factor_one hd t (Fin.tail w) st' h0 I hI]
    have hpl : pivAt P w (Fin.last t) = st'.cur := by
      unfold pivAt; rw [bareAt_last, hbs]; exact hcur
    have hsl : ∀ s, slotAt P w (Fin.last t) s = P.slots st'.cur st'.pred s := by
      intro s; unfold slotAt; rw [bareAt_last, hbs]; simp only [hcur, hpred]
    simp_rw [hpl, hsl, letterAt_last]
    rw [step_factor_one P hd I st' (w 0)]
    have he : earlierCount w = earlierCount (Fin.tail w) + ((w 0).2 : ℕ) := rfl
    rw [he, pow_add]
    set E := P.earlier st' (w 0).1 (w 0).2 with hE
    have hiff : (Disjoint I (P.S \ st'.R) ∧ (st'.cur ∉ I ∧ Disjoint I E)) ↔
        Disjoint I (P.S \ ((st'.R.erase st'.cur) \ E)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_sdiff] at hx'
        apply hx'.2
        rw [Finset.mem_sdiff, Finset.mem_erase]
        refine ⟨⟨fun hc => h2 (hc ▸ hx), ?_⟩, Finset.disjoint_left.1 h3 hx⟩
        by_contra hR
        exact Finset.disjoint_left.1 h1 hx (Finset.mem_sdiff.2 ⟨hI hx, hR⟩)
      · intro h
        have key : ∀ x ∈ I, x ∈ (st'.R.erase st'.cur) \ E := fun x hx => by
          by_contra hc
          exact Finset.disjoint_left.1 h hx (Finset.mem_sdiff.2 ⟨hI hx, hc⟩)
        refine ⟨Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2
            (Finset.mem_erase.1 (Finset.mem_sdiff.1 (key x hx)).1).2,
          fun hc => (Finset.mem_erase.1 (Finset.mem_sdiff.1 (key _ hc)).1).1 rfl,
          Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 (key x hx)).2 hx'⟩
    by_cases h1 : Disjoint I (P.S \ st'.R)
    · by_cases h2 : st'.cur ∉ I ∧ Disjoint I E
      · rw [if_pos h1, if_pos h2, if_pos (hiff.1 ⟨h1, h2⟩)]; ring
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.2 h).2)]; ring
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h).1)]; ring

/-- **Bridge**: the hard-core probability of an event is the `gibbsW`-average of its indicator. -/
theorem sum_gibbsW_indicator (E : Finset V → Prop) [DecidablePred E] :
    ∑ I ∈ indepSets P.G P.S, gibbsW P I * (if E I then 1 else 0) =
      hardcoreProb P.G (lamc d) P.S E := by
  unfold hardcoreProb gibbsW
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases h : E I <;> simp [h]

end HOne

section Frozen

variable {V : Type*} [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)

/-- **D3: `H(1,1) = UA` on live paths** (`interpolation.md:22`): at `x = w = 1` the labels are the
marks, the earlier slots contribute `q^{-e}` and the vacancy of their contents, and the Gibbs
probability is `Aw_eq_gibbs` (FT-1). Holds for every priority draw. -/
theorem Hpoly_eval_one_one (hd : 2 ≤ d) (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp : ℕ)
    {t : ℕ} (w : Word d t) (hw : P.live w) (ρ : Fin t → Fin m) :
    MvPolynomial.eval (fun _ => (1 : ℝ)) (Hpoly P Qd Dp rb bexp t w ρ) =
      (P.toTree hd).exactA (P.dampStep Dp rb bexp) t w := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
  have hbw : (P.bareRun w).isSome := by simp [hbs]
  unfold Hpoly
  rw [if_pos hbw]
  simp only [map_mul, map_sum, map_prod, eval_C, map_add, map_one, eval_X]
  have hfac : ∀ I : Finset V, ∀ k : Fin t, ∀ s ∈ sideSlots (letterAt w k),
      (1 + (p0 d + (Qd.node (ρ (Fin.rev k)) - p0 d) * 1 +
          (markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k))) * 1) * Xsp (d := d) I (slotAt P w k s)) =
        1 + markOf (letterAt w k) s * Xsp (d := d) I (slotAt P w k s) := by
    intro I k s _; ring
  have hsum : ∀ I ∈ indepSets P.G P.S,
      gibbsW P I * (∏ k : Fin t, (1 - spinV I (pivAt P w k))) *
        ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
          (1 + (p0 d + (Qd.node (ρ (Fin.rev k)) - p0 d) * 1 +
            (markOf (letterAt w k) s - Qd.node (ρ (Fin.rev k))) * 1) *
              Xsp (d := d) I (slotAt P w k s)) =
      (qd d)⁻¹ ^ earlierCount w * (gibbsW P I * (if Disjoint I (P.S \ st.R) then 1 else 0)) := by
    intro I hI
    have hIS : I ⊆ P.S := Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1
    rw [Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl (hfac I k), mul_assoc,
      ← Finset.prod_mul_distrib, prod_factor_one P hd t w st hst I hIS]
    ring
  rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, sum_gibbsW_indicator P]
  show _ = P.dampU Dp rb bexp t w * (P.toTree hd).Aw t w
  rw [Aw_eq_gibbs P hd w hst, pow_add]
  ring

/-- **D4: `𝒞` is one at the origin** (`pivots.md:28`, "At the origin it is one"): for a window
`R ≥ 1` and a bare simple path with `t ≥ 1` departed pivots, `𝒞(0,0,0) = 1` (at `ζ = 0` every
window indicator vanishes, so every factor is one). -/
theorem Cpoly_eval_zero (hd : 2 ≤ d) (Qd : Quadrature d m) {R : ℕ} (hR : 1 ≤ R) {t : ℕ}
    (ht : 1 ≤ t) (w : Word d t) (hw : (P.bareRun w).isSome) (ρ : Fin t → Fin m) :
    MvPolynomial.eval 0 (Cpoly P Qd R t w ρ) = 1 := by
  unfold Cpoly
  rw [if_neg (by omega), if_pos hw]
  simp only [map_sum, map_mul, eval_C]
  rw [← sum_gibbsW P hd]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_eq_single (fun _ => false)]
  · have hB : winB R (boolSeq (fun _ : Fin (t + R) => false)) = fun _ => 0 :=
      funext (winB_false hR)
    simp only [bitW, Bool.false_eq_true, if_false, map_prod, map_sub, map_one, eval_X,
      Pi.zero_apply, sub_zero, Finset.prod_const_one, one_mul, cIntegrand, hB,
      chainDensity_zero, sideFac]
    simp
  · intro b _ hb
    obtain ⟨q, hq⟩ : ∃ q, b q = true := by
      by_contra h
      exact hb (funext fun q => by simpa using (not_exists.1 h) q)
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ q) (by simp [bitW, hq]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Frozen

end CritFPTAS.AH
