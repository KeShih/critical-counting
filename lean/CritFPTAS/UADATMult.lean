import CritFPTAS.UADATCounter

/-!
# UA-DA-T, part 6: the `D/U` multiplier (algorithm.md §3)

Source (verbatim), `proof/algorithm.md` §3: "A multiplier equal to `D/U` on `H ≤ H₀`, vanishing
above `H₀+2` and between zero and `D/U` elsewhere has gauge `e^{O(H₀)}`. The absolute log increment
of `D/U` is at most a constant times the increment of `H`. Use two partial-sum counters, for `H`
rounded down and for `log(D/U)` rounded on a mesh `1/(n+1)`. … For the second counter take a bound
`C'(H₀+2)+2` so that no retained path is killed. A scalar multiplying the translation corrects the
second rounding error in the exponential, after dividing it by `e^{1/(n+1)}`. Restore this constant
over the whole path and the exponential of the second counter in the terminal vector. Its norm is
`e^{O(H₀)}` times a polynomial in `n`."

**Refinement (UADA-design.md §2, "one counter").**  For a step ratio `ρ ≥ 1` (`dampRatio_one_le`)
the log-counter `cntR = Σ ⌈(n+1) log ρ⌉₊` is nondecreasing and satisfies
`(n+1) log(D/U) ≤ cntR < (n+1) log(D/U) + t` (rounding *up* on the mesh, so the per-step scalar
`exp(log ρ - ⌈(n+1) log ρ⌉₊/(n+1)) ∈ (e^{-1/(n+1)}, 1]` needs no division by `e^{1/(n+1)}` and no
restored constant).  We cut off on this counter itself: `cutMult = D/U · 1{cntR ≤ ⌊(n+1)G₀⌋}`.
Then `0 ≤ cutMult ≤ D/U`, `cutMult ≤ e^{G₀}`, and `cutMult = D/U` whenever `t ≤ n` and
`log(D/U) ≤ G₀ - 1`; since `log(D/U) ≤ C₁ R` (`log_Dw_dampRatio_le`), the multiplier equals `D/U`
on `{R ≤ H₀}` for `G₀ = C₁ H₀ + 1`.  This is exactly what the cutoff argument uses ("equal to `D/U`
on `H ≤ H₀` … between zero and `D/U` elsewhere … gauge `e^{O(H₀)}`"); the source's first counter
(for `H`) only serves to make the multiplier vanish above `H₀ + 2`, which is not needed once the
cutoff sits on the second counter.  The gauge is `‖φ‖₂ ≤ √(⌊(n+1)G₀⌋ + 1) e^{G₀}` ("`e^{O(H₀)}`
times a polynomial in `n`").

* `cntR`, `cutMult`, `multGauge`; `cutMult_bounds`.
* `mult_plain` **(MULT)**: `cutMult` is (on live histories) of monomial gauge `multGauge` on the ball
  read of radius `R + 1`.
* `mult_final` **(MULT-FINAL)**: the same, times a ball-local scalar `c ∈ [0,1]` of the terminal
  history (put on the last step; used for `DAz` without a live child).
* `mult_child` **(MULT-CHILD)**: the multiplier of the child `ext w (ℓs w)` times a ball-local
  scalar of `w` (the last counter step moved to the preceding step; used for `DAz` with a live
  child).
-/

namespace CritFPTAS

open Finset

/-- The rounded log-counter `Σ_{s<t} ⌈(n+1) log ρ(P_s, ℓ_s)⌉₊`. -/
noncomputable def cntR {d : ℕ} (ρ : Factor d) (n : ℕ) : ∀ t : ℕ, Word d t → ℕ
  | 0, _ => 0
  | t + 1, w => cntR ρ n t (Fin.tail w) + ⌈((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0))⌉₊

/-- **The cut multiplier** `Dw ρ · 1{cntR ≤ ⌊(n+1)G₀⌋₊}`. -/
noncomputable def cutMult {d : ℕ} (ρ : Factor d) (n : ℕ) (G₀ : ℝ) : Fn d := fun t w =>
  if cntR ρ n t w ≤ ⌊((n : ℝ) + 1) * G₀⌋₊ then Dw ρ t w else 0

/-- The gauge of the multiplier, `√(⌊(n+1)G₀⌋₊ + 1) · e^{G₀}`. -/
noncomputable def multGauge (n : ℕ) (G₀ : ℝ) : ℝ :=
  Real.sqrt ((⌊((n : ℝ) + 1) * G₀⌋₊ : ℝ) + 1) * Real.exp G₀

theorem one_le_multGauge (n : ℕ) {G₀ : ℝ} (hG₀ : 0 ≤ G₀) : 1 ≤ multGauge n G₀ := by
  unfold multGauge
  have h1 : 1 ≤ Real.sqrt ((⌊((n : ℝ) + 1) * G₀⌋₊ : ℝ) + 1) := by
    rw [Real.one_le_sqrt]
    have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * G₀⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have h2 : 1 ≤ Real.exp G₀ := Real.one_le_exp hG₀
  nlinarith

/-- `Dw ρ ≥ 1` for `ρ ≥ 1`. -/
theorem one_le_Dw {d : ℕ} {ρ : Factor d} (hρ : ∀ t w ℓ, 1 ≤ ρ t w ℓ) :
    ∀ (t : ℕ) (w : Word d t), 1 ≤ Dw ρ t w
  | 0, _ => by simp [Dw]
  | t + 1, w => by
    simp only [Dw]
    have h1 := one_le_Dw hρ t (Fin.tail w)
    have h2 := hρ t (Fin.tail w) (w 0)
    nlinarith

/-- The counter is at least `(n+1) log Dw ρ` (rounding up). -/
theorem cntR_ge {d : ℕ} {ρ : Factor d} (hρ : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (n : ℕ) :
    ∀ (t : ℕ) (w : Word d t), ((n : ℝ) + 1) * Real.log (Dw ρ t w) ≤ cntR ρ n t w
  | 0, _ => by simp [Dw, cntR]
  | t + 1, w => by
    simp only [Dw, cntR]
    have ih := cntR_ge hρ n t (Fin.tail w)
    have hD := one_le_Dw hρ t (Fin.tail w)
    have h2 := hρ t (Fin.tail w) (w 0)
    rw [Real.log_mul (by linarith) (by linarith)]
    have hc := Nat.le_ceil (((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0)))
    push_cast
    nlinarith

/-- The counter exceeds `(n+1) log Dw ρ` by at most `t`. -/
theorem cntR_le {d : ℕ} {ρ : Factor d} (hρ : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (n : ℕ) :
    ∀ (t : ℕ) (w : Word d t), (cntR ρ n t w : ℝ) ≤ ((n : ℝ) + 1) * Real.log (Dw ρ t w) + t
  | 0, _ => by simp [Dw, cntR]
  | t + 1, w => by
    simp only [Dw, cntR]
    have ih := cntR_le hρ n t (Fin.tail w)
    have hD := one_le_Dw hρ t (Fin.tail w)
    have h2 := hρ t (Fin.tail w) (w 0)
    rw [Real.log_mul (by linarith) (by linarith)]
    have hx : 0 ≤ ((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0)) :=
      mul_nonneg (by positivity) (Real.log_nonneg h2)
    have hc := (Nat.ceil_lt_add_one hx).le
    push_cast
    nlinarith

/-- **Bounds on the cut multiplier** for `ρ ≥ 1`: `0 ≤ cutMult ≤ Dw ρ`, `cutMult ≤ e^{G₀}`, and
`cutMult = Dw ρ` as soon as `t ≤ n` and `log Dw ρ ≤ G₀ - 1` (the counter exceeds
`(n+1) log Dw ρ` by less than `t ≤ n` rounding units). -/
theorem cutMult_bounds {d : ℕ} {ρ : Factor d} (hρ : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (n : ℕ) {G₀ : ℝ}
    (hG₀ : 0 ≤ G₀) (t : ℕ) (w : Word d t) :
    0 ≤ cutMult ρ n G₀ t w ∧ cutMult ρ n G₀ t w ≤ Dw ρ t w ∧ cutMult ρ n G₀ t w ≤ Real.exp G₀ ∧
      (t ≤ n → Real.log (Dw ρ t w) ≤ G₀ - 1 → cutMult ρ n G₀ t w = Dw ρ t w) := by
  have hDw1 := one_le_Dw hρ t w
  have hDpos : 0 < Dw ρ t w := by linarith
  have hge := cntR_ge hρ n t w
  have hle := cntR_le hρ n t w
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hK : (⌊((n : ℝ) + 1) * G₀⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * G₀ := Nat.floor_le (by positivity)
  unfold cutMult
  split_ifs with hc
  · refine ⟨by linarith, le_rfl, ?_, fun _ _ => rfl⟩
    have hc' : (cntR ρ n t w : ℝ) ≤ (⌊((n : ℝ) + 1) * G₀⌋₊ : ℝ) := by exact_mod_cast hc
    have h1 : ((n : ℝ) + 1) * Real.log (Dw ρ t w) ≤ ((n : ℝ) + 1) * G₀ := by linarith
    have hlog : Real.log (Dw ρ t w) ≤ G₀ := le_of_mul_le_mul_left h1 hn1
    calc Dw ρ t w = Real.exp (Real.log (Dw ρ t w)) := (Real.exp_log hDpos).symm
      _ ≤ Real.exp G₀ := Real.exp_le_exp.2 hlog
  · refine ⟨le_rfl, by linarith, (Real.exp_pos _).le, fun htn hlog => ?_⟩
    exfalso
    apply hc
    apply Nat.le_floor
    have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
    have h1 : ((n : ℝ) + 1) * Real.log (Dw ρ t w) ≤ ((n : ℝ) + 1) * (G₀ - 1) :=
      mul_le_mul_of_nonneg_left hlog hn1.le
    linarith

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)

/-- The rounded increment `⌈(n+1) log ρ⌉₊` of the log-counter. -/
noncomputable def cntInc (ρ : Factor d) (n : ℕ) : ∀ t : ℕ, Word d t → Letter d → ℕ :=
  fun t w ℓ => ⌈((n : ℝ) + 1) * Real.log (ρ t w ℓ)⌉₊

/-- The per-step scalar `exp(log ρ - ⌈(n+1) log ρ⌉₊/(n+1)) ∈ (0, 1]` of the log-counter. -/
noncomputable def cntSc (ρ : Factor d) (n : ℕ) : Factor d :=
  fun t w ℓ => Real.exp (Real.log (ρ t w ℓ) - (cntInc ρ n t w ℓ : ℝ) / ((n : ℝ) + 1))

omit [Fintype V] in
theorem cntSc_mem {ρ : Factor d} (hρ1 : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (n : ℕ) (t : ℕ) (w : Word d t)
    (ℓ : Letter d) : 0 ≤ cntSc ρ n t w ℓ ∧ cntSc ρ n t w ℓ ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc := Nat.le_ceil (((n : ℝ) + 1) * Real.log (ρ t w ℓ))
  rw [sub_nonpos, le_div_iff₀ hn1]
  unfold cntInc
  linarith

omit [Fintype V] in
/-- On live histories the live-prefix sum of the rounded increments is the counter. -/
theorem liveSumN_cntInc (ρ : Factor d) (n : ℕ) :
    ∀ (t : ℕ) (w : Word d t), P.live w → P.liveSumN (cntInc ρ n) t w = cntR ρ n t w
  | 0, _, _ => rfl
  | t + 1, w, hw => by
    have hw' : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0)
      (by rwa [show ext (Fin.tail w) (w 0) = w from Fin.cons_self_tail w])
    have hw'' : (P.run (Fin.tail w)).isSome = true := hw'
    simp only [liveSumN, cntR, liveSumN_cntInc ρ n t (Fin.tail w) hw']
    rw [if_pos hw'']
    rfl

omit [Fintype V] in
/-- On live histories `(∏ sc) · e^{cntR/(n+1)} = Dw ρ`. -/
theorem liveProd_cntSc (ρ : Factor d) (hρ1 : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (n : ℕ) :
    ∀ (t : ℕ) (w : Word d t), P.live w →
      P.liveProd (cntSc ρ n) t w * Real.exp ((cntR ρ n t w : ℝ) / ((n : ℝ) + 1)) = Dw ρ t w
  | 0, _, _ => by simp [liveProd, cntR, Dw]
  | t + 1, w, hw => by
    have hw' : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0)
      (by rwa [show ext (Fin.tail w) (w 0) = w from Fin.cons_self_tail w])
    have ih := liveProd_cntSc ρ hρ1 n t (Fin.tail w) hw'
    have hρ0 : 0 < ρ t (Fin.tail w) (w 0) := by linarith [hρ1 t (Fin.tail w) (w 0)]
    have hw'' : (P.run (Fin.tail w)).isSome = true := hw'
    simp only [liveProd, cntR, Dw]
    rw [if_pos hw'', ← ih]
    unfold cntSc cntInc
    push_cast
    rw [add_div, Real.exp_add, ← Real.exp_log hρ0]
    rw [Real.log_exp]
    have e : Real.exp (Real.log (ρ t (Fin.tail w) (w 0)) -
        (⌈((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0))⌉₊ : ℝ) / ((n : ℝ) + 1)) *
        Real.exp ((⌈((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0))⌉₊ : ℝ) / ((n : ℝ) + 1)) =
        Real.exp (Real.log (ρ t (Fin.tail w) (w 0))) := by
      rw [← Real.exp_add]; ring_nf
    calc P.liveProd (fun t w ℓ => Real.exp (Real.log (ρ t w ℓ) -
            (⌈((n : ℝ) + 1) * Real.log (ρ t w ℓ)⌉₊ : ℝ) / ((n : ℝ) + 1))) t (Fin.tail w) *
          Real.exp (Real.log (ρ t (Fin.tail w) (w 0)) -
            (⌈((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0))⌉₊ : ℝ) / ((n : ℝ) + 1)) *
          (Real.exp ((cntR ρ n t (Fin.tail w) : ℝ) / ((n : ℝ) + 1)) *
            Real.exp ((⌈((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0))⌉₊ : ℝ) / ((n : ℝ) + 1)))
        = (P.liveProd (fun t w ℓ => Real.exp (Real.log (ρ t w ℓ) -
            (⌈((n : ℝ) + 1) * Real.log (ρ t w ℓ)⌉₊ : ℝ) / ((n : ℝ) + 1))) t (Fin.tail w) *
          Real.exp ((cntR ρ n t (Fin.tail w) : ℝ) / ((n : ℝ) + 1))) *
          (Real.exp (Real.log (ρ t (Fin.tail w) (w 0)) -
            (⌈((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0))⌉₊ : ℝ) / ((n : ℝ) + 1)) *
          Real.exp ((⌈((n : ℝ) + 1) * Real.log (ρ t (Fin.tail w) (w 0))⌉₊ : ℝ) / ((n : ℝ) + 1))) := by
          ring
      _ = _ := by rw [e]

/-- The terminal weights `φ k = e^{k/(n+1)}` have `‖φ‖₂ ≤ multGauge n G₀`. -/
theorem sqrt_sum_phi_le (n : ℕ) {G₀ : ℝ} (hG₀ : 0 ≤ G₀) :
    Real.sqrt (∑ k : Fin (⌊((n : ℝ) + 1) * G₀⌋₊ + 1),
      Real.exp (((k : ℕ) : ℝ) / ((n : ℝ) + 1)) ^ 2) ≤ multGauge n G₀ := by
  set K := ⌊((n : ℝ) + 1) * G₀⌋₊ with hK
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hterm : ∀ k : Fin (K + 1), Real.exp (((k : ℕ) : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤ Real.exp G₀ ^ 2 := by
    intro k
    have hk : ((k : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * G₀ := by
      have h1 : ((k : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
      exact h1.trans (Nat.floor_le (by positivity))
    have : ((k : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ G₀ := by rw [div_le_iff₀ hn1]; linarith
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 this) 2
  have hsum : ∑ k : Fin (K + 1), Real.exp (((k : ℕ) : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤
      ((K : ℝ) + 1) * Real.exp G₀ ^ 2 := by
    calc _ ≤ ∑ _k : Fin (K + 1), Real.exp G₀ ^ 2 := Finset.sum_le_sum fun k _ => hterm k
      _ = ((K : ℝ) + 1) * Real.exp G₀ ^ 2 := by simp
  unfold multGauge
  rw [← hK]
  calc Real.sqrt _ ≤ Real.sqrt (((K : ℝ) + 1) * Real.exp G₀ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((K : ℝ) + 1) * Real.exp G₀ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]

/-- **MULT** (algorithm.md §3, "has gauge `e^{O(H₀)}` … Its norm is `e^{O(H₀)}` times a polynomial
in `n`"): for a ball-local step ratio `ρ ≥ 1` of radius `R`, the cut multiplier agrees on live
histories with a function of monomial gauge `multGauge n G₀` on the ball read of radius `R + 1`
(`counter_monoGauge` with `inc = ⌈(n+1) log ρ⌉₊`, `sc = exp(log ρ - inc/(n+1))`,
`φ k = e^{k/(n+1)}`). -/
theorem mult_plain {R : ℕ} {ρ : Factor d} (hρ1 : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (hρ : P.BallLocal R ρ)
    (n : ℕ) {G₀ : ℝ} (hG₀ : 0 ≤ G₀) :
    ∃ f : Fn d, InMonoGauge P (PublicTable.ballRead P (R + 1)) (multGauge n G₀) f ∧
      ∀ t (w : Word d t), P.live w → f t w = cutMult ρ n G₀ t w := by
  have hρ' := hρ.mono (Nat.le_succ R)
  have hinc : P.BallLocal (R + 1) (cntInc ρ n) :=
    hρ'.map (fun _ _ x => ⌈((n : ℝ) + 1) * Real.log x⌉₊)
  have hsc : P.BallLocal (R + 1) (cntSc ρ n) :=
    hρ'.map (fun _ _ x => Real.exp (Real.log x - (⌈((n : ℝ) + 1) * Real.log x⌉₊ : ℝ) / ((n : ℝ) + 1)))
  have hC := P.counter_monoGauge (R + 1) ⌊((n : ℝ) + 1) * G₀⌋₊ hinc hsc
    (fun t w ℓ _ => cntSc_mem hρ1 n t w ℓ)
    (fun k => Real.exp (((k : ℕ) : ℝ) / ((n : ℝ) + 1)))
  refine ⟨_, hC.mono (sqrt_sum_phi_le n hG₀), fun t w hw => ?_⟩
  simp only [dite_eq_ite]
  rw [P.liveSumN_cntInc ρ n t w hw]
  unfold cutMult
  split_ifs
  · exact P.liveProd_cntSc ρ hρ1 n t w hw
  · ring

omit [Fintype V] in
/-- Live-prefix sums only see the times before the level. -/
theorem liveSumN_congr {F G : ∀ t : ℕ, Word d t → Letter d → ℕ} :
    ∀ (m : ℕ), (∀ τ < m, ∀ w ℓ, F τ w ℓ = G τ w ℓ) → ∀ w : Word d m,
      P.liveSumN F m w = P.liveSumN G m w
  | 0, _, _ => rfl
  | m + 1, h, w => by
    simp only [liveSumN]
    rw [liveSumN_congr m (fun τ hτ => h τ (by omega)) (Fin.tail w), h m (by omega)]

omit [Fintype V] in
/-- Live-prefix products only see the times before the level. -/
theorem liveProd_congr {F G : Factor d} :
    ∀ (m : ℕ), (∀ τ < m, ∀ w ℓ, F τ w ℓ = G τ w ℓ) → ∀ w : Word d m,
      P.liveProd F m w = P.liveProd G m w
  | 0, _, _ => rfl
  | m + 1, h, w => by
    simp only [liveProd]
    rw [liveProd_congr m (fun τ hτ => h τ (by omega)) (Fin.tail w), h m (by omega)]

/-- **The last counter step modified** (common core of MULT-FINAL and MULT-CHILD): at level
`k + 1`, an extra ball-local increment `E` and an extra ball-local scalar `S ∈ [0,1]` of the
terminal history are added to the counter step at time `k` (decoded one step ahead,
`BallLocalW.next`, the decoded scalar clamped to `[0,1]`). -/
theorem mult_last {R : ℕ} {ρ : Factor d} (hρ1 : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (hρ : P.BallLocal R ρ)
    {E : ∀ t : ℕ, Word d t → ℕ} (hE : P.BallLocalW R E) {S : Fn d} (hS : P.BallLocalW R S)
    (hS01 : ∀ t (w : Word d t), P.live w → 0 ≤ S t w ∧ S t w ≤ 1)
    (n : ℕ) {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (k : ℕ) :
    ∃ f : Fn d, InMonoGauge P (PublicTable.ballRead P (R + 1)) (multGauge n G₀) f ∧
      ∀ w : Word d (k + 1), P.live w → f (k + 1) w = S (k + 1) w *
        (if cntR ρ n (k + 1) w + E (k + 1) w ≤ ⌊((n : ℝ) + 1) * G₀⌋₊ then
          Dw ρ (k + 1) w * Real.exp ((E (k + 1) w : ℝ) / ((n : ℝ) + 1)) else 0) := by
  obtain ⟨fE, hfE⟩ := hE.next
  obtain ⟨fS, hfS⟩ := hS.next
  set clamp : ℝ → ℝ := fun x => max 0 (min 1 x) with hclamp
  have hclamp01 : ∀ x, 0 ≤ clamp x ∧ clamp x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclampid : ∀ x, 0 ≤ x → x ≤ 1 → clamp x = x := fun x h0 h1 => by
    simp only [hclamp, min_eq_right h1, max_eq_right h0]
  -- the modified increments and scalars
  set inc' : ∀ t : ℕ, Word d t → Letter d → ℕ := fun τ w ℓ => cntInc ρ n τ w ℓ +
    (if τ = k then (match P.run w with
      | some st => fE τ st.pred st.cur ℓ (P.ballRep (R + 1) w st.cur)
      | none => 0) else 0) with hinc'
  set sc' : Factor d := fun τ w ℓ => cntSc ρ n τ w ℓ *
    (if τ = k then (match P.run w with
      | some st => clamp (fS τ st.pred st.cur ℓ (P.ballRep (R + 1) w st.cur))
      | none => 1) else 1) with hsc'
  have hρ' := hρ.mono (Nat.le_succ R)
  obtain ⟨gI, hgI⟩ : P.BallLocal (R + 1) (cntInc ρ n) :=
    hρ'.map (fun _ _ x => ⌈((n : ℝ) + 1) * Real.log x⌉₊)
  obtain ⟨gS, hgS⟩ : P.BallLocal (R + 1) (cntSc ρ n) :=
    hρ'.map (fun _ _ x => Real.exp (Real.log x - (⌈((n : ℝ) + 1) * Real.log x⌉₊ : ℝ) / ((n : ℝ) + 1)))
  have hinc : P.BallLocal (R + 1) inc' := ⟨fun τ p c ℓ o => gI τ p c ℓ o +
    (if τ = k then fE τ p c ℓ o else 0), fun τ w st ℓ hst => by
      simp only [hinc', hgI τ w st ℓ hst, hst]⟩
  have hsc : P.BallLocal (R + 1) sc' := ⟨fun τ p c ℓ o => gS τ p c ℓ o *
    (if τ = k then clamp (fS τ p c ℓ o) else 1), fun τ w st ℓ hst => by
      simp only [hsc', hgS τ w st ℓ hst, hst]⟩
  have hsc01 : ∀ t (w : Word d t) ℓ, P.live w → 0 ≤ sc' t w ℓ ∧ sc' t w ℓ ≤ 1 := by
    intro τ w ℓ _
    obtain ⟨h0, h1⟩ := cntSc_mem hρ1 n τ w ℓ
    have hx : 0 ≤ (if τ = k then (match P.run w with
        | some st => clamp (fS τ st.pred st.cur ℓ (P.ballRep (R + 1) w st.cur))
        | none => 1) else (1 : ℝ)) ∧ (if τ = k then (match P.run w with
        | some st => clamp (fS τ st.pred st.cur ℓ (P.ballRep (R + 1) w st.cur))
        | none => 1) else (1 : ℝ)) ≤ 1 := by
      split_ifs
      · split
        · exact hclamp01 _
        · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨zero_le_one, le_rfl⟩
    exact ⟨mul_nonneg h0 hx.1, mul_le_one₀ h1 hx.1 hx.2⟩
  have hC := P.counter_monoGauge (R + 1) ⌊((n : ℝ) + 1) * G₀⌋₊ hinc hsc hsc01
    (fun k => Real.exp (((k : ℕ) : ℝ) / ((n : ℝ) + 1)))
  refine ⟨_, hC.mono (sqrt_sum_phi_le n hG₀), fun w hw => ?_⟩
  -- unfold the last step
  have hw' : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0)
    (by rwa [show ext (Fin.tail w) (w 0) = w from Fin.cons_self_tail w])
  have hw'' : (P.run (Fin.tail w)).isSome = true := hw'
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw''
  have hwext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
  have hlive' : P.live (ext (Fin.tail w) (w 0)) := by rw [hwext]; exact hw
  have hEv : fE k st.pred st.cur (w 0) (P.ballRep (R + 1) (Fin.tail w) st.cur) = E (k + 1) w := by
    rw [← hfE k (Fin.tail w) st (w 0) hst hlive', hwext]
  have hSv : fS k st.pred st.cur (w 0) (P.ballRep (R + 1) (Fin.tail w) st.cur) = S (k + 1) w := by
    rw [← hfS k (Fin.tail w) st (w 0) hst hlive', hwext]
  have hsum : P.liveSumN inc' (k + 1) w = cntR ρ n (k + 1) w + E (k + 1) w := by
    have h1 : P.liveSumN inc' k (Fin.tail w) = P.liveSumN (cntInc ρ n) k (Fin.tail w) :=
      P.liveSumN_congr k (fun τ hτ w ℓ => by simp only [hinc', if_neg (Nat.ne_of_lt hτ), add_zero])
        (Fin.tail w)
    have h2 := P.liveSumN_cntInc ρ n (k + 1) w hw
    simp only [liveSumN] at h2 ⊢
    rw [if_pos hw''] at h2 ⊢
    rw [h1]
    simp only [hinc', hst, hEv, ↓reduceIte]
    rw [← h2]
    ring
  have hprod : P.liveProd sc' (k + 1) w = P.liveProd (cntSc ρ n) (k + 1) w * S (k + 1) w := by
    have h1 : P.liveProd sc' k (Fin.tail w) = P.liveProd (cntSc ρ n) k (Fin.tail w) :=
      P.liveProd_congr k (fun τ hτ w ℓ => by simp only [hsc', if_neg (Nat.ne_of_lt hτ), mul_one])
        (Fin.tail w)
    simp only [liveProd]
    rw [if_pos hw'', if_pos hw'', h1]
    simp only [hsc', hst, hSv, hclampid _ (hS01 _ _ hw).1 (hS01 _ _ hw).2, ↓reduceIte]
    ring
  have hval := P.liveProd_cntSc ρ hρ1 n (k + 1) w hw
  simp only [dite_eq_ite]
  rw [hsum, hprod]
  split_ifs
  · rw [← hval]
    push_cast
    rw [add_div, Real.exp_add]
    ring
  · ring

/-- **MULT-FINAL** (algorithm.md §3, "With no live child use `DAz = DA/(1+λ)`. All availability
tests need only the fixed neighborhood at arrival"): at a level `t₀`, the cut multiplier times a
ball-local scalar `c ∈ [0,1]` of the terminal history agrees on live histories of length `t₀` with a
function of monomial gauge `multGauge n G₀` on the ball read of radius `R + 1` (the scalar of the
terminal history is put on the step at time `t₀ - 1`, decoded by `BallLocalW.next`; at `t₀ = 0` the
constant case `inMonoGauge_const`). -/
theorem mult_final {R : ℕ} {ρ : Factor d} (hρ1 : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (hρ : P.BallLocal R ρ)
    {c : Fn d} (hc : P.BallLocalW R c) (hc01 : ∀ t (w : Word d t), P.live w → 0 ≤ c t w ∧ c t w ≤ 1)
    (n : ℕ) {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (t₀ : ℕ) :
    ∃ f : Fn d, InMonoGauge P (PublicTable.ballRead P (R + 1)) (multGauge n G₀) f ∧
      ∀ w : Word d t₀, P.live w → f t₀ w = c t₀ w * cutMult ρ n G₀ t₀ w := by
  cases t₀ with
  | zero =>
    refine ⟨fun _ _ => c 0 (hroot d) * cutMult ρ n G₀ 0 (hroot d),
      (inMonoGauge_const P _ _).mono ?_, fun w _ => ?_⟩
    · obtain ⟨h0, h1, h2, -⟩ := cutMult_bounds hρ1 n hG₀ 0 (hroot d)
      obtain ⟨c0, c1⟩ := hc01 0 (hroot d) P.live_root
      rw [abs_of_nonneg (mul_nonneg c0 h0)]
      have := (Real.exp_pos G₀).le
      have hm : Real.exp G₀ ≤ multGauge n G₀ := by
        have := one_le_multGauge n hG₀
        unfold multGauge
        have h3 : 1 ≤ Real.sqrt ((⌊((n : ℝ) + 1) * G₀⌋₊ : ℝ) + 1) := by
          rw [Real.one_le_sqrt]; have := Nat.cast_nonneg (α := ℝ) ⌊((n : ℝ) + 1) * G₀⌋₊; linarith
        nlinarith
      nlinarith
    · rw [show w = hroot d from Subsingleton.elim _ _]
  | succ k =>
    obtain ⟨f, hf, hfv⟩ := P.mult_last hρ1 hρ (E := fun _ _ => 0) ⟨fun _ _ _ _ _ => 0,
      fun _ _ _ _ _ => rfl⟩ hc hc01 n hG₀ k
    refine ⟨f, hf, fun w hw => ?_⟩
    rw [hfv w hw]
    unfold cutMult
    simp


/-- **MULT-CHILD** (algorithm.md §3, "At that child (A1) gives `DAz = q(DA)_1/b_1` … The final trial
block can be moved to the preceding step"): at a level `t₀`, `w ↦ c(w) · cutMult(ext w (ℓs w))`
for a ball-local letter `ℓs` and a ball-local scalar `c ∈ [0,1]` agrees on live histories of
length `t₀` with a function of monomial gauge `multGauge n G₀` on the ball read of radius `R + 1`:
the counter step of the virtual move `(w, ℓs w)` and the scalar `c(w)` are added to the step at
time `t₀ - 1` (`BallLocalW.next`). -/
theorem mult_child {R : ℕ} {ρ : Factor d} (hρ1 : ∀ t w ℓ, 1 ≤ ρ t w ℓ) (hρ : P.BallLocal R ρ)
    {ℓs : ∀ t : ℕ, Word d t → Letter d} (hℓ : P.BallLocalW R ℓs)
    {c : Fn d} (hc : P.BallLocalW R c) (hc01 : ∀ t (w : Word d t), P.live w → 0 ≤ c t w ∧ c t w ≤ 1)
    (n : ℕ) {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (t₀ : ℕ) :
    ∃ f : Fn d, InMonoGauge P (PublicTable.ballRead P (R + 1)) (multGauge n G₀) f ∧
      ∀ w : Word d t₀, P.live w → f t₀ w = c t₀ w * cutMult ρ n G₀ (t₀ + 1) (ext w (ℓs t₀ w)) := by
  have hcS : P.BallLocalW R (fun t w => cntSc ρ n t w (ℓs t w) * c t w) :=
    BallLocalW.map₂ ((hρ.map (fun _ _ x => Real.exp (Real.log x -
      (⌈((n : ℝ) + 1) * Real.log x⌉₊ : ℝ) / ((n : ℝ) + 1)))).compW hℓ) hc (fun _ x y => x * y)
  have hcE : P.BallLocalW R (fun t w => cntInc ρ n t w (ℓs t w)) :=
    (hρ.map (fun _ _ x => ⌈((n : ℝ) + 1) * Real.log x⌉₊)).compW hℓ
  have hcS01 : ∀ t (w : Word d t), P.live w →
      0 ≤ cntSc ρ n t w (ℓs t w) * c t w ∧ cntSc ρ n t w (ℓs t w) * c t w ≤ 1 := by
    intro t w hw
    obtain ⟨a0, a1⟩ := cntSc_mem hρ1 n t w (ℓs t w)
    obtain ⟨c0, c1⟩ := hc01 t w hw
    exact ⟨mul_nonneg a0 c0, mul_le_one₀ a1 c0 c1⟩
  cases t₀ with
  | zero =>
    refine ⟨fun _ _ => c 0 (hroot d) * cutMult ρ n G₀ 1 (ext (hroot d) (ℓs 0 (hroot d))),
      (inMonoGauge_const P _ _).mono ?_, fun w _ => ?_⟩
    · obtain ⟨h0, h1, h2, -⟩ := cutMult_bounds hρ1 n hG₀ 1 (ext (hroot d) (ℓs 0 (hroot d)))
      obtain ⟨c0, c1⟩ := hc01 0 (hroot d) P.live_root
      rw [abs_of_nonneg (mul_nonneg c0 h0)]
      have hm : Real.exp G₀ ≤ multGauge n G₀ := by
        unfold multGauge
        have h3 : 1 ≤ Real.sqrt ((⌊((n : ℝ) + 1) * G₀⌋₊ : ℝ) + 1) := by
          rw [Real.one_le_sqrt]; have := Nat.cast_nonneg (α := ℝ) ⌊((n : ℝ) + 1) * G₀⌋₊; linarith
        have := (Real.exp_pos G₀).le
        nlinarith
      nlinarith
    · rw [show w = hroot d from Subsingleton.elim _ _]
  | succ k =>
    obtain ⟨f, hf, hfv⟩ := P.mult_last hρ1 hρ hcE hcS hcS01 n hG₀ k
    refine ⟨f, hf, fun w hw => ?_⟩
    rw [hfv w hw]
    have hc' : cntR ρ n (k + 1 + 1) (ext w (ℓs (k + 1) w)) =
        cntR ρ n (k + 1) w + cntInc ρ n (k + 1) w (ℓs (k + 1) w) := by
      simp only [cntR, ext, Fin.tail_cons, Fin.cons_zero, cntInc]
    have hD : Dw ρ (k + 1 + 1) (ext w (ℓs (k + 1) w)) = Dw ρ (k + 1) w * ρ (k + 1) w (ℓs (k + 1) w) := by
      simp only [Dw, ext, Fin.tail_cons, Fin.cons_zero]
    have hρ0 : 0 < ρ (k + 1) w (ℓs (k + 1) w) := by linarith [hρ1 (k + 1) w (ℓs (k + 1) w)]
    have hsc : cntSc ρ n (k + 1) w (ℓs (k + 1) w) *
        Real.exp ((cntInc ρ n (k + 1) w (ℓs (k + 1) w) : ℝ) / ((n : ℝ) + 1)) =
        ρ (k + 1) w (ℓs (k + 1) w) := by
      unfold cntSc
      rw [← Real.exp_add, sub_add_cancel, Real.exp_log hρ0]
    unfold cutMult
    rw [hc', hD]
    split_ifs
    · rw [← hsc]; ring
    · ring


end DirectedProblem

end CritFPTAS
