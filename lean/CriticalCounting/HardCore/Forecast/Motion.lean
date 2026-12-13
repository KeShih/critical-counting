import CriticalCounting.HardCore.Forecast.RawRowTrial

/-!
# Raw L² motion on a deterministic interval, without a time-length loss

Apply with signed z at each live row; freeze its value *and sign* after
the first comparison end, using C=1 and D=0 then. An artificial end may
carry a nonzero true value. The state may encode the whole prefix.
All d children are averaged with their original weights.

Integration notes (review). Scope. Abstract real scalar process on a d-ary state tree with uniform raw slot weights. `level` is the expectation at depth n; `raw` (RawRowTrial) is the summed cost over depths < n. Under `Local`, for every state: D ≥ 0, C ∈ [0,1], loss E_i z(child_i)² − z² ≤ D, drift (z − C·E_i z(child_i))² ≤ K(1−C)D. Then `squared_motion` gives E(z_n − z_0)² ≤ (4+8K)·E Σ_{t<n} D_t, independent of n. This is the real, scalar, p = 2, β = 0 one-interval case of the V-bound in (T3) of App. D.2, with the scalar forms of the (T1) loss and drift lines as hypotheses. The potential 4(z−w)²+2(a²−w²) with w ↦ Cw mirrors the paper's R_j = W_j X_s telescoping. A stop is C = 1, D = 0, which forces all children to carry the same frozen z. Not formalized: the physical instance (z = (−1)^depth·q, C = b̄ or 0, D = `RealPair.defect` with mismatch 8, K = 2·`RealPair.centDen`) and its bridge from RealDefect.lean. No concatenation lemma exists for `level`/`raw`, so additivity over disjoint intervals and the partition supremum V(F) are not proved here. Also not formalized: the h(M) weights and (T2) for p < 2, the perturbation term J(F) and its dyadic chain, lifts, (A4)/(A4e), (H1b). Unrelated to (U15)–(U19) and the PrefixDensity modules, and to the order induction (I). README row 'D: … (T1)–(T3) …' remains open. Review finding (major, scope): the bridge RealDefect → Motion.Local (drift with K = 2·centDen via Cov² ≤ (1−b̄²)E(δ−c)², and the physical state construction) is stated only in the helper's prose, so neither module closes a recorded open item; (T1)–(T3) remain open.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-motion (sha256 e9382c5f...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.RawRowTrial.Motion
open AngularLoss

variable {d : ℕ} {S : Type*}

def level (child : S → Fin d → S) (f : S → ℝ) : ℕ → S → ℝ
  | 0, s => f s
  | n+1, s => slotAvg (fun i => level child f n (child s i))

def potential (z w a : ℝ) : ℝ := 4 * z^2 - 8*w*z + (2*w^2 + 2*a^2)

lemma potential_start (a : ℝ) : potential a a a = 0 := by
  unfold potential; ring

lemma potential_end (z : ℝ) {w a : ℝ} (hw : 0 ≤ w * (a - w)) :
    (z - a)^2 ≤ potential z w a := by
  unfold potential
  linarith only [hw, sq_nonneg (z-w), sq_nonneg ((z-w)+(a-w))]

lemma admissible_step {w a c : ℝ} (hw : 0 ≤ w * (a - w))
    (hc : c ∈ Set.Icc (0:ℝ) 1) : 0 ≤ (c*w) * (a-c*w) := by
  have h := mul_nonneg hc.1
    (add_nonneg hw (mul_nonneg (sub_nonneg.mpr hc.2) (sq_nonneg w)))
  linarith only [h]

private lemma drift_young {K D c r : ℝ} (hk : 0 ≤ K) (hD : 0 ≤ D)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hr : r^2 ≤ K*(1-c)*D) (w : ℝ) :
    8*w*r ≤ 2*(1-c^2)*w^2 + 8*K*D := by
  have h : 8*w*r ≤ 2*(1-c)*w^2 + 8*K*D := by
    rcases lt_or_eq_of_le hc.2 with h | h
    · apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
      linarith only [hr, sq_nonneg ((1-c)*w-2*r)]
    · subst c
      have hr0 : r = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using hr) (sq_nonneg r))
      rw [hr0]
      linarith only [mul_nonneg hk hD]
  linarith only [h, mul_nonneg (mul_nonneg hc.1 (sub_nonneg.mpr hc.2)) (sq_nonneg w)]

/-- Local potential comparison. K=2·centDen in the scalar covariance
bound; the value at a stopped row can be arbitrary if it is frozen. -/
theorem potential_step (hd : 2 ≤ d) {K D c z : ℝ} (y : Fin d → ℝ)
    (hk : 0 ≤ K) (hD : 0 ≤ D) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (he : slotAvg (fun i => y i ^ 2) - z^2 ≤ D)
    (hr : (z - c * slotAvg y)^2 ≤ K*(1-c)*D) (w a : ℝ) :
    slotAvg (fun i => potential (y i) (c*w) a) ≤
      potential z w a + (4+8*K)*D := by
  unfold potential
  rw [slotAvg_add, slotAvg_sub, slotAvg_mul, slotAvg_mul, slotAvg_const hd]
  linarith only [he, drift_young hk hD hc hr w]

section Run

variable (child : S → Fin d → S) (z C D : S → ℝ) {K : ℝ}

/-- Hypotheses refer only to the current state and its d prospective
children. In particular, they impose no zero terminal boundary. -/
structure Local (K : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ D s
  damp : ∀ s, C s ∈ Set.Icc (0:ℝ) 1
  loss : ∀ s, slotAvg (fun i => z (child s i) ^ 2) - z s ^ 2 ≤ D s
  drift : ∀ s, (z s - C s * slotAvg (fun i => z (child s i))) ^ 2 ≤
    K * (1 - C s) * D s

theorem level_bound (hd : 2 ≤ d) (hk : 0 ≤ K) (h : Local child z C D K)
    (n : ℕ) (s : S) (a w : ℝ) (hw : 0 ≤ w*(a-w)) :
    level child (fun t => (z t - a)^2) n s ≤
      potential (z s) w a + (4+8*K) * raw child D n s := by
  induction n generalizing s w with
  | zero =>
    rw [level, raw, mul_zero, add_zero]
    exact potential_end (z s) hw
  | succ n ih =>
    rw [level, raw]
    have hs := potential_step hd (fun i => z (child s i)) hk (h.nonneg s)
      (h.damp s) (h.loss s) (h.drift s) w a
    have hw' := admissible_step hw (h.damp s)
    refine (slotAvg_mono (fun i => ih (child s i) (C s*w) hw')).trans ?_
    rw [slotAvg_add, slotAvg_mul]
    linarith only [hs]

/-- Apply freshly at any interval start with its raw history frozen.
Comparison costs add over disjoint time intervals. -/
theorem squared_motion (hd : 2 ≤ d) (hk : 0 ≤ K) (h : Local child z C D K)
    (n : ℕ) (s : S) :
    level child (fun t => (z t - z s)^2) n s ≤ (4+8*K) * raw child D n s := by
  have hw : 0 ≤ z s * (z s - z s) := by simp
  simpa only [potential_start, zero_add] using level_bound child z C D hd hk h n s (z s) (z s) hw

end Run

end CriticalCounting.RawRowTrial.Motion
