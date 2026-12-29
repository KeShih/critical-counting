import CritFPTAS.CA1V2_P16K2_T3
import CritFPTAS.CA1V2_P16K2_S
import CritFPTAS.CA1V2_P16K2_P1b

/-!
# P16K2-Skeptic. Lean evidence for the adversarial review of the second freeze (2026-12-27)

reports/P16K2-skeptic.md. Reviewed: `CA1V2_P16K2_I.lean` (route C), `CA1V2_P16K2_S.lean`
(route S), `CA1V2_P16K2_T3.lean` (the D0 Revision 8 text), `CA1V2_P16K2_P1b.lean`
(reports/P16K2-plan.md). No frozen file, D-file or root module is edited; this module only adds
lemmas. No `sorry`, no new axioms.

## 1. (T3) cannot make `OK` unsatisfiable (non-vacuity)

* `OK_congr`: `CA2.OK K ε p x` reads the readout constants `K` only through `Creq`, `Caux`,
  `Cball` (`ReadoutAdm`); the tube fields `ρu, ν, rv`, the radii `ru, rz, rvv, re` and `CQs`
  do not occur.
* `readout_Creq`, `readout_Caux`, `readout_Cball`: at `D0.readout` these are `2 · D0.contour`,
  `(D0.layout).Caux`, `D0.radius`, which take `(hd, ε)` only, so no revision of `D0.tube`
  (Revision 7 or the Revision 8 of (T3)) can change them.
* `OK_tube_free`: every readout with these three values has exactly the `OK` set of the installed
  plan. Hence the instance `exists_OK_d2` (scratch/ca1v2-rev5/check/RefutePlan.lean) and every
  large-instance `OK` witness survive Revision 8 unchanged.

## 2. What (T3) delivers (the two calibrations it is meant to pay)

* `sigSite_le`: `T3 → ρu · sigPrice · cperm ≤ χ / (8 cPiB25)` (one permanent signature site
  of first-degree constant at most `sigPrice` costs at most `χ/(8 cPiB25)` in R5).
* `sigSites_le`: with `|perm| ≤ cPiB25 ℰ` (`SCB25.target_pi_count_rObs`, `scoreB26_ge`) the
  first-degree signature total is at most `χ ℰ / 8`.
* `load_le`: `T3 → (ρu / a₀)² · b20C(δK) · (1 + ξ30) ≤ χ / 8` (the Schwarz-scaled B20 load).

## 3. The one-dart model (abstract; route C's dart price)

`N` optional clusters on the singleton sites of `Fin N`, all through one dart (so mutually
exclusive), each of weight `φ`: `Zq S = 1 + φ |S|`; removing the dart leaves `Aq ≡ 1`.
* `required_q`: `required Zq Aq T = (-φ)^{|T|} |T|!` (Ursell coefficients of the complete
  conflict graph).
* `cost_q`, `cost_q_ge`, **`cost_q_exp`**: `cost(Zq, Aq, δ) ≥ N! (‖φ‖ e^δ)^N ≥ (a/e)^N` with
  `a = N ‖φ‖ e^δ` the per-dart load at rate `δ`; **`cost_q_le`**: `cost ≤ ∑_{k ≤ N} a^k`
  (so `≤ 1/(1-a)` for `a < 1`). The removal price is bounded uniformly in `N` only below load
  `1`, and grows like `(a/e)^N` above load `e`: it is not controlled by any ℓ² bound on loads.

## 4. Route C keeps the dart content inside its pieces

* `single_le_cDart`: `cost(Fibre.optional, optAvoid {q}, δ) ≤ cDart δ q` (the `B = ∅` term).
* `WC2_ge`: every component through a dart `q` carries at least that removal price in `WC2`.
* **`p3bD_forces`**: `P3bD` (with `T2`, `T3`) forces, at every admissible point, every unmarked
  component `γ` and every dart `q` of `γ`,
  `‖raw γ‖ e^{δK|fp γ|} cperm^{|sig γ|} · cost(Fibre.optional, optAvoid {q}, δK) ≤ χℰ/4 + log B₀`;
* **`p4c2_forces`**: `P4c2` forces the square of the same quantity, for every component with a
  free mark, to be at most `2 (C_PI ρu)² M ℰ`.

So route C's `P3bD`, `P4c2` contain a pointwise per-dart bound of the `p2_forces` type (the
DartLoad content of round 5); §3 shows that the price is exponential in the number of clusters
through the dart as soon as their load exceeds `e`.

## 5. Route S: the dart-site load as a separate piece

* `exponent_sum_split`, `exponentS_split`: on `Site' = Fin (t+1) ⊕ Dart` the exponent is the
  signed first-order sum plus `b20C δ · (timeQS + dartQS)`.
* `P3dartS` (named, open): `b20C(δK) · dartQS ≤ χℰ/8`, the only place where the dart coupling
  enters route S; `P3aDSt` (named, open): the time-site part with budget `χℰ/8`;
  **`p3aDS_of_parts : P3aDSt → P3dartS → P16K2S.P3aDS`** (proved).

Hypotheses of the proved implications: exactly the named `Prop`s in their statements.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. `OK` does not read the tube -/

section OKfree

/-- `CA2.OK` reads the readout constants only through `Creq`, `Caux` and `Cball`. -/
theorem OK_congr {d : ℕ} {K K' : RDConst} {ε : ℝ} {p : Par} {x : Instc d}
    (h1 : K.Creq = K'.Creq) (h2 : K.Caux = K'.Caux) (h3 : K.Cball = K'.Cball) :
    CA2.OK K ε p x ↔ CA2.OK K' ε p x := by
  unfold CA2.OK AH.ReadoutAdm
  rw [h1, h2, h3]

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

theorem readout_Creq : (D0.readout hd ε h).Creq = 2 * D0.contour hd ε := rfl

theorem readout_Caux : (D0.readout hd ε h).Caux = (D0.layout hd ε).Caux := rfl

theorem readout_Cball : (D0.readout hd ε h).Cball = D0.radius hd ε := rfl

/-- **Tube revisions do not change `OK`.** Any readout whose `Creq`, `Caux`, `Cball` are the
tube-free D0 values (`2 · contour`, `layout.Caux`, `radius`, all functions of `(hd, ε)` only)
has exactly the `OK` set of the installed plan. -/
theorem OK_tube_free {m : ℕ} (Q : Quadrature d m) (K' : RDConst)
    (h1 : K'.Creq = 2 * D0.contour hd ε) (h2 : K'.Caux = (D0.layout hd ε).Caux)
    (h3 : K'.Cball = D0.radius hd ε) (p : Par) (x : Instc d) :
    CA2.OK K' ε p x ↔ CA2.OK (plan hd Q ε h).K ε p x :=
  OK_congr (h1.trans (readout_Creq hd ε h).symm) (h2.trans (readout_Caux hd ε h).symm)
    (h3.trans (readout_Cball hd ε h).symm)

end OKfree

/-! ## 2. What (T3) delivers -/

section T3cons
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- **(T3), first cap**: one permanent signature site of first-degree constant `sigPrice`,
priced `cperm = (B₀ ρ)⁻¹`, costs at most `χ / (8 cPiB25)`. -/
theorem sigSite_le (hT3 : T3 hd ε h) :
    D0.tube hd ε h * sigPrice hd ε h * altCore.cperm hd ε h ≤
      (D0.tolerance hd ε h).χ / (8 * cPiB25 d) := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
  have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hP := sigPrice_pos hd ε h
  have hc : (0 : ℝ) < cPiB25 d := by unfold cPiB25; positivity
  set X := D0.base0 hd ε h * (D0.tolerance hd ε h).ρ with hX
  have hX0 : 0 < X := mul_pos hB hρ
  have hm : min 1 X ≤ X := min_le_right _ _
  have hm0 : 0 ≤ min 1 X := le_min zero_le_one hX0.le
  have ht : D0.tube hd ε h ≤ (D0.tolerance hd ε h).χ * min 1 X /
      (8 * cPiB25 d * sigPrice hd ε h) := hT3.1
  have hcp : altCore.cperm hd ε h = X⁻¹ := rfl
  rw [hcp]
  calc D0.tube hd ε h * sigPrice hd ε h * X⁻¹
      ≤ (D0.tolerance hd ε h).χ * min 1 X / (8 * cPiB25 d * sigPrice hd ε h) *
          sigPrice hd ε h * X⁻¹ := by
        gcongr
    _ = (D0.tolerance hd ε h).χ * min 1 X / (8 * cPiB25 d) * X⁻¹ := by
        field_simp
    _ ≤ (D0.tolerance hd ε h).χ * X / (8 * cPiB25 d) * X⁻¹ := by
        gcongr
    _ = (D0.tolerance hd ε h).χ / (8 * cPiB25 d) := by
        field_simp

/-- **(T3), first cap, summed over the permanent set**: if at most `cPiB25 · E` permanent sites
carry a signature (as `|perm| ≤ cPiB25 ℰ`), their first-degree total is at most `χ E / 8`. -/
theorem sigSites_le (hT3 : T3 hd ε h) {E : ℝ} {N : ℕ} (hN : (N : ℝ) ≤ cPiB25 d * E) :
    (N : ℝ) * (D0.tube hd ε h * sigPrice hd ε h * altCore.cperm hd ε h) ≤
      (D0.tolerance hd ε h).χ * E / 8 := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hc : (0 : ℝ) < cPiB25 d := by unfold cPiB25; positivity
  have hs := sigSite_le hd ε h hT3
  have h0 : 0 ≤ D0.tube hd ε h * sigPrice hd ε h * altCore.cperm hd ε h := by
    have := (D0.tube_pos hd ε h).le
    have := (sigPrice_pos hd ε h).le
    have := (altCore.cperm_pos hd ε h).le
    positivity
  calc (N : ℝ) * (D0.tube hd ε h * sigPrice hd ε h * altCore.cperm hd ε h)
      ≤ (cPiB25 d * E) * ((D0.tolerance hd ε h).χ / (8 * cPiB25 d)) :=
        mul_le_mul hN hs h0 ((Nat.cast_nonneg N).trans hN)
    _ = (D0.tolerance hd ε h).χ * E / 8 := by
        field_simp

/-- **(T3), second cap**: the Schwarz-scaled B20 load at the support rate is at most `χ / 8`. -/
theorem load_le (hT3 : T3 hd ε h) :
    (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ 2 * SCCube.b20C (δK hd ε h) *
        (1 + (D0.tolerance hd ε h).ξ30) ≤ (D0.tolerance hd ε h).χ / 8 := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have ha := (D0.activity hd ε h).choose_spec.1
  have hb := b20C_pos (δK hd ε h) (δK_pos hd ε h)
  have ht0 := (D0.tube_pos hd ε h).le
  set Y := (D0.tolerance hd ε h).χ /
    (8 * SCCube.b20C (δK hd ε h) * (1 + (D0.tolerance hd ε h).ξ30)) with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have ht : D0.tube hd ε h ≤ (D0.activity hd ε h).choose * Real.sqrt Y := hT3.2
  have h1 : D0.tube hd ε h / (D0.activity hd ε h).choose ≤ Real.sqrt Y := by
    rw [div_le_iff₀ ha]
    linarith [mul_comm (Real.sqrt Y) (D0.activity hd ε h).choose]
  have h2 : (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ 2 ≤ Y := by
    calc (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ 2 ≤ Real.sqrt Y ^ 2 :=
          pow_le_pow_left₀ (div_nonneg ht0 ha.le) h1 2
      _ = Y := Real.sq_sqrt hY0
  have hpos : 0 < SCCube.b20C (δK hd ε h) * (1 + (D0.tolerance hd ε h).ξ30) := by positivity
  calc (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ 2 * SCCube.b20C (δK hd ε h) *
        (1 + (D0.tolerance hd ε h).ξ30)
      = (D0.tube hd ε h / (D0.activity hd ε h).choose) ^ 2 *
          (SCCube.b20C (δK hd ε h) * (1 + (D0.tolerance hd ε h).ξ30)) := by ring
    _ ≤ Y * (SCCube.b20C (δK hd ε h) * (1 + (D0.tolerance hd ε h).ξ30)) :=
        mul_le_mul_of_nonneg_right h2 hpos.le
    _ = (D0.tolerance hd ε h).χ / 8 := by
        rw [hY]
        field_simp

end T3cons

/-! ## 3. The one-dart model -/

section OneDart
variable {N : ℕ}

/-- `N` mutually exclusive clusters (one dart) on the singleton sites of `Fin N`, weight `φ`. -/
def Zq (φ : ℂ) (S : Finset (Fin N)) : ℂ := 1 + φ * (S.card : ℂ)

/-- The gas with the dart removed: only the empty placement. -/
def Aq : Finset (Fin N) → ℂ := fun _ => 1

/-- The Ursell coefficients of the complete conflict graph. -/
def rq (φ : ℂ) (T : Finset (Fin N)) : ℂ := (-φ) ^ T.card * (T.card.factorial : ℂ)

/-- The telescoping identity `∑_{m ≤ s} C(s,m) (-φ)^m m! (1 + φ (s - m)) = 1`. -/
theorem telescope (φ : ℂ) (s : ℕ) :
    ∑ m ∈ range (s + 1), ((s.choose m : ℕ) : ℂ) *
      ((-φ) ^ m * (m.factorial : ℂ) * (1 + φ * ((s - m : ℕ) : ℂ))) = 1 := by
  have key : ∀ m ∈ range (s + 1), ((s.choose m : ℕ) : ℂ) *
      ((-φ) ^ m * (m.factorial : ℂ) * (1 + φ * ((s - m : ℕ) : ℂ))) =
        (-φ) ^ m * (s.descFactorial m : ℂ) - (-φ) ^ (m + 1) * (s.descFactorial (m + 1) : ℂ) := by
    intro m _
    rw [Nat.descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  rw [sum_congr rfl key, Finset.sum_range_sub' (fun m => (-φ) ^ m * (s.descFactorial m : ℂ))]
  simp

/-- **The one-dart required part**: `required Zq Aq T = (-φ)^{|T|} |T|!`. -/
theorem required_q (φ : ℂ) (T : Finset (Fin N)) :
    Connected.required (Zq (N := N) φ) (Aq (N := N)) T = rq φ T := by
  refine altOpusPI.Decomp.required_unique (Zq (N := N) φ) (Aq (N := N)) (rq φ) (by simp [Zq]) (fun S => ?_) T
  have hsd : ∀ T ∈ S.powerset, rq φ T * Zq (N := N) φ (S \ T) =
      (-φ) ^ T.card * (T.card.factorial : ℂ) * (1 + φ * ((S.card - T.card : ℕ) : ℂ)) := by
    intro T hT
    rw [rq, Zq, card_sdiff_of_subset (mem_powerset.mp hT)]
  rw [sum_congr rfl hsd, Finset.sum_powerset_apply_card
    (fun k => (-φ) ^ k * (k.factorial : ℂ) * (1 + φ * ((S.card - k : ℕ) : ℂ)))]
  simp only [nsmul_eq_mul]
  rw [telescope φ S.card]
  rfl

/-- The one-dart removal price as a sum over site sets. -/
theorem cost_q (φ : ℂ) (δ : ℝ) :
    Connected.cost (Zq (N := N) φ) (Aq (N := N)) δ = ∑ T : Finset (Fin N),
      ‖φ‖ ^ T.card * (T.card.factorial : ℝ) * Real.exp (δ * (T.card : ℝ)) := by
  unfold Connected.cost
  refine sum_congr rfl fun T _ => ?_
  rw [required_q, rq, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]

/-- **Lower bound** (the full site set): `N! (‖φ‖ e^δ)^N ≤ cost`. -/
theorem cost_q_ge (φ : ℂ) (δ : ℝ) :
    (N.factorial : ℝ) * (‖φ‖ * Real.exp δ) ^ N ≤ Connected.cost (Zq (N := N) φ) (Aq (N := N)) δ := by
  rw [cost_q]
  have h1 := single_le_sum (f := fun T : Finset (Fin N) =>
      ‖φ‖ ^ T.card * (T.card.factorial : ℝ) * Real.exp (δ * (T.card : ℝ)))
    (fun T _ => by positivity) (mem_univ (univ : Finset (Fin N)))
  simp only [card_univ, Fintype.card_fin] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [mul_pow, mul_comm δ, Real.exp_nat_mul]
  ring

/-- **Exponential growth above load `e`**: `(a / e)^N ≤ cost`, `a = N ‖φ‖ e^δ`. -/
theorem cost_q_exp (φ : ℂ) (δ : ℝ) :
    ((N : ℝ) * ‖φ‖ * Real.exp δ / Real.exp 1) ^ N ≤ Connected.cost (Zq (N := N) φ) (Aq (N := N)) δ := by
  refine le_trans ?_ (cost_q_ge φ δ)
  have hf := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have he : Real.exp (N : ℝ) = Real.exp 1 ^ N := (Real.exp_one_pow N).symm
  rw [he, div_le_iff₀ hfac] at hf
  have hb : 0 ≤ (‖φ‖ * Real.exp δ) ^ N := by positivity
  have hE : 0 < Real.exp 1 ^ N := pow_pos (Real.exp_pos 1) N
  calc ((N : ℝ) * ‖φ‖ * Real.exp δ / Real.exp 1) ^ N
      = (N : ℝ) ^ N * (‖φ‖ * Real.exp δ) ^ N / Real.exp 1 ^ N := by
        rw [div_pow, mul_assoc, mul_pow]
    _ ≤ Real.exp 1 ^ N * (N.factorial : ℝ) * (‖φ‖ * Real.exp δ) ^ N / Real.exp 1 ^ N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf hb) hE.le
    _ = (N.factorial : ℝ) * (‖φ‖ * Real.exp δ) ^ N := by
        field_simp

/-- **Upper bound**: `cost ≤ ∑_{k ≤ N} a^k`, `a = N ‖φ‖ e^δ` (so `≤ 1/(1 - a)` for `a < 1`). -/
theorem cost_q_le (φ : ℂ) (δ : ℝ) :
    Connected.cost (Zq (N := N) φ) (Aq (N := N)) δ ≤
      ∑ k ∈ range (N + 1), ((N : ℝ) * ‖φ‖ * Real.exp δ) ^ k := by
  rw [cost_q]
  have hu : (univ : Finset (Finset (Fin N))) = (univ : Finset (Fin N)).powerset :=
    powerset_univ.symm
  rw [hu]
  have hrw : ∀ T ∈ (univ : Finset (Fin N)).powerset,
      ‖φ‖ ^ T.card * (T.card.factorial : ℝ) * Real.exp (δ * (T.card : ℝ)) =
        (fun k : ℕ => (k.factorial : ℝ) * (‖φ‖ * Real.exp δ) ^ k) T.card := by
    intro T _
    simp only
    rw [mul_pow, mul_comm δ, Real.exp_nat_mul]
    ring
  rw [sum_congr rfl hrw, Finset.sum_powerset_apply_card
    (fun k : ℕ => (k.factorial : ℝ) * (‖φ‖ * Real.exp δ) ^ k)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine sum_le_sum fun k hk => ?_
  have hb : 0 ≤ ‖φ‖ * Real.exp δ := by positivity
  have hd : ((N.choose k : ℕ) : ℝ) * (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
    have h1 : N.choose k * k.factorial ≤ N ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N k
    exact_mod_cast h1
  calc ((N.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * (‖φ‖ * Real.exp δ) ^ k)
      = ((N.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * (‖φ‖ * Real.exp δ) ^ k := by ring
    _ ≤ (N : ℝ) ^ k * (‖φ‖ * Real.exp δ) ^ k :=
        mul_le_mul_of_nonneg_right hd (pow_nonneg hb k)
    _ = ((N : ℝ) * ‖φ‖ * Real.exp δ) ^ k := by ring

end OneDart

/-! ## 4. Route C keeps the dart content inside its pieces -/

section RouteC
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- The `B = ∅` term of `cDart`: the price of removing `q` from the whole optional gas. -/
theorem single_le_cDart (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (δ : ℝ)
    (q : D8.Dart x) :
    Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
        (optAvoid hd Q ε h p x w η a u z v θ {q}) δ ≤
      cDart hd Q ε h p x w η a u z v θ δ q := by
  have hle := le_sup' (fun B : Finset (D8.Dart x) =>
    Connected.cost (optAvoid hd Q ε h p x w η a u z v θ (B.erase q))
      (optAvoid hd Q ε h p x w η a u z v θ (insert q B)) δ) (mem_univ ∅)
  have he : optAvoid hd Q ε h p x w η a u z v θ ((∅ : Finset (D8.Dart x)).erase q) =
      Fibre.optional hd Q ε h p x w η a u z v θ := by
    rw [erase_empty]
    exact funext (optAvoid_empty hd Q ε h p x w η a u z v θ hx hw)
  have hi : (insert q (∅ : Finset (D8.Dart x))) = {q} := rfl
  simp only [he, hi] at hle
  exact hle

/-- **Every component through a dart `q` carries the removal price of `q` in `WC2`.** -/
theorem WC2_ge (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (γ : Comp hd Q ε h p x w) {q : D8.Dart x} (hq : q ∈ dts hd Q ε h p x w γ.1) :
    ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
        Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
        Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
          (optAvoid hd Q ε h p x w η a u z v θ {q}) (δK hd ε h) ≤
      WC2 hd Q ε h p x w η a u z v θ γ := by
  unfold WC2
  have h0 : 0 ≤ ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
      Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ h0
  refine (single_le_cDart hd Q ε h p x w η a u z v θ hx hw (δK hd ε h) q).trans ?_
  unfold dartPrice
  rw [← mul_prod_erase _ _ hq]
  have hone : (1 : ℝ) ≤ ∏ q' ∈ (dts hd Q ε h p x w γ.1).erase q,
      cDart hd Q ε h p x w η a u z v θ (δK hd ε h) q' := by
    calc (1 : ℝ) = ∏ _q' ∈ (dts hd Q ε h p x w γ.1).erase q, (1 : ℝ) := prod_const_one.symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun q' _ => cDart_ge_one hd Q ε h p x w η a u z v θ hx hw (δK hd ε h) q')
  have hc0 := cDart_nonneg hd Q ε h p x w η a u z v θ (δK hd ε h) q
  exact le_mul_of_one_le_right hc0 hone

/-- **`P3bD` forces a pointwise one-dart removal bound** at every dart of every unmarked
component (the analogue of `p2_forces` for route C). -/
theorem p3bD_forces (h3b : P3bD) (hT2 : T2 hd ε h) (hT3 : T3 hd ε h)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g < x.t)
    (hn : x.t < x.P.S.card) (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (γ : Comp hd Q ε h p x w) (hs : singlesC hd Q ε h p x w γ = ∅)
    {q : D8.Dart x} (hq : q ∈ dts hd Q ε h p x w γ.1) :
    ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
        Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
        Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
          (optAvoid hd Q ε h p x w η a u z v θ {q}) (δK hd ε h) *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 + Real.log (D0.base0 hd ε h) := by
  have hsum := h3b hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hc0 := (altCore.cperm_pos hd ε h).le
  have hterm : WC2 hd Q ε h p x w η a u z v θ γ * altCore.cperm hd ε h ^
      (sigC hd Q ε h p x w γ).card ≤ unmarkedC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) := by
    unfold unmarkedC2
    have h1 := single_le_sum (f := fun γ' : Comp hd Q ε h p x w =>
        if singlesC hd Q ε h p x w γ' = ∅ then
          WC2 hd Q ε h p x w η a u z v θ γ' * altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ').card
        else 0)
      (fun γ' _ => by
        split_ifs
        · exact mul_nonneg (WC2_nonneg hd Q ε h p x w η a u z v θ γ') (pow_nonneg hc0 _)
        · exact le_rfl) (mem_univ γ)
    simpa only [hs, if_true] using h1
  calc ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
        Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
        Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
          (optAvoid hd Q ε h p x w η a u z v θ {q}) (δK hd ε h) *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card
      ≤ WC2 hd Q ε h p x w η a u z v θ γ * altCore.cperm hd ε h ^
          (sigC hd Q ε h p x w γ).card :=
        mul_le_mul_of_nonneg_right (WC2_ge hd Q ε h p x w η a u z v θ hx hw γ hq)
          (pow_nonneg hc0 _)
    _ ≤ unmarkedC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) := hterm
    _ ≤ _ := hsum

/-- The term `A = marks γ` of the load at a free mark `j` of `γ`. -/
theorem markedAtC2_ge (γ : Comp hd Q ε h p x w) {j : Fin x.t}
    (hj : j ∈ marksC hd Q ε h p x w γ) :
    WC2 hd Q ε h p x w η a u z v θ γ * altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card ≤
      markedAtC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j := by
  have hc0 := (altCore.cperm_pos hd ε h).le
  have hsub : singlesC hd Q ε h p x w γ ⊆ marksC hd Q ε h p x w γ := by
    intro i hi
    simp only [singlesC, marksC, mem_filter, mem_univ, true_and] at hi ⊢
    intro he
    rw [he] at hi
    simp at hi
  have hF0 : ∀ (γ' : Comp hd Q ε h p x w) (A : Finset (Fin x.t)),
      0 ≤ (if j ∈ A ∧ singlesC hd Q ε h p x w γ' ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ' then
        WC2 hd Q ε h p x w η a u z v θ γ' * altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ').card
      else 0) := by
    intro γ' A
    split_ifs
    · exact mul_nonneg (WC2_nonneg hd Q ε h p x w η a u z v θ γ') (pow_nonneg hc0 _)
    · exact le_rfl
  have h1 : (if j ∈ marksC hd Q ε h p x w γ ∧ singlesC hd Q ε h p x w γ ⊆ marksC hd Q ε h p x w γ ∧
      marksC hd Q ε h p x w γ ⊆ marksC hd Q ε h p x w γ then
        WC2 hd Q ε h p x w η a u z v θ γ * altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card
      else 0) = WC2 hd Q ε h p x w η a u z v θ γ *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card :=
    if_pos ⟨hj, hsub, subset_refl _⟩
  have h2 := single_le_sum (fun A _ => hF0 γ A) (mem_univ (marksC hd Q ε h p x w γ))
  have h3 : (∑ A : Finset (Fin x.t),
      (if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ then
        WC2 hd Q ε h p x w η a u z v θ γ * altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card
      else 0)) ≤ markedAtC2 hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j := by
    unfold markedAtC2
    exact single_le_sum (f := fun γ' : Comp hd Q ε h p x w => ∑ A : Finset (Fin x.t),
        (if j ∈ A ∧ singlesC hd Q ε h p x w γ' ⊆ A ∧ A ⊆ marksC hd Q ε h p x w γ' then
          WC2 hd Q ε h p x w η a u z v θ γ' * altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ').card
        else 0)) (fun γ' _ => sum_nonneg fun A _ => hF0 γ' A) (mem_univ γ)
  rw [h1] at h2
  exact h2.trans h3

/-- **`P4c2` forces the same pointwise bound, squared**, at every dart of every component with
a free mark. -/
theorem p4c2_forces (h4 : P4c2) (hT2 : T2 hd ε h) (hT3 : T3 hd ε h)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g < x.t)
    (hn : x.t < x.P.S.card) (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (γ : Comp hd Q ε h p x w) {j : Fin x.t} (hj : j ∈ marksC hd Q ε h p x w γ)
    {q : D8.Dart x} (hq : q ∈ dts hd Q ε h p x w γ.1) :
    (‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
        Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
        Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
          (optAvoid hd Q ε h p x w η a u z v θ {q}) (δK hd ε h) *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card) ^ 2 ≤
      2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * P4R.schurM hd ε h *
        scoreE hd Q ε h p x w η a := by
  have hsq := h4 hd Q ε h p x hT2 hT3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hc0 := (altCore.cperm_pos hd ε h).le
  have hcost := Connected.cost_nonneg (Fibre.optional hd Q ε h p x w η a u z v θ)
    (optAvoid hd Q ε h p x w η a u z v θ {q}) (δK hd ε h)
  have hbase : 0 ≤ ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ *
        Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
        Connected.cost (Fibre.optional hd Q ε h p x w η a u z v θ)
          (optAvoid hd Q ε h p x w η a u z v θ {q}) (δK hd ε h) *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card := by
    positivity
  have hle := (mul_le_mul_of_nonneg_right (WC2_ge hd Q ε h p x w η a u z v θ hx hw γ hq)
      (pow_nonneg hc0 (sigC hd Q ε h p x w γ).card)).trans
    (markedAtC2_ge hd Q ε h p x w η a u z v θ γ hj)
  have hj2 := single_le_sum (f := fun j' => markedAtC2 hd Q ε h p x w η a u z v θ
      (altCore.cperm hd ε h) j' ^ 2) (fun j' _ => sq_nonneg _) (mem_univ j)
  exact (pow_le_pow_left₀ hbase hle 2).trans (hj2.trans hsq)

end RouteC

/-! ## 5. Route S: the dart-site load as a separate piece (a proved refinement of `P3aDS`) -/

section RouteS
open P16K2S

/-- The B20 square load of a gas on a sum site space splits into its two site kinds. -/
theorem exponent_sum_split {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Z : Finset (α ⊕ β) → ℂ) (δ : ℝ) :
    Connected.exponent Z δ = (∑ C : Connected.Piece (α ⊕ β), Connected.coeff Z C.val).re +
      SCCube.b20C δ *
        ((∑ a : α, ((Connected.system (α ⊕ β)).load δ (fun C => ‖Connected.coeff Z C.val‖)
            univ (Sum.inl a)) ^ 2) +
          ∑ b : β, ((Connected.system (α ⊕ β)).load δ (fun C => ‖Connected.coeff Z C.val‖)
            univ (Sum.inr b)) ^ 2) := by
  unfold Connected.exponent SCCube.PlacementSys.Qsum
  rw [Fintype.sum_sum_type]

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

/-- The dart-site part of the route S square load at rate `δ`: `∑_q (load_q)²`, `load_q` the
support-priced optional coefficient mass through the matrix output dart `q`. -/
def dartQS (δ : ℝ) : ℝ :=
  ∑ q : D8.Dart x, ((Connected.system (altAgy.Site' x)).load δ
    (fun C => ‖Connected.coeff (optionalS hd Q ε h p x w η a u z v θ) C.val‖) univ (Sum.inr q)) ^ 2

/-- The time-site part of the route S square load at rate `δ`. -/
def timeQS (δ : ℝ) : ℝ :=
  ∑ s : Fin (x.t + 1), ((Connected.system (altAgy.Site' x)).load δ
    (fun C => ‖Connected.coeff (optionalS hd Q ε h p x w η a u z v θ) C.val‖) univ (Sum.inl s)) ^ 2

theorem exponentS_split (δ : ℝ) :
    Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) δ =
      (∑ C : Connected.Piece (altAgy.Site' x),
          Connected.coeff (optionalS hd Q ε h p x w η a u z v θ) C.val).re +
        SCCube.b20C δ * (timeQS hd Q ε h p x w η a u z v θ δ + dartQS hd Q ε h p x w η a u z v θ δ) :=
  exponent_sum_split _ δ

end RouteS

/-- **(P3dartS) The dart-site load of route S** (the only place where the dart coupling enters
route S): `b20C(δK) · ∑_q load_q² ≤ χℰ/8`. Not part of the paper's (B27), which is over time
sites; it is the ℓ² fan-in of arms at a dart. -/
def P3dartS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    SCCube.b20C (δK hd ε h) * dartQS hd Q ε h p x w η a u z v θ (δK hd ε h) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8

/-- **(P3aDS_t) The time-site part of `P3aDS`** (the paper's (B27)–(B29) on time sites), with
budget `χℰ/8`. -/
def P3aDSt : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ G : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → List (Fin d) → ℝ,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      changes (P16K.P3.condPot x.t (G (Score.view hd Q ε h p x η) a)) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    (∑ C : Connected.Piece (altAgy.Site' x),
        Connected.coeff (P16K2S.optionalS hd Q ε h p x w η a u z v θ) C.val).re +
      SCCube.b20C (δK hd ε h) * timeQS hd Q ε h p x w η a u z v θ (δK hd ε h) +
        P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] ≤
      G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8

/-- **`P3aDS` from its time-site and dart-site parts** (proved). -/
theorem p3aDS_of_parts (ht : P3aDSt) (hq : P3dartS) : P16K2S.P3aDS := by
  intro d m hd Q ε h p x hT2 hT3 hx hg hn hex u hu hu' z hz hz' v hv
  obtain ⟨G, hvar, hterm⟩ := ht hd Q ε h p x hT2 hT3 hx hg hn hex u hu hu' z hz hz' v hv
  refine ⟨G, hvar, fun w hw hm η hη a θ => ?_⟩
  have h1 := hterm w hw hm η hη a θ
  have h2 := hq hd Q ε h p x hT2 hT3 hx hg hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  rw [exponentS_split hd Q ε h p x w η a u z v θ (δK hd ε h), mul_add]
  linarith

end CritFPTAS.CA1V2J.P16.P16K2Skeptic
end

#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.OK_congr
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.OK_tube_free
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.sigSite_le
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.sigSites_le
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.load_le
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.telescope
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.required_q
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.cost_q
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.cost_q_ge
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.cost_q_exp
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.cost_q_le
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.single_le_cDart
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.WC2_ge
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.p3bD_forces
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.markedAtC2_ge
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.p4c2_forces
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.exponent_sum_split
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.exponentS_split
#print axioms CritFPTAS.CA1V2J.P16.P16K2Skeptic.p3aDS_of_parts
#print axioms CritFPTAS.CA1V2J.P16.P16K2.kbdGoal_of_v2
#print axioms CritFPTAS.CA1V2J.P16.P16K2S.kbdGoal_of_v2S
#print axioms CritFPTAS.CA1V2J.P16.P16K2.D0Text8.T2T3_D08
