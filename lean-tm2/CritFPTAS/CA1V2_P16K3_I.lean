import CritFPTAS.CA1V2_P16K2_S
import CritFPTAS.CA1V2_P16K_P4

/-!
# P16K3. The normalized component interior (p16-p4cx follow-up, 2026-12-27)

reports/P16K3-plan.md. Reason: Codex's refutation of the frozen `P16K.P4`
(scratch/ca1v2-P16P4cx, re-checked in scratch/p16k3: `K3Check.not_P4`, `no_multiplier`,
`not_P4c`, `not_P4K`, `every_paid_score`). A long preceding stretch of stopped links ending at a
wall is one Part, hence one component in Lean and one row "extended by a preceding string of
stopped links" in the paper (ties.md:48, packets.md:85). Its raw weight is a product of `k` link
gains `e^{νκ}|E_r|` with `|E_r| ≥ 1/(2r+2)` at criticality, so its square beats every admissible
score at the vacant atom. The paper prices such links only after the (B21) normalization by
`b_i = max(1, α H_i)`, `H_i ∝ d'_i` (combination.md:32–40, placement.md:32–45), and pays the
extrapolation `D Σ log b_i` once in the exponent; its R2 uses the normalized weights.

## The corrected target (§2)

`NormCoreInterior` keeps the node goal and the component structure (`altCore.FineSys`: marks,
singletons, signatures, classes) and changes exactly three things against
`altCore.FineCoreInterior`:

1. **Normalized gas.** The optional gas `Zn` and the class sums `Rn` are arbitrary (any finite site
   type); the link to D8 is the explicit signed clause
   `‖Copies.normalized D k‖ ≤ e^E · cost(Zn, Rn D k, δ) / Wt D` (the (W2)+(B20)+(B21) estimate;
   for the unnormalized gas it is `Fibre.signed_bound` / `signedS_bound` with
   `E = exponent`). `E` carries the global marker-extrapolation cost.
2. **Log-peel R2.** `Σ_j log(1 + markedAt_j²)` in place of `Σ_j markedAt_j²`: the exact
   per-site factor of `Copies.total_step` (CA1V2_P16_Ties.lean:144; Codex's `P4logS`).
   R5 and R2 are one joint inequality with budget `2(linear + χℰ + log B₀)`.
3. **Free admissible score.** `∃ f, Nonneg f ∧ Paid f` (as the frozen `P16.Interior`), in place of
   the fixed `euStatic`; `Paid` is the exponential moment, so the score can be large only on
   rare atoms.

## Proved here (no `sorry`, standard axioms)

* `LogPeel.totalSq_le_log`, `LogPeel.mass_le`, `LogPeel.paired_le_log` (generic; the proof of
  Codex's `LogPeel.total/paired_le/paired_of_sum`, CA1V2_P16K2_P4cS_cx.lean, restated because that
  module is under active edit).
* **`kbd_of_normCore`, `kbdGoal_of_normCore : (∀ OK → NormCoreInterior) → P16.KbdGoal`.**
* `normCore_of_fineCore : OK → (T2) → altCore.FineCoreInterior C_PI → NormCoreInterior` and
  `normCore_of_fineCoreS : OK → P16K2.T2 → P16K2S.FineCoreInteriorS C_PI → NormCoreInterior`:
  the new target is a common weakening of both frozen targets (no new content).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2
open Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Log-peel (generic) -/

namespace LogPeel

/-- Exact multiplicative loss under successive deletions (`Copies.total_step`). -/
theorem totalSq_le_log {ι : Type} [DecidableEq ι] [Fintype ι]
    (f : Finset ι → ℝ) (q : ι → Finset ι → ℝ)
    (hf : ∀ T, 0 ≤ f T) (hq : ∀ j A, 0 ≤ q j A)
    (hp : Copies.Peel f q) (U : Finset ι) :
    Copies.totalSq f U ≤
      f ∅ ^ 2 * Real.exp (∑ j ∈ U, Real.log (1 + Copies.weight q j ^ 2)) := by
  induction U using Finset.induction_on with
  | empty => simp [Copies.totalSq]
  | @insert j U hj ih =>
    rw [sum_insert hj, Real.exp_add, Real.exp_log (by positivity), mul_left_comm]
    exact (Copies.total_step f q hf hq hp j U hj).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

section System

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
  {P : DirectedProblem V d} {w : Word d t}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Z : Finset ι → ℂ}
  {R : Witness.Sig (permBare P w) → Copies.Key d t → Finset ι → ℂ} {δ : ℝ}
  (S : altCore.FineSys P w Z R δ)

/-- The tie masses are dominated by the derived polymer cost (`FineSys.classes_le_cost`). -/
theorem mass_le {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (D : Witness.Sig (permBare P w)) (b : Copies.Key d t → ℂ) {E : ℝ}
    (hsb : ∀ k ∈ K, ‖b k‖ ≤ Real.exp E *
      (Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D))
    (J : Finset (Fin t)) :
    Copies.mass P w K b J ≤ Real.exp E / B *
      altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) S.pcompat J := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (S.classes_le_cost hB hr K J D) (by positivity : 0 ≤ Real.exp E / B))
  rw [← mul_assoc, div_mul_cancel₀ _ hB.ne', Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  unfold Copies.contribution
  split_ifs
  · exact hsb k hk
  · rw [mul_zero]

private lemma exp_two_mul (X : ℝ) : Real.exp (2 * X) = Real.exp X ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

/-- **The paired form from a component system with the log-peel budget.** One joint inequality
`2(E + unmarked) + Σ_j log(1 + markedAt_j²) ≤ 2(l + loss + log B)` bounds the paired form by
`e^{2l + 2 loss}`. -/
theorem paired_le_log (hd : 2 ≤ d) (Q : Quadrature d m)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (D : Witness.Sig (permBare P w)) (b : Copies.Key d t → ℂ) {E l loss : ℝ}
    (hsb : ∀ k ∈ K, ‖b k‖ ≤ Real.exp E *
      (Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D))
    (hs : 2 * (E + S.unmarked (B * r)⁻¹) +
        ∑ j, Real.log (1 + S.markedAt (B * r)⁻¹ j ^ 2) ≤
      2 * (l + loss + Real.log B)) :
    Copies.paired P Q w K b ≤ Real.exp (2 * l + 2 * loss) := by
  set c := (B * r)⁻¹ with hc_def
  have hc : 0 ≤ c := (inv_pos.mpr (mul_pos hB hr)).le
  let f := altNamed.Polymer.cost S.pmk (S.pwt c) S.pcompat
  let q := altNamed.Polymer.charge S.pmk (S.pwt c)
  let qs := ∑ j, Real.log (1 + S.markedAt c j ^ 2)
  have hw := S.pwt_nonneg hc
  have hf : ∀ J, 0 ≤ f J := altNamed.Polymer.cost_nonneg hw
  have hq : ∀ j A, 0 ≤ q j A := altNamed.Polymer.charge_nonneg hw
  have hp : Copies.Peel f q := altNamed.Polymer.cost_peel hw
  have hs1 : Copies.totalSq f univ ≤ f ∅ ^ 2 * Real.exp qs := by
    refine (totalSq_le_log f q hf hq hp _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_eq ?_)) (sq_nonneg _))
    simp_rw [q, altNamed.Polymer.charge_weight, S.markedAt_eq]
    rfl
  have hem : f ∅ ≤ Real.exp (S.unmarked c) := by
    rw [← S.unmarked_eq]
    exact altNamed.Polymer.cost_empty_le hw
  have hB2 : (0 : ℝ) < B ^ 2 := by positivity
  have hfin : Real.exp (2 * (E + S.unmarked c) + qs) ≤ Real.exp (2 * l + 2 * loss) * B ^ 2 := by
    rw [show B ^ 2 = Real.exp (2 * Real.log B) by rw [exp_two_mul, Real.exp_log hB],
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hs])
  have hid : (Real.exp E / B) ^ 2 * (Real.exp (S.unmarked c) ^ 2 * Real.exp qs) =
      Real.exp (2 * (E + S.unmarked c) + qs) / B ^ 2 := by
    rw [Real.exp_add, exp_two_mul, Real.exp_add]
    field_simp
  calc Copies.paired P Q w K b
      ≤ ∑ J ∈ (univ : Finset (Fin t)).powerset, Copies.mass P w K b J ^ 2 :=
        Copies.square_mass P w K b Q hd
    _ ≤ (Real.exp E / B) ^ 2 * Copies.totalSq f univ := by
        rw [Copies.totalSq, Finset.mul_sum]
        refine sum_le_sum fun J _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (sum_nonneg fun k _ => Copies.c_nonneg P w b J k)
          (mass_le S hB hr K D b hsb J) 2
    _ ≤ (Real.exp E / B) ^ 2 * (f ∅ ^ 2 * Real.exp qs) :=
        mul_le_mul_of_nonneg_left hs1 (sq_nonneg _)
    _ ≤ (Real.exp E / B) ^ 2 * (Real.exp (S.unmarked c) ^ 2 * Real.exp qs) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hf _) hem 2) (Real.exp_pos _).le) (sq_nonneg _)
    _ = Real.exp (2 * (E + S.unmarked c) + qs) / B ^ 2 := hid
    _ ≤ Real.exp (2 * l + 2 * loss) := by
        rw [div_le_iff₀ hB2]
        exact hfin

end System
end LogPeel

/-! ## 2. The normalized component interior -/

section Norm
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

/-- **One point of the normalized interior**: a finite site type, a normalized optional gas `Zn`,
normalized class sums `Rn`, a rate `δ`, an exponent `E` (optional exponent plus the global
marker-extrapolation cost) and a component system over `(Zn, Rn)`, such that the true signed
class coefficients obey the signed clause and R5 and R2 hold jointly in log-peel form. -/
def NormAt (f : Units hd Q ε h p x) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (θ : Fin x.t → Fin m) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (Zn : Finset ι → ℂ)
    (Rn : Witness.Sig (permBare x.P w) → Copies.Key d x.t → Finset ι → ℂ) (δ E : ℝ)
    (S : altCore.FineSys x.P w Zn Rn δ),
    (∀ D k, ‖Copies.normalized hd Q ε h p x w η a u z v θ D k‖ ≤
      Real.exp E * (Connected.cost Zn (Rn D k) δ /
        Witness.wt (permBare x.P w) (D0.base0 hd ε h) (KBDTol.ρ (D0.tolerance hd ε h)) D)) ∧
    2 * (E + S.unmarked (altCore.cperm hd ε h)) +
        ∑ j, Real.log (1 + S.markedAt (altCore.cperm hd ε h) j ^ 2) ≤
      2 * (linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w +
        (D0.tolerance hd ε h).χ * scoreB26 (D6.Grid (plan hd Q ε h) p x) x.P
          (D6.hidden x (plan hd Q ε h) p) (pay hd Q ε h p x f) (D0.obstacle hd ε) w η a +
        Real.log (D0.base0 hd ε h))

/-- The normalized core at one input point, for all live words, samples, covers and orders. -/
def NormCore (f : Units hd Q ε h p x) (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    NormAt hd Q ε h p x f r u z v w η a θ

/-- **The normalized component interior** (constants first; free admissible score). -/
def NormCoreInterior : Prop :=
  (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ f : Units hd Q ε h p x, Nonneg hd Q ε h p x f ∧ Paid hd Q ε h p x f ∧
    ∃ r : Input hd Q ε h p x, NormCore hd Q ε h p x f r u z v

/-- **`out.kbd` at one instance from the normalized interior.** -/
theorem kbd_of_normCore (hx : OK (plan hd Q ε h).K ε p x)
    (hc : NormCoreInterior hd Q ε h p x) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (plan hd Q ε h).K.ρu (plan hd Q ε h).K.ν (plan hd Q ε h).K.rv (plan hd Q ε h).K.CB
        x.n x.T := by
  by_cases ht : x.t ≤ (plan hd Q ε h).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨f, hf, hp, r, hr⟩ :=
      hc (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    apply altAgyR2.square_of_live_charge_indep hd Q ε h p x hx
      (data hd Q ε h p x f r hf hp) hu hz hv
    intro w η a hw hmask
    refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw, hmask⟩ η a,
      fun hl hη θ D => ?_⟩
    obtain ⟨ι, iF, iD, Zn, Rn, δ, E, S, hsb, hj⟩ := hr w hl hmask η hη a θ
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    rw [mul_assoc 2 (D0.tolerance hd ε h).χ]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
    exact LogPeel.paired_le_log S hd Q hB hρ (Copies.names hd Q ε h p x w) D _
      (fun k _ => hsb D k) hj
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

/-! ## 3. The two frozen targets are instances -/

private lemma log_one_add_sq_le (y : ℝ) : Real.log (1 + y ^ 2) ≤ y ^ 2 :=
  (Real.log_le_sub_one_of_pos (x := 1 + y ^ 2) (by positivity)).trans_eq (by ring)

/-- The first-freeze target (time sites) implies the normalized interior, under (T2). -/
theorem normCore_of_fineCore (hx : OK (plan hd Q ε h).K ε p x)
    (hT2 : D0.tube hd ε h ≤
      altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hc : altCore.FineCoreInterior hd Q ε h p x (altOpusPI.C_PI hd ε h)) :
    NormCoreInterior hd Q ε h p x := by
  intro ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := hc ht hn hex u hu hu' z hz hz' v hv
  have ht1 : 1 ≤ x.t := by omega
  refine ⟨altAgy.euStatic hd Q ε h p x, altAgy.euStatic_nonneg hd Q ε h p x,
    altAgy.euStatic_paid hd Q ε h p x ht1, r, ?_⟩
  intro w hw hm η hη a θ
  obtain ⟨δ, hδ, S, hR5, hsq⟩ := hr w hw hm η hη a θ
  have hχ := altCore.sq_le_chi hd ε h (altOpusPI.one_le_C_PI hd ε h) (altAgyR2.G_R2 hd ε) hT2
  have hE0 := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hlog : ∑ j, Real.log (1 + S.markedAt (altCore.cperm hd ε h) j ^ 2) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a :=
    ((sum_le_sum fun j _ => log_one_add_sq_le _).trans hsq).trans
      (mul_le_mul_of_nonneg_right hχ hE0)
  refine ⟨Fin (x.t + 1), inferInstance, inferInstance,
    Fibre.optional hd Q ε h p x w η a u z v θ, Fibre.restrict hd Q ε h p x w η a u z v θ, δ,
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ, S,
    fun D k => Fibre.signed_bound hd Q ε h p x w η a u z v θ hx hw hδ D k, ?_⟩
  change _ ≤ 2 * (linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
      (Score.view hd Q ε h p x η) a u z v) w +
    (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a + Real.log (D0.base0 hd ε h))
  linarith only [hR5, hlog]

/-- The route-S target (`Site'` gas) implies the normalized interior, under `P16K2.T2`. -/
theorem normCore_of_fineCoreS (hx : OK (plan hd Q ε h).K ε p x) (hT2 : P16K2.T2 hd ε h)
    (hc : P16K2S.FineCoreInteriorS hd Q ε h p x (altOpusPI.C_PI hd ε h)) :
    NormCoreInterior hd Q ε h p x := by
  intro ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := hc ht hn hex u hu hu' z hz hz' v hv
  have ht1 : 1 ≤ x.t := by omega
  refine ⟨altAgy.euStatic hd Q ε h p x, altAgy.euStatic_nonneg hd Q ε h p x,
    altAgy.euStatic_paid hd Q ε h p x ht1, r, ?_⟩
  intro w hw hm η hη a θ
  obtain ⟨δ, hδ, S, hR5, hsq⟩ := hr w hw hm η hη a θ
  have hconst := altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) hT2
    (C := altOpusPI.C_PI hd ε h)
  have hc' : 2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 *
      (altNamed.bound (1 / 2) (altAgyR2.thetaR2 hd ε) (altAgyR2.G_R2 hd ε) ^ 2 *
        D0.envelope hd ε h + 1) ≤ (D0.tolerance hd ε h).χ := hconst
  have hχ : 2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * P4R.schurM hd ε h ≤
      (D0.tolerance hd ε h).χ := by
    unfold P4R.schurM
    exact hc'
  have hE0 := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hlog : ∑ j, Real.log (1 + S.markedAt (altCore.cperm hd ε h) j ^ 2) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a :=
    ((sum_le_sum fun j _ => log_one_add_sq_le _).trans hsq).trans
      (mul_le_mul_of_nonneg_right hχ hE0)
  refine ⟨altAgy.Site' x, inferInstance, inferInstance,
    P16K2S.optionalS hd Q ε h p x w η a u z v θ, P16K2S.restrictS hd Q ε h p x w η a u z v θ, δ,
    Connected.exponent (P16K2S.optionalS hd Q ε h p x w η a u z v θ) δ, S,
    fun D k => P16K2S.signedS_bound hd Q ε h p x w η a u z v θ hx hw hδ D k, ?_⟩
  change _ ≤ 2 * (linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
      (Score.view hd Q ε h p x η) a u z v) w +
    (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a + Real.log (D0.base0 hd ε h))
  linarith only [hR5, hlog]

end Norm

/-- **`P16.KbdGoal` from the normalized component interior.** -/
theorem kbdGoal_of_normCore
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        NormCoreInterior hd Q ε h p x) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx => kbd_of_normCore hd Q ε h p x hx (hc hd Q ε h p x hx)

/-- The first-freeze assembly factors through the normalized interior. -/
theorem kbdGoal_of_T2_fineCore_via_norm
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        altCore.FineCoreInterior hd Q ε h p x (altOpusPI.C_PI hd ε h)) :
    P16.KbdGoal :=
  kbdGoal_of_normCore fun hd Q ε h p x hx =>
    normCore_of_fineCore hd Q ε h p x hx (hT2 hd ε h) (hc hd Q ε h p x hx)

/-- The route-S assembly factors through the normalized interior. -/
theorem kbdGoal_of_T2_fineCoreS_via_norm
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T2 hd ε h)
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        P16K2S.FineCoreInteriorS hd Q ε h p x (altOpusPI.C_PI hd ε h)) :
    P16.KbdGoal :=
  kbdGoal_of_normCore fun hd Q ε h p x hx =>
    normCore_of_fineCoreS hd Q ε h p x hx (hT2 hd ε h) (hc hd Q ε h p x hx)

end CritFPTAS.CA1V2J.P16.P16K3
end
