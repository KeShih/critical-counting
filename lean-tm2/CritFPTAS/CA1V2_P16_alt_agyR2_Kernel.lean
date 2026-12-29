import CritFPTAS.CA1V2_P16_alt_agyR2_Rows
import CritFPTAS.CA1V2_P16_alt_named_R2
import CritFPTAS.CA1V2_P16_alt_named_Polymer
import CritFPTAS.CA1V2_P21_Length

/-!
# CA-1 v2, P16 (`altAgyR2`). Unified R2 kernel, polymer/word Peel bridge, exact constants, and Revision-4 tube hypothesis

Unifies our `indepSets`-restricted Peel chain (`CA1V2_P16_alt_agyR2_Peel.lean`), our
all-channel row bounds (`CA1V2_P16_alt_agyR2_Rows.lean`), and `altNamed`'s sorry-free
polymer/word Peel infrastructure (`CA1V2_P16_alt_named_R2.lean`,
`CA1V2_P16_alt_named_Polymer.lean`):

1. **Exact free/permanent degree cancellation** (`stageUnit_eq_three_replayUnit`,
   `fullReserve_replay_factor`): shows why placing `3 * replayUnit d` into `D0.tube`'s
   denominator `b₀` cancels `(3 * replayUnit d) ^ n` on BOTH permanent marks (`1 / (B₀ * b₀)`)
   and free marks (`D0.tube = a₀ / b₀`) simultaneously.
2. **Unified `thetaR2` kernel and `indepSets`-restricted Peel chain**:
   - `KnR2`, `boundR2`, `rateR2`, `ConstR2` at continuation price
     `thetaR2 hd ε = max (altNamed.contPrice hd ε) (d⁻¹ * exp (D0.early hd ε)) < 1`,
     covering W3 continuations, K5 `.stop` links, and K6 projection arms simultaneously.
   - `PeelR2Indep`, `JointPeelR2Indep`, `WordJointR2Indep`, `PolymerJointR2Indep`,
     connecting `altNamed.Polymer.cost_peel` + `Polymer.charge_weight` + `Polymer.cost_empty_le`
     to `LiveCopyIndep` → `KBDBody` → `P16.KbdGoal` (`kbdGoal_of_peelR2`,
     `kbdGoal_of_wordR2_indep`, `kbdGoal_of_polymerR2_indep`).
3. **Concrete D8 span-to-kernel & channel-to-rate bridges**:
   - `G_R2 hd ε = D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4` (`= altNamed.namedG`):
     `d0_span_admissible`, `span_free_G_R2`, `sep_le_of_word_span`, `shape_le_KnR2`.
   - Explicit channel ceiling `C_chan hd ε h` dominating all 5 proved channel constants
     (`.fore` non-`stat`, `.fore` `stat`, `.fore` `.z4`, `.stop` non-`.z4`,
     `.phys`/`.aux`/`.mat` non-`.z4`), plus direct single-entry bridges `fore_nonstat_to_KnR2`
     and `stat_bStat_to_rateR2`.
4. **ONE named Revision-4 tube domination hypothesis (`TubeDomR4`)**:
   - `TubeDomR4 hd ε h C Γ : D0.tube hd ε h ≤ tubeCapR4 hd ε h C Γ`, strictly determined
     before `D0.tube`, simultaneously implying `altNamed.DegreeTube hd ε h Γ` (Obstruction 2's
     `3 * replayUnit d`), `ConstR2 hd Q ε h (1 / 2) C (G_R2 hd ε)`,
     `altNamed.ConstP hd Q ε h (1 / 2) (altNamed.contPrice hd ε) C (G_R2 hd ε)`, and
     `altNamed.NamedConst hd Q ε h C (G_R2 hd ε)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 altNamed altAgy

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Free/permanent degree cancellation for Revision 4 (`3 * replayUnit d` in `b₀`) -/

section DegreeCancellation

/-- `altNamed.stageUnit d` is definitionally `3 * altAgy.replayUnit d`. -/
theorem stageUnit_eq_three_replayUnit (d : ℕ) :
    altNamed.stageUnit d = 3 * altAgy.replayUnit d := rfl

/-- Exact algebraic factorization of the replay-weighted occurrence reserve in
`pinned_term_bound_uncond`:
`(a₀ ^ (n - k) / (B₀ ^ (1 + k) * b₀ ^ n)) * (3 * replayUnit d) ^ n`
`= B₀⁻¹ * ((3 * replayUnit d) / (B₀ * b₀)) ^ k * ((a₀ / b₀) * (3 * replayUnit d)) ^ (n - k)`.
Putting `3 * replayUnit d` in `b₀` (the denominator of the activity-limited tube `a₀ / b₀`)
simultaneously cancels `3 * replayUnit d` on ALL `k` permanent marks AND ALL `n - k` free
marks. (Before Revision 7 this was stated with `D0.tube = a₀ / b₀`.) -/
theorem fullReserve_replay_factor_act {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
    {n k : ℕ} (hkn : k ≤ n) :
    let a₀ := (D0.activity hd ε h).choose
    let B₀ := D0.base0 hd ε h
    let b₀ := Copies.divisor hd ε h
    (a₀ ^ (n - k) / (B₀ ^ (1 + k) * b₀ ^ n)) * (3 * altAgy.replayUnit d) ^ n =
      B₀⁻¹ * ((3 * altAgy.replayUnit d) / (B₀ * b₀)) ^ k *
        ((a₀ / b₀) * (3 * altAgy.replayUnit d)) ^ (n - k) := by
  dsimp only
  have hB : D0.base0 hd ε h ≠ 0 := (zero_lt_one.trans_le (D0.base0_ge hd ε h)).ne'
  have hb : Copies.divisor hd ε h ≠ 0 := (Copies.divisor_pos hd ε h).ne'
  have hnk : n = k + (n - k) := (Nat.add_sub_of_le hkn).symm
  conv_lhs => rw [hnk]
  rw [Nat.add_sub_cancel_left]
  simp only [pow_add, pow_one, mul_pow, div_pow]
  field_simp [hB, hb]

/-- Revision 7 (`D0.tube ≤ a₀ / b₀`, `D0.tube_le_act`): the tube form of
`fullReserve_replay_factor_act` holds with `≤`. -/
theorem fullReserve_replay_factor {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
    {n k : ℕ} (hkn : k ≤ n) :
    let a₀ := (D0.activity hd ε h).choose
    let B₀ := D0.base0 hd ε h
    let b₀ := Copies.divisor hd ε h
    B₀⁻¹ * ((3 * altAgy.replayUnit d) / (B₀ * b₀)) ^ k *
        (D0.tube hd ε h * (3 * altAgy.replayUnit d)) ^ (n - k) ≤
      (a₀ ^ (n - k) / (B₀ ^ (1 + k) * b₀ ^ n)) * (3 * altAgy.replayUnit d) ^ n := by
  have he := fullReserve_replay_factor_act hd ε h hkn
  dsimp only at he ⊢
  rw [he]
  have hB : 0 < D0.base0 hd ε h := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hb : 0 < Copies.divisor hd ε h := Copies.divisor_pos hd ε h
  have hR1 := altAgy.replayUnit_pos d
  have hR : 0 < 3 * altAgy.replayUnit d := mul_pos (by norm_num) hR1
  have ht : 0 ≤ D0.tube hd ε h := (D0.tube_pos hd ε h).le
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht hR.le)
    (mul_le_mul_of_nonneg_right (D0.tube_le_act hd ε h) hR.le) _) (by positivity)

end DegreeCancellation

/-! ## 2. Unified `thetaR2` kernel, `indepSets`-restricted Peel / Word / Polymer chains -/

section UnifiedKernel
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (make hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "C₀" => (D0.obstacle hd ε)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)

/-- Unified R2 kernel at degree price `pd` and unified continuation price `thetaR2 hd ε`. -/
def KnR2 (pd : ℝ) (G : ℕ) (j i : Fin x.t) : ℝ :=
  altNamed.kernel pd (thetaR2 hd ε) G (altNamed.cutoff hd Q ε h p x) j i

/-- Schur constant of `KnR2`. -/
def boundR2 (pd : ℝ) (G : ℕ) : ℝ :=
  altNamed.bound pd (thetaR2 hd ε) G

/-- Unified R2 named rate with free degree price `pd` and continuation price `thetaR2 hd ε`. -/
def rateR2 (pd C : ℝ) (G : ℕ) (w : Word d x.t) (η : H₀) (b : Fin x.t → ℝ) (j : Fin x.t) : ℝ :=
  altNamed.rateP hd Q ε h p x pd (thetaR2 hd ε) C G w η b j

/-- Unified R2 constant inequality. -/
def ConstR2 (pd C : ℝ) (G : ℕ) : Prop :=
  altNamed.ConstP hd Q ε h pd (thetaR2 hd ε) C G

theorem boundR2_half (G : ℕ) :
    boundR2 hd ε (1 / 2) G = 8 * ((G : ℝ) + 1) / (1 - thetaR2 hd ε) ^ 2 :=
  altNamed.bound_half G

/-- **R2 + R2′ + R5 in Peel form at `thetaR2`, restricted to `η.1 ∈ indepSets x.P.G x.P.S`**. -/
def PeelR2Indep (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (pd C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀),
  ∃ b, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∀ (θ : Fin x.t → Fin m) (s : Witness.Sig (permBare x.P w)),
  ∃ (f : Finset (Fin x.t) → ℝ) (q : Fin x.t → Finset (Fin x.t) → ℝ),
    (∀ J, altNamed.massAt hd Q ε h p x w η a u z v θ s J ≤ f J) ∧
    (∀ j A, 0 ≤ q j A) ∧
    Copies.Peel f q ∧
    f ∅ ≤ Real.exp (linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
      (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2) ∧
    (∀ j, Copies.weight q j ≤ rateR2 hd Q ε h p x pd C G w η b j)

/-- **Fibre-majorant Peel form at `thetaR2` with `indepSets`**. -/
def JointPeelR2Indep (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (pd C : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀),
  ∃ b, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ (δ : ℝ) (q : Fin x.t → Finset (Fin x.t) → ℝ), 0 < δ ∧
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
        Real.log (Fibre.joint hd Q ε h p x w η a u z v θ δ ∅) ≤
      linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
          Real.log (D0.base0 hd ε h) ∧
    (∀ j A, 0 ≤ q j A) ∧
    Copies.Peel (Fibre.joint hd Q ε h p x w η a u z v θ δ) q ∧
    (∀ j, Copies.weight q j ≤ rateR2 hd Q ε h p x pd C G w η b j)

/-- **Word-charge form at `thetaR2` with `indepSets` and stage factor `3 * replayUnit d`**. -/
def WordJointR2Indep (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C Γ : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀),
  ∃ b, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
        Real.log (Fibre.joint hd Q ε h p x w η a u z v θ δ ∅) ≤
      linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
        (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
          Real.log (D0.base0 hd ε h) ∧
    ∃ (q : Fin x.t → Finset (Fin x.t) → ℝ) (ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ),
      (∀ j A, 0 ≤ q j A) ∧
      Copies.Peel (Fibre.joint hd Q ε h p x w η a u z v θ δ) q ∧
      (∀ j, Copies.weight q j ≤ (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
        ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) + C * (L₀).K.ρu * b j) ∧
      ∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ G * (k + 1) + l then
        C * (L₀).K.ρu * ((L₀).K.ρu * (3 * altAgy.replayUnit d * Γ)) ^ k *
          thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0

/-- **Polymer-model form at `thetaR2` with `indepSets`**: bridges `altNamed.Polymer` directly
to `Fibre.joint` and `PeelR2Indep`. Once `Fibre.joint` is dominated by a finite compatible
polymer system `(P, mk, wt, compat)` whose unmarked total weight satisfies R5 and whose
marked-at-`j` total weight is bounded by shape-indexed word charges + class-1 `b`,
`Polymer.cost_peel`, `Polymer.charge_weight`, and `Polymer.cost_empty_le` close `PeelR2Indep`
automatically. -/
def PolymerJointR2Indep (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C Γ : ℝ) (G : ℕ) : Prop :=
  ∀ w, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : H₀), η.1 ∈ indepSets x.P.G x.P.S → ∀ (a : A₀),
  ∃ b, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∀ θ : Fin x.t → Fin m,
    ∃ (δ : ℝ) (P : Type) (_ : Fintype P) (_ : DecidableEq P)
      (mk : P → Finset (Fin x.t)) (wt : P → ℝ) (compat : P → P → Bool)
      (ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ),
      0 < δ ∧
      (∀ γ, 0 ≤ wt γ) ∧
      (∀ J, Fibre.joint hd Q ε h p x w η a u z v θ δ J ≤
        altNamed.Polymer.cost mk wt compat J) ∧
      (Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
          (∑ γ ∈ univ.filter (fun γ : P => mk γ = ∅), wt γ) ≤
        linear (play hd Q ε h p x f₀ r (Score.view hd Q ε h p x η) a u z v) w +
          (τ₀).χ * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a / 2 +
            Real.log (D0.base0 hd ε h)) ∧
      (∀ j, (∑ γ ∈ univ.filter (fun γ : P => j ∈ mk γ), wt γ) ≤
        (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
          ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) + C * (L₀).K.ρu * b j) ∧
      (∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ G * (k + 1) + l then
        C * (L₀).K.ρu * ((L₀).K.ρu * (3 * altAgy.replayUnit d * Γ)) ^ k *
          thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0)

theorem peelR2_of_jointR2 (hx : OK (L₀).K ε p x) {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    {pd C : ℝ} {G : ℕ} (hJ : JointPeelR2Indep hd Q ε h p x r u z v pd C G) :
    PeelR2Indep hd Q ε h p x r u z v pd C G := by
  intro w hw hm η hη a
  obtain ⟨b, hb, hJ'⟩ := hJ w hw hm η hη a
  refine ⟨b, hb, fun θ s => ?_⟩
  obtain ⟨δ, q, hδ, h1, hq, hpeel, hwq⟩ := hJ' θ
  set E := Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ
  set F := Fibre.joint hd Q ε h p x w η a u z v θ δ
  set B := D0.base0 hd ε h
  have hB : 0 < B := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hF : 0 < F ∅ := zero_lt_one.trans_le (Fibre.empty_ge hd Q ε h p x w η a u z v θ δ)
  have hc0 : 0 ≤ Real.exp E / B := by positivity
  refine ⟨fun J => Real.exp E / B * F J, q,
    fun J => Fibre.dominates hd Q ε h p x w η a u z v θ δ hx hw hδ s J, hq, ?_, ?_, hwq⟩
  · intro j T hj
    have he := mul_le_mul_of_nonneg_left (hpeel j T hj) hc0
    rw [Finset.mul_sum] at he
    exact he.trans_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  · dsimp only
    have he := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log hF, Real.exp_add _ (Real.log B), Real.exp_log hB] at he
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    exact he

theorem jointPeelR2_of_wordR2 {r : Input hd Q ε h p x} {u : U3} {z v : ℂ} {C Γ : ℝ}
    (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) {G : ℕ} (hT : altNamed.DegreeTube hd ε h Γ)
    (hW : WordJointR2Indep hd Q ε h p x r u z v C Γ G) :
    JointPeelR2Indep hd Q ε h p x r u z v (1 / 2) C G := by
  intro w hw hm η hη a
  obtain ⟨b, hb, hW'⟩ := hW w hw hm η hη a
  refine ⟨b, hb, fun θ => ?_⟩
  obtain ⟨δ, hδ, h1, q, ch, hq, hpeel, hlw, hch⟩ := hW' θ
  have hΓ' : 0 ≤ 3 * altAgy.replayUnit d * Γ :=
    mul_nonneg (mul_nonneg (by norm_num) (altAgy.replayUnit_pos d).le) hΓ
  have hT' : (L₀).K.ρu * (3 * altAgy.replayUnit d * Γ) ≤ 1 / 2 := hT
  refine ⟨δ, q, hδ, h1, hq, hpeel, ?_⟩
  exact altNamed.weight_le_rateP hd Q ε h p x hT' hΓ' hC (thetaR2_pos hd ε).le G w η b q ch hlw hch

theorem peelR2_of_polymerR2 (hx : OK (L₀).K ε p x) {r : Input hd Q ε h p x} {u : U3} {z v : ℂ}
    {C Γ : ℝ} (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) {G : ℕ} (hT : altNamed.DegreeTube hd ε h Γ)
    (hP : PolymerJointR2Indep hd Q ε h p x r u z v C Γ G) :
    PeelR2Indep hd Q ε h p x r u z v (1 / 2) C G := by
  intro w hw hm η hη a
  obtain ⟨b, hb, hP'⟩ := hP w hw hm η hη a
  refine ⟨b, hb, fun θ s => ?_⟩
  obtain ⟨δ, P, _, _, mk, wt, compat, ch, hδ, hwt, hdom, hR5, hmark, hch⟩ := hP' θ
  set E := Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ
  set B := D0.base0 hd ε h
  have hB : 0 < B := zero_lt_one.trans_le (D0.base0_ge hd ε h)
  have hc0 : 0 ≤ Real.exp E / B := by positivity
  have hpeel : Copies.Peel (altNamed.Polymer.cost mk wt compat) (altNamed.Polymer.charge mk wt) :=
    altNamed.Polymer.cost_peel hwt
  have hqnn : ∀ j A, 0 ≤ altNamed.Polymer.charge mk wt j A :=
    altNamed.Polymer.charge_nonneg hwt
  have hΓ' : 0 ≤ 3 * altAgy.replayUnit d * Γ :=
    mul_nonneg (mul_nonneg (by norm_num) (altAgy.replayUnit_pos d).le) hΓ
  have hT' : (L₀).K.ρu * (3 * altAgy.replayUnit d * Γ) ≤ 1 / 2 := hT
  have hlw : ∀ j, Copies.weight (altNamed.Polymer.charge mk wt) j ≤
      (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
        ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) + C * (L₀).K.ρu * b j := by
    intro j
    rw [altNamed.Polymer.charge_weight]
    exact hmark j
  refine ⟨fun J => Real.exp E / B * altNamed.Polymer.cost mk wt compat J,
    altNamed.Polymer.charge mk wt, fun J => ?_, hqnn, ?_, ?_, ?_⟩
  · exact (Fibre.dominates hd Q ε h p x w η a u z v θ δ hx hw hδ s J).trans
      (mul_le_mul_of_nonneg_left (hdom J) hc0)
  · intro j T hj
    have he := mul_le_mul_of_nonneg_left (hpeel j T hj) hc0
    rw [Finset.mul_sum] at he
    exact he.trans_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  · dsimp only
    have h0 := altNamed.Polymer.cost_empty_le (mk := mk) (compat := compat) hwt
    have hexp := Real.exp_le_exp.mpr hR5
    rw [Real.exp_add, Real.exp_add _ (Real.log B), Real.exp_log hB] at hexp
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    exact (mul_le_mul_of_nonneg_left h0 (Real.exp_pos E).le).trans hexp
  · exact altNamed.weight_le_rateP hd Q ε h p x hT' hΓ' hC (thetaR2_pos hd ε).le G w η b
      (altNamed.Polymer.charge mk wt) ch hlw hch

/-- **R6 (unified `thetaR2` + `indepSets`)**: `PeelR2Indep` + `ConstR2` → `LiveCopyIndep`. -/
theorem liveCopyIndep_of_peelR2 (ht : 1 ≤ x.t) {pd C : ℝ} (hpd0 : 0 ≤ pd) (hpd1 : pd < 1)
    (G : ℕ) (hc : ConstR2 hd Q ε h pd C G) (r : Input hd Q ε h p x) {u : U3} {z v : ℂ}
    (hB : PeelR2Indep hd Q ε h p x r u z v pd C G) :
    LiveCopyIndep hd Q ε h p x f₀ r u z v := by
  intro w hw hm η hη a θ s
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  obtain ⟨b, hb, hB'⟩ := hB w hw hm η hη a
  obtain ⟨f, q, hmass, hq, hpeel, hf0, hwq⟩ := hB' θ s
  refine ⟨f, q, hmass, hq, hpeel, hf0, ?_⟩
  have hS := scoreB26_ge_one K₀ x.P X₀ (pay hd Q ε h p x f₀)
    (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a
  have hS0 : 0 ≤ scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := zero_le_one.trans hS
  have hsq : ∑ j, Copies.weight q j ^ 2 ≤ ∑ j, rateR2 hd Q ε h p x pd C G w η b j ^ 2 :=
    sum_le_sum fun j _ =>
      pow_le_pow_left₀ (sum_nonneg fun A _ => hq j A) (hwq j) 2
  have hL := altNamed.loadsP hd Q ε h p x ht hpd0 hpd1 (thetaR2_pos hd ε).le
    (thetaR2_lt_one hd ε h) G w hbr η a hb (C := C)
  exact (hsq.trans hL).trans (mul_le_mul_of_nonneg_right hc hS0)

/-- Interior hypothesis for `PeelR2Indep`. -/
def PeelInteriorR2Indep (pd C : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, PeelR2Indep hd Q ε h p x r u z v pd C G

/-- Interior hypothesis for `WordJointR2Indep`. -/
def WordInteriorR2Indep (C Γ : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, WordJointR2Indep hd Q ε h p x r u z v C Γ G

/-- Interior hypothesis for `PolymerJointR2Indep`. -/
def PolymerInteriorR2Indep (C Γ : ℝ) (G : ℕ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
  ∀ v ∈ InterpLog.tube (L₀).K.rv,
  ∃ r : Input hd Q ε h p x, PolymerJointR2Indep hd Q ε h p x r u z v C Γ G

/-- `out.kbd` at one instance from `PeelInteriorR2Indep` + `ConstR2`. -/
theorem kbd_of_peelR2_indep (hx : OK (L₀).K ε p x) {pd C : ℝ} (hpd0 : 0 ≤ pd) (hpd1 : pd < 1)
    (G : ℕ) (hc : ConstR2 hd Q ε h pd C G) (hi : PeelInteriorR2Indep hd Q ε h p x pd C G) :
    KBDBody hd x.P Q (M₀).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  have ht1 : 1 ≤ x.t := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ht1⟩ := hx
    exact ht1
  by_cases ht : x.t ≤ (L₀).block.g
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
    obtain ⟨r, hB⟩ := hi (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    exact square_of_live_indep hd Q ε h p x hx hu hz hv f₀ r
      (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x ht1)
      (liveCopyIndep_of_peelR2 hd Q ε h p x ht1 hpd0 hpd1 G hc r hB)
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end UnifiedKernel

/-! ## 3. Concrete D8 span coefficient `G_R2`, span-to-kernel bridge, and channel ceiling `C_chan` -/

section ConcreteConstants
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- Exact `(W3)` span coefficient at `D0` parameters (`= altNamed.namedG hd ε`). -/
def G_R2 : ℕ := D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4

theorem G_R2_eq_namedG : G_R2 hd ε = altNamed.namedG hd ε := rfl

theorem sitePrice_eq_G_R2 :
    D0.sitePrice d (D0.small hd ε) =
      G_R2 hd ε * (D0.gap d (D0.small hd ε) + 1) * (D0.roles d + 1) := rfl

/-- `D0.span d (D0.small hd ε)` satisfies `P21.initial_span`'s admissibility condition `g + 2 ≤ c₁`. -/
theorem d0_span_admissible :
    D0.gap d (D0.small hd ε) + 2 ≤ D0.span d (D0.small hd ε) := by
  unfold D0.span ConcreteCA1.L.cSpanT
  omega

/-- Every completed free word produced from `D2.spans` at `D0.gap` has `u.span ≤ G_R2 * u.deg + u.l`
(combining `P21.initial_span` and `SC.Words.span_free`). -/
theorem span_free_G_R2 {t R : ℕ} {s : Source d t} {P : Finset ℕ} {f : List (Item d)}
    (hs : s ∈ D2.sources d t) (hr : 1 ≤ R)
    (hp : ∀ i ∈ P, i ≤ t) (h0 : 0 ∈ P) (ht : t ∈ P)
    (hf : some f ∈ SC.Phi.finals (D0.gap d (D0.small hd ε))
      ((D2.spans (D0.gap d (D0.small hd ε)) t (D2.support R s ∪ P)).map (D2.item R s P))) :
    ∀ u ∈ SC.Phi.words f, u.span ≤ G_R2 hd ε * u.deg + u.l := by
  have hg2 : 2 ≤ D0.gap d (D0.small hd ε) := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hinit := P21.initial_span hs hr (le_trans (by decide : 1 ≤ 2) hg2) hp h0 ht
    (d0_span_admissible hd ε)
  exact SC.Words.span_free hinit hg2 hf

/-- Any two sites inside a word's interval `[u.s, u.e]` have separation `≤ u.span`. -/
theorem sep_le_of_word_span {t : ℕ} {u : WWord d} {j i : Fin t}
    (hj : j.val ∈ Icc u.s u.e) (hi : i.val ∈ Icc u.s u.e) :
    altNamed.sep j i ≤ u.span := by
  obtain ⟨hjs, hje⟩ := mem_Icc.mp hj
  obtain ⟨his, hie⟩ := mem_Icc.mp hi
  have hspan : u.span = u.e + 1 - u.s := rfl
  rw [hspan]
  unfold altNamed.sep
  omega

/-- Any marked-word shape `(deg, l)` with `1 ≤ deg`, `deg - 1 < cutoff`, `l < cutoff`, and
`sep j i ≤ G_R2 * deg + l` is dominated by `KnR2 (1 / 2) G_R2 j i`. -/
theorem shape_le_KnR2 {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d)
    {j i : Fin x.t} {deg l : ℕ} (hdeg : 1 ≤ deg)
    (hk : deg - 1 < altNamed.cutoff hd Q ε h p x)
    (hl : l < altNamed.cutoff hd Q ε h p x)
    (hsep : altNamed.sep j i ≤ G_R2 hd ε * deg + l) :
    ((1 / 2 : ℝ) ^ (deg - 1)) * thetaR2 hd ε ^ l ≤
      KnR2 hd Q ε h p x (1 / 2) (G_R2 hd ε) j i := by
  have hsep' : altNamed.sep j i ≤ G_R2 hd ε * ((deg - 1) + 1) + l := by
    rwa [Nat.sub_add_cancel hdeg]
  exact altNamed.shape_le_kernel (by norm_num) (thetaR2_pos hd ε).le hk hl hsep'

/-- Concrete channel constant floor covering all 5 channel bounds proved in
`CA1V2_P16_alt_agyR2_Rows.lean` (including the `√3` combinator from `paid1_combine_three`).
Depends ONLY on `(d, ε)` before `D0.tube`. -/
def C_chan : ℝ :=
  Real.sqrt 3 * (6 * ((d : ℝ) - 1) *
    (1 + Real.sqrt (statConst hd ε h) + |D0.proj5 hd ε| +
      altAgy.outputConst d * D0.reserve hd ε h))

theorem C_chan_pos : 0 < C_chan hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < (d : ℝ) - 1 := by linarith
  have h2 : 0 ≤ Real.sqrt (statConst hd ε h) := Real.sqrt_nonneg _
  have h3 : 0 ≤ |D0.proj5 hd ε| := abs_nonneg _
  have h4 : 0 ≤ altAgy.outputConst d * D0.reserve hd ε h :=
    mul_nonneg (altAgy.outputConst_nonneg d) (D0.reserve_pos hd h).le
  unfold C_chan
  positivity

theorem C_fore_W_le_C_chan : ((d : ℝ) - 1) ≤ C_chan hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hsq : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have hrest : 1 ≤ 1 + Real.sqrt (statConst hd ε h) + |D0.proj5 hd ε| +
      altAgy.outputConst d * D0.reserve hd ε h := by
    have := Real.sqrt_nonneg (statConst hd ε h)
    have := abs_nonneg (D0.proj5 hd ε)
    have := mul_nonneg (altAgy.outputConst_nonneg d) (D0.reserve_pos hd h).le
    linarith
  unfold C_chan
  calc ((d : ℝ) - 1)
      = 1 * (1 * ((d : ℝ) - 1) * 1) := by ring
    _ ≤ Real.sqrt 3 * (6 * ((d : ℝ) - 1) * (1 + Real.sqrt (statConst hd ε h) +
          |D0.proj5 hd ε| + altAgy.outputConst d * D0.reserve hd ε h)) := by
        gcongr
        norm_num

theorem C_fore_stat_le_C_chan :
    Real.sqrt 3 * (((d : ℝ) - 1) * Real.sqrt (statConst hd ε h)) ≤ C_chan hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hrest : Real.sqrt (statConst hd ε h) ≤
      1 + Real.sqrt (statConst hd ε h) + |D0.proj5 hd ε| +
      altAgy.outputConst d * D0.reserve hd ε h := by
    have := abs_nonneg (D0.proj5 hd ε)
    have := mul_nonneg (altAgy.outputConst_nonneg d) (D0.reserve_pos hd h).le
    linarith
  unfold C_chan
  calc Real.sqrt 3 * (((d : ℝ) - 1) * Real.sqrt (statConst hd ε h))
      = Real.sqrt 3 * (1 * ((d : ℝ) - 1) * Real.sqrt (statConst hd ε h)) := by ring
    _ ≤ Real.sqrt 3 * (6 * ((d : ℝ) - 1) * (1 + Real.sqrt (statConst hd ε h) +
          |D0.proj5 hd ε| + altAgy.outputConst d * D0.reserve hd ε h)) := by
        gcongr
        norm_num

theorem C_fore_z4_le_C_chan : 6 * ((d : ℝ) - 1) ≤ C_chan hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hsq : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have hrest : 1 ≤ 1 + Real.sqrt (statConst hd ε h) + |D0.proj5 hd ε| +
      altAgy.outputConst d * D0.reserve hd ε h := by
    have := Real.sqrt_nonneg (statConst hd ε h)
    have := abs_nonneg (D0.proj5 hd ε)
    have := mul_nonneg (altAgy.outputConst_nonneg d) (D0.reserve_pos hd h).le
    linarith
  unfold C_chan
  calc 6 * ((d : ℝ) - 1)
      = 1 * (6 * ((d : ℝ) - 1) * 1) := by ring
    _ ≤ Real.sqrt 3 * (6 * ((d : ℝ) - 1) * (1 + Real.sqrt (statConst hd ε h) +
          |D0.proj5 hd ε| + altAgy.outputConst d * D0.reserve hd ε h)) := by
        gcongr

theorem C_stop_le_C_chan : 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε| ≤ C_chan hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hsq : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have hrest : |D0.proj5 hd ε| ≤ 1 + Real.sqrt (statConst hd ε h) + |D0.proj5 hd ε| +
      altAgy.outputConst d * D0.reserve hd ε h := by
    have := Real.sqrt_nonneg (statConst hd ε h)
    have := mul_nonneg (altAgy.outputConst_nonneg d) (D0.reserve_pos hd h).le
    linarith
  unfold C_chan
  calc 2 * ((d : ℝ) - 1) * |D0.proj5 hd ε|
      = 1 * (2 * ((d : ℝ) - 1) * |D0.proj5 hd ε|) := by ring
    _ ≤ Real.sqrt 3 * (6 * ((d : ℝ) - 1) * (1 + Real.sqrt (statConst hd ε h) +
          |D0.proj5 hd ε| + altAgy.outputConst d * D0.reserve hd ε h)) := by
        gcongr
        norm_num

theorem C_short_le_C_chan :
    4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h ≤ C_chan hd ε h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have hsq : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  have hprod0 : 0 ≤ altAgy.outputConst d * D0.reserve hd ε h :=
    mul_nonneg (altAgy.outputConst_nonneg d) (D0.reserve_pos hd h).le
  have hrest : altAgy.outputConst d * D0.reserve hd ε h ≤
      1 + Real.sqrt (statConst hd ε h) + |D0.proj5 hd ε| +
      altAgy.outputConst d * D0.reserve hd ε h := by
    have := Real.sqrt_nonneg (statConst hd ε h)
    have := abs_nonneg (D0.proj5 hd ε)
    linarith
  unfold C_chan
  calc 4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h
      = 1 * (4 * ((d : ℝ) - 1) * (altAgy.outputConst d * D0.reserve hd ε h)) := by ring
    _ ≤ Real.sqrt 3 * (6 * ((d : ℝ) - 1) * (1 + Real.sqrt (statConst hd ε h) +
          |D0.proj5 hd ε| + altAgy.outputConst d * D0.reserve hd ε h)) := by
        gcongr
        norm_num

/-- Direct single-entry bridge from any non-`stat` non-`.z4` `.fore` `entryTotal` with shape
`(deg, l)` and pivot name `iName` into `C_chan * KnR2 (1 / 2) G_R2 j iName * Wone iName`. -/
theorem fore_nonstat_to_KnR2 {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (c : List (Part d x.t))
    (η : D6.Sample (plan hd Q ε h) p x) (v : ℂ) (B : P7.Occ x c → D8.Mask d)
    (occ : P7.Occ x c)
    (hch : ((P7.ordered x c).get occ).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get occ).2.1.term ≠ .z4)
    {idx : D6.Index d x.t}
    (hi : D6.index x ((P7.ordered x c).get occ).1 ((P7.ordered x c).get occ).2 = some idx)
    (hiL : idx ∈ ConcreteD.rowsL
      (D6.auxiliary x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η).status))
    {j iName : Fin x.t}
    (hpiv : (D6.auxiliary x w (plan hd Q ε h)
      (D6.observed x (plan hd Q ε h) p η).status).F.pos idx = (Fin.rev iName).val)
    {deg l : ℕ} (hdeg : 1 ≤ deg)
    (hk : deg - 1 < altNamed.cutoff hd Q ε h p x)
    (hl : l < altNamed.cutoff hd Q ε h p x)
    (hsep : altNamed.sep j iName ≤ G_R2 hd ε * deg + l) :
    Real.exp (-(D0.small hd ε * (idx.len : ℝ) / 2)) *
        ((1 / 2 : ℝ) ^ (deg - 1) * thetaR2 hd ε ^ l) *
        ‖altAgy.entryTotal (plan hd Q ε h) p x w c hd η v B occ‖ ≤
      C_chan hd ε h * KnR2 hd Q ε h p x (1 / 2) (G_R2 hd ε) j iName *
        altNamed.Wone hd Q ε h p x w η iName := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := entryTotal_fore_nonstat_le_Wone hd Q ε h p x w hw c η v B occ hch hz hi hiL hpiv
  have hmatch_le : (match ((P7.ordered x c).get occ).2.1.term with
      | .n16A r => Real.exp (-((D0.stops hd ε h).δW * r))
      | .n16E r => Real.exp (-((D0.stops hd ε h).δW * r))
      | _ => 1) ≤ 1 := by
    have hδW : 0 ≤ (D0.stops hd ε h).δW := by
      have := (D0.levelRate_pos hd).le
      unfold D0.stops
      dsimp only
      linarith
    cases ((P7.ordered x c).get occ).2.1.term with
    | n16A r | n16E r =>
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδW (Nat.cast_nonneg r)))
    | _ => exact le_rfl
  have h1' : ‖altAgy.entryTotal (plan hd Q ε h) p x w c hd η v B occ‖ ≤
      ((d : ℝ) - 1) * Real.exp (D0.small hd ε * (idx.len : ℝ) / 2) *
        altNamed.Wone hd Q ε h p x w η iName := by
    refine h1.trans ?_
    have hnn := mul_nonneg (Real.exp_pos (D0.small hd ε * (idx.len : ℝ) / 2)).le
      (altNamed.Wone_nonneg hd Q ε h p x w η iName)
    have hmul := mul_le_mul_of_nonneg_left hmatch_le (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1)
    rw [mul_one] at hmul
    calc ((d : ℝ) - 1) * _ * Real.exp (D0.small hd ε * (idx.len : ℝ) / 2) *
            altNamed.Wone hd Q ε h p x w η iName
        = ((d : ℝ) - 1) * _ * (Real.exp (D0.small hd ε * (idx.len : ℝ) / 2) *
            altNamed.Wone hd Q ε h p x w η iName) := mul_assoc _ _ _
      _ ≤ ((d : ℝ) - 1) * (Real.exp (D0.small hd ε * (idx.len : ℝ) / 2) *
            altNamed.Wone hd Q ε h p x w η iName) := mul_le_mul_of_nonneg_right hmul hnn
      _ = _ := (mul_assoc _ _ _).symm
  have hkn := shape_le_KnR2 hd ε h Q p x hdeg hk hl hsep
  have hC := C_fore_W_le_C_chan hd ε h
  have hshape_nn : 0 ≤ (1 / 2 : ℝ) ^ (deg - 1) * thetaR2 hd ε ^ l :=
    mul_nonneg (by positivity) (pow_nonneg (thetaR2_pos hd ε).le l)
  have hW_nn := altNamed.Wone_nonneg hd Q ε h p x w η iName
  have hkn_nn : 0 ≤ KnR2 hd Q ε h p x (1 / 2) (G_R2 hd ε) j iName := hshape_nn.trans hkn
  calc Real.exp (-(D0.small hd ε * (idx.len : ℝ) / 2)) *
          ((1 / 2 : ℝ) ^ (deg - 1) * thetaR2 hd ε ^ l) *
          ‖altAgy.entryTotal (plan hd Q ε h) p x w c hd η v B occ‖
      ≤ Real.exp (-(D0.small hd ε * (idx.len : ℝ) / 2)) *
          ((1 / 2 : ℝ) ^ (deg - 1) * thetaR2 hd ε ^ l) *
          (((d : ℝ) - 1) * Real.exp (D0.small hd ε * (idx.len : ℝ) / 2) *
            altNamed.Wone hd Q ε h p x w η iName) :=
        mul_le_mul_of_nonneg_left h1' (mul_nonneg (Real.exp_pos _).le hshape_nn)
    _ = (Real.exp (-(D0.small hd ε * (idx.len : ℝ) / 2)) *
          Real.exp (D0.small hd ε * (idx.len : ℝ) / 2)) *
          (((d : ℝ) - 1) * ((1 / 2 : ℝ) ^ (deg - 1) * thetaR2 hd ε ^ l) *
            altNamed.Wone hd Q ε h p x w η iName) := by ring
    _ = ((d : ℝ) - 1) * ((1 / 2 : ℝ) ^ (deg - 1) * thetaR2 hd ε ^ l) *
          altNamed.Wone hd Q ε h p x w η iName := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ C_chan hd ε h * KnR2 hd Q ε h p x (1 / 2) (G_R2 hd ε) j iName *
          altNamed.Wone hd Q ε h p x w η iName :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hC hkn hshape_nn (C_chan_pos hd ε h).le) hW_nn

/-- Direct single-entry bridge from any `stat` `.fore` `entryTotal` (combined with any two other
`Paid1` envelopes `bDemand` and `bZ4` via `paid1_combine_three`) into `C_chan * b j`. -/
theorem stat_bStat_to_combined {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d)
    (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (c : List (Part d x.t))
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (v : ℂ) (B : P7.Occ x c → D8.Mask d)
    {bDemand bZ4 : Fin x.t → ℝ}
    (hbD : altNamed.Paid1 hd Q ε h p x w η a bDemand)
    (hbZ : altNamed.Paid1 hd Q ε h p x w η a bZ4) :
    ∃ b : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a b ∧
      (∀ j, bDemand j ≤ Real.sqrt 3 * b j) ∧
      (∀ j, bZ4 j ≤ Real.sqrt 3 * b j) ∧
      ∀ (occ : P7.Occ x c) (idx : D6.Index d x.t) (j : Fin x.t),
        ((P7.ordered x c).get occ).2.1.ch = .fore →
        ((P7.ordered x c).get occ).2.1.term ≠ .z4 →
        D6.index x ((P7.ordered x c).get occ).1 ((P7.ordered x c).get occ).2 = some idx →
        idx ∈ ConcreteD.rowsV d x.t 1 (D0.roles d) →
        (D6.actual x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η).status).stat idx = true →
        (D6.auxiliary x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η).status).stat idx = true →
        (D6.auxiliary x w (plan hd Q ε h) (D6.observed x (plan hd Q ε h) p η).status).F.pos idx =
          (Fin.rev j).val →
        Real.exp (-(D0.small hd ε * (idx.len : ℝ))) *
            ‖altAgy.entryTotal (plan hd Q ε h) p x w c hd η v B occ‖ ≤
          C_chan hd ε h * b j := by
  obtain ⟨b, hb, h1, h2, h3⟩ := paid1_combine_three hd Q ε h p x w η a
    (bStat_paid1 hd Q ε h p x ht w hw η a) hbD hbZ
  refine ⟨b, hb, h2, h3, fun occ idx j hch hz hi hiV hst1 hst2 hpiv => ?_⟩
  have hst := entryTotal_fore_stat_le_bStat hd Q ε h p x ht w hw c η v B occ
    hch hz hi hiV hst1 hst2 hpiv
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 ≤ ((d : ℝ) - 1) * Real.sqrt (statConst hd ε h) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  calc Real.exp (-(D0.small hd ε * (idx.len : ℝ))) *
          ‖altAgy.entryTotal (plan hd Q ε h) p x w c hd η v B occ‖
      ≤ ((d : ℝ) - 1) * Real.sqrt (statConst hd ε h) * bStat hd Q ε h p x w η j := hst
    _ ≤ ((d : ℝ) - 1) * Real.sqrt (statConst hd ε h) * (Real.sqrt 3 * b j) :=
        mul_le_mul_of_nonneg_left (h1 j) hc0
    _ = (Real.sqrt 3 * (((d : ℝ) - 1) * Real.sqrt (statConst hd ε h))) * b j := by ring
    _ ≤ C_chan hd ε h * b j :=
        mul_le_mul_of_nonneg_right (C_fore_stat_le_C_chan hd ε h) (hb.1 j)

end ConcreteConstants

/-! ## 4. Exact Revision-4 tube cap and ONE named hypothesis `TubeDomR4` -/

section Revision4Tube
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- Exact admissible tube for `ConstR2 (1 / 2) C G` at the unified continuation price
`thetaR2 hd ε`, strictly determined from D0 data before `D0.tube`. -/
def tubeR2 (C : ℝ) (G : ℕ) : ℝ :=
  Real.sqrt ((D0.tolerance hd ε h).χ /
    (2 * C ^ 2 *
      (64 * ((G : ℝ) + 1) ^ 2 / (1 - thetaR2 hd ε) ^ 4 * D0.envelope hd ε h + 1)))

/-- Because `contPrice ≤ thetaR2 < 1`, `tubeR2` is at most `altNamed.namedTube` (so dominating
`tubeR2` automatically discharges both `ConstR2` AND `altNamed.NamedConst`). -/
theorem tubeR2_le_namedTube (C : ℝ) (G : ℕ) :
    tubeR2 hd ε h C G ≤ altNamed.namedTube hd ε h C G := by
  unfold tubeR2 altNamed.namedTube
  apply Real.sqrt_le_sqrt
  have hχ : 0 < (D0.tolerance hd ε h).χ := (D0.tolerance_pos hd ε h).1
  have he : 0 < D0.envelope hd ε h := D0.envelope_pos hd ε h
  have h1 : 0 < 1 - thetaR2 hd ε := by linarith [thetaR2_lt_one hd ε h]
  have h2 : 1 - thetaR2 hd ε ≤ 1 - altNamed.contPrice hd ε := by
    linarith [contPrice_le_thetaR2 hd ε]
  rcases eq_or_ne C 0 with rfl | hC
  · simp
  have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  have hpow : (1 - thetaR2 hd ε) ^ 4 ≤ (1 - altNamed.contPrice hd ε) ^ 4 :=
    pow_le_pow_left₀ h1.le h2 4
  have hdiv : 64 * ((G : ℝ) + 1) ^ 2 / (1 - altNamed.contPrice hd ε) ^ 4 ≤
      64 * ((G : ℝ) + 1) ^ 2 / (1 - thetaR2 hd ε) ^ 4 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hden_le :
      2 * C ^ 2 * (64 * ((G : ℝ) + 1) ^ 2 / (1 - altNamed.contPrice hd ε) ^ 4 *
        D0.envelope hd ε h + 1) ≤
      2 * C ^ 2 * (64 * ((G : ℝ) + 1) ^ 2 / (1 - thetaR2 hd ε) ^ 4 *
        D0.envelope hd ε h + 1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hdiv he.le]
  have hden_pos : 0 < 2 * C ^ 2 *
      (64 * ((G : ℝ) + 1) ^ 2 / (1 - altNamed.contPrice hd ε) ^ 4 * D0.envelope hd ε h + 1) := by
    have : 0 < 1 - altNamed.contPrice hd ε := lt_of_lt_of_le h1 h2
    positivity
  exact div_le_div_of_nonneg_left hχ.le hden_pos hden_le

/-- `D0.tube ≤ tubeR2 C G` gives `ConstR2 (1 / 2) C G`. -/
theorem constR2_of_tube {m : ℕ} (Q : Quadrature d m) {C : ℝ} (G : ℕ)
    (ht : D0.tube hd ε h ≤ tubeR2 hd ε h C G) :
    ConstR2 hd Q ε h (1 / 2) C G := by
  unfold ConstR2 altNamed.ConstP
  have hc1 := thetaR2_lt_one hd ε h
  have hχ : 0 < (D0.tolerance hd ε h).χ := (D0.tolerance_pos hd ε h).1
  have he := D0.envelope_pos hd ε h
  have hc : 0 < 1 - thetaR2 hd ε := by linarith
  have hB2 : altNamed.bound (1 / 2) (thetaR2 hd ε) G ^ 2 =
      64 * ((G : ℝ) + 1) ^ 2 / (1 - thetaR2 hd ε) ^ 4 := by
    rw [altNamed.bound_half]
    field_simp
    ring
  change 2 * (C * D0.tube hd ε h) ^ 2 *
    (altNamed.bound (1 / 2) (thetaR2 hd ε) G ^ 2 * D0.envelope hd ε h + 1) ≤
      (D0.tolerance hd ε h).χ
  rw [hB2]
  set D := 64 * ((G : ℝ) + 1) ^ 2 / (1 - thetaR2 hd ε) ^ 4 * D0.envelope hd ε h + 1 with hD
  have hD0 : 0 < D := by positivity
  rcases eq_or_ne C 0 with hC0 | hC0
  · rw [hC0]; simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    exact hχ.le
  have hC2 : 0 < C ^ 2 := by positivity
  have ht0 := (D0.tube_pos hd ε h).le
  have hsq : D0.tube hd ε h ^ 2 ≤ (D0.tolerance hd ε h).χ / (2 * C ^ 2 * D) := by
    have h2 := pow_le_pow_left₀ ht0 ht 2
    rwa [tubeR2, ← hD, Real.sq_sqrt (by positivity)] at h2
  rw [le_div_iff₀ (by positivity)] at hsq
  calc 2 * (C * D0.tube hd ε h) ^ 2 * D = D0.tube hd ε h ^ 2 * (2 * C ^ 2 * D) := by ring
    _ ≤ (D0.tolerance hd ε h).χ := hsq

/-- Single Revision-4 upper cap on `D0.tube`, combining BOTH the per-degree `3 * replayUnit d`
factor (Obstruction 2) AND the `ConstR2` / `NamedConst` Schur budget at `G = G_R2 hd ε`. -/
def tubeCapR4 (C Γ : ℝ) : ℝ :=
  min (1 / (2 * (3 * altAgy.replayUnit d * max 1 Γ)))
    (tubeR2 hd ε h (max 1 C) (G_R2 hd ε))

theorem tubeCapR4_pos (C Γ : ℝ) : 0 < tubeCapR4 hd ε h C Γ := by
  have h1 : 0 < 3 * altAgy.replayUnit d * max 1 Γ :=
    mul_pos (mul_pos (by norm_num) (altAgy.replayUnit_pos d)) (lt_of_lt_of_le zero_lt_one (le_max_left 1 Γ))
  have h2 : 0 < tubeR2 hd ε h (max 1 C) (G_R2 hd ε) := by
    have hχ : 0 < (D0.tolerance hd ε h).χ := (D0.tolerance_pos hd ε h).1
    have he := D0.envelope_pos hd ε h
    have hc : 0 < 1 - thetaR2 hd ε := by linarith [thetaR2_lt_one hd ε h]
    have hC : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
    unfold tubeR2
    apply Real.sqrt_pos.mpr
    positivity
  unfold tubeCapR4
  exact lt_min (by positivity) h2

/-- **ONE named Revision-4 tube domination hypothesis**:
`D0.tube hd ε h ≤ tubeCapR4 hd ε h C Γ`. -/
def TubeDomR4 (C Γ : ℝ) : Prop :=
  D0.tube hd ε h ≤ tubeCapR4 hd ε h C Γ

theorem degreeTube_of_tubeDomR4 {C Γ : ℝ} (hR4 : TubeDomR4 hd ε h C Γ) :
    altNamed.DegreeTube hd ε h Γ := by
  unfold altNamed.DegreeTube
  rw [stageUnit_eq_three_replayUnit]
  have h1 : D0.tube hd ε h ≤ 1 / (2 * (3 * altAgy.replayUnit d * max 1 Γ)) :=
    hR4.trans (min_le_left _ _)
  have hden : 0 < 3 * altAgy.replayUnit d * max 1 Γ :=
    mul_pos (mul_pos (by norm_num) (altAgy.replayUnit_pos d))
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 Γ))
  have hmul : D0.tube hd ε h * (3 * altAgy.replayUnit d * max 1 Γ) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (3 * altAgy.replayUnit d * max 1 Γ))] at h1
    linarith
  have hmono : 3 * altAgy.replayUnit d * Γ ≤ 3 * altAgy.replayUnit d * max 1 Γ :=
    mul_le_mul_of_nonneg_left (le_max_right 1 Γ) (by linarith [altAgy.replayUnit_pos d])
  exact (mul_le_mul_of_nonneg_left hmono (D0.tube_pos hd ε h).le).trans hmul

theorem constR2_of_tubeDomR4 {m : ℕ} (Q : Quadrature d m) {C Γ : ℝ} (hC : 0 ≤ C)
    (hR4 : TubeDomR4 hd ε h C Γ) :
    ConstR2 hd Q ε h (1 / 2) C (G_R2 hd ε) := by
  have h2 : D0.tube hd ε h ≤ tubeR2 hd ε h (max 1 C) (G_R2 hd ε) :=
    hR4.trans (min_le_right _ _)
  have hcm := constR2_of_tube hd ε h Q (G_R2 hd ε) h2
  unfold ConstR2 altNamed.ConstP at hcm ⊢
  have hle : (C * (plan hd Q ε h).K.ρu) ^ 2 ≤ (max 1 C * (plan hd Q ε h).K.ρu) ^ 2 := by
    apply pow_le_pow_left₀ (mul_nonneg hC (D0.tube_pos hd ε h).le)
    exact mul_le_mul_of_nonneg_right (le_max_right 1 C) (D0.tube_pos hd ε h).le
  have hfac : 0 ≤ altNamed.bound (1 / 2) (thetaR2 hd ε) (G_R2 hd ε) ^ 2 * D0.envelope hd ε h + 1 := by
    have := D0.envelope_pos hd ε h
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hfac).trans hcm

theorem constP_of_tubeDomR4 {m : ℕ} (Q : Quadrature d m) {C Γ : ℝ} (hC : 0 ≤ C)
    (hR4 : TubeDomR4 hd ε h C Γ) :
    altNamed.ConstP hd Q ε h (1 / 2) (altNamed.contPrice hd ε) C (G_R2 hd ε) := by
  have h2 : D0.tube hd ε h ≤ altNamed.namedTube hd ε h (max 1 C) (G_R2 hd ε) :=
    (hR4.trans (min_le_right _ _)).trans (tubeR2_le_namedTube hd ε h (max 1 C) (G_R2 hd ε))
  have hcm := altNamed.constP_of_tube hd ε h Q (G_R2 hd ε) h2
  unfold altNamed.ConstP at hcm ⊢
  have hle : (C * (plan hd Q ε h).K.ρu) ^ 2 ≤ (max 1 C * (plan hd Q ε h).K.ρu) ^ 2 := by
    apply pow_le_pow_left₀ (mul_nonneg hC (D0.tube_pos hd ε h).le)
    exact mul_le_mul_of_nonneg_right (le_max_right 1 C) (D0.tube_pos hd ε h).le
  have hfac : 0 ≤ altNamed.bound (1 / 2) (altNamed.contPrice hd ε) (G_R2 hd ε) ^ 2 *
      D0.envelope hd ε h + 1 := by
    have := D0.envelope_pos hd ε h
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hfac).trans hcm

theorem namedConst_of_tubeDomR4 {m : ℕ} (Q : Quadrature d m) {C Γ : ℝ} (hC : 0 ≤ C)
    (hR4 : TubeDomR4 hd ε h C Γ) :
    altNamed.NamedConst hd Q ε h C (G_R2 hd ε) := by
  have h2 : D0.tube hd ε h ≤ altNamed.namedTube hd ε h (max 1 C) (G_R2 hd ε) :=
    (hR4.trans (min_le_right _ _)).trans (tubeR2_le_namedTube hd ε h (max 1 C) (G_R2 hd ε))
  have hcm := altNamed.namedConst_of_tube hd ε h Q (G_R2 hd ε) h2
  unfold altNamed.NamedConst at hcm ⊢
  have hle : (C * (plan hd Q ε h).K.ρu) ^ 2 ≤ (max 1 C * (plan hd Q ε h).K.ρu) ^ 2 := by
    apply pow_le_pow_left₀ (mul_nonneg hC (D0.tube_pos hd ε h).le)
    exact mul_le_mul_of_nonneg_right (le_max_right 1 C) (D0.tube_pos hd ε h).le
  have hfac : 0 ≤ altNamed.namedBound hd ε h (G_R2 hd ε) ^ 2 * D0.envelope hd ε h + 1 := by
    have := D0.envelope_pos hd ε h
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hfac).trans hcm

end Revision4Tube

/-! ## 5. Top-level `P16.KbdGoal` assembly from `TubeDomR4` + Word / Polymer Peel -/

/-- **`out.kbd` (`P16.KbdGoal`) from the unified `thetaR2` `indepSets`-restricted Peel route.** -/
theorem kbdGoal_of_peelR2
    (pd C : ∀ {d : ℕ}, 2 ≤ d → (ε : ℝ) → 0 < ε → ℝ)
    (G : ∀ {d : ℕ}, 2 ≤ d → ℝ → ℕ)
    (hpd : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ pd hd ε h ∧ pd hd ε h < 1)
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε),
      ConstR2 hd Q ε h (pd hd ε h) (C hd ε h) (G hd ε))
    (hi : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        PeelInteriorR2Indep hd Q ε h p x (pd hd ε h) (C hd ε h) (G hd ε)) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx =>
    kbd_of_peelR2_indep hd Q ε h p x hx (hpd hd ε h).1 (hpd hd ε h).2 (G hd ε)
      (hc hd Q ε h) (hi hd Q ε h p x hx)

/-- **`out.kbd` (`P16.KbdGoal`) from the ONE Revision-4 tube hypothesis `TubeDomR4` and
`WordInteriorR2Indep`** (`G = G_R2`, degree price `1 / 2`, continuation price `thetaR2`,
restricted to `η.1 ∈ indepSets x.P.G x.P.S`). -/
theorem kbdGoal_of_wordR2_indep
    (C Γ : ∀ {d : ℕ}, 2 ≤ d → (ε : ℝ) → 0 < ε → ℝ)
    (hC : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ C hd ε h)
    (hΓ : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ Γ hd ε h)
    (hR4 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      TubeDomR4 hd ε h (C hd ε h) (Γ hd ε h))
    (hW : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        WordInteriorR2Indep hd Q ε h p x (C hd ε h) (Γ hd ε h) (G_R2 hd ε)) :
    P16.KbdGoal :=
  kbdGoal_of_peelR2 (fun _ _ _ => 1 / 2) C G_R2
    (fun _ _ _ => ⟨by norm_num, by norm_num⟩)
    (fun hd Q ε h => constR2_of_tubeDomR4 hd ε h Q (hC hd ε h) (hR4 hd ε h))
    (fun hd Q ε h p x hx h1 h2 h3 u hu hu' z hz hz' v hv => by
      obtain ⟨r, hr⟩ := hW hd Q ε h p x hx h1 h2 h3 u hu hu' z hz hz' v hv
      exact ⟨r, peelR2_of_jointR2 hd Q ε h p x hx
        (jointPeelR2_of_wordR2 hd Q ε h p x (hC hd ε h) (hΓ hd ε h)
          (degreeTube_of_tubeDomR4 hd ε h (hR4 hd ε h)) hr)⟩)

/-- **`out.kbd` (`P16.KbdGoal`) from the ONE Revision-4 tube hypothesis `TubeDomR4` and
`PolymerInteriorR2Indep`** (`altNamed.Polymer` + `thetaR2` + `indepSets`). -/
theorem kbdGoal_of_polymerR2_indep
    (C Γ : ∀ {d : ℕ}, 2 ≤ d → (ε : ℝ) → 0 < ε → ℝ)
    (hC : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ C hd ε h)
    (hΓ : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), 0 ≤ Γ hd ε h)
    (hR4 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      TubeDomR4 hd ε h (C hd ε h) (Γ hd ε h))
    (hP : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        PolymerInteriorR2Indep hd Q ε h p x (C hd ε h) (Γ hd ε h) (G_R2 hd ε)) :
    P16.KbdGoal :=
  kbdGoal_of_peelR2 (fun _ _ _ => 1 / 2) C G_R2
    (fun _ _ _ => ⟨by norm_num, by norm_num⟩)
    (fun hd Q ε h => constR2_of_tubeDomR4 hd ε h Q (hC hd ε h) (hR4 hd ε h))
    (fun hd Q ε h p x hx h1 h2 h3 u hu hu' z hz hz' v hv => by
      obtain ⟨r, hr⟩ := hP hd Q ε h p x hx h1 h2 h3 u hu hu' z hz hz' v hv
      exact ⟨r, peelR2_of_polymerR2 hd Q ε h p x hx (hC hd ε h) (hΓ hd ε h)
        (degreeTube_of_tubeDomR4 hd ε h (hR4 hd ε h)) hr⟩)

end CritFPTAS.CA1V2J.P16.altAgyR2
end
