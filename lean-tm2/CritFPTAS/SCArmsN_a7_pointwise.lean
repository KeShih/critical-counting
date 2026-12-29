import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly

/-!
# SC-ARMS node [A7] `a7_pointwise`: proof (`N.a7_pointwise_proof`, the frozen type `A7Stmt d`)

Design report: `formalization/reports/SCARMS-design.md` §11.4 (row [A7]) and §12.a7_pointwise.
Frozen statement: `A7Stmt` (`SCArmsDefsNodes.lean:232`, module sha256
`273df4f6df30fc73c0a0a0e3b80866bb0dbf2e7d41985902bcd5c1fc07a6bba8`); template theorem `a7_pointwise`
(`SCArmsNodes.lean:118`) with the frozen binders `h1 : A1Stmt d`, `h2 : A2Stmt d`, `h5 : A5Stmt d`,
`h6 : A6Stmt d`, `hp : PinJStmt`. `may_assume` (plan signature `scratch/scarms/plan/PlanSigs.lean:118`):
the three sub-node propositions of `SCArmsDefsPlan.lean` (module sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`), verbatim, as explicit binders
`H_a7_pass : A7PassStmt d` (`:429`), `H_a7_fail : A7FailStmt d` (`:476`),
`H_a7_unus : A7UnusStmt d` (`:412`). No other hypothesis. The frozen binders `h5`, `h6`, `hp` are kept
for the frozen signature; they are consumed inside the sub-nodes ([A5] and [PIN-J] by `a7_fail`,
[A6] by `a7_pass` and `a7_pref`), not here.

Source (arms.md:118–157): "At a target `x` of depth `r` test each arm vertex `v` against
`B_0(v)+B_1(v) ≤ ε_0((1+r)^{−U}+t(v))` (A7). … Thus the entire left side of (S9) over these targets
costs `CZ` by (A1) and (A2) … Broken ordinary arms were already paid in (A1). Exceptional roots cost a
constant each by counting descendants. A chord with a deleted endpoint is either within one step of
`D`, or incident to an initially deleted exceptional root. … It remains to sum over usable arms failing
(A7). Split at the first violation `v` … Sum against `d^{−2a}e^{−(c−ρ)s}` and apply (A3) and (A4)."

## Proof (pure bookkeeping)
Constants, in order: `κ, L₁` from `h1` at `(A, b, δ)`; `ε_p, C_p` from `H_a7_pass` at
`(a, A, δ, b, κ)`; `ε_f` from `H_a7_fail` at `(a, A, δ, b)`; `ε₀ = min ε_p ε_f`; `L_f` from
`H_a7_fail` at `ε₀`; `C_u` from `H_a7_unus` at `(a, b, κ)`; `C₂` from `h2`; `L₀ = max L₁ L_f`;
then for `L ≥ L₀`: `C₁` (from `h1`), `C_f` (from `H_a7_fail`) and
`C = C_p(C₂+C₁) + C_f + C_u(C₁+2) + C_u`.
1. `s9Lhs = s9Use + s9Unus` (`s9Lhs_eq`, `rfl`).
2. (`a7pt_use_le`) Termwise over the chord incidences: a usable incidence whose arm passes (A7) at
   `ε₀` passes at `ε_p ≥ ε₀` (`a7pt_armPass_mono`), so `H_a7_pass` bounds its term by
   `C_p d^{−2r}[(1+r)^{1−U} + (e^{Aα+κΣt} − 1)]`, the summands of `C_p a2Sum` and `C_p a1Sum`; a usable
   incidence failing (A7) at `ε₀` is a summand of `s9Fail ε₀`. Hence
   `s9Use ≤ C_p a2Sum + C_p a1Sum + s9Fail ε₀` (`a7pt_term`, the summands being nonnegative).
3. `a2Sum ≤ C₂ M` (`h2`), `a1Sum ≤ C₁ M` (`h1`), `s9Fail ε₀ ≤ C_f (M + s3Sum + s4Sum)` (`H_a7_fail`),
   `s9Unus ≤ C_u(a1Sum + lowW 1 + #(X∖Y))` (`H_a7_unus`), `lowW 1 ≤ 2M`; `M ≥ 0` from `crowdW 1 ≤ M`
   and `crowdW_nonneg`; `s3Sum, s4Sum ≥ 0`.

Reuse (exact names): `SCArms.s9Lhs_eq` (SCArmsDefsPlan), `SCArms.expDistWt_nonneg`,
`SCArms.alphaArm_nonneg`, `SCArms.w4_nonneg` (SCArmsAssembly),
`SCForest.crowdW_nonneg` (SCForestCharge); Mathlib `Finset.sum_filter`, `Finset.mul_sum`,
`Finset.sum_add_distrib`, `Finset.sum_le_sum`, `Real.add_one_le_exp`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest

section a7pt_helpers

/-- One summand of the usable part: if the incidence is usable and passes, its term is paid by
`c q (x + y)`; if it is usable and fails, it is kept as a summand of the failing part. -/
private lemma a7pt_term {U P : Prop} {iU : Decidable U} {iUP : Decidable (U ∧ ¬P)}
    {T c q x y : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hpass : U → P → T ≤ c * q * (x + y)) :
    (if U then T else 0) ≤ c * (q * x) + c * (q * y) + (if U ∧ ¬P then T else 0) := by
  have h0 : 0 ≤ c * (q * x) + c * (q * y) :=
    add_nonneg (mul_nonneg hc (mul_nonneg hq hx)) (mul_nonneg hc (mul_nonneg hq hy))
  by_cases hU : U
  · by_cases hP : P
    · rw [if_pos hU, if_neg (fun h => h.2 hP)]
      have := hpass hU hP
      nlinarith
    · rw [if_pos hU, if_pos ⟨hU, hP⟩]
      linarith
  · rw [if_neg hU, if_neg (fun h => hU h.1)]
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- The test (A7) is monotone in `ε₀` (its right side is `ε₀` times a nonnegative bracket). -/
private lemma a7pt_armPass_mono (d : ℕ) (par : V → Option V) (u : V → ℝ) (D ω : Finset V) (b : ℝ)
    {ε ε' : ℝ} (hε : ε ≤ ε') (r : ℕ) (v : V) (h : ArmPass H X d par u D ω b ε r v) :
    ArmPass H X d par u D ω b ε' r v := by
  unfold ArmPass at h ⊢
  refine h.trans (mul_le_mul_of_nonneg_right hε ?_)
  exact add_nonneg (inv_nonneg.2 (by positivity)) (expDistWt_nonneg H _ v D)

omit [DecidableRel H.Adj] in
private lemma a7pt_a1_nonneg (d : ℕ) (par : V → Option V) (L : ℕ) {A κ : ℝ} (hA : 0 ≤ A)
    (hκ : 0 ≤ κ) (b δ : ℝ) (xy : V × V) :
    0 ≤ Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
        κ * ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1 := by
  have h1 : 0 ≤ A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 :=
    mul_nonneg hA (alphaArm_nonneg H X par δ _ _ _)
  have h2 : 0 ≤ κ * ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L) :=
    mul_nonneg hκ (sum_nonneg fun v _ => expDistWt_nonneg H _ v _)
  linarith [Real.add_one_le_exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
    κ * ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L))]

private lemma a7pt_bStat_nonneg (d : ℕ) (par : V → Option V) (u : V → ℝ) (v : V) :
    0 ≤ bStat H X d par u v := by
  unfold bStat
  split_ifs <;> exact abs_nonneg _

private lemma a7pt_s3_nonneg (d : ℕ) (par : V → Option V) (u : V → ℝ) (Y' : Finset V) :
    0 ≤ s3Sum H X d par u Y' := by
  unfold s3Sum
  refine sum_nonneg fun v _ => mul_nonneg (mul_nonneg ?_ ?_) (pow_nonneg (a7pt_bStat_nonneg H X d par u v) _)
  · exact pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  · positivity

private lemma a7pt_s4_nonneg (d : ℕ) (par : V → Option V) (u : V → ℝ) (D Y' : Finset V) (b : ℝ)
    (I : Finset V) : 0 ≤ s4Sum H X d par u D Y' b I := by
  unfold s4Sum
  exact sum_nonneg fun i _ => mul_nonneg (w4_nonneg H X d par D Y' b i) (by positivity)

/-- **The usable part** (step 2): the passing incidences are paid by `C_p (a2Sum + a1Sum)`
(`H_a7_pass` at `ε_p ≥ ε₀`), the failing ones are `s9Fail ε₀`. -/
private lemma a7pt_use_le {d : ℕ} {A δ b κ εp ε₀ Cp : ℝ} (L : ℕ) (hA : 0 < A) (hκ : 0 < κ)
    (hCp : 0 ≤ Cp) (hε : ε₀ ≤ εp) (par : V → Option V) (Y' : Finset V) (u : V → ℝ)
    (ω : Finset V)
    (hpass : ∀ xy : V × V, xy ∈ chordPairs H X par →
      Usable H X par (jSet H (extAct d X u) (crowdSet H X par L) ω) Y' xy →
      (∀ v ∈ armSet H X par xy.1,
        ArmPass H X d par u (crowdSet H X par L) ω b εp (depth H X xy.1) v) →
        s9Term H X d par u (pJ H X d u (crowdSet H X par L) ω)
            (wStar H X par (jSet H (extAct d X u) (crowdSet H X par L) ω)) A δ xy ≤
          Cp * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
            (((1 + (depth H X xy.1 : ℝ)) ^ (armsU - 1))⁻¹ +
              (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
                  κ * ∑ v ∈ armSet H X par xy.1,
                    expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1))) :
    s9Use H X d par u Y' (crowdSet H X par L) A δ ω ≤
      Cp * a2Sum H X d par + Cp * a1Sum H X d par L A b δ κ +
        s9Fail H X d par u Y' (crowdSet H X par L) A δ b ε₀ ω := by
  unfold s9Use s9Fail a2Sum a1Sum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun xy hxy => a7pt_term hCp
    (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (by positivity)
    (a7pt_a1_nonneg H X d par L hA.le hκ.le b δ xy) (fun hU hP => ?_)
  exact hpass xy hxy hU fun v hv =>
    a7pt_armPass_mono H X d par u _ ω b hε _ v (hP v hv)

end a7pt_helpers

/-- **[A7] `a7_pointwise`** (arms.md:118–157), proved from the sub-nodes [A7-PASS], [A7-FAIL],
[A7-UNUS] (`may_assume`, verbatim `A7PassStmt d`, `A7FailStmt d`, `A7UnusStmt d`) and the frozen
binders [A1], [A2]. "At a target `x` of depth `r` test each arm vertex `v` against
`B_0(v)+B_1(v) ≤ ε_0((1+r)^{−U}+t(v))` (A7). … Thus the entire left side of (S9) over these targets
costs `CZ` by (A1) and (A2) … Broken ordinary arms were already paid in (A1). Exceptional roots cost a
constant each by counting descendants. … It remains to sum over usable arms failing (A7). Split at the
first violation `v` … Sum against `d^{−2a}e^{−(c−ρ)s}` and apply (A3) and (A4)." The frozen binders
`h5`, `h6`, `hp` enter through the sub-nodes, not here. -/
theorem a7_pointwise_proof {d : ℕ} (hd : 2 ≤ d) (h1 : A1Stmt d) (h2 : A2Stmt d) (h5 : A5Stmt d)
    (h6 : A6Stmt d) (hp : PinJStmt)
    (H_a7_pass : A7PassStmt d) (H_a7_fail : A7FailStmt d) (H_a7_unus : A7UnusStmt d) :
    A7Stmt d := by
  intro a A δ b ha hA hδ hb
  obtain ⟨κ, hκ, L₁, hL₁⟩ := h1 A b δ hA hb hδ
  obtain ⟨εp, hεp, Cp, hCp, hpass⟩ := H_a7_pass a A δ b κ ha hA hδ hb hκ
  obtain ⟨εf, hεf, hfail⟩ := H_a7_fail a A δ b ha hA hδ hb
  obtain ⟨Lf, hLf⟩ := hfail (min εp εf) (lt_min hεp hεf) (min_le_right _ _)
  obtain ⟨Cu, hCu, hunus⟩ := H_a7_unus a b κ ha hb hκ
  obtain ⟨C₂, hC₂, ha2⟩ := h2
  refine ⟨max L₁ Lf, fun L hL => ?_⟩
  obtain ⟨C₁, hC₁, ha1⟩ := hL₁ L (le_of_max_le_left hL)
  obtain ⟨Cf, hCf, hfailL⟩ := hLf L (le_of_max_le_right hL)
  refine ⟨Cp * (C₂ + C₁) + Cf + Cu * (C₁ + 2) + Cu, by positivity, ?_⟩
  intro V _ _ H _ X par hdeg hpar M hW hlow Y' Y hY' hY u hu I hI hpos
  -- the five bounds
  have hA2 : a2Sum H X d par ≤ C₂ * M := ha2 V H X par hpar M hlow
  have hA1 : a1Sum H X d par L A b δ κ ≤ C₁ * M := ha1 V H X par hdeg hpar M hW
  have hF : s9Fail H X d par u Y' (crowdSet H X par L) A δ b (min εp εf) I ≤
      Cf * (M + s3Sum H X d par u Y' + s4Sum H X d par u (crowdSet H X par L) Y' b I) :=
    hfailL V H X par hdeg hpar M hW Y' Y hY' hY u hu I hI hpos
  have hU : s9Unus H X d par u Y' Y (crowdSet H X par L) I ≤
      Cu * (a1Sum H X d par L A b δ κ + lowW H X d par 1 + ((X \ Y).card : ℝ)) :=
    hunus L A δ hA.le V H X par hdeg hpar Y' Y hY' hY u hu I
  have hUse : s9Use H X d par u Y' (crowdSet H X par L) A δ I ≤
      Cp * a2Sum H X d par + Cp * a1Sum H X d par L A b δ κ +
        s9Fail H X d par u Y' (crowdSet H X par L) A δ b (min εp εf) I :=
    a7pt_use_le H X L hA hκ hCp (min_le_left _ _) par Y' u I
      (fun xy hxy hUs hP => hpass L V H X par hdeg hpar Y' Y hY' hY u hu I xy hxy hUs hP)
  -- nonnegativity
  have hM : 0 ≤ M := by
    have h := hW 1 le_rfl
    have h0 := crowdW_nonneg H X d par 1
    simp only [Nat.cast_one, one_mul] at h
    linarith
  have hlow1 : lowW H X d par 1 ≤ 2 * M := by
    have h := hlow 1 le_rfl
    norm_num at h
    linarith
  have hs3 := a7pt_s3_nonneg H X d par u Y'
  have hs4 := a7pt_s4_nonneg H X d par u (crowdSet H X par L) Y' b I
  have hn : (0 : ℝ) ≤ ((X \ Y).card : ℝ) := Nat.cast_nonneg _
  -- combine
  rw [s9Lhs_eq]
  have e1 : Cp * a2Sum H X d par ≤ Cp * (C₂ * M) := mul_le_mul_of_nonneg_left hA2 hCp
  have e2 : Cp * a1Sum H X d par L A b δ κ ≤ Cp * (C₁ * M) := mul_le_mul_of_nonneg_left hA1 hCp
  have e3 : Cu * a1Sum H X d par L A b δ κ ≤ Cu * (C₁ * M) := mul_le_mul_of_nonneg_left hA1 hCu
  have e4 : Cu * lowW H X d par 1 ≤ Cu * (2 * M) := mul_le_mul_of_nonneg_left hlow1 hCu
  have p1 : 0 ≤ (Cp * (C₂ + C₁) + Cu * (C₁ + 2)) *
      (s3Sum H X d par u Y' + s4Sum H X d par u (crowdSet H X par L) Y' b I +
        ((X \ Y).card : ℝ)) := by positivity
  have p2 : 0 ≤ Cf * ((X \ Y).card : ℝ) := mul_nonneg hCf hn
  have p3 : 0 ≤ Cu * (M + s3Sum H X d par u Y' + s4Sum H X d par u (crowdSet H X par L) Y' b I) :=
    mul_nonneg hCu (by linarith)
  nlinarith

/-- **[A7]** under the plan signature (`scratch/scarms/plan/checks/Check_a7_pointwise.lean`:
`N.a7_pointwise hd h1 h2 h5 h6 hp (H_a7_pass := a7_pass hd) (H_a7_fail := a7_fail hd)
(H_a7_unus := a7_unus hd)`): the same theorem as `a7_pointwise_proof`. -/
theorem a7_pointwise {d : ℕ} (hd : 2 ≤ d) (h1 : A1Stmt d) (h2 : A2Stmt d) (h5 : A5Stmt d)
    (h6 : A6Stmt d) (hp : PinJStmt)
    (H_a7_pass : A7PassStmt d) (H_a7_fail : A7FailStmt d) (H_a7_unus : A7UnusStmt d) :
    A7Stmt d :=
  a7_pointwise_proof hd h1 h2 h5 h6 hp H_a7_pass H_a7_fail H_a7_unus

end N
end SCArms
end CritFPTAS
