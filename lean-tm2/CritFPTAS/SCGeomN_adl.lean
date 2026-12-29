import CritFPTAS.SCGeomDefs

/-!
# SC-GEOMETRY node proofs on the ADL: (G4), (G6) for short cycles, Schur in `L²`, H-piv, H-ext, (G7)

Obligation `scgeom`; frozen statements in `SCGeomNodes.lean` (design log
`formalization/reports/SCGEOM-design.md` §5). Each theorem has **exactly** the frozen type, in the
namespace `CritFPTAS.SCGeom.N`. Sorry-free.

Reused: root `SCGen.Diagram`, `massOn`, `pin`, `FwdBd`; engine `massOn_loop`, `pin_massOn_loop`,
`sum_labelsOn_pair` (`SCGeomEngine`); `c1G7_order` (`SCGeomRates`); `rpow_neg_eq_dneg`,
`dneg_log_nat` (`SCGeomDefs`); Mathlib `Finset.sum_fiberwise_of_maps_to`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_mul_sq_le_sq_mul_sq`, `Finset.sum_comm`,
`Finset.sum_fiberwise`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom.N

open Finset CritFPTAS.SCGen CritFPTAS.SCGeom

section ADL

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

theorem g4_fwd {W : Type*} [DecidableEq W] (D : Diagram ι Λ) (hD : D.Pos) (v : ι)
    (endp : Λ → W) (ball : Λ → Finset W) {Kb : ℕ} {Csup Ccol L γ m : ℝ} (hCsup : 0 ≤ Csup)
    (hCcol : 0 ≤ Ccol) (hball : ∀ ℓ', (ball ℓ').card ≤ Kb)
    (hsupp : ∀ ℓ ℓ', D.A v ℓ ℓ' ≠ 0 → endp ℓ ∈ ball ℓ')
    (hsup : ∀ ℓ ℓ', D.A v ℓ ℓ' ≤ Csup)
    (hcol : ∀ z, ∑ ℓ ∈ univ.filter (fun ℓ => endp ℓ = z), D.μ v ℓ ≤ Ccol * dneg L (γ * m)) :
    D.FwdBd v (Csup * Kb * Ccol * dneg L (γ * m)) := by
  classical
  intro ℓ'
  have hdn : 0 ≤ Ccol * dneg L (γ * m) := mul_nonneg hCcol (dneg_pos _ _).le
  have hpt : ∀ ℓ, D.μ v ℓ * D.A v ℓ ℓ' ≤
      (if endp ℓ ∈ ball ℓ' then Csup * D.μ v ℓ else 0) := by
    intro ℓ
    split_ifs with h
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup ℓ ℓ') (hD.1 v ℓ)
    · have : D.A v ℓ ℓ' = 0 := by
        by_contra hne; exact h (hsupp ℓ ℓ' hne)
      rw [this, mul_zero]
  calc ∑ ℓ, D.μ v ℓ * D.A v ℓ ℓ'
      ≤ ∑ ℓ, (if endp ℓ ∈ ball ℓ' then Csup * D.μ v ℓ else 0) := sum_le_sum fun ℓ _ => hpt ℓ
    _ = Csup * ∑ ℓ ∈ univ.filter (fun ℓ => endp ℓ ∈ ball ℓ'), D.μ v ℓ := by
        rw [← sum_filter, mul_sum]
    _ ≤ Csup * ∑ z ∈ ball ℓ', ∑ ℓ ∈ univ.filter (fun ℓ => endp ℓ = z), D.μ v ℓ := by
        apply mul_le_mul_of_nonneg_left _ hCsup
        rw [← sum_fiberwise_of_maps_to (g := endp) (t := ball ℓ')
          (fun ℓ hℓ => (mem_filter.1 hℓ).2)]
        refine sum_le_sum fun z _ => ?_
        refine sum_le_sum_of_subset_of_nonneg ?_ fun ℓ _ _ => hD.1 v ℓ
        intro ℓ hℓ
        simp only [mem_filter] at hℓ ⊢
        exact ⟨mem_univ _, hℓ.2⟩
    _ ≤ Csup * ∑ z ∈ ball ℓ', Ccol * dneg L (γ * m) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hcol z) hCsup
    _ = Csup * ((ball ℓ').card * (Ccol * dneg L (γ * m))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Csup * (Kb * (Ccol * dneg L (γ * m))) := by
        apply mul_le_mul_of_nonneg_left _ hCsup
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hball ℓ') hdn
    _ = Csup * Kb * Ccol * dneg L (γ * m) := by ring

theorem g4_bwd {W P : Type*} [DecidableEq W] [Fintype P] [DecidableEq P] (D : Diagram ι Λ)
    (hD : D.Pos) (w : ι) (endp : Λ → W) (ball : W → Finset W) (pref : Λ → P) (pend : P → W)
    {Kb : ℕ} {Csup Cext Ccolp L γ t : ℝ} (hCsup : 0 ≤ Csup) (hCext : 0 ≤ Cext)
    (hCcolp : 0 ≤ Ccolp) (hball : ∀ z, (ball z).card ≤ Kb)
    (hsupp : ∀ y ℓ, D.A w y ℓ ≠ 0 → pend (pref ℓ) ∈ ball (endp y))
    (hsup : ∀ y ℓ, D.A w y ℓ ≤ Csup)
    (hext : ∀ p, ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), D.μ (D.π w) ℓ ≤ Cext * dneg L t)
    (hcolp : ∀ z, ∑ p ∈ univ.filter (fun p => pend p = z), dneg L t ≤ Ccolp * dneg L (γ * t)) :
    ∀ y, ∑ ℓ, D.A w y ℓ * D.μ (D.π w) ℓ ≤ Csup * Kb * Cext * Ccolp * dneg L (γ * t) := by
  classical
  intro y
  set μ := D.μ (D.π w) with hμdef
  have hμ0 : ∀ ℓ, 0 ≤ μ ℓ := hD.1 (D.π w)
  set B := ball (endp y) with hB
  have hdn : 0 ≤ Ccolp * dneg L (γ * t) := mul_nonneg hCcolp (dneg_pos _ _).le
  have hpt : ∀ ℓ, D.A w y ℓ * μ ℓ ≤ (if pend (pref ℓ) ∈ B then Csup * μ ℓ else 0) := by
    intro ℓ
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (hsup y ℓ) (hμ0 ℓ)
    · have : D.A w y ℓ = 0 := by
        by_contra hne; exact h (hsupp y ℓ hne)
      rw [this, zero_mul]
  -- the prefixes near the endpoint
  set Pn := univ.filter (fun p => pend p ∈ B) with hPn
  have step1 : ∑ ℓ ∈ univ.filter (fun ℓ => pend (pref ℓ) ∈ B), μ ℓ ≤
      ∑ p ∈ Pn, ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), μ ℓ := by
    rw [← sum_fiberwise_of_maps_to (g := pref) (t := Pn) (fun ℓ hℓ => by
      rw [hPn, mem_filter]; exact ⟨mem_univ _, (mem_filter.1 hℓ).2⟩)]
    refine sum_le_sum fun p _ => ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun ℓ _ _ => hμ0 ℓ
    intro ℓ hℓ
    simp only [mem_filter] at hℓ ⊢
    exact ⟨mem_univ _, hℓ.2⟩
  have step2 : ∑ p ∈ Pn, dneg L t ≤ ∑ z ∈ B, ∑ p ∈ univ.filter (fun p => pend p = z), dneg L t := by
    rw [← sum_fiberwise_of_maps_to (g := pend) (t := B) (fun p hp => (mem_filter.1 hp).2)]
    refine sum_le_sum fun z _ => ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => (dneg_pos _ _).le
    intro p hp
    simp only [mem_filter] at hp ⊢
    exact ⟨mem_univ _, hp.2⟩
  calc ∑ ℓ, D.A w y ℓ * μ ℓ
      ≤ ∑ ℓ, (if pend (pref ℓ) ∈ B then Csup * μ ℓ else 0) := sum_le_sum fun ℓ _ => hpt ℓ
    _ = Csup * ∑ ℓ ∈ univ.filter (fun ℓ => pend (pref ℓ) ∈ B), μ ℓ := by
        rw [← sum_filter, mul_sum]
    _ ≤ Csup * ∑ p ∈ Pn, ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), μ ℓ :=
        mul_le_mul_of_nonneg_left step1 hCsup
    _ ≤ Csup * ∑ p ∈ Pn, Cext * dneg L t :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hext p) hCsup
    _ = Csup * (Cext * ∑ p ∈ Pn, dneg L t) := by congr 1; rw [mul_sum]
    _ ≤ Csup * (Cext * ∑ z ∈ B, ∑ p ∈ univ.filter (fun p => pend p = z), dneg L t) := by
        apply mul_le_mul_of_nonneg_left _ hCsup
        exact mul_le_mul_of_nonneg_left step2 hCext
    _ ≤ Csup * (Cext * ∑ z ∈ B, Ccolp * dneg L (γ * t)) := by
        apply mul_le_mul_of_nonneg_left _ hCsup
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hcolp z) hCext
    _ = Csup * (Cext * (B.card * (Ccolp * dneg L (γ * t)))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Csup * (Cext * (Kb * (Ccolp * dneg L (γ * t)))) := by
        apply mul_le_mul_of_nonneg_left _ hCsup
        apply mul_le_mul_of_nonneg_left _ hCext
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hball (endp y)) hdn
    _ = Csup * Kb * Cext * Ccolp * dneg L (γ * t) := by ring

theorem g6_loop_L1 (D : Diagram ι Λ) (ℓ₀ : Λ) {R : ι} (hR : D.π R = R) {P : ℝ}
    (hP : ∑ ℓ, D.μ R ℓ * D.A R ℓ ℓ ≤ P) : D.massOn ℓ₀ {R} ≤ P := by
  rw [massOn_loop D ℓ₀ hR]; exact hP

/-- The mass of a two-cycle `R ⇄ Q` as a double sum. -/
theorem massOn_two (D : Diagram ι Λ) (ℓ₀ : Λ) {R Q : ι} (hRQ : R ≠ Q) (hπR : D.π R = Q)
    (hπQ : D.π Q = R) :
    D.massOn ℓ₀ {R, Q} = ∑ x, ∑ y, D.μ R x * D.A R x y * (D.μ Q y * D.A Q y x) := by
  unfold Diagram.massOn
  have e : ∀ L : ι → Λ, ∏ v ∈ ({R, Q} : Finset ι), D.μ v (L v) * D.A v (L v) (L (D.π v)) =
      (fun x y => D.μ R x * D.A R x y * (D.μ Q y * D.A Q y x)) (L R) (L Q) := by
    intro L; rw [prod_pair hRQ, hπR, hπQ]
  simp only [e]
  exact sum_labelsOn_pair ℓ₀ hRQ (fun x y => D.μ R x * D.A R x y * (D.μ Q y * D.A Q y x))

theorem g6_two_L1 (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {R Q : ι} (hRQ : R ≠ Q)
    (hπR : D.π R = Q) (hπQ : D.π Q = R) {P s : ℝ} (hs0 : 0 ≤ s)
    (hP : ∑ x, ∑ y, D.μ R x * D.A R x y * D.μ Q y ≤ P) (hs : ∀ y x, D.A Q y x ≤ s) :
    D.massOn ℓ₀ {R, Q} ≤ s * P := by
  rw [massOn_two D ℓ₀ hRQ hπR hπQ]
  calc ∑ x, ∑ y, D.μ R x * D.A R x y * (D.μ Q y * D.A Q y x)
      ≤ ∑ x, ∑ y, s * (D.μ R x * D.A R x y * D.μ Q y) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        have h0 : 0 ≤ D.μ R x * D.A R x y * D.μ Q y :=
          mul_nonneg (mul_nonneg (hD.1 R x) (hD.2 R x y)) (hD.1 Q y)
        have := mul_le_mul_of_nonneg_left (hs y x) h0
        nlinarith
    _ = s * ∑ x, ∑ y, D.μ R x * D.A R x y * D.μ Q y := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_sum]
    _ ≤ s * P := mul_le_mul_of_nonneg_left hP hs0

theorem g6_loop_sup (D : Diagram ι Λ) (ℓ₀ : Λ) {R : ι} (hR : D.π R = R) {s : ℝ}
    (hs : ∀ ℓ, D.A R ℓ ℓ ≤ s) (ℓ : Λ) : (D.pin R ℓ).massOn ℓ₀ {R} ≤ s := by
  rw [pin_massOn_loop D ℓ₀ hR ℓ]; exact hs ℓ

theorem g6_two_sup (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {R Q : ι} (hRQ : R ≠ Q)
    (hπR : D.π R = Q) (hπQ : D.π Q = R) {s s' Cf L γ rQ sQ B : ℝ} (hs0 : 0 ≤ s) (hs'0 : 0 ≤ s')
    (hCf : 0 ≤ Cf) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hs : ∀ y x, D.A Q y x ≤ s) (hs' : ∀ x y, D.A R x y ≤ s')
    (hb : ∀ x, ∑ y, D.A R x y * D.μ Q y ≤ Cf * dneg L (γ * rQ))
    (ha : ∀ x, ∑ y, D.μ Q y * D.A Q y x ≤ Cf * dneg L (γ * sQ)) (hrs : B ≤ rQ + sQ) (ℓ : Λ) :
    (D.pin R ℓ).massOn ℓ₀ {R, Q} ≤ Real.sqrt (s * s') * Cf * dneg L (γ / 2 * B) := by
  classical
  have hQR : Q ≠ R := fun h => hRQ h.symm
  have hμR : (D.pin R ℓ).μ R = Pi.single ℓ 1 := by
    show Function.update D.μ R (Pi.single ℓ 1) R = _
    rw [Function.update_self]
  have hμQ : (D.pin R ℓ).μ Q = D.μ Q := by
    show Function.update D.μ R (Pi.single ℓ 1) Q = _
    rw [Function.update_of_ne hQR]
  have hF : (D.pin R ℓ).massOn ℓ₀ {R, Q} = ∑ y, D.A R ℓ y * D.μ Q y * D.A Q y ℓ := by
    rw [massOn_two (D.pin R ℓ) ℓ₀ hRQ hπR hπQ, hμR, hμQ]
    show ∑ x, ∑ y, (Pi.single ℓ (1 : ℝ) : Λ → ℝ) x * D.A R x y * (D.μ Q y * D.A Q y x) = _
    rw [Fintype.sum_eq_single ℓ (fun x hx => by
      rw [Pi.single_apply, if_neg hx]; simp)]
    refine sum_congr rfl fun y _ => ?_
    rw [Pi.single_apply, if_pos rfl]; ring
  set F := ∑ y, D.A R ℓ y * D.μ Q y * D.A Q y ℓ with hFdef
  have hF0 : 0 ≤ F := sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hD.2 R ℓ y) (hD.1 Q y)) (hD.2 Q y ℓ)
  have hb1 : F ≤ s * (Cf * dneg L (γ * rQ)) := by
    calc F ≤ ∑ y, s * (D.A R ℓ y * D.μ Q y) := by
          refine sum_le_sum fun y _ => ?_
          have h0 : 0 ≤ D.A R ℓ y * D.μ Q y := mul_nonneg (hD.2 R ℓ y) (hD.1 Q y)
          have := mul_le_mul_of_nonneg_left (hs y ℓ) h0
          nlinarith
      _ = s * ∑ y, D.A R ℓ y * D.μ Q y := by rw [mul_sum]
      _ ≤ s * (Cf * dneg L (γ * rQ)) := mul_le_mul_of_nonneg_left (hb ℓ) hs0
  have hb2 : F ≤ s' * (Cf * dneg L (γ * sQ)) := by
    calc F ≤ ∑ y, s' * (D.μ Q y * D.A Q y ℓ) := by
          refine sum_le_sum fun y _ => ?_
          have h0 : 0 ≤ D.μ Q y * D.A Q y ℓ := mul_nonneg (hD.1 Q y) (hD.2 Q y ℓ)
          have := mul_le_mul_of_nonneg_left (hs' ℓ y) h0
          nlinarith
      _ = s' * ∑ y, D.μ Q y * D.A Q y ℓ := by rw [mul_sum]
      _ ≤ s' * (Cf * dneg L (γ * sQ)) := mul_le_mul_of_nonneg_left (ha ℓ) hs'0
  rw [hF]
  set X := Real.sqrt (s * s') * Cf * dneg L (γ / 2 * B) with hX
  have hX0 : 0 ≤ X := by rw [hX]; have := dneg_pos L (γ / 2 * B); positivity
  have hdn : dneg L (γ * rQ) * dneg L (γ * sQ) ≤ dneg L (γ / 2 * B) * dneg L (γ / 2 * B) := by
    rw [← dneg_add, ← dneg_add]
    apply dneg_anti hL
    nlinarith
  have hXsq : X * X = (s * s') * Cf ^ 2 * (dneg L (γ / 2 * B) * dneg L (γ / 2 * B)) := by
    rw [hX]
    have := Real.mul_self_sqrt (mul_nonneg hs0 hs'0)
    calc Real.sqrt (s * s') * Cf * dneg L (γ / 2 * B) * (Real.sqrt (s * s') * Cf * dneg L (γ / 2 * B))
        = (Real.sqrt (s * s') * Real.sqrt (s * s')) * Cf ^ 2 *
            (dneg L (γ / 2 * B) * dneg L (γ / 2 * B)) := by ring
      _ = _ := by rw [this]
  have hFF : F * F ≤ X * X := by
    calc F * F ≤ (s * (Cf * dneg L (γ * rQ))) * (s' * (Cf * dneg L (γ * sQ))) :=
          mul_le_mul hb1 hb2 hF0 (le_trans hF0 hb1)
      _ = (s * s') * Cf ^ 2 * (dneg L (γ * rQ) * dneg L (γ * sQ)) := by ring
      _ ≤ (s * s') * Cf ^ 2 * (dneg L (γ / 2 * B) * dneg L (γ / 2 * B)) :=
          mul_le_mul_of_nonneg_left hdn (by positivity)
      _ = X * X := hXsq.symm
  by_contra hcon
  push Not at hcon
  have := mul_self_lt_mul_self hX0 hcon
  linarith

theorem schur_L2 {Λ' : Type*} [Fintype Λ'] (μ : Λ → ℝ) (μ' : Λ' → ℝ) (A : Λ → Λ' → ℝ)
    (hμ : ∀ ℓ, 0 ≤ μ ℓ) (hμ' : ∀ ℓ, 0 ≤ μ' ℓ) (hA : ∀ ℓ ℓ', 0 ≤ A ℓ ℓ') {a b : ℝ} (hb0 : 0 ≤ b)
    (ha : ∀ ℓ', ∑ ℓ, μ ℓ * A ℓ ℓ' ≤ a) (hb : ∀ ℓ, ∑ ℓ', A ℓ ℓ' * μ' ℓ' ≤ b) (G : Λ' → ℝ)
    (hG : ∀ ℓ', 0 ≤ G ℓ') :
    ∑ ℓ, μ ℓ * (∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ') ^ 2 ≤ a * b * ∑ ℓ', μ' ℓ' * G ℓ' ^ 2 := by
  have hw : ∀ ℓ ℓ', 0 ≤ A ℓ ℓ' * μ' ℓ' := fun ℓ ℓ' => mul_nonneg (hA ℓ ℓ') (hμ' ℓ')
  have hcs : ∀ ℓ, (∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ') ^ 2 ≤
      b * ∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ' ^ 2 := by
    intro ℓ
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ℓ' => Real.sqrt (A ℓ ℓ' * μ' ℓ'))
      (fun ℓ' => Real.sqrt (A ℓ ℓ' * μ' ℓ') * G ℓ')
    have e1 : ∑ ℓ', Real.sqrt (A ℓ ℓ' * μ' ℓ') * (Real.sqrt (A ℓ ℓ' * μ' ℓ') * G ℓ') =
        ∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ' := by
      refine sum_congr rfl fun ℓ' _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw ℓ ℓ')]
    have e2 : ∑ ℓ', Real.sqrt (A ℓ ℓ' * μ' ℓ') ^ 2 = ∑ ℓ', A ℓ ℓ' * μ' ℓ' :=
      sum_congr rfl fun ℓ' _ => Real.sq_sqrt (hw ℓ ℓ')
    have e3 : ∑ ℓ', (Real.sqrt (A ℓ ℓ' * μ' ℓ') * G ℓ') ^ 2 = ∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ' ^ 2 :=
      sum_congr rfl fun ℓ' _ => by rw [mul_pow, Real.sq_sqrt (hw ℓ ℓ')]
    rw [e1, e2, e3] at h
    have hX0 : 0 ≤ ∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ' ^ 2 :=
      sum_nonneg fun ℓ' _ => mul_nonneg (hw ℓ ℓ') (sq_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_right (hb ℓ) hX0)
  calc ∑ ℓ, μ ℓ * (∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ') ^ 2
      ≤ ∑ ℓ, μ ℓ * (b * ∑ ℓ', A ℓ ℓ' * μ' ℓ' * G ℓ' ^ 2) :=
        sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hcs ℓ) (hμ ℓ)
    _ = b * ∑ ℓ', (∑ ℓ, μ ℓ * A ℓ ℓ') * (μ' ℓ' * G ℓ' ^ 2) := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun ℓ' _ => sum_congr rfl fun ℓ _ => by ring
    _ ≤ b * ∑ ℓ', a * (μ' ℓ' * G ℓ' ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hb0
        exact sum_le_sum fun ℓ' _ =>
          mul_le_mul_of_nonneg_right (ha ℓ') (mul_nonneg (hμ' ℓ') (sq_nonneg _))
    _ = a * b * ∑ ℓ', μ' ℓ' * G ℓ' ^ 2 := by rw [← mul_sum]; ring

theorem g5_pivot {I : Type*} [Fintype I] [DecidableEq I] (μ F : Λ → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (piv : Λ → I) {Cpiv : ℝ} (hCpiv : 0 ≤ Cpiv)
    (hpiv : ∀ i, ∑ x ∈ univ.filter (fun x => piv x = i), μ x ≤ Cpiv) :
    ∑ i, (∑ x ∈ univ.filter (fun x => piv x = i), μ x * F x) ^ 2 ≤
      Cpiv * ∑ x, μ x * F x ^ 2 := by
  have hcs : ∀ i, (∑ x ∈ univ.filter (fun x => piv x = i), μ x * F x) ^ 2 ≤
      Cpiv * ∑ x ∈ univ.filter (fun x => piv x = i), μ x * F x ^ 2 := by
    intro i
    set s := univ.filter (fun x => piv x = i)
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (μ x))
      (fun x => Real.sqrt (μ x) * F x)
    have e1 : ∑ x ∈ s, Real.sqrt (μ x) * (Real.sqrt (μ x) * F x) = ∑ x ∈ s, μ x * F x :=
      sum_congr rfl fun x _ => by rw [← mul_assoc, Real.mul_self_sqrt (hμ x)]
    have e2 : ∑ x ∈ s, Real.sqrt (μ x) ^ 2 = ∑ x ∈ s, μ x :=
      sum_congr rfl fun x _ => Real.sq_sqrt (hμ x)
    have e3 : ∑ x ∈ s, (Real.sqrt (μ x) * F x) ^ 2 = ∑ x ∈ s, μ x * F x ^ 2 :=
      sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hμ x)]
    rw [e1, e2, e3] at h
    have hX0 : 0 ≤ ∑ x ∈ s, μ x * F x ^ 2 := sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_right (hpiv i) hX0)
  calc ∑ i, (∑ x ∈ univ.filter (fun x => piv x = i), μ x * F x) ^ 2
      ≤ ∑ i, Cpiv * ∑ x ∈ univ.filter (fun x => piv x = i), μ x * F x ^ 2 :=
        sum_le_sum fun i _ => hcs i
    _ = Cpiv * ∑ x, μ x * F x ^ 2 := by
        rw [← mul_sum, sum_fiberwise univ piv (fun x => μ x * F x ^ 2)]

end ADL

theorem hext_of_HExt {V : Type} [DecidableEq V] {Λ : Type} [Fintype Λ] {d : ℕ} (hd : 2 ≤ d)
    {Cext : ℝ} (hCext : 0 ≤ Cext) (arm pref : Λ → List V) (μ : Λ → ℝ) (t : ℕ)
    (hμ : ∀ ℓ, 0 ≤ μ ℓ) (hpre : ∀ ℓ, pref ℓ <+: arm ℓ) (hlen : ∀ ℓ, (pref ℓ).length = t + 1)
    (hext : SC.Hrel.HExt d Cext arm μ) :
    ∀ p : List V, ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), μ ℓ ≤ Cext * dneg (Real.log d) t := by
  classical
  intro p
  rw [dneg_log_nat (by omega) t]
  by_cases hne : (univ.filter (fun ℓ => pref ℓ = p)).Nonempty
  · obtain ⟨ℓ₁, hℓ₁⟩ := hne
    have hp : p.length = t + 1 := by
      rw [mem_filter] at hℓ₁; rw [← hℓ₁.2]; exact hlen ℓ₁
    have h := hext p t hp
    refine le_trans ?_ h
    refine sum_le_sum_of_subset_of_nonneg ?_ fun ℓ _ _ => hμ ℓ
    intro ℓ hℓ
    rw [mem_filter] at hℓ ⊢
    exact ⟨mem_univ _, hℓ.2 ▸ hpre ℓ⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty]
    positivity

theorem g7_C1G7 {d γ : ℝ} (hd : 1 < d) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {Θ : Type*} {D0 : Θ → ℕ}
    {Q : Θ → ℕ → ℕ → ℝ} {F : Θ → ℕ → ℕ → ℕ → ℝ} (h3 : G3Steps D0 d γ Q)
    (h7 : G7Steps d γ Q F) :
    ∀ θ : Θ, ∃ C : ℝ, 0 < C ∧ ∀ (k A B : ℕ) (Z S : ℝ), 1 ≤ k → 0 ≤ Z →
      S ≤ F θ k A B * Z → S ≤ C ^ k * dneg (Real.log d) (c1G7 γ * (A + B)) * Z := by
  intro θ
  obtain ⟨c₁, hc₁, -, hall⟩ := c1G7_order hd hγ hγ1 h3 h7
  obtain ⟨C, hC, hF⟩ := hall θ
  refine ⟨C, hC, fun k A B Z S hk hZ hS => hS.trans ?_⟩
  have h := hF k A B hk
  rw [rpow_neg_eq_dneg (by linarith), hc₁] at h
  have : c1G7 γ = γ ^ 2 / 256 := rfl
  rw [this]
  exact mul_le_mul_of_nonneg_right h hZ

end CritFPTAS.SCGeom.N
