import CritFPTAS.SCGeomN_adl

/-!
# SC-GEOMETRY node proofs for (G5): one chain edge, the near case (G8), the root case

Obligation `scgeom`; frozen statements in `SCGeomNodes.lean` (design log
`formalization/reports/SCGEOM-design.md` §5). Each theorem has **exactly** the frozen type, in the
namespace `CritFPTAS.SCGeom.N`. Sorry-free.

Reused: engine `massOn_branch_split`, `branchMass`, `pin_pos`, `massOn_nonneg`, `fiber_regroup`,
`group_sum_eq`, `fwdBd_nonneg` (`SCGeomEngine`); `pin_tree_le`, `prod_aoff_le`, `dneg_add`,
`dneg_anti` (`SCGeomShape`); root `SCGen.massOn_eq_sum_pin`, `SCGen.adl_l2_le`, `SCGen.mem_labelsOn`;
`N.schur_L2` (`SCGeomN_adl`); Mathlib `Finset.sum_sq_le_sq_sum_of_nonneg`, `Finset.sum_fiberwise`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom.N

open Finset CritFPTAS.SCGen CritFPTAS.SCGeom

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- Labelings on a single vertex are its labels. -/
theorem sum_labelsOn_one (ℓ₀ : Λ) (v : ι) (h : Λ → ℝ) :
    ∑ L ∈ Diagram.labelsOn ℓ₀ ({v} : Finset ι), h (L v) = ∑ y, h y := by
  refine Finset.sum_bij' (fun L _ => L v) (fun l _ => Function.update (fun _ => ℓ₀) v l)
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro l _
    rw [mem_labelsOn]
    intro u hu
    have huv : u ≠ v := fun h => hu (h ▸ mem_singleton_self v)
    rw [Function.update_of_ne huv]
  · intro L hL
    funext u
    by_cases huv : u = v
    · subst huv; simp
    · rw [Function.update_of_ne huv]
      exact ((mem_labelsOn.1 hL) u (by simpa using huv)).symm
  · intro l _; simp
  · intro _ _; rfl

/-- `massOn S` reads the measures only on `S`. -/
theorem massOn_congr_mu (D₁ D₂ : Diagram ι Λ) (ℓ₀ : Λ) (S : Finset ι) (hπ : D₁.π = D₂.π)
    (hA : D₁.A = D₂.A) (hμ : ∀ v ∈ S, D₁.μ v = D₂.μ v) : D₁.massOn ℓ₀ S = D₂.massOn ℓ₀ S := by
  unfold Diagram.massOn
  refine sum_congr rfl fun L _ => prod_congr rfl fun v hv => ?_
  rw [hμ v hv, hA, hπ]

theorem pin_chain_step (D : Diagram ι Λ) (ℓ₀ : Λ) {S : Finset ι} {w : ι} (hS : D.Closed S)
    (hw : w ∉ S) (hπw : D.π w ∈ S) (x : Λ) :
    (D.pin w x).massOn ℓ₀ (insert w S) =
      ∑ ℓ, D.A w x ℓ * D.μ (D.π w) ℓ * (D.pin (D.π w) ℓ).massOn ℓ₀ S := by
  classical
  set D' := D.pin w x with hD'
  have hRw : D.π w ≠ w := fun h => hw (h ▸ hπw)
  have hdisj : Disjoint S {w} := disjoint_singleton_right.2 hw
  have hC' : D'.Closed S := hS
  have hB : ∀ v ∈ ({w} : Finset ι), D'.π v ∈ ({w} : Finset ι) ∨ D'.π v = D.π w := by
    intro v hv; rw [mem_singleton] at hv; subst hv; exact Or.inr rfl
  have hsplit := massOn_branch_split D' ℓ₀ hdisj hC' hπw hB
  have hins : insert w S = S ∪ {w} := by rw [insert_eq, union_comm]
  rw [hins, hsplit]
  refine sum_congr rfl fun ℓ _ => ?_
  have hμR : D'.μ (D.π w) = D.μ (D.π w) := by
    show Function.update D.μ w (Pi.single x 1) (D.π w) = _
    rw [Function.update_of_ne hRw]
  have hpin : (D'.pin (D.π w) ℓ).massOn ℓ₀ S = (D.pin (D.π w) ℓ).massOn ℓ₀ S := by
    refine massOn_congr_mu _ _ ℓ₀ S rfl rfl fun v hv => ?_
    have hvw : v ≠ w := fun h => hw (h ▸ hv)
    show Function.update (Function.update D.μ w (Pi.single x 1)) (D.π w) (Pi.single ℓ 1) v =
      Function.update D.μ (D.π w) (Pi.single ℓ 1) v
    by_cases hvR : v = D.π w
    · subst hvR; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hvR, Function.update_of_ne hvR, Function.update_of_ne hvw]
  have hbr : branchMass D' ℓ₀ (D.π w) {w} ℓ = D.A w x ℓ := by
    unfold branchMass
    simp only [prod_singleton]
    have e : ∀ L : ι → Λ, D'.μ w (L w) * D'.A w (L w) (Function.update L (D.π w) ℓ (D'.π w)) =
        (fun y => (Pi.single x (1 : ℝ) : Λ → ℝ) y * D.A w y ℓ) (L w) := by
      intro L
      show Function.update D.μ w (Pi.single x 1) w (L w) *
          D.A w (L w) (Function.update L (D.π w) ℓ (D.π w)) = _
      rw [Function.update_self, Function.update_self]
    simp only [e]
    rw [sum_labelsOn_one ℓ₀ w (fun y => (Pi.single x (1 : ℝ) : Λ → ℝ) y * D.A w y ℓ)]
    rw [Fintype.sum_eq_single x (fun y hy => by rw [Pi.single_apply, if_neg hy, zero_mul])]
    rw [Pi.single_apply, if_pos rfl, one_mul]
  rw [hμR, hpin, hbr]
  ring

theorem g5_step (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {S : Finset ι} {w : ι}
    (hS : D.Closed S) (hw : w ∉ S) (hπw : D.π w ∈ S) {a b : ℝ} (ha : D.FwdBd w a)
    (hb : ∀ y, ∑ ℓ, D.A w y ℓ * D.μ (D.π w) ℓ ≤ b) :
    ∑ x, D.μ w x * ((D.pin w x).massOn ℓ₀ (insert w S)) ^ 2 ≤
      a * b * ∑ ℓ, D.μ (D.π w) ℓ * ((D.pin (D.π w) ℓ).massOn ℓ₀ S) ^ 2 := by
  have hb0 : 0 ≤ b :=
    le_trans (sum_nonneg fun ℓ _ => mul_nonneg (hD.2 w ℓ₀ ℓ) (hD.1 _ ℓ)) (hb ℓ₀)
  have e : ∀ x, (D.pin w x).massOn ℓ₀ (insert w S) =
      ∑ ℓ, D.A w x ℓ * D.μ (D.π w) ℓ * (D.pin (D.π w) ℓ).massOn ℓ₀ S :=
    fun x => pin_chain_step D ℓ₀ hS hw hπw x
  simp only [e]
  exact schur_L2 (D.μ w) (D.μ (D.π w)) (D.A w) (hD.1 w) (hD.1 _) (hD.2 w) hb0 ha hb
    (fun ℓ => (D.pin (D.π w) ℓ).massOn ℓ₀ S)
    (fun ℓ => massOn_nonneg _ (pin_pos D hD _ ℓ) ℓ₀ S)

theorem g5_near {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {C : Finset ι} {w R : ι} (hC : D.Closed C)
    (hR : R ∈ C) (hw : w ∉ C) (hπw : D.π w = R) (pref : Λ → P) (piv : P → I) (pivR : Λ → I)
    (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ) (Ã : Λ → P → ℝ) (hÃ0 : ∀ x p, 0 ≤ Ã x p)
    (hrel : ∀ x ℓ, D.A w x ℓ ≤ Ã x (pref ℓ)) {a' b' ν : ℝ} (hν : 0 < ν)
    (ha' : ∀ p, ∑ x, D.μ w x * Ã x p ≤ a') (hb' : ∀ x, ∑ p, Ã x p * ν ≤ b') :
    ∑ x, D.μ w x * ((D.pin w x).massOn ℓ₀ (insert w C)) ^ 2 ≤
      a' * b' * ν⁻¹ * ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 := by
  classical
  subst hπw
  set R := D.π w
  -- `h ℓ = μ_R(ℓ) F_R(ℓ)`, `g p` its group integral over the named prefix `p`
  set h : Λ → ℝ := fun ℓ => D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C with hhdef
  have hh0 : ∀ ℓ, 0 ≤ h ℓ := fun ℓ =>
    mul_nonneg (hD.1 R ℓ) (massOn_nonneg _ (pin_pos D hD R ℓ) ℓ₀ C)
  set g : P → ℝ := fun p => ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), h ℓ with hgdef
  have hg0 : ∀ p, 0 ≤ g p := fun p => sum_nonneg fun ℓ _ => hh0 ℓ
  have hb0 : 0 ≤ b' :=
    le_trans (sum_nonneg fun p _ => mul_nonneg (hÃ0 ℓ₀ p) hν.le) (hb' ℓ₀)
  -- pointwise: `F_w(x) ≤ Σ_p Ã(x,p) ν (g p / ν)`
  have hpt : ∀ x, (D.pin w x).massOn ℓ₀ (insert w C) ≤
      ∑ p, Ã x p * ν * (g p / ν) := by
    intro x
    rw [pin_chain_step D ℓ₀ hC hw hR x]
    calc ∑ ℓ, D.A w x ℓ * D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C
        = ∑ ℓ, D.A w x ℓ * h ℓ := sum_congr rfl fun ℓ _ => by rw [hhdef]; ring
      _ ≤ ∑ ℓ, h ℓ * Ã x (pref ℓ) := sum_le_sum fun ℓ _ => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hrel x ℓ) (hh0 ℓ)
      _ = ∑ p, g p * Ã x p := fiber_regroup h pref (Ã x)
      _ = ∑ p, Ã x p * ν * (g p / ν) := sum_congr rfl fun p _ => by field_simp
  have hF0 : ∀ x, 0 ≤ (D.pin w x).massOn ℓ₀ (insert w C) := fun x =>
    massOn_nonneg _ (pin_pos D hD w x) ℓ₀ _
  have hsq : ∀ x, ((D.pin w x).massOn ℓ₀ (insert w C)) ^ 2 ≤
      (∑ p, Ã x p * ν * (g p / ν)) ^ 2 := fun x => pow_le_pow_left₀ (hF0 x) (hpt x) 2
  have hschur := schur_L2 (D.μ w) (fun _ : P => ν) Ã (hD.1 w) (fun _ => hν.le) hÃ0 hb0 ha' hb'
    (fun p => g p / ν) (fun p => div_nonneg (hg0 p) hν.le)
  -- `Σ_p ν (g p/ν)² = ν⁻¹ Σ_p g p²`
  have e1 : ∑ p, ν * (g p / ν) ^ 2 = ν⁻¹ * ∑ p, g p ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun p _ => by field_simp
  -- `Σ_p g p² ≤ Σ_i f(i)²` (the prefix retains its pivot)
  have e2 : ∑ p, g p ^ 2 ≤ ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i), h ℓ) ^ 2 := by
    rw [← sum_fiberwise univ piv (fun p => g p ^ 2)]
    refine sum_le_sum fun i _ => ?_
    have hgrp := group_sum_eq h pref piv i
    have hfil : univ.filter (fun l => piv (pref l) = i) = univ.filter (fun l => pivR l = i) := by
      ext l; simp [hpiv l]
    rw [hfil] at hgrp
    rw [← hgrp]
    exact sum_sq_le_sq_sum_of_nonneg fun p _ => hg0 p
  have hν' : 0 ≤ ν⁻¹ := inv_nonneg.2 hν.le
  have ha'0 : 0 ≤ a' :=
    le_trans (sum_nonneg fun x _ => mul_nonneg (hD.1 w x) (hÃ0 x (pref ℓ₀))) (ha' (pref ℓ₀))
  calc ∑ x, D.μ w x * ((D.pin w x).massOn ℓ₀ (insert w C)) ^ 2
      ≤ ∑ x, D.μ w x * (∑ p, Ã x p * ν * (g p / ν)) ^ 2 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsq x) (hD.1 w x)
    _ ≤ a' * b' * ∑ p, ν * (g p / ν) ^ 2 := hschur
    _ = a' * b' * ν⁻¹ * ∑ p, g p ^ 2 := by rw [e1]; ring
    _ ≤ a' * b' * ν⁻¹ * ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i), h ℓ) ^ 2 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)

theorem g5_root {γ L Cf Csf Cpc : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hCf : 1 ≤ Cf) (hCsf : 0 ≤ Csf)
    (hCpc : 0 ≤ Cpc) (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z) (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * dneg L (γ * m x))
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * dneg L (γ / 2 * B)) :
    ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ T) ^ 2 ≤
      Cf ^ (2 * T.card) * Csf * Cpc * Z * dneg L (γ / 2 * (∑ x ∈ T, m x - m R)) := by
  have : Nonempty Λ := ⟨ℓ₀⟩
  set Pt := ∏ x ∈ T \ C, aoff x with hPt
  have h0 : ∀ x ∈ T \ C, 0 ≤ aoff x := fun x hx => fwdBd_nonneg D hD ℓ₀ (haoff x hx)
  have hPt0 : 0 ≤ Pt := prod_nonneg h0
  set Moff := ∑ x ∈ T \ C, m x with hMoff
  have hMoff0 : 0 ≤ Moff := sum_nonneg fun x _ => hm x
  have hB0 : 0 ≤ B := by rw [hBdef]; exact sum_nonneg fun x _ => hm x
  have hMsum : ∑ x ∈ T, m x - m R = Moff + B := by
    rw [← sum_sdiff hCT, ← add_sum_erase C m hR, hBdef]; ring
  -- trees: `F^T ≤ Pt · F^C` pointwise
  have hFC0 : ∀ ℓ, 0 ≤ (D.pin R ℓ).massOn ℓ₀ C := fun ℓ =>
    massOn_nonneg _ (pin_pos D hD R ℓ) ℓ₀ C
  have hFT0 : ∀ ℓ, 0 ≤ (D.pin R ℓ).massOn ℓ₀ T := fun ℓ =>
    massOn_nonneg _ (pin_pos D hD R ℓ) ℓ₀ T
  have htree : ∀ ℓ, ((D.pin R ℓ).massOn ℓ₀ T) ^ 2 ≤ Pt ^ 2 * ((D.pin R ℓ).massOn ℓ₀ C) ^ 2 := by
    intro ℓ
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hFT0 ℓ) (pin_tree_le D hD ℓ₀ hT hC hCT hper hR aoff haoff ℓ) 2
  -- (G6) in `L²`: sup × `L¹`
  have hl2 := adl_l2_le (D.μ R) (fun ℓ => (D.pin R ℓ).massOn ℓ₀ C) (hD.1 R) hFC0 hSF
  rw [← massOn_eq_sum_pin D ℓ₀ hR] at hl2
  have hG6 : ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤
      Csf * dneg L (γ / 2 * B) * (Cpc * Z) :=
    hl2.trans (mul_le_mul_of_nonneg_left hL1 (mul_nonneg hCsf (dneg_pos _ _).le))
  -- the tree product with rates
  have hPtr := prod_aoff_le aoff m h0 haoffr
  have hPt2 : Pt ^ 2 ≤ (Cf ^ (T \ C).card * dneg L (γ * Moff)) ^ 2 :=
    pow_le_pow_left₀ hPt0 hPtr 2
  have hcard : Cf ^ (T \ C).card ≤ Cf ^ T.card :=
    pow_le_pow_right₀ hCf (card_le_card sdiff_subset)
  have hCfk0 : 0 ≤ Cf ^ (T \ C).card := pow_nonneg (by linarith) _
  have hdnMoff : dneg L (γ * Moff) ^ 2 * dneg L (γ / 2 * B) ≤ dneg L (γ / 2 * (Moff + B)) := by
    rw [sq, ← dneg_add, ← dneg_add]
    apply dneg_anti hL
    nlinarith
  calc ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ T) ^ 2
      ≤ ∑ ℓ, D.μ R ℓ * (Pt ^ 2 * ((D.pin R ℓ).massOn ℓ₀ C) ^ 2) :=
        sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (htree ℓ) (hD.1 R ℓ)
    _ = Pt ^ 2 * ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ C) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun ℓ _ => by ring
    _ ≤ (Cf ^ (T \ C).card * dneg L (γ * Moff)) ^ 2 * (Csf * dneg L (γ / 2 * B) * (Cpc * Z)) :=
        mul_le_mul hPt2 hG6 (sum_nonneg fun ℓ _ => mul_nonneg (hD.1 R ℓ) (sq_nonneg _))
          (sq_nonneg _)
    _ = (Cf ^ (T \ C).card) ^ 2 * Csf * Cpc * Z *
          (dneg L (γ * Moff) ^ 2 * dneg L (γ / 2 * B)) := by ring
    _ ≤ (Cf ^ T.card) ^ 2 * Csf * Cpc * Z * dneg L (γ / 2 * (Moff + B)) := by
        apply mul_le_mul _ hdnMoff (by positivity) (by positivity)
        have h1 : (Cf ^ (T \ C).card) ^ 2 ≤ (Cf ^ T.card) ^ 2 := pow_le_pow_left₀ hCfk0 hcard 2
        have h2 : 0 ≤ Csf * Cpc * Z := by positivity
        nlinarith
    _ = Cf ^ (2 * T.card) * Csf * Cpc * Z * dneg L (γ / 2 * (∑ x ∈ T, m x - m R)) := by
        rw [hMsum, ← pow_mul, mul_comm T.card 2]

end CritFPTAS.SCGeom.N
