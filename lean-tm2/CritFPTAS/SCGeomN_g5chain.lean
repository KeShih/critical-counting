import CritFPTAS.SCGeomN_chain

/-!
# SC-GEOMETRY node proof: `g5_chain` ((G5) first estimate along a chain)

Obligation `scgeom`; frozen statement in `SCGeomNodes.lean` (design log
`formalization/reports/SCGEOM-design.md` §5.2). The theorem has **exactly** the frozen type, in the
namespace `CritFPTAS.SCGeom.N`. Sorry-free.

Proof (`geometry.md:67, :81–85`): remove the trees off `C ∪ chain` (`pin_tree_le`), propagate along the
chain (`g5_step`, induction `chain_aux`), and at the first child split `t ≥ c₁A/2` (Schur after (G4)
applied to (G6): `g5_step` + `adl_l2_le`) / `t < c₁A/2` ((G8): `g5_near` + (G7)).

Reused: `N.g5_step`, `N.g5_near` (`SCGeomN_chain`); `pin_tree_le`, `prod_aoff_le`, `dneg_add`,
`dneg_anti`, `dneg_le_one` (`SCGeomShape`); root `SCGen.adl_l2_le`, `SCGen.massOn_eq_sum_pin`;
Mathlib `Fin.sum_univ_succ`, `Fin.sum_univ_castSucc`, `Finset.sum_image`, `Finset.card_image_of_injective`,
`Finset.card_sdiff_add_card_eq_card`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom.N

open Finset CritFPTAS.SCGen CritFPTAS.SCGeom

variable {ι Λ P I : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- A chain ending in a closed `C` spans, with `C`, a closed set. -/
theorem chain_closed (D : Diagram ι Λ) {C : Finset ι} {R : ι} (hC : D.Closed C) (hR : R ∈ C)
    {n : ℕ} (u : Fin (n + 1) → ι) (hstep : ∀ j : Fin n, D.π (u j.castSucc) = u j.succ)
    (hlast : D.π (u (Fin.last n)) = R) : D.Closed (C ∪ univ.image u) := by
  intro v hv
  rcases mem_union.1 hv with hvC | hvU
  · exact mem_union_left _ (hC v hvC)
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hvU
    by_cases hj : (j : ℕ) < n
    · have hjj : j = (⟨j, hj⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hjj, hstep ⟨j, hj⟩]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    · have hjj : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [hjj, hlast]
      exact mem_union_left _ hR

/-- **The chain part** (`geometry.md:85` "Apply (G4) on all further chain edges"): by induction on
the chain length, with the backward bounds relaxed to `C_b`. -/
theorem chain_aux {γ L Cf Cb : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hCf : 0 ≤ Cf) (hCb : 0 ≤ Cb)
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {C : Finset ι} {R : ι} (hC : D.Closed C)
    (hR : R ∈ C) (m aoff : ι → ℝ) :
    ∀ (n : ℕ) (u : Fin (n + 1) → ι), Function.Injective u → (∀ j, u j ∉ C) →
      (∀ j : Fin n, D.π (u j.castSucc) = u j.succ) → D.π (u (Fin.last n)) = R →
      (∀ j, D.FwdBd (u j) (aoff (u j))) → (∀ j, aoff (u j) ≤ Cf * dneg L (γ * m (u j))) →
      (∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb) →
      ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ (C ∪ univ.image u)) ^ 2 ≤
        (Cf * Cb) ^ n * dneg L (γ * ∑ j : Fin n, m (u j.castSucc)) *
          ∑ x, D.μ (u (Fin.last n)) x *
            ((D.pin (u (Fin.last n)) x).massOn ℓ₀ (insert (u (Fin.last n)) C)) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro u _ _ _ _ _ _ _
    have himg : C ∪ univ.image u = insert (u 0) C := by
      rw [show (univ : Finset (Fin 1)) = {0} from rfl, image_singleton, union_comm,
        ← insert_eq]
    rw [himg]
    simp [dneg]
  | succ n ih =>
    intro u hinj huC hstep hlast haoff haoffr hbwd
    set u' : Fin (n + 1) → ι := fun j => u j.succ with hu'
    have hinj' : Function.Injective u' := fun a b h => Fin.succ_injective _ (hinj h)
    have huC' : ∀ j, u' j ∉ C := fun j => huC _
    have hstep' : ∀ j : Fin n, D.π (u' j.castSucc) = u' j.succ := by
      intro j
      have := hstep j.succ
      simp only [hu']
      rw [Fin.succ_castSucc]
      exact this
    have hlast' : D.π (u' (Fin.last n)) = R := by
      simp only [hu']; rw [Fin.succ_last]; exact hlast
    have ih' := ih u' hinj' huC' hstep' hlast' (fun j => haoff _) (fun j => haoffr _)
      (fun j y => hbwd _ y)
    set S' := C ∪ univ.image u' with hS'
    have hS'c : D.Closed S' := chain_closed D hC hR u' hstep' hlast'
    have hu0 : u 0 ∉ S' := by
      intro h
      rcases mem_union.1 h with h1 | h1
      · exact huC 0 h1
      · obtain ⟨j, -, hj⟩ := mem_image.1 h1
        exact Fin.succ_ne_zero j (hinj hj)
    have hπ0 : D.π (u 0) = u' 0 := by
      have := hstep 0; simpa [hu'] using this
    have hπ0S : D.π (u 0) ∈ S' := by
      rw [hπ0]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    have hins : C ∪ univ.image u = insert (u 0) S' := by
      ext v
      simp only [hS', mem_union, mem_insert, mem_image, mem_univ, true_and]
      constructor
      · rintro (h | ⟨a, rfl⟩)
        · exact Or.inr (Or.inl h)
        · induction a using Fin.cases with
          | zero => exact Or.inl rfl
          | succ b => exact Or.inr (Or.inr ⟨b, rfl⟩)
      · rintro (rfl | h | ⟨b, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨b.succ, rfl⟩
    have hstep0 := g5_step D hD ℓ₀ hS'c hu0 hπ0S (haoff 0) (hbwd 0)
    rw [hπ0] at hstep0
    have hlastu : u' (Fin.last n) = u (Fin.last (n + 1)) := by simp only [hu']; rw [Fin.succ_last]
    rw [hlastu] at ih'
    have ha0 : 0 ≤ aoff (u 0) := fwdBd_nonneg D hD ℓ₀ (haoff 0)
    have hΦ0 : 0 ≤ ∑ x, D.μ (u' 0) x * ((D.pin (u' 0) x).massOn ℓ₀ S') ^ 2 :=
      sum_nonneg fun x _ => mul_nonneg (hD.1 _ x) (sq_nonneg _)
    have hsum : ∑ j : Fin (n + 1), m (u j.castSucc) =
        m (u 0) + ∑ j : Fin n, m (u' j.castSucc) := by
      rw [Fin.sum_univ_succ]
      simp only [hu', Fin.succ_castSucc, Fin.castSucc_zero]
    rw [hins]
    refine hstep0.trans ?_
    rw [hsum, mul_add, dneg_add, pow_succ]
    have hbnd := mul_le_mul (haoffr 0) ih' hΦ0 (by have := dneg_pos L (γ * m (u 0)); positivity)
    calc aoff (u 0) * Cb * ∑ ℓ, D.μ (u' 0) ℓ * ((D.pin (u' 0) ℓ).massOn ℓ₀ S') ^ 2
        = Cb * (aoff (u 0) * ∑ ℓ, D.μ (u' 0) ℓ * ((D.pin (u' 0) ℓ).massOn ℓ₀ S') ^ 2) := by ring
      _ ≤ Cb * ((Cf * dneg L (γ * m (u 0))) * ((Cf * Cb) ^ n *
            dneg L (γ * ∑ j : Fin n, m (u' j.castSucc)) *
            ∑ x, D.μ (u (Fin.last (n + 1))) x *
              ((D.pin (u (Fin.last (n + 1))) x).massOn ℓ₀ (insert (u (Fin.last (n + 1))) C)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbnd hCb
      _ = _ := by ring

theorem g5_chain [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    {γ c₁ L Cf Cb Cpc Csf Cq7 : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2) (hL : 0 ≤ L)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf) (hCq7 : 0 ≤ Cq7)
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z)
    -- the chain `v = u 0 → u 1 → ⋯ → u n → R`
    (n : ℕ) (u : Fin (n + 1) → ι) (hu_inj : Function.Injective u) (huT : ∀ j, u j ∈ T)
    (huC : ∀ j, u j ∉ C) (hstep : ∀ j : Fin n, D.π (u j.castSucc) = u j.succ)
    (hlast : D.π (u (Fin.last n)) = R)
    -- receiving depths of the chain arrows
    (t : Fin (n + 1) → ℝ) (ht : ∀ j, 0 ≤ t j)
    -- (G4)₁ off the cycle, (G4)₂ on the chain arrows
    (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * dneg L (γ * m x))
    (hbwd : ∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb * dneg L (γ * t j))
    -- (G6) and (G7) at `R`
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * dneg L (γ / 2 * B))
    (pivR : Λ → I)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * dneg L (c₁ * (m R + B)) * Z)
    -- the named prefix at the first child `w = u n` and the relaxed test (H-rel)
    (pref : Λ → P) (piv : P → I) (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ)
    (Ã : Λ → P → ℝ) (hÃ0 : ∀ x p, 0 ≤ Ã x p)
    (hrel : ∀ x ℓ, D.A (u (Fin.last n)) x ℓ ≤ Ã x (pref ℓ))
    (hÃa : ∀ p, ∑ x, D.μ (u (Fin.last n)) x * Ã x p ≤ Cf * dneg L (γ * m (u (Fin.last n))))
    (hÃb : ∀ x, ∑ p, Ã x p * dneg L (t (Fin.last n)) ≤ Cb) :
    ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      (Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z * dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x) := by
  classical
  have hNe : Nonempty Λ := ⟨ℓ₀⟩
  set w := u (Fin.last n) with hwdef
  set A := m R with hA
  have hA0 : 0 ≤ A := hm R
  have hB0 : 0 ≤ B := by rw [hBdef]; exact sum_nonneg fun x _ => hm x
  have hCf0 : 0 ≤ Cf := by linarith
  have hCb0 : 0 ≤ Cb := by linarith
  have hc₁1 : c₁ ≤ 1 := by linarith
  -- the core `Ch = C ∪ chain`
  set U := univ.image u with hU
  set Ch := C ∪ U with hCh
  have hChc : D.Closed Ch := chain_closed D hC hR u hstep hlast
  have hUT : U ⊆ T := by
    intro v hv; obtain ⟨j, -, rfl⟩ := mem_image.1 hv; exact huT j
  have hChT : Ch ⊆ T := union_subset hCT hUT
  have hperCh : ∀ x ∈ T, D.Periodic x → x ∈ Ch := fun x hx hp => mem_union_left _ (hper x hx hp)
  have hu0Ch : u 0 ∈ Ch := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have hsdT : T \ Ch ⊆ T \ C := by
    intro x hx; rw [mem_sdiff] at hx ⊢; exact ⟨hx.1, fun h => hx.2 (mem_union_left _ h)⟩
  have haoffT : ∀ x ∈ T \ Ch, D.FwdBd x (aoff x) := fun x hx => haoff x (hsdT hx)
  have hujTC : ∀ j, u j ∈ T \ C := fun j => mem_sdiff.2 ⟨huT j, huC j⟩
  -- step 1: trees
  set Pt := ∏ x ∈ T \ Ch, aoff x with hPt
  have h0 : ∀ x ∈ T \ Ch, 0 ≤ aoff x := fun x hx => fwdBd_nonneg D hD ℓ₀ (haoffT x hx)
  have hPt0 : 0 ≤ Pt := prod_nonneg h0
  have htree : ∀ x, ((D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      Pt ^ 2 * ((D.pin (u 0) x).massOn ℓ₀ Ch) ^ 2 := by
    intro x
    rw [← mul_pow]
    exact pow_le_pow_left₀ (massOn_nonneg _ (pin_pos D hD _ x) ℓ₀ T)
      (pin_tree_le D hD ℓ₀ hT hChc hChT hperCh hu0Ch aoff haoffT x) 2
  -- step 2: the chain
  have hbwdC : ∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb := fun j y =>
    (hbwd j y).trans (by
      have := mul_le_mul_of_nonneg_left (dneg_le_one hL (mul_nonneg hγ.le (ht j))) hCb0
      linarith)
  have hchain := chain_aux hγ.le hL hCf0 hCb0 D hD ℓ₀ hC hR m aoff n u hu_inj huC hstep hlast
    (fun j => haoff _ (hujTC j)) (fun j => haoffr _ (hujTC j)) hbwdC
  -- step 3: the first child
  have hwC : w ∉ C := huC _
  have hπw : D.π w = R := hlast
  have hπwC : D.π w ∈ C := hπw ▸ hR
  set Φ := ∑ x, D.μ w x * ((D.pin w x).massOn ℓ₀ (insert w C)) ^ 2 with hΦ
  have hfirst : Φ ≤ Cf * Cb * (Csf * Cpc + Cq7) * Z *
      dneg L (γ * m w + γ * c₁ / 2 * (A + B)) := by
    by_cases hfar : c₁ * A / 2 ≤ t (Fin.last n)
    · -- Schur after (G4) applied to (G6)
      have hs := g5_step D hD ℓ₀ hC hwC hπwC (haoff w (hujTC _)) (hbwd (Fin.last n))
      rw [hπw] at hs
      have hFC0 : ∀ ℓ, 0 ≤ (D.pin R ℓ).massOn ℓ₀ C := fun ℓ =>
        massOn_nonneg _ (pin_pos D hD R ℓ) ℓ₀ C
      have hl2 := adl_l2_le (D.μ R) (fun ℓ => (D.pin R ℓ).massOn ℓ₀ C) (hD.1 R) hFC0 hSF
      rw [← massOn_eq_sum_pin D ℓ₀ hR] at hl2
      have hG6 : ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤
          Csf * dneg L (γ / 2 * B) * (Cpc * Z) :=
        hl2.trans (mul_le_mul_of_nonneg_left hL1 (mul_nonneg hCsf (dneg_pos _ _).le))
      have haw := haoffr w (hujTC _)
      have haw0 : 0 ≤ aoff w := fwdBd_nonneg D hD ℓ₀ (haoff w (hujTC _))
      have hG60 : 0 ≤ ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ C) ^ 2 :=
        sum_nonneg fun ℓ _ => mul_nonneg (hD.1 R ℓ) (sq_nonneg _)
      have hexp : dneg L (γ * m w) * dneg L (γ * t (Fin.last n)) * dneg L (γ / 2 * B) ≤
          dneg L (γ * m w + γ * c₁ / 2 * (A + B)) := by
        rw [← dneg_add, ← dneg_add]
        apply dneg_anti hL
        have h1 := mul_le_mul_of_nonneg_left hfar hγ.le
        have h2 := mul_le_mul_of_nonneg_left hc₁1 (mul_nonneg hγ.le hB0)
        nlinarith
      calc Φ ≤ aoff w * (Cb * dneg L (γ * t (Fin.last n))) *
            ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ C) ^ 2 := hs
        _ ≤ (Cf * dneg L (γ * m w)) * (Cb * dneg L (γ * t (Fin.last n))) *
            (Csf * dneg L (γ / 2 * B) * (Cpc * Z)) := by
            apply mul_le_mul _ hG6 hG60 (by have := dneg_pos L (γ * m w)
                                            have := dneg_pos L (γ * t (Fin.last n)); positivity)
            exact mul_le_mul_of_nonneg_right haw (by have := dneg_pos L (γ * t (Fin.last n))
                                                     positivity)
        _ = Cf * Cb * (Csf * Cpc) * Z *
            (dneg L (γ * m w) * dneg L (γ * t (Fin.last n)) * dneg L (γ / 2 * B)) := by ring
        _ ≤ Cf * Cb * (Csf * Cpc + Cq7) * Z * dneg L (γ * m w + γ * c₁ / 2 * (A + B)) := by
            apply mul_le_mul _ hexp (by positivity) (by positivity)
            have h4 : 0 ≤ Cf * Cb * Cq7 * Z := by positivity
            have e : Cf * Cb * (Csf * Cpc + Cq7) * Z = Cf * Cb * (Csf * Cpc) * Z + Cf * Cb * Cq7 * Z := by
              ring
            rw [e]; linarith
    · -- (G8) and (G7)
      push Not at hfar
      set tn := t (Fin.last n)
      have hν := dneg_pos L tn
      have hs := g5_near D hD ℓ₀ hC hR hwC hπw pref piv pivR hpiv Ã hÃ0 hrel hν hÃa hÃb
      have hinv : (dneg L tn)⁻¹ = Real.exp (tn * L) := by
        unfold dneg; rw [Real.exp_neg, inv_inv]
      rw [hinv] at hs
      have hexp : dneg L (γ * m w) * Real.exp (tn * L) * dneg L (c₁ * (A + B)) ≤
          dneg L (γ * m w + γ * c₁ / 2 * (A + B)) := by
        unfold dneg
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have hAB : 0 ≤ A + B := add_nonneg hA0 hB0
        have h0 := mul_le_mul_of_nonneg_left hγ1 (mul_nonneg hc₁.le hAB)
        have hcB : 0 ≤ c₁ * B := mul_nonneg hc₁.le hB0
        have h1 : tn ≤ c₁ * (A + B) - γ * c₁ / 2 * (A + B) := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 hL
        nlinarith
      have hf0 : 0 ≤ ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
          D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      calc Φ ≤ Cf * dneg L (γ * m w) * Cb * Real.exp (tn * L) *
            ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
              D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 := hs
        _ ≤ Cf * dneg L (γ * m w) * Cb * Real.exp (tn * L) *
            (Cq7 * dneg L (c₁ * (A + B)) * Z) := by
            apply mul_le_mul_of_nonneg_left hG7
            have := dneg_pos L (γ * m w); have := Real.exp_pos (tn * L); positivity
        _ = Cf * Cb * Cq7 * Z *
            (dneg L (γ * m w) * Real.exp (tn * L) * dneg L (c₁ * (A + B))) := by ring
        _ ≤ Cf * Cb * (Csf * Cpc + Cq7) * Z * dneg L (γ * m w + γ * c₁ / 2 * (A + B)) := by
            apply mul_le_mul _ hexp (by have := dneg_pos L (γ * m w); have := Real.exp_pos (tn * L)
                                        have := dneg_pos L (c₁ * (A + B)); positivity)
              (by positivity)
            have h4 : 0 ≤ Cf * Cb * (Csf * Cpc) * Z := by positivity
            have e : Cf * Cb * (Csf * Cpc + Cq7) * Z = Cf * Cb * Cq7 * Z + Cf * Cb * (Csf * Cpc) * Z := by
              ring
            rw [e]; linarith
  -- step 4: the tree product
  have hPtr := prod_aoff_le aoff m h0 (fun x hx => haoffr x (hsdT hx))
  set Mtr := ∑ x ∈ T \ Ch, m x with hMtr
  have hPt2 : Pt ^ 2 ≤ (Cf ^ (T \ Ch).card) ^ 2 * dneg L (2 * γ * Mtr) := by
    have h := pow_le_pow_left₀ hPt0 hPtr 2
    rw [mul_pow, sq (dneg L _), ← dneg_add, show γ * Mtr + γ * Mtr = 2 * γ * Mtr by ring] at h
    exact h
  -- step 5: assembly
  set Mch := ∑ j : Fin n, m (u j.castSucc) with hMch
  have hΦ0 : 0 ≤ Φ := sum_nonneg fun x _ => mul_nonneg (hD.1 w x) (sq_nonneg _)
  have hmain : ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      Pt ^ 2 * ((Cf * Cb) ^ n * dneg L (γ * Mch) * Φ) := by
    calc ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ T) ^ 2
        ≤ ∑ x, D.μ (u 0) x * (Pt ^ 2 * ((D.pin (u 0) x).massOn ℓ₀ Ch) ^ 2) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (htree x) (hD.1 _ x)
      _ = Pt ^ 2 * ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ Ch) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ ≤ Pt ^ 2 * ((Cf * Cb) ^ n * dneg L (γ * Mch) * Φ) :=
          mul_le_mul_of_nonneg_left hchain (sq_nonneg _)
  -- the length decomposition `Σ_T m = M_tr + Σ_chain m + m_w + A + B`
  have hUdisj : Disjoint C U := by
    rw [disjoint_left]; intro x hxC hxU
    obtain ⟨j, -, rfl⟩ := mem_image.1 hxU; exact huC j hxC
  have hsumU : ∑ x ∈ U, m x = Mch + m w := by
    rw [hU, sum_image (fun a _ b _ h => hu_inj h), Fin.sum_univ_castSucc]
  have hsumC : ∑ x ∈ C, m x = A + B := by rw [← add_sum_erase C m hR, hBdef]
  have hMtot : ∑ x ∈ T, m x = Mtr + (Mch + m w) + (A + B) := by
    rw [← sum_sdiff hChT, hCh, sum_union hUdisj, hsumU, hsumC]; ring
  -- the cardinalities
  have hcardU : U.card = n + 1 := by
    rw [hU, card_image_of_injective _ hu_inj, card_univ, Fintype.card_fin]
  have hcardCh : n + 1 ≤ Ch.card := by
    rw [← hcardU]; exact card_le_card subset_union_right
  have hcardT : (T \ Ch).card + Ch.card = T.card := card_sdiff_add_card_eq_card hChT
  have hMtr0 : 0 ≤ Mtr := sum_nonneg fun x _ => hm x
  have hMch0 : 0 ≤ Mch := sum_nonneg fun j _ => hm _
  have hconst : (Cf ^ (T \ Ch).card) ^ 2 * (Cf * Cb) ^ n * (Cf * Cb) ≤ (Cf ^ 2 * Cb) ^ T.card := by
    have e1 : (Cf ^ (T \ Ch).card) ^ 2 * (Cf * Cb) ^ n * (Cf * Cb) =
        Cf ^ (2 * (T \ Ch).card + (n + 1)) * Cb ^ (n + 1) := by ring
    have e2 : (Cf ^ 2 * Cb) ^ T.card = Cf ^ (2 * T.card) * Cb ^ T.card := by ring
    rw [e1, e2]
    exact mul_le_mul (pow_le_pow_right₀ hCf (by omega)) (pow_le_pow_right₀ hCb (by omega))
      (by positivity) (by positivity)
  have hexpo : dneg L (2 * γ * Mtr) * dneg L (γ * Mch) *
      dneg L (γ * m w + γ * c₁ / 2 * (A + B)) ≤ dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x) := by
    rw [← dneg_add, ← dneg_add]
    apply dneg_anti hL
    rw [hMtot]
    have hmw := hm w
    have hk : γ * c₁ / 2 ≤ γ := by
      have := mul_le_mul_of_nonneg_left (show c₁ / 2 ≤ 1 by linarith) hγ.le
      linarith
    have e1 := mul_le_mul_of_nonneg_right hk hMtr0
    have e2 := mul_le_mul_of_nonneg_right hk hMch0
    have e3 := mul_le_mul_of_nonneg_right hk hmw
    have e4 : 0 ≤ γ * Mtr := mul_nonneg hγ.le hMtr0
    linarith
  have hdn1 := dneg_pos L (2 * γ * Mtr)
  have hdn2 := dneg_pos L (γ * Mch)
  have hdn3 := dneg_pos L (γ * m w + γ * c₁ / 2 * (A + B))
  have hK0 : 0 ≤ (Csf * Cpc + Cq7) * Z := by positivity
  calc ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ T) ^ 2
      ≤ Pt ^ 2 * ((Cf * Cb) ^ n * dneg L (γ * Mch) * Φ) := hmain
    _ ≤ ((Cf ^ (T \ Ch).card) ^ 2 * dneg L (2 * γ * Mtr)) *
          ((Cf * Cb) ^ n * dneg L (γ * Mch) *
            (Cf * Cb * (Csf * Cpc + Cq7) * Z * dneg L (γ * m w + γ * c₁ / 2 * (A + B)))) := by
        apply mul_le_mul hPt2 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hfirst (by positivity)
    _ = ((Cf ^ (T \ Ch).card) ^ 2 * (Cf * Cb) ^ n * (Cf * Cb)) * ((Csf * Cpc + Cq7) * Z) *
          (dneg L (2 * γ * Mtr) * dneg L (γ * Mch) *
            dneg L (γ * m w + γ * c₁ / 2 * (A + B))) := by ring
    _ ≤ (Cf ^ 2 * Cb) ^ T.card * ((Csf * Cpc + Cq7) * Z) *
          dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hconst hK0) hexpo (by positivity)
          (by positivity)
    _ = (Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z *
          dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x) := by ring

end CritFPTAS.SCGeom.N
