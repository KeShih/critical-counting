import CritFPTAS.SCGeomFinal

/-! Discrete near-edge propagation. We group the parent rows by their
actual pivots. Only the number of accessible pivots is charged. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.G5

open Finset CritFPTAS.SCGen CritFPTAS.SCGeom

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- A column bound plus a bound on the number of reachable parent pivots
suffice for propagation from a pivot square sum to a child square integral. -/
theorem propagate {α β I : Type*} [Fintype α] [Fintype β] [Fintype I] [DecidableEq I]
    (μ : α → ℝ) (ν F : β → ℝ) (A : α → β → ℝ) (piv : β → I)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hF : ∀ y, 0 ≤ F y)
    (hA : ∀ x y, 0 ≤ A x y) (h1 : ∀ x y, A x y ≤ 1)
    {K N : ℝ} (hK : ∀ y, ∑ x, μ x * A x y ≤ K) (hN : 0 ≤ N)
    (S : α → Finset I) (hS : ∀ x y, 0 < μ x → 0 < ν y → 0 < A x y → piv y ∈ S x)
    (hcard : ∀ x, ((S x).card : ℝ) ≤ N) :
    ∑ x, μ x * (∑ y, A x y * ν y * F y) ^ 2 ≤
      N * K * ∑ i, (∑ y ∈ univ.filter (fun y => piv y = i), ν y * F y) ^ 2 := by
  classical
  let Y := fun i => univ.filter (fun y => piv y = i)
  let f := fun i => ∑ y ∈ Y i, ν y * F y
  let g := fun x i => ∑ y ∈ Y i, A x y * ν y * F y
  have hf : ∀ i, 0 ≤ f i := fun i => sum_nonneg fun y _ => mul_nonneg (hν y) (hF y)
  have hg : ∀ x i, 0 ≤ g x i := fun x i =>
    sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hA x y) (hν y)) (hF y)
  have hgf (x i) : g x i ≤ f i := by
    refine sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hν y) (h1 x y)) (hF y)
  have hcol (i) : ∑ x, μ x * g x i ≤ K * f i := by
    unfold g f
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    calc
      ∑ x, μ x * (A x y * ν y * F y) = (∑ x, μ x * A x y) * (ν y * F y) := by
        rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
      _ ≤ K * (ν y * F y) := mul_le_mul_of_nonneg_right (hK y) (mul_nonneg (hν y) (hF y))
  have hrow (x) (hx : 0 < μ x) :
      ∑ y, A x y * ν y * F y = ∑ i ∈ S x, g x i := by
    rw [← sum_fiberwise univ piv (fun y => A x y * ν y * F y)]
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    refine sum_eq_zero fun y hy => ?_
    rcases (hν y).eq_or_lt with h | h
    · rw [← h,mul_zero,zero_mul]
    rcases (hA x y).eq_or_lt with ha | ha
    · rw [← ha,zero_mul,zero_mul]
    exact (hi ((mem_filter.mp hy).2 ▸ hS x y hx h ha)).elim
  have hpoint (x) :
      μ x * (∑ y, A x y * ν y * F y) ^ 2 ≤ N * ∑ i, f i * (μ x * g x i) := by
    rcases (hμ x).eq_or_lt with hx | hx
    · simp [← hx]
    rw [hrow x hx]
    have hsq : (∑ i ∈ S x, g x i) ^ 2 ≤ N * ∑ i, f i * g x i := by
      refine (sq_sum_le_card_mul_sum_sq (s := S x) (f := g x)).trans ?_
      refine mul_le_mul (hcard x) ?_ (sum_nonneg fun i _ => sq_nonneg _) hN
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ (S x))
        (f := fun i => (g x i) ^ 2) (fun i _ _ => sq_nonneg _)).trans ?_
      exact sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hgf x i) (hg x i)
    refine (mul_le_mul_of_nonneg_left hsq hx.le).trans_eq ?_
    rw [mul_left_comm (μ x), mul_sum _ _ (μ x)]
    exact congrArg (N * ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)
  calc
    ∑ x, μ x * (∑ y, A x y * ν y * F y) ^ 2 ≤ ∑ x, N * ∑ i, f i * (μ x * g x i) :=
      sum_le_sum fun x _ => hpoint x
    _ = N * ∑ i, f i * ∑ x, μ x * g x i := by
      rw [← mul_sum,sum_comm]
      exact congrArg (N * ·) (sum_congr rfl fun i _ => (mul_sum _ _ _).symm)
    _ ≤ N * ∑ i, f i * (K * f i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hcol i) (hf i)) hN
    _ = N * K * ∑ i, (f i) ^ 2 := by
      rw [mul_assoc N K, mul_sum _ _ K]
      exact congrArg (N * ·) (sum_congr rfl fun i _ => by ring)

/-- Conversion from a discrete ball count to the near-edge cardinality bound. -/
theorem card_dneg {I : Type*} {d : ℕ} (hd : 0 < d) {t : ℕ} {B : ℝ}
    {S : Finset I} (h : (S.card : ℝ) ≤ B * (d : ℝ) ^ t) :
    (S.card : ℝ) * dneg (Real.log d) (t : ℝ) ≤ B := by
  have hpow : (0 : ℝ) < (d : ℝ) ^ t := pow_pos (by exact_mod_cast hd) _
  rw [dneg_log_nat hd,inv_pow,← div_eq_mul_inv]
  exact (div_le_iff₀ hpow).mpr h

variable {ι Λ I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- Near propagation in a pinned diagram, with no prefix measure. -/
theorem g5_near [Fintype I] [DecidableEq I]
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {C : Finset ι} {w R : ι} (hC : D.Closed C)
    (hR : R ∈ C) (hw : w ∉ C) (hπw : D.π w = R) (pivR : Λ → I)
    {a b ν : ℝ} (hν : 0 < ν) (hb : 0 ≤ b) (ha : D.FwdBd w a)
    (hA1 : ∀ x y, D.A w x y ≤ 1) (S : Λ → Finset I)
    (hS : ∀ x y, 0 < D.μ w x → 0 < D.μ R y → 0 < D.A w x y → pivR y ∈ S x)
    (hcard : ∀ x, ((S x).card : ℝ) * ν ≤ b) :
    ∑ x, D.μ w x * ((D.pin w x).massOn ℓ₀ (insert w C)) ^ 2 ≤
      a * b * ν⁻¹ * ∑ i, (∑ y ∈ univ.filter (fun y => pivR y = i),
        D.μ R y * (D.pin R y).massOn ℓ₀ C) ^ 2 := by
  subst R
  have h : ∀ x, ((S x).card : ℝ) ≤ b * ν⁻¹ := fun x => by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hν).mpr (hcard x)
  simp only [SCGeom.pin_chain_step D ℓ₀ hC hw hR]
  rw [show a * b * ν⁻¹ = b * ν⁻¹ * a by ring]
  exact propagate (D.μ w) (D.μ (D.π w)) (fun y => (D.pin (D.π w) y).massOn ℓ₀ C)
    (D.A w) pivR (hD.1 w) (hD.1 _) (fun y => massOn_nonneg _ (pin_pos D hD _ y) _ _)
    (hD.2 w) hA1 ha (mul_nonneg hb (inv_nonneg.mpr hν.le)) S hS h

/-- Discrete chain version of SCGeom.N.g5_chain. The tree and far branch
follow that proof. For the near branch we use the actual kernel column
bound and count the distinct reachable pivots. -/
theorem g5_chain [Fintype I] [DecidableEq I]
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
    (hA1 : ∀ x y, D.A (u (Fin.last n)) x y ≤ 1)
    (S : Λ → Finset I)
    (hS : ∀ x y, 0 < D.μ (u (Fin.last n)) x → 0 < D.μ R y →
      0 < D.A (u (Fin.last n)) x y → pivR y ∈ S x)
    (hcard : ∀ x, ((S x).card : ℝ) * dneg L (t (Fin.last n)) ≤ Cb) :
    ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      (Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z * dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x) := by
  classical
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
  have hChc : D.Closed Ch := SCGeom.N.chain_closed D hC hR u hstep hlast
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
  have hchain := SCGeom.N.chain_aux hγ.le hL hCf0 hCb0 D hD ℓ₀ hC hR m aoff n u hu_inj huC hstep hlast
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
    · -- Reachable pivots and the cycle bound (G7)
      push Not at hfar
      set tn := t (Fin.last n)
      have hν := dneg_pos L tn
      have haw : D.FwdBd w (Cf * dneg L (γ * m w)) :=
        fun y => (haoff w (hujTC _) y).trans (haoffr w (hujTC _))
      have hs := G5.g5_near D hD ℓ₀ hC hR hwC hπw pivR hν hCb0 haw hA1 S hS hcard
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

/-- The corresponding estimate after integration at the terminal pivot. -/
theorem g5_second_chain [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {γ c₁ L Cf Cb Cpc Csf Cq7 Cpiv : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2) (hL : 0 ≤ L)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf) (hCq7 : 0 ≤ Cq7)
    (hCpiv : 0 ≤ Cpiv)
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z)
    (n : ℕ) (u : Fin (n + 1) → ι) (hu_inj : Function.Injective u) (huT : ∀ j, u j ∈ T)
    (huC : ∀ j, u j ∉ C) (hstep : ∀ j : Fin n, D.π (u j.castSucc) = u j.succ)
    (hlast : D.π (u (Fin.last n)) = R)
    (t : Fin (n + 1) → ℝ) (ht : ∀ j, 0 ≤ t j)
    (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * dneg L (γ * m x))
    (hbwd : ∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb * dneg L (γ * t j))
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * dneg L (γ / 2 * B))
    (pivR : Λ → I)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * dneg L (c₁ * (m R + B)) * Z)
    (hA1 : ∀ x y, D.A (u (Fin.last n)) x y ≤ 1)
    (S : Λ → Finset I)
    (hS : ∀ x y, 0 < D.μ (u (Fin.last n)) x → 0 < D.μ R y →
      0 < D.A (u (Fin.last n)) x y → pivR y ∈ S x)
    (hcard : ∀ x, ((S x).card : ℝ) * dneg L (t (Fin.last n)) ≤ Cb)
    (pivv : Λ → J) (hpivv : ∀ i, ∑ x ∈ univ.filter (fun x => pivv x = i), D.μ (u 0) x ≤ Cpiv) :
    ∑ i, (∑ x ∈ univ.filter (fun x => pivv x = i),
        D.μ (u 0) x * (D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      Cpiv * ((Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z *
        dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x)) := by
  have h1 := g5_pivot (D.μ (u 0)) (fun x => (D.pin (u 0) x).massOn ℓ₀ T) (hD.1 (u 0)) pivv
    hCpiv hpivv
  have h2 := G5.g5_chain hγ hγ1 hc₁ hc₁γ hL hCf hCb hCpc hCsf hCq7 D hD ℓ₀ hT hC hCT hper hR m hm
    B Z hBdef hZ n u hu_inj huT huC hstep hlast t ht aoff haoff haoffr hbwd hL1 hSF pivR hG7 hA1
    S hS hcard
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hCpiv)

end CritFPTAS.CA1V2J.P16.P16K3.G5
end
