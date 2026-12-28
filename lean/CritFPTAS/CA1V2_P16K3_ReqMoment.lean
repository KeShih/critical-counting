import CritFPTAS.CA1V2_P16K3_ReqKernel

/-!
# First and second moments for a selected emission

The allocation can depend on all available targets. Only the pointwise
upper bounds after allocation are needed here. Keep the same time kernel
for both moments, before summing over either source or target times.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x)
local notation "a₂" => (aZ2 hd ε)
local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))
local notation "r₀" => (D0.small hd ε / 128)
local notation "e₈" => (epsZ8 hd ε)
local notation "L₀" => (plan hd Q ε h)

variable {α : Type*}

/-- The full short-label moment with a separate exponential for the radius. -/
def moment (R : ℕ) (Λ : Finset α) (M g : α → ℕ) (v : α → ℝ) :=
  ∑ l ∈ Λ, Real.exp (c₈ * ((M l : ℝ) + g l) + a₂ / 2 * R) *
    (v l + (d : ℝ) ^ (M l) * v l ^ 2)

include h in
theorem shift_cap (n : ℕ) :
    dpow (d-1) ((1-e₈) * ((n-1 : ℕ) : ℝ)) ≤
      (d : ℝ) * dpow (d-1) ((1-e₈) * (n : ℝ)) := by
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have h0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd' : ((d-1+1 : ℕ) : ℝ) = d := by exact_mod_cast (show d-1+1=d by omega)
  unfold dpow
  rw [hd',Real.rpow_def_of_pos h0,Real.rpow_def_of_pos h0]
  conv_rhs => lhs; rw [← Real.exp_log h0]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ : (n : ℝ) ≤ ((n-1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ n-1+1 by omega)
  have h₂ : ((n-1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
  linarith only [mul_le_mul_of_nonneg_left h₁ hl.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos hl (epsZ8_pos hd ε h)).le]

include h in
theorem quad_bound {U v : ℝ} (hU : 0 ≤ U) {n R : ℕ} (hm : n ≤ 2 * R) (hv : 0 ≤ v)
    (hu : v ≤ U * dpow (d - 1) ((1 - e₈) * (n : ℝ))) :
    v + (d : ℝ) ^ n * v ^ 2 ≤ (1 + U) * Real.exp (a₂ / 4 * R) * v := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd' : ((d-1+1 : ℕ) : ℝ) = d := by exact_mod_cast (show d-1+1=d by omega)
  have he : (d : ℝ) ^ n * dpow (d - 1) ((1 - e₈) * (n : ℝ)) =
      Real.exp (e₈ * Real.log d * (n : ℝ)) := by
    unfold dpow
    rw [hd', ← Real.rpow_natCast (d : ℝ) n, ← Real.rpow_add hd0, Real.rpow_def_of_pos hd0]
    congr 1
    ring
  have hh : e₈ * Real.log d * (n : ℝ) ≤ a₂ / 4 * R := by
    have h₁ : (n : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hm
    have h₂ := mul_le_mul_of_nonneg_left h₁
      (mul_pos (epsZ8_pos hd ε h) (ConcreteCA1.L.log_pos_of_two_le hd)).le
    have h₃ := mul_le_mul_of_nonneg_right (two_epsZ8_log_le_etaZ8 hd ε) (Nat.cast_nonneg (α := ℝ) R)
    unfold etaZ8 at h₃
    linarith only [h₂,h₃]
  have hk : (d : ℝ) ^ n * v ≤ U * Real.exp (a₂ / 4 * R) := by
    refine (mul_le_mul_of_nonneg_left hu (pow_nonneg (Nat.cast_nonneg _) n)).trans ?_
    rw [mul_left_comm,he]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hU
  have h1 : 1 ≤ Real.exp (a₂ / 4 * R) := Real.one_le_exp
    (mul_nonneg (div_nonneg (aZ2_pos hd ε).le (by norm_num)) (Nat.cast_nonneg _))
  rw [show v + (d : ℝ) ^ n * v ^ 2 = (1 + (d : ℝ) ^ n * v) * v by ring,add_mul (1:ℝ) U,one_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add h1 hk) hv

include h in
theorem moment_le (R : ℕ) (Λ : Finset α) (M g : α → ℕ) (v : α → ℝ)
    {U : ℝ} (hU : 0 ≤ U)
    (hv : ∀ l ∈ Λ, 0 ≤ v l ∧ M l ≤ 2 * R ∧ v l ≤ U * dpow (d-1) ((1-e₈) * (M l : ℝ))) :
    moment hd ε R Λ M g v ≤
      (1+U) * Real.exp (3 * a₂ / 4 * R) * z8Sum c₈ Λ M g v := by
  unfold moment z8Sum
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨hn,hm,hu⟩ := hv l hl
  refine (mul_le_mul_of_nonneg_left (quad_bound hd ε h hU hm hn hu) (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_add,show 3 * a₂ / 4 * (R : ℝ) = a₂/2*R + a₂/4*R by ring,Real.exp_add]
  ring

theorem z8_transport (Λ : Finset α) (M g : α → ℕ) (v W : α → ℝ)
    {D : ℝ} (hv : ∀ l ∈ Λ, v l ≤ D * W l) :
    z8Sum c₈ Λ M g v ≤ D * z8Sum c₈ Λ M g W := by
  unfold z8Sum
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hv l hl) (Real.exp_pos _).le

local notation "G₀" => (raw hd Q ε h p x ht w hw η)
local notation "F₀" => (fixed hd Q ε h p x ht w hw η)

/-- The canonical linear weight extended to the entire menu of short labels. -/
def full (a : D8.Request x) (D : D8.Labels x) (ℓ : ShortLabel (d-1)) :=
  2 * ((d:ℝ) - 1) * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ

theorem full_z8 (a : D8.Request x) (D : D8.Labels x) (Λ : Finset (ShortLabel (d-1)))
    (hlen : ∀ u ∈ allPos (D8.T0D (D8.tree x a)), u.length ≤ a.inc.1.rho)
    (hlabs : ∀ ℓ ∈ Λ, (∀ z ∈ ℓ.routes, z ∈ allPos (D8.T0D (D8.tree x a))) ∧
      ℓ.gDist ≤ CgZ4 hd ε * (1 + a.inc.1.rho)) :
    z8Sum c₈ Λ ShortLabel.m0 ShortLabel.gDist (full hd Q ε h x a D) ≤
      C_z4Row hd ε h * Real.exp (etaZ8 hd ε * (a.inc.1.rho : ℝ)) * P8.mass L₀ x a D [] := by
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  let B := 2 * ((d:ℝ) - 1) * Cz4All hd ε h
  have hn : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hd2]))
    (Cz4All_nonneg hd ε h)
  calc
    _ = B * ∑ lab ∈ D, z8Sum c₈ Λ ShortLabel.m0 ShortLabel.gDist
          (edgeMass hd Q ε h x a lab) := by
      unfold z8Sum full
      rw [sum_comm (s := D), mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_sum,mul_left_comm B]
    _ ≤ B * ∑ lab ∈ D, CetaZ8 hd ε (CgZ4 hd ε) * Real.exp (etaZ8 hd ε * (a.inc.1.rho : ℝ)) *
          D8.massAt L₀ x a [] lab := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun lab _ => ?_) hn
      exact z8_edgeMass_le hd Q ε h x (CgZ4 hd ε) a lab hlen Λ hlabs
    _ = _ := by
      rw [← mul_sum,C_z4Row]
      simp only [B,mul_assoc]
      rfl

theorem original_z9 (a : D8.Request x) (D : D8.Labels x) (Λ : Finset α)
    (M g : α → ℕ) (v : α → ℝ) {U K : ℝ} (hU : 0 ≤ U)
    (hv : ∀ l ∈ Λ, 0 ≤ v l ∧ M l ≤ 2 * a.inc.1.rho ∧
      v l ≤ U * dpow (d-1) ((1-e₈) * (M l : ℝ)))
    (h₈ : z8Sum c₈ Λ M g v ≤
      K * Real.exp (etaZ8 hd ε * (a.inc.1.rho : ℝ)) * P8.mass L₀ x a D []) :
    moment hd ε a.inc.1.rho Λ M g v ≤ (1+U) * K *
      Real.exp (a₂ * a.inc.1.rho) * P8.mass L₀ x a D [] := by
  refine ((moment_le hd ε h a.inc.1.rho Λ M g v hU hv).trans
    (mul_le_mul_of_nonneg_left h₈ (by positivity))).trans_eq ?_
  rw [show a₂ * (a.inc.1.rho : ℝ) =
    3*a₂/4*(a.inc.1.rho : ℝ) + etaZ8 hd ε * (a.inc.1.rho : ℝ) by unfold etaZ8; ring,Real.exp_add]
  ring

variable (b : ℕ → ℝ) (e : P7.Entry d)
local notation "A₀" => (P7.ask x w hd e)

/-- The extra multiplier can carry a second copy of the charge. -/
theorem paid_z9 (hi : (D6.index x e.1 e.2).isSome)
    (hp : e.2.1.pos = posOf x (A₀).idx)
    (hcap : e.2.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) (A₀).idx)
    (hj : e.2.1.pos ≤ x.t) (t : ℕ) (ht' : t ≤ x.t) (D : D8.Labels x)
    (hD : ∀ lab ∈ D, lab.1 = SCB25.bareVtx x.P w t)
    (hne : (D8.roots L₀ x A₀).Nonempty)
    (Λ : Finset α) (M g : α → ℕ) (v W : α → ℝ) {U K τ : ℝ}
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hτ : 0 ≤ τ)
    (hv : ∀ l ∈ Λ, 0 ≤ v l ∧ M l ≤ 2 * e.2.1.rho ∧
      v l ≤ U * dpow (d-1) ((1-e₈) * (M l : ℝ)))
    (hw' : ∀ l ∈ Λ, v l ≤
      τ * Real.exp (-(charge hd Q ε h p x w η b ⟨e.2.1.pos,Nat.lt_succ_of_le hj⟩)) * W l)
    (h₈ : z8Sum c₈ Λ M g W ≤ K * Real.exp (etaZ8 hd ε * (e.2.1.rho : ℝ)) * P8.mass L₀ x A₀ D []) :
    moment hd ε e.2.1.rho Λ M g v ≤ (1+U) * K * τ * Real.exp (r₀ * (foreLen e.1 e.2 : ℝ)) * F₀ b e.2.1.pos t := by
  have hz := root_discount_fore hd Q ε h p x ht w hw η b e hi hp hcap hj t ht' D hD hne hK h₈
  have htr := z8_transport hd ε Λ M g v W hw'
  rw [mul_assoc τ] at htr
  refine (moment_le hd ε h e.2.1.rho Λ M g v hU hv).trans ?_
  refine (mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul_of_nonneg_left hz hτ))
    (by positivity)).trans_eq ?_
  rw [Real.exp_add (-(3 * a₂ / 4 * (e.2.1.rho : ℝ))),Real.exp_neg]
  field_simp

/-- Pick one emission time using the root mass itself. All short-label
menus of this request can then use that same time. -/
theorem choose_time (a : D8.Request x) (D : D8.Labels x) (T : Finset ℕ)
    (hne : D.Nonempty) (hc : T.card ≤ 2)
    (hcov : ∀ lab ∈ D, ∃ t ∈ T, lab.1 = SCB25.bareVtx x.P w t) :
    ∃ t ∈ T, ∃ D' : D8.Labels x, D' ⊆ D ∧
      (∀ lab ∈ D', lab.1 = SCB25.bareVtx x.P w t) ∧
      P8.mass L₀ x a D [] ≤ 2 * P8.mass L₀ x a D' [] := by
  let Ds (t : ℕ) := D.filter (fun lab => lab.1 = SCB25.bareVtx x.P w t)
  let f := D8.massAt L₀ x a []
  have hn (lab) : 0 ≤ f lab := by
    unfold f D8.massAt
    split
    · exact le_rfl
    · unfold z1W
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split_ifs <;> positivity)
  obtain ⟨l,hl⟩ := hne
  obtain ⟨k,hk,_⟩ := hcov l hl
  obtain ⟨t,ht,htm⟩ := exists_max_image T (fun j => ∑ lab ∈ Ds j, f lab) ⟨k,hk⟩
  refine ⟨t,ht,Ds t,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  have hs : D ⊆ T.biUnion Ds := by
    intro lab hl
    obtain ⟨k,hk,hv⟩ := hcov lab hl
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hl,hv⟩⟩
  calc
    ∑ lab ∈ D, f lab ≤ ∑ lab ∈ T.biUnion Ds, f lab :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hn _
    _ ≤ ∑ j ∈ T, ∑ lab ∈ Ds j, f lab :=
      SCArms.N.geo_cnt_sum_biUnion_le T Ds f hn
    _ ≤ ∑ _ ∈ T, ∑ lab ∈ Ds t, f lab := sum_le_sum htm
    _ ≤ 2 * ∑ lab ∈ Ds t, f lab := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sum_nonneg fun _ _ => hn _)

theorem emit_time (a : D8.Request x) (u : W2.CanonPart d x.t)
    (hne : (canonDeliveries x w u).Nonempty) (hc : (canonEmitPivots x u).card ≤ 2)
    (hp : ∀ q ∈ D4.rows u.core.recd, q.2.nm.isSome → q.1.pos ≤ x.t) :
    ∃ t ∈ canonEmitPivots x u, t ≤ x.t ∧ ∃ D' : D8.Labels x, D' ⊆ canonDeliveries x w u ∧
      (∀ lab ∈ D', lab.1 = SCB25.bareVtx x.P w t) ∧
      P8.mass L₀ x a (canonDeliveries x w u) [] ≤ 2 * P8.mass L₀ x a D' [] := by
  obtain ⟨t,ht,h'⟩ := choose_time hd Q ε h x w a _ _ hne hc
    (canonDeliveries_covered_of_pos_le x w u hp)
  exact ⟨t,ht,(mem_filter.mp ht).2,h'⟩

local notation "L₁" => (ShortLabel (d-1))
local notation "C₁" => (C_z4Row hd ε h)

/-- The linear estimate holds on arbitrary finite menus, even when
the radius and distance at different labels are used differently. -/
theorem paid_menu (hi : (D6.index x e.1 e.2).isSome)
    (hp : e.2.1.pos = posOf x (A₀).idx)
    (hcap : e.2.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) (A₀).idx)
    (hj : e.2.1.pos ≤ x.t) (t : ℕ) (ht' : t ≤ x.t) (D : D8.Labels x)
    (hD : ∀ lab ∈ D, lab.1 = SCB25.bareVtx x.P w t)
    (hne : (D8.roots L₀ x A₀).Nonempty)
    (hlen : ∀ u ∈ allPos (D8.T0D (D8.tree x A₀)), u.length ≤ e.2.1.rho)
    (Λ : Finset L₁) (hlabs : ∀ ℓ ∈ Λ, (∀ z ∈ ℓ.routes, z ∈ allPos (D8.T0D (D8.tree x A₀))) ∧
      ℓ.gDist ≤ CgZ4 hd ε * (1 + e.2.1.rho))
    (v : L₁ → ℝ) {U τ : ℝ} (hU : 0 ≤ U) (hτ : 0 ≤ τ)
    (hv : ∀ ℓ ∈ Λ, 0 ≤ v ℓ ∧ v ℓ ≤ U * dpow (d-1) ((1-e₈) * (ℓ.m0 : ℝ)))
    (hw' : ∀ ℓ ∈ Λ, v ℓ ≤ τ * Real.exp (-(charge hd Q ε h p x w η b ⟨e.2.1.pos,Nat.lt_succ_of_le hj⟩)) *
      full hd Q ε h x A₀ D ℓ) :
    moment hd ε e.2.1.rho Λ ShortLabel.m0 ShortLabel.gDist v ≤
      (1+U) * C₁ * τ * Real.exp (r₀ * (foreLen e.1 e.2 : ℝ)) * F₀ b e.2.1.pos t := by
  refine paid_z9 hd Q ε h p x ht w hw η b e hi hp hcap hj t ht' D hD hne
    Λ _ _ v _ hU (C_z4Row_nonneg hd ε h) hτ ?_ hw' (full_z8 hd Q ε h x A₀ D Λ hlen hlabs)
  exact fun l hl => ⟨(hv l hl).1,shortLabel_m0_le_two_mul hlen l (hlabs l hl).1,(hv l hl).2⟩

/-- For an emitting record, one of its pivots suffices simultaneously
for all menus and all clipped allocations. -/
theorem paid_full (hi : (D6.index x e.1 e.2).isSome)
    (hp : e.2.1.pos = posOf x (A₀).idx)
    (hcap : e.2.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) (A₀).idx)
    (hj : e.2.1.pos ≤ x.t)
    (hne : (D8.roots L₀ x A₀).Nonempty)
    (hlen : ∀ u ∈ allPos (D8.T0D (D8.tree x A₀)), u.length ≤ e.2.1.rho)
    (u : W2.CanonPart d x.t)
    (he : (canonDeliveries x w u).Nonempty) (hc : (canonEmitPivots x u).card ≤ 2)
    (hu : ∀ q ∈ D4.rows u.core.recd, q.2.nm.isSome → q.1.pos ≤ x.t) :
    ∃ t ∈ canonEmitPivots x u, t ≤ x.t ∧
      ∀ (Λ : Finset L₁), (∀ ℓ ∈ Λ, (∀ z ∈ ℓ.routes, z ∈ allPos (D8.T0D (D8.tree x A₀))) ∧
        ℓ.gDist ≤ CgZ4 hd ε * (1 + e.2.1.rho)) →
      ∀ (v : L₁ → ℝ) {U τ : ℝ}, 0 ≤ U → 0 ≤ τ →
      (∀ ℓ ∈ Λ, 0 ≤ v ℓ ∧ v ℓ ≤ U * dpow (d-1) ((1-e₈) * (ℓ.m0 : ℝ))) →
      (∀ ℓ ∈ Λ, v ℓ ≤ τ * Real.exp (-(charge hd Q ε h p x w η b ⟨e.2.1.pos,Nat.lt_succ_of_le hj⟩)) *
        full hd Q ε h x A₀ (canonDeliveries x w u) ℓ) →
      moment hd ε e.2.1.rho Λ ShortLabel.m0 ShortLabel.gDist v ≤
        (1+U) * (2*C₁) * τ * Real.exp (r₀ * (foreLen e.1 e.2 : ℝ)) * F₀ b e.2.1.pos t := by
  obtain ⟨t,ht₁,ht₂,D,_,hD,hm⟩ := emit_time hd Q ε h x w A₀ u he hc hu
  refine ⟨t,ht₁,ht₂,?_⟩
  intro Λ hlabs v U τ hU hτ hv hw'
  have hC := C_z4Row_nonneg hd ε h
  refine paid_z9 hd Q ε h p x ht w hw η b e hi hp hcap hj t ht₂ D hD hne
    Λ _ _ v _ hU (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC) hτ ?_ hw' ?_
  · exact fun l hl => ⟨(hv l hl).1,shortLabel_m0_le_two_mul hlen l (hlabs l hl).1,(hv l hl).2⟩
  · refine ((full_z8 hd Q ε h x A₀ _ Λ hlen hlabs).trans
      (mul_le_mul_of_nonneg_left hm (mul_nonneg hC (Real.exp_pos _).le))).trans_eq ?_
    change C₁ * Real.exp (etaZ8 hd ε * (e.2.1.rho : ℝ)) * (2 * P8.mass L₀ x A₀ D []) = _
    ring

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
