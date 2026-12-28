import CritFPTAS.CA1V2_P16K3_ReqOne

/-! Z9 for all fixed partner records. Each issuing time needs one
reference slot and an arbitrary menu of short labels. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x) (b : ℕ → ℝ)
local notation "a₂" => (aZ2 hd ε)
local notation "r₀" => (D0.small hd ε / 128)
local notation "L₀" => (plan hd Q ε h)
local notation "C₁" => (C_z4Row hd ε h)
local notation "C₂" => (factor hd ε * C_Z2_D0 hd ε h)
local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))
local notation "e₈" => (epsZ8 hd ε)
local notation "F₀" => (raw hd Q ε h p x ht w hw η)
local notation "N₀" => (range (x.t+1))
local notation "L₁" => (ShortLabel (d-1))
local notation "U₁" => (W2.CanonPart d x.t)
local notation "a₀" => (P7.ask x w hd)

def base : ℝ := ((d : ℝ) - 1) * Cz4All hd ε h

theorem base_nn : 0 ≤ base hd ε h := by
  have hd₂ : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (by linarith only [hd₂]) (Cz4All_nonneg hd ε h)

def total : ℝ := ((1 + base hd ε h) * C₁) * (2 * C₂)

theorem total_nn : 0 ≤ total hd ε h := by
  have hu := base_nn hd ε h
  have hr := C_z4Row_nonneg hd ε h
  have hf := factor_nn hd ε
  have hc := C_Z2_D0_nonneg hd ε h
  unfold total
  positivity

def emission (u : U₁) : Prop :=
  (canonEmitPivots x u).card ≤ 2 ∧
  ∀ q ∈ D4.rows u.core.recd, q.2.nm.isSome → q.1.pos ≤ x.t

theorem emission_of_mem {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    (hr : 1 ≤ p.R) {I : Part d x.t} (hI : I ∈ c) :
    emission x (W2.canonPart L₀ p I) := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact ⟨emit_card hd Q ε h p x w hc hI,fun _ hq _ =>
    (P7.placement_info L₀ p x w hr hg hc hI hq).2.1⟩

def issued (e : P7.Entry d) : Prop :=
  (D6.index x e.1 e.2).isSome ∧ e.2.1.pos = posOf x (a₀ e).idx ∧
  e.2.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) (a₀ e).idx ∧
  e.2.1.pos ≤ x.t

theorem issued_of_mem {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    (hr : 1 ≤ p.R) {e : P7.Entry d}
    (hactive : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e)
    (hmem : e ∈ P7.ordered x c) :
    issued hd Q ε h p x w η e := by
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hactive.1
  refine ⟨hactive.1,?_,hactive.2.2.1,?_⟩
  · simp only [P7.ask,hi,Option.getD_some]
    exact (valid_index hd Q ε h p x w c hr hc hmem hi).2
  · have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
    obtain ⟨I,hI,hI'⟩ := List.mem_flatMap.mp hmem
    obtain ⟨q,hq,hq'⟩ := List.mem_map.mp hI'
    rw [← hq']
    exact (P7.placement_info L₀ p x w hr hg hc hI hq).2.1

def inside (a : D8.Request x) (ℓ : L₁) : Prop :=
  (∀ z ∈ ℓ.routes, z ∈ allPos (D8.T0D (D8.tree x a))) ∧
  ℓ.gDist ≤ CgZ4 hd ε * (1 + a.inc.1.rho)

def menuPrice (G : Finset U₁) (a : D8.Request x) (ℓ : L₁) : ℝ :=
  min (∑ u ∈ G, full hd Q ε h x a (canonDeliveries x w u) ℓ)
    (base hd ε h * dpow (d-1) ((1-e₈) * (ℓ.m0 : ℝ)))

theorem menuPrice_nn (G : Finset U₁) (a : D8.Request x) (ℓ : L₁) :
    0 ≤ menuPrice hd Q ε h x w G a ℓ := by
  have hh := base_nn hd ε h
  refine le_min (sum_nonneg fun u _ => ?_) (mul_nonneg hh (dpow_nonneg _ _))
  have h₂ : 0 ≤ 2 * ((d:ℝ) - 1) * Cz4All hd ε h := by
    rw [mul_assoc]; exact mul_nonneg (by norm_num) hh
  exact mul_nonneg h₂ (sum_nonneg fun _ _ => edgeMass_nonneg ..)

theorem menuPrice_eq (G : Finset U₁) (a a' : D8.Request x)
    (hw' : a.path = a'.path) (hi : a.idx = a'.idx)
    (hp : a.inc.1.pos = a'.inc.1.pos) (hr : a.inc.1.rho = a'.inc.1.rho)
    (hn : a.inc.2.nm = none) (hn' : a'.inc.2.nm = none) (ℓ : L₁) :
    menuPrice hd Q ε h x w G a ℓ = menuPrice hd Q ε h x w G a' ℓ := by
  simp only [menuPrice,full,edgeMass,D8.massAt,D8.roots,D8.witness,D8.tree,D8.exempt,
    hn,hn',hi,hp,hr,hw',Option.isSome_none,Bool.false_eq_true,if_false]

def tilt (e : P7.Entry d) : ℝ := r₀ * (foreLen e.1 e.2 : ℝ)

theorem tilt_zero (e : P7.Entry d) (hn : e.2.2.nm = none) : tilt hd ε e = 0 := by
  simp [tilt,foreLen,hn]

def fieldAt (i : ℕ) (u : U₁) := ∑ t ∈ canonEmitPivots x u, F₀ i t

local notation "H₀" => (fieldAt hd Q ε h p x ht w hw η)

theorem field_nn (i : ℕ) (u : U₁) : 0 ≤ H₀ i u :=
  sum_nonneg fun _ _ => raw_nn ..

theorem field_col (hb : Fits hd Q ε h x w b) (u : U₁) (hu : emission x u) :
    ∑ i ∈ N₀, H₀ i u ≤ 2 * C₂ := by
  unfold fieldAt
  rw [sum_comm]
  refine (sum_le_sum (fun t h₀ => raw_col hd Q ε h p x ht w hw η b hb t
    (mem_filter.mp h₀).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu.1)
    (mul_nonneg (factor_nn ..) (C_Z2_D0_nonneg ..))

variable (e : P7.Entry d)
local notation "A₀" => (P7.ask x w hd e)
local notation "D₀" => (canonDeliveries x w)

theorem roots_at (he : issued hd Q ε h p x w η e) (hne : (D8.roots L₀ x A₀).Nonempty)
    (u : U₁) (hu : emission x u) :
    Real.exp (a₂ * e.2.1.rho) * P8.mass L₀ x A₀ (D₀ u) [] ≤
      Real.exp (tilt hd ε e) * H₀ e.2.1.pos u := by
  let T := canonEmitPivots x u
  let D := D₀ u
  let Ds (t : ℕ) := D.filter (fun lab => lab.1 = SCB25.bareVtx x.P w t)
  let f := D8.massAt L₀ x A₀ []
  have hn (lab) : 0 ≤ f lab := by
    unfold f D8.massAt
    split
    · exact le_rfl
    · unfold z1W
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split_ifs <;> positivity)
  have hs : D ⊆ T.biUnion Ds := by
    intro lab hl
    obtain ⟨k,hk,hv⟩ := canonDeliveries_covered_of_pos_le x w u hu.2 lab hl
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hl,hv⟩⟩
  have hl : P8.mass L₀ x A₀ D [] ≤ ∑ t ∈ T, P8.mass L₀ x A₀ (Ds t) [] :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hn _)).trans
      (SCArms.N.geo_cnt_sum_biUnion_le T Ds f hn)
  refine (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans ?_
  unfold fieldAt
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun t ht' => ?_
  obtain ⟨hi,hp,hcap,hj⟩ := he
  have hr := root_le_small hd Q ε h p x ht w hw η A₀ rfl hp hcap hj t
    (mem_filter.mp ht').2 (Ds t) (fun _ h => (mem_filter.mp h).2) hne
  rw [span_ask hd x w e hi] at hr
  refine le_trans ?_ hr
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (aZ2_pos hd ε).le)) (sum_nonneg fun _ _ => hn _)
  exact_mod_cast Nat.le_add_left e.2.1.rho 1

theorem z8_field (he : issued hd Q ε h p x w η e)
    (u : U₁) (hu : emission x u) (Λ : Finset L₁)
    (hΛ : ∀ ℓ ∈ Λ, inside hd ε x A₀ ℓ) :
    Real.exp (3 * a₂ / 4 * e.2.1.rho) *
      z8Sum c₈ Λ ShortLabel.m0 ShortLabel.gDist (full hd Q ε h x A₀ (D₀ u)) ≤
      C₁ * (Real.exp (tilt hd ε e) * H₀ e.2.1.pos u) := by
  have hC := C_z4Row_nonneg hd ε h
  by_cases hne : (D8.roots L₀ x A₀).Nonempty
  · have hr := roots_at hd Q ε h p x ht w hw η e he hne u hu
    have hz := full_z8 hd Q ε h x A₀ (D₀ u) Λ
      (allPos_slot_length_le hd x w (A₀).idx e.2.1.rho) hΛ
    refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr hC))
    change _ * (C₁ * Real.exp (etaZ8 hd ε * (e.2.1.rho : ℝ)) * _) = _
    rw [show a₂ * (e.2.1.rho : ℝ) =
      3*a₂/4*(e.2.1.rho : ℝ) + etaZ8 hd ε * (e.2.1.rho : ℝ) by unfold etaZ8; ring,Real.exp_add]
    ring
  · have hz : ∀ ℓ : L₁, full hd Q ε h x A₀ (D₀ u) ℓ = 0 := by
      intro ℓ
      simp [full,edgeMass,not_nonempty_iff_eq_empty.mp hne]
    simp only [z8Sum,hz,mul_zero,sum_const_zero]
    exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (field_nn ..))

local notation "V₁" => (menuPrice hd Q ε h x w)
local notation "B₀" => ((1 + base hd ε h) * C₁)

theorem global_row (he : issued hd Q ε h p x w η e)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (Λ : Finset L₁) (hΛ : ∀ ℓ ∈ Λ, inside hd ε x A₀ ℓ) (v : L₁ → ℝ)
    (hv : ∀ ℓ ∈ Λ, 0 ≤ v ℓ ∧ v ℓ ≤ V₁ G A₀ ℓ) :
    Real.exp (-(tilt hd ε e)) * moment hd ε e.2.1.rho Λ ShortLabel.m0 ShortLabel.gDist v ≤
      B₀ * ∑ u ∈ G, H₀ e.2.1.pos u := by
  let n := ShortLabel.m0 (n := d-1)
  let g := ShortLabel.gDist (n := d-1)
  let z := fun u : U₁ => z8Sum c₈ Λ n g (full hd Q ε h x A₀ (D₀ u))
  have hs : z8Sum c₈ Λ n g v ≤ ∑ u ∈ G, z u := by
    unfold z z8Sum
    rw [sum_comm (s := G)]
    refine sum_le_sum fun ℓ hl => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((hv ℓ hl).2.trans (min_le_left ..)) (Real.exp_pos _).le
  have hm := moment_le hd ε h e.2.1.rho Λ n g v (base_nn hd ε h)
    (fun l hl => ⟨(hv l hl).1,shortLabel_m0_le_two_mul
      (allPos_slot_length_le hd x w (A₀).idx e.2.1.rho) l (hΛ l hl).1,
      (hv l hl).2.trans (min_le_right ..)⟩)
  have hu : 0 ≤ 1 + base hd ε h := add_nonneg zero_le_one (base_nn hd ε h)
  refine (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hs
    (mul_nonneg hu (Real.exp_pos _).le))) (Real.exp_pos _).le).trans ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun u hu' => ?_
  rw [mul_assoc (1 + base hd ε h)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (z8_field hd Q ε h p x ht w hw η e he u (hG u hu') Λ hΛ) hu) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc (1 + base hd ε h),mul_left_comm,← mul_assoc (Real.exp _),←Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul]

variable {ι : Type*}

/-- Control finite multisets of issuing times by their maximal multiplicity. -/
theorem field_many (hb : Fits hd Q ε h x w b) (u : U₁) (hu : emission x u)
    (S : Finset ι) (j : ι → ℕ) (k : ℕ) (hj : ∀ i ∈ S, j i ≤ x.t)
    (hk : ∀ t ≤ x.t, (S.filter fun i => j i = t).card ≤ k) :
    ∑ i ∈ S, H₀ (j i) u ≤ k * (2 * C₂) := by
  have hmaps : ∀ i ∈ S, j i ∈ N₀ := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hj i hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (field_col hd Q ε h p x ht w hw η b hb u hu)
    (Nat.cast_nonneg k))
  rw [← sum_fiberwise_of_maps_to hmaps,mul_sum]
  refine sum_le_sum fun t ht' => ?_
  have hm : ((S.filter fun i => j i = t).card : ℝ) ≤ k := by
    exact_mod_cast hk t (Nat.le_of_lt_succ (mem_range.mp ht'))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (field_nn ..))
  rw [← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

def bounded (S : Finset ι) (E : ι → P7.Entry d) (k : ℕ) : Prop :=
  ∀ t ≤ x.t, (S.filter fun i => (E i).2.1.pos = t).card ≤ k

theorem bounded_one (S : Finset ι) (E : ι → P7.Entry d)
    (hj : Set.InjOn (fun i => (E i).2.1.pos) (S : Set ι)) :
    bounded x S E 1 := by
  intro t _
  refine card_le_one.mpr fun i hi j hj' => ?_
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj',hh⟩ := mem_filter.mp hj'
  exact hj hi hj' (hi'.trans hh.symm)

include ht hw in
/-- Global Z9. Only the time multiplicity of the issuing slots enters
the bound. Target records may overlap at the same emitted time. -/
theorem global_z9 (hb : Fits hd Q ε h x w b)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (S : Finset ι) (E : ι → P7.Entry d) (Λ : ι → Finset L₁) (v : ι → L₁ → ℝ)
    (k : ℕ) (hk : bounded x S E k) (he : ∀ i ∈ S, issued hd Q ε h p x w η (E i))
    (hΛ : ∀ i ∈ S, ∀ ℓ ∈ Λ i, inside hd ε x (a₀ (E i)) ℓ)
    (hv : ∀ i ∈ S, ∀ ℓ ∈ Λ i, 0 ≤ v i ℓ ∧ v i ℓ ≤ V₁ G (a₀ (E i)) ℓ) :
    ∑ i ∈ S, Real.exp (-(tilt hd ε (E i))) *
      moment hd ε (E i).2.1.rho (Λ i) ShortLabel.m0 ShortLabel.gDist (v i) ≤
      total hd ε h * k * G.card := by
  have hnn : 0 ≤ B₀ :=
    mul_nonneg (add_nonneg zero_le_one (base_nn hd ε h)) (C_z4Row_nonneg hd ε h)
  refine (sum_le_sum fun i hi => global_row hd Q ε h p x ht w hw η (E i)
    (he i hi) G hG (Λ i) (hΛ i hi) (v i) (hv i hi)).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => field_many hd Q ε h p x ht w hw η b hb
    u (hG u hu) S (fun i => (E i).2.1.pos) k (fun i hi => (he i hi).2.2.2) hk) hnn).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,total]
  ring

theorem menu_cauchy {α : Type*} (S : Finset ι) (Λ : ι → Finset α)
    (F v g : ι → α → ℝ) (hg : ∀ i ℓ, 0 < g i ℓ) :
    (∑ i ∈ S, ∑ ℓ ∈ Λ i, F i ℓ * v i ℓ)^2 ≤
      (∑ i ∈ S, ∑ ℓ ∈ Λ i, g i ℓ * (v i ℓ)^2) *
      (∑ i ∈ S, ∑ ℓ ∈ Λ i, (g i ℓ)⁻¹ * (F i ℓ)^2) := by
  have hu := sum_mul_sq_le_sq_mul_sq (S.sigma Λ)
    (fun z => Real.sqrt (g z.1 z.2) * v z.1 z.2)
    (fun z => (Real.sqrt (g z.1 z.2))⁻¹ * F z.1 z.2)
  simp only [sum_sigma,mul_pow,inv_pow,Real.sq_sqrt (hg _ _).le] at hu
  refine le_trans (le_of_eq (congrArg (· ^ 2) ?_)) hu
  refine sum_congr rfl fun i _ => sum_congr rfl fun ℓ _ => ?_
  have hn := (Real.sqrt_pos_of_pos (hg i ℓ)).ne'
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hn,one_mul,mul_comm]

def gain (ℓ : L₁) : ℝ := Real.exp (-(tilt hd ε e)) *
  (Real.exp (c₈ * ((ℓ.m0 : ℝ) + ℓ.gDist) + a₂ / 2 * e.2.1.rho) * (d:ℝ)^ℓ.m0)

theorem gain_pos (ℓ : L₁) : 0 < gain hd ε e ℓ := by
  have h₀ : 0 < d := lt_of_lt_of_le (by decide) hd
  unfold gain
  positivity

theorem inv_gain (ℓ : L₁) : (gain hd ε e ℓ)⁻¹ =
    Real.exp (tilt hd ε e - c₈ * ((ℓ.m0 : ℝ) + ℓ.gDist) - a₂ / 2 * e.2.1.rho) *
      ((d:ℝ)^ℓ.m0)⁻¹ := by
  unfold gain
  rw [← mul_assoc,← Real.exp_add,mul_inv,←Real.exp_neg]
  congr 2
  ring

theorem row_sq (Λ : Finset L₁) (v : L₁ → ℝ) (hv : ∀ ℓ ∈ Λ, 0 ≤ v ℓ) :
    ∑ ℓ ∈ Λ, gain hd ε e ℓ * (v ℓ)^2 ≤ Real.exp (-(tilt hd ε e)) *
      moment hd ε e.2.1.rho Λ ShortLabel.m0 ShortLabel.gDist v := by
  unfold moment
  rw [mul_sum]
  refine sum_le_sum fun ℓ hℓ => ?_
  unfold gain
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (hv ℓ hℓ)) (Real.exp_pos _).le) (Real.exp_pos _).le

include ht hw in
/-- Decouple the geometric price of the common targets from the
unintegrated local activities at the issuing slots. -/
theorem global_sq (hb : Fits hd Q ε h x w b)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (S : Finset ι) (E : ι → P7.Entry d) (Λ : ι → Finset L₁) (v : ι → L₁ → ℝ)
    (k : ℕ) (hk : bounded x S E k) (he : ∀ i ∈ S, issued hd Q ε h p x w η (E i))
    (hΛ : ∀ i ∈ S, ∀ ℓ ∈ Λ i, inside hd ε x (a₀ (E i)) ℓ)
    (hv : ∀ i ∈ S, ∀ ℓ ∈ Λ i, 0 ≤ v i ℓ ∧ v i ℓ ≤ V₁ G (a₀ (E i)) ℓ)
    (F : ι → L₁ → ℝ) :
    (∑ i ∈ S, ∑ ℓ ∈ Λ i, F i ℓ * v i ℓ)^2 ≤ total hd ε h * k * G.card *
      (∑ i ∈ S, ∑ ℓ ∈ Λ i, (gain hd ε (E i) ℓ)⁻¹ * (F i ℓ)^2) := by
  refine (menu_cauchy S Λ F v (fun i => gain hd ε (E i)) (fun i => gain_pos hd ε (E i))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => sum_nonneg fun ℓ _ =>
    mul_nonneg (inv_nonneg.mpr (gain_pos hd ε (E i) ℓ).le) (sq_nonneg _))
  exact (sum_le_sum fun i hi => row_sq hd ε (E i) (Λ i) (v i) (fun ℓ hl => (hv i hi ℓ hl).1)).trans
    (global_z9 hd Q ε h p x ht w hw η b hb G hG S E Λ v k hk he hΛ hv)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
