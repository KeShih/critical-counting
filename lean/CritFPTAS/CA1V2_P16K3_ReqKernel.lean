import CritFPTAS.CA1V2_P16K3_ReqPrices

/-!
# A common time kernel for Z4 reading edges

Each relative window has one possible slot per pivot. First use Z2 with
one emitting time and with the entire backbone. Summing the resulting
kernels with a geometric weight costs at most a small exponential of the
span of a window. Directional slots carry no span loss.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
  (η : D6.Sample (plan hd Q ε h) p x)

local notation "L₀" => (plan hd Q ε h)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "s₀" => (D0.small hd ε)
local notation "r₀" => (s₀ / 128)
local notation "N₀" => (range (x.t + 1))

def span : RelKey d → ℕ
  | .inl _ => 0
  | .inr k => k.1

def keys : Finset (RelKey d) :=
  (univ : Finset (Fin d)).disjSum
    (range (x.t + 2) ×ˢ (range (x.t + 3) ×ˢ (univ : Finset (Fin (D0.roles d)))))

theorem mem_keys (i : D6.Index d x.t) : relKey x i ∈ keys x := by
  rcases i with ⟨_,n,t,l⟩ | ⟨_,s⟩
  · exact inr_mem_disjSum.mpr (mem_product.mpr
      ⟨mem_range.mpr n.isLt, mem_product.mpr ⟨mem_range.mpr t.isLt, mem_univ l⟩⟩)
  · exact inl_mem_disjSum.mpr (mem_univ s)

def weight : RelKey d → ℝ
  | .inl _ => 1
  | .inr k => Real.exp (-(r₀ / 2 * (k.1 : ℝ))) * Real.exp (-(r₀ / 2 * (k.2.1 : ℝ)))

theorem weight_nn (k : RelKey d) : 0 ≤ weight hd ε k := by
  cases k <;> simp only [weight] <;> positivity

def factor : ℝ := (d : ℝ) + (D0.roles d : ℝ) * (1 / (1 - Real.exp (-(r₀ / 2)))) ^ 2

theorem factor_nn : 0 ≤ factor hd ε := by unfold factor; positivity

private theorem geometric {τ : ℝ} (hτ : 0 < τ) (P : Finset ℕ) :
    ∑ n ∈ P, Real.exp (-(τ * (n : ℝ))) ≤ 1 / (1 - Real.exp (-τ)) := by
  have hv0 := (Real.exp_pos (-τ)).le
  have hv1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hτ)
  rw [one_div]
  refine le_trans ?_ (((summable_geometric_of_lt_one hv0 hv1).sum_le_tsum P
    (fun _ _ => pow_nonneg hv0 _)).trans (tsum_geometric_of_lt_one hv0 hv1).le)
  refine le_of_eq (sum_congr rfl fun n _ => ?_)
  rw [← Real.exp_nat_mul, mul_neg, mul_comm]

include h in
theorem weight_sum : ∑ k ∈ keys x, weight hd ε k ≤ factor hd ε := by
  have hs : 0 < r₀ := div_pos (D0.small_pos hd h) (by norm_num)
  have hx := geometric (half_pos hs) (range (x.t+2))
  have hy := geometric (half_pos hs) (range (x.t+3))
  let f (n : ℕ) := Real.exp (-(r₀ / 2 * (n : ℝ)))
  calc
    ∑ k ∈ keys x, weight hd ε k =
        d + (D0.roles d : ℝ) * ((∑ n ∈ range (x.t+2), f n) * ∑ o ∈ range (x.t+3), f o) := by
      rw [keys, sum_disjSum]
      simp only [sum_product, weight, f, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
    _ ≤ factor hd ε := by
      rw [factor, sq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul hx hy (sum_nonneg fun _ _ => (Real.exp_pos _).le)
          ((sum_nonneg fun _ _ => (Real.exp_pos _).le).trans hx)) (Nat.cast_nonneg _))

include h in
theorem weight_span (i : D6.Index d x.t) {a : D6.Label d} (hp : D6.physical x w i = some a) :
    1 ≤ Real.exp (r₀ * (span (relKey x i) : ℝ)) * weight hd ε (relKey x i) := by
  rcases i with ⟨j,n,t,l⟩ | ⟨_,s⟩
  · simp only [D6.physical,D6.request] at hp
    split_ifs at hp with hle
    · have hne : (t.val : ℝ) ≤ n.val := by exact_mod_cast hle.2.1.le
      simp only [relKey,span,weight,← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hrs : 0 < r₀ := div_pos (D0.small_pos hd h) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left hne hrs.le]
  · simp [relKey,span,weight]

def cell (k : RelKey d) (i : ℕ) (O : Finset ℕ) : ℝ :=
  Real.exp (aZ2 hd ε * ((1 + slotCap hd Q ε h p x w η k i : ℕ) : ℝ)) *
    z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (slotTree hd Q ε h p x w η k i) O (fun _ => 2)
      (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
        (L₀).block.deltaZ1 i (slotRealize hd Q ε h p x ht w hw η k i)) []

local notation "P₀" => (cell hd Q ε h p x ht w hw η)

theorem cell_nn (k : RelKey d) (i : ℕ) (O : Finset ℕ) : 0 ≤ P₀ k i O := by
  unfold cell z1W
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity))

theorem cell_sum (k : RelKey d) (i : ℕ) (O : Finset ℕ) :
    ∑ j ∈ O, P₀ k i {j} = P₀ k i O := by
  unfold cell z1W
  simp only [sum_singleton, ← mul_sum]
  rw [sum_comm]

def raw (i j : ℕ) : ℝ := ∑ k ∈ keys x, weight hd ε k * P₀ k i {j}
local notation "G₀" => (raw hd Q ε h p x ht w hw η)

theorem raw_nn (i j : ℕ) : 0 ≤ G₀ i j :=
  sum_nonneg fun _ _ => mul_nonneg (weight_nn ..) (cell_nn ..)

/-- The simultaneous Z2 conclusion used to choose the reading prices. -/
def Fits (b : ℕ → ℝ) : Prop :=
  ∀ (Ostar : Finset ℕ) (_hOs : Ostar ⊆ range (x.t + 1))
    (T0 : ℕ → PTree (d - 1))
    (Rlab : ∀ i, SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w i) (T0 i))
    (rho : ℕ → ℕ),
    (∀ i ≤ x.t, SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w i) (Rlab i)) →
    (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t i) →
    (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i) →
    (∀ i ≤ x.t, ∀ q ∈ allPos (T0 i), q.length ≤ rho i) →
    let Wx : ℕ → ℝ := fun i =>
      z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
        (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
          (L₀).block.deltaZ1 i (Rlab i)) []
    (∀ i ≤ x.t, Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤ b i) ∧
    (∑ i ∈ range (x.t + 1),
      Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤
        C_Z2_D0 hd ε h * (Ostar.card : ℝ))

variable (b : ℕ → ℝ)
local notation "C₀" => (C_Z2_D0 hd ε h)

include ht hw in
theorem exists_fits (a : D7.Cover L₀ p x) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧
      (∑ i ∈ N₀, b i ^ 2 ≤ C₀ * scoreE hd Q ε h p x w η a) ∧ Fits hd Q ε h x w b := by
  obtain ⟨b,_,hn,_,hsq,_,_,hZ⟩ := bstarZ4_exists hd Q ε h p x ht w hw η a
  exact ⟨b,hn,hsq.trans (mul_le_mul_of_nonneg_left
    (zN5_le_scoreB26 hd Q ε h p x w hw η a) (C_Z2_D0_nonneg hd ε h)),hZ⟩

theorem cell_spec (hb : Fits hd Q ε h x w b) (k : RelKey d)
    (O : Finset ℕ) (hO : O ⊆ N₀) :
    (∀ i ≤ x.t, P₀ k i O ≤ b i) ∧ (∑ i ∈ N₀, P₀ k i O ≤ C₀ * (O.card : ℝ)) := by
  exact hb O hO (slotTree hd Q ε h p x w η k) (slotRealize hd Q ε h p x ht w hw η k)
    (slotCap hd Q ε h p x w η k)
    (fun j _ => slotRealize_inj hd Q ε h p x ht w hw η k j)
    (fun j _ => (slotCap_le_caps hd Q ε h p x w η k j).1)
    (fun j _ => (slotCap_le_caps hd Q ε h p x w η k j).2)
    (fun j _ => slotTree_len_le hd Q ε h p x w η k j)

theorem raw_row (hn : ∀ i, 0 ≤ b i) (hb : Fits hd Q ε h x w b) (i : ℕ) (hi : i ≤ x.t) :
    ∑ j ∈ N₀, G₀ i j ≤ factor hd ε * b i := by
  unfold raw
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_sum hd ε h x) (hn i))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum,cell_sum]
  exact mul_le_mul_of_nonneg_left
    ((cell_spec hd Q ε h p x ht w hw η b hb k N₀ Subset.rfl).1 i hi) (weight_nn ..)

theorem raw_col (hb : Fits hd Q ε h x w b) (j : ℕ) (hj : j ≤ x.t) :
    ∑ i ∈ N₀, G₀ i j ≤ factor hd ε * C₀ := by
  unfold raw
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_sum hd ε h x) (C_Z2_D0_nonneg hd ε h))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nn ..)
  have hO : ({j} : Finset ℕ) ⊆ N₀ := singleton_subset_iff.mpr (mem_range.mpr (by omega))
  simpa only [card_singleton,Nat.cast_one,mul_one] using
    (cell_spec hd Q ε h p x ht w hw η b hb k {j} hO).2

def fixed (i j : ℕ) : ℝ :=
  Real.exp (-(charge hd Q ε h p x w η b ⟨min i x.t,Nat.lt_succ_of_le (min_le_right ..)⟩)) *
    G₀ i j

local notation "F₀" => (fixed hd Q ε h p x ht w hw η b)

theorem fixed_nn (i j : ℕ) : 0 ≤ F₀ i j :=
  mul_nonneg (Real.exp_pos _).le (raw_nn ..)

theorem fixed_row (hn : ∀ i, 0 ≤ b i) (hb : Fits hd Q ε h x w b) (i : ℕ) (hi : i ≤ x.t) :
    ∑ j ∈ N₀, F₀ i j ≤ factor hd ε * (rate hd ε h)⁻¹ := by
  unfold fixed
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (raw_row hd Q ε h p x ht w hw η b hn hb i hi) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  have hk := discount_z hd Q ε h p x w η b ⟨min i x.t,Nat.lt_succ_of_le (min_le_right ..)⟩
  change _ * b (min i x.t) ≤ _ at hk
  rw [congrArg b (min_eq_left hi)] at hk
  exact mul_le_mul_of_nonneg_left hk (factor_nn ..)

theorem fixed_col (hb : Fits hd Q ε h x w b) (j : ℕ) (hj : j ≤ x.t) :
    ∑ i ∈ N₀, F₀ i j ≤ factor hd ε * C₀ := by
  refine le_trans (sum_le_sum fun i _ => ?_) (raw_col hd Q ε h p x ht w hw η b hb j hj)
  exact mul_le_of_le_one_left (raw_nn ..)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (charge_nn ..)))

/-- Price a physical request against one emitted backbone time.
The hypotheses do not require choosing an emitter at every source. -/
theorem root_le_small (a : D8.Request x) (hap : a.path = w)
    (hp : a.inc.1.pos = posOf x a.idx)
    (hcap : a.inc.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) a.idx)
    (hi : a.inc.1.pos ≤ x.t) (t : ℕ) (ht' : t ≤ x.t) (D : D8.Labels x)
    (hD : ∀ lab ∈ D, lab.1 = SCB25.bareVtx x.P w t)
    (hne : (D8.roots L₀ x a).Nonempty) :
    Real.exp (aZ2 hd ε * ((1 + a.inc.1.rho : ℕ) : ℝ)) * P8.mass L₀ x a D [] ≤
      Real.exp (r₀ * (span (relKey x a.idx) : ℝ)) * G₀ a.inc.1.pos t := by
  set j := posOf x a.idx
  set k := relKey x a.idx
  have hpos : a.inc.1.pos = j := hp
  have hj : j ≤ x.t := hpos ▸ hi
  let Ostar : Finset ℕ := {t}
  have hOs : Ostar ⊆ N₀ := singleton_subset_iff.mpr (mem_range.mpr (by omega))
  have hD' : ∀ lab ∈ D, ∃ o ∈ Ostar, lab.1 = SCB25.bareVtx x.P w o :=
    fun lab hl => ⟨t,mem_singleton_self _,hD lab hl⟩
  set T0 := slotTree hd Q ε h p x w η k
  set Rlab := slotRealize hd Q ε h p x ht w hw η k
  set rho := slotCap hd Q ε h p x w η k
  set Wx : ℕ → ℝ := fun j =>
    z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 j) Ostar (fun _ => 2)
      (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
        (L₀).block.deltaZ1 j (Rlab j)) []
  have hmatch := request_match_slotGood hd Q ε h p x w η a hap hcap
  rw [← show k = relKey x a.idx from rfl, ← show j = posOf x a.idx from rfl] at hmatch
  obtain ⟨hg,hch,hrho_eq,hT0_eq,hDu_eq⟩ := hmatch.resolve_right fun h0 => hne.ne_empty h0.2
  set s := hg.choose_spec.choose
  set u := hg.choose_spec.choose_spec.choose
  obtain ⟨_, hphys, hroot, hw1, hcap1⟩ := hg.choose_spec.choose_spec.choose_spec
  have hadj : x.P.GS.Adj (D6.vertex x w j) u :=
    (P15.chosen_adj x ht w hw (j, s) u hroot hj).1
  have hcap_pos : 1 ≤ rho j := by
    dsimp only [rho]; unfold slotCap; rw [dif_pos hg]; exact hcap1
  obtain ⟨hDu_s, _, _, _, hR_s⟩ :=
    P7.altAgy.slot_geom x w hd hg.choose hphys hroot hadj hw1 (n := rho j) hcap_pos
  have hDu_s' : (D8.slot x w hg.choose (rho j)).u = SCB25.bareVtx x.P w j := hDu_s
  have htree_eq_slot : D8.tree x a = D8.slot x w hg.choose (rho j) := by
    dsimp only [rho]; unfold D8.tree; rw [hap, ← hch, hrho_eq]
  have hR_req : CompT11.IsRealize x.P.GS (SCB25.bareVtx x.P w a.inc.1.pos)
      (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c) := by
    rw [hpos, htree_eq_slot, ← hDu_s']; exact hR_s
  have hDu_req : (D8.tree x a).u = SCB25.bareVtx x.P a.path a.inc.1.pos := by
    rw [hap, hpos]; exact hDu_eq
  have hR_req' : CompT11.IsRealize x.P.GS (SCB25.bareVtx x.P a.path a.inc.1.pos)
      (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c) := by
    rw [hap]; exact hR_req
  have hmass_z1W := mass_le_z1W hd Q ε h x a D hDu_req hR_req' Ostar hOs
    (by rw [hap]; exact hD') []
  have hmass_Wx : P8.mass L₀ x a D [] ≤ Wx j := by
    refine hmass_z1W.trans_eq ?_
    -- Both sides compute `z1W` on the identical tree `T0 j` and identical `Realize` `Rlab j`!
    have hcongr : ∀ {w₁ w₂ : Word d x.t} (hw_eq : w₁ = w₂)
        {j₁ j₂ : ℕ} (hj_eq : j₁ = j₂)
        {T₁ T₂ : PTree (d - 1)} (hT : T₁ = T₂)
        (R₁ : SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w₁ j₁) T₁)
        (R₂ : SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w₂ j₂) T₂),
        (∀ q, R₁.lab q = R₂.lab q) →
        z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T₁ Ostar (fun _ => 2)
          (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w₁) (D8.geodesic x)
            (L₀).block.deltaZ1 j₁ R₁) [] =
        z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T₂ Ostar (fun _ => 2)
          (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w₂) (D8.geodesic x)
            (L₀).block.deltaZ1 j₂ R₂) [] := by
      rintro w₁ _ rfl j₁ _ rfl T₁ _ rfl R₁ R₂ hlab
      have hR_eq : R₁ = R₂ := by cases R₁; cases R₂; congr; funext q; exact hlab q
      rw [hR_eq]
    refine hcongr hap hpos hT0_eq (CompT11.mkRealize hR_req') (Rlab j) fun q => ?_
    rw [slotRealize_lab_of_good hd Q ε h p x ht w hw η k j hg q]
    change CompT11.layLab (D8.tree x a).c q = CompT11.layLab (D8.slot x w hg.choose (rho j)).c q
    rw [htree_eq_slot]
  have hph : D6.physical x w a.idx = some (j,s) := by rw [← hch]; exact hphys
  rw [hpos]
  calc
    Real.exp (aZ2 hd ε * ((1 + a.inc.1.rho : ℕ) : ℝ)) * P8.mass L₀ x a D [] ≤
        P₀ k j {t} := by
      rw [hrho_eq]
      exact mul_le_mul_of_nonneg_left hmass_Wx (Real.exp_pos _).le
    _ ≤ (Real.exp (r₀ * (span k : ℝ)) * weight hd ε k) * P₀ k j {t} :=
      le_mul_of_one_le_left (cell_nn ..) (weight_span hd ε h x w a.idx hph)
    _ ≤ Real.exp (r₀ * (span k : ℝ)) * G₀ j t := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (single_le_sum
        (f := fun l => weight hd ε l * P₀ l j {t})
        (fun _ _ => mul_nonneg (weight_nn ..) (cell_nn ..)) (mem_keys x a.idx))
          (Real.exp_pos _).le

theorem root_le (a : D8.Request x) (hap : a.path = w)
    (hp : a.inc.1.pos = posOf x a.idx)
    (hcap : a.inc.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) a.idx)
    (hi : a.inc.1.pos ≤ x.t) (t : ℕ) (ht' : t ≤ x.t) (D : D8.Labels x)
    (hD : ∀ lab ∈ D, lab.1 = SCB25.bareVtx x.P w t)
    (hne : (D8.roots L₀ x a).Nonempty) :
    Real.exp (aZ2 hd ε * ((1 + a.inc.1.rho : ℕ) : ℝ)) * P8.mass L₀ x a D [] ≤
      Real.exp (s₀ * (span (relKey x a.idx) : ℝ)) * G₀ a.inc.1.pos t := by
  refine (root_le_small hd Q ε h p x ht w hw η a hap hp hcap hi t ht' D hD hne).trans ?_
  have hs : r₀ ≤ s₀ := div_le_self (D0.small_pos hd h).le (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))) (raw_nn ..)

/-- Transport an entire Z8 bound to the discounted time kernel, preserving
the three quarters of the Z2 exponent left after the Z8 loss. -/
theorem root_discount_small (a : D8.Request x) (hap : a.path = w)
    (hp : a.inc.1.pos = posOf x a.idx)
    (hcap : a.inc.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) a.idx)
    (hi : a.inc.1.pos ≤ x.t) (t : ℕ) (ht' : t ≤ x.t) (D : D8.Labels x)
    (hD : ∀ lab ∈ D, lab.1 = SCB25.bareVtx x.P w t)
    (hne : (D8.roots L₀ x a).Nonempty)
    {A y : ℝ} (hA : 0 ≤ A)
    (hy : y ≤ A * Real.exp (etaZ8 hd ε * (a.inc.1.rho : ℝ)) * P8.mass L₀ x a D []) :
    Real.exp (-(charge hd Q ε h p x w η b ⟨a.inc.1.pos,Nat.lt_succ_of_le hi⟩)) * y ≤
      A * Real.exp (-(3 * aZ2 hd ε / 4 * (a.inc.1.rho : ℝ)) +
        r₀ * (span (relKey x a.idx) : ℝ)) * F₀ a.inc.1.pos t := by
  let U := Real.exp (-(charge hd Q ε h p x w η b ⟨a.inc.1.pos,Nat.lt_succ_of_le hi⟩))
  let R := -(3 * aZ2 hd ε / 4 * (a.inc.1.rho : ℝ))
  let W := r₀ * (span (relKey x a.idx) : ℝ)
  let Z := aZ2 hd ε * ((1 + a.inc.1.rho : ℕ) : ℝ)
  have hU : 0 ≤ U := (Real.exp_pos _).le
  have hfix : F₀ a.inc.1.pos t = U * G₀ a.inc.1.pos t := by
    have heq : (⟨min a.inc.1.pos x.t,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (x.t+1)) =
        ⟨a.inc.1.pos,Nat.lt_succ_of_le hi⟩ := Fin.ext (min_eq_left hi)
    unfold fixed
    rw [heq]
  have hZ : Real.exp (etaZ8 hd ε * (a.inc.1.rho : ℝ)) =
      Real.exp (R - aZ2 hd ε) * Real.exp Z := by
    rw [← Real.exp_add]
    congr 1
    change aZ2 hd ε / 4 * (a.inc.1.rho : ℝ) = _
    unfold R Z
    push_cast
    ring
  calc
    U * y ≤ U * (A * Real.exp (etaZ8 hd ε * (a.inc.1.rho : ℝ)) * P8.mass L₀ x a D []) :=
      mul_le_mul_of_nonneg_left hy hU
    _ = A * Real.exp (R - aZ2 hd ε) * U * (Real.exp Z * P8.mass L₀ x a D []) := by
      rw [hZ]
      ring
    _ ≤ A * Real.exp (R - aZ2 hd ε) * U * (Real.exp W * G₀ a.inc.1.pos t) :=
      mul_le_mul_of_nonneg_left (root_le_small hd Q ε h p x ht w hw η a hap hp hcap hi t ht' D hD hne)
        (mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) hU)
    _ = A * Real.exp (R - aZ2 hd ε + W) * F₀ a.inc.1.pos t := by
      rw [Real.exp_add (R - aZ2 hd ε),hfix]
      ring
    _ ≤ A * Real.exp (R + W) * F₀ a.inc.1.pos t := by
      apply mul_le_mul_of_nonneg_right _ (fixed_nn ..)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (add_le_add (sub_le_self R (aZ2_pos hd ε).le) le_rfl)) hA

theorem root_discount (a : D8.Request x) (hap : a.path = w)
    (hp : a.inc.1.pos = posOf x a.idx)
    (hcap : a.inc.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) a.idx)
    (hi : a.inc.1.pos ≤ x.t) (t : ℕ) (ht' : t ≤ x.t) (D : D8.Labels x)
    (hD : ∀ lab ∈ D, lab.1 = SCB25.bareVtx x.P w t)
    (hne : (D8.roots L₀ x a).Nonempty)
    {A y : ℝ} (hA : 0 ≤ A)
    (hy : y ≤ A * Real.exp (etaZ8 hd ε * (a.inc.1.rho : ℝ)) * P8.mass L₀ x a D []) :
    Real.exp (-(charge hd Q ε h p x w η b ⟨a.inc.1.pos,Nat.lt_succ_of_le hi⟩)) * y ≤
      A * Real.exp (-(3 * aZ2 hd ε / 4 * (a.inc.1.rho : ℝ)) +
        s₀ * (span (relKey x a.idx) : ℝ)) * F₀ a.inc.1.pos t := by
  refine (root_discount_small hd Q ε h p x ht w hw η b a hap hp hcap hi t ht' D hD hne hA hy).trans ?_
  have hs : r₀ ≤ s₀ := div_le_self (D0.small_pos hd h).le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (fixed_nn ..)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)))) hA

theorem span_ask (e : P7.Entry d) (hi : (D6.index x e.1 e.2).isSome) :
    span (relKey x (P7.ask x w hd e).idx) = foreLen e.1 e.2 := by
  obtain ⟨i,hi'⟩ := Option.isSome_iff_exists.mp hi
  simp only [P7.ask,hi',Option.getD_some]
  let b : D8.Request x := ⟨w,e.1,e.2,i⟩
  by_cases hn : e.2.2.nm.isSome
  · obtain ⟨j,hj,_,hl,_⟩ := P7.ordinary_index x b hi' hn
    change i = .inl j at hj
    rw [foreLen,if_pos hn,hj]
    exact hl
  · obtain ⟨j,k,hj,_⟩ := P7.directional_index x b hi' (Option.not_isSome_iff_eq_none.mp hn)
    change i = .inr (j,k) at hj
    rw [foreLen,if_neg hn,hj]
    rfl

theorem root_discount_fore (e : P7.Entry d) (hi : (D6.index x e.1 e.2).isSome)
    (hp : e.2.1.pos = posOf x (P7.ask x w hd e).idx)
    (hcap : e.2.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status)
      (P7.ask x w hd e).idx)
    (hj : e.2.1.pos ≤ x.t) (t : ℕ) (ht' : t ≤ x.t) (D : D8.Labels x)
    (hD : ∀ lab ∈ D, lab.1 = SCB25.bareVtx x.P w t)
    (hne : (D8.roots L₀ x (P7.ask x w hd e)).Nonempty)
    {A y : ℝ} (hA : 0 ≤ A)
    (hy : y ≤ A * Real.exp (etaZ8 hd ε * (e.2.1.rho : ℝ)) * P8.mass L₀ x (P7.ask x w hd e) D []) :
    Real.exp (-(charge hd Q ε h p x w η b ⟨e.2.1.pos,Nat.lt_succ_of_le hj⟩)) * y ≤
      A * Real.exp (-(3 * aZ2 hd ε / 4 * (e.2.1.rho : ℝ)) +
        r₀ * (foreLen e.1 e.2 : ℝ)) * F₀ e.2.1.pos t := by
  rw [← span_ask hd x w e hi]
  exact root_discount_small hd Q ε h p x ht w hw η b (P7.ask x w hd e) rfl hp hcap hj t ht' D hD hne hA hy

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
