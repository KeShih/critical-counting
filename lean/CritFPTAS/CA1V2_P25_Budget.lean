import CritFPTAS.CA1V2_P25_Price

/-!
# CA-1 v2, P25. Budget in the selected plan

A quarter of the contour exponent is available separately to the
count of frame lists, the real spin table on a part, and each unit
of row charge. The inequalities here use D0.variation itself and
hold for every positive loss, including losses bigger than one.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.Budget
open AH ReadoutAsm CA2
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "δ" => D0.small hd ε

private def fees :=
  D0.envelope hd ε h + |D0.fibrePrice hd ε| + |D0.staticPrice hd ε| +
    |(D0.layout hd ε).BZ12| + |(D0.layout hd ε).CZ12| + |(D0.tube hd ε h)⁻¹| +
    |D0.bumpCost| + Real.exp |SC.Z12.z12Ceps (D0.small hd ε) (D0.layout hd ε).CZ12|

private def base :=
  1 + (D0.trial hd ε : ℝ) * (D0.copies d + 1 : ℝ) + |fees hd ε h|

private def footprint :=
  (4 * (L₀).site + 4) * Volume.cap d (L₀).block.Dc

local notation "A" => base hd ε h
local notation "M" => footprint hd Q ε h
local notation "N" => D0.contour hd ε

def allowance := A ^ (N / 4)

private theorem base_ge : 4 * ((d:ℝ) + 2) + 18 ≤ A := by
  have ht : 4 * (d + 2) + 18 ≤ D0.trial hd ε := by
    unfold D0.trial D0.roles
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  have hl : 4 * ((d:ℝ) + 2) + 18 ≤ (D0.trial hd ε:ℝ) := by exact_mod_cast ht
  unfold base
  refine hl.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) (by simp :
    (1:ℝ) ≤ D0.copies d + 1)).trans ?_)
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))

private theorem eighteen : 18 ≤ A :=
  (le_add_of_nonneg_left (by positivity)).trans (base_ge hd ε h)

private theorem base_one : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 18).trans (eighteen hd ε h)

theorem allowance_one : 1 ≤ allowance hd ε h := one_le_pow₀ (base_one hd ε h)

private theorem exp_le (n : ℕ) : Real.exp n ≤ A ^ n := by
  have he : Real.exp 1 ≤ 18 := by linarith [Real.exp_one_lt_d9]
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (he.trans (eighteen hd ε h)) _

include h in
private theorem small_max : δ ≤ 1 := by
  have hb : D0.early hd ε ≤ loss d ε := min_le_left _ _
  have hc : loss d ε ≤ 1/64 := (min_le_left _ _).trans (min_le_right _ _)
  exact (D0.small_le_early hd h).trans (hb.trans (hc.trans (by norm_num)))

private theorem price :
    ((Volume.cap d (L₀).block.Dc * (D0.roles d + 1) : ℕ) : ℝ) = D0.tagPrice d δ := by
  change ((Volume.cap d (D0.disp d δ) * (D0.roles d + 1) : ℕ) : ℝ) = D0.tagPrice d δ
  simp [D0.tagPrice, Volume.cap]

private theorem grid_max : (D6.Grid L₀ p x).ε0 ≤ 1 := by
  have hd' : 0 < d := by omega
  have ht : 1 ≤ D0.tagPrice d δ := by
    rw [← price hd Q ε h]
    exact_mod_cast (show 1 ≤ Volume.cap d (L₀).block.Dc * (D0.roles d + 1) by
      apply Nat.one_le_iff_ne_zero.mpr
      unfold Volume.cap
      positivity)
  exact (div_le_self (D0.small_pos hd h).le
    (by linarith : 1 ≤ 2 * D0.tagPrice d δ)).trans (small_max hd ε h)

private theorem a20_le : SCAn.A20.a20C (D6.Grid L₀ p x).ε0 ≤ A := by
  change SCAn.A20.a20C (D0.layout hd ε).ε0 ≤ _
  have hf : D0.envelope hd ε h ≤ fees hd ε h := by
    unfold fees
    apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    iterate 6 apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    exact le_rfl
  have he : SCAn.A20.a20C (D0.layout hd ε).ε0 ≤ D0.envelope hd ε h := by
    have := D0.reserve_pos hd h
    have ht : 0 ≤ D0.tieCount hd ε := by unfold D0.tieCount; positivity
    unfold D0.envelope
    apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  exact (he.trans (hf.trans (le_abs_self _))).trans (le_add_of_nonneg_left (by positivity))

private theorem cap_le : Volume.cap d (L₀).block.Dc ≤ (L₀).block.Caux := by
  have hc : (Volume.cap d (L₀).block.Dc : ℝ) ≤ D0.tagPrice d δ := by
    rw [← price hd Q ε h]
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hceil : Volume.cap d (L₀).block.Dc ≤ ⌈D0.tagPrice d δ⌉₊ :=
    Nat.cast_le (α := ℝ) |>.mp (hc.trans (Nat.le_ceil _))
  exact (hceil.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

private theorem plates : 2 * (N / 4) + (M + 4) ≤ N := by
  let b := (D0.lengthPrice hd ε + 1) * ((L₀).block.Caux + 1)
  have hu : (L₀).site ≤ (L₀).block.Caux := by
    change D0.sitePrice d δ ≤ D0.auxPrice d δ
    unfold D0.auxPrice
    omega
  have hu' : (L₀).site+1 ≤ D0.lengthPrice hd ε + 1 :=
    Nat.add_le_add_right (hu.trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))) _
  have hm : M ≤ 4*b := by
    unfold footprint
    rw [show 4*(L₀).site+4 = 4*((L₀).site+1) by omega,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu' ((cap_le hd Q ε h).trans (Nat.le_succ _)))
  have hb : 8 * (2*b+1) + 1 ≤ N := by
    unfold D0.contour
    dsimp only
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right 8 (Nat.succ_pos _))) _
  omega

private theorem room {k : ℕ} (hk : k ≤ N) : A^k ≤ D0.variation hd ε h :=
  (pow_le_pow_right₀ (base_one hd ε h) hk).trans (le_add_of_nonneg_left zero_le_one)

private theorem arrow_le : arrowBase L₀ ≤ A^(M+3) := by
  have he : 2 + ((4*(L₀).site+4:ℕ):ℝ) * Volume.cap d (L₀).block.Dc = ((M+2:ℕ):ℝ) := by
    unfold footprint
    push_cast
    ring
  unfold arrowBase
  rw [he,show M+3 = M+2+1 by omega,pow_succ]
  exact mul_le_mul (exp_le hd ε h _) ((le_add_of_nonneg_right (by norm_num)).trans
    (base_ge hd ε h)) (by positivity) (pow_nonneg (zero_le_one.trans (base_one hd ε h)) _)

theorem pays_arrows :
    allowance hd ε h * arrowBase L₀ ≤ D0.variation hd ε h / 18 := by
  have hb := (allowance_one hd ε h)
  have hA := zero_le_one.trans (base_one hd ε h)
  have hn := plates hd Q ε h
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (arrow_le hd Q ε h)
    (zero_le_one.trans hb)) (eighteen hd ε h) (by norm_num) (by positivity)) ?_
  rw [allowance,← pow_add,← pow_succ]
  exact room hd ε h (by omega)

private theorem cover_le : Volume.coverBase p x hd Q ε h ≤ A^(M+1) := by
  have ht : Real.exp ((D6.Grid L₀ p x).ε0 * (M:ℝ)) ≤ A^M := by
    refine le_trans ?_ (exp_le hd ε h M)
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (by positivity) (grid_max hd Q ε h p x))
  rw [pow_succ',Volume.coverBase]
  exact mul_le_mul (a20_le hd Q ε h p x) ht (Real.exp_pos _).le (zero_le_one.trans
    (base_one hd ε h))

theorem pays_parts :
    partBase hd Q ε h p x (allowance hd ε h) (((d:ℝ)+1)*allowance hd ε h) ≤
      D0.variation hd ε h := by
  have hb := zero_le_one.trans (allowance_one hd ε h)
  have hA := zero_le_one.trans (base_one hd ε h)
  have hn := plates hd Q ε h
  have hs : Real.exp δ ≤ A :=
    (Real.exp_le_exp.mpr (small_max hd ε h)).trans
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 18).trans (eighteen hd ε h))
  have hd' : (d:ℝ)+1 ≤ A := by linarith [base_ge hd ε h,Nat.cast_nonneg (α := ℝ) d]
  refine le_trans (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (cover_le hd Q ε h p x) hb) hs (Real.exp_pos _).le
    (by positivity)) (mul_le_mul_of_nonneg_right hd' hb) (by positivity) (by positivity)) ?_
  rw [allowance,← pow_add,← pow_succ,← pow_succ',← pow_add]
  exact room hd ε h (by omega)

local notation "W₀" => allowance hd ε h

/-- Count with the full list multiplicity, before assigning arrows. -/
def Histories : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ U q, 1 ≤ q → U.card ≤ q+1 →
    ((activeFrames L₀ p x w U q).length : ℝ) ≤ W₀ ^ q

/-- Real tables before the joint permutation average. -/
def Tables : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ c ∈ recorded L₀ p x w, ∀ I ∈ c, ∀ ρ l,
    D4.localLayer Q (L₀).block.g p.R (D3.draw w ρ) I.hist = some l →
      ∀ σ, UnitSpins σ → |D9.evaluate I.hist l σ| ≤ W₀^I.cost

def Rows : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ c ∈ recorded L₀ p x w, ∀ I ∈ c, ∀ η,
    RowBudget hd Q ε h p x w η I W₀

theorem local_bounds (hb : Histories hd Q ε h p x) (hr : Tables hd Q ε h p x)
    (hc : Rows hd Q ε h p x) :
    LocalBounds hd Q ε h p x W₀ W₀ W₀ := by
  have hw := allowance_one hd ε h
  have h₀ := zero_le_one.trans hw
  exact ⟨pays_arrows hd Q ε h,pays_parts hd Q ε h p x,⟨h₀,h₀,hw⟩,hb,hr,hc⟩

end CritFPTAS.CA1V2J.P25.Budget
end
