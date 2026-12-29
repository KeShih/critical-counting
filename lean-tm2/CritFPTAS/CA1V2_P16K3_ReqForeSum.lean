import CritFPTAS.CA1V2_P16K3_ReqForeRows

/-! Normalizing a fixed forecast mode at its issuing pivot. Slot,
term and radius vary across the menu. The pivot may be reindexed
injectively, as for an already specified signed displacement. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFore
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₁" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "s₀" => (D0.small hd ε)
local notation "r₀" => (ReqRead.rate hd ε h)
local notation "V₀" => (root hd Q ε h p x w η)
local notation "F₀" => (foreTermPrice hd ε h)
local notation "A₀" => (factor hd ε h)

def slotCap := zMenu hd ε h + foreMenu hd ε h * amplitude hd ε h 0
def total := 1 + (d : ℝ) * slotCap hd ε h
local notation "M₀" => (total hd ε h)

theorem slotCap_nn : 0 ≤ slotCap hd ε h := by
  have h₁ := zLevel_sum hd ε h ∅
  have h₂ := foreWeight_sum hd ε h ∅
  rw [sum_empty] at h₁ h₂
  exact add_nonneg h₁ (mul_nonneg h₂ (amplitude_nn ..))

theorem total_pos : 0 < M₀ :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) (slotCap_nn ..))

def μ (q : D4.Inc d) := F₀ q / M₀
local notation "μ₀" => (μ hd ε h)

theorem μ_nn (q : D4.Inc d) : 0 ≤ μ₀ q :=
  div_nonneg (foreTermPrice_nn ..) (total_pos hd ε h).le

theorem μ_apply (q : D4.Inc d) : μ₀ q * M₀ = F₀ q :=
  div_mul_cancel₀ _ (total_pos hd ε h).ne'


/-- A forecast code forgets the current word and auxiliary name.
The fixed role and pivot supply these data when the row is recovered. -/
abbrev Key (d : ℕ) := Fin d × (CTerm ⊕ ℕ)

def key (s : Fin d) (q : D4.Inc d) : Key d :=
  (s, if q.1.term = .z4 then .inr q.1.rho else .inl q.1.term)

def symbol (l : Key d) := Sum.elim id (fun _ => CTerm.z4) l.2
def radius (l : Key d) := Sum.elim (fun _ => 0) id l.2

def cost (l : Key d) : ℝ :=
  if l.2.isLeft then foreWeight hd ε h (symbol l) * amplitude hd ε h 0
  else zWeight hd ε h (radius l)

def keyMass (l : Key d) : ℝ := cost hd ε h l / M₀

theorem cost_nn (l : Key d) : 0 ≤ cost hd ε h l :=
  ite_nonneg (mul_nonneg (foreWeight_nn ..) (amplitude_nn ..)) (zWeight_nn ..)

theorem key_eq (s : Fin d) (q : D4.Inc d) :
    keyMass hd ε h (key s q) = μ₀ q := by
  by_cases hz : q.1.term = .z4
  · simp [keyMass,key,cost,μ,foreTermPrice,hz,radius]
  · simp [keyMass,key,cost,μ,foreTermPrice,hz,symbol]

theorem keyMass_nn (l : Key d) : 0 ≤ keyMass hd ε h l :=
  div_nonneg (cost_nn ..) (total_pos ..).le

theorem cost_slot (S : Finset (Key d)) (s : Fin d) :
    ∑ l ∈ S.filter (fun l => l.1 = s), cost hd ε h l ≤ slotCap hd ε h := by
  let B := S.filter (fun l => l.1 = s)
  let P := fun l : Key d => l.2.isLeft = true
  rw [← sum_filter_add_sum_filter_not B P,slotCap,add_comm (zMenu ..)]
  refine add_le_add ?_ ?_
  · have hi : Set.InjOn (symbol (d:=d)) (B.filter P : Set (Key d)) := by
      rintro ⟨i,t⟩ ha ⟨j,u⟩ hb he
      obtain ⟨ha,ht⟩ := mem_filter.mp ha
      obtain ⟨hb,hu⟩ := mem_filter.mp hb
      have hij := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      cases t <;> cases u <;> simp [P,symbol] at ht hu he
      exact Prod.ext hij (congrArg Sum.inl he)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (foreWeight_sum hd ε h ((B.filter P).image symbol)) (amplitude_nn ..))
    rw [sum_image hi,Finset.sum_mul]
    exact le_of_eq (sum_congr rfl fun l hl => if_pos (mem_filter.mp hl).2)
  · have hi : Set.InjOn (radius (d:=d)) (B.filter (fun l => ¬ P l) : Set (Key d)) := by
      rintro ⟨i,t⟩ ha ⟨j,u⟩ hb he
      obtain ⟨ha,ht⟩ := mem_filter.mp ha
      obtain ⟨hb,hu⟩ := mem_filter.mp hb
      have hij := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      cases t <;> cases u <;> simp [P,radius] at ht hu he
      exact Prod.ext hij (congrArg Sum.inr he)
    refine le_trans ?_ (zLevel_sum hd ε h ((B.filter (fun l => ¬P l)).image radius))
    rw [sum_image hi]
    exact le_of_eq (sum_congr rfl fun l hl => if_neg (mem_filter.mp hl).2)

theorem key_mass (S : Finset (Key d)) :
    ∑ l ∈ S, keyMass hd ε h l ≤ 1 := by
  simp only [keyMass,← Finset.sum_div]
  refine div_le_one_of_le₀ ?_ (total_pos ..).le
  rw [← sum_fiberwise S (fun l => l.1)]
  refine (sum_le_sum fun s _ => cost_slot hd ε h S s).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem key_inj_mass {ι : Type*} (S : Finset ι) (f : ι → Key d) (hf : Set.InjOn f S) :
    ∑ i ∈ S, keyMass hd ε h (f i) ≤ 1 := by
  have hh := key_mass hd ε h (S.image f)
  rwa [sum_image hf] at hh


section Actual
variable (H : Fin (x.t+1) → ℝ)
local notation "R₀" => (row hd Q ε h p x w η H)

theorem raise_le (q : RowD) :
    Real.exp (D0.tube hd ε h * (q.kappa:ℝ) + (s₀/65536) * (q.suppWin.card:ℝ)) ≤
    raise hd ε h q := by
  have hs := D0.small_pos hd h
  refine Real.exp_le_exp.mpr ?_
  linarith only [D0.tube_pos hd ε h,hs,
    mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) q.suppWin.card),
    mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) q.traj)]

theorem key_actual (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {u : CanonPart d x.t} (hu : u ∈ γ.image Prod.fst)
    {q : D4.Inc d} (hq : q ∈ D4.rows u.core.recd) (hf : q.1.ch = .fore)
    (i : Fin x.t) (hi : q.1.pos = i.val) (s : Fin d) :
    raise hd ε h q.1 * R₀ (u.core.recd,q) ≤
      A₀ u.core.recd.base.term.span * M₀ * keyMass hd ε h (key s q) * V₀ i.castSucc := by
  have he := self_actual hd Q ε h p x w η H hx ht hw hγ hu hq hf
  rw [ReqStop.issuer_eq x (e := (u.core.recd,q)) hi] at he
  rw [key_eq,mul_assoc (A₀ _) M₀,mul_comm M₀,μ_apply]
  exact he

theorem self_edge_actual (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {u : CanonPart d x.t} (hu : u ∈ γ.image Prod.fst)
    {q : D4.Inc d} (hq : q ∈ D4.rows u.core.recd) (hf : q.1.ch = .fore)
    (hU : unitFixedRow L₀ p x w hd η (u.core.recd,q) ≠ 0)
    (G : Finset (CanonPart d x.t)) (i : Fin x.t) (hi : q.1.pos = i.val) (s : Fin d) :
    let e := (u.core.recd,q)
    raise hd ε h q.1 * (offPrice hd Q ε h p x w η H e *
        if P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e
        then selfEdge hd Q ε h p x w G e u else 1) ≤
      A₀ u.core.recd.base.term.span * M₀ * keyMass hd ε h (key s q) * V₀ i.castSucc := by
  exact (mul_le_mul_of_nonneg_left
    (edge_row hd Q ε h p x w η H G u (u.core.recd,q) hU) (Real.exp_pos _).le).trans
    (key_actual hd Q ε h p x w η H hx ht hw hγ hu hq hf i hi s)

end Actual

def menu (L : Plan d) (x : Instc d) (w : Word d x.t)
    (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) :=
  (Joint.bucket (D4.atSlot L x w wd i name s)).filter (fun q => q.1.ch = .fore)

theorem menu_sum (L : Plan d) (wd i : ℕ) (name : Option (TieName d)) :
    ∑ s, ∑ q ∈ menu L x w wd i name s, F₀ q ≤ M₀ := by
  refine (sum_le_sum fun s _ => foreTermPrice_sum hd ε h L x w wd i name s).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem μ_mass (L : Plan d) (wd i : ℕ) (name : Option (TieName d)) :
    ∑ s, ∑ q ∈ menu L x w wd i name s, μ₀ q ≤ 1 := by
  simp only [μ,← Finset.sum_div]
  exact div_le_one_of_le₀ (menu_sum hd ε h x w L wd i name) (total_pos hd ε h).le

theorem μ_moment (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {ι : Type*} (S : Finset ι) (pivot : ι → Fin (x.t+1)) (v : ι → ℝ)
    (hm : ∀ j, ∑ l ∈ S.filter (fun l => pivot l = j), v l ≤ 1) :
    ∑ l ∈ S, v l * V₀ (pivot l)^2 ≤ r₀^2 * ReqRead.coef hd ε h * E₁ := by
  refine le_trans ?_ (root_sq hd Q ε h p x w η a ht hw)
  rw [← sum_fiberwise _ pivot]
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) (hm j))
  rw [Finset.sum_mul]
  exact le_of_eq (sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2])

theorem menu_le (k : ℕ) (i : Fin (x.t+1)) (wd : ℕ) (name : Option (TieName d))
    (f : Fin d → D4.Inc d → ℝ)
    (hf : ∀ s, ∀ q ∈ menu L₀ x w wd i.val name s, f s q ≤ A₀ k * F₀ q * V₀ i) :
    ∑ s, ∑ q ∈ menu L₀ x w wd i.val name s, f s q ≤ A₀ k * M₀ * V₀ i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (menu_sum hd ε h x w L₀ wd i.val name) (factor_pos hd ε h k).le) (root_nn ..))
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun s _ => sum_le_sum (hf s)

theorem menu_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {ι : Type*} (S : Finset ι) (pivot : ι → Fin (x.t+1))
    (hp : Set.InjOn pivot S) (k : ℕ) (f : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j ∧ f j ≤ A₀ k * M₀ * V₀ (pivot j)) :
    ∑ j ∈ S, f j ^ 2 ≤ (A₀ k * M₀)^2 * (r₀^2 * ReqRead.coef hd ε h * E₁) := by
  have hv : ∑ j ∈ S, (V₀ (pivot j))^2 ≤ r₀^2 * ReqRead.coef hd ε h * E₁ := by
    refine le_trans ?_ (root_sq hd Q ε h p x w η a ht hw)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image pivot))
      (fun i _ _ => sq_nonneg (V₀ i)))
    rw [sum_image hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun j hj => (pow_le_pow_left₀ (hf j hj).1 (hf j hj).2 2).trans_eq (mul_pow ..)

def base := (A₀ 0 * M₀)^2 * (r₀^2 * ReqRead.coef hd ε h)

theorem scaled_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {ι : Type*} (S : Finset ι) (pivot : ι → Fin (x.t+1))
    (hp : Set.InjOn pivot S) (k : ℕ) (f : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j ∧ f j ≤ A₀ k * M₀ * V₀ (pivot j)) :
    ∑ j ∈ S, (Real.exp (-(3*s₀*k)) * f j)^2 ≤
      Real.exp (-(3*s₀*k)) * base hd ε h * E₁ := by
  simp only [mul_pow,← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (menu_sq hd Q ε h p x w η a ht hw S pivot hp k f hf) (sq_nonneg _)).trans_eq ?_
  have ha : A₀ k = A₀ 0 * Real.exp (3*s₀/2*k) := by
    simp [factor]
  have hb : Real.exp (-(3*s₀*k))^2 * Real.exp (3*s₀/2*k)^2 = Real.exp (-(3*s₀*k)) := by
    rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [ha,base]
  calc
    _ = (Real.exp (-(3*s₀*k))^2 * Real.exp (3*s₀/2*k)^2) *
        ((A₀ 0 * M₀)^2 * (r₀^2 * ReqRead.coef hd ε h)) * E₁ := by ring
    _ = _ := by rw [hb]

def windows (y : ℝ) : ℝ := (1 + 2 / y) * (1 - Real.exp (-(2*y)))⁻¹

theorem windows_sum {y : ℝ} (hs : 0 < y) (T : Finset ℕ) :
    ∑ k ∈ T, (2*(k:ℝ)+1) * Real.exp (-(3*y*k)) ≤ windows y := by
  have hx : Real.exp (-(2*y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hs])
  have hg : ∑ k ∈ T, Real.exp (-(2*y)) ^ k ≤ (1 - Real.exp (-(2*y)))⁻¹ := by
    refine le_trans ?_ (geom_sum_le_inv (Real.exp_pos _).le hx (T.sup id + 1))
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk)))
      (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
  unfold windows
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have ht := Real.add_one_le_exp (y * (k:ℝ))
  have h₁ : 1 ≤ Real.exp (y * (k:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : 2*(k:ℝ) ≤ 2/y * Real.exp (y * (k:ℝ)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    linarith only [ht]
  refine (mul_le_mul_of_nonneg_right
    (show 2*(k:ℝ)+1 ≤ (1+2/y)*Real.exp (y*k) by linarith only [h₁,h₂])
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,← Real.exp_nat_mul]
  ring_nf

include h in
theorem root_modes_sum (T : Finset ℕ) :
    ∑ k ∈ T, (2*(k:ℝ)+1) * Real.exp (-(3*s₀/2*k)) ≤ windows (s₀/2) := by
  simpa only [← mul_div_assoc] using windows_sum (half_pos (D0.small_pos hd h)) T

include h in
theorem squared_modes_sum (T : Finset ℕ) :
    ∑ k ∈ T, (2*(k:ℝ)+1) * Real.exp (-(3*s₀*k)) ≤ windows s₀ :=
  windows_sum (D0.small_pos hd h) T


/-- When a secondary ordinary atom has no header its word share
contains only exp (-2 s span). This still leaves summable decay. -/
theorem factor_paid (k : ℕ) :
    Real.exp (-(2*s₀*k)) * A₀ k = Real.exp (-(s₀/2*k)) * A₀ 0 := by
  simp only [factor,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,← Real.exp_add]
  congr 1
  ring

theorem key_paid (H : Fin (x.t+1) → ℝ)
    (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {u : CanonPart d x.t} (hu : u ∈ γ.image Prod.fst)
    {q : D4.Inc d} (hq : q ∈ D4.rows u.core.recd) (hf : q.1.ch = .fore)
    (i : Fin x.t) (hi : q.1.pos = i.val) (s : Fin d) :
    let k := u.core.recd.base.term.span
    Real.exp (-(2*s₀*k)) * (raise hd ε h q.1 * row hd Q ε h p x w η H (u.core.recd,q)) ≤
      Real.exp (-(s₀/2*k)) * A₀ 0 * M₀ * keyMass hd ε h (key s q) * V₀ i.castSucc := by
  intro k
  refine (mul_le_mul_of_nonneg_left
    (key_actual hd Q ε h p x w η H hx ht hw hγ hu hq hf i hi s) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc,factor_paid]

theorem paid_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {ι : Type*} (S : Finset ι) (pivot : ι → Fin (x.t+1))
    (hp : Set.InjOn pivot S) (k : ℕ) (f : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j ∧ f j ≤ A₀ k * M₀ * V₀ (pivot j)) :
    ∑ j ∈ S, (Real.exp (-(2*s₀*k)) * f j)^2 ≤
      Real.exp (-(s₀*k)) * base hd ε h * E₁ := by
  simp only [mul_pow,← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (menu_sq hd Q ε h p x w η a ht hw S pivot hp k f hf) (sq_nonneg _)).trans_eq ?_
  have hb : Real.exp (-(s₀/2*k))^2 = Real.exp (-(s₀*k)) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (-(2*s₀*k)) * A₀ k)^2 * M₀^2 * (r₀^2 * ReqRead.coef hd ε h) * E₁ := by ring
    _ = _ := by rw [factor_paid,mul_pow,hb,base]; ring

include h in
theorem paid_modes_sum (T : Finset ℕ) :
    ∑ k ∈ T, (2*(k:ℝ)+1) * Real.exp (-(s₀/2*k)) ≤ windows (s₀/6) := by
  rw [show s₀/2 = 3*(s₀/6) by ring]
  exact windows_sum (div_pos (D0.small_pos hd h) (by norm_num)) T

end CritFPTAS.CA1V2J.P16.P16K3.ReqFore
end
