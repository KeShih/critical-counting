import CritFPTAS.CA1V2_P16K3_LinkFibre
import CritFPTAS.CA1V2_P16K3_LinkSpread
import CritFPTAS.CA1V2_P16K3_LinkTotal
import CritFPTAS.CA1V2_P16K3_LinkSites
import CritFPTAS.CA1V2_P16K3_LinkPad
import CritFPTAS.CA1V2_P16K3_LinkRaw

/-! Single-stretch estimate, at fixed route, terminal symbol and profile.
The reference record used for computing prices can be any member of the fibre. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open altAgy altAgy.W2 altAgyR2 LinkSum
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 4096
variable {d m : ℕ}

def byTime (x : Instc d) (M : Fin (x.t+1) → ℝ) : Site' x → ℝ :=
  Sum.elim M (fun _ => 0)

theorem charge_by_time (x : Instc d) (M : Fin (x.t+1) → ℝ) :
    (∑ i, charge (byTime x M i)) ≤ ∑ i, M i ^ 2 := by
  refine (charge_sum (byTime x M)).trans_eq ?_
  rw [Fintype.sum_sum_type]
  simp [byTime]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "t₀" => (D0.tube hd ε h)
local notation "X₀" => (P21.Path.Index d x.t × Part d x.t)

def adjusted (u : U3) (zv : ℂ) (M : Fin (x.t+1) → ℝ) (e : X₀) : ℝ :=
  Real.exp (-(s₀ * e.2.recd.base.Gst)) *
    (Real.exp (-(∑ i ∈ footprint' L₀ x [e.2], charge (byTime x M i))) *
      ‖rawExactNoMul hd Q ε h p x w η a u zv e.2‖)

theorem fixed_route (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (L₀).K.ν)
    (M : Fin (x.t+1) → ℝ) (hM : ∀ i, 0 < M i)
    (j : Fin x.t) (s : Fin d) (tb : CTerm)
    {B₀ B₁ Y A : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (hA : A = spread x s₀ M j ∨ A = 1)
    {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G)
    (idx : P21.Path.Index d x.t) (S : Finset X₀)
    (hS : ∀ y ∈ S, FreeIso L₀ p x y.1 y.2 ∧ [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] ∧
      isOptPart L₀ p x y.2 ∧ NoShort y.2 ∧ P12.FitsProfile y.2 z ∧
      y.1 = idx ∧ y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      (tags y.2).getLast? = some tb ∧
      ∃ q ∈ D4.rows y.2.recd, ∃ g r, q.1.term = .u4E g r)
    (hkg : ∀ y ∈ S, y.2.recd.base.kDeg = k ∧ y.2.recd.base.lCont = l ∧
      y.2.recd.base.Gst = G)
    (hprice : ∀ y ∈ S, (∀ i, D5.stopGap y.2.recd.base (issue z j i).val = z.2.2.2.1 i) →
      ∀ i, linkPrice hd Q ε h p x w η y.2.recd z j i .static ≤ B₀ * Y ^ (z.2.2.2.1 i) ∧
      (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η y.2.recd z j i c) ≤
        M (issue z j i).castSucc * (B₁ * Y ^ (z.2.2.2.1 i))) :
    let T := Real.exp (t₀ * (foreTermKappa tb : ℝ)) *
      |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
        { D4.vacant j.val s .fore with term := tb }|
    ∑ y ∈ S, adjusted hd Q ε h p x w η a u zv M y ≤
      routePrice hd Q ε h (B₀+B₁) Y (T*A) k l G z := by
  classical
  intro T
  have hT : 0 ≤ T := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hA0 : 0 < A := hA.elim
    (fun he => he.symm ▸ spread_pos x s₀ M (D0.small_pos hd h).le hM j)
    (fun he => he.symm ▸ zero_lt_one)
  let g := (L₀).block.g
  let padB := G + (D0.span d s₀ + 2 * g + 4) * k + l + (g + 1)
  let P := t₀ ^ k * P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
    Real.exp ((s₀ / 2) * (padB : ℝ) + t₀ * ((2 * k + l + padB : ℕ) : ℝ))
  have hP : 0 ≤ P := by
    have hsc : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
      unfold P12.altCodex.scale
      have := (thetaW_pos hd).le
      have := zero_le_one.trans (stagePrice_one d)
      positivity
    exact mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hsc) (Real.exp_pos _).le
  suffices (∑ y ∈ S, adjusted hd Q ε h p x w η a u zv M y) ≤
      P * (∏ i : Fin z.1, (B₀ + B₁) * Y ^ (z.2.2.2.1 i)) * (T * A) by
    refine this.trans_eq ?_
    unfold routePrice P
    dsimp only [g, padB]
    ring
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, sum_empty]
    exact mul_nonneg (mul_nonneg hP (prod_nonneg (fun i _ =>
      mul_nonneg (add_nonneg hB₀ hB₁) (pow_nonneg hY _)))) (mul_nonneg hT hA0.le)
  have hg := two_le_plan_g hd Q ε h
  obtain ⟨hinj, hmem⟩ := issue_sites' hd L₀ p x hr hg w z j S (fun y hy => by
    obtain ⟨hf,hd',ho,hn,hfit,_,htm,_⟩ := hS y hy
    exact ⟨hf,hd',ho,hn,hfit,htm⟩) hne
  obtain ⟨hi, hm, hb⟩ := code_spec hd L₀ p x hr hg w z j idx s tb S hS
  obtain ⟨e, he⟩ := hne
  obtain ⟨hf, hd', ho, hn, hfit, _, htm, _⟩ := hS e he
  obtain ⟨_,_,_,hpw,_,front,qb,hrw⟩ :=
    part_structure hd L₀ p x hr hg w hf.1 hf.2.1 hd' ho hn
  have hgap (i : Fin z.1) : D5.stopGap e.2.recd.base (issue z j i).val = z.2.2.2.1 i :=
    (hrw.issue_spec hfit hpw htm e.1 i).2.2.2.1
  let W := linkPrice hd Q ε h p x w η e.2.recd z j
  let N (y : X₀) := ‖rawExactNoMul hd Q ε h p x w η a u zv y.2‖
  refine le_trans ?_ (discount_fibre S (code z) .static (extra x w z j) W z.2.2.2.1 N
    (B₀ := B₀) (r := s₀ * G) hA0 hP hT hB₁ hY
    (fun i => (Sum.inl (issue z j i).castSucc : Site' x)) hinj (byTime x M)
    (fun y => footprint' L₀ x [y.2]) hmem ?_ ?_ ?_
    (fun i => (hprice e he hgap i).1) (fun i => (hprice e he hgap i).2)
    hi hm hb ?_)
  · refine le_of_eq (sum_congr rfl fun y hy => ?_)
    unfold adjusted
    rw [(hkg y hy).2.2]
  · intro i
    rcases hA with rfl | rfl
    · exact Or.inl (spread_ge x s₀ M (D0.small_pos hd h).le (fun k => (hM k).le)
        j (issue z j i) (issue_bound hz j i).1 (issue_bound hz j i).2)
    · right
      rw [mul_one]
      exact Real.one_le_exp (mul_nonneg (D0.small_pos hd h).le (Nat.cast_nonneg _))
  · exact fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · intro i
    simp [extra]
  · intro y hy
    obtain ⟨hf',hd'',ho',hn',hfit',_,htm',hts',htb',_⟩ := hS y hy
    have hw := raw_le hd Q ε h p x hr ht w η a hu hzv hf'.1 hf'.2.1 hd'' ho' hn' hfit'
      htm' hts' htb' e.2.recd hgap
    dsimp only at hw
    obtain ⟨hk,hl,hG⟩ := hkg y hy
    rw [hk,hl,hG] at hw
    refine hw.trans_eq ?_
    unfold T P
    rw [mul_assoc _ (Real.exp (t₀ * (foreTermKappa tb : ℝ))) _]

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end

/-! Sum all degree, continuation and gap slices at a fixed terminal. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open altAgy altAgy.W2 altAgyR2 LinkSum
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 4096
variable {d m : ℕ}

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "t₀" => (D0.tube hd ε h)
local notation "X₀" => (P21.Path.Index d x.t × Part d x.t)


theorem fixed_terminal (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (L₀).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (L₀).K.ν)
    (M : Fin (x.t+1) → ℝ) (hM : ∀ i, 0 < M i)
    (j : Fin x.t) (s : Fin d) (tb : CTerm)
    {B₀ B₁ Y A : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hY : 0 ≤ Y)
    (hA : A = spread x s₀ M j ∨ A = 1)
    {R δ : ℝ} (hR : Y * Real.exp s₀ ≤ R) (hgap : gapPrice hd ε R < 1)
    (hTube : t₀ * degreePrice hd ε h (B₀+B₁) ≤ 1/2) (hδ : δ ≤ s₀)
    (S : Finset X₀)
    (hS : ∀ y ∈ S, y.1 ∈ P21.Path.indices L₀ p x ∅ ∧
      [y.2] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ y.1) ∧
      [y.2] ∈ D4.decorate L₀ p x w [y.2.hist] ∧
      isOptPart L₀ p x y.2 ∧ NoShort y.2 ∧
      (∃ q ∈ D4.rows y.2.recd, ∃ g r, q.1.term = .u4E g r) ∧
      y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      (tags y.2).getLast? = some tb)
    (hprice : ∀ y ∈ S, ∀ z : P12.Profile d, P12.FitsProfile y.2 z →
      (∀ i, D5.stopGap y.2.recd.base (issue z j i).val = z.2.2.2.1 i) →
      ∀ i, linkPrice hd Q ε h p x w η y.2.recd z j i .static ≤ B₀ * Y ^ (z.2.2.2.1 i) ∧
      (∑ c ∈ extra x w z j i, linkPrice hd Q ε h p x w η y.2.recd z j i c) ≤
        M (issue z j i).castSucc * (B₁ * Y ^ (z.2.2.2.1 i))) :
    let T := Real.exp (t₀ * (foreTermKappa tb : ℝ)) *
      |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
        { D4.vacant j.val s .fore with term := tb }|
    ∑ y ∈ S, Real.exp (-(∑ i ∈ footprint' L₀ x [y.2], charge (byTime x M i))) *
      Real.exp (δ * (footprint' L₀ x [y.2]).card) *
      ‖rawExactNoMul hd Q ε h p x w η a u zv y.2‖ ≤
      totalPrice hd ε h (B₀+B₁) R * t₀ * (T * A) := by
  classical
  intro T
  have hT : 0 ≤ T := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hA0 : 0 < A := hA.elim
    (fun he => he.symm ▸ spread_pos x s₀ M (D0.small_pos hd h).le hM j)
    (fun he => he.symm ▸ zero_lt_one)
  have hf : ∀ y ∈ S, FreeIso L₀ p x y.1 y.2 ∧ y.2.recd.base.tmark = j.val := by
    intro y hy
    obtain ⟨hi,hsp,_,ho,_,_,htm,_⟩ := hS y hy
    exact ⟨⟨hi,hsp, by rw [ho.1]; decide⟩, htm⟩
  let W := adjusted hd Q ε h p x w η a u zv M
  have hn (e : X₀) : 0 ≤ W e :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  refine le_trans ?_ (route_total hd Q ε h p x hr ht j S W hn hf (add_nonneg hB₀ hB₁)
    hY hR (mul_nonneg hT hA0.le) ?_ hTube hgap)
  · refine sum_le_sum fun y hy => ?_
    obtain ⟨hi,hsp,hd',ho,hn',_⟩ := hS y hy
    have hp : (footprint' L₀ x [y.2]).card ≤ ETilt.pad hd ε y.2.recd.base :=
      LinkForm.footprint_le hd Q ε h p x hr w hi hsp hd' ho hn'
    have hG : y.2.recd.base.Gst ≤ ETilt.pad hd ε y.2.recd.base := by
      unfold ETilt.pad
      dsimp only
      omega
    exact tilt_repay (D0.small_pos hd h).le hδ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hp) (Nat.cast_le.mpr hG) _ (norm_nonneg _)
  · intro k l G z hz idx D hD hpart
    refine fixed_route hd Q ε h p x w η a hr ht hu hzv M hM j s tb hB₀ hB₁ hY hA hz idx D
      ?_ ?_ ?_
    · intro y hy
      obtain ⟨_,_,hd',ho,hns,hm,htm,hts,htb⟩ := hS y (hD hy)
      obtain ⟨hi,_,_,_,hfit⟩ := hpart y hy
      exact ⟨(hf y (hD hy)).1,hd',ho,hns,hfit,hi,htm,hts,htb,hm⟩
    · intro y hy
      obtain ⟨_,hk,hl,hG,_⟩ := hpart y hy
      exact ⟨hk,hl,hG⟩
    · intro y hy
      exact hprice y (hD hy) z (hpart y hy).2.2.2.2

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
