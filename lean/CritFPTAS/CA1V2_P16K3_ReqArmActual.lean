import CritFPTAS.CA1V2_P16K3_ReqArmPaths
import CritFPTAS.CA1V2_P16K3_ReqArmSelect
import CritFPTAS.CA1V2_P16K3_ReqRoleIncomingBound
import CritFPTAS.CA1V2_P16K3_ReqDarkArm

/-! Combine the prescribed scalar home with the geometrically measured
tails. Each mode uses a common finite set of represented row vectors. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ReqRead.Kernel ConcreteD
open P16K2Skeptic.DartCX ReqRole ReqRole.Fibre
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
  (hs : SampleGood hd Q ε h p x η)
local notation "L₀" => (plan hd Q ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "β₀" => (D0.beta hd ε)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "B₀" => (ReqFine.C0 hd ε h)
local notation "K₀" => (D0.Req.Cgeom hd ε h)
local notation "G₀" => (CgZ4 hd ε)
local notation "c₀" => (cZ8 hd ε G₀)
local notation "d₀" => (ReqWord.degree hd ε h σ₀)
local notation "f₀" => (ReqWord.pref hd ε σ₀)
local notation "Z₀" => (armMenuBase hd ε h)
local notation "F₀" => (fun i : ScalarPath => scalarFactor P₀ ν₀ d₀ f₀ B₀ (Sigma.snd (Sigma.snd i)))
local notation "r₀" => (fun i : ScalarPath => Mode.m (Mode.Coupon.M (Sigma.snd (Sigma.snd i) 0)))
local notation "J₀" => (fun i : ScalarPath => pinRate β₀ K₀ (Sigma.snd (Sigma.snd i)))
local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "eu₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "Y₁" => (scoreEOf hd Q ε h p x eu₀ w η a)

private theorem scalar_radius_sqrt {P : ReqSeries.Rates} {ν D f B Z c K W : ℝ} {g : ℕ}
    (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    (hs : 64 * P.σ ≤ P.s) (hD₀ : 0 ≤ D) (hD : D ≤ P.D)
    (hf : 0 ≤ f) (hc : 0 ≤ c) (hb : 0 ≤ B) (hz : 0 ≤ Z)
    (hK : 0 ≤ K) (hW : K ≤ W) (d : ℕ)
    (hr : ν * ReqSeries.Dstar P ≤ 1/2)
    (hy : Mode.Coupon.factor * (B * W) * ReqSeries.U P * Real.sqrt ν ≤ 1/2)
    (I : Finset ScalarPath)
    (hv : ∀ i ∈ I, ∀ j, (i.2.2 j).Valid P)
    (ha : ∀ i ∈ I, startValid g (i.2.2 0).M) :
    ∑ i ∈ I, pathPrice d P ν D f B Z c K i.2.2 ≤
      4 * (Mode.Coupon.factor * startPrice d P g f Z K *
        ReqSeries.U (Mode.Coupon.firstRate P)) * Real.sqrt ν := by
  have hdstar : 1 ≤ ReqSeries.Dstar P := by
    unfold ReqSeries.Dstar
    exact le_add_of_nonneg_right (mul_nonneg hp.hD (Real.exp_pos _).le)
  have hν : ν ≤ 1 :=
    ((le_mul_of_one_le_right hn hdstar).trans hr).trans (by norm_num)
  have hns : ν ≤ Real.sqrt ν := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_of_le_one_right hn hν)
  have h0 : 0 ≤ startPrice d P g f Z K := by
    unfold startPrice D0.Time.extPrice
    positivity
  have hu := (ReqSeries.U_pos (Mode.Coupon.first_ready hp hs)).le
  have hm : 0 ≤ Mode.Coupon.factor := by unfold Mode.Coupon.factor; norm_num
  refine (scalar_paths hp hn hs hD₀ hD hf hc hb hz hK hW d hr hy I hv ha).trans
    (mul_le_mul_of_nonneg_left hns ?_)
  exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hm h0) hu)

private theorem scalar_slack {s : ℝ} (hs : 0 < s) : 64 * (s / 65536) ≤ s := by
  linarith

attribute [local irreducible] D0.tube D0.small D0.beta scoreEOf

theorem scalar_radius (I : Finset ScalarPath)
    (hv : ∀ i ∈ I, ∀ j, (i.2.2 j).Valid P₀)
    (ha : ∀ i ∈ I, startValid G₀ (i.2.2 0).M) :
    ∑ i ∈ I, pathPrice d P₀ ν₀ d₀ f₀ B₀ Z₀ c₀ K₀ i.2.2 ≤
      D0.Req.arm hd ε h * Real.sqrt ν₀ := by
  have hp := ReqFine.rates_ready hd ε h
  have hs : 64 * (P₀).σ ≤ (P₀).s := scalar_slack (D0.small_pos hd h)
  have hn := (D0.tube_pos hd ε h).le
  have hc : 0 ≤ c₀ := (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) hn).trans (tube_le_cZ8 hd ε h)
  have hD : d₀ ≤ (P₀).D :=
    le_mul_of_one_le_left (ReqFine.degree_nn hd ε h)
      ((by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _))
  have hK := zero_le_one.trans (D0.Req.Cgeom_bound hd ε h (D0.Time.reqScale_ge hd ε h)).1
  have hW : K₀ ≤ K₀ * ReqLedger.loss (P₀).β :=
    le_mul_of_one_le_right hK (ReqLedger.loss_ge _)
  obtain ⟨hr,hy⟩ := D0.Req.affordable hd ε h hp (incomingC_pos hd ε h)
  exact scalar_radius_sqrt hp hn hs (ReqFine.degree_nn hd ε h) hD (ReqFine.pref_nn hd ε h)
    hc (ReqFine.C0_nn hd ε h) (armMenuBase_nn hd ε h) hK hW d hr hy I hv ha

attribute [local irreducible] cZ8

variable (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
  {U : Finset (D4.Inc d)}
local notation "E₀" => (fun γ => armKey (Pick.entry (z γ)))
local notation "q₀" => (fun γ => P7K.S2w.unw (Pick.row (z γ)))
local notation "H₁" => (fun γ => ReqRole.header (canonPart L₀ p (Pick.home (z γ))))
local notation "T₁" => (fun γ => terminalCoeff hd Q ε h p x w η a α₀ γ (z γ))
local notation "O₁" => (fun γ => others hd Q ε h p x w η a α₀ γ (z γ))
local notation "pad₀" => (fun M : Mode => ReqWord.padB hd ε (rootK M) (rootL M) (rootG M))
local notation "slot₀" => (fun i : ScalarPath => Mode.Coupon.M (Sigma.snd (Sigma.snd i) 0))

include hx hw hs in
theorem arm_header_tail (i : ScalarPath) (A : Finset (Fin (i.1+1) → ↥U)) (q : D4.Inc d)
    (hz : ∀ γ ∈ S, OK₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hq : ∀ γ ∈ S, q₀ γ = q)
    (hf : ∀ γ ∈ S, First (slot₀ i) (z γ).home (z γ).row G₀)
    (hc : ∀ u ∈ S.image H₁, ∑ γ ∈ S.filter (fun γ => H₁ γ = u), O₁ γ ≤
      armAllowance hd ε (pad₀ (slot₀ i)) q *
        (tailFactor P₀ ν₀ B₀ i.2.2 *
          ∑ ℓ ∈ A.filter (fun ℓ => (ℓ 0).val = q), tailCost hd Q ε h p x w η ℓ))
    (hne : S.Nonempty) :
    ∑ γ ∈ S, T₁ γ ≤
      Real.exp (s₀ * q.1.suppWin.card) * Real.exp (ν₀ * q.1.kappa) *
        Real.exp (4 * s₀ * (((D4.mainLeg q.1).length - 1 : ℕ) : ℝ) + 16 * s₀ * q.1.rho) *
        ∑ u ∈ (A.image (fun ℓ => ℓ 0)).filter (fun u => rootKey u = (q.1.pos,D4.mainLeg q.1)),
          F₀ i * tailSum hd Q ε h p x w η A u := by
  have hp := ReqFine.rates_ready hd ε h
  have hn := (D0.tube_pos hd ε h).le
  have hb := ReqFine.C0_nn hd ε h
  have hgr (γ) (hγ : γ ∈ S) :
      ((z γ).home.recd.base.kDeg,(z γ).home.recd.base.lCont,(z γ).home.recd.base.Gst) =
        (rootK (slot₀ i),rootL (slot₀ i),rootG (slot₀ i)) :=
    Prod.ext (hf γ hγ).degree (Prod.ext (hf γ hγ).cont (hf γ hγ).gap)
  have hb' := (arm_header_grade hd Q ε h p x w η a v G hx hw S z
    (D0.tube_le_fine hd ε h) (D0.etaE_fine hd ε h (D0.tolerance hd ε h)) hs hz hj hq hgr
    (Y := tailFactor P₀ ν₀ B₀ i.2.2 *
          ∑ ℓ ∈ A.filter (fun ℓ => (ℓ 0).val = q), tailCost hd Q ε h p x w η ℓ)
    (mul_nonneg (tailFactor_nn hp hn hb i.2.2)
      (sum_nonneg fun _ _ => tailCost_nn hd Q ε h p x w η _)) hc hne).2
  obtain ⟨γ,hγ⟩ := hne
  have hr : q.1.rho = (slot₀ i).slotCode.2.2 := by
    rw [← hq γ hγ]
    exact (hf γ hγ).rho
  exact scalar_term hd Q ε h p x w η (C := i.2.2) A hp hn
    (ReqFine.degree_nn hd ε h) (ReqFine.pref_nn hd ε h) hb
    (X := Real.exp (s₀ * q.1.suppWin.card) * Real.exp (ν₀ * q.1.kappa) *
        Real.exp (4 * s₀ * (((D4.mainLeg q.1).length - 1 : ℕ) : ℝ) + 16 * s₀ * q.1.rho))
    (by positivity) hr hb'

include hx ht hw hs in
theorem arm_paths_paid (mode : CanonComp d x.t → ScalarPath)
    (A : ∀ i : ScalarPath, Finset (Fin (i.1+1) → ↥U))
    (hz : ∀ γ ∈ S, OK₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hE : 0 ≤ Y₁)
    (hU : ∀ q ∈ U, q.1.pos < x.t) (hfix : ∀ q ∈ U, ReqRole.core q = q)
    (hv : ∀ γ ∈ S, ∀ j, ((mode γ).2.2 j).Valid P₀)
    (hf : ∀ γ ∈ S, First (slot₀ (mode γ)) (z γ).home (z γ).row G₀)
    (hsam : ∀ i ∈ S.image mode, ∀ ℓ ∈ A i,
      ∃ u, Fibre.Sample L₀ x w i.2.2 i.2.1 False u (fun j => (ℓ j).val))
    (hproject : ∀ (i : ScalarPath) (q : D4.Inc d) (T : Finset (CanonComp d x.t)),
      T ⊆ S → (∀ γ ∈ T, mode γ = i) → (∀ γ ∈ T, q₀ γ = q) →
      ∀ u, (∀ γ ∈ T, H₁ γ = u) →
        ∑ γ ∈ T, O₁ γ ≤
          armAllowance hd ε (pad₀ (slot₀ i)) q *
            (tailFactor P₀ ν₀ B₀ i.2.2 *
              ∑ ℓ ∈ (A i).filter (fun ℓ => (ℓ 0).val = q), tailCost hd Q ε h p x w η ℓ)) :
    ArmBudget hd Q ε h p x w η a α₀ S z (D0.Req.arm hd ε h * Real.sqrt ν₀) Y₁ := by
  let I := S.image mode
  have hp := ReqFine.rates_ready hd ε h
  have hn := (D0.tube_pos hd ε h).le
  have hb := ReqFine.C0_nn hd ε h
  have hK := D0.Req.Cgeom_bound hd ε h (D0.Time.reqScale_ge hd ε h)
  have hF (i : ScalarPath) : 0 ≤ F₀ i := scalarFactor_nn hp hn
    (ReqFine.degree_nn hd ε h) (ReqFine.pref_nn hd ε h) hb _
  have hch (i) (hi : i ∈ I) :
      (slot₀ i).ch ≠ .fore ∧ (slot₀ i).ch ≠ .mat ∧ startValid G₀ (slot₀ i) := by
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hi
    exact ⟨(hf γ hγ).nf,(hf γ hγ).nm,(hf γ hγ).window,(hf γ hγ).code⟩
  have hval (i) (hi : i ∈ I) := Fibre.scalar_pin hd Q ε h p x w η a ht hw hU hfix
    (A i) (hsam i hi) (hch i hi).1 (hch i hi).2.1 (F₀ i) (hF i) hK.2.1 hE
  have hprice := scalar_radius hd ε h I (by
    intro i hi
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hi
    exact hv γ hγ) (fun i hi => (hch i hi).2.2)
  refine armBudget_of_raw hd Q ε h p x w η a v α₀ G S z I mode
    (fun _ => ↥U) (fun i => (A i).image (fun ℓ => ℓ 0)) (fun _ => rootKey)
    (fun i _ => F₀ i) (fun _ u => ReqFine.μ hd ε h u.val)
    (fun i => tailSum hd Q ε h p x w η (A i)) r₀ (fun i => rootFee d (F₀ i)) J₀
    hz hj (fun _ hγ => mem_image_of_mem _ hγ) hE
    (fun i _ => rootFee_nn d (hF i))
    (fun i _ => pinRate_nn β₀ (zero_le_one.trans hK.1) i.2.2)
    (fun i _ _ _ => hF i) (fun i _ u _ => tailSum_nn hd Q ε h p x w η (A i) u)
    (fun i hi => (hval i hi).1) (fun i hi => (hval i hi).2.1)
    (fun i hi => (hval i hi).2.2.1) (fun i hi => (hval i hi).2.2.2)
    hprice ?_
  intro k _ i hi R q hq
  have hR (γ) (hγ : γ ∈ R) : (γ ∈ S ∧ E₀ γ = k) ∧ mode γ = i := by
    simpa only [R,mem_filter] using hγ
  have hb₁ (γ) (hγ : γ ∈ R) := (hR γ hγ).1.1
  have hb₂ (γ) (hγ : γ ∈ R) := (hR γ hγ).2
  have hne : (R.filter (fun γ => q₀ γ = q)).Nonempty := by
    obtain ⟨γ,hγ,he⟩ := mem_image.mp hq
    exact ⟨γ,mem_filter.mpr ⟨hγ,he⟩⟩
  have hkey : (q.1.pos,D4.mainLeg q.1) = k := by
    obtain ⟨γ,hγ,he⟩ := mem_image.mp hq
    rw [← he]
    exact (hR γ hγ).1.2
  have hh := arm_header_tail hd Q ε h p x w η a v G hx hw hs
    (R.filter (fun γ => q₀ γ = q)) z i (A i) q
    (fun γ hγ => hz γ (hb₁ γ (mem_filter.mp hγ).1))
    (fun γ hγ => hj γ (hb₁ γ (mem_filter.mp hγ).1))
    (fun _ hγ => (mem_filter.mp hγ).2) (fun γ hγ => by
      rw [← hb₂ γ (mem_filter.mp hγ).1]
      exact hf γ (hb₁ γ (mem_filter.mp hγ).1)) (fun u _ =>
      hproject i q _ (fun {γ} hγ => hb₁ γ (mem_filter.mp (mem_filter.mp hγ).1).1)
        (fun γ hγ => hb₂ γ (mem_filter.mp (mem_filter.mp hγ).1).1)
        (fun γ hγ => (mem_filter.mp (mem_filter.mp hγ).1).2) u
        (fun _ hγ => (mem_filter.mp hγ).2)) hne
  have he := congrArg (fun k : ℕ × List ℕ => k.2.length - 1) hkey
  change (D4.mainLeg q.1).length - 1 = k.2.length - 1 at he
  rw [he,hkey] at hh
  exact hh

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
