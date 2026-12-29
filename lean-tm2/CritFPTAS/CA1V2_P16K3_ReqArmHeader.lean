import CritFPTAS.CA1V2_P16K3_ReqWordCut
import CritFPTAS.CA1V2_P16K3_ReqCap

/-! Fix the unwired scalar row and the three grades of its home part.
The header may vary. Its exact sum uses the original history and the
sample bound. The remaining hypothesis is a sum on one header of the
products over the other parts. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 4096

private theorem arm_header_real {s u δ : ℝ} (hs : 0 ≤ s)
    (hu : u ≤ s / 65536) (hd : δ ≤ s / 65536) {P n g r c N : ℕ}
    (hN : N ≤ P + (g + 2) + 4) :
    Real.exp (u + s * ((2+n : ℕ):ℝ)) *
      (Real.exp (δ * N) * Real.exp (u * c) / Real.exp (3 * (s / 65536) * P)) *
      Real.exp (s / 65536 * (10 + 2 * (P:ℝ) + 8 * n + 8 * g + 4 * r)) ≤
    (Real.exp (s * g) * Real.exp (u * c) * Real.exp (4 * s * n + 16 * s * r)) *
      (Real.exp (3*s) * Real.exp (-((16*s-4*(s / 65536)) * r))) := by
  have hnc : (N:ℝ) ≤ (P:ℝ) + ((g:ℝ) + 2) + 4 := by exact_mod_cast hN
  have hn := (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N)).trans
    (mul_le_mul_of_nonneg_left hnc (div_nonneg hs (by norm_num)))
  simp only [← Real.exp_add,← Real.exp_sub,Real.exp_le_exp]
  push_cast
  linarith only [hs,hu,hn,mul_nonneg hs (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg hs (Nat.cast_nonneg (α := ℝ) g)]

private theorem arm_header_move (Y T X P E Z : ℝ) (hZ : 0 < Z) :
    Y * (T * (X * P * E)) = X * Z * P * (Y * (T * E / Z)) := by
  field_simp

/-- After paying even the four radius units of the header estimate,
the modified first mode still retains sixteen small mode units in
all three summation indices. -/
theorem arm_header_rate {s σ β : ℝ} (hσ : 0 ≤ σ) (hs : 64 * σ ≤ s)
    (hβ : β ≤ s / 16) (n g r C : ℕ) (hg : g ≤ C + 2 * r) :
    Real.exp (16 * σ * ((n:ℝ) + g + r)) * Real.exp (-(3 * s * n)) *
      (Real.exp (3*s) * Real.exp (-((16*s - 4*σ) * r))) ≤
    Real.exp (3*s + 24*σ*C) *
      Real.exp (19 * β * n - 8 * σ * ((g:ℝ) + r)) * Real.exp (-(63 * β) * n) := by
  have hn : 16 * σ + 44 * β ≤ 3 * s := by linarith only [hs,hβ]
  have hr : 76 * σ ≤ 16 * s := by linarith only [hσ,hs]
  have hg' : (g:ℝ) ≤ (C:ℝ) + 2 * r := by exact_mod_cast hg
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left hg' hσ]

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : (x.P.bareRun w).isSome)
  (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "P₀" => (PlacedRoot hd Q ε h p x w η a v (D0.Link.alpha hd ε h) G)
local notation "TF" => (terminalCoeff hd Q ε h p x w η a (D0.Link.alpha hd ε h))
local notation "O₀" => (others hd Q ε h p x w η a (D0.Link.alpha hd ε h))
local notation "T₀" => (tilt hd Q ε h x)
local notation "H₁" => (fun γ => ReqRole.header (canonPart L₀ p (Pick.home (z γ))))
local notation "E₁" => (fun I => List.prod (List.map (ReqWord.endFee hd ε h) (ReqLayout.back I)))
local notation "Z₁" => (fun P : ℕ => Real.exp (3 * σ₀ * (P:ℝ)))
local notation "P₁" => (ReqWord.padB hd ε)
local notation "R₁" => (fun q : D4.Inc d => List.length (D4.mainLeg (Prod.fst q)) - 1)
local notation "A₁" => (fun (P : ℕ) (q : D4.Inc d) =>
    Real.exp (σ₀ * (10 + 2 * (P:ℝ) + 8 * (R₁ q) + 8 * (Finset.card (RowD.suppWin (Prod.fst q))) + 4 * (RowD.rho (Prod.fst q)))))
local notation "B₁" => (fun q : D4.Inc d =>
    Real.exp (s₀ * (Finset.card (RowD.suppWin (Prod.fst q)))) * Real.exp (ν₀ * (RowD.kappa (Prod.fst q))) *
      Real.exp (4 * s₀ * (R₁ q) + 16 * s₀ * (RowD.rho (Prod.fst q))))
local notation "K₁" => (fun q : D4.Inc d =>
    Real.exp (3*s₀) * Real.exp (-((16*s₀ - 4*σ₀) * (RowD.rho (Prod.fst q)))))
local notation "W₁" => (fun (P : ℕ) γ => O₀ γ (z γ) * (T₀ (Pick.owner (z γ)) *
    Real.exp (ν₀ * (RowD.kappa (Prod.fst (Pick.row (z γ))):ℝ)) / Z₁ P))

variable {q : D4.Inc d} {k l g : ℕ} {γ : CanonComp d x.t} {b : Pick d x.t}

theorem arm_home_actual (hz : P₀ γ b) (he : b.stop = none)
    (hq : P7K.S2w.unw b.row = q) (hg : (b.home.recd.base.kDeg,b.home.recd.base.lCont,b.home.recd.base.Gst) = (k,l,g)) :
    ReqWord.Actual L₀ p x w q.1.pos k l g b.home := by
  obtain ⟨c,hc,hi⟩ := hz.placed
  have hk : b.home.recd.base.tkind = .D := hz.kind _ hz.mem
  have hp : b.home.recd.base.tmark = q.1.pos := by
    rw [← hq]
    exact (terminal_channel hd Q ε h p x w η a v (D0.Link.alpha hd ε h) G hz he).1.symm
  exact ⟨⟨c,hc,hi _ hz.mem⟩,by rw [hk]; decide,hp,
    congrArg Prod.fst hg,congrArg (fun t => t.2.1) hg,congrArg (fun t => t.2.2) hg⟩

include hx in
theorem arm_header_debt (hu : ν₀ ≤ σ₀) (hd' : δK hd ε h ≤ σ₀)
    (hz : P₀ γ b) (he : b.stop = none) (hs : D4.demand b.row.1)
    (hq : P7K.S2w.unw b.row = q)
    (ha : ReqWord.Actual L₀ p x w q.1.pos k l g b.home) :
    E₁ b.home * (T₀ b.owner * Real.exp (ν₀ * b.row.1.kappa) / Z₁ (P₁ k l g)) *
      A₁ (P₁ k l g) q ≤ B₁ q * K₁ q := by
  subst q
  have hn : (sites' L₀ x b.owner.core).card ≤
      P₁ k l g + (b.row.1.suppWin.card + 2) + 4 := by
    have hh := ha.sites_le hd Q ε h p x w hx.1 (ha.long hd Q ε h p x w hx.1)
    rw [ReqWord.wins,(hz.terminal he).1] at hh
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ReqWord.win] at hh
    rw [← show canonPart L₀ p b.home = b.owner from hz.canon _ hz.mem]
    exact hh
  have ht : b.row.1.traj = R₁ (P7K.S2w.unw b.row) :=
    slot_traj L₀ x w b.home.recd.base.tmark b.home.recd.base.tmark none b.home.recd.base.tslot
      (P7K.S2w.unw b.row) (hz.terminal he).2 hs
  dsimp only
  rw [(hz.terminal he).1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    ReqWord.endFee,ReqWord.miles,ht,tilt]
  exact arm_header_real (n := R₁ (P7K.S2w.unw b.row)) (r := b.row.1.rho)
    (c := b.row.1.kappa) (D0.small_pos hd h).le hu hd' hn

include hx hw in
/-- Q in the geometric sum is denoted by Y. It can depend on the mode and
the unwired row but is uniform over the headers of that mode. -/
theorem arm_header_grade (hu : ν₀ ≤ σ₀) (hd' : δK hd ε h ≤ σ₀)
    (hs : SampleGood hd Q ε h p x η) (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hq : ∀ γ ∈ S, P7K.S2w.unw (z γ).row = q)
    (hg : ∀ γ ∈ S, ((z γ).home.recd.base.kDeg,(z γ).home.recd.base.lCont,(z γ).home.recd.base.Gst) = (k,l,g))
    {Y : ℝ} (hY : 0 ≤ Y)
    (hc : ∀ u ∈ S.image H₁, ∑ γ ∈ S.filter (fun γ => H₁ γ = u),
      O₀ γ (z γ) ≤ A₁ (P₁ k l g) q * Y)
    (hne : S.Nonempty) :
    1 ≤ k ∧ ∑ γ ∈ S, TF γ (z γ) ≤ B₁ q * ((K₁ q * Y) *
      (ReqWord.pref hd ε σ₀ * (ν₀ * ReqWord.degree hd ε h σ₀)^k *
        optLRate hd ε ^ l * Real.exp (-3*s₀*g))) := by
  have ha (γ) (hγ : γ ∈ S) :=
    arm_home_actual hd Q ε h p x w η a v G (hz γ hγ) (hj γ hγ).1 (hq γ hγ) (hg γ hγ)
  obtain ⟨β,hβ⟩ := hne
  have ht := (ha β hβ).long hd Q ε h p x w hx.1
  have hB : 0 ≤ B₁ q * K₁ q := by dsimp only; positivity
  have hA : 0 < A₁ (P₁ k l g) q := Real.exp_pos _
  have hW (γ) (_ : γ ∈ S) : 0 ≤ W₁ (P₁ k l g) γ :=
    mul_nonneg (others_nn ..) (div_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
  refine ⟨((ha β hβ).profile hd Q ε h p x w hx.1).1,?_⟩
  have hy := ReqWord.outer_weighted hd Q ε h p x w η a hx.1 ht hw hs hu S
    (fun γ => (z γ).home) (W₁ (P₁ k l g)) hW ha (mul_nonneg hB hY) (by
      intro u hu'
      let D := B₁ q * K₁ q / A₁ (P₁ k l g) q
      have hD : 0 ≤ D := div_nonneg hB hA.le
      have hh := mul_le_mul_of_nonneg_right (hc u hu') hD
      rw [sum_mul] at hh
      refine le_trans (sum_le_sum fun γ hγ => ?_) (hh.trans_eq ?_)
      · have hγ' := (mem_filter.mp hγ).1
        have hb := arm_header_debt hd Q ε h p x w η a v G hx hu hd'
          (hz γ hγ') (hj γ hγ').1 (hj γ hγ').2 (hq γ hγ') (ha γ hγ')
        exact ((show ∀ e y d : ℝ, e * (y * d) = y * (e * d) by intros; ring) _ _ _).trans_le
          (mul_le_mul_of_nonneg_left ((le_div_iff₀ hA).mpr hb) (others_nn ..))
      · unfold D
        exact (show ∀ b c d : ℝ, 0 < b → b * c * (d / b) = d * c by
          intros; field_simp) _ _ _ hA)
  refine le_trans ?_ (hy.trans_eq (by ring))
  exact le_of_eq (sum_congr rfl fun γ _ => arm_header_move _ _ _ _ _ _ (Real.exp_pos _))

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
