import CritFPTAS.SCB26V1Defs
import CritFPTAS.SCB26Lib

/-!
# SC-B26 v1 node proof: `muPhi2_disint_joint`

Proves `SCB26.N.muPhi2_disint_joint` (`SCB26V1Nodes.lean:23`; `levels.md:3`, `SCPhi2Hid.lean:189`).
The four integration helpers are the public ones of `SCB26Lib` (review P5, 2026-12-25; formerly
private copies of `SCB26N_muPhi2_disint.lean:19-77`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB26.N

open Finset Real MeasureTheory
open CritFPTAS.SCB26
open CritFPTAS.SC.Phi

open CritFPTAS.SCB26.Lib (int_of_lintegral_le dens_measurable contLaw_isProb lintegral_muPhi2)

private lemma sum4_reorder {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ e, ∑ c, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ e, ∑ c, ∑ a, ∑ b, f a b c e := Finset.sum_comm

/-- Node proof for `muPhi2_disint_joint` (`levels.md:3`, `SCPhi2Hid.lean:189`). -/
theorem muPhi2_disint_joint_proof {d : ℕ} (hd : 2 ≤ d) : JointDisintStmt d := by
  intro V _ _ K hK P X hℓ g B hB hg0 hgm hbound
  classical
  have hh01 : ∀ x, 0 ≤ K.hProm x ∧ K.hProm x ≤ 1 := hK.2.2.2.2.2.2.2.1
  obtain ⟨hz0, hz1, -⟩ :=
    SC.Z12.z12_law hK.2.2.2.2.1 hK.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hℓ
  have hz0' : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hz0
  have hz1' : ∑ ω, Hid2.z12Law K X ω = 1 := hz1
  have hsp0 : ∀ σ : Finset V, 0 ≤ Hid2.spinLaw P σ := fun σ => by
    unfold Hid2.spinLaw; split_ifs
    · exact (N2.gibbsW_pos P hd σ).le
    · exact le_rfl
  have hν := contLaw_isProb (V := V) K hK X.St
  set ν := Hid2.contLaw (V := V) K X.St
  set G : Hid2.Hid K X → ℝ := fun η => g (spinPair K X η) (phiEnv K X η) with hGdef
  refine int_of_lintegral_le (Hid2.muPhi2 K P X) G hgm (fun η => hg0 _ _) hB ?_
  rw [lintegral_muPhi2 K hK P X G hgm]
  have hslice : ∀ σ σ' s ω, Measurable fun c : Hid2.Cont V X.St =>
      ENNReal.ofReal (g (σ, σ') (s, ω, c)) := by
    intro σ σ' s ω
    have hemb : Measurable fun c : Hid2.Cont V X.St => ((σ, σ', s, ω, c) : Hid2.Hid K X) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    exact hgm.ennreal_ofReal.comp hemb
  set F : Finset V → Finset V → (X.St → Bool) → Hid2.Z12Om K X → Hid2.Cont V X.St → ENNReal :=
    fun σ σ' s ω c => ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) *
      (N2.dens K P X σ σ' s c * ENNReal.ofReal (g (σ, σ') (s, ω, c))) with hFdef
  have hm1 : ∀ σ σ' s ω, Measurable (F σ σ' s ω) := fun σ σ' s ω =>
    measurable_const.mul ((dens_measurable K hK P X σ σ' s).mul (hslice σ σ' s ω))
  have hterm : ∀ σ σ' s ω, ENNReal.ofReal (Hid2.spinLaw P σ * Hid2.z12Law K X ω) *
      ∫⁻ c, N2.dens K P X σ σ' s c * ENNReal.ofReal (G (σ, σ', s, ω, c)) ∂ν =
      ∫⁻ c, F σ σ' s ω c ∂ν :=
    fun σ σ' s ω => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ω _ => hterm σ σ' s ω]
  rw [sum4_reorder (fun σ σ' s ω => ∫⁻ c, F σ σ' s ω c ∂ν)]
  have hswap : ∫⁻ c, ∑ ω, ∑ s, ∑ σ, ∑ σ', F σ σ' s ω c ∂ν =
      ∑ ω, ∑ s, ∑ σ, ∑ σ', ∫⁻ c, F σ σ' s ω c ∂ν := by
    rw [lintegral_finsetSum _ fun ω _ => Finset.measurable_sum _ fun s _ =>
      Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun σ' _ => hm1 σ σ' s ω]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [lintegral_finsetSum _ fun s _ => Finset.measurable_sum _ fun σ _ =>
      Finset.measurable_sum _ fun σ' _ => hm1 σ σ' s ω]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [lintegral_finsetSum _ fun σ _ => Finset.measurable_sum _ fun σ' _ => hm1 σ σ' s ω]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lintegral_finsetSum _ fun σ' _ => hm1 σ σ' s ω]
  rw [← hswap]
  -- pointwise bound in `c`
  have hpt : ∀ c : Hid2.Cont V X.St,
      ∑ ω, ∑ s, ∑ σ, ∑ σ', F σ σ' s ω c ≤ ENNReal.ofReal B := by
    intro c
    have hst0 : ∀ s, 0 ≤ Hid2.statusLaw K.hProm X.stDart c.1 s :=
      fun s => N2.statusLaw_nonneg hh01 X.stDart c.1 s
    have hjl0 : ∀ (s : X.St → Bool) (ω : Hid2.Z12Om K X) (p : Finset V × Finset V),
        0 ≤ jointLaw2 K P X (s, ω, c) p :=
      fun s ω p => mul_nonneg (hsp0 p.1) (N2.redrawK_nonneg P hd _ _ _)
    have hcell : ∀ σ σ' s ω, F σ σ' s ω c =
        ENNReal.ofReal (Hid2.z12Law K X ω * Hid2.statusLaw K.hProm X.stDart c.1 s *
          (jointLaw2 K P X (s, ω, c) (σ, σ') * g (σ, σ') (s, ω, c))) := by
      intro σ σ' s ω
      have hA : 0 ≤ Hid2.spinLaw P σ * Hid2.z12Law K X ω := mul_nonneg (hsp0 σ) (hz0' ω)
      have hBn : 0 ≤ Hid2.statusLaw K.hProm X.stDart c.1 s *
          Hid2.redrawK P (Hid2.act P K.hProm c.1) σ σ' :=
        mul_nonneg (hst0 s) (N2.redrawK_nonneg P hd _ _ _)
      simp only [hFdef, N2.dens]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hBn)]
      congr 1
      simp only [jointLaw2]
      ring
    have hinner : ∀ (ω : Hid2.Z12Om K X) (s : X.St → Bool), ∑ σ, ∑ σ', F σ σ' s ω c =
        ENNReal.ofReal (Hid2.z12Law K X ω * Hid2.statusLaw K.hProm X.stDart c.1 s *
          ∑ p, jointLaw2 K P X (s, ω, c) p * g p (s, ω, c)) := by
      intro ω s
      have hx0 : ∀ σ σ', 0 ≤ Hid2.z12Law K X ω * Hid2.statusLaw K.hProm X.stDart c.1 s *
          (jointLaw2 K P X (s, ω, c) (σ, σ') * g (σ, σ') (s, ω, c)) := fun σ σ' =>
        mul_nonneg (mul_nonneg (hz0' ω) (hst0 s)) (mul_nonneg (hjl0 s ω _) (hg0 _ _))
      simp_rw [hcell]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => Finset.sum_nonneg fun σ' _ => hx0 σ σ']
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun σ' _ => hx0 σ σ']
    simp_rw [hinner]
    have hreal : ∑ ω, ∑ s, Hid2.z12Law K X ω * Hid2.statusLaw K.hProm X.stDart c.1 s * B = B := by
      calc ∑ ω, ∑ s, Hid2.z12Law K X ω * Hid2.statusLaw K.hProm X.stDart c.1 s * B
          = ∑ ω, Hid2.z12Law K X ω * ((∑ s, Hid2.statusLaw K.hProm X.stDart c.1 s) * B) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
        _ = (∑ ω, Hid2.z12Law K X ω) * ((∑ s, Hid2.statusLaw K.hProm X.stDart c.1 s) * B) := by
            rw [← Finset.sum_mul]
        _ = B := by rw [hz1', N2.statusLaw_sum]; ring
    have hy0 : ∀ ω s, 0 ≤ Hid2.z12Law K X ω * Hid2.statusLaw K.hProm X.stDart c.1 s *
        ∑ p, jointLaw2 K P X (s, ω, c) p * g p (s, ω, c) := fun ω s =>
      mul_nonneg (mul_nonneg (hz0' ω) (hst0 s))
        (Finset.sum_nonneg fun p _ => mul_nonneg (hjl0 s ω p) (hg0 _ _))
    rw [← Finset.sum_congr rfl fun ω _ => (ENNReal.ofReal_sum_of_nonneg fun s _ => hy0 ω s),
      ← ENNReal.ofReal_sum_of_nonneg fun ω _ => Finset.sum_nonneg fun s _ => hy0 ω s]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ ω, ∑ s, Hid2.z12Law K X ω * Hid2.statusLaw K.hProm X.stDart c.1 s *
          ∑ p, jointLaw2 K P X (s, ω, c) p * g p (s, ω, c)
        ≤ ∑ ω, ∑ s, Hid2.z12Law K X ω * Hid2.statusLaw K.hProm X.stDart c.1 s * B :=
          Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hbound (s, ω, c)) (mul_nonneg (hz0' ω) (hst0 s))
      _ = B := hreal
  calc ∫⁻ c, ∑ ω, ∑ s, ∑ σ, ∑ σ', F σ σ' s ω c ∂ν ≤ ∫⁻ _c, ENNReal.ofReal B ∂ν :=
        lintegral_mono hpt
    _ = ENNReal.ofReal B := by simp only [lintegral_const, measure_univ, mul_one]

end CritFPTAS.SCB26.N
