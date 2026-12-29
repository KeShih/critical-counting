import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Regularity
import CritFPTAS.CA1V2_P7_Rows
import CritFPTAS.d6phi2N_phi2_z12_integrated

/-!
# CA-1 v2, P7. Integrating trial and read coordinates

Use the decomposition in d6phi2N_phi2_z12_integrated, keeping the full
spin, redraw, status and continuous draw fixed. A fresh copy of the
Z12 trials can then be averaged together with the Fourier coordinates.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words Regularity

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d : ℕ}

section Trials
open N2
variable {V : Type} [Fintype V] [DecidableEq V] (K : PhiConst2) (P : DirectedProblem V d)
  (X : Hid2.HidIdx V d)

def replaceTrial (ω : Hid2.Z12Om K X) (z : Hid2.Hid K X) : Hid2.Hid K X :=
  (z.1,z.2.1,z.2.2.1,ω,z.2.2.2.2)

omit [Fintype V] [DecidableEq V] in
theorem replace_measurable (ω : Hid2.Z12Om K X) : Measurable (replaceTrial K X ω) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (measurable_snd.snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd.snd.snd)))

def fresh (f : Hid2.Hid K X → ℂ) (z : Hid2.Hid K X) : ℂ :=
  ∑ ω, (Hid2.z12Law K X ω : ℂ) * f (replaceTrial K X ω z)

omit [Fintype V] [DecidableEq V] in
theorem fresh_bm {f : Hid2.Hid K X → ℂ} (hf : BM f) : BM (fresh K X f) :=
  BM.sum univ (fun ω _ => (BM.const _).mul (hf.comp (replace_measurable K X ω)))

/-- Integrating all trials at fixed remaining coordinates commutes
with the hidden law, including components of vanishing spin mass. -/
theorem fresh_integral (hd : 2 ≤ d) (hk : K.Ok) (hl : ∀ a, 1 ≤ Hid2.ℓA X a)
    {f : Hid2.Hid K X → ℂ} (hf : BM f) :
    ∫ z, f z ∂Hid2.muPhi2 K P X = ∫ z, fresh K X f z ∂Hid2.muPhi2 K P X := by
  have := N2.muPhi2_isProb K hk P hd X hl
  obtain ⟨hn,hs,_⟩ := SC.Z12.z12_law hk.2.2.2.2.1 hk.2.2.2.2.2.1 (Hid2.JA X) (Hid2.ℓA X) hl
  have hn' : ∀ ω, 0 ≤ Hid2.z12Law K X ω := hn
  have hs' : ∑ ω, Hid2.z12Law K X ω = 1 := hs
  have hi : Integrable f (Hid2.muPhi2 K P X) := hf.integrable
  rw [integral_decomp hi,integral_decomp (fresh_bm K X hf).integrable]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => sum_congr rfl fun s _ => ?_
  simp only [fun ω => cw_eq (K := K) (P := P) (X := X) σ ω (hn' ω),Complex.ofReal_mul]
  by_cases hz : ENNReal.ofReal (Hid2.spinLaw P σ) = 0
  · simp [hz]
  have hcomp (ω : Hid2.Z12Om K X) :
      Integrable (fun c => (Hid2.z12Law K X ω : ℂ) * f (mkH K X σ τ s ω c))
        (nuD K P X σ τ s) := by
    by_cases hω : Hid2.z12Law K X ω = 0
    · simp [hω]
    have hc : ENNReal.ofReal (wt K P X σ ω) ≠ 0 := by
      unfold N2.wt
      rw [mul_comm, ENNReal.ofReal_mul (hn' ω)]
      exact mul_ne_zero (by simpa using lt_of_le_of_ne (hn' ω) (Ne.symm hω)) hz
    exact (integrable_comp_of hi σ τ s ω hc).const_mul _
  have he (ω) :
      (∫ c, fresh K X f (mkH K X σ τ s ω c) ∂nuD K P X σ τ s) =
        ∑ b, (Hid2.z12Law K X b : ℂ) *
          ∫ c, f (mkH K X σ τ s b c) ∂nuD K P X σ τ s := by
    change (∫ c, ∑ b, (Hid2.z12Law K X b : ℂ) * f (mkH K X σ τ s b c)
      ∂nuD K P X σ τ s) = _
    rw [integral_finsetSum _ (fun b _ => hcomp b)]
    exact sum_congr rfl fun _ _ => integral_const_mul _ _
  simp only [he,mul_assoc,← mul_sum,← sum_mul,← Complex.ofReal_sum,hs',Complex.ofReal_one,one_mul]

end Trials

variable (L : Plan d) (p : Par) (x : Instc d)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L p))
local notation "K₀" => (D6.Grid L p x)

abbrev Tail := D7.Signs L p x × D7.Phases L p x × D7.Collisions L p x

def tailLaw : Measure (Tail L p x) :=
  (D7.signLaw L p x).prod ((D7.phaseLaw L p x).prod (D7.collisionLaw L p x))

theorem tail_prob : IsProbabilityMeasure (tailLaw L p x) := by
  have := D7.uniform_prob (by decide : 0 < 2)
  have := D7.uniform_prob (show 0 < D7.order L p x from Nat.succ_pos _)
  have hw := RD4L.w_law (D7.occurrences L p x)
  have := D7.discrete_prob _ hw.1 hw.2.1
  unfold tailLaw D7.signLaw D7.phaseLaw D7.collisionLaw
  infer_instance

/-- The trial average is innermost, immediately followed by the
independent uniforms used for the private Fourier frequencies. -/
theorem trial_integral (hd : 2 ≤ d) (hk : (K₀).Ok)
    (f : D6.Sample L p x × Other L p x → ℂ) (hf : BM f) :
    (∫ y, f y ∂(D7.sampleLaw L p x).prod (otherLaw L p x)) =
      ∫ z, ∫ t, ∫ r, ∑ ω, (Hid2.z12Law K₀ X₀ ω : ℂ) * f (replaceTrial K₀ X₀ ω z,r,t)
        ∂D7.fourierLaw L p x ∂tailLaw L p x ∂D7.sampleLaw L p x := by
  have := D7.sampleLaw_prob L p x hd hk
  have := other_prob L p x
  have := tail_prob L p x
  have := N2.unitLaw_prob
  have : IsProbabilityMeasure (D7.fourierLaw L p x) := by unfold D7.fourierLaw; infer_instance
  let g := fun y : D6.Sample L p x × Other L p x =>
    fresh K₀ X₀ (fun z => f (z,y.2)) y.1
  have hg : BM g := BM.sum univ (fun ω _ => (BM.const _).mul
    (hf.comp (((replace_measurable K₀ X₀ ω).comp measurable_fst).prodMk measurable_snd)))
  have hi : Integrable g ((D7.sampleLaw L p x).prod (otherLaw L p x)) := hg.integrable
  have he : (∫ y, f y ∂(D7.sampleLaw L p x).prod (otherLaw L p x)) =
      ∫ y, g y ∂(D7.sampleLaw L p x).prod (otherLaw L p x) := by
    rw [integral_prod_symm _ hf.integrable,integral_prod_symm _ hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      fresh_integral K₀ (D7.PS x) X₀ hd hk (fun _ => le_max_left 1 _)
        (hf.comp (measurable_id.prodMk measurable_const)))
  rw [he,integral_prod _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact integral_prod_symm (μ := D7.fourierLaw L p x) (ν := tailLaw L p x)
    (fun t => g (z,t)) (hg.comp (measurable_const.prodMk measurable_id)).integrable

end CritFPTAS.CA1V2J.P7
