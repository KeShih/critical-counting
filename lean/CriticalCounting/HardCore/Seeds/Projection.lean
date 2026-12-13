import CriticalCounting.HardCore.Seeds.Reset

/-!
# From the product-law forecast to regression on live seed records

The test spaces depend on time. Their disjoint union supplies a single regression
index type, with zero extension of each coefficient vector. The extension preserves
its complex l1 cost. A chosen approximant under the product law transfers to the
live records without loss; for real targets take real parts. The child readout
comparison is asserted only on positive-mass records, not on arbitrary calendars.
-/
noncomputable section
set_option linter.unusedSectionVars false

namespace CriticalCounting
open Finset Nonlinear Product

lemma wnorm_re_fit_le_l2 {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (ψ : ι → Ω → ℝ) (c : ι → ℂ) (F : Ω → ℂ) :
    wnorm μ (fun ω => fit ψ (fun a => (c a).re) ω - (F ω).re) ≤
      l2 μ (fun ω => cfit ψ c ω - F ω) := by
  unfold wnorm l2
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)
  have h := Complex.abs_re_le_norm (cfit ψ c ω - F ω)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [Complex.sub_re, cfit, Complex.re_sum, Complex.re_mul_ofReal, fit] using h

namespace PortNumbering

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- A single index type for all times. Inactive blocks are simply zero. -/
abbrev SeedAgenda (H h : ℕ) : Type := Σ t : Fin (H + 1), P.SeedTests s t h

def agendaTest (H h : ℕ) (a : P.SeedAgenda s H h) (ω : P.SRecAll s H) : ℝ :=
  if e : ω.1 = a.1 then
    Seeds.testFn a.2.1 (cast (congrArg (fun i : Fin (H + 1) => P.Sd s i) e) ω.2.1)
  else 0

def agendaLift {H h : ℕ} (t : Fin (H + 1)) (c : P.SeedTests s t h → ℂ)
    (a : P.SeedAgenda s H h) : ℂ :=
  if e : a.1 = t then
    c (cast (congrArg (fun i : Fin (H + 1) => P.SeedTests s i h) e) a.2)
  else 0

lemma agendaTest_bound (H h : ℕ) (a : P.SeedAgenda s H h) (ω : P.SRecAll s H) :
    |P.agendaTest s H h a ω| ≤ 1 := by
  unfold agendaTest
  split_ifs
  · rw [Seeds.testFn_eq_ind]
    split_ifs <;> norm_num
  · norm_num

lemma agendaLift_cl1 {H h : ℕ} (t : Fin (H + 1)) (c : P.SeedTests s t h → ℂ) :
    cl1 (P.agendaLift s t c) = cl1 c := by
  unfold cl1
  rw [Fintype.sum_sigma, Finset.sum_eq_single t (fun b _ hb => ?_) (fun h0 => absurd (mem_univ _) h0)]
  · simp [agendaLift]
  · simp [agendaLift, hb]

lemma agendaLift_fit {H h : ℕ} (t : Fin (H + 1)) (c : P.SeedTests s t h → ℂ)
    (σ : P.Sd s t) (ν : Fin d → P.Sd s (t + 1)) :
    cfit (P.agendaTest s H h) (P.agendaLift s t c) ⟨t, (σ, ν)⟩ =
      cfit (fun a : P.SeedTests s t h => Seeds.testFn a.1) c σ := by
  unfold cfit
  rw [Fintype.sum_sigma, Finset.sum_eq_single t (fun b _ hb => ?_) (fun h0 => absurd (mem_univ _) h0)]
  · simp [agendaLift, agendaTest]
  · simp [agendaLift, hb]

/-- Only tested on the support. A dead history contributes zero on the left. -/
lemma seedSum_le_product (hd : 1 ≤ d) {H : ℕ} (t : Fin (H + 1))
    (F : P.SRecAll s H → ℝ) (g : P.Sd s t → ℝ) (hg : ∀ σ, 0 ≤ g σ)
    (hF : ∀ (σ : P.Sd s t) (ν : Fin d → P.Sd s (t + 1)),
      0 < P.recLaw s (H := H) ⟨t, (σ, ν)⟩ → F ⟨t, (σ, ν)⟩ ≤ g σ) :
    ∑ ω, P.seedMu s H t ω * F ω ≤ ∑ σ, P.wS s t σ * g σ := by
  rw [P.sum_seedMu_slice s t F]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hw : 0 ≤ P.wS s t σ := Seeds.pmass_nonneg (fun j b => (Seeds.seedLaw_pos _ _ j b).le) σ
  calc
    _ ≤ ∑ ν : Fin d → P.Sd s (t + 1), P.recLaw s (H := H) ⟨t, (σ, ν)⟩ * g σ := by
      refine Finset.sum_le_sum fun ν _ => ?_
      have hp : 0 ≤ P.recLaw s (H := H) ⟨t, (σ, ν)⟩ := by
        simpa [seedMu] using P.seedMu_nonneg_reset s (H := H) t ⟨t, (σ, ν)⟩
      rcases hp.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hF σ ν hpos) hp
    _ ≤ P.wS s t σ * g σ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hg σ)
      let a : ℝ := P.wS s t σ * (if P.liveS s t σ = true then 1 else 0)
      have hc : (∑ ν : Fin d → P.Sd s (t + 1),
          P.recLaw s (H := H) ⟨t, (σ, ν)⟩) = a :=
        (Finset.mul_sum univ (fun ν : Fin d → P.Sd s (t + 1) =>
          ∏ k, P.kap s t σ k (ν k)) a).symm.trans
          ((congrArg (fun z : ℝ => a * z) (P.sum_prod_kap s hd t σ)).trans (mul_one a))
      refine hc.le.trans ?_
      unfold a
      split_ifs <;> simp [hw]

/-- Any chosen coefficient vector transfers. This is stronger than transferring a
bare existential and does not require replacing a contour-dependent projection. -/
theorem seedProjection_l2 (hd : 1 ≤ d) {H h : ℕ} (t : Fin (H + 1))
    (f : P.Sd s t → ℂ) (F : P.SRecAll s H → ℂ)
    (hF : ∀ (σ : P.Sd s t) (ν : Fin d → P.Sd s (t + 1)),
      0 < P.recLaw s (H := H) ⟨t, (σ, ν)⟩ → F ⟨t, (σ, ν)⟩ = f σ)
    (c : P.SeedTests s t h → ℂ) :
    l2 (P.seedMu s H t) (fun ω => cfit (P.agendaTest s H h) (P.agendaLift s t c) ω - F ω) ≤
      l2 (P.wS s t) (fun σ => f σ - cfit (fun a : P.SeedTests s t h => Seeds.testFn a.1) c σ) := by
  unfold l2
  apply Real.sqrt_le_sqrt
  refine P.seedSum_le_product s hd t _ _ (fun _ => sq_nonneg _) ?_
  intro σ ν hpos
  apply le_of_eq
  let a := cfit (fun u : P.SeedTests s t h => Seeds.testFn u.1) c σ
  have h₁ := congrArg (fun z : ℂ => ‖z - F ⟨t, (σ, ν)⟩‖ ^ 2) (P.agendaLift_fit s t c σ ν)
  have h₂ := congrArg (fun z : ℂ => ‖a - z‖ ^ 2) (hF σ ν hpos)
  exact h₁.trans (h₂.trans (congrArg (fun z : ℝ => z ^ 2) (norm_sub_rev a (f σ))))

/-- The angular target in the product-law forecast yields a real record predictor. -/
theorem seedForecast_angle (hd : 1 ≤ d) {H h : ℕ} {L B : ℝ} {U : Set (Fin d → ℂ)}
    (hfore : P.ForecastEstimate s L h U B) (t : Fin (H + 1)) :
    ∃ b : P.SeedAgenda s H h → ℝ, wnorm (P.seedMu s H t)
      (fun ω => fit (P.agendaTest s H h) b ω - P.Yseed G s (lamC d) H ω) ≤ Real.exp (-L) := by
  obtain ⟨c, hc⟩ := (hfore t).1
  let F : P.SRecAll s H → ℂ := fun ω => (P.Yseed G s (lamC d) H ω : ℂ)
  have hp := P.seedProjection_l2 s hd t
    (fun σ => (P.curAngle G (lamC d) s t (P.Xs s t σ) : ℂ)) F (fun _ _ _ => rfl) c
  have hw := wnorm_re_fit_le_l2 (P.seedMu_nonneg_reset s (H := H) t)
    (P.agendaTest s H h) (P.agendaLift s t c) F
  exact ⟨fun a => (P.agendaLift s t c a).re, hw.trans (hp.trans hc)⟩

/-- On positive-mass records, the future calendar returns the actual child angles.
Zero-weight calendars are not required to obey this identity. -/
theorem seedPull_angle_eq (hd : 1 ≤ d) (hinj : P.PortInj) {H : ℕ}
    {ω : P.SRecAll s H} (hpos : 0 < P.recLaw s ω) (ht : (ω.1 : ℕ) < H) (k : Fin d) :
    pullFn (P.seedPull s H) (P.Yseed G s (lamC d) H) k ω =
      P.childAngle G (lamC d) s ω.1 (P.Xs s ω.1 ω.2.1) k := by
  have hlive := P.recLaw_pos_live s hpos
  unfold liveS at hlive
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hlive
  simp only [childAngle, hst, Option.bind_some, pullFn, seedPull]
  by_cases hk : P.liveK s ω.1 ω.2.1 k = true
  · rw [dif_pos ⟨ht, hk⟩]
    simp only [Yseed, curAngle]
    rw [P.histOf_next s hinj hd hst k (P.recLaw_pos_next s hpos hk)]
  · rw [dif_neg (fun e => hk e.2)]
    unfold liveK at hk
    rw [hst] at hk
    simp only [Option.bind_some] at hk
    rcases hc : P.child st k with _ | st'
    · rfl
    · rw [hc] at hk; simp at hk

/-- All bounded analytic child readouts transfer, with exactly the same tolerance. -/
theorem seedForecast_readout (hd : 1 ≤ d) (hinj : P.PortInj) {H h : ℕ}
    {L B : ℝ} {U : Set (Fin d → ℂ)} (hfore : P.ForecastEstimate s L h U B)
    (t : Fin (H + 1)) (ht : (t : ℕ) < H) (Gf : (Fin d → ℂ) → ℂ)
    (hGf : Gf ∈ AnalyticReadout d U B) :
    ∃ b : P.SeedAgenda s H h → ℂ, l2 (P.seedMu s H t)
      (fun ω => cfit (P.agendaTest s H h) b ω -
        Gf (fun k => (pullFn (P.seedPull s H) (P.Yseed G s (lamC d) H) k ω : ℂ))) ≤
      Real.exp (-L) := by
  obtain ⟨c, hc⟩ := (hfore t).2 Gf hGf
  refine ⟨P.agendaLift s t c, le_trans (P.seedProjection_l2 s hd t
    (fun σ => P.readoutVal G (lamC d) s t Gf (P.Xs s t σ))
    (fun ω => Gf (fun k => (pullFn (P.seedPull s H) (P.Yseed G s (lamC d) H) k ω : ℂ)))
    ?_ c) hc⟩
  intro σ ν hpos
  have hlive := P.recLaw_pos_live s hpos
  unfold liveS at hlive
  unfold readoutVal
  rw [if_pos hlive]
  apply congrArg Gf
  funext k
  exact congrArg Complex.ofReal (P.seedPull_angle_eq s hd hinj hpos ht k)

end PortNumbering


end CriticalCounting
