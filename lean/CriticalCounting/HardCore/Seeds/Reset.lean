import CriticalCounting.HardCore.Seeds.Records
import CriticalCounting.HardCore.Product.Scaling

/-!
# The next-time law in the product estimate on the one-calendar seed model

The law used for a *current* record in every regression step is always `seedMu`.
Only the auxiliary *target* measure of `Product.StepInputs` is collapsed onto records
with the unused future calendar reset. This gives full pushforward for arbitrary
functions, not just span functions. All next-time angle and readout error norms used
in that structure are unchanged. No nested calendars, new probability spaces, or
changes to the existing interfaces are necessary.
-/
noncomputable section
set_option linter.unusedSectionVars false

namespace CriticalCounting
open Finset
open scoped Classical

namespace SeedReset

variable {Ω : Type*} [Fintype Ω]

def image (r : Ω → Ω) (μ : Ω → ℝ) (y : Ω) : ℝ :=
  ∑ x, if r x = y then μ x else 0

lemma image_sum (r : Ω → Ω) (μ f : Ω → ℝ) :
    ∑ y, image r μ y * f y = ∑ x, μ x * f (r x) := by
  simp only [image, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_mul]

lemma image_norm (r : Ω → Ω) (μ f : Ω → ℝ) :
    wnorm (image r μ) f = wnorm μ (fun x => f (r x)) := by
  unfold wnorm
  rw [image_sum r μ (fun y => f y ^ 2)]

lemma image_nonneg (r : Ω → Ω) {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (y : Ω) :
    0 ≤ image r μ y :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hμ x]

end SeedReset

namespace PortNumbering

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- Keep the time and current seeds; erase only the unused future calendar. -/
def resetCalendar {H : ℕ} (ω : P.SRecAll s H) : P.SRecAll s H :=
  ⟨ω.1, (ω.2.1, fun _ => P.defaultSeed s _)⟩

/-- Auxiliary target for a single product step. Never replace the current law by this. -/
def seedTarget (H t : ℕ) : P.SRecAll s H → ℝ :=
  SeedReset.image (P.resetCalendar s) (P.seedMu s H t)

/-- Pulls already land on reset records; includes dead slots and the horizon. -/
lemma pullFn_resetCalendar {H : ℕ} (f : P.SRecAll s H → ℝ) (k : Fin d) :
    pullFn (P.seedPull s H) (fun ω => f (P.resetCalendar s ω)) k =
      pullFn (P.seedPull s H) f k := by
  funext ω
  unfold pullFn seedPull
  split_ifs <;> rfl

/-- Exactly `Product.StepInputs.push`, now for all tests on the record space. -/
theorem seedTarget_push (hd : 1 ≤ d) (hinj : P.PortInj) {H t : ℕ} (ht : t < H)
    (f : P.SRecAll s H → ℝ) :
    pullSq (P.seedMu s H t) (P.seedPull s H) f =
      wnorm (P.seedTarget s H (t + 1)) f ^ 2 := by
  rw [seedTarget, SeedReset.image_norm]
  have h := P.seedPush s hd hinj ht (fun ω => f (P.resetCalendar s ω))
    (fun _ _ _ => rfl)
  simpa only [pullSq, P.pullFn_resetCalendar s f] using h

/-- No change to any next-time forecast error, even if invariance is only known
on the next slice. Specialize `u` to `id` or `fun y => Real.sqrt (y * (2 - y))`. -/
theorem seedTarget_forecast_norm {H t : ℕ} (ht : t < H)
    {ι : Type*} [Fintype ι] (φ : ι → P.SRecAll s H → ℝ)
    (hφ : ∀ a (σ : P.Sd s (t + 1)) (ν ν' : Fin d → P.Sd s (t + 1 + 1)),
      φ a ⟨⟨t + 1, by omega⟩, (σ, ν)⟩ = φ a ⟨⟨t + 1, by omega⟩, (σ, ν')⟩)
    (c : ι → ℝ) (lam : ℝ) (u : ℝ → ℝ) :
    wnorm (P.seedTarget s H (t + 1))
        (fun ω => fit φ c ω - u (P.Yseed G s lam H ω)) =
      wnorm (P.seedMu s H (t + 1))
        (fun ω => fit φ c ω - u (P.Yseed G s lam H ω)) := by
  rw [seedTarget, SeedReset.image_norm]
  unfold wnorm
  congr 1
  rw [P.sum_seedMu_slice s (⟨t + 1, by omega⟩ : Fin (H + 1)),
      P.sum_seedMu_slice s (⟨t + 1, by omega⟩ : Fin (H + 1))]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  have hf : fit φ c (P.resetCalendar s ⟨⟨t + 1, by omega⟩, (σ, ν)⟩) =
      fit φ c ⟨⟨t + 1, by omega⟩, (σ, ν)⟩ := by
    unfold fit
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (fun z : ℝ => c a * z) (hφ a σ (fun _ => P.defaultSeed s _) ν)
  let z : P.SRecAll s H := ⟨⟨t + 1, by omega⟩, (σ, ν)⟩
  exact congrArg (fun a : ℝ => P.recLaw s z * (a - u (P.Yseed G s lam H z)) ^ 2) hf

lemma seedMu_nonneg_reset {H : ℕ} (t : ℕ) (ω : P.SRecAll s H) : 0 ≤ P.seedMu s H t ω := by
  unfold seedMu recLaw
  split_ifs
  · exact mul_nonneg (mul_nonneg
      (Seeds.pmass_nonneg (fun j b => (Seeds.seedLaw_pos _ _ j b).le) _) (by norm_num))
      (Finset.prod_nonneg fun k _ => P.kap_nonneg s _ _ _ _)
  · exact mul_nonneg (mul_nonneg
      (Seeds.pmass_nonneg (fun j b => (Seeds.seedLaw_pos _ _ j b).le) _) (by norm_num))
      (Finset.prod_nonneg fun k _ => P.kap_nonneg s _ _ _ _)
  · exact le_refl _

/-- Construct the regression run without the false all-functions push to the unreset law.
The primitive forecast, Gram, ridge and rounding inputs are explicit assumptions.
The `μ` field is definitionally the original, uncollapsed seed law at every time. -/
def regressionOfSeedTargets {H : ℕ} {ι : Type*} [Fintype ι]
    (hd : 2 ≤ d) (hinj : P.PortInj)
    (ν : ℕ → P.SRecAll s H → ℝ) (hν : ∀ t ω, 0 ≤ ν t ω)
    (φ : ℕ → ι → P.SRecAll s H → ℝ)
    (hφ : ∀ t (ht : t < H) a (σ : P.Sd s (t + 1)) (ν₁ ν₂ : Fin d → P.Sd s (t + 1 + 1)),
      φ (t + 1) a ⟨⟨t + 1, by omega⟩, (σ, ν₁)⟩ =
        φ (t + 1) a ⟨⟨t + 1, by omega⟩, (σ, ν₂)⟩)
    (cF ĉ : ℕ → ι → ℝ) (rr : ℕ → P.SRecAll s H → ℝ)
    (δ δ' B B' εG m M τ δr : ℝ)
    (hm : ∀ t, ∑ ω, ν t ω ≤ m) (hB : ∀ t, ∑ a, |cF t a| ≤ B)
    (hτ : 0 < τ) (hH : ĉ H = 0)
    (hround : ∀ t < H, ∀ ω,
      |rr t ω - response d (P.seedPull s H) (fit (φ (t + 1)) (ĉ (t + 1))) ω| ≤ δr)
    (hmin : ∀ t < H, ∀ c,
      ridgeObj (ν t) (φ t) τ (rr t) (ĉ t) ≤ ridgeObj (ν t) (φ t) τ (rr t) c)
    (inputs : ∀ t < H, Product.StepInputs d (P.seedMu s H t) (P.seedTarget s H (t + 1))
      (ν t) (P.seedPull s H) (φ t) (φ (t + 1)) (cF t) (cF (t + 1)) δ δ' B B' εG m M) :
    RegressionRun d (P.SRecAll s H) ι where
  H := H
  μ := P.seedMu s H
  ν := ν
  μ_nonneg := P.seedMu_nonneg_reset s
  ν_nonneg := hν
  m := m
  ν_mass := hm
  pull := P.seedPull s H
  φ := φ
  τ := τ
  τ_pos := hτ
  δr := δr
  ĉ := ĉ
  ĉ_H := hH
  rr := rr
  rr_round := hround
  ĉ_min := hmin
  cF := cF
  BF := B
  cF_l1 := hB
  εG := εG
  gram_cur := fun t ht a b => Product.gram_cur_of_list (inputs t ht).gram_list a b
  gram_pull := fun t ht a b =>
    Product.gram_pull_of_list (by omega) (inputs t ht).gram_list a b
  push := P.seed_push_field s (by omega) hinj φ hφ
  κ := Product.kappaStep d m M δ δ' B B' εG
  nonlin := fun t ht => (inputs t ht).nonlin_step hd (P.seedMu_nonneg_reset s t) (hν t)

end PortNumbering
end CriticalCounting

