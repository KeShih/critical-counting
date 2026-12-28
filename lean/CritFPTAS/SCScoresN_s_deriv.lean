import CritFPTAS.SCScoresDefs
import CritFPTAS.SCAnDanskin

/-!
# SC-SCORES node `s_deriv` (proof; obligation `scclkhard`, round 1)

Proves the frozen statement `SCScores.SDerivStmt` (`SCScoresDefs.lean`, frozen sha256
`39cf4de5a63d4dfd6524e2d25e1cd8de0fdd055ebfe40c5ca64d0f5f3b4bb6ab`; node `s_deriv` of
`SCScoresNodes.lean:46`) from the frozen statement `SCScores.SMaxStmt` (node `s_max`, the only
`may_assume` input), as `N.s_deriv (H_s_max : SMaxStmt) : SDerivStmt` (signature
`PlanSig.s_deriv` of `plan/FinalDraft.lean`; `N.s_deriv_proof` is the same theorem).

Source, scores.md (B10): "Differentiating the maximum gives `∂_jS(u)=Σ_ρρ[(1−h^ρ_{j,+}−h^ρ_{j,−})
z_j(v^ρ)−z_j(u)]`. The formula also holds one-sided at the boundary, by comparing the two maxima at
the two optimizers and using continuity from uniqueness."

Route. For `ρ = ±1` apply DANSKIN (`CritFPTAS.SCAn.Danskin.danskin`, root) to
`g(s,h) = sObj X c A ρ (u₀ + s(u₁−u₀)) h` on `K = hbox X` (compact: a product of `[0,1]²` on `X`
and `{0}` off `X`) and `[0,1]`. Since `v(s,h) = vmap u₀ h + s·e_h` with
`(e_h)_i = (u₁−u₀)_i(1−h_{i,+}−h_{i,−})` (`s_deriv_vmap_line`), and
`d/ds F(w + s e) = Σ_i e_i ∂_iF(w + s e)` for the multiaffine `F = maEval` (`s_deriv_hasDerivAt_line`,
product rule), the `s`-derivative is `g' = ρ Σ_i (u₁−u₀)_i[(1−h_{i,+}−h_{i,−})z_i(v) − z_i(u)]`
(`s_deriv_gD`). `F > 0` on the cube (`MABounds`) and `vmap u h` stays in the cube, so `g, g'` are
jointly continuous on `[0,1] × K`. The maximizer is unique by `H_s_max`. The two value functions
are the two `sSup`s of `sFun`; adding the cases gives `Σ_j (u₁−u₀)_j dS_j`.

Reused: `CritFPTAS.SCAn.Danskin.danskin` (root), `SCScores.vmap/hbox/sObj/sFun/IsSMax/dS/maZ/maT`
(frozen definitions), Mathlib `HasDerivAt.fun_finsetProd`, `HasDerivAt.fun_sum`, `HasDerivAt.log`,
`HasDerivAt.congr_deriv`, `Finset.sum_comm'`, `Finset.sdiff_singleton_eq_erase`, `isCompact_univ_pi`,
`continuous_finsetSum`, `continuous_finsetProd`, `continuousOn_finsetSum`, `ContinuousOn.log`,
`ContinuousOn.div`, `ExistsUnique.unique`; pattern `SnanRev.b9_path` / `SCAnScratch.b10_danskin`
(DANSKIN review scratch).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

section aux

variable {ι : Type*} [DecidableEq ι]

/-- The segment `u₀ + s(u₁−u₀)`, `s ∈ [0,1]`, stays in the cube (convexity). -/
theorem s_deriv_seg_mem {X : Finset ι} {u₀ u₁ : ι → ℝ} (hu₀ : u₀ ∈ cube X) (hu₁ : u₁ ∈ cube X)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : u₀ + s • (u₁ - u₀) ∈ cube X := by
  simp only [cube, Set.mem_ofPred_eq]
  intro i hi
  obtain ⟨a0, a1⟩ := hu₀ i hi
  obtain ⟨b0, b1⟩ := hu₁ i hi
  obtain ⟨s0, s1⟩ := hs
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  constructor
  · nlinarith [mul_nonneg s0 b0, mul_nonneg (sub_nonneg.2 s1) a0]
  · nlinarith [mul_nonneg s0 (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 a1)]

/-- `vmap u h` stays in the cube for `u` in the cube and `h` in the box. -/
theorem s_deriv_vmap_mem {X : Finset ι} {u : ι → ℝ} {h : ι → ℝ × ℝ} (hu : u ∈ cube X)
    (hh : h ∈ hbox X) : vmap u h ∈ cube X := by
  simp only [cube, Set.mem_ofPred_eq]
  intro i hi
  obtain ⟨u0, u1⟩ := hu i hi
  obtain ⟨a0, a1, b0, b1⟩ := (hh i).1 hi
  simp only [vmap]
  constructor
  · nlinarith [mul_nonneg u0 (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 u1) a0]
  · nlinarith [mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 a1), mul_nonneg u0 b0]

/-- The direction of `s ↦ vmap (u₀ + s(u₁−u₀)) h`: `(e_h)_i = (u₁−u₀)_i(1−h_{i,+}−h_{i,−})`. -/
def s_deriv_dir (u₀ u₁ : ι → ℝ) (h : ι → ℝ × ℝ) : ι → ℝ :=
  fun i => (u₁ i - u₀ i) * (1 - (h i).1 - (h i).2)

/-- `v` is affine along the segment: `vmap (u₀ + s(u₁−u₀)) h = vmap u₀ h + s e_h`. -/
theorem s_deriv_vmap_line (u₀ u₁ : ι → ℝ) (h : ι → ℝ × ℝ) (s : ℝ) :
    vmap (u₀ + s • (u₁ - u₀)) h = vmap u₀ h + s • s_deriv_dir u₀ u₁ h := by
  funext i
  simp only [vmap, s_deriv_dir, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- `F = maEval X c` is continuous. -/
theorem s_deriv_continuous_maEval (X : Finset ι) (c : Finset ι → ℝ) :
    Continuous (maEval X c) := by
  show Continuous (fun u : ι → ℝ => ∑ D ∈ X.powerset, c D * ∏ i ∈ D, u i)
  exact continuous_finsetSum _ fun D _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_apply i)

/-- `∂_A F = maDer X c A` is continuous. -/
theorem s_deriv_continuous_maDer (X : Finset ι) (c : Finset ι → ℝ) (A : Finset ι) :
    Continuous (maDer X c A) := by
  show Continuous (fun u : ι → ℝ =>
    ∑ D ∈ X.powerset.filter (fun D => A ⊆ D), c D * ∏ i ∈ D \ A, u i)
  exact continuous_finsetSum _ fun D _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_apply i)

/-- **Chain rule for the multiaffine `F` along a line**:
`d/ds F(w + s e) = Σ_{i∈X} e_i ∂_iF(w + s e)` (product rule on each monomial). -/
theorem s_deriv_hasDerivAt_line (X : Finset ι) (c : Finset ι → ℝ) (w e : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => maEval X c (w + s • e))
      (∑ i ∈ X, e i * maDer X c {i} (w + t • e)) t := by
  have hD : ∀ D ∈ X.powerset, HasDerivAt (fun s : ℝ => c D * ∏ i ∈ D, (w + s • e) i)
      (c D * ∑ i ∈ D, (∏ j ∈ D.erase i, (w + t • e) j) • e i) t := by
    intro D _
    refine HasDerivAt.const_mul (c D) ?_
    refine HasDerivAt.fun_finsetProd (f := fun i (s : ℝ) => (w + s • e) i) (f' := e)
      (fun i _ => ?_)
    have h1 : HasDerivAt (fun s : ℝ => w i + s * e i) (e i) t := by
      simpa using ((hasDerivAt_id t).mul_const (e i)).const_add (w i)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
  show HasDerivAt (fun s : ℝ => ∑ D ∈ X.powerset, c D * ∏ i ∈ D, (w + s • e) i) _ t
  refine (HasDerivAt.fun_sum hD).congr_deriv ?_
  simp only [maDer, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm' (t' := X) (s' := fun i => X.powerset.filter (fun D => {i} ⊆ D))]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sdiff_singleton_eq_erase]
    ring
  · intro D i
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, h1 h2⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨h1, h2⟩

/-- The box `hbox X` is compact (`[0,1]²` on `X`, `{0}` off `X`). -/
theorem s_deriv_isCompact_hbox [Fintype ι] (X : Finset ι) : IsCompact (hbox X) := by
  have e : hbox X = Set.univ.pi (fun i : ι =>
      if i ∈ X then (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) else ({0} : Set (ℝ × ℝ))) := by
    ext h
    simp only [hbox, Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ X
    · rw [if_pos hi, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
      constructor
      · rintro ⟨h1, _⟩
        obtain ⟨a0, a1, b0, b1⟩ := h1 hi
        exact ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
      · rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
        exact ⟨fun _ => ⟨a0, a1, b0, b1⟩, fun h' => absurd hi h'⟩
    · simp [hi]
  rw [e]
  refine isCompact_univ_pi fun i => ?_
  split_ifs
  · exact isCompact_Icc.prod isCompact_Icc
  · exact isCompact_singleton

/-- The `s`-derivative of `sObj X c A ρ (u₀ + s(u₁−u₀)) h`:
`ρ[Σ_i (u₁−u₀)_i(1−h_{i,+}−h_{i,−}) z_i(v) − Σ_i (u₁−u₀)_i z_i(u)]`. -/
def s_deriv_gD (X : Finset ι) (c : Finset ι → ℝ) (ρ : ℝ) (u₀ u₁ : ι → ℝ) (s : ℝ)
    (h : ι → ℝ × ℝ) : ℝ :=
  ρ * (∑ i ∈ X, (u₁ i - u₀ i) * ((1 - (h i).1 - (h i).2) *
      maZ X c (vmap (u₀ + s • (u₁ - u₀)) h) i) -
    ∑ i ∈ X, (u₁ i - u₀ i) * maZ X c (u₀ + s • (u₁ - u₀)) i)

/-- The objective has `s`-derivative `s_deriv_gD` at every `s ∈ [0,1]`, `h ∈ hbox X`. -/
theorem s_deriv_hasDerivAt_sObj (X : Finset ι) (c : Finset ι → ℝ) (A ρ : ℝ)
    (hpos : ∀ u ∈ cube X, 0 < maEval X c u) {u₀ u₁ : ι → ℝ} (hu₀ : u₀ ∈ cube X)
    (hu₁ : u₁ ∈ cube X) {h : ι → ℝ × ℝ} (hh : h ∈ hbox X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => sObj X c A ρ (u₀ + s • (u₁ - u₀)) h)
      (s_deriv_gD X c ρ u₀ u₁ t h) t := by
  have hfun : (fun s : ℝ => sObj X c A ρ (u₀ + s • (u₁ - u₀)) h) = fun s : ℝ =>
      ρ * (Real.log (maEval X c (vmap u₀ h + s • s_deriv_dir u₀ u₁ h)) -
        Real.log (maEval X c (u₀ + s • (u₁ - u₀)))) -
        A / 2 * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) := by
    funext s
    rw [sObj, s_deriv_vmap_line]
  have hF1 : maEval X c (vmap u₀ h + t • s_deriv_dir u₀ u₁ h) ≠ 0 := by
    rw [← s_deriv_vmap_line]
    exact (hpos _ (s_deriv_vmap_mem (s_deriv_seg_mem hu₀ hu₁ ht) hh)).ne'
  have hF2 : maEval X c (u₀ + t • (u₁ - u₀)) ≠ 0 := (hpos _ (s_deriv_seg_mem hu₀ hu₁ ht)).ne'
  have d1 := (s_deriv_hasDerivAt_line X c (vmap u₀ h) (s_deriv_dir u₀ u₁ h) t).log hF1
  have d2 := (s_deriv_hasDerivAt_line X c u₀ (u₁ - u₀) t).log hF2
  rw [hfun]
  refine (((d1.sub d2).const_mul ρ).sub_const _).congr_deriv ?_
  rw [s_deriv_gD, ← s_deriv_vmap_line, Finset.sum_div, Finset.sum_div]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [maZ, maT, s_deriv_dir]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [maZ, maT, Pi.sub_apply]
    ring

/-- **One maximum** (DANSKIN on `[0,1] × hbox X`): with a unique maximizer `h₀` at `u(t)`, the
value function `s ↦ sSup (sObj X c A ρ (u(s)) '' hbox X)` has derivative `s_deriv_gD … t h₀`
within `[0,1]` at `t`. -/
theorem s_deriv_one [Fintype ι] (X : Finset ι) (c : Finset ι → ℝ) (A ρ : ℝ)
    (hpos : ∀ u ∈ cube X, 0 < maEval X c u) {u₀ u₁ : ι → ℝ} (hu₀ : u₀ ∈ cube X)
    (hu₁ : u₁ ∈ cube X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {h₀ : ι → ℝ × ℝ}
    (hmax : IsSMax X c A ρ (u₀ + t • (u₁ - u₀)) h₀)
    (huniq : ∀ h, IsSMax X c A ρ (u₀ + t • (u₁ - u₀)) h → h = h₀) :
    HasDerivWithinAt (fun s : ℝ => sSup (sObj X c A ρ (u₀ + s • (u₁ - u₀)) '' hbox X))
      (s_deriv_gD X c ρ u₀ u₁ t h₀) (Set.Icc 0 1) t := by
  have hv : Continuous (fun p : ℝ × (ι → ℝ × ℝ) => vmap (u₀ + p.1 • (u₁ - u₀)) p.2) := by
    unfold vmap
    fun_prop
  have hu : Continuous (fun p : ℝ × (ι → ℝ × ℝ) => u₀ + p.1 • (u₁ - u₀)) := by fun_prop
  have hvpos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ hbox X,
      0 < maEval X c (vmap (u₀ + p.1 • (u₁ - u₀)) p.2) := fun p hp =>
    hpos _ (s_deriv_vmap_mem (s_deriv_seg_mem hu₀ hu₁ hp.1) hp.2)
  have hupos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ hbox X,
      0 < maEval X c (u₀ + p.1 • (u₁ - u₀)) := fun p hp =>
    hpos _ (s_deriv_seg_mem hu₀ hu₁ hp.1)
  -- joint continuity of the objective
  have hg : ContinuousOn
      (Function.uncurry (fun (s : ℝ) (h : ι → ℝ × ℝ) => sObj X c A ρ (u₀ + s • (u₁ - u₀)) h))
      (Set.Icc 0 1 ×ˢ hbox X) := by
    show ContinuousOn (fun p : ℝ × (ι → ℝ × ℝ) =>
      ρ * (Real.log (maEval X c (vmap (u₀ + p.1 • (u₁ - u₀)) p.2)) -
        Real.log (maEval X c (u₀ + p.1 • (u₁ - u₀)))) -
        A / 2 * ∑ i ∈ X, ((p.2 i).1 ^ 2 + (p.2 i).2 ^ 2)) _
    have l1 : ContinuousOn (fun p : ℝ × (ι → ℝ × ℝ) =>
        Real.log (maEval X c (vmap (u₀ + p.1 • (u₁ - u₀)) p.2))) (Set.Icc 0 1 ×ˢ hbox X) :=
      ((s_deriv_continuous_maEval X c).comp hv).continuousOn.log fun p hp => (hvpos p hp).ne'
    have l2 : ContinuousOn (fun p : ℝ × (ι → ℝ × ℝ) =>
        Real.log (maEval X c (u₀ + p.1 • (u₁ - u₀)))) (Set.Icc 0 1 ×ˢ hbox X) :=
      ((s_deriv_continuous_maEval X c).comp hu).continuousOn.log fun p hp => (hupos p hp).ne'
    have l3 : Continuous (fun p : ℝ × (ι → ℝ × ℝ) =>
        A / 2 * ∑ i ∈ X, ((p.2 i).1 ^ 2 + (p.2 i).2 ^ 2)) := by fun_prop
    exact (continuousOn_const.mul (l1.sub l2)).sub l3.continuousOn
  -- joint continuity of the derivative
  have hg' : ContinuousOn (Function.uncurry (s_deriv_gD X c ρ u₀ u₁))
      (Set.Icc 0 1 ×ˢ hbox X) := by
    have z1 : ∀ i, ContinuousOn (fun p : ℝ × (ι → ℝ × ℝ) =>
        maZ X c (vmap (u₀ + p.1 • (u₁ - u₀)) p.2) i) (Set.Icc 0 1 ×ˢ hbox X) := fun i =>
      ((s_deriv_continuous_maDer X c {i}).comp hv).continuousOn.div
        ((s_deriv_continuous_maEval X c).comp hv).continuousOn fun p hp => (hvpos p hp).ne'
    have z2 : ∀ i, ContinuousOn (fun p : ℝ × (ι → ℝ × ℝ) =>
        maZ X c (u₀ + p.1 • (u₁ - u₀)) i) (Set.Icc 0 1 ×ˢ hbox X) := fun i =>
      ((s_deriv_continuous_maDer X c {i}).comp hu).continuousOn.div
        ((s_deriv_continuous_maEval X c).comp hu).continuousOn fun p hp => (hupos p hp).ne'
    show ContinuousOn (fun p : ℝ × (ι → ℝ × ℝ) => s_deriv_gD X c ρ u₀ u₁ p.1 p.2) _
    simp only [s_deriv_gD]
    refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · refine continuousOn_finsetSum X fun i _ => continuousOn_const.mul (ContinuousOn.mul ?_ (z1 i))
      exact (by fun_prop : Continuous fun p : ℝ × (ι → ℝ × ℝ) =>
        1 - (p.2 i).1 - (p.2 i).2).continuousOn
    · exact continuousOn_finsetSum X fun i _ => continuousOn_const.mul (z2 i)
  -- the `s`-derivative
  have hd : ∀ h ∈ hbox X, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s' => sObj X c A ρ (u₀ + s' • (u₁ - u₀)) h)
        (s_deriv_gD X c ρ u₀ u₁ s h) (Set.Icc 0 1) s := fun h hh s hs =>
    (s_deriv_hasDerivAt_sObj X c A ρ hpos hu₀ hu₁ hh hs).hasDerivWithinAt
  exact CritFPTAS.SCAn.Danskin.danskin
    (g := fun (s : ℝ) (h : ι → ℝ × ℝ) => sObj X c A ρ (u₀ + s • (u₁ - u₀)) h)
    (g' := s_deriv_gD X c ρ u₀ u₁) (s_deriv_isCompact_hbox X) hg hg' hd ht hmax.1
    (fun h hh => hmax.2 h hh)
    (fun h hh heq => huniq h ⟨hh, fun h' hh' => (hmax.2 h' hh').trans heq.ge⟩)

/-- The two one-maximum derivatives add up to the formula (Sderivative) `dS` along the segment. -/
theorem s_deriv_sum_eq (X : Finset ι) (c : Finset ι → ℝ) (u₀ u₁ : ι → ℝ) (t : ℝ)
    (hp hm : ι → ℝ × ℝ) :
    s_deriv_gD X c 1 u₀ u₁ t hp + s_deriv_gD X c (-1) u₀ u₁ t hm =
      ∑ j ∈ X, (u₁ j - u₀ j) * dS X c j (u₀ + t • (u₁ - u₀)) hp hm := by
  simp only [s_deriv_gD, dS]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end aux

/-- **s_deriv** (frozen `SDerivStmt`, from the frozen `SMaxStmt`). scores.md: "Differentiating the
maximum gives `∂_jS(u)=Σ_ρρ[(1−h^ρ_{j,+}−h^ρ_{j,−})z_j(v^ρ)−z_j(u)]`. The formula also holds
one-sided at the boundary, by comparing the two maxima at the two optimizers and using continuity
from uniqueness." -/
theorem s_deriv (H_s_max : _root_.CritFPTAS.SCScores.SMaxStmt) : SDerivStmt := by
  intro C₀ A hC₀ hA ι _ _ X c hMA u₀ hu₀ u₁ hu₁ t ht0 ht1 hp hm hpM hmM
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hut : u₀ + t • (u₁ - u₀) ∈ cube X := s_deriv_seg_mem hu₀ hu₁ ht
  have up := H_s_max C₀ A hC₀ hA X c hMA _ hut 1 (Or.inl rfl)
  have um := H_s_max C₀ A hC₀ hA X c hMA _ hut (-1) (Or.inr rfl)
  have dp := s_deriv_one X c A 1 hMA.1 hu₀ hu₁ ht hpM (fun h hh => up.unique hh hpM)
  have dm := s_deriv_one X c A (-1) hMA.1 hu₀ hu₁ ht hmM (fun h hh => um.unique hh hmM)
  exact (dp.add dm).congr_deriv (s_deriv_sum_eq X c u₀ u₁ t hp hm)

/-- `s_deriv_proof`: the same theorem under the name requested by the workflow
(type: the implication `SMaxStmt → SDerivStmt` from the frozen `may_assume` input). -/
theorem s_deriv_proof (H_s_max : _root_.CritFPTAS.SCScores.SMaxStmt) : SDerivStmt :=
  s_deriv H_s_max

end CritFPTAS.SCScores.N
