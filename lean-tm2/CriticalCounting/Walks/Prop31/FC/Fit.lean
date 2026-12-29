import CriticalCounting.Walks.Prop31.FC.Lifted

/-!
# FC/Fit: fitting the contours into a given neighbourhood (FC.9) and the uniform FC.8

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §4, FC.9 and remark C6. Paper
(`critical-counting-walks.tex`), proof of Lemma 4.1: "Integrate the joint resolvents on fixed
contours inside the analytic domain."

* `exists_polyRect_subset` (**FC.9**): if `U ⊆ ℂ^N` is open and contains the real box
  `∏_l [lo_l, hi_l]`, there is `ρ_U ∈ (0, 1]` with `∏_l Rect(lo_l, hi_l, ρ) ⊆ U` for all `ρ ≤ ρ_U`
  (compactness: `IsCompact.exists_thickening_subset_open`).
* `isCompact_polyRect`.
* `lifted_fun_bounds_uniform`: for `κ` holomorphic on such a `U` there are `C > 0`, `γ₀ > 0`,
  depending only on `(lo, hi, U, κ)`, such that for every finite `ι`, every similarity `Ψ`, all real
  inputs `z l : ι → [lo_l, hi_l]` and symbols `w l` with `‖lift w_l − diag z_l‖ ≤ γ ≤ γ₀`:
  `‖κ(Z̃)‖ ≤ C` and `‖κ(Z̃) − κ(Z)‖ ≤ C γ`. This is the form consumed by S6.14 (Lemma 4.1:
  "the constants are fixed when the readout and its domain are fixed").

## Deviations

* FC.9 uses the clamping point `max lo (min (Re ζ) hi)` and `ρ_U = min(δ/3, 1)` (B2: `δ/2` via `√2 ρ`;
  the cap `ρ_U ≤ 1` follows review R-B2 MINOR 5; FC.8 itself never needs `ρ ≤ 1`).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set CriticalCounting.Nonlinear

universe u

variable {N : ℕ}

/-- **FC.9**: an open neighbourhood of the real box contains all thin enough polyrectangles. -/
theorem exists_polyRect_subset {lo hi : Fin N → ℝ} (hlh : ∀ l, lo l ≤ hi l)
    {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hbox : ∀ x : Fin N → ℝ, (∀ l, x l ∈ Icc (lo l) (hi l)) → (fun l => (x l : ℂ)) ∈ U) :
    ∃ ρU > 0, ρU ≤ 1 ∧ ∀ ρ, ρ ≤ ρU → polyRect lo hi ρ ⊆ U := by
  set K : Set (Fin N → ℂ) :=
    (fun x : Fin N → ℝ => fun l => (x l : ℂ)) '' (Set.univ.pi fun l => Icc (lo l) (hi l))
  have hK : IsCompact K :=
    (isCompact_univ_pi fun l => isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hbox x fun l => hx l (mem_univ l)
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨min (δ / 3) 1, by positivity, min_le_right _ _, fun ρ hρ' ζ hζ => hthick ?_⟩
  have hρ : ρ ≤ δ / 3 := hρ'.trans (min_le_left _ _)
  rw [Metric.mem_thickening_iff]
  set x : Fin N → ℝ := fun l => max (lo l) (min (ζ l).re (hi l)) with hxdef
  refine ⟨fun l => (x l : ℂ), ⟨x, fun l _ => ⟨le_max_left _ _,
    max_le (hlh l) (min_le_right _ _)⟩, rfl⟩, ?_⟩
  rw [dist_pi_lt_iff hδ]
  intro l
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hζ l
  have hρ0 : 0 ≤ ρ := by linarith
  have hre : |(ζ l).re - x l| ≤ ρ := by
    simp only [hxdef]
    rcases le_total (ζ l).re (hi l) with h | h
    · rw [min_eq_left h]
      rcases le_total (lo l) (ζ l).re with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero]; exact hρ0
      · rw [max_eq_left h', abs_le]; constructor <;> linarith
    · rw [min_eq_right h, max_eq_right (hlh l), abs_le]; constructor <;> linarith
  have him : |(ζ l).im| ≤ ρ := abs_le.mpr ⟨h3, h4⟩
  rw [Complex.dist_eq]
  calc ‖ζ l - (x l : ℂ)‖ ≤ |(ζ l - (x l : ℂ)).re| + |(ζ l - (x l : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |(ζ l).re - x l| + |(ζ l).im| := by simp
    _ ≤ ρ + ρ := add_le_add hre him
    _ < δ := by linarith

lemma isCompact_polyRect {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hlh : ∀ l, lo l ≤ hi l) :
    IsCompact (polyRect lo hi ρ) := by
  rw [← rectPiV_corners hρ hlh]
  exact isCompact_univ_pi fun l => isCompact_uIcc.reProdIm isCompact_uIcc

/-- **FC.8 with constants fixed by the domain** (FC.8 + FC.9). For `κ` holomorphic on an open
`U ⊇ ∏_l [lo_l, hi_l]` there are `C > 0` and `γ₀ > 0` (depending only on `lo, hi, U, κ`) such that,
for every finite `ι`, similarity `Ψ`, real inputs `z` and symbols `w` with
`‖lift w_l − diag z_l‖ ≤ γ ≤ γ₀`, one has `‖κ(Z̃)‖ ≤ C` and `‖κ(Z̃) − κ(Z)‖ ≤ C γ`. -/
theorem lifted_fun_bounds_uniform {lo hi : Fin N → ℝ} (hlh : ∀ l, lo l ≤ hi l)
    {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hbox : ∀ x : Fin N → ℝ, (∀ l, x l ∈ Icc (lo l) (hi l)) → (fun l => (x l : ℂ)) ∈ U)
    {κ : (Fin N → ℂ) → ℂ} (hκ : DifferentiableOn ℂ κ U) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι) (z : Fin N → ι → ℝ)
      (w : Fin N → ι → ℂ) (γ : ℝ), 0 ≤ γ → γ ≤ γ₀ →
      (∀ l a, z l a ∈ Icc (lo l) (hi l)) →
      (∀ l, ‖liftCLM Ψ (w l) - diagCLM (fun a => (z l a : ℂ))‖ ≤ γ) →
      ‖liftCLM Ψ (fun a => κ (fun l => w l a))‖ ≤ C ∧
        ‖liftCLM Ψ (fun a => κ (fun l => w l a)) - diagCLM (fun a => κ (fun l => (z l a : ℂ)))‖
          ≤ C * γ := by
  obtain ⟨ρU, hρU, -, hsub⟩ := exists_polyRect_subset hlh hU hbox
  have hRU : polyRect lo hi ρU ⊆ U := hsub ρU le_rfl
  obtain ⟨M, hM⟩ := (isCompact_polyRect hρU.le hlh).exists_bound_of_continuousOn
    (hκ.continuousOn.mono hRU)
  have hM' : ∀ ζ ∈ polyBdry lo hi ρU, ‖κ ζ‖ ≤ M := fun ζ hζ =>
    hM ζ (polyBdry_subset_polyRect hρU.le hlh hζ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' _ (corner_mem_polyBdry lo hi ρU))
  set C := K0 lo hi ρU * M + K1 lo hi ρU * M + 1 with hC
  have hK0 := K0_nonneg hρU.le hlh
  have hK1 := K1_nonneg hρU.le hlh
  refine ⟨C, by positivity, ρU / 2, by positivity, ?_⟩
  intro ι _ _ Ψ z w γ hγ0 hγ hz hzw
  obtain ⟨h1, h2⟩ := lifted_fun_bounds Ψ hρU hγ hlh z w hz hzw hU hRU hκ hM'
  refine ⟨h1.trans (by nlinarith), h2.trans ?_⟩
  have : K1 lo hi ρU * M ≤ C := by nlinarith
  exact mul_le_mul_of_nonneg_right this hγ0

/-- **The form requested by lane L6 for S6.14** (FC.9 + FC.8(iii), first half, with `w = z`,
`lo = 0`, `hi = A`, `|κ| ≤ 1` on `U`): `γ = ρ_U / 2` and `K = K₀(0, A, ρ_U)` depend only on
`N, U, A`. -/
theorem lift_bound_of_nhds (U : Set (Fin N → ℂ)) (hU : IsOpen U) (A : ℝ) (hA : 0 ≤ A)
    (hbox : ∀ y : Fin N → ℝ, (∀ l, 0 ≤ y l ∧ y l ≤ A) → (fun l => (y l : ℂ)) ∈ U) :
    ∃ γ K : ℝ, 0 < γ ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι) (z : Fin N → ι → ℝ),
      (∀ l a, 0 ≤ z l a ∧ z l a ≤ A) →
      (∀ l, ‖liftCLM Ψ (fun a => (z l a : ℂ)) - diagCLM (fun a => (z l a : ℂ))‖ ≤ γ) →
      ∀ κ : (Fin N → ℂ) → ℂ, DifferentiableOn ℂ κ U → (∀ ζ ∈ U, ‖κ ζ‖ ≤ 1) →
        ‖liftCLM Ψ (fun a => κ (fun l => (z l a : ℂ)))‖ ≤ K := by
  have hlh : ∀ l : Fin N, (fun _ : Fin N => (0 : ℝ)) l ≤ (fun _ : Fin N => A) l := fun _ => hA
  obtain ⟨ρU, hρU, -, hsub⟩ := exists_polyRect_subset hlh hU (fun y hy => hbox y fun l => hy l)
  refine ⟨ρU / 2, K0 (fun _ : Fin N => (0 : ℝ)) (fun _ : Fin N => A) ρU, by positivity, ?_⟩
  intro ι _ _ Ψ z hz hzw κ hκ hκ1
  have hRU := hsub ρU le_rfl
  exact (lifted_fun_bounds Ψ hρU le_rfl hlh z (fun l a => (z l a : ℂ)) (fun l a => hz l a) hzw
    hU hRU hκ (fun ζ hζ => hκ1 ζ (hRU (polyBdry_subset_polyRect hρU.le hlh hζ)))).1.trans
    (by rw [mul_one])

end CriticalCounting.Walks.Prop31.FC
