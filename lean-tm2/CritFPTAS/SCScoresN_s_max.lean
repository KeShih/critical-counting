import CritFPTAS.SCScoresSubDefs

/-!
# SC-SCORES node `s_max` (proof; obligation `scclkhard`, round 1)

Proves the frozen statement `SCScores.SMaxStmt` (`SCScoresDefs.lean`, frozen sha256
`39cf4de5a63d4dfd6524e2d25e1cd8de0fdd055ebfe40c5ca64d0f5f3b4bb6ab`; node `s_max` of
`SCScoresNodes.lean:31`) from the frozen shared sub-node `MATaylorStmt` (`SCScoresSubDefs.lean`,
sha256 `3d22a5d15823e17b8f0ab709e064d2bfaa3973789e0f306408aab90b7724ed90`), taken as the explicit
hypothesis `H_ma_taylor` (`may_assume = [ma_taylor]`). Imports only the sorry-free module
`SCScoresSubDefs` (which imports `SCScoresDefs`).

Source (scores.md, proof of (B9)): "By the Hessian bound each objective is strongly concave, so the
maximizing `h^ρ` is unique. Denote its image by `v^ρ`."

**Proof.**
1. *Existence.* `hbox X` is `Set.univ.pi` of `[0,1]²` on `X` and `{0}` off `X`, hence compact
   (`isCompact_univ_pi`), and contains `0`. For `u ∈ cube X`, `h ∈ hbox X` the image `vmap u h` lies
   in the cube, so `F(vmap u h) > 0` (`MABounds`), and `h ↦ sObj X c A ρ u h` is continuous on the box
   (`ContinuousOn.log`). A maximizer exists by `IsCompact.exists_isMaxOn`.
2. *Uniqueness* (midpoint strong concavity, modulus `(A − C₀)/8 > 0`). Let `h, h'` be maximizers and
   `m = (h + h')/2 ∈ hbox X`; `vmap u m = (vmap u h + vmap u h')/2` (affine). The Taylor half of
   `H_ma_taylor`, applied at the base `vmap u m` towards both endpoints (the linear terms cancel),
   gives `|f(a) + f(b) − 2f((a+b)/2)| ≤ (C₀/4)‖a − b‖²` (`N.s_max_mid`). Coordinatewise
   `((1−u)p − uq)² ≤ p² + q²` for `u ∈ [0,1]` (`N.s_max_coord`) gives
   `‖vmap u h − vmap u h'‖² ≤ ‖h − h'‖²`. With the parallelogram identity for `A‖·‖²/2` this yields
   `obj(m) ≥ (obj(h) + obj(h'))/2 + ((A − C₀)/8)‖h − h'‖²`, for `ρ = ±1` alike. Both are maxima, so
   `obj(h) = obj(h') ≥ obj(m)`, hence `‖h − h'‖² = 0`; off `X` both vanish (`hbox`).

Only the first (Taylor) half of `MATaylorStmt` is used.

Main theorem `CritFPTAS.SCScores.N.s_max` (§11.3 convention, signature of `PlanSig.s_max`);
`N.s_max_proof` is the same theorem under the name requested by the prover task.

Reused: Mathlib `isCompact_univ_pi`, `IsCompact.prod`, `isCompact_Icc`, `isCompact_singleton`,
`IsCompact.exists_isMaxOn`, `isMaxOn_iff`, `ContinuousOn.log`, `Finset.sum_eq_zero_iff_of_nonneg`,
`add_eq_zero_iff_of_nonneg`, `fun_prop` (continuity of the polynomial); the pattern of
`SCObs.N.lr_foc` (box as `Set.univ.pi`, compactness, `exists_isMaxOn`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Coordinatewise contraction: `((1−x)a − xb)² ≤ a² + b²` for `x ∈ [0,1]`
(`(p²+q²)(a²+b²) − (pa+qb)² = (pb−qa)²` with `p = 1−x`, `q = −x`, and `(1−x)² + x² ≤ 1`). -/
theorem s_max_coord {x a b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ((1 - x) * a - x * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg ((1 - x) * b + x * a),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- `vmap u h ∈ cube X` for `u ∈ cube X`, `h ∈ hbox X`
(`v = (1−u)h₊ + u(1−h₋) ≥ 0` and `1 − v = (1−u)(1−h₊) + uh₋ ≥ 0`). -/
theorem s_max_vmap_mem {X : Finset ι} {u : ι → ℝ} (hu : u ∈ cube X) {h : ι → ℝ × ℝ}
    (hh : h ∈ hbox X) : vmap u h ∈ cube X := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := (hh i).1 hi
  obtain ⟨u0, u1⟩ := hu i hi
  simp only [vmap]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 u1) h1, mul_nonneg u0 (sub_nonneg.2 h4)]
  · nlinarith [mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 h2), mul_nonneg u0 h3]

/-- The box as a product set: `[0,1]²` on `X`, `{0}` off `X`. -/
theorem s_max_hbox_eq (X : Finset ι) :
    hbox X = Set.univ.pi
      (fun i => if i ∈ X then Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 else ({0} : Set (ℝ × ℝ))) := by
  ext h
  simp only [hbox, Set.mem_ofPred_eq, Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ X
  · rw [if_pos hi, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    exact ⟨fun H => ⟨⟨(H.1 hi).1, (H.1 hi).2.1⟩, (H.1 hi).2.2.1, (H.1 hi).2.2.2⟩,
      fun H => ⟨fun _ => ⟨H.1.1, H.1.2, H.2.1, H.2.2⟩, fun h' => absurd hi h'⟩⟩
  · rw [if_neg hi, Set.mem_singleton_iff]
    exact ⟨fun H => H.2 hi, fun H => ⟨fun h' => absurd h' hi, fun _ => H⟩⟩

/-- `hbox X` is compact. -/
theorem s_max_hbox_compact (X : Finset ι) : IsCompact (hbox X) := by
  rw [s_max_hbox_eq]
  refine isCompact_univ_pi fun i => ?_
  split_ifs
  · exact isCompact_Icc.prod isCompact_Icc
  · exact isCompact_singleton

/-- `0 ∈ hbox X`. -/
theorem s_max_zero_mem (X : Finset ι) : (0 : ι → ℝ × ℝ) ∈ hbox X := by
  intro i
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  simp

/-- `h ↦ F(vmap u h)` is continuous (a polynomial in the coordinates of `h`). -/
theorem s_max_cont (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) :
    Continuous (fun h : ι → ℝ × ℝ => maEval X c (vmap u h)) := by
  simp only [maEval, vmap]
  fun_prop

/-- The objective is continuous on the box. -/
theorem s_max_contOn {C₀ : ℝ} (X : Finset ι) (c : Finset ι → ℝ) (hB : MABounds X c C₀)
    (A ρ : ℝ) {u : ι → ℝ} (hu : u ∈ cube X) :
    ContinuousOn (fun h => sObj X c A ρ u h) (hbox X) := by
  have hF : ContinuousOn (fun h => Real.log (maEval X c (vmap u h))) (hbox X) :=
    (s_max_cont X c u).continuousOn.log fun h hh => (hB.1 _ (s_max_vmap_mem hu hh)).ne'
  have hQ : Continuous (fun h : ι → ℝ × ℝ => A / 2 * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2)) := by
    fun_prop
  simp only [sObj]
  exact (continuousOn_const.mul (hF.sub continuousOn_const)).sub hQ.continuousOn

/-- **Midpoint bound** from the Taylor half of `ma_taylor`: for `a, b` in the cube and `m` their
midpoint, `|f(a) + f(b) − 2f(m)| ≤ (C₀/4)‖a − b‖²`, `f = log F`. -/
theorem s_max_mid (H_ma_taylor : MATaylorStmt) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (X : Finset ι)
    (c : Finset ι → ℝ) (hB : MABounds X c C₀) {a b m : ι → ℝ} (ha : a ∈ cube X)
    (hb : b ∈ cube X) (hm : ∀ i, m i = (a i + b i) / 2) :
    |Real.log (maEval X c a) + Real.log (maEval X c b) - 2 * Real.log (maEval X c m)| ≤
      C₀ / 4 * ∑ i ∈ X, (a i - b i) ^ 2 := by
  have hmc : m ∈ cube X := fun i hi => by
    obtain ⟨a0, a1⟩ := ha i hi
    obtain ⟨b0, b1⟩ := hb i hi
    rw [hm i]
    constructor <;> linarith
  have Ta := (H_ma_taylor C₀ hC₀ X c hB m hmc a ha).1
  have Tb := (H_ma_taylor C₀ hC₀ X c hB m hmc b hb).1
  have hlin : ∑ i ∈ X, maZ X c m i * (a i - m i) + ∑ i ∈ X, maZ X c m i * (b i - m i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hm i]
    ring
  have hqa : ∑ i ∈ X, (a i - m i) ^ 2 = (1 / 4) * ∑ i ∈ X, (a i - b i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm i]
    ring
  have hqb : ∑ i ∈ X, (b i - m i) ^ 2 = (1 / 4) * ∑ i ∈ X, (a i - b i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm i]
    ring
  rw [hqa] at Ta
  rw [hqb] at Tb
  rw [abs_le] at Ta Tb ⊢
  obtain ⟨Ta1, Ta2⟩ := Ta
  obtain ⟨Tb1, Tb2⟩ := Tb
  constructor <;> linarith

/-- **Uniqueness**: two maximizers coincide (midpoint strong concavity, modulus `(A − C₀)/8`). -/
theorem s_max_unique (H_ma_taylor : MATaylorStmt) {C₀ A : ℝ} (hC₀ : 0 ≤ C₀)
    (hA : 2 * C₀ + 1 ≤ A) (X : Finset ι) (c : Finset ι → ℝ) (hB : MABounds X c C₀)
    {u : ι → ℝ} (hu : u ∈ cube X) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {h h' : ι → ℝ × ℝ}
    (hM : IsSMax X c A ρ u h) (hM' : IsSMax X c A ρ u h') : h' = h := by
  obtain ⟨hh, hmax⟩ := hM
  obtain ⟨hh', hmax'⟩ := hM'
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ι → ℝ × ℝ, (∀ i, (m i).1 = ((h i).1 + (h' i).1) / 2) ∧
      (∀ i, (m i).2 = ((h i).2 + (h' i).2) / 2) :=
    ⟨fun i => (((h i).1 + (h' i).1) / 2, ((h i).2 + (h' i).2) / 2), fun _ => rfl, fun _ => rfl⟩
  have hmb : m ∈ hbox X := by
    intro i
    constructor
    · intro hi
      obtain ⟨a1, a2, a3, a4⟩ := (hh i).1 hi
      obtain ⟨b1, b2, b3, b4⟩ := (hh' i).1 hi
      rw [hm1 i, hm2 i]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro hi
      have e1 := (hh i).2 hi
      have e2 := (hh' i).2 hi
      refine Prod.ext ?_ ?_
      · rw [hm1 i, e1, e2]; simp
      · rw [hm2 i, e1, e2]; simp
  have hv : ∀ i, vmap u m i = (vmap u h i + vmap u h' i) / 2 := fun i => by
    simp only [vmap, hm1 i, hm2 i]
    ring
  have hmid := s_max_mid H_ma_taylor hC₀ X c hB (s_max_vmap_mem hu hh) (s_max_vmap_mem hu hh') hv
  -- the squared distance `D = ‖h − h'‖²` and the parallelogram identity
  set D := ∑ i ∈ X, (((h i).1 - (h' i).1) ^ 2 + ((h i).2 - (h' i).2) ^ 2) with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => by positivity
  have hQm : ∑ i ∈ X, ((m i).1 ^ 2 + (m i).2 ^ 2) =
      (∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) + ∑ i ∈ X, ((h' i).1 ^ 2 + (h' i).2 ^ 2)) / 2 -
        D / 4 := by
    rw [hD, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm1 i, hm2 i]
    ring
  -- `‖vmap u h − vmap u h'‖² ≤ ‖h − h'‖²`
  have hE : ∑ i ∈ X, (vmap u h i - vmap u h' i) ^ 2 ≤ D := by
    rw [hD]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨u0, u1⟩ := hu i hi
    have e : vmap u h i - vmap u h' i =
        (1 - u i) * ((h i).1 - (h' i).1) - u i * ((h i).2 - (h' i).2) := by
      simp only [vmap]; ring
    rw [e]
    exact s_max_coord u0 u1
  have hCE := mul_le_mul_of_nonneg_left hE hC₀
  -- the signed midpoint bound, for `ρ = ±1`
  have hρT : ρ * (Real.log (maEval X c (vmap u h)) + Real.log (maEval X c (vmap u h')) -
      2 * Real.log (maEval X c (vmap u m))) ≤
        C₀ / 4 * ∑ i ∈ X, (vmap u h i - vmap u h' i) ^ 2 := by
    rw [abs_le] at hmid
    rcases hρ with rfl | rfl
    · linarith [hmid.2]
    · linarith [hmid.1]
  have o1 := hmax m hmb
  have o2 := hmax h' hh'
  have o3 := hmax' h hh
  simp only [sObj] at o1 o2 o3
  rw [hQm] at o1
  have key : (A - C₀) * D ≤ 0 := by linarith
  have hAC : 0 < A - C₀ := by linarith
  have hDz : D = 0 := le_antisymm (by nlinarith) hD0
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => by positivity : ∀ i ∈ X,
      0 ≤ ((h i).1 - (h' i).1) ^ 2 + ((h i).2 - (h' i).2) ^ 2)).1 hDz
  funext i
  by_cases hi : i ∈ X
  · have h0 := hterm i hi
    obtain ⟨p1, p2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
    have q1 : (h i).1 = (h' i).1 := sub_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 p1)
    have q2 : (h i).2 = (h' i).2 := sub_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 p2)
    exact Prod.ext q1.symm q2.symm
  · rw [(hh i).2 hi, (hh' i).2 hi]

/-- **s_max** (frozen `SMaxStmt`, from `H_ma_taylor : MATaylorStmt`). scores.md: "By the Hessian
bound each objective is strongly concave, so the maximizing `h^ρ` is unique." -/
theorem s_max (H_ma_taylor : _root_.CritFPTAS.SCScores.MATaylorStmt) : SMaxStmt := by
  intro C₀ A hC₀ hA ι _ _ X c hB u hu ρ hρ
  obtain ⟨h, hh, hmax⟩ := (s_max_hbox_compact X).exists_isMaxOn ⟨0, s_max_zero_mem X⟩
    (s_max_contOn X c hB A ρ hu)
  refine ⟨h, ⟨hh, fun h' hh' => isMaxOn_iff.1 hmax h' hh'⟩, ?_⟩
  intro h' hM'
  exact s_max_unique H_ma_taylor hC₀ hA X c hB hu hρ ⟨hh, fun h' hh' => isMaxOn_iff.1 hmax h' hh'⟩
    hM'

/-- The same theorem under the name requested by the prover task. -/
theorem s_max_proof (H_ma_taylor : _root_.CritFPTAS.SCScores.MATaylorStmt) : SMaxStmt :=
  s_max H_ma_taylor

end CritFPTAS.SCScores.N
