import CritFPTAS.SCInterpBasic

/-!
# SC-INTERP node `disk_id`: Fourier / Efron–Stein identity for the endpoint disk

Proves frozen `SCInterp.N.disk_id` (`SCInterpNodes.lean:62`, `DiskIdStmt`, `interpolation.md:127–131`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

section helpers

variable {ι : Type*} [DecidableEq ι]

/-- Centered Bernoulli bit `M_i - ρ_i` on `U`. -/
private def deltaU (ρ : ι → ℝ) (U : Finset ι) (i : ι) : ℝ :=
  SCScores.indL U i - ρ i

/-- Centered product character `∏_{i ∈ S} (M_i - ρ_i)`. -/
private def chiU (ρ : ι → ℝ) (S U : Finset ι) : ℝ :=
  ∏ i ∈ S, deltaU ρ U i

/-- Product of Bernoulli variances `∏_{i ∈ S} ρ_i (1 - ρ_i)`. -/
private def varProd (ρ : ι → ℝ) (S : Finset ι) : ℝ :=
  ∏ i ∈ S, (ρ i * (1 - ρ i))

/-- Mean vector: `ρ` on `Y` and `u₀` outside `Y`. -/
private def uBar (Y : Finset ι) (u₀ ρ : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ Y then ρ i else u₀ i

/-- Expectation of a product function under `SCScores.bernExp`. -/
private lemma bernExp_prod (Y : Finset ι) (ρ a b : ι → ℝ) :
    SCScores.bernExp Y ρ (fun U => ∏ i ∈ Y, if i ∈ U then a i else b i) =
      ∏ i ∈ Y, (ρ i * a i + (1 - ρ i) * b i) := by
  unfold SCScores.bernExp SCScores.bernW
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUY : U ⊆ Y := Finset.mem_powerset.1 hU
  have hsplit : (∏ i ∈ Y, if i ∈ U then a i else b i) =
      (∏ i ∈ U, a i) * ∏ i ∈ Y \ U, b i := by
    rw [← Finset.prod_sdiff hUY, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => if_pos hi
    · exact Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_sdiff.1 hi).2
  dsimp only
  rw [hsplit, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- Orthogonality of centered Bernoulli characters `chiU` under `SCScores.bernExp`. -/
private lemma bernExp_chi_mul (Y : Finset ι) (ρ : ι → ℝ)
    {S S' : Finset ι} (hSY : S ⊆ Y) (hS'Y : S' ⊆ Y) :
    SCScores.bernExp Y ρ (fun U => chiU ρ S U * chiU ρ S' U) =
      if S = S' then varProd ρ S else 0 := by
  have hfac : ∀ U : Finset ι,
      chiU ρ S U * chiU ρ S' U =
        ∏ i ∈ Y, if i ∈ U then
          (if i ∈ S then 1 - ρ i else 1) * (if i ∈ S' then 1 - ρ i else 1)
        else
          (if i ∈ S then -ρ i else 1) * (if i ∈ S' then -ρ i else 1) := by
    intro U
    have h1 : chiU ρ S U = ∏ i ∈ Y, if i ∈ S then deltaU ρ U i else 1 := by
      unfold chiU
      rw [← Finset.prod_subset hSY (fun i _ hiS => if_neg hiS)]
      exact Finset.prod_congr rfl fun i hi => (if_pos hi).symm
    have h2 : chiU ρ S' U = ∏ i ∈ Y, if i ∈ S' then deltaU ρ U i else 1 := by
      unfold chiU
      rw [← Finset.prod_subset hS'Y (fun i _ hiS => if_neg hiS)]
      exact Finset.prod_congr rfl fun i hi => (if_pos hi).symm
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold deltaU SCScores.indL
    by_cases hiU : i ∈ U <;> simp [hiU]
  simp_rw [hfac]
  rw [bernExp_prod]
  by_cases hEq : S = S'
  · subst hEq
    rw [if_pos rfl]
    have hterm : ∀ i ∈ Y,
        ρ i * ((if i ∈ S then 1 - ρ i else 1) * (if i ∈ S then 1 - ρ i else 1)) +
          (1 - ρ i) * ((if i ∈ S then -ρ i else 1) * (if i ∈ S then -ρ i else 1)) =
          if i ∈ S then ρ i * (1 - ρ i) else 1 := by
      intro i _
      by_cases hi : i ∈ S
      · simp [hi]; ring
      · simp [hi]
    rw [Finset.prod_congr rfl hterm]
    unfold varProd
    rw [← Finset.prod_subset hSY (fun i _ hiS => if_neg hiS)]
    exact Finset.prod_congr rfl fun i hi => if_pos hi
  · rw [if_neg hEq]
    have hne : ∃ i, (i ∈ S ∧ i ∉ S') ∨ (i ∉ S ∧ i ∈ S') := by
      by_contra h
      push Not at h
      apply hEq
      ext i
      exact ⟨(h i).1, fun hi' => by_contra fun hi => (h i).2 hi hi'⟩
    obtain ⟨i, hi⟩ := hne
    rcases hi with ⟨hiS, hiS'⟩ | ⟨hiS, hiS'⟩
    · refine Finset.prod_eq_zero (hSY hiS) ?_
      simp [hiS, hiS']
      ring
    · refine Finset.prod_eq_zero (hS'Y hiS') ?_
      simp [hiS, hiS']
      ring

/-- Multiaffine Taylor expansion of `maEvalC` around `uBar` along `Y`. -/
private lemma maEvalC_expand (X Y : Finset ι) (c : Finset ι → ℝ)
    (u₀ ρ : ι → ℝ) (y : ℂ) (U : Finset ι) :
    maEvalC X c (fun i => if i ∈ Y then (ρ i : ℂ) + y * ((deltaU ρ U i : ℝ) : ℂ) else (u₀ i : ℂ)) =
      ∑ S ∈ Y.powerset, y ^ S.card * ((SCScores.maDer X c S (uBar Y u₀ ρ) * chiU ρ S U : ℝ) : ℂ) := by
  unfold maEvalC
  set f : ι → ℂ := fun i => if i ∈ Y then y * ((deltaU ρ U i : ℝ) : ℂ) else 0
  set g : ι → ℂ := fun i => (uBar Y u₀ ρ i : ℂ)
  have hpoint : ∀ E ∈ X.powerset,
      ∏ i ∈ E, (if i ∈ Y then (ρ i : ℂ) + y * ((deltaU ρ U i : ℝ) : ℂ) else (u₀ i : ℂ)) =
        ∑ S ∈ Y.powerset, if S ⊆ E then
          y ^ S.card * ((chiU ρ S U : ℝ) : ℂ) * ∏ i ∈ E \ S, g i
        else 0 := by
    intro E _
    have harg : (∏ i ∈ E, (if i ∈ Y then (ρ i : ℂ) + y * ((deltaU ρ U i : ℝ) : ℂ) else (u₀ i : ℂ))) =
        ∏ i ∈ E, (f i + g i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [f, g, uBar]
      by_cases hi : i ∈ Y <;> simp [hi, add_comm]
    rw [harg, Finset.prod_add]
    have hzero : ∀ S ∈ E.powerset, ¬ S ⊆ Y → (∏ i ∈ S, f i) * ∏ i ∈ E \ S, g i = 0 := by
      intro S _ hSY
      obtain ⟨i, hiS, hiY⟩ := Finset.not_subset.1 hSY
      rw [Finset.prod_eq_zero hiS (by simp [f, hiY]), zero_mul]
    rw [← Finset.sum_filter_of_ne (p := fun S => S ⊆ Y) (fun S hS hne => by
      by_contra hSY; exact hne (hzero S hS hSY))]
    have hfilt : E.powerset.filter (fun S => S ⊆ Y) = Y.powerset.filter (fun S => S ⊆ E) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSY : S ⊆ Y := Finset.mem_powerset.1 hS
    split_ifs with hSE
    · congr 1
      have hpf : ∏ i ∈ S, f i = ∏ i ∈ S, (y * ((deltaU ρ U i : ℝ) : ℂ)) :=
        Finset.prod_congr rfl fun i hi => by simp [f, hSY hi]
      rw [hpf, Finset.prod_mul_distrib, Finset.prod_const]
      unfold chiU
      push_cast
      rfl
    · rfl
  calc ∑ E ∈ X.powerset, (c E : ℂ) *
          ∏ i ∈ E, (if i ∈ Y then (ρ i : ℂ) + y * ((deltaU ρ U i : ℝ) : ℂ) else (u₀ i : ℂ))
      = ∑ E ∈ X.powerset, ∑ S ∈ Y.powerset, if S ⊆ E then
          y ^ S.card * (((c E * ∏ i ∈ E \ S, uBar Y u₀ ρ i) * chiU ρ S U : ℝ) : ℂ)
        else 0 := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [hpoint E hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs
        · dsimp [g]
          push_cast
          ring
        · simp
    _ = ∑ S ∈ Y.powerset, ∑ E ∈ X.powerset, if S ⊆ E then
          y ^ S.card * (((c E * ∏ i ∈ E \ S, uBar Y u₀ ρ i) * chiU ρ S U : ℝ) : ℂ)
        else 0 := Finset.sum_comm
    _ = ∑ S ∈ Y.powerset, y ^ S.card * ((SCScores.maDer X c S (uBar Y u₀ ρ) * chiU ρ S U : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter]
        unfold SCScores.maDer
        push_cast
        rw [Finset.sum_mul, Finset.mul_sum]

/-- Multiaffine Taylor expansion of `SCScores.maDer X c D` around `uBar` along `Y \ D`. -/
private lemma maDer_expand (X Y : Finset ι) (c : Finset ι → ℝ)
    (u₀ ρ : ι → ℝ) (D : Finset ι) (U : Finset ι) :
    SCScores.maDer X c D (fun i => if i ∈ Y then SCScores.indL U i else u₀ i) =
      ∑ T ∈ (Y \ D).powerset, SCScores.maDer X c (D ∪ T) (uBar Y u₀ ρ) * chiU ρ T U := by
  unfold SCScores.maDer
  set f : ι → ℝ := fun i => if i ∈ Y then deltaU ρ U i else 0
  set g : ι → ℝ := uBar Y u₀ ρ
  have hpoint : ∀ E ∈ X.powerset.filter (fun E => D ⊆ E),
      ∏ i ∈ E \ D, (if i ∈ Y then SCScores.indL U i else u₀ i) =
        ∑ T ∈ (Y \ D).powerset, if T ⊆ E then
          chiU ρ T U * ∏ i ∈ E \ (D ∪ T), g i
        else 0 := by
    intro E hE
    have hDE : D ⊆ E := (Finset.mem_filter.1 hE).2
    have harg : (∏ i ∈ E \ D, (if i ∈ Y then SCScores.indL U i else u₀ i)) =
        ∏ i ∈ E \ D, (f i + g i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [f, g, uBar, deltaU]
      by_cases hi : i ∈ Y <;> simp [hi]
    rw [harg, Finset.prod_add]
    have hzero : ∀ T ∈ (E \ D).powerset, ¬ T ⊆ Y → (∏ i ∈ T, f i) * ∏ i ∈ (E \ D) \ T, g i = 0 := by
      intro T _ hTY
      obtain ⟨i, hiT, hiY⟩ := Finset.not_subset.1 hTY
      rw [Finset.prod_eq_zero hiT (by simp [f, hiY]), zero_mul]
    rw [← Finset.sum_filter_of_ne (p := fun T => T ⊆ Y) (fun T hT hne => by
      by_contra hTY; exact hne (hzero T hT hTY))]
    have hfilt : (E \ D).powerset.filter (fun T => T ⊆ Y) =
        (Y \ D).powerset.filter (fun T => T ⊆ E) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
      tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTYD : T ⊆ Y \ D := Finset.mem_powerset.1 hT
    have hTY : T ⊆ Y := hTYD.trans Finset.sdiff_subset
    split_ifs with hTE
    · have hpf : ∏ i ∈ T, f i = chiU ρ T U := by
        unfold chiU
        exact Finset.prod_congr rfl fun i hi => by simp [f, hTY hi]
      have hsdiff : (E \ D) \ T = E \ (D ∪ T) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [hpf, hsdiff]
    · rfl
  calc ∑ E ∈ X.powerset.filter (fun E => D ⊆ E),
          c E * ∏ i ∈ E \ D, (if i ∈ Y then SCScores.indL U i else u₀ i)
      = ∑ E ∈ X.powerset.filter (fun E => D ⊆ E), ∑ T ∈ (Y \ D).powerset, if T ⊆ E then
          (c E * ∏ i ∈ E \ (D ∪ T), g i) * chiU ρ T U
        else 0 := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [hpoint E hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        split_ifs <;> ring
    _ = ∑ T ∈ (Y \ D).powerset, ∑ E ∈ X.powerset.filter (fun E => D ⊆ E), if T ⊆ E then
          (c E * ∏ i ∈ E \ (D ∪ T), g i) * chiU ρ T U
        else 0 := Finset.sum_comm
    _ = ∑ T ∈ (Y \ D).powerset,
          (∑ E ∈ X.powerset.filter (fun E => D ∪ T ⊆ E), c E * ∏ i ∈ E \ (D ∪ T), g i) *
            chiU ρ T U := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter, Finset.filter_filter]
        have hfilt : (X.powerset.filter (fun E => D ⊆ E ∧ T ⊆ E)) =
            X.powerset.filter (fun E => D ∪ T ⊆ E) := by
          ext E
          simp only [Finset.mem_filter, Finset.union_subset_iff]
        rw [hfilt, Finset.sum_mul]

/-- Exact diagonal Fourier expansion of the left-hand side of `DiskIdStmt`. -/
private lemma bernExp_lhs (X Y : Finset ι) (c : Finset ι → ℝ)
    (u₀ ρ : ι → ℝ) (y : ℂ) :
    SCScores.bernExp Y ρ (fun U => ‖maEvalC X c (fun i => if i ∈ Y then
        (ρ i : ℂ) + y * ((SCScores.indL U i - ρ i : ℝ) : ℂ) else (u₀ i : ℂ))‖ ^ 2) =
      ∑ S ∈ Y.powerset, (‖y‖ ^ 2) ^ S.card * SCScores.maDer X c S (uBar Y u₀ ρ) ^ 2 * varProd ρ S := by
  set a : Finset ι → ℝ := fun S => SCScores.maDer X c S (uBar Y u₀ ρ)
  have hnorm : ∀ U : Finset ι,
      ‖maEvalC X c (fun i => if i ∈ Y then
        (ρ i : ℂ) + y * ((SCScores.indL U i - ρ i : ℝ) : ℂ) else (u₀ i : ℂ))‖ ^ 2 =
        ∑ S ∈ Y.powerset, ∑ S' ∈ Y.powerset,
          ((y ^ S.card * (starRingEnd ℂ y) ^ S'.card).re * (a S * a S')) *
            (chiU ρ S U * chiU ρ S' U) := by
    intro U
    have hexp : maEvalC X c (fun i => if i ∈ Y then
        (ρ i : ℂ) + y * ((SCScores.indL U i - ρ i : ℝ) : ℂ) else (u₀ i : ℂ)) =
        ∑ S ∈ Y.powerset, y ^ S.card * ((a S * chiU ρ S U : ℝ) : ℂ) :=
      maEvalC_expand X Y c u₀ ρ y U
    rw [← Complex.normSq_eq_norm_sq, hexp]
    have hre : ∀ z : ℂ, Complex.normSq z = (z * starRingEnd ℂ z).re := fun z => by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [hre, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    have hconj : starRingEnd ℂ (y ^ S'.card * ((a S' * chiU ρ S' U : ℝ) : ℂ)) =
        (starRingEnd ℂ y) ^ S'.card * ((a S' * chiU ρ S' U : ℝ) : ℂ) := by
      rw [map_mul, map_pow, Complex.conj_ofReal]
    rw [hconj]
    have hmul : y ^ S.card * ((a S * chiU ρ S U : ℝ) : ℂ) *
        ((starRingEnd ℂ y) ^ S'.card * ((a S' * chiU ρ S' U : ℝ) : ℂ)) =
        (y ^ S.card * (starRingEnd ℂ y) ^ S'.card) *
          (((a S * a S') * (chiU ρ S U * chiU ρ S' U) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hnorm]
  unfold SCScores.bernExp
  have hswap :
      ∑ U ∈ Y.powerset, SCScores.bernW Y ρ U *
        ∑ S ∈ Y.powerset, ∑ S' ∈ Y.powerset,
          ((y ^ S.card * (starRingEnd ℂ y) ^ S'.card).re * (a S * a S')) *
            (chiU ρ S U * chiU ρ S' U) =
      ∑ S ∈ Y.powerset, ∑ S' ∈ Y.powerset,
        ((y ^ S.card * (starRingEnd ℂ y) ^ S'.card).re * (a S * a S')) *
          SCScores.bernExp Y ρ (fun U => chiU ρ S U * chiU ρ S' U) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S' _ => ?_
    unfold SCScores.bernExp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSY : S ⊆ Y := Finset.mem_powerset.1 hS
  have hinner : ∑ S' ∈ Y.powerset,
      ((y ^ S.card * (starRingEnd ℂ y) ^ S'.card).re * (a S * a S')) *
        SCScores.bernExp Y ρ (fun U => chiU ρ S U * chiU ρ S' U) =
      ((y ^ S.card * (starRingEnd ℂ y) ^ S.card).re * (a S * a S)) * varProd ρ S := by
    have hcongr : ∑ S' ∈ Y.powerset,
        ((y ^ S.card * (starRingEnd ℂ y) ^ S'.card).re * (a S * a S')) *
          SCScores.bernExp Y ρ (fun U => chiU ρ S U * chiU ρ S' U) =
        ∑ S' ∈ Y.powerset, if S = S' then
          ((y ^ S.card * (starRingEnd ℂ y) ^ S'.card).re * (a S * a S')) * varProd ρ S
        else 0 := by
      refine Finset.sum_congr rfl fun S' hS' => ?_
      rw [bernExp_chi_mul Y ρ hSY (Finset.mem_powerset.1 hS')]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq, if_pos hS]
  rw [hinner]
  have hyy : (y ^ S.card * (starRingEnd ℂ y) ^ S.card).re = (‖y‖ ^ 2) ^ S.card := by
    rw [← mul_pow, Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hyy, ← sq]

/-- Exact diagonal expansion of the right-hand side of `DiskIdStmt`. -/
private lemma bernExp_rhs (X Y : Finset ι) (c : Finset ι → ℝ)
    (u₀ ρ : ι → ℝ) (r : ℝ) :
    SCScores.bernExp Y ρ (fun U => ∑ D ∈ Y.powerset, r ^ D.card *
        SCScores.maDer X c D (fun i => if i ∈ Y then SCScores.indL U i else u₀ i) ^ 2) =
      ∑ S ∈ Y.powerset, SCScores.maDer X c S (uBar Y u₀ ρ) ^ 2 *
        ∏ i ∈ S, (r + ρ i * (1 - ρ i)) := by
  set a : Finset ι → ℝ := fun S => SCScores.maDer X c S (uBar Y u₀ ρ)
  have hlin :
      SCScores.bernExp Y ρ (fun U => ∑ D ∈ Y.powerset, r ^ D.card *
          SCScores.maDer X c D (fun i => if i ∈ Y then SCScores.indL U i else u₀ i) ^ 2) =
      ∑ D ∈ Y.powerset, r ^ D.card *
        SCScores.bernExp Y ρ (fun U =>
          SCScores.maDer X c D (fun i => if i ∈ Y then SCScores.indL U i else u₀ i) ^ 2) := by
    unfold SCScores.bernExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    refine Finset.sum_congr rfl fun U _ => ?_
    ring
  rw [hlin]
  have hderSq : ∀ D ∈ Y.powerset,
      SCScores.bernExp Y ρ (fun U =>
        SCScores.maDer X c D (fun i => if i ∈ Y then SCScores.indL U i else u₀ i) ^ 2) =
      ∑ T ∈ (Y \ D).powerset, a (D ∪ T) ^ 2 * varProd ρ T := by
    intro D _hD
    have hsq : ∀ U : Finset ι,
        SCScores.maDer X c D (fun i => if i ∈ Y then SCScores.indL U i else u₀ i) ^ 2 =
        ∑ T ∈ (Y \ D).powerset, ∑ T' ∈ (Y \ D).powerset,
          (a (D ∪ T) * a (D ∪ T')) * (chiU ρ T U * chiU ρ T' U) := by
      intro U
      rw [maDer_expand X Y c u₀ ρ D U, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun T' _ => ?_
      ring
    simp_rw [hsq]
    unfold SCScores.bernExp
    have hswap :
        ∑ U ∈ Y.powerset, SCScores.bernW Y ρ U *
          ∑ T ∈ (Y \ D).powerset, ∑ T' ∈ (Y \ D).powerset,
            (a (D ∪ T) * a (D ∪ T')) * (chiU ρ T U * chiU ρ T' U) =
        ∑ T ∈ (Y \ D).powerset, ∑ T' ∈ (Y \ D).powerset,
          (a (D ∪ T) * a (D ∪ T')) *
            SCScores.bernExp Y ρ (fun U => chiU ρ T U * chiU ρ T' U) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T' _ => ?_
      unfold SCScores.bernExp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      ring
    rw [hswap]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTY : T ⊆ Y := (Finset.mem_powerset.1 hT).trans Finset.sdiff_subset
    have hcongr : ∑ T' ∈ (Y \ D).powerset,
        (a (D ∪ T) * a (D ∪ T')) *
          SCScores.bernExp Y ρ (fun U => chiU ρ T U * chiU ρ T' U) =
        ∑ T' ∈ (Y \ D).powerset, if T = T' then
          (a (D ∪ T) * a (D ∪ T')) * varProd ρ T
        else 0 := by
      refine Finset.sum_congr rfl fun T' hT' => ?_
      have hT'Y : T' ⊆ Y := (Finset.mem_powerset.1 hT').trans Finset.sdiff_subset
      rw [bernExp_chi_mul Y ρ hTY hT'Y]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq, if_pos hT, ← sq]
  have hstep1 :
      ∑ D ∈ Y.powerset, r ^ D.card *
        SCScores.bernExp Y ρ (fun U =>
          SCScores.maDer X c D (fun i => if i ∈ Y then SCScores.indL U i else u₀ i) ^ 2) =
      ∑ D ∈ Y.powerset, ∑ T ∈ (Y \ D).powerset,
        r ^ D.card * (a (D ∪ T) ^ 2 * varProd ρ T) := by
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [hderSq D hD, Finset.mul_sum]
  rw [hstep1]
  have hbij :
      ∑ D ∈ Y.powerset, ∑ T ∈ (Y \ D).powerset,
        r ^ D.card * (a (D ∪ T) ^ 2 * varProd ρ T) =
      ∑ S ∈ Y.powerset, ∑ D ∈ S.powerset,
        r ^ D.card * (a S ^ 2 * varProd ρ (S \ D)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ _ : Finset ι, Finset ι => (⟨p.1 ∪ p.2, p.1⟩ : Σ _ : Finset ι, Finset ι))
      (fun q : Σ _ : Finset ι, Finset ι => (⟨q.2, q.1 \ q.2⟩ : Σ _ : Finset ι, Finset ι))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨D, T⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      exact ⟨Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · rintro ⟨S, D⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hq ⊢
      exact ⟨hq.2.trans hq.1, Finset.sdiff_subset_sdiff hq.1 Subset.rfl⟩
    · rintro ⟨D, T⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have hdisj : Disjoint D T :=
        Finset.disjoint_left.2 fun x hxD hxT => (Finset.mem_sdiff.1 (hp.2 hxT)).2 hxD
      ext1
      · rfl
      · simp [Finset.union_sdiff_cancel_left hdisj]
    · rintro ⟨S, D⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
      ext1
      · exact Finset.union_sdiff_of_subset hq.2
      · rfl
    · rintro ⟨D, T⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      have hdisj : Disjoint D T :=
        Finset.disjoint_left.2 fun x hxD hxT => (Finset.mem_sdiff.1 (hp.2 hxT)).2 hxD
      simp [Finset.union_sdiff_cancel_left hdisj]
  rw [hbij]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  unfold varProd
  rw [Finset.prod_const]
  ring

end helpers

section node

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[DISK-ID]** (`SCInterpNodes.lean:62`, `interpolation.md:127–131`). -/
theorem disk_id_proof : DiskIdStmt := by
  intro ι _ X Y c u₀ ρ _hYX hρ r y hr hy
  rw [bernExp_lhs X Y c u₀ ρ y, bernExp_rhs X Y c u₀ ρ r]
  refine Finset.sum_le_sum fun S hS => ?_
  have hSY : S ⊆ Y := Finset.mem_powerset.1 hS
  have hL : (‖y‖ ^ 2) ^ S.card * SCScores.maDer X c S (uBar Y u₀ ρ) ^ 2 * varProd ρ S =
      SCScores.maDer X c S (uBar Y u₀ ρ) ^ 2 * ∏ i ∈ S, (‖y‖ ^ 2 * (ρ i * (1 - ρ i))) := by
    unfold varProd
    conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  rw [hL]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
  · obtain ⟨h0, h1⟩ := hρ i (hSY hi)
    exact mul_nonneg (sq_nonneg _) (mul_nonneg h0 (by linarith))
  · obtain ⟨h0, h1⟩ := hρ i (hSY hi)
    have hv0 : 0 ≤ ρ i * (1 - ρ i) := mul_nonneg h0 (by linarith)
    have hv1 : ρ i * (1 - ρ i) ≤ 1 := by nlinarith
    have hstep : ‖y‖ ^ 2 * (ρ i * (1 - ρ i)) ≤ (1 + r) * (ρ i * (1 - ρ i)) :=
      mul_le_mul_of_nonneg_right hy hv0
    nlinarith

end node

end N
end SCInterp
end CritFPTAS
