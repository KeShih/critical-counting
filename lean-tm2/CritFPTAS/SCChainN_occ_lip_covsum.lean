import CritFPTAS.SCChainDefs
import CritFPTAS.scclkrowsFinal
import CritFPTAS.SCObsN_o4_first
import CritFPTAS.SCScoresN_lab_hess_row

/-!
Node `occ_lip_covsum` (`SCChainNodes.lean:87`, `proof/chain.md:113–114`): one-site telescoping plus `SCClkRows.covsum` at radius `0`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open AH Finset

section occLipHelpers

/-- Copy of the private `hcOcc_update_sub_le` (`SCInterpN_i4_soft.lean:1094`), not importable. -/
theorem occLip_hcOcc_update_sub_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) (T : Finset V) {x y : V}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |SCClock.hcOcc G (Function.update b y t₁) T x -
      SCClock.hcOcc G (Function.update b y t₂) T x| ≤
    |t₁ - t₂| * b x *
      |SCClkRows.ncov G (Function.update b y (min t₁ t₂)) T x y| := by
  let bt : ℝ → V → ℝ := fun t => Function.update b y t
  have hbt_nn : ∀ t, 0 ≤ t → ∀ v, 0 ≤ bt t v := fun t ht v => by
    by_cases hv : v = y
    · subst hv; simpa [bt] using ht
    · simpa [bt, hv] using hb v
  let Z0 := SCClock.Zw G b (T.erase y)
  let Z1 := SCClock.Zw G b (delN G T y)
  let Zx0 := SCClock.Zw G b ((delN G T x).erase y)
  let Zx1 := if G.Adj x y then (0 : ℝ) else SCClock.Zw G b (delN G (delN G T x) y)
  have hZ0_pos : 0 < Z0 := SCClock.Zw_pos (G := G) hb _
  have hZ1_pos : 0 < Z1 := SCClock.Zw_pos (G := G) hb _
  have hZw_eq : ∀ t, SCClock.Zw G (bt t) T = Z0 + t * Z1 := by
    intro t
    rw [SCClock.Zw_delete (bt t) hy]
    have h1 : SCClock.Zw G (bt t) (T.erase y) = Z0 :=
      SCClock.Zw_congr fun v hv => Function.update_of_ne (mem_erase.1 hv).1 t b
    have h2 : SCClock.Zw G (bt t) (delN G T y) = Z1 :=
      SCClock.Zw_congr fun v hv => by
        have hv' : v ≠ y := by unfold delN at hv; exact (mem_erase.1 (mem_filter.1 hv).1).1
        exact Function.update_of_ne hv' t b
    have hself : bt t y = t := Function.update_self y t b
    rw [h1, h2, hself]
  have hZwx_eq : ∀ t, SCClock.Zw G (bt t) (delN G T x) = Zx0 + t * Zx1 := by
    intro t
    by_cases hadj : G.Adj x y
    · have hy_not : y ∉ delN G T x := by
        unfold delN; rw [mem_filter]; intro h; exact h.2 hadj
      have her : (delN G T x).erase y = delN G T x := Finset.erase_eq_of_notMem hy_not
      simp only [Zx0, Zx1, hadj, if_true, mul_zero, add_zero, her]
      exact SCClock.Zw_congr fun v hv =>
        Function.update_of_ne (fun h : v = y => hy_not (h ▸ hv)) t b
    · have hy_mem : y ∈ delN G T x := by
        unfold delN; rw [mem_filter, mem_erase]; exact ⟨⟨hxy.symm, hy⟩, hadj⟩
      rw [SCClock.Zw_delete (bt t) hy_mem]
      have h1 : SCClock.Zw G (bt t) ((delN G T x).erase y) = Zx0 :=
        SCClock.Zw_congr fun v hv => Function.update_of_ne (mem_erase.1 hv).1 t b
      have h2 : SCClock.Zw G (bt t) (delN G (delN G T x) y) =
          SCClock.Zw G b (delN G (delN G T x) y) :=
        SCClock.Zw_congr fun v hv => by
          have hv' : v ≠ y := by unfold delN at hv; exact (mem_erase.1 (mem_filter.1 hv).1).1
          exact Function.update_of_ne hv' t b
      have hself : bt t y = t := Function.update_self y t b
      simp only [Zx1, hadj, if_false, h1, h2, hself]
  have hZwy_eq : ∀ t, SCClock.Zw G (bt t) (delN G T y) = Z1 := fun t =>
    SCClock.Zw_congr fun v hv => by
      have hv' : v ≠ y := by unfold delN at hv; exact (mem_erase.1 (mem_filter.1 hv).1).1
      exact Function.update_of_ne hv' t b
  have hZwxy_eq : ∀ t, (if G.Adj x y then (0 : ℝ) else
      SCClock.Zw G (bt t) (delN G (delN G T x) y)) = Zx1 := by
    intro t
    by_cases hadj : G.Adj x y
    · simp [Zx1, hadj]
    · simp only [Zx1, hadj, if_false]
      exact SCClock.Zw_congr fun v hv => by
        have hv' : v ≠ y := by unfold delN at hv; exact (mem_erase.1 (mem_filter.1 hv).1).1
        exact Function.update_of_ne hv' t b
  have hocc_eq : ∀ t, 0 ≤ t →
      SCClock.hcOcc G (bt t) T x = b x * (Zx0 + t * Zx1) / (Z0 + t * Z1) := by
    intro t ht
    have hbx : bt t x = b x := Function.update_of_ne hxy t b
    rw [SCClock.hcOcc_eq (hbt_nn t ht) hx, hZwx_eq t, hZw_eq t, hbx]
  set tm := min t₁ t₂ with htmdef
  have htm : 0 ≤ tm := le_min ht₁ ht₂
  have hncov_eq : SCClkRows.ncov G (bt tm) T x y =
      (Zx1 * Z0 - Zx0 * Z1) / (Z0 + tm * Z1) ^ 2 := by
    unfold SCClkRows.ncov
    rw [if_pos ⟨hx, hy, hxy⟩, hZwxy_eq tm, hZw_eq tm, hZwx_eq tm, hZwy_eq tm]
    congr 1; ring
  have hD1 : 0 < Z0 + t₁ * Z1 := by positivity
  have hD2 : 0 < Z0 + t₂ * Z1 := by positivity
  have hDm : 0 < Z0 + tm * Z1 := by positivity
  have hdiff : SCClock.hcOcc G (bt t₁) T x - SCClock.hcOcc G (bt t₂) T x =
      (t₁ - t₂) * b x * ((Zx1 * Z0 - Zx0 * Z1) / ((Z0 + t₁ * Z1) * (Z0 + t₂ * Z1))) := by
    rw [hocc_eq t₁ ht₁, hocc_eq t₂ ht₂]
    field_simp; ring
  rw [hdiff, hncov_eq, abs_mul, abs_mul, abs_of_nonneg (hb x), abs_div, abs_div,
    abs_of_pos (mul_pos hD1 hD2), abs_of_pos (sq_pos_of_pos hDm)]
  have hden : (Z0 + tm * Z1) ^ 2 ≤ (Z0 + t₁ * Z1) * (Z0 + t₂ * Z1) := by
    have h1 : Z0 + tm * Z1 ≤ Z0 + t₁ * Z1 := by nlinarith [min_le_left t₁ t₂]
    have h2 : Z0 + tm * Z1 ≤ Z0 + t₂ * Z1 := by nlinarith [min_le_right t₁ t₂]
    nlinarith
  have hfrac : |Zx1 * Z0 - Zx0 * Z1| / ((Z0 + t₁ * Z1) * (Z0 + t₂ * Z1)) ≤
      |Zx1 * Z0 - Zx0 * Z1| / (Z0 + tm * Z1) ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hDm) hden
  exact mul_le_mul_of_nonneg_left hfrac (mul_nonneg (abs_nonneg _) (hb x))

/-- Activities in `[0, λ_c]` stay in `[0, λ_c]` after a one-site update to a value in `[0, λ_c]`. -/
theorem occLip_update_mem {V : Type*} [DecidableEq V] {d : ℕ} {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (v : V) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ lamc d) :
    ∀ u, 0 ≤ Function.update b v a u ∧ Function.update b v a u ≤ lamc d := by
  intro u
  by_cases hu : u = v
  · subst hu; simp [ha0, ha1]
  · simp only [Function.update_of_ne hu]; exact hb u

/-- One-site step (`proof/chain.md:113–114`): `ℓ¹` occupancy change on `X ⊆ 𝓑_0` is `≤ 1 + λ_c² C₀`. -/
theorem occLip_step {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (l : List V) (T X : Finset V) (hXB : X ⊆ SCClkRows.ballX P l 0) {C₀ : ℝ}
    (hcol : ∀ b : V → ℝ, (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) → ∀ y : V,
      ∑ x ∈ (SCClkRows.ballX P l 0).erase y, |SCClkRows.ncov P.GS b T x y| ≤ C₀)
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (v : V) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ lamc d) :
    ∑ i ∈ X, |SCClock.hcOcc P.GS (Function.update b v a) T i - SCClock.hcOcc P.GS b T i| ≤
      1 + lamc d * lamc d * C₀ := by
  set b' := Function.update b v (min a (b v)) with hb'def
  have hb'm : ∀ u, 0 ≤ b' u ∧ b' u ≤ lamc d :=
    occLip_update_mem hb v (le_min ha0 (hb v).1) ((min_le_left _ _).trans ha1)
  have hba : ∀ u, 0 ≤ Function.update b v a u ∧ Function.update b v a u ≤ lamc d :=
    occLip_update_mem hb v ha0 ha1
  have hlam : 0 ≤ lamc d := ha0.trans ha1
  set f : V → ℝ := fun i =>
    |SCClock.hcOcc P.GS (Function.update b v a) T i - SCClock.hcOcc P.GS b T i| with hfdef
  have hf0 : ∀ i, 0 ≤ f i := fun i => abs_nonneg _
  -- the site itself
  have hdiag : f v ≤ 1 := by
    have h₀ := SCObs.N.o4_first_hcOcc_mem P.GS (fun u => (hb u).1) T v
    have h₁ := SCObs.N.o4_first_hcOcc_mem P.GS (fun u => (hba u).1) T v
    simp only [hfdef]
    rw [abs_le]
    constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2]
  -- every other site
  have hoff : ∀ i ∈ X.erase v, f i ≤ lamc d * lamc d * |SCClkRows.ncov P.GS b' T i v| := by
    intro i hi
    have hiv : i ≠ v := (mem_erase.1 hi).1
    have hR : 0 ≤ lamc d * lamc d * |SCClkRows.ncov P.GS b' T i v| := by positivity
    by_cases hiT : i ∈ T
    · by_cases hvT : v ∈ T
      · have h := occLip_hcOcc_update_sub_le P.GS b (fun u => (hb u).1) T hiT hvT hiv
          (t₁ := a) (t₂ := b v) ha0 (hb v).1
        rw [Function.update_eq_self] at h
        have habs : |a - b v| ≤ lamc d := by
          rw [abs_le]; constructor <;> linarith [(hb v).1, (hb v).2]
        calc f i ≤ |a - b v| * b i * |SCClkRows.ncov P.GS b' T i v| := h
          _ ≤ lamc d * lamc d * |SCClkRows.ncov P.GS b' T i v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul habs (hb i).2 (hb i).1 hlam
      · have hE : SCClock.hcOcc P.GS (Function.update b v a) T i = SCClock.hcOcc P.GS b T i :=
          SCClock.hcE_congr (fun u hu => Function.update_of_ne (fun h : u = v => hvT (h ▸ hu)) a b) _
        simp only [hfdef, hE, sub_self, abs_zero]
        exact hR
    · simp only [hfdef, SCClock.hcOcc_of_notMem _ hiT, sub_self, abs_zero]
      exact hR
  calc ∑ i ∈ X, f i ≤ ∑ i ∈ insert v (X.erase v), f i :=
        sum_le_sum_of_subset_of_nonneg (fun i hi => by
          by_cases h : i = v
          · exact h ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (mem_erase.2 ⟨h, hi⟩)) (fun i _ _ => hf0 i)
    _ = f v + ∑ i ∈ X.erase v, f i := sum_insert (notMem_erase v X)
    _ ≤ 1 + ∑ i ∈ X.erase v, lamc d * lamc d * |SCClkRows.ncov P.GS b' T i v| :=
        add_le_add hdiag (sum_le_sum hoff)
    _ = 1 + lamc d * lamc d * ∑ i ∈ X.erase v, |SCClkRows.ncov P.GS b' T i v| := by
        rw [mul_sum]
    _ ≤ 1 + lamc d * lamc d * ∑ i ∈ (SCClkRows.ballX P l 0).erase v,
          |SCClkRows.ncov P.GS b' T i v| := by
        have hl2 : 0 ≤ lamc d * lamc d := mul_nonneg hlam hlam
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (erase_subset_erase v hXB) (fun _ _ _ => abs_nonneg _)) hl2)
    _ ≤ 1 + lamc d * lamc d * C₀ := by
        gcongr
        exact hcol b' hb'm v

end occLipHelpers

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 14 (`proof/chain.md:113–114`): occupancy Lipschitz bound via covariance row sums. -/
theorem occ_lip_covsum_proof : OccLipCovsumStmt d := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := SCClkRows.covsum hd 0
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  refine ⟨1 + lamc d * lamc d * C₀,
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg hlam hlam) hC₀0), ?_⟩
  intro V _ _ P t w hw l X T b₀ b₁ hT hb₀ hb₁ hout
  have hXB : X ⊆ SCClkRows.ballX P l 0 := SCScores.N.lab_hess_row_exX_subset_ballX0 P l
  have hcol : ∀ b : V → ℝ, (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) → ∀ y : V,
      ∑ x ∈ (SCClkRows.ballX P l 0).erase y, |SCClkRows.ncov P.GS b T x y| ≤ C₀ :=
    fun b hb y => (hC₀ V P t w hw T b ⟨hT, hb⟩).2 y
  set K := 1 + lamc d * lamc d * C₀ with hKdef
  let bA : Finset V → V → ℝ := fun A v => if v ∈ A then b₁ v else b₀ v
  have hbA : ∀ A v, 0 ≤ bA A v ∧ bA A v ≤ lamc d := by
    intro A v
    by_cases hv : v ∈ A
    · simp only [bA, if_pos hv]; exact hb₁ v
    · simp only [bA, if_neg hv]; exact hb₀ v
  have key : ∀ A : Finset V,
      ∑ i ∈ X, |SCClock.hcOcc P.GS (bA A) T i - SCClock.hcOcc P.GS b₀ T i| ≤ K * A.card := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h0 : bA ∅ = b₀ := by funext v; simp [bA]
      simp [h0]
    | @insert v A hvA ih =>
      have hupd : bA (insert v A) = Function.update (bA A) v (b₁ v) := by
        funext u
        by_cases hu : u = v
        · subst hu; simp [bA]
        · simp [bA, hu]
      have hstep := occLip_step P l T X hXB hcol (hbA A) v (hb₁ v).1 (hb₁ v).2
      rw [← hupd] at hstep
      calc ∑ i ∈ X, |SCClock.hcOcc P.GS (bA (insert v A)) T i - SCClock.hcOcc P.GS b₀ T i|
          ≤ ∑ i ∈ X, (|SCClock.hcOcc P.GS (bA (insert v A)) T i - SCClock.hcOcc P.GS (bA A) T i|
              + |SCClock.hcOcc P.GS (bA A) T i - SCClock.hcOcc P.GS b₀ T i|) :=
            sum_le_sum fun i _ => abs_sub_le _ _ _
        _ = ∑ i ∈ X, |SCClock.hcOcc P.GS (bA (insert v A)) T i - SCClock.hcOcc P.GS (bA A) T i|
              + ∑ i ∈ X, |SCClock.hcOcc P.GS (bA A) T i - SCClock.hcOcc P.GS b₀ T i| :=
            sum_add_distrib
        _ ≤ K + K * A.card := add_le_add hstep ih
        _ = K * (insert v A).card := by
            rw [card_insert_of_notMem hvA]; push_cast; ring
  have hfin : bA (X.filter (fun v => b₀ v ≠ b₁ v)) = b₁ := by
    funext v
    by_cases hv : v ∈ X.filter (fun v => b₀ v ≠ b₁ v)
    · simp only [bA, if_pos hv]
    · simp only [bA, if_neg hv]
      by_cases hvX : v ∈ X
      · by_contra hne
        exact hv (mem_filter.2 ⟨hvX, hne⟩)
      · exact hout v hvX
  have := key (X.filter (fun v => b₀ v ≠ b₁ v))
  rw [hfin] at this
  exact this

end N
end SCChain
end CritFPTAS
