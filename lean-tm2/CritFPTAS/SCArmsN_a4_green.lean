import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly
import CritFPTAS.sngreenFinal
import CritFPTAS.Walks
import CritFPTAS.SCForestForeDefs

/-!
# SC-ARMS node [A4-G] `a4_green`: proof (`N.a4_green_proof`, the frozen type `A4GStmt d`)

arms.md:62–64: "Indeed `w_v ≤ C Σ_{a≥0} θ^a (G^H_a 1_X)(v)` for fixed `d^{−1}<θ<1` using the forest
route. We have `G^H 1_X ≤ C` by counting a first attempt to return to the pivot set immediately after
each root visit. For a path starting at a root, handle the initial visit separately. Hence
`‖G^H w‖_∞ ≤ C` by the splice bound."

Frozen statement: `A4GStmt` (`SCArmsDefsNodes.lean:161`, sha256 of the module
`273df4f6…`, report §3); template theorem `a4_green` (`SCArmsNodes.lean:57`). `may_assume`:
`a4g_root`, taken verbatim as the hypothesis `H_a4g_root : A4GRootStmt d` (`SCArmsDefsPlan.lean:257`,
module sha256 `805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`; proved sorry-free
as `N.a4g_root_proof` in `SCArmsN_a4g_root.lean`). No other hypothesis besides `2 ≤ d`.

**Proof** (`H = exH P l`, `X = exX P l`, `r = depth H X`, `N = |V|`).
1. (`a4_green_path`) A rooted `y` has an `H`-path of length exactly `r(y)` to some root `i ∈ X`
   (the `sInf` defining `depth` is attained, `fd_depth_spec`; `Walk.bypass` of a shortest walk is a
   path no longer than it, and no shorter by `fd_depth_le_walk`). Hence `r(y) < N` and `d^{−r(y)} ≤ Σ_{i∈X} G^H_{≤r(y)}(y,i)` (`a4_green_pow_le`).
2. (`a4_green_w4_le`) `w4(y) ≤ d^{−2r}(1+r)^{16} ≤ Σ_{a<N} d^{−a}(1+a)^{16} Σ_{i∈X} G^H_{≤a}(y,i)`
   (the `a = r(y)` term; this is the source's "`w_v ≤ C Σ_a θ^a (G^H_a 1_X)(v)`" with the discount
   `d^{−a}(1+a)^{16}` in place of `Cθ^a`). This holds for every forest, `D`, `Y'` and `b` (only
   `min{…} ≤ (1+r)^{16}` is used), so `IsBFSForest` is not needed.
3. (splice) `Σ_y G^H(x,y) G^H_{≤a}(y,i) ≤ (a+1) B G^H(x,i)` (`SCGreen.splice_green_le`), with `B` the
   bound of `Walks.green_square_sum` on `H` (maximum degree `d+1`, `exH_degree_le`).
4. (root count) `Σ_{i∈X} G^H(x,i) ≤ C_R` (`H_a4g_root`).
5. (series) `Σ_{a<N} d^{−a}(1+a)^{16}(a+1) ≤ S := Σ'_a 2^{−a}(1+a)^{17}` (`a4_green_series`,
   summable by `summable_pow_mul_geometric_of_norm_lt_one`).
So `C₀ = max(B,0) · C_R · S`, fixed from `d` before every input.

Reuse (exact names): `SCGreen.splice_green_le` (sngreenFinal), `SCGreen.greenLe`,
`SCGreen.greenLe_nonneg` (SCGreenDefs), `Walks.green_square_sum` (Walks), `Walks.greenFn_nonneg`
(WalksDefs), `SCArms.exH_degree_le` (SCArmsAssembly), `SCForest.N.fd_depth_spec`,
`SCForest.N.fd_depth_le_walk` (SCForestForeDefs, root); Mathlib `SimpleGraph.Walk.bypass`,
`Walk.bypass_isPath`, `Walk.length_bypass_le_length`, `Walk.IsPath.length_lt`,
`summable_pow_mul_geometric_of_norm_lt_one`, `summable_nat_add_iff`,
`Summable.sum_le_tsum`, `Finset.single_le_sum`, `Finset.sum_comm`, `Finset.mul_sum`.
Helpers are prefixed `a4_green_`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest Walks SCGreen

section a4_green_helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A rooted vertex has a simple path to a root of length exactly its depth. -/
lemma a4_green_path (H : SimpleGraph V) (X : Finset V) {y : V} (hy : Rooted H X y) :
    ∃ i ∈ X, ∃ p : H.Path y i, p.1.length = depth H X y := by
  obtain ⟨j, hj, p, hp⟩ := SCForest.N.fd_depth_spec hy
  refine ⟨j, hj, ⟨p.bypass, p.bypass_isPath⟩, ?_⟩
  have h1 : p.bypass.length ≤ p.length := p.length_bypass_le_length
  have h2 : depth H X y ≤ p.bypass.length := SCForest.N.fd_depth_le_walk hj p.bypass
  show p.bypass.length = depth H X y
  omega

/-- The depth of a rooted vertex is less than `|V|`. -/
lemma a4_green_depth_lt (H : SimpleGraph V) (X : Finset V) {y : V} (hy : Rooted H X y) :
    depth H X y < Fintype.card V := by
  obtain ⟨i, _, p, hp⟩ := a4_green_path H X hy
  rw [← hp]
  exact p.2.length_lt

/-- `d^{−r(y)} ≤ Σ_{i∈X} G_{≤r(y)}(y,i)` at a rooted `y` (the forest route of length `r(y)`). -/
lemma a4_green_pow_le (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (X : Finset V) {y : V}
    (hy : Rooted H X y) :
    ((d : ℝ)⁻¹) ^ depth H X y ≤ ∑ i ∈ X, greenLe H d (depth H X y) y i := by
  obtain ⟨i, hi, p, hp⟩ := a4_green_path H X hy
  have h1 : ((d : ℝ)⁻¹) ^ depth H X y ≤ greenLe H d (depth H X y) y i := by
    unfold greenLe
    have hmem : p ∈ (univ : Finset (H.Path y i)).filter
        (fun q => q.1.length ≤ depth H X y) := mem_filter.2 ⟨mem_univ p, hp.le⟩
    have := Finset.single_le_sum (f := fun q : H.Path y i => ((d : ℝ)⁻¹) ^ q.1.length)
      (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
    simpa only [hp] using this
  exact h1.trans (Finset.single_le_sum (f := fun j => greenLe H d (depth H X y) y j)
    (fun j _ => greenLe_nonneg H d _ y j) hi)

/-- **The pointwise discount bound** (arms.md:62 "`w_v ≤ C Σ_a θ^a (G^H_a 1_X)(v)` … using the
forest route"): `w4(y) ≤ Σ_{a<|V|} d^{−a}(1+a)^{16} Σ_{i∈X} G_{≤a}(y,i)`, for every forest, `D`, `Y'`
and `b`. -/
lemma a4_green_w4_le (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ)
    (par : V → Option V) (D Y' : Finset V) (b : ℝ) (y : V) :
    w4 H X d par D Y' b y ≤
      ∑ a ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ (4 * armsU) *
        ∑ i ∈ X, greenLe H d a y i := by
  have hterm : ∀ a ∈ range (Fintype.card V), 0 ≤ ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ (4 * armsU) *
      ∑ i ∈ X, greenLe H d a y i := fun a _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (by positivity))
      (Finset.sum_nonneg fun i _ => greenLe_nonneg H d a y i)
  unfold w4
  by_cases hR : Rooted H X y ∧ treeRoot H X par y ∈ Y'
  · rw [if_pos hR]
    set r := depth H X y with hr
    have hp : 0 ≤ ((d : ℝ)⁻¹) ^ r := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
    have hq : 0 ≤ (1 + (r : ℝ)) ^ (4 * armsU) := by positivity
    have hm : (if setEDist H y D = ⊤ then (1 + (r : ℝ)) ^ (4 * armsU)
        else min ((1 + (r : ℝ)) ^ (4 * armsU)) ((d : ℝ) ^ (4 * b * ((setEDist H y D).toNat : ℝ))))
        ≤ (1 + (r : ℝ)) ^ (4 * armsU) := by
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hg := a4_green_pow_le H d X hR.1
    rw [← hr] at hg
    have hlt : r < Fintype.card V := a4_green_depth_lt H X hR.1
    calc ((d : ℝ)⁻¹) ^ (2 * r) *
          (if setEDist H y D = ⊤ then (1 + (r : ℝ)) ^ (4 * armsU)
            else min ((1 + (r : ℝ)) ^ (4 * armsU))
              ((d : ℝ) ^ (4 * b * ((setEDist H y D).toNat : ℝ))))
        ≤ ((d : ℝ)⁻¹) ^ (2 * r) * (1 + (r : ℝ)) ^ (4 * armsU) :=
          mul_le_mul_of_nonneg_left hm (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
      _ = ((d : ℝ)⁻¹) ^ r * (1 + (r : ℝ)) ^ (4 * armsU) * ((d : ℝ)⁻¹) ^ r := by
          rw [two_mul, pow_add]; ring
      _ ≤ ((d : ℝ)⁻¹) ^ r * (1 + (r : ℝ)) ^ (4 * armsU) * ∑ i ∈ X, greenLe H d r y i :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg hp hq)
      _ ≤ ∑ a ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ (4 * armsU) *
            ∑ i ∈ X, greenLe H d a y i :=
          Finset.single_le_sum (f := fun a : ℕ => ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ (4 * armsU) *
            ∑ i ∈ X, greenLe H d a y i) hterm (mem_range.2 hlt)
  · rw [if_neg hR]
    exact Finset.sum_nonneg hterm

/-- **The discount series**: `Σ_{a<N} d^{−a}(1+a)^k(a+1) ≤ S` for all `d ≥ 2` and `N`, with
`S = Σ'_a 2^{−a}(1+a)^{k+1}` depending only on `k`. -/
lemma a4_green_series (k : ℕ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ d : ℕ, 2 ≤ d → ∀ N : ℕ,
    ∑ a ∈ range N, ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ k * ((a : ℝ) + 1) ≤ S := by
  set f : ℕ → ℝ := fun n => (1 + (n : ℝ)) ^ (k + 1) * (1 / 2 : ℝ) ^ n with hf
  have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (k + 1) (by norm_num)
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 hs0
  have hfs : Summable f := by
    have h2 := hs1.mul_left 2
    refine h2.congr fun n => ?_
    simp only [hf]
    push_cast
    ring
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; positivity
  refine ⟨∑' n, f n, tsum_nonneg hf0, fun d hd N => ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc ∑ a ∈ range N, ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ k * ((a : ℝ) + 1)
      ≤ ∑ a ∈ range N, f a := by
        refine Finset.sum_le_sum fun a _ => ?_
        simp only [hf]
        have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) hd2
        have hpow : ((d : ℝ)⁻¹) ^ a ≤ (1 / 2 : ℝ) ^ a :=
          pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) hinv a
        have he : (1 + (a : ℝ)) ^ k * ((a : ℝ) + 1) = (1 + (a : ℝ)) ^ (k + 1) := by
          rw [pow_succ]; ring
        calc ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ k * ((a : ℝ) + 1)
            = ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ (k + 1) := by rw [mul_assoc, he]
          _ ≤ (1 / 2 : ℝ) ^ a * (1 + (a : ℝ)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (1 + (a : ℝ)) ^ (k + 1) * (1 / 2 : ℝ) ^ a := mul_comm _ _
    _ ≤ ∑' n, f n := hfs.sum_le_tsum _ (fun n _ => hf0 n)

end a4_green_helpers

/-- **[A4-G] `a4_green`** (arms.md:62–64), proved from the sub-node [A4G-ROOT] (`may_assume`,
verbatim `A4GRootStmt d`). "Indeed `w_v ≤ C Σ_{a≥0} θ^a (G^H_a 1_X)(v)` for fixed `d^{−1}<θ<1`
using the forest route. We have `G^H 1_X ≤ C` by counting a first attempt to return to the pivot set
immediately after each root visit. … Hence `‖G^H w‖_∞ ≤ C` by the splice bound." -/
theorem a4_green_proof {d : ℕ} (hd : 2 ≤ d) (H_a4g_root : A4GRootStmt d) : A4GStmt d := by
  obtain ⟨CR, hCR0, hCR⟩ := H_a4g_root
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  obtain ⟨S, hS0, hS⟩ := a4_green_series (4 * armsU)
  refine ⟨max B 0 * CR * S, ?_⟩
  intro V _ _ P l par _ D Y' b x
  have hB' : ∀ z, ∑ y, greenFn (exH P l) d z y ^ 2 ≤ max B 0 := fun z =>
    (hB V (exH P l) (exH_degree_le P l) z).trans (le_max_left _ _)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  set N := Fintype.card V
  set c : ℕ → ℝ := fun a => ((d : ℝ)⁻¹) ^ a * (1 + (a : ℝ)) ^ (4 * armsU) with hc
  have hc0 : ∀ a, 0 ≤ c a := fun a => by
    simp only [hc]
    exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (by positivity)
  have hroot : ∑ i ∈ exX P l, greenFn (exH P l) d x i ≤ CR := hCR V P l x
  calc ∑ y, greenFn (exH P l) d x y * w4 (exH P l) (exX P l) d par D Y' b y
      ≤ ∑ y, greenFn (exH P l) d x y *
          ∑ a ∈ range N, c a * ∑ i ∈ exX P l, greenLe (exH P l) d a y i :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (a4_green_w4_le (exH P l) (exX P l) d par D Y' b y) (greenFn_nonneg _ _ _ _)
    _ = ∑ a ∈ range N, c a * ∑ i ∈ exX P l,
          ∑ y, greenFn (exH P l) d x y * greenLe (exH P l) d a y i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ ≤ ∑ a ∈ range N, c a * ∑ i ∈ exX P l,
          ((a : ℝ) + 1) * max B 0 * greenFn (exH P l) d x i := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => splice_green_le hB' a x i) (hc0 a)
    _ = ∑ a ∈ range N, c a * ((a : ℝ) + 1) * max B 0 *
          ∑ i ∈ exX P l, greenFn (exH P l) d x i := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ ∑ a ∈ range N, c a * ((a : ℝ) + 1) * max B 0 * CR := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left hroot ?_
        exact mul_nonneg (mul_nonneg (hc0 a) (by positivity)) hB0
    _ = max B 0 * CR * ∑ a ∈ range N, c a * ((a : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ max B 0 * CR * S :=
        mul_le_mul_of_nonneg_left (hS d hd N) (mul_nonneg hB0 hCR0)

/-- **[A4-G]** under the plan signature (`scratch/scarms/plan/checks/Check_a4_green.lean`:
`N.a4_green hd (H_a4g_root := a4g_root hd)`): the same theorem as `a4_green_proof`. -/
theorem a4_green {d : ℕ} (hd : 2 ≤ d) (H_a4g_root : A4GRootStmt d) : A4GStmt d :=
  a4_green_proof hd H_a4g_root

end N
end SCArms
end CritFPTAS
