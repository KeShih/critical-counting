import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportBasic
import CritFPTAS.SCTransportN_resid
import CritFPTAS.SCTransportN_schur

/-!
# SC-TRANSPORT-A node [Q2] `q2r_node`: proof from the sub-node [Q2W]

`q2r_node_proof hd h_q2_density : Q2Stmt d`, where `Q2Stmt d` is the Prop form of the frozen node
`SCTransport.q2r_node` (`SCTransportStmts`; identity with `type_of% (@q2r_node d hd)` checked by
`rfl` in `StmtCheck.lean`) and the single `may_assume` input of report §14 is the explicit
hypothesis `h_q2_density : Q2WStmt d` (the frozen sub-node [Q2W] `q2_density`, the resolvent bound
`R_u W_u ≤ K'` of the retained density).

Source: transport.md §1, proof of (Q2), last paragraph: "Thus Schur's inequality applied to
`W_u^{1/2}R_u W_u^{1/2}` gives `Σ W_u g² ≤ CK(𝓔(g)+u‖g‖²)`. Apply this with `u = 4^k`,
`g = min(2^k,(|f|-2^k)_+)`. The removed part costs `Cu|H_u|`. Sum over integer `k`, using disjoint
increments across each edge, `Σ_k g² ≍ f²`, `Σ_k u g² ≤ C f⁴` pointwise and `Σ_k u|H_u| ≤ CΘ`."

## Proof (layer cake)

* `φ_j(t) = min(2^j,(t−2^j)_+)` (`q2r_layer`, `j ∈ ℤ`), `g_j = φ_j(|f|)`, `u_j = (2^j)² = 4^j`, over
  a finite set `J ⊆ ℤ` containing `j₀(z) − 1` for every `z` with `f z ≠ 0`, where
  `2^{j₀} ≤ |f z| < 2^{j₀+1}` (`exists_mem_Ico_zpow`).
* Disjoint increments (`q2r_sum_layer_sub_le`): `Σ_{j∈J} (φ_j(b) − φ_j(a)) ≤ b − a` for
  `0 ≤ a ≤ b` (induction on the maximum of `J`). Hence, pointwise, `f² ≤ 16 Σ_J g_j²`,
  `Σ_J g_j² ≤ f²`, `Σ_J 4^j g_j² ≤ f⁴`, and, on every edge, `Σ_J (g_j x − g_j y)² ≤ (f x − f y)²`,
  so `Σ_J 𝓔(g_j) ≤ 𝓔(f)` (edge form `SCGen.energyP0_eq`).
* `w ≤ W_tot = Σ_k C₁2^{-k}R_{2^{-k}}1_{src k} = W_u + D_u` (`D_u`: the sources inside `H_u`).
  `Σ W_u g² ≤ K'(𝓔(g) + u‖g‖²)` by `schur_energy_proof` with `K'` from [Q2W];
  `Σ_z D_u ≤ C₁ m |H_u|` (column sums of `R_s` are `1/s`, multiplicity `≤ m`) and `g_j ≤ 2^j`.
* `Σ_J 4^j |H_{4^j}| ≤ (2 + 2N/K) Θ_dy` (`q2r_sum_H_le`), `1/K < 2^N`: for `j ≤ 0` the term is twice
  the `k = −2j` term of `Θ_dy`; for `j ≥ 1`, `H_{4^j} ⊆ H_1` (`R_s` decreases in `s`, by the
  resolvent identity) and `H_u = ∅` unless `u < 1/K`, so `j < N`.

Constant: `C = 16 (K' + C₁ m (2 + 2N/K))`, with `K'` the [Q2W] constant for `(K, C₁, m)` and `N`
depending on `K` only; constants precede the graph (P16).

Reused: `schur_energy_proof` ([SCHUR]), `resolv_identity_proof` ([RESID]), `resolv_basic'`
(`SCTransportBasic`), `SCGen.energyP0_eq`, Mathlib `Finset.induction_on_max`,
`Finset.sum_sq_le_sq_sum_of_nonneg`, `exists_mem_Ico_zpow`, `abs_abs_sub_abs_le_abs_sub`,
`Summable.sum_le_tsum`, `summable_geometric_two`, `pow_unbounded_of_one_lt`, `Int.card_Ico`, and the
double-counting pattern of `Finset.sum_card_inter_le`. Imports only sorry-free modules. AI work, not
human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

/-! ## The layers `φ_j(t) = min(2^j, (t − 2^j)_+)` -/

/-- The layer `φ_j(t) = min(2^j, (t − 2^j)_+)` (transport.md §1: `g = min(2^k,(|f|-2^k)_+)`). -/
noncomputable def q2r_layer (j : ℤ) (t : ℝ) : ℝ := min ((2 : ℝ) ^ j) (max (t - (2 : ℝ) ^ j) 0)

lemma q2r_two_zpow_pos (j : ℤ) : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j

lemma q2r_layer_nonneg (j : ℤ) (t : ℝ) : 0 ≤ q2r_layer j t :=
  le_min (q2r_two_zpow_pos j).le (le_max_right _ _)

lemma q2r_layer_le (j : ℤ) (t : ℝ) : q2r_layer j t ≤ (2 : ℝ) ^ j := min_le_left _ _

lemma q2r_layer_mono (j : ℤ) {a b : ℝ} (h : a ≤ b) : q2r_layer j a ≤ q2r_layer j b :=
  min_le_min_left _ (max_le_max_right _ (by linarith))

lemma q2r_layer_eq_zero (j : ℤ) {t : ℝ} (h : t ≤ (2 : ℝ) ^ j) : q2r_layer j t = 0 := by
  unfold q2r_layer
  rw [max_eq_right (by linarith)]
  exact min_eq_right (q2r_two_zpow_pos j).le

lemma q2r_lt_of_layer_pos (j : ℤ) {t : ℝ} (h : 0 < q2r_layer j t) : (2 : ℝ) ^ j < t := by
  by_contra hc
  rw [q2r_layer_eq_zero j (not_lt.1 hc)] at h
  exact lt_irrefl _ h

lemma q2r_two_zpow_succ (j : ℤ) : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

lemma q2r_layer_eq_top (j : ℤ) {t : ℝ} (h : (2 : ℝ) ^ (j + 1) ≤ t) :
    q2r_layer j t = (2 : ℝ) ^ j := by
  rw [q2r_two_zpow_succ] at h
  have hT := q2r_two_zpow_pos j
  unfold q2r_layer
  rw [max_eq_left (by linarith)]
  exact min_eq_left (by linarith)

/-- For `j < i`, `φ_j` only sees `min(t, 2^i)`. -/
lemma q2r_layer_min_eq {j i : ℤ} (hji : j < i) (t : ℝ) :
    q2r_layer j t = q2r_layer j (min t ((2 : ℝ) ^ i)) := by
  rcases le_total t ((2 : ℝ) ^ i) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [q2r_layer_eq_top j (hle.trans h), q2r_layer_eq_top j hle]

/-- `min(t, T) + φ_i(t) = min(t, 2T)` for `T = 2^i`. -/
lemma q2r_min_add_layer (i : ℤ) (t : ℝ) :
    min t ((2 : ℝ) ^ i) + q2r_layer i t = min t ((2 : ℝ) ^ (i + 1)) := by
  rw [q2r_two_zpow_succ]
  have hT := q2r_two_zpow_pos i
  unfold q2r_layer
  rcases le_total t ((2 : ℝ) ^ i) with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), min_eq_right hT.le,
      min_eq_left (by linarith)]
    ring
  · rcases le_total t (2 * (2 : ℝ) ^ i) with h2 | h2
    · rw [min_eq_right h1, max_eq_left (by linarith), min_eq_right (by linarith), min_eq_left h2]
      ring
    · rw [min_eq_right h1, max_eq_left (by linarith), min_eq_left (by linarith), min_eq_right h2]
      ring

lemma q2r_min_sub_min_le {a b T : ℝ} (hab : a ≤ b) : min b T - min a T ≤ b - a := by
  rcases le_total b T with h | h
  · rw [min_eq_left h, min_eq_left (hab.trans h)]
  · rw [min_eq_right h]
    rcases le_total a T with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith

/-- **Disjoint increments** (transport.md §1: "using disjoint increments across each edge"). For a
finite set `J` of integers and `0 ≤ a ≤ b`, `Σ_{j ∈ J} (φ_j(b) − φ_j(a)) ≤ b − a`. -/
theorem q2r_sum_layer_sub_le (J : Finset ℤ) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∑ j ∈ J, (q2r_layer j b - q2r_layer j a) ≤ b - a := by
  induction J using Finset.induction_on_max with
  | empty => intro a b _ hab; simp only [Finset.sum_empty]; linarith
  | insert i J hlt ih =>
    intro a b ha hab
    have hi : i ∉ J := fun h => lt_irrefl i (hlt i h)
    rw [Finset.sum_insert hi]
    have hT := q2r_two_zpow_pos i
    have e : ∑ j ∈ J, (q2r_layer j b - q2r_layer j a) =
        ∑ j ∈ J, (q2r_layer j (min b ((2 : ℝ) ^ i)) - q2r_layer j (min a ((2 : ℝ) ^ i))) :=
      Finset.sum_congr rfl fun j hj => by
        rw [← q2r_layer_min_eq (hlt j hj), ← q2r_layer_min_eq (hlt j hj)]
    rw [e]
    have h1 := ih (min a ((2 : ℝ) ^ i)) (min b ((2 : ℝ) ^ i)) (le_min ha hT.le)
      (min_le_min_right _ hab)
    have h2 := q2r_min_add_layer i a
    have h3 := q2r_min_add_layer i b
    have h4 := q2r_min_sub_min_le (T := (2 : ℝ) ^ (i + 1)) hab
    linarith

/-- Squared increments on an edge: `Σ_J (φ_j(p) − φ_j(q))² ≤ (p − q)²` for `p, q ≥ 0`. -/
lemma q2r_sum_sq_layer_sub_le (J : Finset ℤ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∑ j ∈ J, (q2r_layer j p - q2r_layer j q) ^ 2 ≤ (p - q) ^ 2 := by
  rcases le_total q p with h | h
  · have hn : ∀ j ∈ J, 0 ≤ q2r_layer j p - q2r_layer j q := fun j _ =>
      sub_nonneg.2 (q2r_layer_mono j h)
    have hs := q2r_sum_layer_sub_le J q p hq h
    have h0 : 0 ≤ ∑ j ∈ J, (q2r_layer j p - q2r_layer j q) := Finset.sum_nonneg hn
    calc ∑ j ∈ J, (q2r_layer j p - q2r_layer j q) ^ 2
        ≤ (∑ j ∈ J, (q2r_layer j p - q2r_layer j q)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg hn
      _ ≤ (p - q) ^ 2 := pow_le_pow_left₀ h0 hs 2
  · have hn : ∀ j ∈ J, 0 ≤ q2r_layer j q - q2r_layer j p := fun j _ =>
      sub_nonneg.2 (q2r_layer_mono j h)
    have hs := q2r_sum_layer_sub_le J p q hp h
    have h0 : 0 ≤ ∑ j ∈ J, (q2r_layer j q - q2r_layer j p) := Finset.sum_nonneg hn
    have e : ∀ j, (q2r_layer j p - q2r_layer j q) ^ 2 = (q2r_layer j q - q2r_layer j p) ^ 2 :=
      fun j => by ring
    simp only [e]
    calc ∑ j ∈ J, (q2r_layer j q - q2r_layer j p) ^ 2
        ≤ (∑ j ∈ J, (q2r_layer j q - q2r_layer j p)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg hn
      _ ≤ (q - p) ^ 2 := pow_le_pow_left₀ h0 hs 2
      _ = (p - q) ^ 2 := by ring

/-- **Energy of the layers:** `Σ_J 𝓔(g_j) ≤ 𝓔(f)`, `g_j = φ_j(|f|)` (edge form). -/
theorem q2r_sum_energy_layer_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (J : Finset ℤ) (f : V → ℝ) :
    ∑ j ∈ J, SCGen.energyP0 G d (fun z => q2r_layer j |f z|) ≤ SCGen.energyP0 G d f := by
  simp only [SCGen.energyP0_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (q2r_sum_sq_layer_sub_le J (abs_nonneg _) (abs_nonneg _)).trans ?_
  rw [sq_le_sq]
  exact abs_abs_sub_abs_le_abs_sub _ _

lemma q2r_sum_layer_le (J : Finset ℤ) {t : ℝ} (ht : 0 ≤ t) : ∑ j ∈ J, q2r_layer j t ≤ t := by
  have h := q2r_sum_layer_sub_le J 0 t le_rfl ht
  have h0 : ∀ j, q2r_layer j 0 = 0 := fun j => q2r_layer_eq_zero j (q2r_two_zpow_pos j).le
  simp only [h0, sub_zero] at h
  exact h

/-- `Σ_J g_j² ≤ f²` pointwise. -/
lemma q2r_sum_sq_layer_le (J : Finset ℤ) (t : ℝ) : ∑ j ∈ J, q2r_layer j |t| ^ 2 ≤ t ^ 2 := by
  have hn : ∀ j ∈ J, 0 ≤ q2r_layer j |t| := fun j _ => q2r_layer_nonneg j _
  calc ∑ j ∈ J, q2r_layer j |t| ^ 2 ≤ (∑ j ∈ J, q2r_layer j |t|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg hn
    _ ≤ |t| ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg hn) (q2r_sum_layer_le J (abs_nonneg t)) 2
    _ = t ^ 2 := sq_abs t

/-- `Σ_J 4^j g_j² ≤ f⁴` pointwise. -/
lemma q2r_sum_wsq_layer_le (J : Finset ℤ) (t : ℝ) :
    ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * q2r_layer j |t| ^ 2 ≤ t ^ 4 := by
  have hpt : ∀ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * q2r_layer j |t| ^ 2 ≤ t ^ 2 * q2r_layer j |t| ^ 2 := by
    intro j _
    rcases (q2r_layer_nonneg j |t|).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := q2r_lt_of_layer_pos j h
      have h2 : ((2 : ℝ) ^ j) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (q2r_two_zpow_pos j).le h1.le 2
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  calc ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * q2r_layer j |t| ^ 2
      ≤ ∑ j ∈ J, t ^ 2 * q2r_layer j |t| ^ 2 := Finset.sum_le_sum hpt
    _ = t ^ 2 * ∑ j ∈ J, q2r_layer j |t| ^ 2 := by rw [Finset.mul_sum]
    _ ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left (q2r_sum_sq_layer_le J t) (sq_nonneg t)
    _ = t ^ 4 := by ring

/-- `f² ≤ 16 Σ_J g_j²` pointwise, when `J` contains `j₀ − 1`, `2^{j₀} ≤ |f| < 2^{j₀+1}`. -/
lemma q2r_sq_le_sum_layer {J : Finset ℤ} {t : ℝ} {j₀ : ℤ} (h1 : (2 : ℝ) ^ j₀ ≤ |t|)
    (h2 : |t| < (2 : ℝ) ^ (j₀ + 1)) (hJ : j₀ - 1 ∈ J) :
    t ^ 2 ≤ 16 * ∑ j ∈ J, q2r_layer j |t| ^ 2 := by
  have hl : q2r_layer (j₀ - 1) |t| = (2 : ℝ) ^ (j₀ - 1) :=
    q2r_layer_eq_top _ (by rw [sub_add_cancel]; exact h1)
  have e1 : (2 : ℝ) ^ (j₀ + 1) = 4 * (2 : ℝ) ^ (j₀ - 1) := by
    rw [show j₀ + 1 = (j₀ - 1) + 1 + 1 by ring, q2r_two_zpow_succ, q2r_two_zpow_succ]; ring
  have hsingle : q2r_layer (j₀ - 1) |t| ^ 2 ≤ ∑ j ∈ J, q2r_layer j |t| ^ 2 :=
    Finset.single_le_sum (f := fun j => q2r_layer j |t| ^ 2) (fun j _ => sq_nonneg _) hJ
  rw [hl] at hsingle
  have hp := q2r_two_zpow_pos (j₀ - 1)
  have : t ^ 2 ≤ (4 * (2 : ℝ) ^ (j₀ - 1)) ^ 2 := by
    rw [← sq_abs t, ← e1]; exact pow_le_pow_left₀ (abs_nonneg t) h2.le 2
  nlinarith

/-! ## Resolvent facts: column sums, monotonicity in `s`, the sets `H_u` -/

section res

variable {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)

include hd hdeg

lemma q2r_ind_nonneg (B : Finset V) (y : V) : 0 ≤ ind B y := by
  unfold ind; split_ifs <;> norm_num

omit hd hdeg in
lemma q2r_ind_split (B H : Finset V) : ind B = ind (B \ H) + ind (B ∩ H) := by
  funext y
  simp only [ind, Pi.add_apply, Finset.mem_sdiff, Finset.mem_inter]
  by_cases hB : y ∈ B <;> by_cases hH : y ∈ H <;> simp [hB, hH]

lemma q2r_resolv_ind_nonneg {s : ℝ} (hs : 0 < s) (B : Finset V) (z : V) :
    0 ≤ (resolv G d s *ᵥ ind B) z := by
  obtain ⟨h0, -, -⟩ := resolv_basic' hd G hdeg hs
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (h0 z y) (q2r_ind_nonneg hd G hdeg B y)

lemma q2r_resolv_ind_le {s : ℝ} (hs : 0 < s) (B : Finset V) (z : V) :
    (resolv G d s *ᵥ ind B) z ≤ 1 / s := by
  obtain ⟨h0, h1, -⟩ := resolv_basic' hd G hdeg hs
  rw [← h1 z]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun y _ => ?_
  have : ind B y ≤ 1 := by unfold ind; split_ifs <;> norm_num
  calc resolv G d s z y * ind B y ≤ resolv G d s z y * 1 :=
        mul_le_mul_of_nonneg_left this (h0 z y)
    _ = resolv G d s z y := mul_one _

/-- Column sums: `Σ_z (R_s 1_B)(z) = |B|/s` (symmetry and row sums `1/s`). -/
lemma q2r_sum_resolv_ind {s : ℝ} (hs : 0 < s) (B : Finset V) :
    ∑ z, (resolv G d s *ᵥ ind B) z = (B.card : ℝ) / s := by
  obtain ⟨-, h1, h2⟩ := resolv_basic' hd G hdeg hs
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  have hcol : ∀ y, ∑ z, resolv G d s z y * ind B y = ind B y * (1 / s) := by
    intro y
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    rw [← h1 y]; exact Finset.sum_congr rfl fun z _ => h2 z y
  simp only [hcol]
  rw [← Finset.sum_mul]
  have hc : ∑ y, ind B y = (B.card : ℝ) := by simp [ind]
  rw [hc]; ring

/-- `R_s` decreases in `s` entrywise (resolvent identity `R_s − R_u = (u − s) R_s R_u`). -/
lemma q2r_resolv_anti {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) (x y : V) :
    resolv G d u x y ≤ resolv G d s x y := by
  have hu : 0 < u := lt_of_lt_of_le hs hsu
  have e := resolv_identity_proof hd G hdeg hs hu
  have hx := congrFun (congrFun e x) y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at hx
  obtain ⟨h0s, -, -⟩ := resolv_basic' hd G hdeg hs
  obtain ⟨h0u, -, -⟩ := resolv_basic' hd G hdeg hu
  have : 0 ≤ ∑ z, resolv G d s x z * resolv G d u z y :=
    Finset.sum_nonneg fun z _ => mul_nonneg (h0s x z) (h0u z y)
  nlinarith [mul_nonneg (sub_nonneg.2 hsu) this]

/-- `H_s` decreases in `s`. -/
lemma q2r_Hset_anti {K s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) (A : Finset V) :
    Hset G d K u A ⊆ Hset G d K s A := by
  intro x hx
  rw [Hset, Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (q2r_resolv_anti hd G hdeg hs hsu x y) (q2r_ind_nonneg hd G hdeg A y)

/-- `x ∈ H_u ⇒ K < 1/u` (so `H_u = ∅` for `u ≥ 1/K`). -/
lemma q2r_lt_of_mem_Hset {K u : ℝ} (hu : 0 < u) (A : Finset V) {x : V}
    (hx : x ∈ Hset G d K u A) : K < 1 / u :=
  lt_of_lt_of_le (Finset.mem_filter.1 hx).2 (q2r_resolv_ind_le hd G hdeg hu A x)

end res

/-! ## `Σ_J 4^j |H_{4^j}| ≤ C_K Θ_dy` -/

section theta

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma q2r_theta_summable (K : ℝ) (A : Finset V) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) *
      ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_two.mul_left (A.card : ℝ))
  have hc : ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  calc (1 / 2 : ℝ) ^ (k + 1) * ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ)
      ≤ (1 / 2) ^ k * (A.card : ℝ) := mul_le_mul hp hc (by positivity) (by positivity)
    _ = (A.card : ℝ) * (1 / 2) ^ k := mul_comm _ _

lemma q2r_theta_nonneg (K : ℝ) (A : Finset V) : 0 ≤ thetaDy G d K A :=
  tsum_nonneg fun k => by positivity

/-- `4^j = (1/2)^{-2j}` for `j ≤ 0`. -/
lemma q2r_four_zpow_nonpos {j : ℤ} (hj : j ≤ 0) :
    ((2 : ℝ) ^ j) ^ 2 = (1 / 2 : ℝ) ^ (2 * (-j).toNat) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
  rw [show (-(-(n : ℤ))).toNat = n by omega, _root_.zpow_neg, zpow_natCast]
  simp only [one_div, inv_pow, ← pow_mul]
  ring_nf

end theta

/-- **`Σ_J 4^j |H_{4^j}| ≤ (2 + 2N/K) Θ_dy`** for `1/K < 2^N` (transport.md §1:
"`Σ_k u|H_u| ≤ CΘ`"; G2 S6 dyadic `Θ`). -/
theorem q2r_sum_H_le {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {K : ℝ} (hK : 0 < K)
    {N : ℕ} (hN : 1 / K < 2 ^ N) (A : Finset V) (J : Finset ℤ) :
    ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * ((Hset G d K (((2 : ℝ) ^ j) ^ 2) A).card : ℝ) ≤
      (2 + 2 * N / K) * thetaDy G d K A := by
  set θt : ℕ → ℝ := fun k =>
    (1 / 2 : ℝ) ^ (k + 1) * ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ) with hθt
  have hsum : Summable θt := q2r_theta_summable G d K A
  have hθt0 : ∀ k, 0 ≤ θt k := fun k => by positivity
  have hΘ : thetaDy G d K A = ∑' k, θt k := rfl
  have hΘ0 := q2r_theta_nonneg G d K A
  rw [← Finset.sum_filter_add_sum_filter_not J (fun j => j ≤ 0)]
  -- the part `j ≤ 0`: twice the `k = −2j` terms of `Θ_dy`
  have hneg : ∑ j ∈ J.filter (fun j => j ≤ 0),
      ((2 : ℝ) ^ j) ^ 2 * ((Hset G d K (((2 : ℝ) ^ j) ^ 2) A).card : ℝ) ≤
        2 * thetaDy G d K A := by
    have e : ∀ j ∈ J.filter (fun j => j ≤ 0),
        ((2 : ℝ) ^ j) ^ 2 * ((Hset G d K (((2 : ℝ) ^ j) ^ 2) A).card : ℝ) =
          2 * θt (2 * (-j).toNat) := by
      intro j hj
      have hj0 : j ≤ 0 := (Finset.mem_filter.1 hj).2
      rw [q2r_four_zpow_nonpos hj0, hθt]
      simp only
      rw [pow_succ]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hinj : Set.InjOn (fun j : ℤ => 2 * (-j).toNat) (J.filter (fun j => j ≤ 0) : Set ℤ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      simp only at hab
      omega
    rw [← Finset.sum_image (f := θt) (g := fun j : ℤ => 2 * (-j).toNat) hinj]
    have := hsum.sum_le_tsum ((J.filter (fun j => j ≤ 0)).image (fun j : ℤ => 2 * (-j).toNat))
      (fun k _ => hθt0 k)
    rw [hΘ]; linarith
  -- the part `j ≥ 1`: `H_{4^j} ⊆ H_1`, and `H_{4^j} = ∅` unless `j < N`
  have hpos : ∑ j ∈ J.filter (fun j => ¬ j ≤ 0),
      ((2 : ℝ) ^ j) ^ 2 * ((Hset G d K (((2 : ℝ) ^ j) ^ 2) A).card : ℝ) ≤
        2 * N / K * thetaDy G d K A := by
    set c : ℝ := 1 / K * ((Hset G d K 1 A).card : ℝ) with hc
    have hc0 : 0 ≤ c := by positivity
    have hterm : ∀ j ∈ J.filter (fun j => ¬ j ≤ 0),
        ((2 : ℝ) ^ j) ^ 2 * ((Hset G d K (((2 : ℝ) ^ j) ^ 2) A).card : ℝ) ≤
          if j < (N : ℤ) then c else 0 := by
      intro j hj
      have hj1 : 0 < j := by have := (Finset.mem_filter.1 hj).2; omega
      have h2j : 1 ≤ (2 : ℝ) ^ j := one_le_zpow₀ (by norm_num) hj1.le
      have hu1 : 1 ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith
      have hu0 : 0 < ((2 : ℝ) ^ j) ^ 2 := by linarith
      rcases (Hset G d K (((2 : ℝ) ^ j) ^ 2) A).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
        split_ifs <;> linarith
      · have hKu : K < 1 / ((2 : ℝ) ^ j) ^ 2 := q2r_lt_of_mem_Hset hd G hdeg hu0 A hx
        have huK : ((2 : ℝ) ^ j) ^ 2 < 1 / K := by
          rw [lt_div_iff₀ hu0] at hKu
          rw [lt_div_iff₀ hK]; linarith
        have hjN : j < (N : ℤ) := by
          have h1 : (2 : ℝ) ^ j < (2 : ℝ) ^ ((N : ℕ) : ℤ) := by
            rw [zpow_natCast]
            calc (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith
              _ < 1 / K := huK
              _ < 2 ^ N := hN
          exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
        rw [if_pos hjN]
        have hcard : ((Hset G d K (((2 : ℝ) ^ j) ^ 2) A).card : ℝ) ≤ (Hset G d K 1 A).card := by
          exact_mod_cast Finset.card_le_card (q2r_Hset_anti hd G hdeg one_pos hu1 A)
        rw [hc]
        exact mul_le_mul huK.le hcard (by positivity) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcardJ : (((J.filter (fun j => ¬ j ≤ 0)).filter (fun j => j < (N : ℤ))).card : ℝ) ≤ N := by
      have hsub : (J.filter (fun j => ¬ j ≤ 0)).filter (fun j => j < (N : ℤ)) ⊆
          Finset.Ico (1 : ℤ) N := by
        intro j hj
        simp only [Finset.mem_filter] at hj
        rw [Finset.mem_Ico]; omega
      have := Finset.card_le_card hsub
      rw [Int.card_Ico] at this
      have h2 : ((N : ℤ) - 1).toNat ≤ N := by omega
      exact_mod_cast this.trans h2
    have hH1 : ((Hset G d K 1 A).card : ℝ) ≤ 2 * thetaDy G d K A := by
      have h0 : θt 0 ≤ ∑' k, θt k := hsum.le_tsum 0 (fun k _ => hθt0 k)
      have : θt 0 = 1 / 2 * ((Hset G d K 1 A).card : ℝ) := by
        rw [hθt]; simp
      rw [hΘ]; linarith
    calc (((J.filter (fun j => ¬ j ≤ 0)).filter (fun j => j < (N : ℤ))).card : ℝ) * c
        ≤ N * c := mul_le_mul_of_nonneg_right hcardJ hc0
      _ ≤ N * (1 / K * (2 * thetaDy G d K A)) := by
          rw [hc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH1 (by positivity))
            (by positivity)
      _ = 2 * N / K * thetaDy G d K A := by ring
  have e2 : (2 + 2 * N / K) * thetaDy G d K A =
      2 * thetaDy G d K A + 2 * N / K * thetaDy G d K A := by ring
  rw [e2]
  linarith

/-! ## One layer: Schur on the retained density, the removed part by column sums -/

/-- **One layer** (transport.md §1: "Schur's inequality … gives `Σ W_u g² ≤ CK(𝓔(g)+u‖g‖²)` … The
removed part costs `Cu|H_u|`"): for `g² ≤ u` and `K'` bounding the `R_u`-potential of the
retained density `W_u`, `Σ_z W_tot g² ≤ K'(𝓔(g) + u‖g‖²) + u C₁ m |H_u|` (any real `g`). -/
theorem q2r_layer_step {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {K C₁ K' : ℝ}
    {m : ℕ} (hC₁ : 0 ≤ C₁) (A : Finset V) (S : Finset ℕ) (src : ℕ → Finset V)
    (hmult : ∀ x, (S.filter (fun k => x ∈ src k)).card ≤ m) {u : ℝ} (hu : 0 < u)
    (hRW : ∀ z, (resolv G d u *ᵥ (fun y => ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
      (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A)) y)) z ≤ K')
    (g : V → ℝ) (hgu : ∀ z, g z ^ 2 ≤ u) :
    ∑ z, (∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k)) z) *
        g z ^ 2 ≤
      K' * (SCGen.energyP0 G d g + u * ∑ z, g z ^ 2) +
        u * (C₁ * m * ((Hset G d K u A).card : ℝ)) := by
  set H := Hset G d K u A with hH
  set W : V → ℝ := fun y => ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
      (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ H)) y with hW
  set D : V → ℝ := fun y => ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
      (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k ∩ H)) y with hD
  have hs : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hsplit : ∀ z, (∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
      (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k)) z) = W z + D z := by
    intro z
    rw [hW, hD]
    simp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [q2r_ind_split (src k) H, Matrix.mulVec_add, Pi.add_apply]; ring
  have hW0 : ∀ z, 0 ≤ W z := fun z => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg hC₁ (hs k).le) (q2r_resolv_ind_nonneg hd G hdeg (hs k) _ z)
  have hD0 : ∀ z, 0 ≤ D z := fun z => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg hC₁ (hs k).le) (q2r_resolv_ind_nonneg hd G hdeg (hs k) _ z)
  have hSchur := schur_energy_proof hd G hdeg hu W hW0 hRW g
  -- the removed part: `Σ_z D_u ≤ C₁ m |H_u|`
  have hDsum : ∑ z, D z ≤ C₁ * m * (H.card : ℝ) := by
    have e1 : ∑ z, D z = C₁ * ∑ k ∈ S, ((src k ∩ H).card : ℝ) := by
      rw [hD]
      simp only
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, q2r_sum_resolv_ind hd G hdeg (hs k)]
      field_simp
    have e2 : ∑ k ∈ S, (src k ∩ H).card ≤ m * H.card := by
      have e : ∀ k, (src k ∩ H).card = ∑ x ∈ H, if x ∈ src k then 1 else 0 := by
        intro k
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      simp only [e]
      rw [Finset.sum_comm]
      calc ∑ x ∈ H, ∑ k ∈ S, (if x ∈ src k then 1 else 0)
          = ∑ x ∈ H, (S.filter (fun k => x ∈ src k)).card :=
            Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
        _ ≤ ∑ x ∈ H, m := Finset.sum_le_sum fun x _ => hmult x
        _ = m * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have e3 : (∑ k ∈ S, ((src k ∩ H).card : ℝ)) ≤ m * (H.card : ℝ) := by exact_mod_cast e2
    rw [e1]
    calc C₁ * ∑ k ∈ S, ((src k ∩ H).card : ℝ) ≤ C₁ * (m * (H.card : ℝ)) :=
          mul_le_mul_of_nonneg_left e3 hC₁
      _ = C₁ * m * H.card := by ring
  have hDg : ∑ z, D z * g z ^ 2 ≤ u * (C₁ * m * (H.card : ℝ)) := by
    calc ∑ z, D z * g z ^ 2 ≤ ∑ z, D z * u :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hgu z) (hD0 z)
      _ = u * ∑ z, D z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ u * (C₁ * m * (H.card : ℝ)) := mul_le_mul_of_nonneg_left hDsum hu.le
  calc ∑ z, (∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k)) z) * g z ^ 2
      = ∑ z, W z * g z ^ 2 + ∑ z, D z * g z ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by rw [hsplit z]; ring
    _ ≤ _ := add_le_add hSchur hDg

lemma q2r_sum_combine {ι : Type*} (J : Finset ι) (a b u h : ι → ℝ) (K' M : ℝ) :
    ∑ j ∈ J, (K' * (a j + b j) + u j * (M * h j)) =
      K' * ∑ j ∈ J, a j + K' * ∑ j ∈ J, b j + M * ∑ j ∈ J, u j * h j := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma q2r_energy_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) : 0 ≤ SCGen.energyP0 G d f := by
  rw [SCGen.energyP0_eq]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    div_nonneg (sq_nonneg _) (by positivity)

/-! ## The node -/

/-- **[Q2]** from [Q2W] (proof of the frozen node `q2r_node`; statement `Q2Stmt d`, the Prop form
of `SCTransport.q2r_node`). Constant `C = 16 (K' + C₁ m (2 + 2N/K))`, `K'` from [Q2W], `1/K < 2^N`. -/
theorem q2r_node_proof {d : ℕ} (hd : 2 ≤ d) (h_q2_density : Q2WStmt d) : Q2Stmt d := by
  intro K C₁ m hK hC₁
  obtain ⟨K', hK'0, hK'⟩ := h_q2_density K C₁ m hK hC₁
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / K) (by norm_num : (1 : ℝ) < 2)
  have hCK0 : (0 : ℝ) ≤ 2 + 2 * N / K := by positivity
  refine ⟨16 * (K' + C₁ * m * (2 + 2 * N / K)), by positivity, ?_⟩
  intro V _ _ G _ hdeg A S src w hsrc hmult hw f
  set Wt : V → ℝ := fun z => ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
      (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k)) z with hWt
  have hs : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hWt0 : ∀ z, 0 ≤ Wt z := fun z => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg hC₁ (hs k).le) (q2r_resolv_ind_nonneg hd G hdeg (hs k) _ z)
  -- step 1: `w ≤ W_tot`
  have h1 : ∑ z, (∑ k ∈ S, w k z) * f z ^ 2 ≤ ∑ z, Wt z * f z ^ 2 :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun k hk => (hw k hk z).2) (sq_nonneg _)
  -- the finite set of layers `J ∋ j₀(z) − 1`
  have hex : ∀ z, ∃ j₀ : ℤ, f z ≠ 0 → (2 : ℝ) ^ j₀ ≤ |f z| ∧ |f z| < (2 : ℝ) ^ (j₀ + 1) := by
    intro z
    by_cases hz : f z = 0
    · exact ⟨0, fun h => absurd hz h⟩
    · obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (abs_pos.2 hz) (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, fun _ => hn⟩
  choose j₀ hj₀ using hex
  set J : Finset ℤ := Finset.univ.image (fun z => j₀ z - 1) with hJ
  have hf2 : ∀ z, f z ^ 2 ≤ 16 * ∑ j ∈ J, q2r_layer j |f z| ^ 2 := by
    intro z
    have h0 : 0 ≤ ∑ j ∈ J, q2r_layer j |f z| ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    by_cases hz : f z = 0
    · have : f z ^ 2 = 0 := by rw [hz]; ring
      linarith
    · obtain ⟨a, b⟩ := hj₀ z hz
      exact q2r_sq_le_sum_layer a b (Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩)
  -- step 2: the layer cake `f² ≤ 16 Σ_J g_j²`
  have h2 : ∑ z, Wt z * f z ^ 2 ≤ 16 * ∑ j ∈ J, ∑ z, Wt z * q2r_layer j |f z| ^ 2 := by
    calc ∑ z, Wt z * f z ^ 2 ≤ ∑ z, Wt z * (16 * ∑ j ∈ J, q2r_layer j |f z| ^ 2) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf2 z) (hWt0 z)
      _ = ∑ z, ∑ j ∈ J, 16 * (Wt z * q2r_layer j |f z| ^ 2) :=
          Finset.sum_congr rfl fun z _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ J, ∑ z, 16 * (Wt z * q2r_layer j |f z| ^ 2) := Finset.sum_comm
      _ = 16 * ∑ j ∈ J, ∑ z, Wt z * q2r_layer j |f z| ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  -- step 3: each layer, `u_j = (2^j)² = 4^j`
  have h3 : ∀ j ∈ J, ∑ z, Wt z * q2r_layer j |f z| ^ 2 ≤
      K' * (SCGen.energyP0 G d (fun z => q2r_layer j |f z|) +
        ((2 : ℝ) ^ j) ^ 2 * ∑ z, q2r_layer j |f z| ^ 2) +
      ((2 : ℝ) ^ j) ^ 2 * (C₁ * m * ((Hset G d K (((2 : ℝ) ^ j) ^ 2) A).card : ℝ)) := by
    intro j _
    have hu : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 2 := by have := q2r_two_zpow_pos j; positivity
    exact q2r_layer_step hd G hdeg hC₁ A S src hmult hu
      (fun z => hK' V G hdeg A S src hsrc hmult _ hu z) (fun z => q2r_layer j |f z|)
      (fun z => pow_le_pow_left₀ (q2r_layer_nonneg j _) (q2r_layer_le j _) 2)
  -- step 4: sum over the layers
  have hE := q2r_sum_energy_layer_le G d J f
  have hF : ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * ∑ z, q2r_layer j |f z| ^ 2 ≤ ∑ z, f z ^ 4 := by
    calc ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * ∑ z, q2r_layer j |f z| ^ 2
        = ∑ z, ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * q2r_layer j |f z| ^ 2 := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ z, f z ^ 4 := Finset.sum_le_sum fun z _ => q2r_sum_wsq_layer_le J (f z)
  have hH := q2r_sum_H_le hd G hdeg hK hN A J
  have hsum3 := Finset.sum_le_sum h3
  rw [q2r_sum_combine J (fun j => SCGen.energyP0 G d (fun z => q2r_layer j |f z|))
    (fun j => ((2 : ℝ) ^ j) ^ 2 * ∑ z, q2r_layer j |f z| ^ 2) (fun j => ((2 : ℝ) ^ j) ^ 2)
    (fun j => ((Hset G d K (((2 : ℝ) ^ j) ^ 2) A).card : ℝ)) K' (C₁ * m)] at hsum3
  have hΘ0 := q2r_theta_nonneg G d K A
  have hE0 := q2r_energy_nonneg G d f
  have hF0 : 0 ≤ ∑ z, f z ^ 4 := Finset.sum_nonneg fun z _ => by positivity
  have hM0 : 0 ≤ C₁ * m := by positivity
  have hb1 := mul_le_mul_of_nonneg_left hE hK'0
  have hb2 := mul_le_mul_of_nonneg_left hF hK'0
  have hb3 := mul_le_mul_of_nonneg_left hH hM0
  have hfin : ∑ z, (∑ k ∈ S, w k z) * f z ^ 2 ≤
      16 * (K' * SCGen.energyP0 G d f + K' * ∑ z, f z ^ 4 +
        C₁ * m * ((2 + 2 * N / K) * thetaDy G d K A)) := by
    linarith
  have hK'Θ := mul_nonneg hK'0 hΘ0
  have hME := mul_nonneg (mul_nonneg hM0 hCK0) hE0
  have hMF := mul_nonneg (mul_nonneg hM0 hCK0) hF0
  nlinarith

end SCTransport
end CritFPTAS
