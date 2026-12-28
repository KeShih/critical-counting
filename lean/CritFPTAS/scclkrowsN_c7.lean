import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `c7` ([C7])

Frozen statement: `SCClkRowsNodes.lean:333` (`CritFPTAS.SCClkRows.N.c7`, v1, unchanged from round 0).
`may_assume`: `mrow_sq_le` (`MrowSqStmt d`) and `qs_bddAbove` (`QsBddStmt d`), taken as the explicit
hypotheses `H_mrow_sq_le`, `H_qs_bddAbove` (plan signature `frozen/scclkrows/plan/PlanSigs.lean:151`).

Source (clocks.md (C7)): "For any `B ≥ 1` and `η = p_*−2`, `q_s ≤ C B² u_s + C B^{-η} P_s q_{s/4}`.
To see this choose the suffix length uniformly from `[s/4,s/2)` for each total length, so that all
prefix lengths are in `I_s`. For prefixes with inflated product at most `B`, fix the suffix length.
The initial weight reaching each intermediate vertex is at most `B G_{I_s}(x,y)`. The suffix kernel
with the induced mixture of histories has bounded operator norm by §2, giving the first term by
averaging. For the other prefixes enlarge the allowed sets of prefix and suffix lengths to the
whole rectangle. With nominal measure on prefixes, including any history randomness, the integral
of the squared inflated product restricted to this event is at most `C s B^{-η}`. The integral of
the squared norm of the suffix sum is at most `(s/4)(G_{I_s} q_{s/4})(x)`. Cauchy–Schwarz and
division by the square of the number of suffix lengths give the second term of (C7)."

## Proof (constants `η = p_* − 2`, `C = 4 C₁ + 12 C_p`)

`p_*` is the exponent of `SCAng.c5t_inflated`, `C₁` the constant of `H_mrow_sq_le`, and
`C_p = (d+1)(e^h d)^{p_*}` (`h = SCAng.scH d`). Write `s = 4 s₄`, `J = [s₄, 2s₄)` (suffix lengths),
`L = [s, 2s)` (total lengths), `I = I_s = [2s₄, 8s₄)` (prefix lengths).

1. **Nominal prefix functional** `c7Lam m r W g`: the sum over the descent nodes `q` at depth `m`
   below the node `r` of `d^{-m} g(q, W·Ŵ)`, `Ŵ` the inflated angular product of the prefix
   (recursive definition). It is linear and monotone in `g` on the reachable nodes
   (`c7_lam_mono`: alive root, `|T_q| + m ≤ |T_r|`, `Ŵ ≥ 0`), satisfies Cauchy–Schwarz
   (`c7_lam_cs`), and its endpoint counts are bounded by `G_m` (`c7_lam_count`, descents inject
   into simple paths, `c7_lev_walk`, `c7_lev_nodup`).
2. **Prefix/suffix decomposition** (`c7_decomp`, `c7_phi_fuel`): `M_l(x,z) ≤ Σ_{q at depth l−j}
   d^{-(l-j)} Ŵ(q) M^{q}_j(q, z)` where `M^q` is `Mrow` of the configuration `(T_q, b, τ, ord)`
   at the vertex of `q` (a valid configuration, `c7_cfg_valid`). Averaging over `j ∈ J` and
   splitting `Ŵ = Ŵ1{Ŵ ≤ B} + Ŵ1{Ŵ > B}` gives `R ≤ s₄^{-1} Σ_j X_j + s₄^{-1} Y`.
3. **Small prefixes** (`c7_small`): with `a(q) = Σ_z M^q_j(q,z) X_j(z)`, `H_mrow_sq_le` gives
   `a(q)² ≤ C₁ (G_j X_j²)(q)`; grouping the prefixes by their endpoint `y` and Cauchy–Schwarz in
   the prefix functional, `‖X_j‖² = Σ_y F(y)` with `F(y)² ≤ (B G_I(x,y))² C₁ (G_j X_j²)(y)`
   (`Ŵ1{Ŵ≤B} ≤ B`, endpoint counts `≤ G_I`); Cauchy–Schwarz over `y` and the column sums
   `Σ_y G_j(y,z) ≤ 2` (`c7_col_sum`, from `Walks.sum_path_eq_sum_live`, `Walks.survLen_le_one`)
   give `‖X_j‖⁴ ≤ (B²‖G_I(x,·)‖²)(2C₁‖X_j‖²)`, i.e. `‖X_j‖² ≤ 2 C₁ B² ‖G_I(x,·)‖²`.
4. **Large prefixes** (`c7_large`): enlarge to all prefix lengths `m ∈ I` and all `j ∈ J`;
   Cauchy–Schwarz in the prefix functional: `‖Y‖² ≤ (Σ_m E_m Ŵ²1{Ŵ>B}) (Σ_m E_m ‖S^q‖²)`, where
   `‖S^q‖² = blockSq(q, s₄) ≤ s₄ q_{s₄}(q)` (`le_csSup` with `H_qs_bddAbove`), and
   `Ŵ²1{Ŵ>B} ≤ B^{-η} Ŵ^{p_*}` (`c7_tail_pt`) with `E_m Ŵ^{p_*} ≤ C_p` (`c7_mom_root`: (C5) at
   exponent `p_*` below the root, `c7_row_le_one`, from `SCAng.c5t_inflated`; the root row has
   at most `d+1` children, each factor `≤ e^h d`).
5. `c7_block` combines: `s₄²‖R‖² ≤ 2‖Σ_j X_j‖² + 2‖Y‖²`, `‖Σ_j X_j‖² ≤ s₄ Σ_j ‖X_j‖²`; then
   `q_s = s^{-1} sup blockSq` and `Real.sSup_le` (`c7_proof`).

Reused (exact names): `SCGen.opathsN`, `SCGen.opaths`, `SCGen.kids`, `SCGen.mem_kids`,
`SCGen.kids_root_mem`, `SCGen.length_kids`, `SCGen.IsSlotOrder`, `SCGen.occf`, `SCGen.vacf`,
`SCGen.Zf`, `SCGen.occf_self`, `SCGen.occf_of_notMem`, `SCGen.Zf_delete`, `SCGen.one_le_Zf`,
`SCGen.vacf_bounds`, `SCGen.vacf_kids_prod`, `SCGen.sdiff_ord_eq_delN`, `SCGen.prod_fin_pad`,
`SCGen.sum_map_flatMap` (`SCGenOrdPath`); `SCAng.c5t_inflated`, `SCAng.rowMean`, `SCAng.angW`,
`SCAng.scH`, `SCAng.scH_pos`, `CritFPTAS.parentOcc`, `lamc_pos` (root); `Walks.greenLen`,
`Walks.sum_path_eq_sum_live`, `Walks.liveSet`, `Walks.mem_liveSet`, `Walks.live_ne_nil`,
`Walks.liveWt`, `Walks.survLen`, `Walks.survLen_le_one` (root); `Mrow`, `angProd`, `bDisc`,
`DescCfg`, `blockSq`, `qs`, `us`, `Ps`, `greenIco` (`SCClkRowsDefs`); `MrowSqStmt`, `QsBddStmt`
(`SCClkRowsDefsStmt`). **Adapted copies** (renamed `c7_*`) from the node file
`scclkrowsN_mrow_sq_le.lean` (not importable: node files may not import each other):
`mrow_sq_le_sum_filter`, `_sum_comm`, `_sum_fin_pad`, `_kids_snd`, `_occ_eq`, `_occ_bounds`,
`_occ_parent`, `_kid_props`, `_root_len` (verbatim), `_walk`, `_nodup`, `_count` (re-targeted from
first-hit paths `opathsN` to the depth-`m` prefix lists `c7Lev`), `_row_le_one` (generalised
from exponent `2` and `c5_global_b` to the exponent `p_*` of `c5t_inflated`). Mathlib/core:
`sum_sq_le_sum_mul_sum_of_sq_le_mul`, `sq_sum_le_card_mul_sum_sq`, `Fin.sum_univ_fun_getElem`,
`Finset.sum_image`, `Finset.sum_fiberwise_of_maps_to`, `Real.sSup_le`, `Real.sSup_nonneg`,
`le_csSup`, `Real.rpow_add`, `Real.mul_rpow`, `Real.rpow_le_rpow`, `List.flatMap_congr`,
`List.getLast?_cons`, `List.nodup_flatMap`, `List.sum_map_mul_left`, `List.sum_map_add`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ### List helpers -/

/-- A filtered list sum as a sum of `if`s. -/
theorem c7_sum_filter {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (F : α → ℝ) :
    ((L.filter (fun a => decide (P a))).map F).sum = (L.map (fun a => if P a then F a else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : P a <;> simp [h, ih]

/-- Exchanging a finset sum and a list sum. -/
theorem c7_sum_comm {α ι : Type*} (L : List α) (s : Finset ι) (g : α → ι → ℝ) :
    ∑ z ∈ s, (L.map (fun p => g p z)).sum = (L.map (fun p => ∑ z ∈ s, g p z)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

/-- Padding a short list by zeros. -/
theorem c7_sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
    ∑ i : Fin k, ((L[(i : ℕ)]?).map g).getD 0 = (L.map g).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons]
    rw [ih (by simp at hk; omega)]
    rfl

/-- Cauchy–Schwarz for list sums: `(Σ a)² ≤ (Σ A)(Σ B)` when `a² ≤ A B`, `A, B ≥ 0`. -/
theorem c7_list_cs {α : Type*} (L : List α) (a A B : α → ℝ)
    (h : ∀ x ∈ L, a x ^ 2 ≤ A x * B x) (hA : ∀ x ∈ L, 0 ≤ A x) (hB : ∀ x ∈ L, 0 ≤ B x) :
    (L.map a).sum ^ 2 ≤ (L.map A).sum * (L.map B).sum := by
  rw [← Fin.sum_univ_fun_getElem L a, ← Fin.sum_univ_fun_getElem L A,
    ← Fin.sum_univ_fun_getElem L B]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hA _ (List.getElem_mem _))
    (fun i _ => hB _ (List.getElem_mem _)) (fun i _ => h _ (List.getElem_mem _))

section desc

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ord : Finset V → V → List V) (d : ℕ) (b' : V → ℝ) (θ : ℝ)

/-! ### The nominal prefix functional -/

/-- The inflated angular factor `e^θ d √(p₀ p(q))` of a step to the node `q` from a node of
occupancy `p₀`. -/
def c7Fac (p0 : ℝ) (q : Finset V × V) : ℝ :=
  Real.exp θ * ((d : ℝ) * Real.sqrt (p0 * SCGen.occf G b' q.1 q.2))

/-- **The nominal prefix functional** `Σ_{q at depth m below r} d^{-m} g(q, W·Ŵ_q)` (`Ŵ_q` the
inflated angular product from `r` to `q`). -/
def c7Lam : ℕ → Finset V × V → ℝ → (Finset V × V → ℝ → ℝ) → ℝ
  | 0, r, W, g => g r W
  | m + 1, r, W, g => ((SCGen.kids (r.1.erase r.2) (ord r.1 r.2)).map (fun q =>
      (d : ℝ)⁻¹ * c7Lam m q (W * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q) g)).sum

/-- The fixed-length transition with fuel `n` from the node `r` (the summand of `Mrow`). -/
def c7Phi (n : ℕ) (r : Finset V × V) (l : ℕ) (z : V) : ℝ :=
  ((SCGen.opathsN ord n r.1 r.2 z).map (fun Γ => if Γ.length = l then
    ((d : ℝ)⁻¹) ^ l * Real.exp (θ * l) * angProd G d b' (SCGen.occf G b' r.1 r.2) Γ else 0)).sum

/-- The descent prefixes of depth `m` below `r` (lists of nodes, root not listed). -/
def c7Lev : ℕ → Finset V × V → List (List (Finset V × V))
  | 0, _ => [[]]
  | m + 1, r => (SCGen.kids (r.1.erase r.2) (ord r.1 r.2)).flatMap
      (fun q => (c7Lev m q).map (q :: ·))

/-- The end node of a prefix from `r`. -/
def c7EndN (r : Finset V × V) (π : List (Finset V × V)) : Finset V × V := π.getLast?.getD r

variable {G ord d b' θ}

theorem c7_fac_nonneg (p0 : ℝ) (q : Finset V × V) : 0 ≤ c7Fac G d b' θ p0 q := by
  unfold c7Fac; positivity

theorem c7_lam_zero (r : Finset V × V) (W : ℝ) (g : Finset V × V → ℝ → ℝ) :
    c7Lam G ord d b' θ 0 r W g = g r W := rfl

theorem c7_lam_succ (m : ℕ) (r : Finset V × V) (W : ℝ) (g : Finset V × V → ℝ → ℝ) :
    c7Lam G ord d b' θ (m + 1) r W g = ((SCGen.kids (r.1.erase r.2) (ord r.1 r.2)).map (fun q =>
      (d : ℝ)⁻¹ * c7Lam G ord d b' θ m q (W * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q) g)).sum :=
  rfl

theorem c7_lam_nonneg : ∀ (m : ℕ) (r : Finset V × V) (W : ℝ) (g : Finset V × V → ℝ → ℝ),
    0 ≤ W → (∀ q W', 0 ≤ W' → 0 ≤ g q W') → 0 ≤ c7Lam G ord d b' θ m r W g := by
  intro m
  induction m with
  | zero => intro r W g hW hg; exact hg r W hW
  | succ m ih =>
    intro r W g hW hg
    rw [c7_lam_succ]
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (by positivity) (ih q _ g (mul_nonneg hW (c7_fac_nonneg _ _)) hg)

theorem c7_lam_nonneg' : ∀ (m : ℕ) (r : Finset V × V) (W : ℝ) (g : Finset V × V → ℝ → ℝ),
    (∀ q W', 0 ≤ g q W') → 0 ≤ c7Lam G ord d b' θ m r W g := by
  intro m
  induction m with
  | zero => intro r W g hg; exact hg r W
  | succ m ih =>
    intro r W g hg
    rw [c7_lam_succ]
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (by positivity) (ih q _ g hg)

theorem c7_lam_congr (m : ℕ) (r : Finset V × V) (W : ℝ) {g g' : Finset V × V → ℝ → ℝ}
    (h : ∀ q W', g q W' = g' q W') : c7Lam G ord d b' θ m r W g = c7Lam G ord d b' θ m r W g' := by
  have : g = g' := funext fun q => funext fun W' => h q W'
  rw [this]

theorem c7_lam_add : ∀ (m : ℕ) (r : Finset V × V) (W : ℝ) (g₁ g₂ : Finset V × V → ℝ → ℝ),
    c7Lam G ord d b' θ m r W (fun q W' => g₁ q W' + g₂ q W') =
      c7Lam G ord d b' θ m r W g₁ + c7Lam G ord d b' θ m r W g₂ := by
  intro m
  induction m with
  | zero => intro r W g₁ g₂; rfl
  | succ m ih =>
    intro r W g₁ g₂
    simp only [c7_lam_succ, ih, mul_add, List.sum_map_add]

theorem c7_lam_mul : ∀ (m : ℕ) (r : Finset V × V) (W c : ℝ) (g : Finset V × V → ℝ → ℝ),
    c7Lam G ord d b' θ m r W (fun q W' => c * g q W') = c * c7Lam G ord d b' θ m r W g := by
  intro m
  induction m with
  | zero => intro r W c g; rfl
  | succ m ih =>
    intro r W c g
    simp only [c7_lam_succ, ih]
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    ring

theorem c7_lam_sum {ι : Type*} (s : Finset ι) : ∀ (m : ℕ) (r : Finset V × V) (W : ℝ)
    (g : ι → Finset V × V → ℝ → ℝ),
    c7Lam G ord d b' θ m r W (fun q W' => ∑ i ∈ s, g i q W') =
      ∑ i ∈ s, c7Lam G ord d b' θ m r W (g i) := by
  intro m
  induction m with
  | zero => intro r W g; rfl
  | succ m ih =>
    intro r W g
    simp only [c7_lam_succ, ih, mul_sum]
    exact (c7_sum_comm _ _ _).symm

/-- Splitting by the endpoint vertex. -/
theorem c7_lam_vert [Fintype V] (m : ℕ) (r : Finset V × V) (W : ℝ) (g : Finset V × V → ℝ → ℝ) :
    c7Lam G ord d b' θ m r W g =
      ∑ y, c7Lam G ord d b' θ m r W (fun q W' => if q.2 = y then g q W' else 0) := by
  rw [← c7_lam_sum]
  refine c7_lam_congr m r W fun q W' => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Splitting by the endpoint vertex, with a vertex factor. -/
theorem c7_lam_vert_mul [Fintype V] (m : ℕ) (r : Finset V × V) (W : ℝ) (φ : V → ℝ)
    (k : Finset V × V → ℝ → ℝ) :
    c7Lam G ord d b' θ m r W (fun q W' => φ q.2 * k q W') =
      ∑ y, φ y * c7Lam G ord d b' θ m r W (fun q W' => if q.2 = y then k q W' else 0) := by
  rw [c7_lam_vert]
  refine sum_congr rfl fun y _ => ?_
  rw [← c7_lam_mul]
  refine c7_lam_congr m r W fun q W' => ?_
  split_ifs with h
  · rw [h]
  · ring

/-- **Monotonicity on reachable nodes** (alive root, `|T_q| + m ≤ |T_r|`, `W' ≥ 0`). -/
theorem c7_lam_mono (hord : SCGen.IsSlotOrder G ord) : ∀ (m : ℕ) (r : Finset V × V) (W : ℝ)
    (g g' : Finset V × V → ℝ → ℝ), r.2 ∈ r.1 → 0 ≤ W →
    (∀ q W', q.2 ∈ q.1 → q.1.card + m ≤ r.1.card → 0 ≤ W' → g q W' ≤ g' q W') →
    c7Lam G ord d b' θ m r W g ≤ c7Lam G ord d b' θ m r W g' := by
  intro m
  induction m with
  | zero => intro r W g g' hr hW h; exact h r W hr (by simp) hW
  | succ m ih =>
    intro r W g g' hr hW h
    rw [c7_lam_succ, c7_lam_succ]
    refine List.sum_le_sum fun q hq => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hk := SCGen.mem_kids hq
    have hq2 : q.2 ∈ q.1 := SCGen.kids_root_mem (fun y hy => by
      have := ((hord r.1 r.2).2 y).1 hy; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord r.1 r.2).1 hq
    have hcard : q.1.card + 1 ≤ r.1.card := by
      have h1 := card_le_card hk.1
      rw [card_erase_of_mem hr] at h1
      have h2 := card_pos.2 ⟨_, hr⟩
      omega
    exact ih q _ g g' hq2 (mul_nonneg hW (c7_fac_nonneg _ _)) fun q' W' h1 h2 h3 =>
      h q' W' h1 (by omega) h3

theorem c7_lam_nonneg_on (hord : SCGen.IsSlotOrder G ord) (m : ℕ) (r : Finset V × V) (W : ℝ)
    (g : Finset V × V → ℝ → ℝ) (hr : r.2 ∈ r.1) (hW : 0 ≤ W)
    (h : ∀ q W', q.2 ∈ q.1 → q.1.card + m ≤ r.1.card → 0 ≤ W' → 0 ≤ g q W') :
    0 ≤ c7Lam G ord d b' θ m r W g := by
  have h0 : c7Lam G ord d b' θ m r W (fun _ _ => 0) = 0 := by
    have := c7_lam_mul (G := G) (ord := ord) (d := d) (b' := b') (θ := θ) m r W 0 (fun _ _ => 0)
    simpa using this
  rw [← h0]
  exact c7_lam_mono hord m r W _ g hr hW h

/-- **Cauchy–Schwarz** for the prefix functional. -/
theorem c7_lam_cs : ∀ (m : ℕ) (r : Finset V × V) (W : ℝ) (u v : Finset V × V → ℝ → ℝ),
    c7Lam G ord d b' θ m r W (fun q W' => u q W' * v q W') ^ 2 ≤
      c7Lam G ord d b' θ m r W (fun q W' => u q W' ^ 2) *
        c7Lam G ord d b' θ m r W (fun q W' => v q W' ^ 2) := by
  intro m
  induction m with
  | zero => intro r W u v; rw [c7_lam_zero, c7_lam_zero, c7_lam_zero]; exact le_of_eq (by ring)
  | succ m ih =>
    intro r W u v
    rw [c7_lam_succ, c7_lam_succ, c7_lam_succ]
    refine c7_list_cs _ _ _ _ (fun q _ => ?_) (fun q _ => ?_) (fun q _ => ?_)
    · have := ih q (W * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q) u v
      have hd0 : 0 ≤ ((d : ℝ)⁻¹) ^ 2 := by positivity
      calc ((d : ℝ)⁻¹ * c7Lam G ord d b' θ m q _ (fun q W' => u q W' * v q W')) ^ 2
          = ((d : ℝ)⁻¹) ^ 2 * c7Lam G ord d b' θ m q
              (W * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q) (fun q W' => u q W' * v q W') ^ 2 := by
            ring
        _ ≤ ((d : ℝ)⁻¹) ^ 2 * (c7Lam G ord d b' θ m q
              (W * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q) (fun q W' => u q W' ^ 2) *
            c7Lam G ord d b' θ m q
              (W * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q) (fun q W' => v q W' ^ 2)) :=
            mul_le_mul_of_nonneg_left this hd0
        _ = _ := by ring
    · exact mul_nonneg (by positivity) (c7_lam_nonneg' _ _ _ _ fun _ _ => sq_nonneg _)
    · exact mul_nonneg (by positivity) (c7_lam_nonneg' _ _ _ _ fun _ _ => sq_nonneg _)

/-! ### Prefix lists and the count -/

theorem c7_endN_nil (r : Finset V × V) : c7EndN r [] = r := rfl

theorem c7_endN_cons (r q : Finset V × V) (π : List (Finset V × V)) :
    c7EndN r (q :: π) = c7EndN q π := by
  simp [c7EndN, List.getLast?_cons]

theorem c7_lam_lev : ∀ (m : ℕ) (r : Finset V × V) (W : ℝ) (g : Finset V × V → ℝ),
    c7Lam G ord d b' θ m r W (fun q _ => g q) =
      ((d : ℝ)⁻¹) ^ m * ((c7Lev ord m r).map (fun π => g (c7EndN r π))).sum := by
  intro m
  induction m with
  | zero => intro r W g; simp [c7_lam_zero, c7Lev, c7EndN]
  | succ m ih =>
    intro r W g
    rw [c7_lam_succ]
    simp only [ih]
    rw [c7Lev, SCGen.sum_map_flatMap, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    rw [List.map_map]
    have : ((fun π => g (c7EndN r π)) ∘ fun γ => q :: γ) = fun γ => g (c7EndN q γ) := by
      funext γ; simp [c7_endN_cons]
    rw [this, pow_succ]
    ring

theorem c7_lev_len : ∀ (m : ℕ) (r : Finset V × V) (π : List (Finset V × V)),
    π ∈ c7Lev ord m r → π.length = m := by
  intro m
  induction m with
  | zero => intro r π h; simp [c7Lev] at h; simp [h]
  | succ m ih =>
    intro r π h
    rw [c7Lev] at h
    obtain ⟨q, _, hπ⟩ := List.mem_flatMap.1 h
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hπ
    simp [ih q γ hγ]

/-- The second components of the children are the slot list. -/
theorem c7_kids_snd (R : Finset V) (l : List V) : (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

/-- Every prefix from `r` is the vertex sequence of a simple path of `G` inside `r.1`. -/
theorem c7_lev_walk (hord : SCGen.IsSlotOrder G ord) : ∀ (m : ℕ) (r : Finset V × V)
    (π : List (Finset V × V)), r.2 ∈ r.1 → π ∈ c7Lev ord m r → ∀ y, (c7EndN r π).2 = y →
    ∃ w : G.Walk r.2 y, w.IsPath ∧ w.support = r.2 :: π.map Prod.snd ∧
      ∀ u ∈ w.support, u ∈ r.1 := by
  intro m
  induction m with
  | zero =>
    intro r π hr h y hy
    simp only [c7Lev, List.mem_singleton] at h
    subst h
    rw [c7_endN_nil] at hy
    subst hy
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp, by simp [hr]⟩
  | succ m ih =>
    intro r π hr h y hy
    rw [c7Lev] at h
    obtain ⟨q, hq, hπ⟩ := List.mem_flatMap.1 h
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hπ
    rw [c7_endN_cons] at hy
    have hk := SCGen.mem_kids hq
    have hpo := ((hord r.1 r.2).2 q.2).1 hk.2
    have hroot : q.2 ∈ q.1 := SCGen.kids_root_mem (fun y hy => by
        have := ((hord r.1 r.2).2 y).1 hy; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord r.1 r.2).1 hq
    obtain ⟨w', hw', hs, hR⟩ := ih q γ hroot hγ y hy
    refine ⟨Walk.cons hpo.2.2 w', ?_, ?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨hw', fun hmem => ?_⟩
      have := hk.1 (hR r.2 hmem)
      simp at this
    · simp [hs]
    · intro u hu
      rw [Walk.support_cons] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hr
      · exact (erase_subset _ _) (hk.1 (hR u hu))

/-- Distinct prefixes have distinct vertex sequences. -/
theorem c7_lev_nodup (hord : SCGen.IsSlotOrder G ord) : ∀ (m : ℕ) (r : Finset V × V),
    ((c7Lev ord m r).map (fun π => π.map Prod.snd)).Nodup := by
  intro m
  induction m with
  | zero => intro r; simp [c7Lev]
  | succ m ih =>
    intro r
    rw [c7Lev, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · rw [List.map_map]
      have e : ((fun Γ : List (Finset V × V) => Γ.map Prod.snd) ∘ fun γ => p :: γ) =
          (fun w => p.2 :: w) ∘ (fun Γ : List (Finset V × V) => Γ.map Prod.snd) := by
        funext γ; simp
      rw [e, ← List.map_map]
      exact (ih p).map List.cons_injective
    · have hnd : ((SCGen.kids (r.1.erase r.2) (ord r.1 r.2)).map Prod.snd).Nodup := by
        rw [c7_kids_snd]; exact (hord r.1 r.2).1
      rw [List.Nodup, List.pairwise_map] at hnd
      refine hnd.imp fun {a b} hab => ?_
      intro w hwa hwb
      simp only [List.mem_map] at hwa hwb
      obtain ⟨_, ⟨γ, _, rfl⟩, rfl⟩ := hwa
      obtain ⟨_, ⟨γ', _, rfl⟩, h⟩ := hwb
      simp only [List.map_cons, List.cons.injEq] at h
      exact hab h.1.symm

/-- **The count.** `d^{-m} · #(prefixes of depth m from r ending at y) ≤ G_m(r, y)`. -/
theorem c7_lev_count [Fintype V] (hord : SCGen.IsSlotOrder G ord) {r : Finset V × V}
    (hr : r.2 ∈ r.1) (m : ℕ) (y : V) :
    ((d : ℝ)⁻¹) ^ m * ((c7Lev ord m r).map (fun π => if (c7EndN r π).2 = y then (1 : ℝ) else 0)).sum ≤
      Walks.greenLen G d m r.2 y := by
  set A := (c7Lev ord m r).filter (fun π => (c7EndN r π).2 = y) with hA
  have hsum : ((c7Lev ord m r).map (fun π => if (c7EndN r π).2 = y then (1 : ℝ) else 0)).sum =
      A.length := by
    rw [← c7_sum_filter (c7Lev ord m r) (fun π => (c7EndN r π).2 = y) (fun _ => (1 : ℝ))]
    simp [hA, List.map_const', List.sum_replicate]
  rw [hsum]
  have hnd : (A.map (fun Γ : List (Finset V × V) => Γ.map Prod.snd)).Nodup :=
    (c7_lev_nodup hord m r).sublist ((List.filter_sublist).map _)
  set P := (univ : Finset (G.Path r.2 y)).filter (fun p => p.1.length = m) with hP
  have hsub : (A.map (fun Γ : List (Finset V × V) => Γ.map Prod.snd)).toFinset ⊆
      P.image (fun p => p.1.support.tail) := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨Γ, hΓ, rfl⟩ := hw
    rw [hA, List.mem_filter] at hΓ
    obtain ⟨hΓ1, hΓ2⟩ := hΓ
    simp only [decide_eq_true_eq] at hΓ2
    obtain ⟨π, hπ, hs, -⟩ := c7_lev_walk hord m r Γ hr hΓ1 y hΓ2
    have hlen : π.length = m := by
      have h1 := π.length_support
      rw [hs] at h1
      simp only [List.length_cons, List.length_map] at h1
      have := c7_lev_len m r Γ hΓ1
      omega
    refine mem_image.2 ⟨⟨π, hπ⟩, mem_filter.2 ⟨mem_univ _, hlen⟩, ?_⟩
    simp [hs]
  have hcard : (A.length : ℝ) ≤ P.card := by
    have h1 : A.length = (A.map (fun Γ : List (Finset V × V) => Γ.map Prod.snd)).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    have h2 := (card_le_card hsub).trans card_image_le
    rw [← h1] at h2
    exact_mod_cast h2
  have hG : Walks.greenLen G d m r.2 y = P.card * ((d : ℝ)⁻¹) ^ m := by
    unfold Walks.greenLen
    rw [← hP, sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, nsmul_eq_mul]
  rw [hG, mul_comm]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- **The count** for the prefix functional. -/
theorem c7_lam_count [Fintype V] (hord : SCGen.IsSlotOrder G ord) {r : Finset V × V}
    (hr : r.2 ∈ r.1) (m : ℕ) (W : ℝ) (y : V) :
    c7Lam G ord d b' θ m r W (fun q _ => if q.2 = y then 1 else 0) ≤ Walks.greenLen G d m r.2 y := by
  rw [c7_lam_lev (g := fun q => if q.2 = y then (1 : ℝ) else 0)]
  exact c7_lev_count hord hr m y

/-! ### The fixed-length transition, its recursion and the decomposition -/

theorem c7_angProd_nonneg : ∀ (p0 : ℝ) (Γ : List (Finset V × V)), 0 ≤ angProd G d b' p0 Γ
  | _, [] => by simp [angProd]
  | p0, q :: Γ => by
    simp only [angProd]
    exact mul_nonneg (by positivity) (c7_angProd_nonneg _ Γ)

theorem c7_phi_nonneg (n : ℕ) (r : Finset V × V) (l : ℕ) (z : V) :
    0 ≤ c7Phi G ord d b' θ n r l z := by
  unfold c7Phi
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hy
  split_ifs
  · exact mul_nonneg (by positivity) (c7_angProd_nonneg _ _)
  · exact le_refl _

theorem c7_phi_zero (r : Finset V × V) (l : ℕ) (z : V) : c7Phi G ord d b' θ 0 r l z = 0 := by
  simp [c7Phi, SCGen.opathsN]

/-- One step of the fixed-length transition. -/
theorem c7_phi_succ (n : ℕ) (r : Finset V × V) (l : ℕ) (z : V) :
    c7Phi G ord d b' θ (n + 1) r (l + 1) z =
      if r.2 = z then 0 else ((SCGen.kids (r.1.erase r.2) (ord r.1 r.2)).map (fun q =>
        (d : ℝ)⁻¹ * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q * c7Phi G ord d b' θ n q l z)).sum := by
  unfold c7Phi
  rw [SCGen.opathsN]
  split_ifs with h
  · simp
  · rw [SCGen.sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun γ _ => ?_)
    simp only [Function.comp_apply, List.length_cons, Nat.add_right_cancel_iff]
    split_ifs with hγ
    · have he : θ * ((l + 1 : ℕ) : ℝ) = θ + θ * l := by push_cast; ring
      rw [he, Real.exp_add]
      simp only [angProd, c7Fac]
      ring
    · ring

/-- **Prefix/suffix decomposition**: the transition of length `m + l` is at most the prefix
functional at depth `m` of the transitions of length `l` from the prefix ends. -/
theorem c7_decomp : ∀ (m n : ℕ) (r : Finset V × V) (W : ℝ) (l : ℕ) (z : V), 0 ≤ W →
    W * c7Phi G ord d b' θ n r (m + l) z ≤
      c7Lam G ord d b' θ m r W (fun q W' => W' * c7Phi G ord d b' θ (n - m) q l z) := by
  intro m
  induction m with
  | zero => intro n r W l z _; simp [c7_lam_zero]
  | succ m ih =>
    intro n r W l z hW
    have hR : 0 ≤ c7Lam G ord d b' θ (m + 1) r W
        (fun q W' => W' * c7Phi G ord d b' θ (n - (m + 1)) q l z) :=
      c7_lam_nonneg _ _ _ _ hW fun q W' hW' => mul_nonneg hW' (c7_phi_nonneg _ _ _ _)
    cases n with
    | zero => rw [c7_phi_zero, mul_zero]; exact hR
    | succ n =>
      rw [show m + 1 + l = (m + l) + 1 by omega, c7_phi_succ]
      split_ifs with h
      · rw [mul_zero]; exact hR
      · rw [c7_lam_succ, ← List.sum_map_mul_left]
        refine List.sum_le_sum fun q _ => ?_
        have := ih n q (W * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q) l z
          (mul_nonneg hW (c7_fac_nonneg _ _))
        rw [show n + 1 - (m + 1) = n - m by omega]
        calc W * ((d : ℝ)⁻¹ * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q *
              c7Phi G ord d b' θ n q (m + l) z)
            = (d : ℝ)⁻¹ * (W * c7Fac G d b' θ (SCGen.occf G b' r.1 r.2) q *
              c7Phi G ord d b' θ n q (m + l) z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- Fuel beyond `|T| + 1` does not change the ordered paths. -/
theorem c7_opathsN_fuel (hord : SCGen.IsSlotOrder G ord) (z : V) : ∀ (n : ℕ) (T : Finset V) (y : V),
    y ∈ T → T.card + 1 ≤ n → SCGen.opathsN ord (n + 1) T y z = SCGen.opathsN ord n T y z := by
  intro n
  induction n with
  | zero => intro T y _ h; omega
  | succ n ih =>
    intro T y hy h
    conv_lhs => rw [SCGen.opathsN]
    conv_rhs => rw [SCGen.opathsN]
    split_ifs with hyz
    · rfl
    · refine List.flatMap_congr fun p hp => ?_
      have hk := SCGen.mem_kids hp
      have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun u hu => by
          have := ((hord T y).2 u).1 hu; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T y).1 hp
      have hcard : p.1.card + 1 ≤ T.card := by
        have h1 := card_le_card hk.1
        rw [card_erase_of_mem hy] at h1
        have h2 := card_pos.2 ⟨_, hy⟩
        omega
      rw [ih p.1 p.2 hroot (by omega)]

theorem c7_phi_fuel (hord : SCGen.IsSlotOrder G ord) (q : Finset V × V) (hq : q.2 ∈ q.1)
    (l : ℕ) (z : V) : ∀ k : ℕ,
    c7Phi G ord d b' θ (q.1.card + 1 + k) q l z = c7Phi G ord d b' θ (q.1.card + 1) q l z := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    unfold c7Phi
    rw [show q.1.card + 1 + (k + 1) = (q.1.card + 1 + k) + 1 by omega,
      c7_opathsN_fuel hord z _ q.1 q.2 hq (by omega)]

end desc

/-- `Mrow` is the fixed-length transition with fuel `|T| + 1`. -/
theorem c7_mrow_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (b : V → ℝ) (τ : ℝ) (ord : Finset V → V → List V) (T : Finset V) (x : V) (l : ℕ)
    (z : V) :
    Mrow G d b τ ord T x l z =
      c7Phi G ord d (bDisc b τ) (SCAng.scH d * min τ 1) (T.card + 1) (T, x) l z := by
  unfold Mrow c7Phi SCGen.opaths
  rw [c7_sum_filter _ (fun Γ : List (Finset V × V) => Γ.length = l)]

/-! ### Column sums of `G_l` -/

/-- `Σ_v G_j(v, a) ≤ 2` (paths ending at `a` are live prefixes from `a`; survival mass `≤ 1`). -/
theorem c7_col_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (a : V) :
    ∑ v, Walks.greenLen G d j v a ≤ 2 := by
  set f : ℕ → ℝ := fun n => if n = j then ((d : ℝ)⁻¹) ^ n else 0 with hf
  have hG : ∀ v, Walks.greenLen G d j v a =
      ∑ l ∈ (Walks.liveSet G a).filter (fun l => l.head? = some v), f (l.length - 1) := by
    intro v
    rw [← Walks.sum_path_eq_sum_live G f v a]
    unfold Walks.greenLen
    rw [sum_filter]
  simp_rw [hG]
  have hmaps : ∀ l ∈ Walks.liveSet G a, l.headD a ∈ (univ : Finset V) := fun _ _ => mem_univ _
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun l => f (l.length - 1))
  have hcongr : ∀ v, (Walks.liveSet G a).filter (fun l => l.head? = some v) =
      (Walks.liveSet G a).filter (fun l => l.headD a = v) := by
    intro v
    refine Finset.filter_congr fun l hl => ?_
    have hne : l ≠ [] := Walks.live_ne_nil ((Walks.mem_liveSet G).1 hl)
    obtain ⟨u, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp
  simp_rw [hcongr]
  rw [hfib]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  calc ∑ l ∈ Walks.liveSet G a, f (l.length - 1)
      ≤ ∑ l ∈ Walks.liveSet G a, (if l.length = j + 1 then 2 * Walks.liveWt d l else 0) := by
        refine sum_le_sum fun l hl => ?_
        have hne : l ≠ [] := Walks.live_ne_nil ((Walks.mem_liveSet G).1 hl)
        have hpos : 1 ≤ l.length := List.length_pos_iff.2 hne
        simp only [hf]
        by_cases h : l.length = j + 1
        · rw [if_pos (by omega), if_pos h, show l.length - 1 = j by omega]
          unfold Walks.liveWt
          by_cases hj : l.length ≤ 1
          · rw [if_pos hj, show j = 0 by omega]; norm_num
          · rw [if_neg hj, show l.length - 2 = j - 1 by omega]
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [show i + 1 - 1 = i by omega, pow_succ]
            have hdi : 0 ≤ ((d : ℝ)⁻¹) ^ i := by positivity
            have hk : (d : ℝ)⁻¹ ≤ 2 * ((d : ℝ) + 1)⁻¹ := by
              have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              rw [inv_eq_one_div, show 2 * ((d : ℝ) + 1)⁻¹ = 2 / (d + 1) by field_simp,
                div_le_div_iff₀ hd0 (by positivity)]
              linarith
            nlinarith
        · rw [if_neg (by omega), if_neg h]
    _ = 2 * Walks.survLen G d a (j + 1) := by
        unfold Walks.survLen
        rw [mul_sum, sum_filter]
    _ ≤ 2 * 1 := by
        have := Walks.survLen_le_one hd hdeg a (j + 1)
        linarith
    _ = 2 := by norm_num

/-! ### Occupancies and the row inequality at exponent `p_*` (adapted from `mrow_sq_le`) -/

section occ

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V}

/-- `p = 1 − vac` at nonnegative activities. -/
theorem c7_occ_eq {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    SCGen.occf G b R v = 1 - SCGen.vacf G b R v := by
  have hpos : ∀ S, 0 < SCGen.Zf G b S := fun S => lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb S)
  by_cases hv : v ∈ R
  · rw [SCGen.occf_self b hv]
    unfold SCGen.vacf
    have hdel := SCGen.Zf_delete (G := G) b hv
    have hR := (hpos R).ne'
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hR]
    linarith
  · rw [SCGen.occf_of_notMem b hv]
    unfold SCGen.vacf
    rw [erase_eq_of_notMem hv, div_self (hpos R).ne']
    ring

/-- Occupancies at activities in `[0, λ]` lie in `[0, 1 − 1/(1+λ)]`. -/
theorem c7_occ_bounds {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    (R : Finset V) (v : V) :
    0 ≤ SCGen.occf G b R v ∧ SCGen.occf G b R v ≤ 1 - 1 / (1 + lam) := by
  rw [c7_occ_eq hb]
  have := SCGen.vacf_bounds (G := G) hb hbl R v
  constructor <;> linarith [this.1, this.2]

/-- The ordered recursion in occupancies at a node with at most `d` slots. -/
theorem c7_occ_parent {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (hord : SCGen.IsSlotOrder G ord)
    {R : Finset V} {v : V} (hv : v ∈ R) {d : ℕ} (hlen : (ord R v).length ≤ d) :
    SCGen.occf G b R v = parentOcc (b v) (fun i : Fin d =>
      (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
        (fun p => SCGen.occf G b p.1 p.2)).getD 0) := by
  set L := SCGen.kids (R.erase v) (ord R v) with hL
  have hpos : ∀ S, 0 < SCGen.Zf G b S := fun S => lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb S)
  have hZ : ∀ S ⊆ R, SCGen.Zf G b S ≠ 0 := fun S _ => (hpos S).ne'
  have hprod := SCGen.vacf_kids_prod (G := G) b (ord R v) (SCGen.sdiff_ord_eq_delN hord R v) hZ
  have hLlen : L.length ≤ d := (SCGen.length_kids _ _).trans_le hlen
  have hpad : ∏ i : Fin d, (1 - (((L[(i : ℕ)]?).map (fun p => SCGen.occf G b p.1 p.2)).getD 0)) =
      (L.map (fun p => SCGen.vacf G b p.1 p.2)).prod := by
    calc ∏ i : Fin d, (1 - (((L[(i : ℕ)]?).map (fun p => SCGen.occf G b p.1 p.2)).getD 0))
        = ∏ i : Fin d, (((L[(i : ℕ)]?).map (fun p => SCGen.vacf G b p.1 p.2)).getD 1) := by
          refine prod_congr rfl fun i _ => ?_
          cases L[(i : ℕ)]? with
          | none => simp
          | some p => simp [c7_occ_eq hb]
      _ = _ := SCGen.prod_fin_pad (fun p : Finset V × V => SCGen.vacf G b p.1 p.2) L hLlen
  set Q := (L.map (fun p => SCGen.vacf G b p.1 p.2)).prod with hQ
  have hQ0 : 0 < Q := List.prod_pos (fun a ha => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
    unfold SCGen.vacf; exact div_pos (hpos _) (hpos _))
  have hE := hpos (R.erase v)
  unfold parentOcc
  rw [prod_inv_distrib, hpad, SCGen.occf_self b hv, SCGen.Zf_delete b hv, hprod]
  have hbv := hb v
  field_simp

/-- Properties of a child node: alive root, at most `d` slots (the parent is deleted). -/
theorem c7_kid_props [Fintype V] {d : ℕ} (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {r q : Finset V × V}
    (hmem : q ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) :
    q.2 ∈ q.1 ∧ (ord q.1 q.2).length ≤ d := by
  refine ⟨SCGen.kids_root_mem (fun y hy => by
      have := ((hord r.1 r.2).2 y).1 hy; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord r.1 r.2).1
      hmem, ?_⟩
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hmem
  have hadj : G.Adj r.2 q.2 := (((hord r.1 r.2).2 q.2).1 hpr).2.2
  have hrp : r.2 ∉ q.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord q.1 q.2).1]
  have hs : (ord q.1 q.2).toFinset ⊆ (G.neighborFinset q.2).erase r.2 := by
    intro y hy
    rw [List.mem_toFinset, (hord q.1 q.2).2 y] at hy
    exact mem_erase.2 ⟨fun h => hrp (h ▸ hy.1), (G.mem_neighborFinset _ _).2 hy.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj.symm),
    G.card_neighborFinset_eq_degree] at hc
  have := hdeg q.2
  omega

/-- The root has at most `d+1` slots. -/
theorem c7_root_len [Fintype V] {d : ℕ} (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (x : V) : (ord T x).length ≤ d + 1 := by
  rw [← List.toFinset_card_of_nodup (hord T x).1]
  have hs : (ord T x).toFinset ⊆ G.neighborFinset x := by
    intro y hy
    rw [List.mem_toFinset, (hord T x).2 y] at hy
    exact (G.mem_neighborFinset _ _).2 hy.2.2
  have hc := card_le_card hs
  rw [G.card_neighborFinset_eq_degree] at hc
  exact hc.trans (hdeg x)

/-- **Noninitial row at exponent `p`** ((C5), `SCAng.c5t_inflated`): at a node with at most `d`
slots, `Σ_{children} d^{-1} (e^θ d √(p p'))^p ≤ 1`, `θ = h min(τ,1)`. -/
theorem c7_row_le_one {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hc5 : ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
      ∀ pv : Fin d → ℝ, (∀ i, 0 ≤ pv i) → (∀ i, pv i ≤ 1 - 1 / (1 + lamc d)) →
        SCAng.rowMean p (fun i => Real.exp (SCAng.scH d * min t 1) *
          SCAng.angW d (lam * Real.exp (-t)) pv i) ≤ 1)
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ)
    (hord : SCGen.IsSlotOrder G ord) {q : Finset V × V} (hq : q.2 ∈ q.1)
    (hlen : (ord q.1 q.2).length ≤ d) :
    ((SCGen.kids (q.1.erase q.2) (ord q.1 q.2)).map (fun q' => (d : ℝ)⁻¹ *
      c7Fac G d (bDisc b τ) (SCAng.scH d * min τ 1) (SCGen.occf G (bDisc b τ) q.1 q.2) q' ^ p)).sum
      ≤ 1 := by
  have hlc := lamc_pos hd
  have hpb0 : (0 : ℝ) ≤ 1 - 1 / (1 + lamc d) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  set b' := bDisc b τ with hb'
  have hb'0 : ∀ v, 0 ≤ b' v := fun v => mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hb'1 : ∀ v, b' v ≤ lamc d := fun v =>
    (mul_le_of_le_one_right (hb v).1 (Real.exp_le_one_iff.2 (by linarith))).trans (hb v).2
  set L := SCGen.kids (q.1.erase q.2) (ord q.1 q.2) with hL
  set pv : Fin d → ℝ := fun i => ((L[(i : ℕ)]?).map (fun p => SCGen.occf G b' p.1 p.2)).getD 0
    with hpv
  have hpv0 : ∀ i, 0 ≤ pv i := by
    intro i
    simp only [hpv]
    cases L[(i : ℕ)]? with
    | none => simp
    | some p => exact (c7_occ_bounds hb'0 hb'1 p.1 p.2).1
  have hpv1 : ∀ i, pv i ≤ 1 - 1 / (1 + lamc d) := by
    intro i
    simp only [hpv]
    cases L[(i : ℕ)]? with
    | none => simpa using hpb0
    | some p => exact (c7_occ_bounds hb'0 hb'1 p.1 p.2).2
  have hP : SCGen.occf G b' q.1 q.2 = parentOcc (b q.2 * Real.exp (-τ)) pv :=
    c7_occ_parent hb'0 hord hq hlen
  have hrow := hc5 (b q.2) τ (hb _).1 (hb _).2 hτ pv hpv0 hpv1
  unfold SCAng.rowMean at hrow
  rw [← c7_sum_fin_pad _ L (k := d) (by rw [hL, SCGen.length_kids]; exact hlen)]
  refine le_trans ?_ hrow
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  cases hLi : L[(i : ℕ)]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by unfold SCAng.angW; positivity) _)
  | some p' =>
    simp only [Option.map_some, Option.getD_some]
    have hpvi : pv i = SCGen.occf G b' p'.1 p'.2 := by simp [hpv, hLi]
    refine le_of_eq ?_
    unfold c7Fac SCAng.angW
    rw [hP, ← hpvi]

end occ

/-! ### The `p`-moment of the inflated product -/

section mom

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V}

/-- **Below the root** `E_m Ŵ^p ≤ W^p`. -/
theorem c7_mom_kid [Fintype V] {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hc5 : ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
      ∀ pv : Fin d → ℝ, (∀ i, 0 ≤ pv i) → (∀ i, pv i ≤ 1 - 1 / (1 + lamc d)) →
        SCAng.rowMean p (fun i => Real.exp (SCAng.scH d * min t 1) *
          SCAng.angW d (lam * Real.exp (-t)) pv i) ≤ 1)
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ)
    (hord : SCGen.IsSlotOrder G ord) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    ∀ (m : ℕ) (q : Finset V × V) (W : ℝ),
      (∃ r : Finset V × V, q ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) → 0 ≤ W →
        c7Lam G ord d (bDisc b τ) (SCAng.scH d * min τ 1) m q W (fun _ W' => W' ^ p) ≤ W ^ p := by
  intro m
  induction m with
  | zero => intro q W _ _; exact le_refl _
  | succ m ih =>
    intro q W hq hW
    obtain ⟨r, hr⟩ := hq
    obtain ⟨hq2, hqlen⟩ := c7_kid_props hord hdeg hr
    rw [c7_lam_succ]
    have hrow := c7_row_le_one hd hc5 hb hτ hord hq2 hqlen
    calc ((SCGen.kids (q.1.erase q.2) (ord q.1 q.2)).map (fun q' => (d : ℝ)⁻¹ *
          c7Lam G ord d (bDisc b τ) (SCAng.scH d * min τ 1) m q'
            (W * c7Fac G d (bDisc b τ) (SCAng.scH d * min τ 1)
              (SCGen.occf G (bDisc b τ) q.1 q.2) q') (fun _ W' => W' ^ p))).sum
        ≤ ((SCGen.kids (q.1.erase q.2) (ord q.1 q.2)).map (fun q' => W ^ p * ((d : ℝ)⁻¹ *
          c7Fac G d (bDisc b τ) (SCAng.scH d * min τ 1)
            (SCGen.occf G (bDisc b τ) q.1 q.2) q' ^ p))).sum := by
          refine List.sum_le_sum fun q' hq' => ?_
          have h1 := ih q' (W * c7Fac G d (bDisc b τ) (SCAng.scH d * min τ 1)
            (SCGen.occf G (bDisc b τ) q.1 q.2) q') ⟨q, hq'⟩ (mul_nonneg hW (c7_fac_nonneg _ _))
          rw [Real.mul_rpow hW (c7_fac_nonneg _ _)] at h1
          calc _ ≤ (d : ℝ)⁻¹ * (W ^ p * c7Fac G d (bDisc b τ) (SCAng.scH d * min τ 1)
                (SCGen.occf G (bDisc b τ) q.1 q.2) q' ^ p) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
      _ = W ^ p * ((SCGen.kids (q.1.erase q.2) (ord q.1 q.2)).map (fun q' => (d : ℝ)⁻¹ *
          c7Fac G d (bDisc b τ) (SCAng.scH d * min τ 1)
            (SCGen.occf G (bDisc b τ) q.1 q.2) q' ^ p)).sum := List.sum_map_mul_left _ _ _
      _ ≤ W ^ p * 1 := mul_le_mul_of_nonneg_left hrow (Real.rpow_nonneg hW _)
      _ = W ^ p := mul_one _

/-- **At the root** `E_m Ŵ^p ≤ C_p = (d+1)(e^h d)^p`. -/
theorem c7_mom_root [Fintype V] {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (hc5 : ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
      ∀ pv : Fin d → ℝ, (∀ i, 0 ≤ pv i) → (∀ i, pv i ≤ 1 - 1 / (1 + lamc d)) →
        SCAng.rowMean p (fun i => Real.exp (SCAng.scH d * min t 1) *
          SCAng.angW d (lam * Real.exp (-t)) pv i) ≤ 1)
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ)
    (hord : SCGen.IsSlotOrder G ord) (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (x : V)
    (m : ℕ) :
    c7Lam G ord d (bDisc b τ) (SCAng.scH d * min τ 1) m (T, x) 1 (fun _ W' => W' ^ p) ≤
      (d + 1) * (Real.exp (SCAng.scH d) * d) ^ p := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hh := (SCAng.scH_pos hd).le
  have hE1 : 1 ≤ Real.exp (SCAng.scH d) * d :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp hh) hd1
  have hK1 : (1 : ℝ) ≤ (Real.exp (SCAng.scH d) * d) ^ p := Real.one_le_rpow hE1 hp.le
  have hKp : 0 ≤ (Real.exp (SCAng.scH d) * d) ^ p := by linarith
  have hb'0 : ∀ v, 0 ≤ bDisc b τ v := fun v => mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hb'1 : ∀ v, bDisc b τ v ≤ lamc d := fun v =>
    (mul_le_of_le_one_right (hb v).1 (Real.exp_le_one_iff.2 (by linarith))).trans (hb v).2
  have hone : ∀ R v, 0 ≤ SCGen.occf G (bDisc b τ) R v ∧ SCGen.occf G (bDisc b τ) R v ≤ 1 := by
    intro R v
    have h := c7_occ_bounds (G := G) hb'0 hb'1 R v
    have hlam : 0 ≤ lamc d := (lamc_pos hd).le
    have : 0 ≤ 1 / (1 + lamc d) := by positivity
    exact ⟨h.1, by linarith [h.2]⟩
  have hθ1 : SCAng.scH d * min τ 1 ≤ SCAng.scH d := by
    have := mul_le_mul_of_nonneg_left (min_le_right τ 1) hh
    simpa using this
  cases m with
  | zero =>
    rw [c7_lam_zero, Real.one_rpow]
    nlinarith
  | succ m =>
    rw [c7_lam_succ]
    set L := SCGen.kids ((T, x).1.erase (T, x).2) (ord (T, x).1 (T, x).2) with hL
    calc (L.map (fun q => (d : ℝ)⁻¹ * c7Lam G ord d (bDisc b τ) (SCAng.scH d * min τ 1) m q
          (1 * c7Fac G d (bDisc b τ) (SCAng.scH d * min τ 1)
            (SCGen.occf G (bDisc b τ) (T, x).1 (T, x).2) q) (fun _ W' => W' ^ p))).sum
        ≤ (L.map (fun _ => (Real.exp (SCAng.scH d) * d) ^ p)).sum := by
          refine List.sum_le_sum fun q hq => ?_
          have hc0 := c7_fac_nonneg (G := G) (d := d) (b' := bDisc b τ)
            (θ := SCAng.scH d * min τ 1) (SCGen.occf G (bDisc b τ) (T, x).1 (T, x).2) q
          have h1 := c7_mom_kid hd hc5 hb hτ hord hdeg m q _ ⟨(T, x), hq⟩
            (mul_nonneg zero_le_one hc0)
          rw [one_mul] at h1 ⊢
          have hcle : c7Fac G d (bDisc b τ) (SCAng.scH d * min τ 1)
              (SCGen.occf G (bDisc b τ) (T, x).1 (T, x).2) q ≤ Real.exp (SCAng.scH d) * d := by
            unfold c7Fac
            obtain ⟨ha0, ha1⟩ := hone (T, x).1 (T, x).2
            obtain ⟨hc0', hc1⟩ := hone q.1 q.2
            have hs : Real.sqrt (SCGen.occf G (bDisc b τ) (T, x).1 (T, x).2 *
                SCGen.occf G (bDisc b τ) q.1 q.2) ≤ 1 :=
              Real.sqrt_le_one.mpr (by nlinarith)
            have he : Real.exp (SCAng.scH d * min τ 1) ≤ Real.exp (SCAng.scH d) :=
              Real.exp_le_exp.2 hθ1
            have hd0 : (0 : ℝ) ≤ d := by linarith
            calc Real.exp (SCAng.scH d * min τ 1) * ((d : ℝ) * Real.sqrt _)
                ≤ Real.exp (SCAng.scH d) * ((d : ℝ) * 1) := by gcongr
              _ = _ := by ring
          have h2 := Real.rpow_le_rpow hc0 hcle hp.le
          have hdinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
          calc (d : ℝ)⁻¹ * c7Lam G ord d (bDisc b τ) (SCAng.scH d * min τ 1) m q _ _
              ≤ 1 * (Real.exp (SCAng.scH d) * d) ^ p := by
                refine mul_le_mul hdinv (h1.trans h2) ?_ zero_le_one
                exact c7_lam_nonneg _ _ _ _ hc0 fun _ W' hW' => Real.rpow_nonneg hW' _
            _ = _ := one_mul _
      _ = L.length * (Real.exp (SCAng.scH d) * d) ^ p := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
      _ ≤ (d + 1) * (Real.exp (SCAng.scH d) * d) ^ p := by
          refine mul_le_mul_of_nonneg_right ?_ hKp
          rw [hL, SCGen.length_kids]
          exact_mod_cast c7_root_len hord hdeg T x

end mom

/-! ### Assembly for one configuration -/

/-- The suffix configuration `(T_q, b, τ, ord)` at a descent node `q`. -/
def c7Cfg {V : Type*} (κ : DescCfg V) (q : Finset V × V) : DescCfg V := ⟨q.1, κ.b, κ.τ, κ.ord⟩

theorem c7_cfg_valid {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) {q : Finset V × V} (hq : q.2 ∈ q.1) :
    (c7Cfg κ q).Valid G d q.2 := ⟨hq, hκ.2.1, hκ.2.2.1, hκ.2.2.2⟩

/-- Reindexing `l ↦ l − j` from total lengths `[4s₄, 8s₄)` into prefix lengths `[2s₄, 8s₄)`. -/
theorem c7_reidx (s4 j : ℕ) (hj : j ∈ Ico s4 (2 * s4)) (F : ℕ → ℝ)
    (hF : ∀ m ∈ Ico (2 * s4) (8 * s4), 0 ≤ F m) :
    ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), F (l - j) ≤ ∑ m ∈ Ico (2 * s4) (8 * s4), F m := by
  rw [mem_Ico] at hj
  rw [← Finset.sum_image (g := fun l => l - j) (f := F)]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun m hm _ => hF m hm
    intro m hm
    rw [mem_image] at hm
    obtain ⟨l, hl, rfl⟩ := hm
    rw [mem_Ico] at hl ⊢
    omega
  · intro l hl l' hl' h
    simp only [coe_Ico, Set.mem_Ico] at hl hl'
    simp only at h
    omega

theorem c7_greenLen_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d l : ℕ) (x y : V) : 0 ≤ Walks.greenLen G d l x y :=
  sum_nonneg fun _ _ => by positivity

theorem c7_mrow_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (b : V → ℝ) (τ : ℝ) (ord : Finset V → V → List V) (T : Finset V)
    (x : V) (l : ℕ) (z : V) : 0 ≤ Mrow G d b τ ord T x l z := by
  rw [c7_mrow_eq]; exact c7_phi_nonneg _ _ _ _

/-- `Ŵ² 1{Ŵ > B} ≤ B^{-η} Ŵ^{p}` with `η = p − 2`. -/
theorem c7_tail_pt {B W p : ℝ} (hB : 1 ≤ B) (hW : 0 ≤ W) (hp : 2 < p) :
    (if W ≤ B then 0 else W) ^ 2 ≤ B ^ (-(p - 2)) * W ^ p := by
  have hB0 : 0 < B := by linarith
  split_ifs with h
  · rw [zero_pow two_ne_zero]
    exact mul_nonneg (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg hW _)
  · replace h := not_le.mp h
    have hW0 : 0 < W := by linarith
    have e : W ^ p = W ^ 2 * W ^ (p - 2) := by
      rw [← Real.rpow_natCast W 2, ← Real.rpow_add hW0]; congr 1; push_cast; ring
    have h1 : B ^ (p - 2) ≤ W ^ (p - 2) := Real.rpow_le_rpow hB0.le h.le (by linarith)
    have h2 : 1 ≤ B ^ (-(p - 2)) * W ^ (p - 2) := by
      rw [Real.rpow_neg hB0.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hB0 _)]
      exact h1
    rw [e]
    nlinarith [sq_nonneg W]

/-- **Decomposition at the root** (`c7_decomp` with the fuel normalised): for `j ≤ l`,
`M_l(x,z) ≤ E_{l−j}[Ŵ · M^{q}_j(q,z)]`. -/
theorem c7_mrow_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {b : V → ℝ} {τ : ℝ} {ord : Finset V → V → List V} {T : Finset V} {x : V} (hx : x ∈ T)
    (hord : SCGen.IsSlotOrder G ord) (l j : ℕ) (z : V) (hjl : j ≤ l) :
    Mrow G d b τ ord T x l z ≤ c7Lam G ord d (bDisc b τ) (SCAng.scH d * min τ 1) (l - j) (T, x) 1
      (fun q W' => W' * Mrow G d b τ ord q.1 q.2 j z) := by
  have h := c7_decomp (G := G) (ord := ord) (d := d) (b' := bDisc b τ)
    (θ := SCAng.scH d * min τ 1) (l - j) (T.card + 1) (T, x) 1 j z zero_le_one
  rw [one_mul, show l - j + j = l by omega] at h
  rw [c7_mrow_eq]
  refine h.trans (c7_lam_mono hord _ _ _ _ _ hx zero_le_one fun q W' hq hc _ => le_of_eq ?_)
  have hk : T.card + 1 - (l - j) = q.1.card + 1 + (T.card - (l - j) - q.1.card) := by
    dsimp only at hc; omega
  rw [hk, c7_phi_fuel hord q hq j z, c7_mrow_eq G d b τ ord q.1 q.2 j z]

section main

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The small-prefix part `X_j(z)` (prefixes with inflated product `≤ B`, suffix length `j`). -/
def c7X (κ : DescCfg V) (x : V) (B : ℝ) (s4 j : ℕ) (z : V) : ℝ :=
  ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), c7Lam G κ.ord d (bDisc κ.b κ.τ) (SCAng.scH d * min κ.τ 1)
    (l - j) (κ.T, x) 1 (fun q W' => (if W' ≤ B then W' else 0) * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z)

/-- The large-prefix part `Y(z)` (prefixes with inflated product `> B`, enlarged to the whole
rectangle of prefix lengths `[2s₄, 8s₄)` and suffix lengths `[s₄, 2s₄)`). -/
def c7Y (κ : DescCfg V) (x : V) (B : ℝ) (s4 : ℕ) (z : V) : ℝ :=
  ∑ m ∈ Ico (2 * s4) (8 * s4), c7Lam G κ.ord d (bDisc κ.b κ.τ) (SCAng.scH d * min κ.τ 1)
    m (κ.T, x) 1 (fun q W' => (if W' ≤ B then 0 else W') *
      ∑ j ∈ Ico s4 (2 * s4), Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z)

variable {G d}

/-- **Averaging over the suffix length and splitting at `B`**: `s₄ R(z) ≤ Σ_j X_j(z) + Y(z)`. -/
theorem c7_split {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) (B : ℝ) (s4 : ℕ) (z : V) :
    (s4 : ℝ) * ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), Mrow G d κ.b κ.τ κ.ord κ.T x l z ≤
      ∑ j ∈ Ico s4 (2 * s4), c7X G d κ x B s4 j z + c7Y G d κ x B s4 z := by
  obtain ⟨hx, hb, hτ, hord⟩ := hκ
  set Λ : ℕ → (Finset V × V → ℝ → ℝ) → ℝ := fun m g =>
    c7Lam G κ.ord d (bDisc κ.b κ.τ) (SCAng.scH d * min κ.τ 1) m (κ.T, x) 1 g with hΛ
  set A : ℕ → ℕ → ℝ := fun l j =>
    Λ (l - j) (fun q W' => (if W' ≤ B then W' else 0) * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) with hA
  set A' : ℕ → ℕ → ℝ := fun l j =>
    Λ (l - j) (fun q W' => (if W' ≤ B then 0 else W') * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) with hA'
  have hpt : ∀ l ∈ Ico (4 * s4) (2 * (4 * s4)), ∀ j ∈ Ico s4 (2 * s4),
      Mrow G d κ.b κ.τ κ.ord κ.T x l z ≤ A l j + A' l j := by
    intro l hl j hj
    rw [mem_Ico] at hl hj
    simp only [hA, hA', hΛ]
    rw [← c7_lam_add]
    have e : ∀ (q : Finset V × V) (W' : ℝ),
        (if W' ≤ B then W' else 0) * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z +
          (if W' ≤ B then 0 else W') * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z =
        W' * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z := by
      intro q W'; split_ifs <;> ring
    rw [c7_lam_congr _ _ _ e]
    exact c7_mrow_le hx hord l j z (by omega)
  have hcard : ((Ico s4 (2 * s4)).card : ℝ) = s4 := by
    rw [Nat.card_Ico, show 2 * s4 - s4 = s4 by omega]
  have hs4R : ∀ l ∈ Ico (4 * s4) (2 * (4 * s4)), (s4 : ℝ) * Mrow G d κ.b κ.τ κ.ord κ.T x l z ≤
      ∑ j ∈ Ico s4 (2 * s4), (A l j + A' l j) := by
    intro l hl
    calc (s4 : ℝ) * Mrow G d κ.b κ.τ κ.ord κ.T x l z
        = ∑ _j ∈ Ico s4 (2 * s4), Mrow G d κ.b κ.τ κ.ord κ.T x l z := by
          rw [sum_const, nsmul_eq_mul, hcard]
      _ ≤ _ := sum_le_sum fun j hj => hpt l hl j hj
  have hY : ∑ j ∈ Ico s4 (2 * s4), ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), A' l j ≤
      c7Y G d κ x B s4 z := by
    calc ∑ j ∈ Ico s4 (2 * s4), ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), A' l j
        ≤ ∑ j ∈ Ico s4 (2 * s4), ∑ m ∈ Ico (2 * s4) (8 * s4),
            Λ m (fun q W' => (if W' ≤ B then 0 else W') * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) := by
          refine sum_le_sum fun j hj => ?_
          refine c7_reidx s4 j hj (fun m => Λ m (fun q W' => (if W' ≤ B then 0 else W') *
            Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z)) fun m _ => ?_
          refine c7_lam_nonneg _ _ _ _ zero_le_one fun q W' hW' => ?_
          refine mul_nonneg ?_ (c7_mrow_nonneg _ _ _ _ _ _ _ _ _)
          split_ifs <;> linarith
      _ = ∑ m ∈ Ico (2 * s4) (8 * s4), ∑ j ∈ Ico s4 (2 * s4),
            Λ m (fun q W' => (if W' ≤ B then 0 else W') * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) :=
          sum_comm
      _ = c7Y G d κ x B s4 z := by
          unfold c7Y
          refine sum_congr rfl fun m _ => ?_
          simp only [hΛ]
          rw [← c7_lam_sum]
          refine c7_lam_congr _ _ _ fun q W' => ?_
          rw [mul_sum]
  calc (s4 : ℝ) * ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), Mrow G d κ.b κ.τ κ.ord κ.T x l z
      = ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), (s4 : ℝ) * Mrow G d κ.b κ.τ κ.ord κ.T x l z := mul_sum _ _ _
    _ ≤ ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), ∑ j ∈ Ico s4 (2 * s4), (A l j + A' l j) :=
        sum_le_sum hs4R
    _ = ∑ j ∈ Ico s4 (2 * s4), c7X G d κ x B s4 j z +
          ∑ j ∈ Ico s4 (2 * s4), ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), A' l j := by
        simp only [sum_add_distrib]
        rw [sum_comm, sum_comm (f := fun l j => A' l j)]
        rfl
    _ ≤ _ := by linarith [hY]

end main

theorem c7_greenIco_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d a b : ℕ) (x y : V) : 0 ≤ greenIco G d a b x y :=
  sum_nonneg fun _ _ => c7_greenLen_nonneg _ _ _ _ _

theorem c7_blockSq_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (κ : DescCfg V) (x : V) (s : ℕ) : 0 ≤ blockSq G d κ x s :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem c7_qs_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (s : ℕ) (x : V) : 0 ≤ qs G d s x := by
  unfold qs
  refine mul_nonneg (by positivity) (Real.sSup_nonneg ?_)
  rintro v ⟨κ, _, rfl⟩
  exact c7_blockSq_nonneg _ _ _ _ _

/-- **Small prefixes** (clocks.md (C7) proof: "For prefixes with inflated product at most `B`, fix
the suffix length. The initial weight reaching each intermediate vertex is at most `B G_{I_s}(x,y)`.
The suffix kernel with the induced mixture of histories has bounded operator norm by §2"):
`‖X_j‖² ≤ 2 C₁ B² ‖G_{I_s}(x,·)‖²`. -/
theorem c7_small {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hM : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, Mrow G d κ.b κ.τ κ.ord κ.T x l z * f z) ^ 2 ≤
        C₁ * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) {B : ℝ} (hB : 1 ≤ B) (s4 j : ℕ)
    (hj : j ∈ Ico s4 (2 * s4)) :
    ∑ z, c7X G d κ x B s4 j z ^ 2 ≤
      2 * C₁ * B ^ 2 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 := by
  have hκ' := hκ
  obtain ⟨hx, hb, hτ, hord⟩ := hκ
  set Λ : ℕ → (Finset V × V → ℝ → ℝ) → ℝ := fun m g =>
    c7Lam G κ.ord d (bDisc κ.b κ.τ) (SCAng.scH d * min κ.τ 1) m (κ.T, x) 1 g with hΛ
  set f : V → ℝ := fun z => c7X G d κ x B s4 j z with hf
  set hS : ℝ → ℝ := fun W' => if W' ≤ B then W' else 0 with hhS
  set a : Finset V × V → ℝ := fun q => ∑ z, Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z * f z with ha
  set GI : V → ℝ := fun y => greenIco G d (2 * s4) (8 * s4) x y with hGI
  set K : V → ℝ := fun y => C₁ * ∑ z, Walks.greenLen G d j y z * f z ^ 2 with hK
  set Ls := Ico (4 * s4) (2 * (4 * s4)) with hLs
  -- Step 1: `‖X_j‖² = Σ_l E_{l−j}[hS · a]`.
  have h1 : ∀ z, f z ^ 2 = ∑ l ∈ Ls, Λ (l - j)
      (fun q W' => f z * (hS W' * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z)) := by
    intro z
    have e : f z = ∑ l ∈ Ls, Λ (l - j)
        (fun q W' => hS W' * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) := rfl
    calc f z ^ 2 = f z * f z := sq _
      _ = f z * ∑ l ∈ Ls, Λ (l - j)
          (fun q W' => hS W' * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) := by rw [← e]
      _ = ∑ l ∈ Ls, f z * Λ (l - j)
          (fun q W' => hS W' * Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) := mul_sum _ _ _
      _ = _ := sum_congr rfl fun l _ => (c7_lam_mul _ _ _ _ _).symm
  have e1 : ∑ z, f z ^ 2 = ∑ l ∈ Ls, Λ (l - j) (fun q W' => hS W' * a q) := by
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [hΛ]
    rw [← c7_lam_sum]
    refine c7_lam_congr _ _ _ fun q W' => ?_
    simp only [ha, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  -- Step 2: group by the endpoint.
  set F : V → ℝ := fun y => ∑ l ∈ Ls, Λ (l - j)
      (fun q W' => if q.2 = y then hS W' * a q else 0) with hF
  have e2 : ∑ z, f z ^ 2 = ∑ y, F y := by
    rw [e1]
    simp only [hF]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [hΛ]
    exact c7_lam_vert _ _ _ _
  -- the count of endpoints
  have hc : ∀ m y, Λ m (fun q _ => if q.2 = y then 1 else 0) ≤ Walks.greenLen G d m x y :=
    fun m y => c7_lam_count (G := G) (ord := κ.ord) (d := d) (b' := bDisc κ.b κ.τ)
      (θ := SCAng.scH d * min κ.τ 1) (r := (κ.T, x)) hord hx m 1 y
  have hcnt : ∀ y, ∑ l ∈ Ls, Λ (l - j) (fun q _ => if q.2 = y then 1 else 0) ≤ GI y := by
    intro y
    calc _ ≤ ∑ l ∈ Ls, Walks.greenLen G d (l - j) x y :=
          sum_le_sum fun l _ => hc (l - j) y
      _ ≤ ∑ m ∈ Ico (2 * s4) (8 * s4), Walks.greenLen G d m x y :=
          c7_reidx s4 j hj (fun m => Walks.greenLen G d m x y) fun m _ =>
            c7_greenLen_nonneg _ _ _ _ _
      _ = GI y := rfl
  have hGI0 : ∀ y, 0 ≤ GI y := fun y => c7_greenIco_nonneg _ _ _ _ _ _
  have hK0 : ∀ y, 0 ≤ K y := fun y =>
    mul_nonneg hC₁ (sum_nonneg fun z _ => mul_nonneg (c7_greenLen_nonneg _ _ _ _ _) (sq_nonneg _))
  -- Step 3: Cauchy–Schwarz per endpoint.
  have hu : ∀ y, ∑ l ∈ Ls, Λ (l - j) (fun q W' => (if q.2 = y then hS W' else 0) ^ 2) ≤
      B ^ 2 * GI y := by
    intro y
    calc _ ≤ ∑ l ∈ Ls, B ^ 2 * Λ (l - j) (fun q _ => if q.2 = y then 1 else 0) := by
          refine sum_le_sum fun l _ => ?_
          simp only [hΛ]
          rw [← c7_lam_mul]
          refine c7_lam_mono hord _ _ _ _ _ hx zero_le_one fun q W' _ _ hW' => ?_
          simp only [hhS]
          split_ifs <;> nlinarith [sq_nonneg B]
      _ = B ^ 2 * ∑ l ∈ Ls, Λ (l - j) (fun q _ => if q.2 = y then 1 else 0) := (mul_sum _ _ _).symm
      _ ≤ B ^ 2 * GI y := mul_le_mul_of_nonneg_left (hcnt y) (by positivity)
  have hv : ∀ y, ∑ l ∈ Ls, Λ (l - j) (fun q W' => (if q.2 = y then a q else 0) ^ 2) ≤
      K y * GI y := by
    intro y
    calc _ ≤ ∑ l ∈ Ls, K y * Λ (l - j) (fun q _ => if q.2 = y then 1 else 0) := by
          refine sum_le_sum fun l _ => ?_
          simp only [hΛ]
          rw [← c7_lam_mul]
          refine c7_lam_mono hord _ _ _ _ _ hx zero_le_one fun q W' hq _ _ => ?_
          split_ifs with h1
          · rw [mul_one]
            have := hM (c7Cfg κ q) q.2 (c7_cfg_valid hκ' hq) j f
            simp only [hK, ha]
            rw [← h1]
            exact this
          · simp
      _ = K y * ∑ l ∈ Ls, Λ (l - j) (fun q _ => if q.2 = y then 1 else 0) := (mul_sum _ _ _).symm
      _ ≤ K y * GI y := mul_le_mul_of_nonneg_left (hcnt y) (hK0 y)
  have hFy : ∀ y, F y ^ 2 ≤ (B * GI y) ^ 2 * K y := by
    intro y
    have hcs : F y ^ 2 ≤
        (∑ l ∈ Ls, Λ (l - j) (fun q W' => (if q.2 = y then hS W' else 0) ^ 2)) *
          (∑ l ∈ Ls, Λ (l - j) (fun q W' => (if q.2 = y then a q else 0) ^ 2)) := by
      simp only [hF]
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => ?_) (fun l _ => ?_) (fun l _ => ?_)
      · exact c7_lam_nonneg' _ _ _ _ fun _ _ => sq_nonneg _
      · exact c7_lam_nonneg' _ _ _ _ fun _ _ => sq_nonneg _
      · have e : ∀ (q : Finset V × V) (W' : ℝ), (if q.2 = y then hS W' * a q else 0) =
            (if q.2 = y then hS W' else 0) * (if q.2 = y then a q else 0) := by
          intro q W'; split_ifs <;> simp
        simp only [hΛ]
        rw [c7_lam_congr _ _ _ e]
        exact c7_lam_cs _ _ _ _ _
    have hv0 : 0 ≤ ∑ l ∈ Ls, Λ (l - j) (fun q W' => (if q.2 = y then a q else 0) ^ 2) :=
      sum_nonneg fun l _ => c7_lam_nonneg' _ _ _ _ fun _ _ => sq_nonneg _
    calc F y ^ 2 ≤ _ := hcs
      _ ≤ (B ^ 2 * GI y) * (K y * GI y) :=
          mul_le_mul (hu y) (hv y) hv0 (mul_nonneg (by positivity) (hGI0 y))
      _ = (B * GI y) ^ 2 * K y := by ring
  -- Step 4: Cauchy–Schwarz over endpoints and the column sums of `G_j`.
  have hKsum : ∑ y, K y ≤ 2 * C₁ * ∑ z, f z ^ 2 := by
    simp only [hK]
    rw [← mul_sum, sum_comm]
    calc C₁ * ∑ z, ∑ y, Walks.greenLen G d j y z * f z ^ 2
        = C₁ * ∑ z, (∑ y, Walks.greenLen G d j y z) * f z ^ 2 := by simp_rw [sum_mul]
      _ ≤ C₁ * ∑ z, 2 * f z ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (c7_col_sum hd hdeg j z) (sq_nonneg _)) hC₁
      _ = 2 * C₁ * ∑ z, f z ^ 2 := by rw [← mul_sum]; ring
  have hN0 : 0 ≤ ∑ z, f z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hS0 : 0 ≤ ∑ y, (B * GI y) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hN2 : (∑ z, f z ^ 2) ^ 2 ≤ (∑ y, (B * GI y) ^ 2) * ∑ y, K y := by
    rw [e2]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => sq_nonneg _) (fun y _ => hK0 y)
      (fun y _ => hFy y)
  have key : ∑ z, f z ^ 2 ≤ (∑ y, (B * GI y) ^ 2) * (2 * C₁) := by
    rcases hN0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hS0 (by positivity)
    · have h3 : (∑ z, f z ^ 2) * (∑ z, f z ^ 2) ≤
          ((∑ y, (B * GI y) ^ 2) * (2 * C₁)) * (∑ z, f z ^ 2) := by
        calc (∑ z, f z ^ 2) * (∑ z, f z ^ 2) = (∑ z, f z ^ 2) ^ 2 := (sq _).symm
          _ ≤ (∑ y, (B * GI y) ^ 2) * ∑ y, K y := hN2
          _ ≤ (∑ y, (B * GI y) ^ 2) * (2 * C₁ * ∑ z, f z ^ 2) :=
              mul_le_mul_of_nonneg_left hKsum hS0
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 hpos
  calc ∑ z, c7X G d κ x B s4 j z ^ 2 = ∑ z, f z ^ 2 := rfl
    _ ≤ (∑ y, (B * GI y) ^ 2) * (2 * C₁) := key
    _ = 2 * C₁ * B ^ 2 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 := by
        simp_rw [mul_pow]
        rw [← mul_sum]
        ring

/-- **Large prefixes** (clocks.md (C7) proof: "For the other prefixes enlarge the allowed sets of
prefix and suffix lengths to the whole rectangle. With nominal measure on prefixes … the integral of
the squared inflated product restricted to this event is at most `C s B^{-η}`. The integral of the
squared norm of the suffix sum is at most `(s/4)(G_{I_s} q_{s/4})(x)`. Cauchy–Schwarz"). -/
theorem c7_large {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hQ : ∀ (x : V) (s : ℕ),
      BddAbove ((fun κ : DescCfg V => blockSq G d κ x s) '' {κ | κ.Valid G d x}))
    {p : ℝ} (hp : 2 < p)
    (hc5 : ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
      ∀ pv : Fin d → ℝ, (∀ i, 0 ≤ pv i) → (∀ i, pv i ≤ 1 - 1 / (1 + lamc d)) →
        SCAng.rowMean p (fun i => Real.exp (SCAng.scH d * min t 1) *
          SCAng.angW d (lam * Real.exp (-t)) pv i) ≤ 1)
    {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) {B : ℝ} (hB : 1 ≤ B) (s4 : ℕ) (hs4 : 1 ≤ s4) :
    ∑ z, c7Y G d κ x B s4 z ^ 2 ≤
      (B ^ (-(p - 2)) * (6 * s4 * ((d + 1) * (Real.exp (SCAng.scH d) * d) ^ p))) *
        (s4 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y) := by
  have hκ' := hκ
  obtain ⟨hx, hb, hτ, hord⟩ := hκ
  set Λ : ℕ → (Finset V × V → ℝ → ℝ) → ℝ := fun m g =>
    c7Lam G κ.ord d (bDisc κ.b κ.τ) (SCAng.scH d * min κ.τ 1) m (κ.T, x) 1 g with hΛ
  set Cp := (d + 1) * (Real.exp (SCAng.scH d) * d) ^ p with hCp
  have hB0 : 0 < B := by linarith
  have hs4pos : (0 : ℝ) < s4 := by exact_mod_cast hs4
  have hY : ∀ z, c7Y G d κ x B s4 z ^ 2 ≤
      (∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun _ W' => (if W' ≤ B then 0 else W') ^ 2)) *
        ∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun q _ =>
          (∑ j ∈ Ico s4 (2 * s4), Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) ^ 2) := by
    intro z
    unfold c7Y
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun m _ => ?_) (fun m _ => ?_) (fun m _ => ?_)
    · exact c7_lam_nonneg' _ _ _ _ fun _ _ => sq_nonneg _
    · exact c7_lam_nonneg' _ _ _ _ fun _ _ => sq_nonneg _
    · exact c7_lam_cs _ _ _ (fun _ W' => if W' ≤ B then 0 else W')
        (fun q _ => ∑ j ∈ Ico s4 (2 * s4), Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z)
  have hsumz : ∑ z, ∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun q _ =>
      (∑ j ∈ Ico s4 (2 * s4), Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) ^ 2) =
      ∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun q _ => blockSq G d (c7Cfg κ q) q.2 s4) := by
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [hΛ]
    rw [← c7_lam_sum]
    rfl
  have hblock : ∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun q _ => blockSq G d (c7Cfg κ q) q.2 s4) ≤
      s4 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y := by
    calc _ ≤ ∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun q _ => (s4 : ℝ) * (qs G d s4 q.2 * 1)) := by
          refine sum_le_sum fun m _ => ?_
          simp only [hΛ]
          refine c7_lam_mono hord _ _ _ _ _ hx zero_le_one fun q W' hq _ _ => ?_
          have hv := c7_cfg_valid hκ' hq
          have h1 : blockSq G d (c7Cfg κ q) q.2 s4 ≤ sSup ((fun κ' : DescCfg V =>
              blockSq G d κ' q.2 s4) '' {κ' | κ'.Valid G d q.2}) :=
            le_csSup (hQ q.2 s4) ⟨c7Cfg κ q, hv, rfl⟩
          have h2 : sSup ((fun κ' : DescCfg V => blockSq G d κ' q.2 s4) '' {κ' | κ'.Valid G d q.2}) =
              s4 * qs G d s4 q.2 := by
            unfold qs; field_simp
          rw [mul_one, ← h2]
          exact h1
      _ = s4 * ∑ m ∈ Ico (2 * s4) (8 * s4), ∑ y, qs G d s4 y *
            Λ m (fun q _ => if q.2 = y then 1 else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          simp only [hΛ]
          rw [c7_lam_mul m (κ.T, x) 1 (s4 : ℝ) (fun q _ => qs G d s4 q.2 * 1),
            c7_lam_vert_mul m (κ.T, x) 1 (qs G d s4) (fun _ _ => 1)]
      _ ≤ s4 * ∑ m ∈ Ico (2 * s4) (8 * s4), ∑ y, qs G d s4 y * Walks.greenLen G d m x y := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => sum_le_sum fun y _ => ?_)
            hs4pos.le
          exact mul_le_mul_of_nonneg_left (c7_lam_count (G := G) (ord := κ.ord) (d := d)
            (b' := bDisc κ.b κ.τ) (θ := SCAng.scH d * min κ.τ 1) (r := (κ.T, x)) hord hx m 1 y)
            (c7_qs_nonneg _ _ _ _)
      _ = s4 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y := by
          rw [sum_comm]
          refine congrArg _ (sum_congr rfl fun y _ => ?_)
          unfold greenIco
          rw [sum_mul]
          exact sum_congr rfl fun m _ => by ring
  have hA : ∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun _ W' => (if W' ≤ B then 0 else W') ^ 2) ≤
      B ^ (-(p - 2)) * (6 * s4 * Cp) := by
    calc _ ≤ ∑ m ∈ Ico (2 * s4) (8 * s4), B ^ (-(p - 2)) * Λ m (fun _ W' => W' ^ p) := by
          refine sum_le_sum fun m _ => ?_
          simp only [hΛ]
          rw [← c7_lam_mul]
          exact c7_lam_mono hord _ _ _ _ _ hx zero_le_one fun q W' _ _ hW' => c7_tail_pt hB hW' hp
      _ ≤ ∑ m ∈ Ico (2 * s4) (8 * s4), B ^ (-(p - 2)) * Cp := by
          refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hB0.le _)
          exact c7_mom_root hd (by linarith) hc5 hb hτ hord hdeg κ.T x m
      _ = B ^ (-(p - 2)) * (6 * s4 * Cp) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 8 * s4 - 2 * s4 = 6 * s4 by omega]
          push_cast
          ring
  have hCp0 : 0 ≤ Cp := by
    have : 0 ≤ (Real.exp (SCAng.scH d) * d) ^ p :=
      Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) _
    positivity
  calc ∑ z, c7Y G d κ x B s4 z ^ 2
      ≤ ∑ z, (∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun _ W' => (if W' ≤ B then 0 else W') ^ 2)) *
          ∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun q _ =>
            (∑ j ∈ Ico s4 (2 * s4), Mrow G d κ.b κ.τ κ.ord q.1 q.2 j z) ^ 2) :=
        sum_le_sum fun z _ => hY z
    _ = (∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun _ W' => (if W' ≤ B then 0 else W') ^ 2)) *
          ∑ m ∈ Ico (2 * s4) (8 * s4), Λ m (fun q _ => blockSq G d (c7Cfg κ q) q.2 s4) := by
        rw [← mul_sum, hsumz]
    _ ≤ _ := by
        refine mul_le_mul hA hblock (sum_nonneg fun m _ => c7_lam_nonneg' _ _ _ _ fun _ _ =>
          c7_blockSq_nonneg _ _ _ _ _) ?_
        exact mul_nonneg (Real.rpow_nonneg hB0.le _) (by positivity)

/-- **(C7) for one configuration**: `blockSq(x, 4s₄) ≤ 4C₁B²‖G_{I}(x,·)‖² + 12 C_p B^{-η}
Σ_y G_I(x,y) q_{s₄}(y)`. -/
theorem c7_block {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hM : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, Mrow G d κ.b κ.τ κ.ord κ.T x l z * f z) ^ 2 ≤
        C₁ * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hQ : ∀ (x : V) (s : ℕ),
      BddAbove ((fun κ : DescCfg V => blockSq G d κ x s) '' {κ | κ.Valid G d x}))
    {p : ℝ} (hp : 2 < p)
    (hc5 : ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
      ∀ pv : Fin d → ℝ, (∀ i, 0 ≤ pv i) → (∀ i, pv i ≤ 1 - 1 / (1 + lamc d)) →
        SCAng.rowMean p (fun i => Real.exp (SCAng.scH d * min t 1) *
          SCAng.angW d (lam * Real.exp (-t)) pv i) ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) (s4 : ℕ) (hs4 : 1 ≤ s4) :
    blockSq G d κ x (4 * s4) ≤
      4 * C₁ * B ^ 2 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 +
        12 * ((d + 1) * (Real.exp (SCAng.scH d) * d) ^ p) * B ^ (-(p - 2)) *
          ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y := by
  set Cp := (d + 1) * (Real.exp (SCAng.scH d) * d) ^ p with hCp
  set R : V → ℝ := fun z =>
    ∑ l ∈ Ico (4 * s4) (2 * (4 * s4)), Mrow G d κ.b κ.τ κ.ord κ.T x l z with hR
  set X : V → ℝ := fun z => ∑ j ∈ Ico s4 (2 * s4), c7X G d κ x B s4 j z with hX
  set Y : V → ℝ := fun z => c7Y G d κ x B s4 z with hY
  set Q1 := ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 with hQ1
  set Q2 := ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y with hQ2
  have hs4pos : (0 : ℝ) < s4 := by exact_mod_cast hs4
  have hblk : blockSq G d κ x (4 * s4) = ∑ z, R z ^ 2 := rfl
  have hR0 : ∀ z, 0 ≤ R z := fun z => sum_nonneg fun l _ => c7_mrow_nonneg _ _ _ _ _ _ _ _ _
  have hRz : ∀ z, ((s4 : ℝ) * R z) ^ 2 ≤ 2 * X z ^ 2 + 2 * Y z ^ 2 := by
    intro z
    have h1 : (s4 : ℝ) * R z ≤ X z + Y z := c7_split hκ B s4 z
    have h0 : 0 ≤ (s4 : ℝ) * R z := mul_nonneg hs4pos.le (hR0 z)
    calc ((s4 : ℝ) * R z) ^ 2 ≤ (X z + Y z) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ 2 * X z ^ 2 + 2 * Y z ^ 2 := by nlinarith [sq_nonneg (X z - Y z)]
  have hXz : ∀ z, X z ^ 2 ≤ s4 * ∑ j ∈ Ico s4 (2 * s4), c7X G d κ x B s4 j z ^ 2 := by
    intro z
    have := sq_sum_le_card_mul_sum_sq (s := Ico s4 (2 * s4)) (f := fun j => c7X G d κ x B s4 j z)
    rwa [Nat.card_Ico, show 2 * s4 - s4 = s4 by omega] at this
  have hsmall : ∀ j ∈ Ico s4 (2 * s4), ∑ z, c7X G d κ x B s4 j z ^ 2 ≤ 2 * C₁ * B ^ 2 * Q1 :=
    fun j hj => c7_small (by omega) hdeg hC₁ hM hκ hB s4 j hj
  have hlarge : ∑ z, Y z ^ 2 ≤ (B ^ (-(p - 2)) * (6 * s4 * Cp)) * (s4 * Q2) :=
    c7_large hd hdeg hQ hp hc5 hκ hB s4 hs4
  have hXsum : ∑ z, X z ^ 2 ≤ s4 * (s4 * (2 * C₁ * B ^ 2 * Q1)) := by
    calc ∑ z, X z ^ 2 ≤ ∑ z, s4 * ∑ j ∈ Ico s4 (2 * s4), c7X G d κ x B s4 j z ^ 2 :=
          sum_le_sum fun z _ => hXz z
      _ = s4 * ∑ j ∈ Ico s4 (2 * s4), ∑ z, c7X G d κ x B s4 j z ^ 2 := by
          rw [← mul_sum, sum_comm]
      _ ≤ s4 * ∑ _j ∈ Ico s4 (2 * s4), 2 * C₁ * B ^ 2 * Q1 :=
          mul_le_mul_of_nonneg_left (sum_le_sum hsmall) hs4pos.le
      _ = s4 * (s4 * (2 * C₁ * B ^ 2 * Q1)) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * s4 - s4 = s4 by omega]
  have htot : (s4 : ℝ) ^ 2 * ∑ z, R z ^ 2 ≤
      (s4 : ℝ) ^ 2 * (4 * C₁ * B ^ 2 * Q1 + 12 * Cp * B ^ (-(p - 2)) * Q2) := by
    calc (s4 : ℝ) ^ 2 * ∑ z, R z ^ 2 = ∑ z, ((s4 : ℝ) * R z) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z, (2 * X z ^ 2 + 2 * Y z ^ 2) := sum_le_sum fun z _ => hRz z
      _ = 2 * ∑ z, X z ^ 2 + 2 * ∑ z, Y z ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * (s4 * (s4 * (2 * C₁ * B ^ 2 * Q1))) +
            2 * ((B ^ (-(p - 2)) * (6 * s4 * Cp)) * (s4 * Q2)) := by linarith
      _ = (s4 : ℝ) ^ 2 * (4 * C₁ * B ^ 2 * Q1 + 12 * Cp * B ^ (-(p - 2)) * Q2) := by ring
  rw [hblk]
  exact le_of_mul_le_mul_left htot (by positivity)

/-- **[C7]** (clocks.md (C7): "For any `B ≥ 1` and `η = p_*−2`,
`q_s ≤ C B² u_s + C B^{-η} P_s q_{s/4}`" for `s ≥ 4`; proof: "choose the suffix length uniformly
from `[s/4, s/2)`"). Proved form under the name requested by the prover task: the frozen statement
of `SCClkRowsNodes.lean:333` verbatim, with the `may_assume` inputs `mrow_sq_le` and `qs_bddAbove`
as the explicit hypotheses `H_mrow_sq_le : MrowSqStmt d`, `H_qs_bddAbove : QsBddStmt d` (plan
signature `frozen/scclkrows/plan/PlanSigs.lean:151`). `η = p_* − 2` (`SCAng.c5t_inflated`),
`C = 4 C₁ + 12 (d+1)(e^h d)^{p_*}`. -/
theorem c7_proof {d : ℕ} (hd : 2 ≤ d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_qs_bddAbove : QsBddStmt d) : ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ B : ℝ, 1 ≤ B →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ k : ℕ, 2 ≤ k → ∀ x : V,
        qs G d (2 ^ k) x ≤ C * B ^ 2 * us G d (2 ^ k) x +
          C * B ^ (-η) * ∑ y, Ps G d (2 ^ k) x y * qs G d (2 ^ (k - 2)) y := by
  have hlc := lamc_pos hd
  have hpb0 : (0 : ℝ) ≤ 1 - 1 / (1 + lamc d) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hpb1 : 1 - 1 / (1 + lamc d) < 1 := by
    have : 0 < 1 / (1 + lamc d) := by positivity
    linarith
  obtain ⟨p, hp2, hc5⟩ := SCAng.c5t_inflated hd hpb0 hpb1
  obtain ⟨C₁, hC₁, hM⟩ := H_mrow_sq_le
  set Cp := (d + 1) * (Real.exp (SCAng.scH d) * d) ^ p with hCp
  have hCp0 : 0 ≤ Cp := by
    have : 0 ≤ (Real.exp (SCAng.scH d) * d) ^ p :=
      Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) _
    positivity
  refine ⟨p - 2, 4 * C₁ + 12 * Cp, by linarith, by positivity, ?_⟩
  intro B hB V _ _ G _ hdeg k hk x
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [show k' + 2 - 2 = k' by omega]
  set s4 := 2 ^ k' with hs4def
  have hs4 : 1 ≤ s4 := Nat.one_le_two_pow
  have hs : 2 ^ (k' + 2) = 4 * s4 := by rw [pow_add]; ring
  rw [hs]
  have hs4pos : (0 : ℝ) < s4 := by exact_mod_cast hs4
  have hB0 : 0 < B := by linarith
  have hI1 : 4 * s4 / 2 = 2 * s4 := by omega
  have hI2 : 2 * (4 * s4) = 8 * s4 := by omega
  -- the right side, multiplied by `4 s₄`
  have hus : ((4 * s4 : ℕ) : ℝ) * us G d (4 * s4) x =
      ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 := by
    unfold us
    rw [hI1, hI2]
    field_simp
  have hPs : ((4 * s4 : ℕ) : ℝ) * ∑ y, Ps G d (4 * s4) x y * qs G d s4 y =
      ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y := by
    unfold Ps
    rw [hI1, hI2, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    field_simp
  have hRHS0 : 0 ≤ (4 * C₁ + 12 * Cp) * B ^ 2 * us G d (4 * s4) x +
      (4 * C₁ + 12 * Cp) * B ^ (-(p - 2)) * ∑ y, Ps G d (4 * s4) x y * qs G d s4 y := by
    have h1 : 0 ≤ us G d (4 * s4) x := by
      unfold us; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : 0 ≤ ∑ y, Ps G d (4 * s4) x y * qs G d s4 y := sum_nonneg fun y _ =>
      mul_nonneg (div_nonneg (c7_greenIco_nonneg _ _ _ _ _ _) (Nat.cast_nonneg _))
        (c7_qs_nonneg _ _ _ _)
    have h3 : 0 ≤ B ^ (-(p - 2)) := Real.rpow_nonneg hB0.le _
    positivity
  have hsup : sSup ((fun κ : DescCfg V => blockSq G d κ x (4 * s4)) '' {κ | κ.Valid G d x}) ≤
      ((4 * s4 : ℕ) : ℝ) * ((4 * C₁ + 12 * Cp) * B ^ 2 * us G d (4 * s4) x +
        (4 * C₁ + 12 * Cp) * B ^ (-(p - 2)) * ∑ y, Ps G d (4 * s4) x y * qs G d s4 y) := by
    refine Real.sSup_le ?_ (mul_nonneg (Nat.cast_nonneg _) hRHS0)
    rintro v ⟨κ, hκ, rfl⟩
    have hb := c7_block hd hdeg hC₁ (hM V G hdeg) (fun y s => H_qs_bddAbove G (by omega) y s) hp2
      hc5 hB hκ s4 hs4
    refine hb.trans ?_
    have hEq : ((4 * s4 : ℕ) : ℝ) * ((4 * C₁ + 12 * Cp) * B ^ 2 * us G d (4 * s4) x +
        (4 * C₁ + 12 * Cp) * B ^ (-(p - 2)) * ∑ y, Ps G d (4 * s4) x y * qs G d s4 y) =
        (4 * C₁ + 12 * Cp) * B ^ 2 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 +
          (4 * C₁ + 12 * Cp) * B ^ (-(p - 2)) *
            ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y := by
      rw [← hus, ← hPs]; ring
    rw [hEq]
    have hQ1 : 0 ≤ ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hQ2 : 0 ≤ ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y := sum_nonneg fun y _ =>
      mul_nonneg (c7_greenIco_nonneg _ _ _ _ _ _) (c7_qs_nonneg _ _ _ _)
    have h3 : 0 ≤ B ^ (-(p - 2)) := Real.rpow_nonneg hB0.le _
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg _
    have e1 : 4 * C₁ * B ^ 2 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 ≤
        (4 * C₁ + 12 * Cp) * B ^ 2 * ∑ y, greenIco G d (2 * s4) (8 * s4) x y ^ 2 := by
      have : 4 * C₁ ≤ 4 * C₁ + 12 * Cp := by linarith
      gcongr
    have e2 : 12 * Cp * B ^ (-(p - 2)) * ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y ≤
        (4 * C₁ + 12 * Cp) * B ^ (-(p - 2)) *
          ∑ y, greenIco G d (2 * s4) (8 * s4) x y * qs G d s4 y := by
      have : 12 * Cp ≤ 4 * C₁ + 12 * Cp := by linarith
      gcongr
    linarith
  have hpos : (0 : ℝ) < ((4 * s4 : ℕ) : ℝ) := by positivity
  calc qs G d (4 * s4) x = 1 / ((4 * s4 : ℕ) : ℝ) *
        sSup ((fun κ : DescCfg V => blockSq G d κ x (4 * s4)) '' {κ | κ.Valid G d x}) := rfl
    _ ≤ 1 / ((4 * s4 : ℕ) : ℝ) * (((4 * s4 : ℕ) : ℝ) * ((4 * C₁ + 12 * Cp) * B ^ 2 *
          us G d (4 * s4) x + (4 * C₁ + 12 * Cp) * B ^ (-(p - 2)) *
            ∑ y, Ps G d (4 * s4) x y * qs G d s4 y)) :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = _ := by field_simp

/-- **[C7]** under its plan name (§11.2); signature verbatim from the frozen template with the
`may_assume` hypotheses appended. -/
theorem c7 {d : ℕ} (hd : 2 ≤ d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_qs_bddAbove : QsBddStmt d) : ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ B : ℝ, 1 ≤ B →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ k : ℕ, 2 ≤ k → ∀ x : V,
        qs G d (2 ^ k) x ≤ C * B ^ 2 * us G d (2 ^ k) x +
          C * B ^ (-η) * ∑ y, Ps G d (2 ^ k) x y * qs G d (2 ^ (k - 2)) y :=
  c7_proof hd H_mrow_sq_le H_qs_bddAbove

end NP
end SCClkRows
end CritFPTAS
