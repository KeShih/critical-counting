import CritFPTAS.Probe2A2Classify
import CritFPTAS.SCGeomEngine

/-!
# Probe 3, track GEOM (Lean leg), part 6: the class norms over the A2 `CompSys` types

**SC-GEOMETRY port (obligation `scgeom`, 2026-12-23).** Verbatim port of the probe-3 module
`Probe3GEOMClass.lean` (sha256 `29d4ad50ddae21ae79772c2f054d1fe24d162949113e9fa8341cdb6436edc9a5`, GEOM-lean.md §1), proofs unchanged; namespace
`CritFPTAS.Probe3GEOM` → `CritFPTAS.SCGeom` (GEOM-VERDICT §6.1 G-4: the engine goes to the root ADL
namespace `SCGen`, the per-shape and class theorems to `SCGeom`), imports renamed. Design log:
`formalization/reports/SCGEOM-design.md`. The original probe report references below are kept.

Report: `reports/simplify/probe3/GEOM-lean.md`.  Outside the root.  **FORMAL-COND**.  Consumer:
`CritFPTAS.Probe2A2.CompSys.m1Hyp_of_types` / `m2_classified` (probe 2, track A2), which feed the
root `CritFPTAS.SCCube.TieData.m2`.

The components of one positive term (`CompSys`, A2) are grouped by **shape** `shp c`
(`geometry.md:118` "fix the total number `k` of vertices and the local history at each vertex
first"; `:120` "Plane tree contours and the two distinguished lengths give at most `C^k`
shapes").  A shape fixes the descriptions, roles, lengths and target choices, and leaves free the
translates, i.e. the issuing pivots of the named rows.

## Encoding hypotheses (each one source sentence)

* `hrows` — a component of shape `σ` has at most `k_σ` rows (`geometry.md:118`, `k` fixed with
  the shape).  With INV-0 (`names_card_le_rows`) this bounds `C_*^{#names}` by `C_*^{k_σ}`.
* `henc1` — the components of one class-1 type and shape `σ` total at most `X_σ`, the full positive
  mass of the shape (`geometry.md:95` "The full positive mass of a component").
* `henc2` — the `shortOne` components of shape `σ` carrying name `i` total at most `g^σ` at the
  issuing position `pos σ i` (`geometry.md:109` "`g_i` its sum at a single ordinary position";
  `ties.md:56` "embed each bounded array in the corresponding name space by the injective
  translations"), with `pos σ` injective (`ties.md:48` "For fixed description and role, the
  mapping from translate to issuing position is injective").
* `henc3` — the `shortTwo` components of shape `σ` with name `i` on the first cycle row and `j` on
  the second (`orient`) total at most `K^σ(posA σ i, posB σ j)` (`geometry.md:109` "`K_ij` the sum
  with both ordinary positions fixed"), `posA σ`, `posB σ` injective (`ties.md:48`).

## Per-shape inputs (proved on the ADL in `Probe3GEOMShape`, `…H95`, `…G11`)

* class 1: `X_σ ≤ B_σ` — `h95_shape` (H95), `h101_shape` (H101);
* class 2: `‖g^σ‖₂ ≤ β_σ` — `g11_class2_shape`/`_rate`;
* class 3: rows of `K^σ` `≤ ρ_σ`, columns `≤ κ_σ`, `‖K^σ‖_HS ≤ h_σ` — `g11_class3_shape`.

## Count inputs (§5, `Probe3GEOMCount.count_graded`)

`Σ_σ C_*^{k_σ} B_σ ≤ b`, `Σ_σ β_σ ≤ r₇`, `Σ_σ 2√(κ_σ ρ_σ) ≤ a`, `(Σ_σ 2h_σ)² ≤ a²ℰ`.

## Theorems

* `names_card_le_rows` (INV-0 ⇒ `#names ≤ #rows`), `orient_of_KT` (a `shortTwo` component carrying
  `i ≠ j` is oriented `(i,j)` or `(j,i)`; from A2's `shortTwo_names`).
* `mass1_le_shapes` → `H95`, `H101`; `gT_le_shapes` → `HG11g`; `KT_le_shapes`;
  `HG11op_of_shapes` (signed test vectors, **one Schur bound per shape and orientation**, never a
  single Schur bound for the symmetrized `K`); `HG11hs_of_shapes`.
* `m1Hyp_geom` / **`m2_geom`**: the root (M1) and (M2) for the classified components, with the
  in-scope hypotheses `H95, H101, HG11g, HG11op, HG11hs` of `m1Hyp_of_types` **discharged** from
  the encoding, per-shape and count inputs above.  `H58`, `H60`, `HM3` (`ties.md:58, 60`) are out
  of this track's scope and are passed through unchanged.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom

open Finset CritFPTAS.SCGen CritFPTAS.SCCube CritFPTAS.Probe2A2

variable {Name Row Word SetId Comp : Type*} [DecidableEq Name] [DecidableEq Row]
variable (S : CompSys Name Row Word SetId Comp)

/-- A `two`-cycle component with name `i` on its first cycle row and `j` on its second. -/
def orient (c : Comp) (i j : Name) : Prop :=
  ∃ v₁ v₂, S.shape c = .two v₁ v₂ ∧ S.nm v₁ = some i ∧ S.nm v₂ = some j

/-- INV-0 (a row carries at most one name) gives `#names ≤ #rows`. -/
theorem names_card_le_rows (c : Comp) : (S.names c).card ≤ (S.rows c).card := by
  unfold CompSys.names
  calc ((S.rows c).biUnion fun r => (S.nm r).toFinset).card
      ≤ ∑ r ∈ S.rows c, (S.nm r).toFinset.card := card_biUnion_le
    _ ≤ ∑ r ∈ S.rows c, 1 := sum_le_sum fun r _ => CompSys.card_toFinset_le _
    _ = (S.rows c).card := by simp

/-- A `shortTwo` component carrying two distinct names `i, j` is oriented `(i,j)` or `(j,i)`. -/
theorem orient_of_KT {c : Comp} (h : S.ctype c = .shortTwo) {i j : Name}
    (hi : i ∈ S.names c) (hj : j ∈ S.names c) (hij : i ≠ j) :
    orient S c i j ∨ orient S c j i := by
  obtain ⟨v₁, v₂, i', j', hsh, h1, h2, hnames, -⟩ := S.shortTwo_names h
  rw [hnames] at hi hj
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl hij
  · exact Or.inl ⟨v₁, v₂, hsh, h1, h2⟩
  · exact Or.inr ⟨v₁, v₂, hsh, h1, h2⟩
  · exact absurd rfl hij

variable [Fintype Name] [Fintype Comp] [DecidableEq Comp]

/-- Fiberwise regrouping of a filtered sum. -/
theorem sum_filter_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (p : α → Prop)
    [DecidablePred p] (g : α → β) (f : α → ℝ) :
    ∑ a ∈ univ.filter p, f a = ∑ b, ∑ a ∈ univ.filter (fun a => p a ∧ g a = b), f a := by
  rw [← Finset.sum_fiberwise (univ.filter p) g f]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.filter_filter]

/-! ## Class 1 -/

open Classical in
/-- **Class 1 by shapes**: `mass1 τ ≤ Σ_σ C_*^{k_σ} X_σ` (`ties.md:11`, the factor `C_*` per
name, bounded by `k_σ` via INV-0). -/
theorem mass1_le_shapes {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp)
    (kσ : Shp → ℕ) (hrows : ∀ c, (S.rows c).card ≤ kσ (shp c)) (τ : CType) (X : Shp → ℝ)
    (henc1 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = τ ∧ shp c = σ), S.w c ≤ X σ) :
    S.mass1 τ ≤ ∑ σ, tieCstar ^ kσ σ * X σ := by
  have hC : (1 : ℝ) ≤ tieCstar := Real.one_le_exp (by norm_num)
  unfold CompSys.mass1
  rw [sum_filter_fiber _ shp]
  refine sum_le_sum fun σ _ => ?_
  calc ∑ c ∈ univ.filter (fun c => S.ctype c = τ ∧ shp c = σ),
        S.w c * tieCstar ^ (S.names c).card
      ≤ ∑ c ∈ univ.filter (fun c => S.ctype c = τ ∧ shp c = σ), S.w c * tieCstar ^ kσ σ := by
        refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (S.w_nonneg c)
        have hσ : shp c = σ := (mem_filter.1 hc).2.2
        refine pow_le_pow_right₀ hC ?_
        exact (names_card_le_rows S c).trans (hσ ▸ hrows c)
    _ = tieCstar ^ kσ σ * ∑ c ∈ univ.filter (fun c => S.ctype c = τ ∧ shp c = σ), S.w c := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ tieCstar ^ kσ σ * X σ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
        convert henc1 σ using 2

/-! ## Class 2 -/

open Classical in
/-- **Class 2 by shapes** (`ties.md:56` + Minkowski, `geometry.md:124`):
`‖g_{shortOne}‖₂ ≤ Σ_σ β_σ` when `‖g^σ‖₂ ≤ β_σ`. -/
theorem gT_le_shapes {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp)
    (I : Shp → Type*) [∀ σ, Fintype (I σ)] (pos : ∀ σ, Name → Option (I σ))
    (hinj : ∀ σ i i' p, pos σ i = some p → pos σ i' = some p → i = i')
    (f : ∀ σ, I σ → ℝ)
    (henc2 : ∀ σ i, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortOne ∧ i ∈ S.names c) ∧
      shp c = σ), S.w c ≤ embed (pos σ) (f σ) i)
    (β : Shp → ℝ) (hβ0 : ∀ σ, 0 ≤ β σ) (hβ : ∀ σ, ∑ p, f σ p ^ 2 ≤ β σ ^ 2) :
    ∑ i, S.gT .shortOne i ^ 2 ≤ (∑ σ, β σ) ^ 2 := by
  have hle : ∀ i, S.gT .shortOne i ≤ ∑ σ, embed (pos σ) (f σ) i := by
    intro i
    unfold CompSys.gT
    rw [sum_filter_fiber _ shp]
    exact sum_le_sum fun σ _ => by convert henc2 σ i using 2
  have h0 : ∀ i, 0 ≤ S.gT .shortOne i := fun i => sum_nonneg fun c _ => S.w_nonneg c
  calc ∑ i, S.gT .shortOne i ^ 2 ≤ ∑ i, (∑ σ, embed (pos σ) (f σ) i) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (hle i) 2
    _ ≤ (∑ σ, β σ) ^ 2 :=
        minkowski_sum univ (fun σ i => embed (pos σ) (f σ) i) β (fun σ _ => hβ0 σ)
          fun σ _ => (sum_sq_embed_le (pos σ) (hinj σ) (f σ)).trans (hβ σ)

/-! ## Class 3 -/

open Classical in
/-- **Class 3 by shapes and orientations**: `K_{ij} ≤ Σ_σ (E^σ_{ij} + E^σ_{ji})`, `E^σ` the
embedded pivot array of shape `σ` ("summing both orientations", `ties.md:16`). -/
theorem KT_le_shapes {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp)
    (I : Shp → Type*) (posA posB : ∀ σ, Name → Option (I σ)) (K : ∀ σ, I σ → I σ → ℝ)
    (henc3 : ∀ σ i j, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortTwo ∧ orient S c i j) ∧
      shp c = σ), S.w c ≤ embed2 (posA σ) (posB σ) (K σ) i j) (i j : Name) :
    S.KT i j ≤ ∑ σ, (embed2 (posA σ) (posB σ) (K σ) i j + embed2 (posA σ) (posB σ) (K σ) j i) := by
  have hsplit : S.KT i j ≤
      ∑ c ∈ univ.filter (fun c => S.ctype c = .shortTwo ∧ orient S c i j), S.w c +
      ∑ c ∈ univ.filter (fun c => S.ctype c = .shortTwo ∧ orient S c j i), S.w c := by
    unfold CompSys.KT
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    by_cases hP : S.ctype c = .shortTwo ∧ i ∈ S.names c ∧ j ∈ S.names c ∧ i ≠ j
    · rw [if_pos hP]
      obtain ⟨h2, hi, hj, hij⟩ := hP
      rcases orient_of_KT S h2 hi hj hij with ho | ho
      · have e1 : (if S.ctype c = .shortTwo ∧ orient S c i j then S.w c else 0) = S.w c :=
          if_pos ⟨h2, ho⟩
        rw [e1]
        have : 0 ≤ (if S.ctype c = .shortTwo ∧ orient S c j i then S.w c else 0) := by
          split_ifs <;> simp [S.w_nonneg c]
        linarith
      · have e1 : (if S.ctype c = .shortTwo ∧ orient S c j i then S.w c else 0) = S.w c :=
          if_pos ⟨h2, ho⟩
        rw [e1]
        have : 0 ≤ (if S.ctype c = .shortTwo ∧ orient S c i j then S.w c else 0) := by
          split_ifs <;> simp [S.w_nonneg c]
        linarith
    · rw [if_neg hP]
      have h1 : 0 ≤ (if S.ctype c = .shortTwo ∧ orient S c i j then S.w c else 0) := by
        split_ifs <;> simp [S.w_nonneg c]
      have h2 : 0 ≤ (if S.ctype c = .shortTwo ∧ orient S c j i then S.w c else 0) := by
        split_ifs <;> simp [S.w_nonneg c]
      linarith
  refine hsplit.trans ?_
  rw [sum_add_distrib, sum_filter_fiber _ shp, sum_filter_fiber _ shp]
  exact add_le_add (sum_le_sum fun σ _ => by convert henc3 σ i j using 2)
    (sum_le_sum fun σ _ => by convert henc3 σ j i using 2)

theorem KT_nonneg (i j : Name) : 0 ≤ S.KT i j := by
  classical
  unfold CompSys.KT; exact sum_nonneg fun c _ => S.w_nonneg c

open Classical in
/-- **(G11) operator bound for signed test vectors** (`ties.md:15`, the root `M1Hyp.opnorm`):
one Schur bound per shape and orientation (`schur_signed_rect`), summed. -/
theorem HG11op_of_shapes {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp)
    (I : Shp → Type*) [∀ σ, Fintype (I σ)] (posA posB : ∀ σ, Name → Option (I σ))
    (hinjA : ∀ σ i i' p, posA σ i = some p → posA σ i' = some p → i = i')
    (hinjB : ∀ σ i i' p, posB σ i = some p → posB σ i' = some p → i = i')
    (K : ∀ σ, I σ → I σ → ℝ) (hK0 : ∀ σ p q, 0 ≤ K σ p q)
    (henc3 : ∀ σ i j, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortTwo ∧ orient S c i j) ∧
      shp c = σ), S.w c ≤ embed2 (posA σ) (posB σ) (K σ) i j)
    (ρ κ : Shp → ℝ) (hρ0 : ∀ σ, 0 ≤ ρ σ) (hκ0 : ∀ σ, 0 ≤ κ σ)
    (hrow : ∀ σ p, ∑ q, K σ p q ≤ ρ σ) (hcol : ∀ σ q, ∑ p, K σ p q ≤ κ σ)
    (a : ℝ) (hcnt : ∑ σ, 2 * Real.sqrt (κ σ * ρ σ) ≤ a) (x y : Name → ℝ) :
    ∑ i, ∑ j, x i * S.KT i j * y j ≤
      a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
  set E := fun σ i j => embed2 (posA σ) (posB σ) (K σ) i j with hE
  have hE0 : ∀ σ i j, 0 ≤ E σ i j := fun σ i j => embed2_nonneg _ _ (hK0 σ) i j
  have hKb := KT_le_shapes S shp I posA posB K henc3
  set nx := Real.sqrt (∑ i, x i ^ 2)
  set ny := Real.sqrt (∑ j, y j ^ 2)
  have hnx : Real.sqrt (∑ i, |x i| ^ 2) = nx := by simp only [sq_abs]; rfl
  have hny : Real.sqrt (∑ j, |y j| ^ 2) = ny := by simp only [sq_abs]; rfl
  -- step 1: absolute values
  have h1 : ∑ i, ∑ j, x i * S.KT i j * y j ≤ ∑ i, ∑ j, |x i| * S.KT i j * |y j| := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    calc x i * S.KT i j * y j ≤ |x i * S.KT i j * y j| := le_abs_self _
      _ = |x i| * S.KT i j * |y j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (KT_nonneg S i j)]
  -- step 2: entrywise domination
  have h2 : ∑ i, ∑ j, |x i| * S.KT i j * |y j| ≤
      ∑ i, ∑ j, |x i| * (∑ σ, (E σ i j + E σ j i)) * |y j| :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKb i j) (abs_nonneg _))
        (abs_nonneg _)
  -- step 3: split by shape and orientation
  have h3 : ∑ i, ∑ j, |x i| * (∑ σ, (E σ i j + E σ j i)) * |y j| =
      ∑ σ, ((∑ i, ∑ j, |x i| * E σ i j * |y j|) + ∑ i, ∑ j, |x i| * E σ j i * |y j|) := by
    have e : ∀ i j, |x i| * (∑ σ, (E σ i j + E σ j i)) * |y j| =
        ∑ σ, (|x i| * E σ i j * |y j| + |x i| * E σ j i * |y j|) := by
      intro i j; rw [mul_sum, sum_mul]; exact sum_congr rfl fun σ _ => by ring
    simp_rw [e]
    calc ∑ i, ∑ j, ∑ σ, (|x i| * E σ i j * |y j| + |x i| * E σ j i * |y j|)
        = ∑ i, ∑ σ, ∑ j, (|x i| * E σ i j * |y j| + |x i| * E σ j i * |y j|) :=
          sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ σ, ∑ i, ∑ j, (|x i| * E σ i j * |y j| + |x i| * E σ j i * |y j|) :=
          Finset.sum_comm
      _ = _ := sum_congr rfl fun σ _ => by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => sum_add_distrib
  -- step 4: Schur per piece
  have h4 : ∀ σ, (∑ i, ∑ j, |x i| * E σ i j * |y j|) + ∑ i, ∑ j, |x i| * E σ j i * |y j| ≤
      2 * Real.sqrt (κ σ * ρ σ) * nx * ny := by
    intro σ
    have hA := schur_signed_rect (E σ) (hE0 σ) (a := κ σ) (b := ρ σ)
      (fun j => embed2_colsum_le (posA σ) (posB σ) (hinjA σ) (hK0 σ) (hκ0 σ) (hcol σ) j)
      (fun i => embed2_rowsum_le (posA σ) (posB σ) (hinjB σ) (hK0 σ) (hρ0 σ) (hrow σ) i)
      (fun i => |x i|) (fun j => |y j|)
    have hB := schur_signed_rect (fun i j => E σ j i) (fun i j => hE0 σ j i)
      (a := ρ σ) (b := κ σ)
      (fun j => embed2_rowsum_le (posA σ) (posB σ) (hinjB σ) (hK0 σ) (hρ0 σ) (hrow σ) j)
      (fun i => embed2_colsum_le (posA σ) (posB σ) (hinjA σ) (hK0 σ) (hκ0 σ) (hcol σ) i)
      (fun i => |x i|) (fun j => |y j|)
    rw [hnx, hny] at hA hB
    rw [mul_comm (ρ σ) (κ σ)] at hB
    linarith
  have hnxy : 0 ≤ nx * ny := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc ∑ i, ∑ j, x i * S.KT i j * y j ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := h3
    _ ≤ ∑ σ, 2 * Real.sqrt (κ σ * ρ σ) * nx * ny := sum_le_sum fun σ _ => h4 σ
    _ = (∑ σ, 2 * Real.sqrt (κ σ * ρ σ)) * (nx * ny) := by
        rw [sum_mul]; exact sum_congr rfl fun σ _ => by ring
    _ ≤ a * (nx * ny) := mul_le_mul_of_nonneg_right hcnt hnxy
    _ = a * nx * ny := by ring

open Classical in
/-- **(G11) Hilbert–Schmidt bound** (`ties.md:16`), by Minkowski over shapes and orientations. -/
theorem HG11hs_of_shapes {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp)
    (I : Shp → Type*) [∀ σ, Fintype (I σ)] (posA posB : ∀ σ, Name → Option (I σ))
    (hinjA : ∀ σ i i' p, posA σ i = some p → posA σ i' = some p → i = i')
    (hinjB : ∀ σ i i' p, posB σ i = some p → posB σ i' = some p → i = i')
    (K : ∀ σ, I σ → I σ → ℝ) (hK0 : ∀ σ p q, 0 ≤ K σ p q)
    (henc3 : ∀ σ i j, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortTwo ∧ orient S c i j) ∧
      shp c = σ), S.w c ≤ embed2 (posA σ) (posB σ) (K σ) i j)
    (h : Shp → ℝ) (hh0 : ∀ σ, 0 ≤ h σ) (hhs : ∀ σ, ∑ p, ∑ q, K σ p q ^ 2 ≤ h σ ^ 2)
    (a E : ℝ) (hcnt : (∑ σ, 2 * h σ) ^ 2 ≤ a ^ 2 * E) :
    ∑ i, ∑ j, S.KT i j ^ 2 ≤ a ^ 2 * E := by
  set Em := fun σ i j => embed2 (posA σ) (posB σ) (K σ) i j with hEm
  have hE0 : ∀ σ i j, 0 ≤ Em σ i j := fun σ i j => embed2_nonneg _ _ (hK0 σ) i j
  have hKb := KT_le_shapes S shp I posA posB K henc3
  have hpt : ∀ i j, S.KT i j ^ 2 ≤ (∑ σ, (Em σ i j + Em σ j i)) ^ 2 := fun i j =>
    pow_le_pow_left₀ (KT_nonneg S i j) (hKb i j) 2
  have hsq : ∀ σ, ∑ p : Name × Name, Em σ p.1 p.2 ^ 2 ≤ h σ ^ 2 := by
    intro σ
    rw [Fintype.sum_prod_type' (fun a b => Em σ a b ^ 2)]
    exact (embed2_hs_le (posA σ) (posB σ) (hinjA σ) (hinjB σ) (K σ)).trans (hhs σ)
  have hsqT : ∀ σ, ∑ p : Name × Name, Em σ p.2 p.1 ^ 2 ≤ h σ ^ 2 := by
    intro σ
    rw [Fintype.sum_prod_type' (fun a b => Em σ b a ^ 2), Finset.sum_comm]
    exact (embed2_hs_le (posA σ) (posB σ) (hinjA σ) (hinjB σ) (K σ)).trans (hhs σ)
  have hmk := minkowski_sum (N := Name × Name) univ
    (fun σ p => Em σ p.1 p.2 + Em σ p.2 p.1) (fun σ => 2 * h σ)
    (fun σ _ => by linarith [hh0 σ])
    (fun σ _ => by
      have := sum_sq_add_le' (fun p : Name × Name => Em σ p.1 p.2)
        (fun p : Name × Name => Em σ p.2 p.1) (h σ) (h σ) (hh0 σ) (hh0 σ) (hsq σ) (hsqT σ)
      rw [show h σ + h σ = 2 * h σ by ring] at this
      exact this)
  calc ∑ i, ∑ j, S.KT i j ^ 2 ≤ ∑ i, ∑ j, (∑ σ, (Em σ i j + Em σ j i)) ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
    _ = ∑ p : Name × Name, (∑ σ, (Em σ p.1 p.2 + Em σ p.2 p.1)) ^ 2 :=
        (Fintype.sum_prod_type' (fun i j => (∑ σ, (Em σ i j + Em σ j i)) ^ 2)).symm
    _ ≤ (∑ σ, 2 * h σ) ^ 2 := hmk
    _ ≤ a ^ 2 * E := hcnt

/-! ## (M1) and (M2) -/

open Classical in
/-- **(M1) for the classified components, with the geometry-§4/(G11) hypotheses discharged.**
In scope (this track): `H95`, `H101` via `mass1_le_shapes`; `HG11g` via `gT_le_shapes`; `HG11op`,
`HG11hs` via `HG11op_of_shapes`, `HG11hs_of_shapes`.  Passed through (out of scope): `H58`,
`H60` (`ties.md:58, 60`), `HM3` (`ties.md:58`, (M3)). -/
theorem m1Hyp_geom (hconv : S.A.Conv) (hcopy : S.A.CopyEdge)
    (hreq : ∀ c, S.ctype c ≠ .optional)
    (a E b58 b60 b95 b101 r3 : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E)
    (H58 : S.mass1 .rootHit ≤ b58) (H60 : S.mass1 .fixedRecv ≤ b60)
    (hr3 : 0 ≤ r3) (HM3 : ∑ i, S.gT .unhitOrd i ^ 2 ≤ r3 ^ 2)
    -- shapes
    {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp) (kσ : Shp → ℕ)
    (hrows : ∀ c, (S.rows c).card ≤ kσ (shp c))
    -- class 1 (H95, H101)
    (X95 X101 : Shp → ℝ)
    (henc95 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .longCyc ∧ shp c = σ), S.w c ≤ X95 σ)
    (henc101 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .shortOff ∧ shp c = σ), S.w c ≤
      X101 σ)
    (hcnt95 : ∑ σ, tieCstar ^ kσ σ * X95 σ ≤ b95)
    (hcnt101 : ∑ σ, tieCstar ^ kσ σ * X101 σ ≤ b101)
    (hb : b58 + b60 + b95 + b101 ≤ a * E)
    -- class 2 (HG11g)
    (I : Shp → Type*) [∀ σ, Fintype (I σ)] (pos : ∀ σ, Name → Option (I σ))
    (hinj : ∀ σ i i' p, pos σ i = some p → pos σ i' = some p → i = i')
    (f : ∀ σ, I σ → ℝ)
    (henc2 : ∀ σ i, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortOne ∧ i ∈ S.names c) ∧
      shp c = σ), S.w c ≤ embed (pos σ) (f σ) i)
    (β : Shp → ℝ) (hβ0 : ∀ σ, 0 ≤ β σ) (hβ : ∀ σ, ∑ p, f σ p ^ 2 ≤ β σ ^ 2)
    (hr : (r3 + ∑ σ, β σ) ^ 2 ≤ a ^ 2 * E)
    -- class 3 (HG11op, HG11hs)
    (posA posB : ∀ σ, Name → Option (I σ))
    (hinjA : ∀ σ i i' p, posA σ i = some p → posA σ i' = some p → i = i')
    (hinjB : ∀ σ i i' p, posB σ i = some p → posB σ i' = some p → i = i')
    (K : ∀ σ, I σ → I σ → ℝ) (hK0 : ∀ σ p q, 0 ≤ K σ p q)
    (henc3 : ∀ σ i j, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortTwo ∧ orient S c i j) ∧
      shp c = σ), S.w c ≤ embed2 (posA σ) (posB σ) (K σ) i j)
    (ρ κ h : Shp → ℝ) (hρ0 : ∀ σ, 0 ≤ ρ σ) (hκ0 : ∀ σ, 0 ≤ κ σ) (hh0 : ∀ σ, 0 ≤ h σ)
    (hrow : ∀ σ p, ∑ q, K σ p q ≤ ρ σ) (hcol : ∀ σ q, ∑ p, K σ p q ≤ κ σ)
    (hhs : ∀ σ, ∑ p, ∑ q, K σ p q ^ 2 ≤ h σ ^ 2)
    (hcntop : ∑ σ, 2 * Real.sqrt (κ σ * ρ σ) ≤ a)
    (hcnths : (∑ σ, 2 * h σ) ^ 2 ≤ a ^ 2 * E) :
    S.tieData.M1Hyp a E :=
  S.m1Hyp_of_types hconv hcopy hreq a E b58 b60 b95 b101 r3 (∑ σ, β σ) ha0 ha hE H58 H60
    ((mass1_le_shapes S shp kσ hrows .longCyc X95 henc95).trans hcnt95)
    ((mass1_le_shapes S shp kσ hrows .shortOff X101 henc101).trans hcnt101)
    hb hr3 (sum_nonneg fun σ _ => hβ0 σ) HM3
    (gT_le_shapes S shp I pos hinj f henc2 β hβ0 hβ) hr
    (HG11op_of_shapes S shp I posA posB hinjA hinjB K hK0 henc3 ρ κ hρ0 hκ0 hrow hcol a hcntop)
    (HG11hs_of_shapes S shp I posA posB hinjA hinjB K hK0 henc3 h hh0 hhs a E hcnths)

open Classical in
/-- **(M2) for the classified components** (root `TieData.m2`), from the geometry-§4/(G11)
inputs.  Same hypotheses as `m1Hyp_geom`. -/
theorem m2_geom (hconv : S.A.Conv) (hcopy : S.A.CopyEdge)
    (hreq : ∀ c, S.ctype c ≠ .optional)
    (a E b58 b60 b95 b101 r3 : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E)
    (H58 : S.mass1 .rootHit ≤ b58) (H60 : S.mass1 .fixedRecv ≤ b60)
    (hr3 : 0 ≤ r3) (HM3 : ∑ i, S.gT .unhitOrd i ^ 2 ≤ r3 ^ 2)
    {Shp : Type*} [Fintype Shp] [DecidableEq Shp] (shp : Comp → Shp) (kσ : Shp → ℕ)
    (hrows : ∀ c, (S.rows c).card ≤ kσ (shp c))
    (X95 X101 : Shp → ℝ)
    (henc95 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .longCyc ∧ shp c = σ), S.w c ≤ X95 σ)
    (henc101 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .shortOff ∧ shp c = σ), S.w c ≤
      X101 σ)
    (hcnt95 : ∑ σ, tieCstar ^ kσ σ * X95 σ ≤ b95)
    (hcnt101 : ∑ σ, tieCstar ^ kσ σ * X101 σ ≤ b101)
    (hb : b58 + b60 + b95 + b101 ≤ a * E)
    (I : Shp → Type*) [∀ σ, Fintype (I σ)] (pos : ∀ σ, Name → Option (I σ))
    (hinj : ∀ σ i i' p, pos σ i = some p → pos σ i' = some p → i = i')
    (f : ∀ σ, I σ → ℝ)
    (henc2 : ∀ σ i, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortOne ∧ i ∈ S.names c) ∧
      shp c = σ), S.w c ≤ embed (pos σ) (f σ) i)
    (β : Shp → ℝ) (hβ0 : ∀ σ, 0 ≤ β σ) (hβ : ∀ σ, ∑ p, f σ p ^ 2 ≤ β σ ^ 2)
    (hr : (r3 + ∑ σ, β σ) ^ 2 ≤ a ^ 2 * E)
    (posA posB : ∀ σ, Name → Option (I σ))
    (hinjA : ∀ σ i i' p, posA σ i = some p → posA σ i' = some p → i = i')
    (hinjB : ∀ σ i i' p, posB σ i = some p → posB σ i' = some p → i = i')
    (K : ∀ σ, I σ → I σ → ℝ) (hK0 : ∀ σ p q, 0 ≤ K σ p q)
    (henc3 : ∀ σ i j, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortTwo ∧ orient S c i j) ∧
      shp c = σ), S.w c ≤ embed2 (posA σ) (posB σ) (K σ) i j)
    (ρ κ h : Shp → ℝ) (hρ0 : ∀ σ, 0 ≤ ρ σ) (hκ0 : ∀ σ, 0 ≤ κ σ) (hh0 : ∀ σ, 0 ≤ h σ)
    (hrow : ∀ σ p, ∑ q, K σ p q ≤ ρ σ) (hcol : ∀ σ q, ∑ p, K σ p q ≤ κ σ)
    (hhs : ∀ σ, ∑ p, ∑ q, K σ p q ^ 2 ≤ h σ ^ 2)
    (hcntop : ∑ σ, 2 * Real.sqrt (κ σ * ρ σ) ≤ a)
    (hcnths : (∑ σ, 2 * h σ) ^ 2 ≤ a ^ 2 * E) (F : Finset Name) :
    S.tieData.total F ≤ tieCstar ^ F.card * Real.exp (4 * a * E) :=
  S.tieData.m2 a E (m1Hyp_geom S hconv hcopy hreq a E b58 b60 b95 b101 r3 ha0 ha hE H58 H60
    hr3 HM3 shp kσ hrows X95 X101 henc95 henc101 hcnt95 hcnt101 hb I pos hinj f henc2 β hβ0 hβ hr
    posA posB hinjA hinjB K hK0 henc3 ρ κ h hρ0 hκ0 hh0 hrow hcol hhs hcntop hcnths) F

end CritFPTAS.SCGeom
