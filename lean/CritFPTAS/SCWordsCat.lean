import CritFPTAS.SCAnPoisson

/-!
# SC-WORDS: the formal path system of (W4) and its block decomposition (`SCWordsCat`)

Obligation `scwords`. Design log: `reports/SCWORDS-design.md`. This module is **sorry-free**:
definitions and proved helpers only.

## Source

`proof/words.md` §2 (`words.md:36–45`): "On any interval of `m` pivots take a formal path with all its
exterior neighbors distinct leaves, including the path neighbor at either end. The neutral law is the
hard-core law with pivot activities `λ_c` and leaf activities `p/q`. … We also allow a pivot fixed
vacant and any subset of its attached leaves deleted. Let `P_v` be conditional expectation at a single
unfixed site. On this finite system every mean-zero spin function `W` admits
`W=Σ_{v unfixed}(I-P_v)h_v`, `max_v‖h_v‖_∞ ≤ C‖W‖_∞`. (W4) The constant is independent of the span
length. … Take all length `L` translates intersecting the pivot interval, clipped to it and including
the leaves of the clipped pivots. Keep multiplicities and set `𝓛=Σ_B(P_B-I)` for the corresponding
block updates. … The integral `h=∫_0^∞ e^{t𝓛}W dt` converges by the zero mean and finite diameter,
solves `-𝓛h=W` and has `Lip h≤2‖W‖_∞`. For fixed exterior of a block solve
`Σ_{v∈B}(I-P_v)g_B=(I-P_B)h` on its conditional mean-zero space, omitting pinned sites. … Each site
belongs to `L` blocks, so `h_v=Σ_{B∋v}g_B` proves (W4)."

## The system (all fixed definitions)

* Vertices are coded in `ℕ × ℕ`: `(i, 0)` is pivot `i < m`; `(i, j)` with `1 ≤ j ≤ d − 1` is the
  `j`-th side leaf of pivot `i`; `(0, d)` is the left path-neighbour leaf of pivot `0`; `(m − 1, d + 1)`
  is the right path-neighbour leaf of pivot `m − 1` (`catSites`). Every pivot has `d + 1` neighbours
  (`catGraph`): its path neighbours (a pivot or an end leaf) and its `d − 1` side leaves; leaves are
  distinct, and there are no other edges.
* Activities (`catLam`): `λ_c` at pivots, `p/q = 1/(d − 1)` at leaves.
* Pins (`catFree d m D = catSites d m \ D`): an arbitrary deleted set `D` — pivots fixed vacant and
  deleted leaves (pins by deletion, as in `SCAnPoisson`: "a vacant pin is absent"). The source allows
  "a pivot fixed vacant and any subset of its attached leaves deleted"; an arbitrary `D` is the
  stronger (uniform over all pin patterns) form.
* The single-site conditional expectations `catP` (`P_v`), on the configurations `CatΩ` (independent
  subsets of the free sites), with the hard-core weight `catWt`.
* Blocks (`blkSites d m L a`, `a < m + L − 1`): the length-`L` translate with pivots
  `a − L + 1, …, a`, clipped to `[0, m)`, with the leaves of its pivots. Each site lies in exactly `L`
  blocks. `blkAgree` ("agree off `B`"), `catPB` (`P_B`).
* `w4Solve L W` (`h`): the fixed POISSON-INV solver of `Σ_B (I − P_B)` (root `poissonSolve` with the
  blocks as sites); on mean-zero `W` it is the mean-zero solution of `−𝓛h = W`, i.e. the source's
  `∫_0^∞ e^{t𝓛}W dt` (equivalently the discrete Neumann series of R-17 / G7 §4.1 divided by the number
  of blocks).
* `blkSolve L a` (`g_B`): the fixed block solver `(Σ_{v ∈ B, free}(I − P_v) + P_B)⁻¹` (block-diagonal
  over the exterior classes); `w4dec L W v` (`h_v`): `Σ_{B ∋ v} g_B((I − P_B)h)`.
* `LipLe f K`: every single flip changes `f` by at most `K` ("the largest one-flip difference").

Reused (exact names): `CritFPTAS.SCAn.Poisson.{hcΩ, hcWt, hcAgree, condExp, poissonOp, poissonSolve,
cls, mem_cls, condExp_apply}` (root `SCAnPoisson`), `CritFPTAS.lamc` (`Basic`), Mathlib
`SimpleGraph.fromRel`, `Ring.inverse`.
-/

namespace CritFPTAS.SC.Words.Cat

open Finset CritFPTAS.SCAn.Poisson

/-! ## 1. The formal path with leaves -/

/-- The vertices of the formal path system on `m` pivots. -/
def catSites (d m : ℕ) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range d) ∪ (if 0 < m then {(0, d), (m - 1, d + 1)} else ∅)

/-- One direction of the edges: pivot–next pivot, pivot–side leaf, the two end leaves. -/
def catRel (d m : ℕ) (u v : ℕ × ℕ) : Prop :=
  u.2 = 0 ∧ u.1 < m ∧ ((v.2 = 0 ∧ v.1 = u.1 + 1 ∧ v.1 < m) ∨ (v.1 = u.1 ∧ 1 ≤ v.2 ∧ v.2 < d) ∨
    (u.1 = 0 ∧ v = (0, d)) ∨ (u.1 + 1 = m ∧ v = (u.1, d + 1)))

instance (d m : ℕ) : DecidableRel (catRel d m) := fun u v => by unfold catRel; infer_instance

/-- **The formal path graph** (`words.md:36`: "a formal path with all its exterior neighbors distinct
leaves, including the path neighbor at either end"). -/
def catGraph (d m : ℕ) : SimpleGraph (ℕ × ℕ) := SimpleGraph.fromRel (catRel d m)

instance (d m : ℕ) : DecidableRel (catGraph d m).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (catRel d m u v ∨ catRel d m v u)))

/-- **The activities**: `λ_c` at pivots, `p/q = 1/(d−1)` at leaves (`words.md:36`). -/
noncomputable def catLam (d : ℕ) (v : ℕ × ℕ) : ℝ := if v.2 = 0 then lamc d else 1 / ((d : ℝ) - 1)

/-- The unfixed sites after deleting `D` (pinned-vacant pivots, deleted leaves). -/
def catFree (d m : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := catSites d m \ D

/-- The configurations of the system: independent subsets of the unfixed sites. -/
abbrev CatΩ (d m : ℕ) (D : Finset (ℕ × ℕ)) : Type := hcΩ (catGraph d m) (catFree d m D)

/-- The hard-core weight of the system. -/
noncomputable def catWt (d m : ℕ) (D : Finset (ℕ × ℕ)) : CatΩ d m D → ℝ :=
  hcWt (catGraph d m) (catFree d m D) (catLam d)

/-- **`P_v`**, conditional expectation at the single unfixed site `v` (`words.md:36`). -/
noncomputable def catP (d m : ℕ) (D : Finset (ℕ × ℕ)) (v : ℕ × ℕ) :
    (CatΩ d m D → ℝ) →ₗ[ℝ] (CatΩ d m D → ℝ) :=
  condExp (catWt d m D) (hcAgree (catGraph d m) (catFree d m D)) v

/-- Mean zero under the neutral law. -/
def MeanZero (d m : ℕ) (D : Finset (ℕ × ℕ)) (W : CatΩ d m D → ℝ) : Prop :=
  ∑ I, catWt d m D I * W I = 0

/-- **The one-flip Lipschitz bound** (`words.md:43`: "the largest one-flip difference `Lip`"): every
pair of configurations differing at one site has values within `K`. -/
def LipLe {d m : ℕ} {D : Finset (ℕ × ℕ)} (f : CatΩ d m D → ℝ) (K : ℝ) : Prop :=
  ∀ I J : CatΩ d m D, (I.1 \ J.1 ∪ J.1 \ I.1).card ≤ 1 → |f I - f J| ≤ K

/-! ## 2. Blocks -/

/-- **The block with index `a`** (`words.md:43`: "all length `L` translates intersecting the pivot
interval, clipped to it and including the leaves of the clipped pivots"): the sites whose pivot index
`i` satisfies `a − L + 1 ≤ i ≤ a`. The indices `a < m + L − 1` give exactly the translates meeting
`[0, m)`; every site lies in exactly `L` of them. -/
def blkSites (d m L a : ℕ) : Finset (ℕ × ℕ) :=
  (catSites d m).filter fun v => v.1 ≤ a ∧ a < v.1 + L

/-- The block indices (with multiplicity: "Keep multiplicities"). -/
def blkIdx (m L : ℕ) : Finset ℕ := range (m + L - 1)

/-- "Agree off the block `a`". -/
def blkAgree (d m : ℕ) (D : Finset (ℕ × ℕ)) (L : ℕ) (a : ℕ) (I J : CatΩ d m D) : Prop :=
  I.1 \ blkSites d m L a = J.1 \ blkSites d m L a

instance (d m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ) : DecidableRel (blkAgree d m D L a) :=
  fun I J => by unfold blkAgree; infer_instance

/-- **`P_B`**, the block update (conditional expectation given the exterior of the block). -/
noncomputable def catPB (d m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ) :
    (CatΩ d m D → ℝ) →ₗ[ℝ] (CatΩ d m D → ℝ) :=
  condExp (catWt d m D) (blkAgree d m D L) a

/-- **`h`**: the fixed POISSON-INV solver of `Σ_B (I − P_B)` (`words.md:43`: "`h=∫_0^∞ e^{t𝓛}W dt`
… solves `-𝓛h=W`"). -/
noncomputable def w4Solve (d m : ℕ) (D : Finset (ℕ × ℕ)) (L : ℕ) (W : CatΩ d m D → ℝ) :
    CatΩ d m D → ℝ :=
  poissonSolve (catWt d m D) (blkAgree d m D L) (blkIdx m L) W

/-- The operator `Σ_{v ∈ B, unfixed}(I − P_v) + P_B` of the block solve. -/
noncomputable def blkOp (d m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ) :
    (CatΩ d m D → ℝ) →ₗ[ℝ] (CatΩ d m D → ℝ) :=
  (∑ v ∈ blkSites d m L a ∩ catFree d m D, (LinearMap.id - catP d m D v)) + catPB d m D L a

/-- **`g_B`**: the fixed block solver (`words.md:45`: "For fixed exterior of a block solve
`Σ_{v∈B}(I-P_v)g_B=(I-P_B)h` on its conditional mean-zero space, omitting pinned sites"). -/
noncomputable def blkSolve (d m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ) :
    (CatΩ d m D → ℝ) →ₗ[ℝ] (CatΩ d m D → ℝ) :=
  Ring.inverse (blkOp d m D L a)

/-- **The (W4) decomposition** `h_v = Σ_{B ∋ v} g_B` (`words.md:45`). -/
noncomputable def w4dec (d m : ℕ) (D : Finset (ℕ × ℕ)) (L : ℕ) (W : CatΩ d m D → ℝ) (v : ℕ × ℕ) :
    CatΩ d m D → ℝ :=
  ∑ a ∈ (blkIdx m L).filter (fun a => v ∈ blkSites d m L a),
    blkSolve d m D L a (w4Solve d m D L W - catPB d m D L a (w4Solve d m D L W))

/-! ## 3. Proved helpers -/

/-- Every site of a block has its pivot index in `[a − L + 1, a]`, so a site lies in at most `L`
blocks. -/
theorem card_blocks_containing_le (m L : ℕ) (d : ℕ) (v : ℕ × ℕ) :
    ((blkIdx m L).filter (fun a => v ∈ blkSites d m L a)).card ≤ L := by
  have hsub : (blkIdx m L).filter (fun a => v ∈ blkSites d m L a) ⊆ Ico v.1 (v.1 + L) := by
    intro a ha
    simp only [mem_filter, blkSites, mem_Ico] at ha ⊢
    exact ⟨ha.2.2.1, ha.2.2.2⟩
  calc _ ≤ (Ico v.1 (v.1 + L)).card := card_le_card hsub
    _ = L := by simp

/-- A free site lies in the block indexed by its own pivot index (for `L ≥ 1`). -/
theorem mem_blk_self {d m L : ℕ} (hL : 1 ≤ L) {v : ℕ × ℕ} (hv : v ∈ catSites d m) :
    v.1 ∈ blkIdx m L ∧ v ∈ blkSites d m L v.1 := by
  have hv1 : v.1 < m := by
    unfold catSites at hv
    rw [mem_union] at hv
    rcases hv with h | h
    · exact (mem_range.mp (mem_product.mp h).1)
    · split_ifs at h with hm
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl <;> simp <;> omega
      · simp at h
  refine ⟨?_, ?_⟩
  · unfold blkIdx; rw [mem_range]; omega
  · unfold blkSites; rw [mem_filter]; exact ⟨hv, le_rfl, by omega⟩

/-- The activities are positive on every site, for `d ≥ 2`. -/
theorem catLam_pos {d : ℕ} (hd : 2 ≤ d) (v : ℕ × ℕ) : 0 < catLam d v := by
  unfold catLam
  split_ifs
  · exact lamc_pos hd
  · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity

/-- **Idempotence of a conditional expectation** (generic): `P_s (P_s g) = P_s g` for an
equivalence `s v` and positive weights ("the average of the class average is the class average"). -/
theorem condExp_idem {Ω V : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω)
    {s : V → Ω → Ω → Prop} [∀ v, DecidableRel (s v)] {v : V} (hs : Equivalence (s v))
    (g : Ω → ℝ) : condExp μ s v (condExp μ s v g) = condExp μ s v g := by
  funext ω
  have hcls : ∀ ω' ∈ cls s v ω, cls s v ω' = cls s v ω := by
    intro ω' hω'
    rw [mem_cls] at hω'
    ext x
    rw [mem_cls, mem_cls]
    exact ⟨fun h => hs.trans hω' h, fun h => hs.trans (hs.symm hω') h⟩
  have hconst : ∀ ω' ∈ cls s v ω, condExp μ s v g ω' = condExp μ s v g ω := by
    intro ω' hω'
    rw [condExp_apply, condExp_apply, hcls ω' hω']
  have hmem : ω ∈ cls s v ω := mem_cls.mpr (hs.refl ω)
  have hpos : (0 : ℝ) < ∑ ω' ∈ cls s v ω, μ ω' :=
    Finset.sum_pos (fun ω' _ => hμ ω') ⟨ω, hmem⟩
  have hsum : ∑ ω' ∈ cls s v ω, μ ω' * condExp μ s v g ω' =
      ∑ ω' ∈ cls s v ω, μ ω' * condExp μ s v g ω :=
    Finset.sum_congr rfl (fun ω' hω' => by rw [hconst ω' hω'])
  have e := condExp_apply μ s v (condExp μ s v g) ω
  simp only [RCLike.ofReal_real_eq_id, id] at e
  rw [e, hsum, ← Finset.sum_mul]
  field_simp

end CritFPTAS.SC.Words.Cat
