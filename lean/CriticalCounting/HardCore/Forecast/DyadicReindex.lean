import CriticalCounting.HardCore.Forecast.ForecastBridge
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Appendix E: dyadic reindexing of the original independent seeds

This is a bijection of *seed coordinates*, including the terminal seed, not
of decoded paths. At level r the tag records every right endpoint of a cell
of length 2^(r+1). A block records all remaining seeds of that cell. Each
block contains exactly one seed born at r. The product pushforward is
unnormalised; it holds even for a tag of mass zero.

The final bounds consume the branch approximation and the original-product
discard estimate. They do not assert those physical estimates.

Integration notes (review). Status: exact bookkeeping, no physical estimate. This module discharges `hμ0`, `hμ1`, `htag`, `hX`, `hw` and `hpush` of `LayerEnergy.branch_energy`. It does so for the actual nominal seed law `P.nomSeedLaw (rootDart s) t` on `Fin (2^padExp t)`, at every level `r : Fin (padExp t)`. The cover is the 2-adic birth-level cover `midpoints r` that `LevelBudget`/`forecast_of_levels` already use, and it agrees with the decoder of Seeds/Dyadic.lean: seed `j` sits at position `j+1`, and level-`r` seeds are the midpoints of aligned intervals of length `2^(r+1)`. The tag is the raw vector of coarse seeds (levels > r and the terminal seed). The blocks are the raw interior seeds of each cell. The block law `blockLaw` is the original product and does not depend on the tag. So `hpush` is the exact Fubini identity of the original product (Appendix E's 'original group product'), with no normalisation and no division by null tag weights. The earlier open item 'hpush, from Seeds/Dyadic.lean but not linked' is therefore closed in seed coordinates, which is the form `branch_energy` consumes. The decoded form ('the groups give independent endpoint bridges') is not linked: `bridge_law`, `bridge_dependsOn` and `fill` are not used here. Caveat on the hypotheses: `regroup` is a bijection, so `hd` always holds with `charge = 0` by taking `R := fun c y => f ((regroup (positions r) _).symm (c, y))`. All physical content of `nominal_branch_energy` therefore sits in `hg`: an order-`k` approximation in the block ANOVA of each tag-fibre section, under the original block product. The output of `selector_recovery`, applied on the block product (coordinates = cells, law = `blockLaw`, order `j+k`), has exactly this form. That instantiation is not done here: tests on blocks, `hdom` against the passing product, and the passing-law tail. Also still open: the glue to `LevelBudget` (apply this result to `Re f` and `Im f`, sum over `r : Fin (padExp t)`, and choose `k` with `1 + Σ_r k_r ≤ h`); the discard/virtual-readout bound behind `hd`; uniform choices `k_r = poly(L)` and `b = O(L)`; and the case `t > n+1`. Nothing in this module bounds the cost of any computation.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-dyadic-reindex/v2 (sha256 3ab27fae...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic

open Finset Integration Integration.Selector Seeds

section Product

variable {N p w : ℕ} (e : (Fin p ⊕ (Fin p × Fin w)) ≃ Fin N)

/-- Coarse seeds, one at the end of each cell. -/
abbrev Tag (Ω : Fin N → Type*) := ∀ j : Fin p, Ω (e (.inl j))

/-- Interior seeds of one cell; the alphabets need not be identical. -/
abbrev Block (Ω : Fin N → Type*) (j : Fin p) := ∀ i : Fin w, Ω (e (.inr (j, i)))

variable {Ω : Fin N → Type*}

def tag (x : ∀ i, Ω i) : Tag e Ω := fun j => x (e (.inl j))

def groups (x : ∀ i, Ω i) (j : Fin p) : Block e Ω j := fun i => x (e (.inr (j, i)))

private def depCurry {A B : Type*} (π : A × B → Type*) :
    (∀ i, π i) ≃ (∀ a b, π (a, b)) where
  toFun f a b := f (a, b)
  invFun g ab := g ab.1 ab.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact product-space reindexing before any decoding or screening. -/
def regroup (Ω : Fin N → Type*) : (∀ i, Ω i) ≃ Tag e Ω × (∀ j, Block e Ω j) :=
  (Equiv.piCongrLeft Ω e).symm.trans
    ((Equiv.sumPiEquivProdPi (fun i => Ω (e i))).trans
      (Equiv.prodCongr (Equiv.refl _) (depCurry (fun ji => Ω (e (.inr ji))))))

theorem regroup_apply (x : ∀ i, Ω i) : regroup e Ω x = (tag e x, groups e x) := rfl

def tagWeight (μ : ∀ i, Ω i → ℝ) (c : Tag e Ω) : ℝ :=
  pmass (fun j => μ (e (.inl j))) c

def blockLaw (μ : ∀ i, Ω i → ℝ) (j : Fin p) (z : Block e Ω j) : ℝ :=
  pmass (fun i => μ (e (.inr (j, i)))) z

theorem mass_split (μ : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) :
    pmass μ x = tagWeight e μ (tag e x) * pmass (blockLaw e μ) (groups e x) := by
  simp only [pmass, tagWeight, blockLaw, tag, groups]
  rw [← Equiv.prod_comp e (fun i => μ i (x i)), Fintype.prod_sum_type,
    Fintype.prod_prod_type]

variable {μ : ∀ i, Ω i → ℝ}

theorem tagWeight_nonneg (hμ0 : ∀ i ω, 0 ≤ μ i ω) (c : Tag e Ω) : 0 ≤ tagWeight e μ c := by
  unfold tagWeight pmass
  exact Finset.prod_nonneg fun j _ => hμ0 (e (.inl j)) (c j)

theorem blockLaw_nonneg (hμ0 : ∀ i ω, 0 ≤ μ i ω) (j : Fin p) (z : Block e Ω j) :
    0 ≤ blockLaw e μ j z := by
  unfold blockLaw pmass
  exact Finset.prod_nonneg fun i _ => hμ0 (e (.inr (j, i))) (z i)

variable [∀ i, Fintype (Ω i)]

theorem sum_tagWeight (hμ1 : ∀ i, ∑ ω, μ i ω = 1) : ∑ c, tagWeight e μ c = 1 :=
  sum_pmass (μ := fun j => μ (e (.inl j))) (fun j => hμ1 (e (.inl j)))

theorem sum_blockLaw (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (j : Fin p) :
    ∑ z, blockLaw e μ j z = 1 :=
  sum_pmass (μ := fun i => μ (e (.inr (j, i)))) (fun i => hμ1 (e (.inr (j, i))))

variable [∀ i, DecidableEq (Ω i)]

/-- The exact tag-fibre identity required by branch_energy; no normalization. -/
theorem pushforward (μ : ∀ i, Ω i → ℝ) (c : Tag e Ω) (F : (∀ j, Block e Ω j) → ℝ) :
    ∑ x ∈ univ.filter (fun x => tag e x = c), pmass μ x * F (groups e x) =
      tagWeight e μ c * ∑ y, pmass (blockLaw e μ) y * F y := by
  let H : Tag e Ω × (∀ j, Block e Ω j) → ℝ := fun z =>
    if z.1 = c then tagWeight e μ z.1 * (pmass (blockLaw e μ) z.2 * F z.2) else 0
  rw [Finset.sum_filter]
  calc
    _ = ∑ x, H (regroup e Ω x) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [H, regroup_apply, mass_split e μ x, mul_assoc]
    _ = ∑ z, H z := Equiv.sum_comp (regroup e Ω) H
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_eq_single_of_mem c (mem_univ c)]
      · simp only [H, if_pos rfl, ← Finset.mul_sum]
      · intro z _ hzc
        simp [H, hzc]

end Product

section Dyadic

private def splitSlots (p w : ℕ) : (Fin p ⊕ (Fin p × Fin w)) ≃ Fin p × Fin (w+1) where
  toFun := Sum.elim (fun j => (j, Fin.last w)) (fun ji => (ji.1, ji.2.castSucc))
  invFun v := if hv : v.2.val < w then Sum.inr (v.1, ⟨v.2.val, hv⟩) else Sum.inl v.1
  left_inv := by
    rintro (j | ⟨j, i⟩)
    · simp
    · simp [i.isLt]
  right_inv := by
    rintro ⟨j, i⟩
    dsimp only
    split_ifs with hi
    · rfl
    · exact Prod.ext rfl (Fin.ext (show w = i.val by omega))

variable {b : ℕ} (r : Fin b)

def cells : ℕ := 2 ^ (b - (r.val + 1))
def interior : ℕ := 2 ^ (r.val + 1) - 1

theorem width : interior r + 1 = 2 ^ (r.val + 1) := by
  unfold interior
  exact Nat.sub_add_cancel (show 0 < 2 ^ (r.val + 1) by positivity)

theorem pack_eq : cells r * (interior r + 1) = 2 ^ b := by
  rw [width]
  unfold cells
  rw [← pow_add, Nat.sub_add_cancel r.isLt]

/-- Coarse endpoint first in the indexing sum, not first in the time interval. -/
def positions : (Fin (cells r) ⊕ (Fin (cells r) × Fin (interior r))) ≃ Fin (2 ^ b) :=
  ((splitSlots _ _).trans finProdFinEquiv).trans (finCongr (pack_eq r))

theorem coarse_pos (j : Fin (cells r)) :
    (positions r (.inl j)).val + 1 = 2 ^ (r.val + 1) * (j.val + 1) := by
  change interior r + (interior r + 1) * j.val + 1 = _
  rw [width, Nat.mul_succ]
  have := width r
  omega

theorem block_pos (j : Fin (cells r)) (i : Fin (interior r)) :
    (positions r (.inr (j, i))).val + 1 = 2 ^ (r.val + 1) * j.val + (i.val + 1) := by
  change i.val + (interior r + 1) * j.val + 1 = _
  rw [width]
  omega

def centre : Fin (interior r) :=
  ⟨2 ^ r.val - 1, by
    unfold interior
    rw [pow_succ]
    have : 0 < 2 ^ r.val := by positivity
    omega⟩

theorem centre_pos : (centre r).val + 1 = 2 ^ r.val :=
  Nat.sub_add_cancel (show 0 < 2 ^ r.val by positivity)

def midSeed (j : Fin (cells r)) : Fin (2 ^ b) := positions r (.inr (j, centre r))

theorem coarse_not_midpoint (j : Fin (cells r)) :
    positions r (.inl j) ∉ midpoints r := by
  intro h
  have he := (mem_filter.mp h).2
  rw [coarse_pos, padicValNat_base_pow_mul (by norm_num) (by omega) (r.val + 1)] at he
  omega

/-- Among all interior symbols only the centre is born at this level. -/
theorem block_midpoint_iff (j : Fin (cells r)) (i : Fin (interior r)) :
    positions r (.inr (j, i)) ∈ midpoints r ↔ i = centre r := by
  constructor
  · intro h
    have he := (mem_filter.mp h).2
    have hdiv : 2 ^ r.val ∣ (positions r (.inr (j, i))).val + 1 := by
      rw [← he]
      exact pow_padicValNat_dvd
    rw [block_pos] at hdiv
    have hd : 2 ^ r.val ∣ 2 ^ (r.val + 1) * j.val :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _
    obtain ⟨k, hk⟩ := (Nat.dvd_add_right hd).mp hdiv
    have hlt : i.val + 1 < 2 ^ r.val * 2 := by
      have hw := width r
      rw [pow_succ] at hw
      omega
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk1 : k = 1 := by
      by_contra h1
      have := Nat.mul_le_mul_left (2 ^ r.val) (show 2 ≤ k by omega)
      omega
    rw [hk1, mul_one] at hk
    exact Fin.ext (show i.val = 2 ^ r.val - 1 by omega)
  · rintro rfl
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [block_pos, centre_pos]
    exact padicValNat_two_aligned (dvd_mul_right _ _)

variable {Ω : Fin (2 ^ b) → Type*}

theorem tag_congr (x y : ∀ i, Ω i) (h : ∀ i ∈ univ \ midpoints r, x i = y i) :
    tag (positions r) x = tag (positions r) y := by
  funext j
  exact h _ (mem_sdiff.mpr ⟨mem_univ _, coarse_not_midpoint r j⟩)

theorem group_congr (x y : ∀ i, Ω i) (h : ∀ i ∈ univ \ midpoints r, x i = y i)
    (j : Fin (cells r)) (hseed : x (midSeed r j) = y (midSeed r j)) :
    groups (positions r) x j = groups (positions r) y j := by
  funext i
  by_cases hi : positions r (.inr (j, i)) ∈ midpoints r
  · have hi' := (block_midpoint_iff r j i).mp hi
    subst i
    exact hseed
  · exact h _ (mem_sdiff.mpr ⟨mem_univ _, hi⟩)

end Dyadic

section Application

variable {b : ℕ} {Ω : Fin (2 ^ b) → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}

/-- Reduced real-sector bound. Only the approximation and discard charges
remain; the tag, single-birth dependence, and pushforward are all proved. -/
theorem dyadic_branch_energy (r : Fin b) (k : ℕ)
    (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (f : (∀ i, Ω i) → ℝ)
    (R : Tag (positions r) Ω → (∀ j, Block (positions r) Ω j) → ℝ)
    (e : Tag (positions r) Ω → ℝ) (charge : ℝ)
    (hg : ∀ c, ∃ g : (∀ j, Block (positions r) Ω j) → ℝ,
      ∑ y, pmass (blockLaw (positions r) μ) y *
        (R c y - anovaTrunc (blockLaw (positions r) μ) k g y)^2 ≤ e c)
    (hd : ∑ x, pmass μ x *
      (f x - R (tag (positions r) x) (groups (positions r) x))^2 ≤ charge) :
    ∑ A ∈ over (midpoints r) k, energy μ f A ≤
      2 * charge + 2 * ∑ c, tagWeight (positions r) μ c * e c :=
  branch_energy (Γ := fun _ : Tag (positions r) Ω => Block (positions r) Ω)
    hμ0 hμ1 (midpoints r) k (fun _ => midSeed r)
    (tag (positions r)) (tag_congr r)
    (fun _ => groups (positions r)) (fun _ => group_congr r)
    (fun _ => blockLaw (positions r) μ) (tagWeight (positions r) μ)
    (tagWeight_nonneg (positions r) hμ0) (pushforward (positions r) μ)
    f R e charge hg hd

end Application

section Nominal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {d : ℕ} (P : PortNumbering G d) (s : HState V d) (t : ℕ)

/-- Exactly the seed alphabets used by the forecast estimate. -/
abbrev NomAlph := SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t)

/-- Specialization to the nominal law; no product-law hypotheses remain. -/
theorem nominal_branch_energy (r : Fin (PortNumbering.padExp t)) (k : ℕ)
    (f : P.NomSeeds (rootDart s) t → ℝ)
    (R : Tag (positions r) (NomAlph P s t) →
      (∀ j, Block (positions r) (NomAlph P s t) j) → ℝ)
    (e : Tag (positions r) (NomAlph P s t) → ℝ) (charge : ℝ)
    (hg : ∀ c, ∃ g : (∀ j, Block (positions r) (NomAlph P s t) j) → ℝ,
      ∑ y, pmass (blockLaw (positions r) (P.nomSeedLaw (rootDart s) t)) y *
        (R c y - anovaTrunc (blockLaw (positions r) (P.nomSeedLaw (rootDart s) t)) k g y)^2
        ≤ e c)
    (hd : ∑ x, pmass (P.nomSeedLaw (rootDart s) t) x *
      (f x - R (tag (positions r) x) (groups (positions r) x))^2 ≤ charge) :
    ∑ A ∈ over (midpoints r) k, energy (P.nomSeedLaw (rootDart s) t) f A ≤
      2 * charge + 2 * ∑ c, tagWeight (positions r) (P.nomSeedLaw (rootDart s) t) c * e c :=
  dyadic_branch_energy (μ := P.nomSeedLaw (rootDart s) t) r k
    (fun j ω => (seedLaw_pos _ _ j ω).le) (fun j => sum_seedLaw _ _ j)
    f R e charge hg hd

end Nominal

end CriticalCounting.ForecastLayers.Dyadic
