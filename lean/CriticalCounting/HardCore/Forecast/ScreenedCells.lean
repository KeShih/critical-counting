import CriticalCounting.HardCore.Forecast.AlignedDecoder
import CriticalCounting.HardCore.Forecast.UnaryPass

/-!
# Fixed-tag stitching and unary-screened cell domination

Fix the coarse seed tag and vary every block independently. For any one
cell, the decoded segment agrees identically with that obtained by varying
just that cell's block. In particular the full-path event factors, with
both endpoints of every cell included. No binary chronology selector is
inserted. A lower bound ξ on each of the two relevant masses, the endpoint
kernel and the unary pass mass, costs ξ² in the *single-cell* estimate.

A nominal cemetery state in one completion kills all physical outputs on
the entire tag. A failed chronological replay need not do so.

Integration notes (review). Status: exact bookkeeping plus one per-cell density inequality. No physical estimate, no cost model. Fix a level r and the coarse tag of a seed vector σ (the raw coarse seeds at multiples of W = 2^(r+1), including the terminal seed).
(i) decoded_cell_congr / assembled_cell: cell j's decoded window, both endpoints included, depends only on the tag and block j. So assembling all blocks afresh (assemble = regroup.symm; replaceBlock σ j z is definitionally assemble (tag σ) (update (groups σ) j z)) agrees on cell j with replacing block j alone.
(ii) stitch_iff / stitched_product: the full-path event factors over cells under any product of block weights, with no positivity or normalisation. stitched_marginal gives the single-cell marginal for normalised weights.
(iii) screen_kernel_dom and nominal_screened_cell/grid: let good be an arbitrary per-block (unary) seed predicate, which the caller may choose depending on the tag, and let ν = screenLaw be the per-block conditioned law of UnaryPass. Then ξ² · P_ν(cell j = p) ≤ pathW(padQ) on cell j, both for single replacement and for the full screened product at the fixed tag. The weight is carried by the hypotheses ξ ≤ K(u_a, u_{a+W}) and ξ ≤ screenMass_j. The statement is trivial at ξ = 0, and screenMass = 0 forces ξ = 0, so UnaryPass's hybrid fallback never enters non-trivially. screenLaw divides only by a nonzero mass, and K is never divided by. This is the per-group density e^{2a'L} of Appendix E (step 13) with ξ = e^{-a'L}; 'no price for other cells' refers to this single-cell marginal only (a joint density over m cells would be ξ^{-2m}, and none is stated).
(iv) cemetery_tag_zero: a nominal cemetery hit in one completion gives histOf = none, curAngle = 0 and readoutVal = 0 for every completion with the same tag. The remark about failed chronological replay is informal and is not proved here.
Relative to AlignedDecoder's open items: (i)–(ii) settle 'path outside the replaced cell unchanged' (as locality; the replaceBlock corollary for j' ≠ j is not stated separately) and 'joint product over cells' at the level of cell indicators, including the replacement of several blocks. The joint bridge law ∏_j K_j · P(path = p) = 1[grid agrees] · pathW(full) is not stated, and neither is the link to the original seed law via DyadicReindex.pushforward and assemble_self.
Still open: the identification of good with internal ordered legality and the single-word geometric tests; binary chronology (Chronology.lean); the discard costs that justify hK/hpass (state count × threshold before the endpoint is revealed; w_c ξ for low-pass tags; w_c P_c ξ for the joint event); the profile chord bounds and the score allowance U; the same-law/swap identities and the flipAt link (step 14); screened_recovery/ReadoutBudget instantiation; the order induction (I)/(II); LevelBudget (step 15); the missing-port domination. Contributed through the Dot helper handoff resumed-forecast-20261213/hc-chronology ('approved v2', sha256 af18c4a4...); the packet checked it only as a verbatim prefix of the Chronology check, and the separate-module build was rechecked by the coordinator.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic

open Finset Seeds

section Product

variable {N p w : ℕ} (e : (Fin p ⊕ (Fin p × Fin w)) ≃ Fin N)
  {Ω : Fin N → Type*}

/-- The original seed vector with every interior block supplied afresh. -/
def assemble (c : Tag e Ω) (x : ∀ j, Block e Ω j) : ∀ i, Ω i :=
  (regroup e Ω).symm (c, x)

theorem assemble_tag (c : Tag e Ω) (x : ∀ j, Block e Ω j) :
    tag e (assemble e c x) = c := by
  have h := (regroup e Ω).apply_symm_apply (c, x)
  rw [regroup_apply] at h
  exact congrArg Prod.fst h

theorem assemble_groups (c : Tag e Ω) (x : ∀ j, Block e Ω j) :
    groups e (assemble e c x) = x := by
  have h := (regroup e Ω).apply_symm_apply (c, x)
  rw [regroup_apply] at h
  exact congrArg Prod.snd h

theorem assemble_self (σ : ∀ i, Ω i) :
    assemble e (tag e σ) (groups e σ) = σ :=
  (regroup e Ω).symm_apply_apply σ

end Product

section Stitch

variable {b : ℕ} (r : Fin b)

/-- Coverage of the *closed* time interval, including time zero and all
shared grid endpoints. No choice at a shared endpoint is required. -/
theorem time_cover (t : ℕ) (ht : t ≤ 2 ^ b) :
    ∃ j : Fin (cells r), origin r j ≤ t ∧ t ≤ origin r j + 2 ^ (r.val + 1) := by
  cases t with
  | zero =>
    refine ⟨⟨0, by unfold cells; positivity⟩, ?_, Nat.zero_le _⟩
    simp [origin]
  | succ t =>
    obtain ⟨slot, hs⟩ := (positions r).surjective ⟨t, ht⟩
    rcases slot with j | ⟨j, i⟩
    · have he := coarse_pos r j
      rw [hs, Nat.mul_succ] at he
      change t + 1 = origin r j + 2 ^ (r.val + 1) at he
      exact ⟨j, (Nat.le_add_right _ _).trans he.ge, he.le⟩
    · have he := block_pos r j i
      rw [hs] at he
      change t + 1 = origin r j + (i.val + 1) at he
      have hw := width r
      exact ⟨j, by omega, by omega⟩

variable {α : Type*} [Fintype α] [DecidableEq α] {Q : ℕ → α → α → ℝ} {x₀ : α}

/-- A cell reads exactly the relevant tag and block, in the sense that
agreement on those coordinates suffices for path agreement there. -/
theorem decoded_cell_congr {σ τ : SeedVec Q x₀ b} (j : Fin (cells r))
    (ht : tag (positions r) σ = tag (positions r) τ)
    (hg : groups (positions r) σ j = groups (positions r) τ j)
    (i : ℕ) (hi : i ≤ 2 ^ (r.val + 1)) :
    decodePath Q x₀ b σ (origin r j + i) = decodePath Q x₀ b τ (origin r j + i) := by
  have he := origin_le r j
  have hl := decode_grid r ht (origin_dvd r j) (Nat.le_trans (Nat.le_add_right _ _) he)
  have hr := decode_grid r ht (dvd_add (origin_dvd r j) (dvd_refl _)) he
  have hc := fill_congr (dec Q x₀ b) (r.val + 1) (origin r j)
    (decodePath Q x₀ b τ (origin r j)) (decodePath Q x₀ b τ (origin r j + 2 ^ (r.val + 1)))
    (seedVal_cell r j hg)
  exact (decoded_window r σ j i hi).symm.trans (by rw [hl, hr, hc]; exact decoded_window r τ j i hi)

theorem assembled_cell (σ : SeedVec Q x₀ b)
    (x : ∀ j, Block (positions r) (SAlph Q x₀ b) j) (j : Fin (cells r))
    (i : ℕ) (hi : i ≤ 2 ^ (r.val + 1)) :
    decodePath Q x₀ b (assemble (positions r) (tag (positions r) σ) x) (origin r j + i) =
    decodePath Q x₀ b (replaceBlock (positions r) σ j (x j)) (origin r j + i) := by
  refine decoded_cell_congr r j ?_ ?_ i hi
  · rw [assemble_tag, replaceBlock_tag]
  · rw [assemble_groups, replaceBlock_group]

/-- The fresh block reproduces p on both endpoints and every interior time. -/
def CellHit (σ : SeedVec Q x₀ b) (p : ℕ → α) (j : Fin (cells r))
    (z : Block (positions r) (SAlph Q x₀ b) j) : Prop :=
  ∀ i ≤ 2 ^ (r.val + 1), decodePath Q x₀ b (replaceBlock (positions r) σ j z)
    (origin r j + i) = p (origin r j + i)

def cellTest (σ : SeedVec Q x₀ b) (p : ℕ → α) (j : Fin (cells r))
    (z : Block (positions r) (SAlph Q x₀ b) j) : ℝ :=
  if ∀ i ≤ 2 ^ (r.val + 1), decodePath Q x₀ b (replaceBlock (positions r) σ j z)
    (origin r j + i) = p (origin r j + i) then 1 else 0

theorem cellTest_nonneg (σ : SeedVec Q x₀ b) (p : ℕ → α) (j : Fin (cells r))
    (z : Block (positions r) (SAlph Q x₀ b) j) : 0 ≤ cellTest r σ p j z := by
  unfold cellTest
  split_ifs <;> norm_num

theorem stitch_iff (σ : SeedVec Q x₀ b)
    (x : ∀ j, Block (positions r) (SAlph Q x₀ b) j) (p : ℕ → α) :
    (∀ t ≤ 2 ^ b, decodePath Q x₀ b (assemble (positions r) (tag (positions r) σ) x) t = p t)
      ↔ ∀ j, CellHit r σ p j (x j) := by
  constructor
  · intro h j i hi
    rw [← assembled_cell r σ x j i hi]
    exact h _ (Nat.le_trans (Nat.add_le_add_left hi _) (origin_le r j))
  · intro h t ht
    obtain ⟨j, hlo, hhi⟩ := time_cover r t ht
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlo
    have hi : i ≤ 2 ^ (r.val + 1) := by omega
    exact (assembled_cell r σ x j i hi).trans (h j i hi)

/-- Factorization under any product of block weights, including the original
and separately screened laws. There is no need for strict positivity. -/
theorem stitched_product (σ : SeedVec Q x₀ b) (p : ℕ → α)
    (ν : ∀ j, Block (positions r) (SAlph Q x₀ b) j → ℝ) :
    pexp ν (fun x => if ∀ t ≤ 2 ^ b,
        decodePath Q x₀ b (assemble (positions r) (tag (positions r) σ) x) t = p t
      then 1 else 0) = ∏ j, ∑ z, ν j z * cellTest r σ p j z := by
  unfold pexp
  rw [Fintype.prod_sum (fun j z => ν j z * cellTest r σ p j z)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  unfold pmass
  apply congrArg (fun v : ℝ => (∏ j, ν j (x j)) * v)
  change (if ∀ t ≤ 2 ^ b,
      decodePath Q x₀ b (assemble (positions r) (tag (positions r) σ) x) t = p t
    then (1 : ℝ) else 0) = ∏ j, cellTest r σ p j (x j)
  by_cases he : ∀ t ≤ 2 ^ b,
      decodePath Q x₀ b (assemble (positions r) (tag (positions r) σ) x) t = p t
  · rw [if_pos he]
    symm
    refine prod_eq_one fun j _ => ?_
    unfold cellTest
    exact if_pos ((stitch_iff r σ x p).mp he j)
  · rw [if_neg he]
    obtain ⟨j, hj⟩ := not_forall.mp (mt (stitch_iff r σ x p).mpr he)
    symm
    refine prod_eq_zero (mem_univ j) ?_
    unfold cellTest
    exact if_neg hj

/-- A projected cell on the stitched grid has precisely its own marginal. -/
theorem stitched_marginal (σ : SeedVec Q x₀ b) (p : ℕ → α)
    (ν : ∀ j, Block (positions r) (SAlph Q x₀ b) j → ℝ)
    (hν : ∀ j, ∑ z, ν j z = 1) (j : Fin (cells r)) :
    pexp ν (fun x => if ∀ i ≤ 2 ^ (r.val + 1),
        decodePath Q x₀ b (assemble (positions r) (tag (positions r) σ) x) (origin r j + i)
          = p (origin r j + i) then 1 else 0) =
      ∑ z, ν j z * cellTest r σ p j z := by
  rw [← pexp_coord hν j (cellTest r σ p j)]
  apply congrArg (pexp ν)
  funext x
  unfold cellTest
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · exact fun h i hi => (assembled_cell r σ x j i hi).symm.trans (h i hi)
  · exact fun h i hi => (assembled_cell r σ x j i hi).trans (h i hi)

end Stitch

section Screen

variable {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)] {μ : ∀ j, Ω j → ℝ}
  (good : ∀ j, Ω j → Prop) [∀ j, DecidablePred (good j)]

/-- The gain from discarding failed atoms. No conditioning by joint success. -/
theorem screen_test_le (hμ : ∀ j z, 0 ≤ μ j z) (j : Fin m)
    (F : Ω j → ℝ) (hF : ∀ z, 0 ≤ F z) :
    screenMass μ good j * (∑ z, screenLaw μ good j z * F z) ≤ ∑ z, μ j z * F z := by
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc, ← screen_point good hμ j z]
  apply mul_le_mul_of_nonneg_right _ (hF z)
  split_ifs
  · exact le_rfl
  · exact hμ j z

theorem screen_kernel_dom (hμ : ∀ j z, 0 ≤ μ j z) (j : Fin m)
    (F : Ω j → ℝ) (hF : ∀ z, 0 ≤ F z) {ξ K : ℝ} (hξ : 0 ≤ ξ)
    (hK : ξ ≤ K) (hpass : ξ ≤ screenMass μ good j) :
    ξ^2 * (∑ z, screenLaw μ good j z * F z) ≤ K * ∑ z, μ j z * F z := by
  have hk := hξ.trans hK
  have htest : 0 ≤ ∑ z, screenLaw μ good j z * F z :=
    sum_nonneg fun z _ => mul_nonneg (screenLaw_nonneg good hμ j z) (hF z)
  rw [sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hK hpass hξ hk) htest).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (screen_test_le good hμ j F hF) hk

end Screen

section Nominal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d) (t : ℕ)
  (r : Fin (PortNumbering.padExp t))

abbrev NomBlocks := Block (positions r) (NomAlph P s t)

abbrev rawBlocks := blockLaw (positions r) (P.nomSeedLaw (rootDart s) t)

def cellKernel (σ : P.NomSeeds (rootDart s) t) (j : Fin (cells r)) : ℝ :=
  let a := origin r j
  let w := 2 ^ (r.val + 1)
  let u := P.nomDecode (rootDart s) t σ
  kprod (P.padQ t) a w (u a) (u (a+w))

variable (good : ∀ j, NomBlocks P s t r j → Prop) [∀ j, DecidablePred (good j)]

/-- Only two masses are charged: the endpoint kernel and this cell's pass
probability. The unary predicate can distinguish seeds decoding to the same path. -/
theorem nominal_screened_cell (hd : 1 ≤ d) (σ : P.NomSeeds (rootDart s) t)
    (j : Fin (cells r)) (p : ℕ → NState V d) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hK : ξ ≤ cellKernel P s t r σ j)
    (hpass : ξ ≤ screenMass (rawBlocks P s t r) good j) :
    ξ^2 * (∑ z, screenLaw (rawBlocks P s t r) good j z * cellTest r σ p j z) ≤
      pathW (P.padQ t) (origin r j) (2 ^ (r.val + 1)) p := by
  have hμ : ∀ i z, 0 ≤ rawBlocks P s t r i z :=
    blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
      (fun i z => (seedLaw_pos _ _ i z).le)
  have hraw := nominal_block_law P hd s t r j σ p
  refine (screen_kernel_dom good hμ j (cellTest r σ p j) (cellTest_nonneg r σ p j)
    hξ hK hpass).trans ?_
  refine (le_of_eq hraw.2).trans ?_
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]
    exact pathW_nonneg (P.padQ_nonneg t) _ _ _

/-- Same single-cell bound when *all* interiors are sampled independently
from the screened product at the fixed coarse tag. No price for other cells. -/
theorem nominal_screened_grid (hd : 1 ≤ d) (σ : P.NomSeeds (rootDart s) t)
    (j : Fin (cells r)) (p : ℕ → NState V d) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hK : ξ ≤ cellKernel P s t r σ j)
    (hpass : ξ ≤ screenMass (rawBlocks P s t r) good j) :
    ξ^2 * pexp (screenLaw (rawBlocks P s t r) good)
      (fun x => if ∀ i ≤ 2 ^ (r.val + 1), P.nomDecode (rootDart s) t
        (assemble (positions r) (tag (positions r) σ) x) (origin r j + i) = p (origin r j + i)
        then 1 else 0) ≤ pathW (P.padQ t) (origin r j) (2 ^ (r.val + 1)) p := by
  have hμ : ∀ i, ∑ z, rawBlocks P s t r i z = 1 :=
    sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t)
      (fun i => sum_seedLaw _ _ i)
  have h := stitched_marginal r σ p (screenLaw (rawBlocks P s t r) good)
    (screenLaw_sum good hμ) j
  exact (mul_le_mul_of_nonneg_left h.le (sq_nonneg ξ)).trans
    (nominal_screened_cell P s t r good hd σ j p hξ hK hpass)

end Nominal

section Cemetery

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d) (t : ℕ)

theorem cemetery_later (hd : 1 ≤ d) (σ : P.NomSeeds (rootDart s) t)
    {i v : ℕ} (hn : P.nomDecode (rootDart s) t σ i = none)
    (hiv : i ≤ v) (hv : v ≤ 2 ^ PortNumbering.padExp t) :
    P.nomDecode (rootDart s) t σ v = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hiv
  induction k with
  | zero => exact hn
  | succ k ih =>
    exact cemetery_step P hd (rootDart s) t σ (i := i + k) (by omega) (ih (Nat.le_add_right _ _) (by omega))

variable (r : Fin (PortNumbering.padExp t))

/-- The terminal dart at the actual time t is fixed by the coarse tag, even
when t is strictly earlier than the last grid point. -/
theorem tag_terminal (hd : 1 ≤ d) {σ τ : P.NomSeeds (rootDart s) t}
    (ht : tag (positions r) σ = tag (positions r) τ) :
    P.nomDecode (rootDart s) t σ t = P.nomDecode (rootDart s) t τ t := by
  have hle := PortNumbering.le_two_pow_padExp t
  have hs := P.nomDecode_stay hd (rootDart s) t σ _ (Nat.add_sub_of_le hle).le
  have hu := P.nomDecode_stay hd (rootDart s) t τ _ (Nat.add_sub_of_le hle).le
  rw [Nat.add_sub_of_le hle] at hs hu
  exact hs.symm.trans ((decode_grid r ht (pow_dvd_pow _ r.isLt) le_rfl).trans hu)

/-- A nominal cemetery hit anywhere in one completion forces zero outputs
for every completion of that tag, without screening the product space.
A failure only in the chronological replay is a different event. -/
theorem cemetery_tag_zero (hd : 1 ≤ d) {σ τ : P.NomSeeds (rootDart s) t}
    (ht : tag (positions r) σ = tag (positions r) τ)
    {i : ℕ} (hi : i ≤ 2 ^ PortNumbering.padExp t)
    (hn : P.nomDecode (rootDart s) t σ i = none) :
    let p := P.nomDecode (rootDart s) t τ
    P.histOf s p t = none ∧ P.curAngle G (lamC d) s t p = 0 ∧
    ∀ Gf : (Fin d → ℂ) → ℂ, P.readoutVal G (lamC d) s t Gf p = 0 := by
  intro p
  have hle := PortNumbering.le_two_pow_padExp t
  have hs := P.nomDecode_stay hd (rootDart s) t σ _ (Nat.add_sub_of_le hle).le
  rw [Nat.add_sub_of_le hle] at hs
  have hnone : p t = none :=
    (tag_terminal P s t r hd ht).symm.trans (hs.symm.trans (cemetery_later P s t hd σ hn hi le_rfl))
  have hh : P.histOf s p t = none := by
    cases h : P.histOf s p t with
    | none => rfl
    | some st =>
      have hm : p t = some (st.x, st.inc) := P.histOf_Xs_dart s hd t τ h
      rw [hnone] at hm
      cases hm
  refine ⟨hh, ?_, ?_⟩
  · unfold PortNumbering.curAngle
    rw [hh]
    rfl
  · intro Gf
    unfold PortNumbering.readoutVal
    rw [hh]
    rfl

end Cemetery

end CriticalCounting.ForecastLayers.Dyadic
