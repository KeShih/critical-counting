import CriticalCounting.Walks.Ising.Final

/-!
# Walks/Ising/FinalSizes: parameter bounds and the sizes of one run (record for the cost layer)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.2, last
paragraphs (TeX lines ~183–188):

> The least such `M` is polynomial and the least `J` logarithmic in `(n+2)/ε`. ...
> There are `O_Δ((M+1)²)` candidates per compression, each with at most `N` signed darts.
> Compression resets the weights to `1/M`. The only other mixture weights use a bounded number of
> the input fractions and turn probabilities. The Gram calculations use at most `N` raw steps.

This file records, for the cost layer, explicit bounds on the parameters of `isingAlg` and the sizes
of all lists and mixtures in one run.  Nothing here is needed for correctness.

## Parameters (`d = Δ − 1`, all closed forms of `FinalDefs.lean`)

* `errDen = 16 d² · (n Δ) · (2 (n d + m))² · (m + 1)` (`errDen_eq`);
* `kPar = ⌈errDen / ε⌉ < errDen / ε + 1` (`kPar_lt`);
* `Mpar = 4 d² · 2 (n d + m) · kPar^Δ ≤ 4 d² · 2 (n d + m) · (errDen/ε + 1)^Δ` (`Mpar_le`):
  polynomial in `n, m, 1/ε` for fixed `Δ`;
* `Jpar = d (1 + Δ (⌊log₂ kPar⌋ + 1))` with `2^{⌊log₂ kPar⌋} ≤ kPar` (`Jpar_eq`, `pow_log_kPar_le`):
  logarithmic in `n, m, 1/ε` for fixed `Δ`.

## Sizes of one run (insertion `k`, network `rawNet G ok k`, `N = n Δ` ports, `D = 2 (n d + m)`)

* the dart list has `D` entries (`length_dartList`); the stored table has `D` mixtures per level
  (`length_tblStored`), levels `1, …, N`;
* every arrival has at most `d` departures of positive weight (`rawNet_departures_le`);
* every `U`-mixture has at most `M` lists (`Table.length_tblU_le_M`), every `F`-mixture at most
  `d M + 2` (`run_length_tblF_le`), every herd candidate set at most `(d M + 2)(M + 1)` lists
  (`run_length_candidates_le`), and every list at most `N` signed darts
  (`Table.length_le_card_tblF`, `Table.length_le_card_tblU`, `Table.length_le_card_splice`);
* `m` insertions are run.

## Deviations

* The paper's `O_Δ((M+1)²)` candidates per compression is made explicit as `(d M + 2)(M + 1)`.
* The departure bound used is `d` (every positive turn weight is at least `1/d` and rows sum to at
  most one), not the sharper `2` of the subcubic expanded graph; it suffices for `O_Δ` bounds.
* `M` and `J` are the closed forms of `FinalDefs.lean`, not the least admissible values.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

namespace Final

open Lists Table

variable {n m Δ : ℕ}

/-! ### The parameters -/

theorem errDen_eq (n m Δ : ℕ) :
    errDen n m Δ = 16 * (Δ - 1) ^ 2 * (n * Δ) * (2 * (n * (Δ - 1) + m)) ^ 2 * (m + 1) := rfl

theorem kPar_lt {ε : ℚ} (hε : 0 < ε) : (kPar n m Δ ε : ℚ) < (errDen n m Δ : ℚ) / ε + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- `M` is polynomial in `n, m, 1/ε` for fixed `Δ`. -/
theorem Mpar_le {ε : ℚ} (hε : 0 < ε) :
    (Mpar n m Δ ε : ℚ) ≤
      4 * ((Δ - 1 : ℕ) : ℚ) ^ 2 * (dartCount n m Δ : ℚ) * ((errDen n m Δ : ℚ) / ε + 1) ^ Δ := by
  unfold Mpar
  push_cast
  gcongr
  exact (kPar_lt hε).le

theorem Jpar_eq (n m Δ : ℕ) (ε : ℚ) :
    Jpar n m Δ ε = (Δ - 1) * (1 + Δ * (Nat.log 2 (kPar n m Δ ε) + 1)) := rfl

/-- `⌊log₂ kPar⌋` is the bit length of `kPar` minus one: `J` is logarithmic. -/
theorem pow_log_kPar_le {ε : ℚ} (hK : kPar n m Δ ε ≠ 0) :
    2 ^ Nat.log 2 (kPar n m Δ ε) ≤ kPar n m Δ ε :=
  Nat.pow_log_le_self 2 hK

/-! ### The dart list and the stored table -/

theorem length_internalList (n Δ : ℕ) : (internalList n Δ).length = n * (Δ - 1) := by
  simp [internalList, List.length_flatMap, List.length_finRange, List.sum_replicate]

theorem length_dartList (n m Δ : ℕ) : (dartList n m Δ).length = dartCount n m Δ := by
  simp only [dartList, List.length_flatMap, List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate, edgeList, List.length_append, List.length_map,
    List.length_map, length_internalList, List.length_finRange, smul_eq_mul, dartCount]
  ring

/-- The stored table has one mixture per listed dart at every level. -/
theorem length_tblStored {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]
    (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ) :
    (tblStored N x b₀ M J ds h).length = ds.length := by
  rw [tblStored]
  split_ifs <;> simp

/-! ### Departures in the port network -/

variable (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ)
  (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))

include hΔ ht

/-- **Every arrival has at most `d = Δ − 1` departures of positive weight** (each has weight at
least `1/d` and the row sums are at most one). -/
theorem rawNet_departures_le (k : Fin m) (a : XDart (Fin n) (Fin m) Δ) :
    (univ.filter fun b => (rawNet G ok k).Q a b ≠ 0).card ≤ Δ - 1 := by
  have hv : ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).Valid (Δ - 1) :=
    (Z_eq_prod_rawNet G ok hΔ ht).2.2 k
  have hmap := insNetQ_map G (G.slotPf ok) (G.slotPs ok) k
  set s := univ.filter fun b => (rawNet G ok k).Q a b ≠ 0
  have hlow : ∀ b ∈ s, 1 / dR Δ ≤ ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).Q a b := by
    intro b hb
    have hb' : ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).Q a b ≠ 0 := by
      rw [TurnNet.map_Q]
      exact_mod_cast (mem_filter.1 hb).2
    change ((insNetQ G (G.slotPf ok) (G.slotPs ok) k).map (fun q : ℚ => (q : ℝ))).Q a b ≠ 0
      at hb'
    change 1 / dR Δ ≤ ((insNetQ G (G.slotPf ok) (G.slotPs ok) k).map (fun q : ℚ => (q : ℝ))).Q a b
    rw [hmap] at hb' ⊢
    rw [portNet_Q] at hb' ⊢
    have hs : Step (prefixGraph G.toReal (k + 1)) (frontPf G.toReal.fst (G.slotPf ok) k)
        (frontPs G.toReal.fst G.toReal.snd (G.slotPf ok) (G.slotPs ok) k) univ a b := by
      by_contra hns
      exact hb' (by rw [proposal, if_neg hns])
    exact inv_le_proposal _ _ _ (by omega) univ a b hs
  have hsum : (s.card : ℝ) * (1 / dR Δ) ≤ 1 := by
    have h1 := s.card_nsmul_le_sum _ _ hlow
    rw [nsmul_eq_mul] at h1
    refine h1.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun b _ _ => hv.Q_nonneg a b).trans (hv.row_le a))
  have hd : (0 : ℝ) < dR Δ := by
    unfold dR; exact_mod_cast (show 0 < Δ - 1 by omega)
  rw [mul_one_div, div_le_one hd] at hsum
  unfold dR at hsum
  exact_mod_cast hsum

/-! ### Sizes of one run -/

/-- Every `F`-mixture of the run has at most `d M + 2` lists. -/
theorem run_length_tblF_le (k : Fin m) {M : ℕ} (hM : 1 ≤ M) (J h : ℕ)
    (a : XDart (Fin n) (Fin m) Δ) :
    (tblF (rawNet G ok k) (insPort G (by omega) k) (insDep G (by omega) k) M J (dartList n m Δ) h
      a).length ≤ (Δ - 1) * M + 2 := by
  have := length_tblF_le_of_deg (rawNet G ok k) (insPort G (by omega) k) (insDep G (by omega) k)
    M J (fun b => mem_dartList b) (rawNet_departures_le G ok hΔ ht k) h a
  rwa [max_eq_left hM] at this

/-- Every herd candidate set of the run has at most `(d M + 2)(M + 1)` lists. -/
theorem run_length_candidates_le (k : Fin m) {M : ℕ} (hM : 1 ≤ M) (J h : ℕ)
    (a b : XDart (Fin n) (Fin m) Δ) (j : ℕ) :
    (splice (rawNet G ok k) a b
        (tblF (rawNet G ok k) (insPort G (by omega) k) (insDep G (by omega) k) M J
          (dartList n m Δ) (h + 1) b)
        (iterU (rawNet G ok k) (dartList n m Δ) (insPort G (by omega) k) (insDep G (by omega) k)
          h M a b
          (tblF (rawNet G ok k) (insPort G (by omega) k) (insDep G (by omega) k) M J
            (dartList n m Δ) (h + 1) b) j)).length ≤ ((Δ - 1) * M + 2) * (M + 1) := by
  have := length_candidates_le_of_deg (rawNet G ok k) (insPort G (by omega) k)
    (insDep G (by omega) k) M J (fun b => mem_dartList b) (rawNet_departures_le G ok hΔ ht k)
    h a b j
  rwa [max_eq_left hM] at this

end Final

end CriticalCounting.Walks.Ising
