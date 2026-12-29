import CritFPTAS.SCHeatDefs
import CritFPTAS.SCClockHC

/-!
# SC-HEAT node `block_inv` — proof (node file, round 1)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11 plan, §12 log). This
file proves the frozen statement `CritFPTAS.SCHeat.block_inv` of `SCHeatNodes.lean` (restated
verbatim below as `CritFPTAS.SCHeat.N.block_inv`, and under the workflow name
`CritFPTAS.SCHeat.block_inv_proof`). Its `may_assume` list is empty, so there are no hypotheses
beyond the frozen ones. It does **not** import `SCHeatNodes`. Sorry-free.

## Proof (explicit construction; no compactness)

Write `δ_I(J) = 1{J = I}` and `wt(I) = ∏_{v∈I} λ_v`.

* **Elementary signed pair** (`block_inv_step`). For an independent `I`, `v ∈ I` and *every* finset
  `J`: `δ_I(J) − λ_v δ_{I∖v}(J) = (1+λ_v)·1{J∖v = I∖v}·D_v(J)`. Only `J = I` and `J = I∖v` have
  `J∖v = I∖v`; there `D_v(J) = 1/(1+λ_v)`, resp. `−λ_v/(1+λ_v)`, because no site of `I` is adjacent
  to `v` (heat.md §3: "Each elementary signed pair is represented after dividing by the probability
  of the occupied configuration times its vacancy probability on that flip").
* **Deletion path** (`block_inv_delta`, induction on `|I|`). Deleting one site at a time,
  `δ_I − wt(I)δ_∅ = (δ_I − λ_vδ_{I∖v}) + λ_v(δ_{I∖v} − wt(I∖v)δ_∅)`, so
  `δ_I − wt(I)δ_∅ = Σ_{z∈S} e_I(z, J∖z)·D_z(J)` with `|e_I| ≤ (2+2Λ)^{|I|}` when `0 ≤ λ ≤ Λ` on `S`
  (`|e_I| ≤ (1+Λ) + Λ(2+2Λ)^{|I|−1}`).
* **Centring** (`block_inv`). `W = Σ_I W(I)δ_I = Σ_I W(I)(δ_I − wt(I)δ_∅)`, since
  `Σ_I wt(I)W(I) = 0` (`hcE S lam W = 0` and `hcZ > 0`). Hence `c_z(K) = Σ_I W(I)e_I(z,K)` and
  `|c_z(K)| ≤ (2+2λ_c)^N Σ_I|W(I)|`, where `N = Σ_{k≤L}(d+1)^k ≥ |S| ≥ |I|` (`block_inv_card_le`:
  `S` consists of words of length `≤ L` over an alphabet of size `≤ d+1`).

The constant `C = (2+2λ_c)^N` depends only on `d` and `L`; `λ₋ > 0` is used only for `λ_v ≥ 0` and
`hcZ > 0`.

## Reused

`CritFPTAS.SCAn.Poisson.mem_indepSets_iff`, `CritFPTAS.SCAn.Poisson.hcWt_pos`, the definitions
`SCAn.Poisson.hcD`/`hcWt`/`hcΩ` (through `SCHeat.hD`/`wt`/`Cfg`), `CritFPTAS.lamc_pos`,
`CritFPTAS.SCClock.empty_mem_indepSets` (root module `SCClockHC`); Mathlib/core
`Finset.mul_prod_erase`, `Finset.insert_erase`, `Finset.erase_idem`, `Finset.card_erase_of_mem`,
`Finset.card_biUnion_le`, `Finset.card_image_le`, `Finset.sum_eq_single`, `Fintype.sum_eq_single`,
`Finset.sum_comm`, `Finset.abs_sum_le_sum_abs`, `Finset.sum_pos`, `List.ofFn_get`,
`pow_le_pow_right₀`, `one_le_pow₀`, `Nat.pow_le_pow_left`.
`SCAn.Poisson.hc_poisson_expansion` gives the identity alone (no uniform bound) and is not used.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Generic

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The elementary signed pair** (heat.md §3). For an independent `I`, `v ∈ I` and every finset
`J`: `1{J = I} − λ_v·1{J = I∖v} = (1+λ_v)·1{J∖v = I∖v}·D_v(J)`. -/
lemma block_inv_step (lam : V → ℝ) {I : Finset V} (hI : IsIndep G I) {v : V} (hv : v ∈ I)
    (hl : 0 ≤ lam v) (J : Finset V) :
    (if J = I then (1 : ℝ) else 0) - lam v * (if J = I.erase v then 1 else 0) =
      (if J.erase v = I.erase v then 1 + lam v else 0) * hcD G lam v J := by
  have h1 : (1 + lam v) ≠ 0 := by linarith
  have hvI' : v ∉ I.erase v := notMem_erase v I
  by_cases hJ : J.erase v = I.erase v
  · rw [if_pos hJ]
    by_cases hvJ : v ∈ J
    · -- `J = I`
      have hJI : J = I := by rw [← insert_erase hvJ, hJ, insert_erase hv]
      subst hJI
      have hne : J ≠ J.erase v := fun h => hvI' (by rw [← h]; exact hvJ)
      have hnb : ∀ w ∈ J, ¬ G.Adj v w := fun w hw => hI v hv w hw
      unfold hcD
      rw [if_pos rfl, if_neg hne, if_pos hvJ, if_pos hnb]
      field_simp
      ring
    · -- `J = I ∖ v`
      have hJI : J = I.erase v := by rw [← hJ, erase_eq_of_notMem hvJ]
      subst hJI
      have hne : I.erase v ≠ I := fun h => hvI' (by rw [h]; exact hv)
      have hnb : ∀ w ∈ I.erase v, ¬ G.Adj v w := fun w hw => hI v hv w (mem_of_mem_erase hw)
      unfold hcD
      rw [if_neg hne, if_pos rfl, if_neg hvJ, if_pos hnb]
      field_simp
      ring
  · rw [if_neg hJ]
    have hne1 : J ≠ I := fun h => hJ (h ▸ rfl)
    have hne2 : J ≠ I.erase v := fun h => hJ (by rw [h, erase_idem])
    rw [if_neg hne1, if_neg hne2]
    ring

/-- **The deletion path** (heat.md §3: "constants by connection to the empty set"). For an
independent `I ⊆ S` with `0 ≤ λ ≤ Λ` on `S`:
`1{J = I} − wt(I)·1{J = ∅} = Σ_{z∈S} e(z, J∖z)·D_z(J)` for every finset `J`, with
`|e| ≤ (2+2Λ)^{|I|}`. -/
lemma block_inv_delta (lam : V → ℝ) (S : Finset V) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlam0 : ∀ v ∈ S, 0 ≤ lam v) (hlam1 : ∀ v ∈ S, lam v ≤ Λ) :
    ∀ (n : ℕ) (I : Finset V), I ∈ indepSets G S → I.card = n →
      ∃ e : V → Finset V → ℝ,
        (∀ J : Finset V, (if J = I then (1 : ℝ) else 0) -
            (∏ v ∈ I, lam v) * (if J = ∅ then 1 else 0) =
          ∑ z ∈ S, e z (J.erase z) * hcD G lam z J) ∧
        ∀ (z : V) (K : Finset V), |e z K| ≤ (2 + 2 * Λ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro I _ hc
    rw [card_eq_zero] at hc
    subst hc
    refine ⟨fun _ _ => 0, fun J => ?_, fun z K => by simp⟩
    simp
  | succ n ih =>
    intro I hI hc
    obtain ⟨v, hv⟩ : I.Nonempty := card_pos.mp (by omega)
    obtain ⟨hIS, hII⟩ := (mem_indepSets_iff G).1 hI
    have hvS : v ∈ S := hIS hv
    have hI' : I.erase v ∈ indepSets G S :=
      (mem_indepSets_iff G).2 ⟨(erase_subset _ _).trans hIS, fun a ha b hb =>
        hII a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩
    have hc' : (I.erase v).card = n := by rw [card_erase_of_mem hv, hc]; rfl
    obtain ⟨e', he', hb'⟩ := ih (I.erase v) hI' hc'
    refine ⟨fun z K => (if z = v ∧ K = I.erase v then 1 + lam v else 0) + lam v * e' z K,
      fun J => ?_, fun z K => ?_⟩
    · have hs : ∑ z ∈ S, ((if z = v ∧ J.erase z = I.erase v then 1 + lam v else 0) +
            lam v * e' z (J.erase z)) * hcD G lam z J =
          (if J.erase v = I.erase v then 1 + lam v else 0) * hcD G lam v J +
            lam v * ∑ z ∈ S, e' z (J.erase z) * hcD G lam z J := by
        simp_rw [add_mul, sum_add_distrib, mul_sum, mul_assoc]
        congr 1
        rw [sum_eq_single v (fun z _ hz => by rw [if_neg (fun h => hz h.1), zero_mul])
          (fun h => absurd hvS h)]
        simp only [true_and]
      rw [hs, ← he' J, ← mul_prod_erase I lam hv]
      have hstep := block_inv_step G lam hII hv (hlam0 v hvS) J
      linear_combination hstep
    · have hA : (1 : ℝ) ≤ 2 + 2 * Λ := by linarith
      have hpow : (1 : ℝ) ≤ (2 + 2 * Λ) ^ n := one_le_pow₀ hA
      have hite : |(if z = v ∧ K = I.erase v then 1 + lam v else 0)| ≤ 1 + Λ := by
        split_ifs
        · rw [abs_of_nonneg (by linarith [hlam0 v hvS])]
          linarith [hlam1 v hvS]
        · simp only [abs_zero]; linarith
      have hlv : |lam v * e' z K| ≤ Λ * (2 + 2 * Λ) ^ n := by
        rw [abs_mul, abs_of_nonneg (hlam0 v hvS)]
        exact mul_le_mul (hlam1 v hvS) (hb' z K) (abs_nonneg _) hΛ
      calc |(if z = v ∧ K = I.erase v then 1 + lam v else 0) + lam v * e' z K|
          ≤ |(if z = v ∧ K = I.erase v then 1 + lam v else 0)| + |lam v * e' z K| :=
            abs_add_le _ _
        _ ≤ (1 + Λ) + Λ * (2 + 2 * Λ) ^ n := add_le_add hite hlv
        _ ≤ (2 + 2 * Λ) ^ (n + 1) := by
            rw [pow_succ]
            nlinarith [mul_nonneg hΛ (sub_nonneg.2 hpow)]

end Generic

/-- A set of words of length `≤ L` over an alphabet of size `≤ d+1` has at most
`Σ_{k≤L}(d+1)^k` elements. -/
lemma block_inv_card_le {α : Type*} [Fintype α] [DecidableEq α] {d L : ℕ}
    (hα : Fintype.card α ≤ d + 1) (S : Finset (List α)) (hS : ∀ v ∈ S, v.length ≤ L) :
    S.card ≤ ∑ k ∈ range (L + 1), (d + 1) ^ k := by
  have hsub : S ⊆ (range (L + 1)).biUnion
      (fun k => (univ : Finset (Fin k → α)).image List.ofFn) := by
    intro γ hγ
    rw [mem_biUnion]
    exact ⟨γ.length, mem_range.2 (Nat.lt_succ_of_le (hS γ hγ)),
      mem_image.2 ⟨γ.get, mem_univ _, List.ofFn_get γ⟩⟩
  calc S.card ≤ ((range (L + 1)).biUnion
        (fun k => (univ : Finset (Fin k → α)).image List.ofFn)).card := card_le_card hsub
    _ ≤ ∑ k ∈ range (L + 1), ((univ : Finset (Fin k → α)).image List.ofFn).card :=
        card_biUnion_le
    _ ≤ ∑ k ∈ range (L + 1), (d + 1) ^ k := by
        refine sum_le_sum fun k _ => ?_
        calc ((univ : Finset (Fin k → α)).image List.ofFn).card
            ≤ (univ : Finset (Fin k → α)).card := card_image_le
          _ = Fintype.card α ^ k := by simp
          _ ≤ (d + 1) ^ k := Nat.pow_le_pow_left hα k

/-- **Finite block right inverse** (node `block_inv`). heat.md §3: "On fixing that level, every
such function of the strict interior is a sum of single-site heat-bath differences with
coefficients omitting their own spin. Indeed the orthogonal complement of that span consists of
functions constant across every feasible flip, hence constants by connection to the empty set. A
uniformly bounded right inverse suffices on this finite block. … Each elementary signed pair is
represented after dividing by the probability of the occupied configuration times its vacancy
probability on that flip, bounded below in terms of the fixed block size and the activity
interval." For every block height `L` one constant serves every heat tree of depth `≤ L`. -/
theorem block_inv {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → (∀ v ∈ S, v.length ≤ L) →
        ∀ W : Finset (List α) → ℝ, hcE S lam W = 0 →
          ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, W I.1 = ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            ∀ (z : List α) (J : Finset (List α)), |c z J| ≤ C * ∑ I : Cfg S, |W I.1| := by
  intro L
  have hΛ : 0 ≤ lamc d := (lamc_pos hd).le
  have hA : (1 : ℝ) ≤ 2 + 2 * lamc d := by linarith
  refine ⟨(2 + 2 * lamc d) ^ (∑ k ∈ range (L + 1), (d + 1) ^ k), pow_nonneg (by linarith) _, ?_⟩
  intro α _ _ S lam hS hL W hW
  have hpos : ∀ v ∈ S, 0 < lam v := fun v hv => lt_of_lt_of_le hlo (hS.lam_lo v hv)
  -- centring: `Σ_I wt(I) W(I) = 0`
  have hZ : 0 < hcZ S lam :=
    sum_pos (fun I _ => hcWt_pos (treeG α) hpos I)
      ⟨⟨∅, SCClock.empty_mem_indepSets (G := treeG α) S⟩, mem_univ _⟩
  have hW0 : ∑ I : Cfg S, wt S lam I * W I.1 = 0 := by
    unfold hcE at hW
    rcases div_eq_zero_iff.1 hW with h | h
    · exact h
    · exact absurd h hZ.ne'
  -- the deletion-path coefficients of every configuration
  have hex : ∀ I : Cfg S, ∃ e : List α → Finset (List α) → ℝ,
      (∀ J : Finset (List α), (if J = I.1 then (1 : ℝ) else 0) -
          (∏ v ∈ I.1, lam v) * (if J = ∅ then 1 else 0) =
        ∑ z ∈ S, e z (J.erase z) * hD lam z J) ∧
      ∀ (z : List α) (K : Finset (List α)),
        |e z K| ≤ (2 + 2 * lamc d) ^ (∑ k ∈ range (L + 1), (d + 1) ^ k) := by
    intro I
    obtain ⟨e, he, hb⟩ := block_inv_delta (treeG α) lam S hΛ (fun v hv => (hpos v hv).le)
      hS.lam_hi I.1.card I.1 I.2 rfl
    refine ⟨e, he, fun z K => (hb z K).trans (pow_le_pow_right₀ hA ?_)⟩
    exact (card_le_card ((mem_indepSets_iff (treeG α)).1 I.2).1).trans
      (block_inv_card_le hS.card_le S hL)
  choose e he hb using hex
  refine ⟨fun z K => ∑ I : Cfg S, W I.1 * e I z K, fun J => ?_, fun z K => ?_⟩
  · have hswap : ∑ z ∈ S, (∑ I : Cfg S, W I.1 * e I z (J.1.erase z)) * hD lam z J.1 =
        ∑ I : Cfg S, W I.1 * ∑ z ∈ S, e I z (J.1.erase z) * hD lam z J.1 := by
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun I _ => sum_congr rfl fun z _ => mul_assoc _ _ _
    rw [hswap]
    have hdiag : ∑ I : Cfg S, W I.1 * (if J.1 = I.1 then (1 : ℝ) else 0) = W J.1 := by
      rw [Fintype.sum_eq_single J (fun I hI => by
        rw [if_neg (fun h => hI (Subtype.ext h).symm), mul_zero])]
      simp
    calc W J.1 = ∑ I : Cfg S, W I.1 * (if J.1 = I.1 then (1 : ℝ) else 0) -
          (if J.1 = ∅ then (1 : ℝ) else 0) * ∑ I : Cfg S, wt S lam I * W I.1 := by
          rw [hW0, mul_zero, sub_zero, hdiag]
      _ = ∑ I : Cfg S, W I.1 * ((if J.1 = I.1 then (1 : ℝ) else 0) -
          (∏ v ∈ I.1, lam v) * (if J.1 = ∅ then 1 else 0)) := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun I _ => ?_
          unfold wt hcWt
          ring
      _ = ∑ I : Cfg S, W I.1 * ∑ z ∈ S, e I z (J.1.erase z) * hD lam z J.1 :=
          sum_congr rfl fun I _ => by rw [he I J.1]
  · calc |∑ I : Cfg S, W I.1 * e I z K| ≤ ∑ I : Cfg S, |W I.1 * e I z K| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ I : Cfg S, |W I.1| * (2 + 2 * lamc d) ^ (∑ k ∈ range (L + 1), (d + 1) ^ k) :=
          sum_le_sum fun I _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb I z K) (abs_nonneg _)
      _ = (2 + 2 * lamc d) ^ (∑ k ∈ range (L + 1), (d + 1) ^ k) * ∑ I : Cfg S, |W I.1| := by
          rw [← sum_mul, mul_comm]

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS

/-- **Finite block right inverse** (node `block_inv`; workflow name). Verbatim the frozen
statement of `CritFPTAS.SCHeat.block_inv` (`SCHeatNodes.lean`); proof `N.block_inv`. -/
theorem block_inv_proof {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → (∀ v ∈ S, v.length ≤ L) →
        ∀ W : Finset (List α) → ℝ, hcE S lam W = 0 →
          ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, W I.1 = ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            ∀ (z : List α) (J : Finset (List α)), |c z J| ≤ C * ∑ I : Cfg S, |W I.1| :=
  N.block_inv hd hlo

end CritFPTAS.SCHeat
