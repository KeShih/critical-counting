import CriticalCounting.Walks.Cost.IsingBaseGram
import CriticalCounting.Walks.Cost.IsingBaseHerd
import CriticalCounting.Walks.Ising.Table

/-!
# Walks/Cost/IsingBaseCompress: cost of one compression (Gram table + greedy)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1
("Compression") and §2, last paragraph:

> … Thus the Gram matrix in Lemma 1.1 is computable.
> There are `O_Δ((M+1)²)` candidates per compression, each with at most `N` signed darts.
> Compression resets the weights to `1/M`.

## The mirror

`compressM o ds x b₀ h M m` (mirror of `Table.compress N ds x b₀ h M m`):
1. the Gram table of the lists of `m` (`gramTableM`, `|m|²` calls of `gramDPM`);
2. the weight list (`|m|` structural steps);
3. the greedy `herdM` on the stored tables;
4. `1/M` (one division) and the chosen lists (read at cost `index + 1`).

**`compressM_val`**: `(compressM o ds x b₀ h M m).val = Table.compress N ds x b₀ h M m` (the pure
`compress` tabulates the Gram matrix as an `Array` (`gramTab`, read by `gramAt`); the mirror stores
it as a list of rows; the values agree by `Table.gramAt_gramTab` and `gramTable_entry`).

**`compressM_time_le`**: if every weight of `m` has the witness `(Dw, Bw)` and every list has at
most `ℓ` items (`NetBits N D0`, oracle cost `c`, `n = |ds|`), then
`time ≤ compressCost |m| M n c D0 h ℓ Dw Bw` where
`compressCost s M n c D0 h ℓ Dw Bw = (s+1)² (gramCost n c D0 h ℓ ℓ + 1) + (2s+1)
  + herdCost s M (herdZ s M Dw Bw (D0^h) (ℓ(ℓ(2 D0^h)))) + (size M + 4)² + M (s+1) + 1`.

`wit_compress`: every weight of the output is `1/M` (witness `(M, 1)`).

## Deviations

* `(M : ℚ)⁻¹` is computed as `1 / M` (one charged division; equal value).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table

variable {V D : Type} [DecidableEq V] [DecidableEq D]

/-- **One compression**: Gram table, weights, greedy, and the chosen lists with mass `1/M`. -/
def compressM (o : NetOps V D) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) (m : Mix D) :
    TimeM (Mix D) := do
  let K ← gramTableM o ds x b₀ h m
  let wt ← mapL (fun p : ℚ × SList D => charge p.1 1) m
  let idx ← herdM m.length M wt K
  let invM ← divQ 1 (M : ℚ)
  mapL (fun i : Fin m.length => charge (invM, (m.getD i (0, [])).2) (i + 1)) idx

theorem wOf_map_fst (m : Mix D) (i : Fin m.length) : wOf (m.map Prod.fst) i = m[i].1 := by
  simp [wOf, List.getD_eq_getElem?_getD]

theorem getD_mix (m : Mix D) (i : Fin m.length) : (m.getD i (0, [])).2 = m[i].2 := by
  simp [List.getD_eq_getElem?_getD]

/-- **Value of the compression mirror.** -/
theorem compressM_val [Fintype D] {o : NetOps V D} {N : TurnNet V D ℚ} (hN : o.Computes N)
    {ds : List D} (hnd : ds.Nodup) (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) (h M : ℕ) (m : Mix D) :
    (compressM o ds x b₀ h M m).val = compress N ds x b₀ h M m := by
  have hwt : (mapL (fun p : ℚ × SList D => charge p.1 1) m).val = m.map Prod.fst := by
    simp [mapL_val]
  have hK := gramTableM_val hN hnd hds x b₀ h m
  have hw : wOf (s := m.length) (m.map fun p => p.1) = fun i => m[i].1 := funext (wOf_map_fst m)
  have hKf : KOf (s := m.length) (gramTableM o ds x b₀ h m).val =
      fun i j => gramDP N ds x b₀ h m[i].2 m[j].2 := by
    funext i j
    rw [hK, KOf]
    exact gramTable_entry m (fun p q => gramDP N ds x b₀ h p.2 q.2) i j
  simp only [compressM, val_bind, divQ_val, mapL_val, val_charge, herdM_val]
  rw [hw, hKf, compress, one_div]
  simp only [gramAt_gramTab]
  refine List.map_congr_left fun i _ => ?_
  rw [getD_mix]

/-- The time budget of one compression. -/
def compressCost (s M n c D0 h ℓ Dw Bw : ℕ) : ℕ :=
  (s + 1) ^ 2 * (gramCost n c D0 h ℓ ℓ + 1) + (2 * s + 1) +
    herdCost s M (herdZ s M Dw Bw (D0 ^ h) (ℓ * (ℓ * (2 * D0 ^ h)))) +
    (Nat.size M + 4) ^ 2 + M * (s + 1) + 1

/-- **Time of one compression.** -/
theorem compressM_time_le [Fintype D] {o : NetOps V D} {N : TurnNet V D ℚ} {c D0 : ℕ}
    (hN : o.Computes N) (hc : o.TimeLe c) (hB : NetBits N D0) {ds : List D} (hnd : ds.Nodup)
    (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D) (h M : ℕ) (m : Mix D) {ℓ Dw Bw : ℕ}
    (hℓ : ∀ p ∈ m, p.2.length ≤ ℓ) (hw : ∀ p ∈ m, Wit p.1 Dw Bw) :
    (compressM o ds x b₀ h M m).time ≤ compressCost m.length M ds.length c D0 h ℓ Dw Bw := by
  have tK := gramTableM_time_le hN hc hB hnd hds x b₀ h m hℓ
  have hwt : (mapL (fun p : ℚ × SList D => charge p.1 1) m).val = m.map Prod.fst := by
    simp [mapL_val]
  have twt : (mapL (fun p : ℚ × SList D => charge p.1 1) m).time ≤ m.length + 1 + m.length := by
    rw [mapL_time]
    have := sum_map_le_mul m (fun p => (charge p.1 1 : TimeM ℚ).time) 1 fun p _ => le_rfl
    omega
  -- witnesses of the herd inputs
  have hwW : ∀ i : Fin m.length, Wit (wOf (m.map Prod.fst) i) Dw Bw := fun i => by
    rw [wOf_map_fst]; exact hw _ (List.getElem_mem _)
  have hKW : ∀ i j : Fin m.length, Wit (KOf (gramTableM o ds x b₀ h m).val i j) (D0 ^ h)
      (ℓ * (ℓ * (2 * D0 ^ h))) := fun i j => by
    rw [gramTableM_val hN hnd hds, KOf,
      gramTable_entry m (fun p q => gramDP N ds x b₀ h p.2 q.2) i j]
    exact wit_gramTable_entry hB hds x b₀ h _ _ (hℓ _ (List.getElem_mem _))
      (hℓ _ (List.getElem_mem _))
  have tH := herdM_time_le (M := M) hwW hKW
  have tdiv : (divQ 1 (M : ℚ)).time ≤ (Nat.size M + 4) ^ 2 := by
    rw [divQ_time, sizeQ_one, sizeQ_natCast]
    exact Nat.pow_le_pow_left (by omega) 2
  have tmap : ∀ invM : ℚ, (mapL (fun i : Fin m.length => charge (invM, (m.getD i (0, [])).2)
      (i + 1)) (herdM m.length M (m.map Prod.fst) (gramTableM o ds x b₀ h m).val).val).time ≤
      M * (m.length + 1) + 1 := by
    intro invM
    rw [mapL_time]
    have hl : (herdM m.length M (m.map Prod.fst) (gramTableM o ds x b₀ h m).val).val.length ≤ M := by
      rw [herdM_val]; exact herd_length_le M _ _
    have := sum_map_le_mul (herdM m.length M (m.map Prod.fst) (gramTableM o ds x b₀ h m).val).val
      (fun i => (charge (invM, (m.getD i (0, [])).2) ((i : ℕ) + 1) : TimeM (ℚ × SList D)).time)
      m.length fun i _ => by simp only [time_charge]; exact i.isLt
    have h2 := Nat.mul_le_mul_right m.length hl
    have e : M * (m.length + 1) = M * m.length + M := by ring
    omega
  simp only [compressM, time_bind]
  rw [hwt]
  have := tmap (1 / (M : ℚ))
  simp only [divQ_val] at this ⊢
  unfold compressCost
  omega

/-- **Weights after compression**: all equal to `1/M`. -/
theorem wit_compress [Fintype D] (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) (hM : 0 < M)
    (m : Mix D) : ∀ p ∈ compress N ds x b₀ h M m, Wit p.1 M 1 := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  exact Wit.inv_nat hM

end CriticalCounting.Walks.Cost
