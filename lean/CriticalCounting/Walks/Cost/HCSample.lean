import CriticalCounting.Walks.Cost.HCSampleDefs

/-!
# Walks/Cost/HCSample: time and bit-length bounds of the sample construction `ν_t`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1
"Computing the sample" and §3.3 "Arithmetic" (`paper/critical-counting-walks.tex`):

> At step `s` all unconditional weights have denominator dividing `M d^s`, by induction using the
> exact nominal dart masses. … All sizes and reciprocal tolerances through this trial are bounded
> by `exp(poly_Δ(1+log((n+2)/ε)))`. All calculations can use rationals.

## Bit lengths (`L = |V|(d+1)` darts, `0 < d`, `1 ≤ M`, `PortInj P`)

* every weight at depth `s` lies on the grid `(M d^s, 1)` (`den_runRows`, `weight_le_one`);
* an advanced row has at most `ℓ = d M L` items, its mass lies on `(M d^{s+1}, ℓ)`, its
  conditional weights on `(m, 1)` with `m = mass·M d^{s+1} ≤ ℓ M d^{s+1}`;
* the Gram entries at depth `s+1` with suffix length `r` lie on `(J₀ d^r, 2^{s+2} BMk V d r)`
  (`gramC_grid`);
* every rational of the greedy has size at most
  `herdCap ℓ M (ℓ M d^{s+1}) 1 (J₀ d^r) (2^{s+2} BMk V d r)` (`HCHerd.lean`).

## Main results (this file)

* `herdCap_mono`, `tHerd_mono`, `tCompress_mono`: monotonicity of the bounds;
* **`compressRowM_time_le`**: one compression of a row of at most `ℓ` items with weights on the
  grid `(D, 1)` and Gram entries on the grid `(DK, BK)` of cost `≤ cK` each costs at most
  `tCompress ℓ M D DK BK cK`.

The step, run and whole-sample bounds (`stepRowsM_time_le`, `runRowsM_time_le`,
**`sampleM_time_le`**) are in `HCSampleTime.lean`.

## Deviations

* `PortInj P` is assumed (it gives `weight ≤ 1`, `weight_le_one`); the algorithm's port
  numbering satisfies it.  All other bounds are unconditional.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Sample

/-! ## Monotonicity of the bounds -/

theorem herdCap_mono {s s' M Dw Dw' Bw DK DK' BK BK' : ℕ} (hs : s ≤ s') (hDw : Dw ≤ Dw')
    (hDK : DK ≤ DK') (hBK : BK ≤ BK') :
    herdCap s M Dw Bw DK BK ≤ herdCap s' M Dw' Bw DK' BK' := by
  unfold herdCap
  exact gsz_mono (by gcongr) (by gcongr)

theorem tHerd_mono {s s' M S S' : ℕ} (hs : s ≤ s') (hS : S ≤ S') : tHerd s M S ≤ tHerd s' M S' := by
  unfold tHerd tIter
  gcongr

/-- The time bound of one compression. -/
def tCompress (ℓ M D DK BK cK : ℕ) : ℕ :=
  (ℓ + 1) + (ℓ + Nat.size M + 1) + ℓ * (2 * gsz D ℓ + 1) ^ 2 +
    (ℓ * (ℓ + (2 * gsz D ℓ + 1) ^ 2 + 1) + 1) + (ℓ * (ℓ * (2 * ℓ + cK + 1) + 2) + 1) +
    tHerd ℓ M (herdCap ℓ M (ℓ * D) 1 DK BK) + (M * ((gsz D ℓ + Nat.size M + 2) ^ 2 + ℓ + 1) + 1)

theorem tCompress_mono {ℓ M D D' DK DK' BK BK' cK cK' : ℕ} (hD : D ≤ D') (hDK : DK ≤ DK')
    (hBK : BK ≤ BK') (hcK : cK ≤ cK') :
    tCompress ℓ M D DK BK cK ≤ tCompress ℓ M D' DK' BK' cK' := by
  unfold tCompress
  have h1 : gsz D ℓ ≤ gsz D' ℓ := gsz_mono hD le_rfl
  have h2 := tHerd_mono (M := M) (le_refl ℓ)
    (herdCap_mono (M := M) (Bw := 1) (le_refl ℓ) (Nat.mul_le_mul_left ℓ hD) hDK hBK)
  gcongr

/-! ## One compression -/

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}

theorem compressRowM_time_le {s : ℕ} (M : ℕ) (KM : Word d s → Word d s → TimeM ℚ)
    (L : List (Item d s)) {D ℓ DK BK cK : ℕ} (hD : 0 < D) (hℓ : L.length ≤ ℓ) (hDK : 0 < DK)
    (hBK : 1 ≤ BK) (hc : ∀ wc ∈ L, IsNat (wc.2 * D) ∧ wc.2 ≤ 1)
    (hKt : ∀ a b, (KM a b).time ≤ cK) (hKg : ∀ a b, OnGrid DK BK (KM a b).val) :
    (compressRowM M KM L).time ≤ tCompress ℓ M D DK BK cK := by
  -- grid facts for the weights
  have hc0 : ∀ wc ∈ L, 0 ≤ wc.2 := by
    intro wc hwc
    obtain ⟨n, hn⟩ := (hc wc hwc).1
    have hD' : (0 : ℚ) < D := by exact_mod_cast hD
    have : 0 ≤ wc.2 * D := by rw [hn]; exact Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_left this hD'
  have hcg : ∀ wc ∈ L, OnGrid D 1 wc.2 := by
    intro wc hwc
    obtain ⟨n, hn⟩ := (hc wc hwc).1
    refine ⟨n, by rw [hn]; simp, ?_⟩
    rw [abs_of_nonneg (hc0 wc hwc)]
    exact_mod_cast (hc wc hwc).2
  have hmg : OnGrid D L.length (mass L) := by
    have := OnGrid.list_sum (l := L.map Prod.snd) (D := D) (B := 1) (fun x hx => by
      obtain ⟨wc, hwc, rfl⟩ := List.mem_map.mp hx; exact hcg wc hwc)
    simpa [mass] using this
  have hszc : ∀ wc ∈ L, sizeQ wc.2 ≤ gsz D ℓ := fun wc hwc =>
    ((hcg wc hwc).sizeQ_le hD).trans (gsz_mono le_rfl (by
      have := List.length_pos_of_mem hwc; omega))
  have hszm : sizeQ (mass L) ≤ gsz D ℓ := (hmg.sizeQ_le hD).trans (gsz_mono le_rfl hℓ)
  unfold compressRowM
  simp only [time_bind, lengthL, time_charge, val_charge, leN_time, leN_val]
  have hsz1 : sizeN L.length ≤ ℓ := (size_le_self _).trans hℓ
  by_cases hle : L.length ≤ M
  · simp only [hle, decide_true, if_true, time_pure]
    unfold tCompress
    have e3 : sizeN M = Nat.size M := rfl
    omega
  simp only [hle, decide_false, Bool.false_eq_true, if_false, time_bind, hc_massM_val]
  -- the mass
  have hmass : (hc_massM L).time ≤ ℓ * (2 * gsz D ℓ + 1) ^ 2 := by
    have := sumL_time_grid (fun wc : Item d s => (pure wc.2 : TimeM ℚ)) L hD (c := 0)
      (fun _ _ => le_rfl) hcg
    have e : 0 + (2 * gsz D (L.length * 1) + 1) ^ 2 ≤ (2 * gsz D ℓ + 1) ^ 2 := by
      rw [zero_add, mul_one]
      exact Nat.pow_le_pow_left (by have := gsz_mono (D := D) le_rfl hℓ; omega) 2
    exact this.trans (Nat.mul_le_mul hℓ e)
  -- the conditional weights
  have hw : (tabF fun i : Fin L.length => (do
      let x ← readF (fun i : Fin L.length => L[i].2) i
      divQ x (mass L) : TimeM ℚ)).time ≤ ℓ * (ℓ + (2 * gsz D ℓ + 1) ^ 2 + 1) + 1 := by
    refine (tabF_time_le _ (c := ℓ + (2 * gsz D ℓ + 1) ^ 2) (fun i => ?_)).trans
      (by gcongr)
    simp only [time_bind, readF, time_charge, val_charge, divQ]
    have e1 : i.val + 1 ≤ ℓ := by have := i.isLt; omega
    have e2 := opQ_le (hszc L[i] (List.getElem_mem _)) hszm
    omega
  -- the Gram table
  have hK : (tabF fun i : Fin L.length => tabF fun j : Fin L.length => (do
      let a ← readF (fun i : Fin L.length => L[i].1) i
      let b ← readF (fun i : Fin L.length => L[i].1) j
      KM a b : TimeM ℚ)).time ≤ ℓ * (ℓ * (2 * ℓ + cK + 1) + 2) + 1 := by
    refine (tabF_time_le _ (c := ℓ * (2 * ℓ + cK + 1) + 1) (fun i => ?_)).trans (by gcongr)
    refine (tabF_time_le _ (c := 2 * ℓ + cK) (fun j => ?_)).trans (by gcongr)
    simp only [time_bind, readF, time_charge, val_charge]
    have e1 : i.val + 1 ≤ ℓ := by have := i.isLt; omega
    have e2 : j.val + 1 ≤ ℓ := by have := j.isLt; omega
    have e3 := hKt L[i].1 L[j].1
    omega
  -- the greedy
  obtain ⟨m, hm⟩ : IsNat (mass L * D) := by
    unfold mass
    rw [← List.sum_map_mul_right]
    apply IsNat.list_sum
    intro wc hwc
    exact (hc wc hwc).1
  have hmℓ : max m 1 ≤ ℓ * D := by
    have hmle : (m : ℚ) ≤ L.length * D := by
      rw [← hm]
      have h1 : |mass L| ≤ L.length := by obtain ⟨_, _, h⟩ := hmg; exact h
      have h2 : mass L ≤ L.length := (le_abs_self _).trans h1
      exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    have : m ≤ L.length * D := by exact_mod_cast hmle
    have h3 : 1 ≤ L.length * D := Nat.mul_pos (by omega) hD
    have h4 : L.length * D ≤ ℓ * D := Nat.mul_le_mul_right _ hℓ
    omega
  have hwg : ∀ i : Fin L.length, OnGrid (max m 1) 1 (L[i].2 / mass L) := by
    intro i
    by_cases h0 : mass L = 0
    · rw [h0, div_zero]; exact OnGrid.zero.mono (Nat.zero_le _)
    · have hm0 : m ≠ 0 := by
        intro h; apply h0
        have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
        have : mass L * D = 0 := by rw [hm, h]; simp
        exact (mul_eq_zero.mp this).resolve_right hD'
      rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr hm0)]
      obtain ⟨n, hn⟩ := (hc L[i] (List.getElem_mem _)).1
      refine ⟨n, ?_, ?_⟩
      · rw [← hm]
        have : L[i].2 / mass L * (mass L * D) = L[i].2 * D := by field_simp
        rw [this, hn]; simp
      · have hci := hc0 L[i] (List.getElem_mem _)
        have hmass0 : 0 ≤ mass L := by
          unfold mass
          exact List.sum_nonneg fun x hx => by
            obtain ⟨wc, hwc, rfl⟩ := List.mem_map.mp hx; exact hc0 wc hwc
        have hle : L[i].2 ≤ mass L := by
          unfold mass
          exact List.single_le_sum (fun x hx => by
            obtain ⟨wc, hwc, rfl⟩ := List.mem_map.mp hx; exact hc0 wc hwc) _
            (List.mem_map_of_mem (List.getElem_mem _))
        rw [abs_of_nonneg (div_nonneg hci hmass0)]
        exact_mod_cast div_le_one_of_le₀ hle hmass0
  have hherd := hc_herdM_time_le M (fun i : Fin L.length => L[i].2 / mass L)
    (fun i j => (KM L[i].1 L[j].1).val) (Dw := max m 1) (Bw := 1) (DK := DK) (BK := BK)
    (by omega) hDK le_rfl hBK hwg (fun i j => hKg _ _)
  have hherd' := hherd.trans (tHerd_mono (M := M) hℓ (herdCap_mono hℓ hmℓ le_rfl le_rfl))
  -- the output
  have hout := mapL_time_le_mem (fun i : Fin L.length => (do
      let q ← divQ (mass L) M
      charge (L[i].1, q) (i.val + 1) : TimeM (Item d s)))
      (herd M (fun i : Fin L.length => L[i].2 / mass L) fun i j => (KM L[i].1 L[j].1).val)
      (c := (gsz D ℓ + Nat.size M + 2) ^ 2 + ℓ) (fun i _ => by
        simp only [time_bind, divQ, time_charge]
        have e1 : i.val + 1 ≤ ℓ := by have := i.isLt; omega
        have e2 : (sizeQ (mass L) + sizeQ (M : ℚ) + 1) ^ 2 ≤ (gsz D ℓ + Nat.size M + 2) ^ 2 := by
          rw [sizeQ_natCast]; exact Nat.pow_le_pow_left (by omega) 2
        omega)
  have hlen := herd_length_le M (fun i : Fin L.length => L[i].2 / mass L)
    (fun i j => (KM L[i].1 L[j].1).val)
  have hout' := hout.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  simp only [tabF_val, val_bind, readF, val_charge, divQ, hc_herdM_val, mapL_val, time_pure,
    add_zero] at hw hK hherd' hout' ⊢
  unfold tCompress
  have e3 : sizeN M = Nat.size M := rfl
  omega

end CriticalCounting.Walks.Cost
