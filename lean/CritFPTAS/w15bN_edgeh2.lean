import CritFPTAS.WalksT2Stmts
import CriticalCounting.HardCore.Forecast.PrefixDensityBellman

/-!
# WALKS-15 (T2), node EDGE-H2: squared Hellinger distance of the port counts ≤ the two KL sums

Proves `edgeh2_proof : EdgeH2Stmt d` for `2 ≤ d`, the node `edgeh2_node` of `WalksT2Sub.lean` (same
type; no `may_assume`), and restates it under the template's name `edgeh2_node`.

Source: `proof/walks.md` (sha256 `f99aa840…`) lines 412–414: "Relative entropy bounds the sum of
squared differences of square roots for measures of equal total mass. Applying this first to `W` and
`l/d`, then to `W` and `r/d`, gives `Σ_{v,p≠q}(√l_v(p) − √r_v(q))² ≤ 4dH_ν`", over all `d+1` ports
("Use all `d+1` ports with unused entries zero", line 401). Frozen statement: `EdgeH2Stmt`
(`WalksT2Stmts.lean`): `Σ_v portSum v ≤ C (klL + klR)`. Constant: `C = 2d` (so with EDGE-H1,
`klL, klR ≤ H_ν`, this is the source's `4dH_ν`).

## Proof

Fix `v`, write `N = N(v)`, `k = deg v`, `D = d`, `E = D + 1 − k ≥ 0` (missing ports), `W = transW ≥ 0`.

* `w15bH2_term` (pointwise): `(√w − √(m/D))² ≤ w log(Dw/m) − w + m/D` for `w, m ≥ 0`, `D > 0`,
  `w > 0 ⇒ m > 0`. For `w > 0` this is the reused `entropy_gap` (`log(Dw/m) = log w − log(m/D)`);
  for `w = 0` both sides are `m/D`.
* `w15bH2_hell` (Hellinger ≤ KL for equal masses): for `w ≥ 0` on a finset `s` with total `m` and
  `|s| + E = D`: `Σ_{i∈s}(√w_i − √(m/D))² + E·m/D ≤ Σ_{i∈s} w_i log(Dw_i/m)`. This is the source's
  "relative entropy bounds the sum of squared differences of square roots" for `μ = W(p,·)` on the
  `d` ports `≠ p` (zeros on the missing ones) against `μ' = l(p)/d` (equal masses `l(p)`): the
  `E` missing ports carry `(0 − √(l/d))² = l/d` each. Summing the pointwise bound, the right side
  is `KL − m + |s|·m/D`, and `|s|·m/D + E·m/D = m`.
* `w15bH2_pair`: `(√l − √r)² ≤ 2D[(√W − √(l/D))² + (√W − √(r/D))²]` (`√l = √D·√(l/D)` and
  `(a − b)² ≤ 2(a − w)² + 2(w − b)²`).
* `w15bH2_vertex`: `portSum v ≤ 2D (KL_L(v) + KL_R(v))`. The pairs of real ports are bounded by
  `w15bH2_pair`; the `r`-half is re-indexed by `w15bH2_erase_comm` (`Σ_p Σ_{q≠p} = Σ_q Σ_{p≠q}`).
  The missing-port term `2E a_v = 2D Σ_p E·l(p)/D` is exactly the `E`-block of the `l`-side
  Hellinger bound (`w15bH2_hell` with `s = N∖{p}`, `|s| = k − 1`); the `E`-block of the `r`-side is
  nonnegative and dropped (so no identity `Σ_q r = a` is needed).
* `edgeh2_pos`: sum over `v` (`klL`, `klR` are the sums of the per-vertex KL sums by definition),
  for every `d ≥ 1`.

## Reused (exact names)

`CriticalCounting.PrefixDensity.entropy_gap` (previous project,
`HardCore/Forecast/PrefixDensityBellman.lean`: `(√y − √x)² ≤ y(log y − log x) − y + x` for
`x, y > 0`). Mathlib: `Finset.sum_comm'`, `Finset.single_le_sum`, `Finset.sum_le_sum`,
`Finset.sum_nonneg`, `Finset.sum_add_distrib`, `Finset.sum_sub_distrib`, `Finset.mul_sum`,
`Finset.card_erase_add_one`, `SimpleGraph.card_neighborFinset_eq_degree`, `Real.log_div`,
`Real.sqrt_mul`, `Real.sq_sqrt`. The hinted `CriticalCounting.Walks.Prop31.Moment.ylogy_ge` is the
same inequality in normalized form; `entropy_gap` needs no rescaling and was preferred.

No hypotheses beyond those of the frozen statement; the proof is complete (standard axioms only).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

/-- Pointwise Hellinger–KL bound: `(√w − √(m/D))² ≤ w log(Dw/m) − w + m/D`. -/
lemma w15bH2_term {w m D : ℝ} (hw : 0 ≤ w) (hm0 : 0 ≤ m) (hD : 0 < D) (hwm : 0 < w → 0 < m) :
    (Real.sqrt w - Real.sqrt (m / D)) ^ 2 ≤ w * Real.log (D * w / m) - w + m / D := by
  rcases hw.eq_or_lt with rfl | hwpos
  · rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (div_nonneg hm0 hD.le)]
    simp
  · have hmpos := hwm hwpos
    have hx : 0 < m / D := div_pos hmpos hD
    have h := CriticalCounting.PrefixDensity.entropy_gap hx hwpos
    have hlog : Real.log (D * w / m) = Real.log w - Real.log (m / D) := by
      rw [← Real.log_div hwpos.ne' hx.ne']
      congr 1
      field_simp
    rw [hlog]
    linarith

/-- Hellinger ≤ KL for two measures of equal mass `m` on `|s| + E = D` points: `w` on `s` (zero on
the `E` others) against the uniform `m/D`. -/
lemma w15bH2_hell {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) {D E : ℝ}
    (hD : 0 < D) (hcard : (s.card : ℝ) + E = D) :
    ∑ i ∈ s, (Real.sqrt (w i) - Real.sqrt ((∑ j ∈ s, w j) / D)) ^ 2 +
        E * ((∑ j ∈ s, w j) / D) ≤
      ∑ i ∈ s, w i * Real.log (D * w i / ∑ j ∈ s, w j) := by
  have hm0 : 0 ≤ ∑ j ∈ s, w j := sum_nonneg hw
  have h1 : ∑ i ∈ s, (Real.sqrt (w i) - Real.sqrt ((∑ j ∈ s, w j) / D)) ^ 2 ≤
      ∑ i ∈ s, (w i * Real.log (D * w i / ∑ j ∈ s, w j) - w i + (∑ j ∈ s, w j) / D) :=
    sum_le_sum fun i hi => w15bH2_term (hw i hi) hm0 hD fun hpos =>
      lt_of_lt_of_le hpos (single_le_sum hw hi)
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at h1
  have h2 : (s.card : ℝ) * ((∑ j ∈ s, w j) / D) + E * ((∑ j ∈ s, w j) / D) = ∑ j ∈ s, w j := by
    rw [← add_mul, hcard]
    field_simp
  linarith

/-- One pair of ports: `(√l − √r)² ≤ 2D[(√W − √(l/D))² + (√W − √(r/D))²]`. -/
lemma w15bH2_pair {l r W D : ℝ} (hD : 0 < D) :
    (Real.sqrt l - Real.sqrt r) ^ 2 ≤
      2 * D * ((Real.sqrt W - Real.sqrt (l / D)) ^ 2 + (Real.sqrt W - Real.sqrt (r / D)) ^ 2) := by
  have hl' : Real.sqrt l = Real.sqrt D * Real.sqrt (l / D) := by
    rw [← Real.sqrt_mul hD.le]
    congr 1
    field_simp
  have hr' : Real.sqrt r = Real.sqrt D * Real.sqrt (r / D) := by
    rw [← Real.sqrt_mul hD.le]
    congr 1
    field_simp
  have hDD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  rw [hl', hr']
  have e : (Real.sqrt D * Real.sqrt (l / D) - Real.sqrt D * Real.sqrt (r / D)) ^ 2 =
      D * (Real.sqrt (l / D) - Real.sqrt (r / D)) ^ 2 := by
    rw [← mul_sub, mul_pow, hDD]
  rw [e]
  have h2 : (Real.sqrt (l / D) - Real.sqrt (r / D)) ^ 2 ≤
      2 * ((Real.sqrt W - Real.sqrt (l / D)) ^ 2 + (Real.sqrt W - Real.sqrt (r / D)) ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt (l / D) - 2 * Real.sqrt W + Real.sqrt (r / D))]
  have h3 := mul_le_mul_of_nonneg_left h2 hD.le
  linarith

/-- Re-indexing the off-diagonal pairs: `Σ_{p∈s} Σ_{q∈s∖p} f p q = Σ_{q∈s} Σ_{p∈s∖q} f p q`. -/
lemma w15bH2_erase_comm {α β : Type*} [DecidableEq α] [AddCommMonoid β] (s : Finset α)
    (f : α → α → β) :
    ∑ p ∈ s, ∑ q ∈ s.erase p, f p q = ∑ q ∈ s, ∑ p ∈ s.erase q, f p q :=
  sum_comm' fun p q => by
    simp only [mem_erase]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨Ne.symm h2, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, Ne.symm h1, h3⟩⟩

section graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma w15bH2_transW_nonneg {t : ℕ} {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) (v p q : V) :
    0 ≤ transW G t ν v p q :=
  sum_nonneg fun l hl => mul_nonneg (hν.1 l hl) (Nat.cast_nonneg _)

/-- The per-vertex bound `portSum v ≤ 2d (KL_L(v) + KL_R(v))`. -/
lemma w15bH2_vertex {d t : ℕ} (hd : 0 < d) {ν : List V → ℝ} (hν : IsLawOn (pathsT G t) ν) (v : V)
    (hdeg : G.degree v ≤ d + 1) :
    portSum G d t ν v ≤ 2 * (d : ℝ) *
      ((∑ p ∈ G.neighborFinset v, ∑ q ∈ (G.neighborFinset v).erase p,
          transW G t ν v p q * Real.log ((d : ℝ) * transW G t ν v p q / lPort G t ν v p)) +
        (∑ q ∈ G.neighborFinset v, ∑ p ∈ (G.neighborFinset v).erase q,
          transW G t ν v p q * Real.log ((d : ℝ) * transW G t ν v p q / rPort G t ν v q))) := by
  set N := G.neighborFinset v with hN
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  set E : ℝ := (d : ℝ) + 1 - G.degree v with hEdef
  have hE : 0 ≤ E := by
    have : (G.degree v : ℝ) ≤ d + 1 := by exact_mod_cast hdeg
    rw [hEdef]; linarith
  have hcard : ∀ x ∈ N, ((N.erase x).card : ℝ) + E = d := by
    intro x hx
    have h1 : (N.erase x).card + 1 = N.card := card_erase_add_one hx
    have h2 : N.card = G.degree v := G.card_neighborFinset_eq_degree v
    have h3 : ((N.erase x).card : ℝ) + 1 = G.degree v := by
      rw [← h2]; exact_mod_cast h1
    rw [hEdef]; linarith
  have hW : ∀ p q, 0 ≤ transW G t ν v p q := w15bH2_transW_nonneg G hν v
  have hl0 : ∀ p, 0 ≤ lPort G t ν v p := fun p => sum_nonneg fun q _ => hW p q
  have hr0 : ∀ q, 0 ≤ rPort G t ν v q := fun q => sum_nonneg fun p _ => hW p q
  -- the `l`-side and `r`-side Hellinger bounds
  have hL : ∀ p ∈ N,
      ∑ q ∈ N.erase p, (Real.sqrt (transW G t ν v p q) - Real.sqrt (lPort G t ν v p / d)) ^ 2 +
          E * (lPort G t ν v p / d) ≤
        ∑ q ∈ N.erase p,
          transW G t ν v p q * Real.log ((d : ℝ) * transW G t ν v p q / lPort G t ν v p) :=
    fun p hp => w15bH2_hell (N.erase p) (fun q => transW G t ν v p q) (fun q _ => hW p q) hD
      (hcard p hp)
  have hR : ∀ q ∈ N,
      ∑ p ∈ N.erase q, (Real.sqrt (transW G t ν v p q) - Real.sqrt (rPort G t ν v q / d)) ^ 2 +
          E * (rPort G t ν v q / d) ≤
        ∑ p ∈ N.erase q,
          transW G t ν v p q * Real.log ((d : ℝ) * transW G t ν v p q / rPort G t ν v q) :=
    fun q hq => w15bH2_hell (N.erase q) (fun p => transW G t ν v p q) (fun p _ => hW p q) hD
      (hcard q hq)
  have hLs := sum_le_sum hL
  have hRs := sum_le_sum hR
  rw [sum_add_distrib] at hLs hRs
  -- the pairs of real ports
  have hP : ∑ p ∈ N, ∑ q ∈ N.erase p,
        (Real.sqrt (lPort G t ν v p) - Real.sqrt (rPort G t ν v q)) ^ 2 ≤
      2 * (d : ℝ) * (∑ p ∈ N, ∑ q ∈ N.erase p,
          (Real.sqrt (transW G t ν v p q) - Real.sqrt (lPort G t ν v p / d)) ^ 2) +
        2 * (d : ℝ) * (∑ q ∈ N, ∑ p ∈ N.erase q,
          (Real.sqrt (transW G t ν v p q) - Real.sqrt (rPort G t ν v q / d)) ^ 2) := by
    rw [← w15bH2_erase_comm N (fun p q =>
      (Real.sqrt (transW G t ν v p q) - Real.sqrt (rPort G t ν v q / d)) ^ 2)]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have := w15bH2_pair (l := lPort G t ν v p) (r := rPort G t ν v q)
      (W := transW G t ν v p q) hD
    linarith
  -- the missing ports: `2E a_v = 2d Σ_p E·l(p)/d`
  have hA : 2 * E * aPort G t ν v = 2 * (d : ℝ) * ∑ p ∈ N, E * (lPort G t ν v p / d) := by
    rw [← mul_sum, ← sum_div]
    have : aPort G t ν v = ∑ p ∈ N, lPort G t ν v p := rfl
    rw [this]
    field_simp
  have hRy : 0 ≤ ∑ q ∈ N, E * (rPort G t ν v q / d) :=
    sum_nonneg fun q _ => mul_nonneg hE (div_nonneg (hr0 q) hD.le)
  have hportSum : portSum G d t ν v =
      (∑ p ∈ N, ∑ q ∈ N.erase p,
        (Real.sqrt (lPort G t ν v p) - Real.sqrt (rPort G t ν v q)) ^ 2) +
        2 * E * aPort G t ν v := rfl
  rw [hportSum, hA]
  have h2D : (0 : ℝ) ≤ 2 * d := by positivity
  have k1 := mul_le_mul_of_nonneg_left hLs h2D
  have k2 := mul_le_mul_of_nonneg_left hRs h2D
  have k3 := mul_nonneg h2D hRy
  rw [mul_add] at k1 k2 ⊢
  linarith

/-- EDGE-H2 for every `d ≥ 1`, with `C = 2d`. -/
theorem edgeh2_pos {d : ℕ} (hd : 0 < d) : EdgeH2Stmt d := by
  refine ⟨2 * (d : ℝ), ?_⟩
  intro V _ _ G _ hdeg t ν hν
  calc ∑ v, portSum G d t ν v
      ≤ ∑ v, 2 * (d : ℝ) *
          ((∑ p ∈ G.neighborFinset v, ∑ q ∈ (G.neighborFinset v).erase p,
              transW G t ν v p q * Real.log ((d : ℝ) * transW G t ν v p q / lPort G t ν v p)) +
            (∑ q ∈ G.neighborFinset v, ∑ p ∈ (G.neighborFinset v).erase q,
              transW G t ν v p q * Real.log ((d : ℝ) * transW G t ν v p q / rPort G t ν v q))) :=
        sum_le_sum fun v _ => w15bH2_vertex G hd hν v (hdeg v)
    _ = 2 * (d : ℝ) * (klL G d t ν + klR G d t ν) := by
        rw [← mul_sum, sum_add_distrib]
        rfl

end graph

/-- **EDGE-H2** (walks.md lines 412–414: "Relative entropy bounds the sum of squared differences of
square roots for measures of equal total mass. Applying this first to `W` and `l/d`, then to `W` and
`r/d`, gives `Σ_{v,p≠q}(√l_v(p) − √r_v(q))² ≤ 4dH_ν`"): the frozen `EdgeH2Stmt d`, with `C = 2d`. -/
theorem edgeh2_proof {d : ℕ} (hd : 2 ≤ d) : EdgeH2Stmt d :=
  edgeh2_pos (by omega)

/-- The template `edgeh2_node` of `WalksT2Sub.lean` (same name, same type). -/
theorem edgeh2_node {d : ℕ} (hd : 2 ≤ d) : EdgeH2Stmt d := edgeh2_proof hd

end W15b
end Walks
end CritFPTAS
