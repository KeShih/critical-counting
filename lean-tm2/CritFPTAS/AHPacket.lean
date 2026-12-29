import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field

/-!
# APPROXHYP FT-8 (nodes RD2, RD3): phase identities and the abstract packet lemma PD

Design: `formalization/reports/APPROXHYP-design.md` §2.8 RD2/RD3, §3 FT-8; Lemma PD and its
hypotheses (L1)–(L7): `formalization/reports/WD-geometry.md` §2.2–§2.3, proof §3.1.

Sources:
* (R15), `proof/packets.md:110–119`: "Draw independent uniform unit phases `ξ_a`, and use `1 + ξ_a`
  on each selected implicit summand. In the record calculation add a possible correction `-ξ̄_a`
  for each **forbidden** candidate. … `E_ξ ∏_{a∈D}(1+ξ_a) ∑_F ∏_{a∈F}(-ξ̄_a) = ∑_{F ⊂ D forbidden}
  (-1)^{|F|} = 1{D has no forbidden member}`."
* The W-phases, `proof/packets.md:46`: "put one factor `W_a` per site of a record, using independent
  variables `W_a = 2e^{it_a}`, where `t_a` has density `1 + cos t_a` … Thus `E W_a = 1` and
  `E W_a^b = 0` at every integer `b ≥ 2`. … The expectation … leaves exactly the unique maximal
  components of each valid placement."
* The register phase, `proof/packets.md:70`: "For each descriptor take an independent uniform unit
  phase `v`. A single or opening multiplies by `v`. A record asking for this product includes
  `1 + v̄`. Averaging leaves exactly no occurrence or one".
* (R13), `proof/packets.md:53–60`, and (R14), `proof/packets.md:64–70`: the expansions of products
  by the first `b` (and the first after a segment) resp. the first and last `b`.
* Lemma PD, `WD-geometry.md` §2.3: under (L1)–(L7), `E_{W,ξ}[Q·S] = ∑_{𝔭 valid} w(𝔭)`; used by
  (R24), `proof/readout.md:109–114`.

## Discretization

The source's phases are continuous (uniform unit phases, the law `2e^{it}` with density `1+cos t`).
Only finitely many moments enter each identity, so here: name and register phases are uniform
`m`-th roots of unity (`unitRoot m k = e^{2πik/m}`, `m ≥ 2`, resp. `m > n`); the `W` law is any
finite law with `E W = 1` and `E W^b = 0` for `2 ≤ b ≤ N` (`exists_finite_W_law`), design §1.4 F1.

## The abstract placement system

`PlacementData A` carries: recorded **pieces** with interaction supports `supp`, implicit-interval
**names** with padded supports `pad` and correction supports `csupp`, sites, an internal validity
predicate `valid` and weights `wrec` on recorded configurations, implicit weights `xImp`,
single-piece forbiddance `forbids` and permanent forbiddance `permForb`, a finite type of
placements `Pl` with a split map, weights and validity, the phase order `m`, a finite `W` law, the
request average `Q` and the schedule average data `S`.  `PlacementLaws` are the hypotheses:

* (L1) factorization: `wrec` is multiplicative over support-disjoint unions, and the weight of a
  placement is `wrec(R) ∏_{a ∈ D} xImp a` for its split `(R, D)`;
* (L2) locality of validity: `valid` is local over support-disjoint unions, and a placement is
  valid iff `valid R`, `D` is padded-disjoint and no member of `D` is forbidden by `R`;
* (L3) intrinsic classification: every placement splits uniquely into `(R, D)`, and every pair
  arises (`split` bijective);
* (L4) exclusions meet their cause: forbiddance by `R` is permanent or by a single piece of `R`,
  and a piece forbidding `a` has support meeting the correction support of `a`;
* (L5) issuance: `Q W ξ = ∏_{c candidate} (1 + w̃(c) ∏_{s ∈ supp c} W_s)`, over the candidate
  clusters `c = (R_c, F_c)`: nonempty, connected for support intersection, `valid R_c`, `F_c`
  padded-disjoint, every correction forbidden within `c`; `w̃(c) = wrec(R_c) ∏_{a ∈ F_c} (-ξ̄_a)`;
* (L6) the `W` factors sit on exactly the interaction supports (built into (L5)), with
  `E W = 1`, `E W^b = 0` for `2 ≤ b ≤` the number of possible clusters, and the name phases are
  uniform `m`-th roots, `m ≥ 2`;
* (L7) the schedule average of `S` is `∑_{D padded-disjoint} ∏_{a ∈ D} xImp a (1 + ξ_a)` (R16).

Arrows (W-D §2.2, (A)) are pieces whose supports meet those of their endpoints, so the interaction
graph is support intersection only; all supports are nonempty.  Values lie in any commutative
`ℂ`-algebra `A`, e.g. a truncated polynomial ring, so that the identity holds "at all retained
degrees".

Main statements (frozen): `name_phase_identity`, `register_phase_identity`,
`exists_finite_W_law`, `W_disjoint_families`, `expand_earlier`, `expand_full`,
`PlacementSystem.packet_decomposition`.
-/

namespace CritFPTAS.AH

open Finset

/-- The `k`-th `m`-th root of unity `e^{2πik/m}` (a uniform unit phase, discretized). -/
noncomputable def unitRoot (m k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / m)


/-! ### Helpers: sums of powers of roots of unity -/

theorem unitRoot_eq_pow (m k : ℕ) : unitRoot m k = unitRoot m 1 ^ k := by
  unfold unitRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem unitRoot_prim {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (unitRoot m 1) m := by
  have := Complex.isPrimitiveRoot_exp m hm
  unfold unitRoot
  convert this using 2
  push_cast
  ring

theorem sum_unitRoot_pow {m : ℕ} (hm : m ≠ 0) (j : ℕ) :
    ∑ k : Fin m, unitRoot m k ^ j = if m ∣ j then (m : ℂ) else 0 := by
  have hz := unitRoot_prim hm
  have e : ∀ k : Fin m, unitRoot m k ^ j = (unitRoot m 1 ^ j) ^ (k : ℕ) := by
    intro k
    rw [unitRoot_eq_pow m k, ← pow_mul, ← pow_mul, mul_comm]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun k => (unitRoot m 1 ^ j) ^ k) m]
  split_ifs with h
  · have : unitRoot m 1 ^ j = 1 := (hz.pow_eq_one_iff_dvd j).2 h
    simp [this]
  · have hne : unitRoot m 1 ^ j ≠ 1 := fun h' => h ((hz.pow_eq_one_iff_dvd j).1 h')
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self,
      zero_div]

theorem norm_unitRoot (m k : ℕ) : ‖unitRoot m k‖ = 1 := by
  unfold unitRoot
  rw [Complex.norm_exp]
  simp

theorem unitRoot_mul_conj (m k : ℕ) : unitRoot m k * (starRingEnd ℂ) (unitRoot m k) = 1 := by
  rw [Complex.mul_conj', norm_unitRoot]
  simp

theorem sum_unitRoot {m : ℕ} (hm : 2 ≤ m) : ∑ k : Fin m, unitRoot m k = 0 := by
  have := sum_unitRoot_pow (m := m) (by omega) 1
  simp only [pow_one] at this
  rw [this, if_neg]
  intro h
  have := Nat.le_of_dvd one_pos h
  omega

theorem sum_conj_unitRoot {m : ℕ} (hm : 2 ≤ m) :
    ∑ k : Fin m, (starRingEnd ℂ) (unitRoot m k) = 0 := by
  rw [← map_sum, sum_unitRoot hm, map_zero]

/-- `conj(ζ) ζ^(n+1) = ζ^n` on the unit circle. -/
theorem conj_unitRoot_mul_pow (m k n : ℕ) :
    (starRingEnd ℂ) (unitRoot m k) * unitRoot m k ^ (n + 1) = unitRoot m k ^ n := by
  rw [pow_succ, ← mul_assoc, mul_comm _ (unitRoot m k ^ n), mul_assoc, mul_comm _ (unitRoot m k),
    unitRoot_mul_conj, mul_one]

/-- **The name-phase identity (R15)** (`proof/packets.md:110–117`; design §2.8 RD2): for
independent uniform `m`-th roots of unity `ξ_a` (`m ≥ 2`),
`E ∏_{a∈D}(1+ξ_a) ∏_{a∈F}(-ξ̄_a) = (-1)^{|F|} 1{F ⊆ D}`. -/
theorem name_phase_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : 2 ≤ m)
    (D F : Finset ι) :
    ((m : ℂ)⁻¹) ^ Fintype.card ι * ∑ k : ι → Fin m,
        (∏ a ∈ D, (1 + unitRoot m (k a))) * ∏ a ∈ F, (-(starRingEnd ℂ) (unitRoot m (k a))) =
      if F ⊆ D then (-1 : ℂ) ^ F.card else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  -- factor the average over the independent coordinates
  have hfac : ∀ k : ι → Fin m,
      (∏ a ∈ D, (1 + unitRoot m (k a))) * ∏ a ∈ F, (-(starRingEnd ℂ) (unitRoot m (k a))) =
        ∏ a, ((if a ∈ D then 1 + unitRoot m (k a) else 1) *
          (if a ∈ F then -(starRingEnd ℂ) (unitRoot m (k a)) else 1)) := by
    intro k
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.univ_inter]
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun a (j : Fin m) => (if a ∈ D then 1 + unitRoot m j else 1) *
      (if a ∈ F then -(starRingEnd ℂ) (unitRoot m j) else 1))]
  rw [show ((m : ℂ)⁻¹) ^ Fintype.card ι = ∏ _a : ι, (m : ℂ)⁻¹ by
    rw [Finset.prod_const, Finset.card_univ], ← Finset.prod_mul_distrib]
  -- each coordinate
  have hcoord : ∀ a : ι, (m : ℂ)⁻¹ * ∑ j : Fin m,
      (if a ∈ D then 1 + unitRoot m j else 1) *
        (if a ∈ F then -(starRingEnd ℂ) (unitRoot m j) else 1) =
      if a ∈ F then (if a ∈ D then -1 else 0) else 1 := by
    intro a
    by_cases hF : a ∈ F <;> by_cases hD : a ∈ D <;> simp only [hF, hD, if_true, if_false,
      mul_one, one_mul]
    · have : ∀ j : Fin m, (1 + unitRoot m j) * -(starRingEnd ℂ) (unitRoot m j) =
          -(starRingEnd ℂ) (unitRoot m j) - 1 := by
        intro j
        rw [add_mul, one_mul, mul_neg, unitRoot_mul_conj]; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_conj_unitRoot hm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
      ring
    · rw [Finset.sum_neg_distrib, sum_conj_unitRoot hm]; simp
    · rw [Finset.sum_add_distrib, sum_unitRoot hm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        add_zero]
      field_simp
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
  simp_rw [hcoord]
  split_ifs with hFD
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℂ)) (fun a ha => by
      rw [if_pos (hFD (Finset.mem_filter.1 ha).2)])]
    rw [Finset.prod_const]
    congr 1
    congr 1
    ext a; simp
  · obtain ⟨a, haF, haD⟩ := Finset.not_subset.1 hFD
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [haF, haD]

/-- **The register-phase identity** (`proof/packets.md:70`): for a uniform `m`-th root of unity
`v` and `n < m` occurrences, `E[v^n (1 + v̄)] = 1{n ≤ 1}` ("averaging leaves exactly no occurrence
or one"). -/
theorem register_phase_identity (m n : ℕ) (hm : 2 ≤ m) (hn : n < m) :
    (m : ℂ)⁻¹ * ∑ k : Fin m, unitRoot m k ^ n * (1 + (starRingEnd ℂ) (unitRoot m k)) =
      if n ≤ 1 then 1 else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hpow := sum_unitRoot_pow (m := m) (by omega)
  have hdvd : ∀ j, 0 < j → j < m → ¬ m ∣ j := fun j hj hjm h => by
    have := Nat.le_of_dvd hj h; omega
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp only [pow_zero, one_mul]
      rw [Finset.sum_add_distrib, sum_conj_unitRoot hm]
      simp [hm0]
    · have e : ∀ k : Fin m, unitRoot m k ^ 1 * (1 + (starRingEnd ℂ) (unitRoot m k)) =
          unitRoot m k + 1 := by
        intro k; rw [pow_one, mul_add, mul_one, unitRoot_mul_conj]
      simp_rw [e]
      rw [Finset.sum_add_distrib, sum_unitRoot hm]
      simp [hm0]
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have e : ∀ k : Fin m, unitRoot m k ^ (n' + 1) * (1 + (starRingEnd ℂ) (unitRoot m k)) =
        unitRoot m k ^ (n' + 1) + unitRoot m k ^ n' := by
      intro k
      rw [mul_add, mul_one, mul_comm, conj_unitRoot_mul_pow]
    simp_rw [e]
    rw [Finset.sum_add_distrib, hpow, hpow, if_neg (hdvd _ (by omega) hn),
      if_neg (hdvd _ (by omega) (by omega)), if_neg (by omega)]
    simp

/-- **A finite `W` law** (`proof/packets.md:46`; design §1.4 F1, §2.8 RD2): for every `N` there is
a finite probability law of a complex `W` of modulus exactly `2` (as the source's `W_a = 2e^{it_a}`;
the modulus bound is uniform in `N`, which the gauge bounds of the record scalars need) with
`E W = 1` and `E W^b = 0` for `2 ≤ b ≤ N`. -/
theorem exists_finite_W_law (N : ℕ) :
    ∃ (K : ℕ) (p : Fin K → ℝ) (W : Fin K → ℂ), (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
      (∀ k, ‖W k‖ = 2) ∧
      ∑ k, (p k : ℂ) * W k = 1 ∧ ∀ b, 2 ≤ b → b ≤ N → ∑ k, (p k : ℂ) * W k ^ b = 0 := by
  set M := N + 3 with hM
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  -- the law as a complex number
  have hpc : ∀ k : Fin M, (((1 + Real.cos (2 * Real.pi * k / M)) / M : ℝ) : ℂ) =
      (1 + (unitRoot M k + (starRingEnd ℂ) (unitRoot M k)) / 2) / M := by
    intro k
    have hθ : unitRoot M k = Complex.exp (((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I) := by
      unfold unitRoot; congr 1; push_cast; ring
    have hcos : ((Real.cos (2 * Real.pi * k / M) : ℝ) : ℂ) =
        (unitRoot M k + (starRingEnd ℂ) (unitRoot M k)) / 2 := by
      rw [hθ, ← Complex.exp_conj, Complex.ofReal_cos, Complex.cos,
        show (starRingEnd ℂ) (((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I) =
          -((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hcos]
  have hpow := sum_unitRoot_pow (m := M) (by omega)
  have hcpow : ∀ j, ∑ k : Fin M, (starRingEnd ℂ) (unitRoot M k) * unitRoot M k ^ (j + 1) =
      ∑ k : Fin M, unitRoot M k ^ j := fun j =>
    Finset.sum_congr rfl fun k _ => conj_unitRoot_mul_pow M k j
  have hmom : ∀ b, 1 ≤ b → ∑ k : Fin M, (((1 + Real.cos (2 * Real.pi * k / M)) / M : ℝ) : ℂ) *
      (2 * unitRoot M k) ^ b = 2 ^ b / M * ((∑ k : Fin M, unitRoot M k ^ b) +
        ((∑ k : Fin M, unitRoot M k ^ (b + 1)) + ∑ k : Fin M, unitRoot M k ^ (b - 1)) / 2) := by
    intro b hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [← hcpow b']
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpc k]
    field_simp
    ring
  refine ⟨M, fun k => (1 + Real.cos (2 * Real.pi * k / M)) / M, fun k => 2 * unitRoot M k,
    ?_, ?_, ?_, ?_⟩
  · intro k
    have := Real.neg_one_le_cos (2 * Real.pi * k / M)
    exact div_nonneg (by linarith) hMr.le
  · rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hcos : ∑ k : Fin M, Real.cos (2 * Real.pi * k / M) = 0 := by
      have h1 := sum_unitRoot (m := M) (by omega)
      have h2 : ∀ k : Fin M, Real.cos (2 * Real.pi * k / M) = (unitRoot M k).re := by
        intro k
        unfold unitRoot
        rw [show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ)) =
          ((2 * Real.pi * k / M : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
      simp_rw [h2]
      rw [← Complex.re_sum, h1, Complex.zero_re]
    rw [hcos, add_zero]
    field_simp
  · intro k
    rw [norm_mul, norm_unitRoot]; norm_num
  · refine ⟨?_, fun b hb2 hbN => ?_⟩
    · have := hmom 1 le_rfl
      simp only [pow_one] at this
      rw [this, sum_unitRoot (by omega), hpow 2, hpow 0, if_neg, if_pos (dvd_zero _)]
      · field_simp
        ring
      · intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    · rw [hmom b (by omega), hpow, hpow, hpow, if_neg, if_neg, if_neg]
      · simp
      · intro h; have := Nat.le_of_dvd (by omega) h; omega
      · intro h; have := Nat.le_of_dvd (by omega) h; omega
      · intro h; have := Nat.le_of_dvd (by omega) h; omega


/-! ### Helpers for the `W`-average -/

theorem prod_prod_supp_eq_pow {M Cl X : Type*} [CommMonoid M] [Fintype X] [DecidableEq X]
    (supp : Cl → Finset X) (𝔉 : Finset Cl) (f : X → M) :
    ∏ c ∈ 𝔉, ∏ x ∈ supp c, f x = ∏ x, f x ^ (𝔉.filter (fun c => x ∈ supp c)).card := by
  classical
  have : ∀ c, ∏ x ∈ supp c, f x = ∏ x, (if x ∈ supp c then f x else 1) := by
    intro c; rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [this]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

theorem card_filter_supp_le_one_iff {Cl X : Type*} [DecidableEq Cl] [DecidableEq X]
    (supp : Cl → Finset X)
    (𝔉 : Finset Cl) :
    (∀ x, (𝔉.filter (fun c => x ∈ supp c)).card ≤ 1) ↔
      (↑𝔉 : Set Cl).Pairwise fun c c' => Disjoint (supp c) (supp c') := by
  classical
  constructor
  · intro h c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h2 : 1 < (𝔉.filter (fun c => x ∈ supp c)).card :=
      Finset.one_lt_card.2 ⟨c, Finset.mem_filter.2 ⟨hc, hx⟩, c',
        Finset.mem_filter.2 ⟨hc', hx'⟩, hne⟩
    exact absurd (h x) (by omega)
  · intro h x
    by_contra hx
    obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.1 (not_le.1 hx)
    rw [Finset.mem_filter] at hc hc'
    exact Finset.disjoint_left.1 (h hc.1 hc'.1 hne) hc.2 hc'.2

open Classical in
/-- **The W-average keeps the support-disjoint families** (`proof/packets.md:46`; W-D §3.1 Step 1):
with independent `W_x` (one per site) of a finite law with `E W = 1` and `E W^b = 0` for
`2 ≤ b ≤ |Cl|`, `E ∏_c (1 + wt_c ∏_{x ∈ supp c} W_x) = ∑_{𝔉 pairwise support-disjoint}
∏_{c ∈ 𝔉} wt_c`. -/
theorem W_disjoint_families {A : Type*} [CommRing A] [Algebra ℂ A] {Cl X : Type*} [Fintype Cl]
    [DecidableEq Cl] [Fintype X] [DecidableEq X] (supp : Cl → Finset X) (wt : Cl → A) {K : ℕ}
    (p : Fin K → ℝ) (W : Fin K → ℂ) (hp : ∑ k, p k = 1) (hW1 : ∑ k, (p k : ℂ) * W k = 1)
    (hWb : ∀ b, 2 ≤ b → b ≤ Fintype.card Cl → ∑ k, (p k : ℂ) * W k ^ b = 0) :
    ∑ κ : X → Fin K, (∏ x, (p (κ x) : ℂ)) •
        ∏ c, (1 + wt c * ∏ x ∈ supp c, algebraMap ℂ A (W (κ x))) =
      ∑ 𝔉 ∈ (Finset.univ : Finset (Finset Cl)).filter
          (fun 𝔉 : Finset Cl => (↑𝔉 : Set Cl).Pairwise fun c c' => Disjoint (supp c) (supp c')),
        ∏ c ∈ 𝔉, wt c := by
  -- the moment computation for one family
  have hmom : ∀ 𝔉 : Finset Cl, ∑ κ : X → Fin K, (∏ x, (p (κ x) : ℂ)) *
      ∏ c ∈ 𝔉, ∏ x ∈ supp c, W (κ x) =
      if (↑𝔉 : Set Cl).Pairwise (fun c c' => Disjoint (supp c) (supp c')) then 1 else 0 := by
    intro 𝔉
    have e1 : ∀ κ : X → Fin K, (∏ x, (p (κ x) : ℂ)) * ∏ c ∈ 𝔉, ∏ x ∈ supp c, W (κ x) =
        ∏ x, ((p (κ x) : ℂ) * W (κ x) ^ (𝔉.filter (fun c => x ∈ supp c)).card) := by
      intro κ
      rw [prod_prod_supp_eq_pow supp 𝔉 (fun x => W (κ x)), ← Finset.prod_mul_distrib]
    simp_rw [e1]
    rw [← Fintype.prod_sum (fun x (k : Fin K) =>
      (p k : ℂ) * W k ^ (𝔉.filter (fun c => x ∈ supp c)).card)]
    have hfac : ∀ x, ∑ k : Fin K, (p k : ℂ) * W k ^ (𝔉.filter (fun c => x ∈ supp c)).card =
        if (𝔉.filter (fun c => x ∈ supp c)).card ≤ 1 then 1 else 0 := by
      intro x
      set n := (𝔉.filter (fun c => x ∈ supp c)).card with hn
      have hnle : n ≤ Fintype.card Cl :=
        (Finset.card_filter_le _ _).trans (Finset.card_le_univ _)
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · rw [if_pos (by omega)]
        interval_cases n
        · simp only [pow_zero, mul_one]
          exact_mod_cast hp
        · simpa using hW1
      · rw [if_neg (by omega)]
        exact hWb n h2 hnle
    simp_rw [hfac]
    split_ifs with hP
    · rw [← card_filter_supp_le_one_iff] at hP
      exact Finset.prod_eq_one fun x _ => if_pos (hP x)
    · rw [← card_filter_supp_le_one_iff] at hP
      obtain ⟨x, hx⟩ := not_forall.1 hP
      exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg (by omega))
  -- expand the product over clusters
  have hexp : ∀ κ : X → Fin K,
      ∏ c, (1 + wt c * ∏ x ∈ supp c, algebraMap ℂ A (W (κ x))) =
        ∑ 𝔉 : Finset Cl, (∏ c ∈ 𝔉, wt c) *
          algebraMap ℂ A (∏ c ∈ 𝔉, ∏ x ∈ supp c, W (κ x)) := by
    intro κ
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun 𝔉 _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]
    simp_rw [map_prod]
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun 𝔉 _ => ?_
  have e2 : ∀ κ : X → Fin K, (∏ x, (p (κ x) : ℂ)) • ((∏ c ∈ 𝔉, wt c) *
      algebraMap ℂ A (∏ c ∈ 𝔉, ∏ x ∈ supp c, W (κ x))) =
      (∏ c ∈ 𝔉, wt c) * algebraMap ℂ A ((∏ x, (p (κ x) : ℂ)) *
        ∏ c ∈ 𝔉, ∏ x ∈ supp c, W (κ x)) := by
    intro κ
    rw [Algebra.smul_def, map_mul]
    ring
  simp_rw [e2]
  rw [← Finset.mul_sum, ← map_sum, hmom 𝔉]
  split_ifs <;> simp


/-! ### Helpers: first-difference expansions of products over intervals -/

/-- `∏_{[lo,hi)} u = 1 + ∑_{k ∈ [lo,hi)} (u k − 1) ∏_{(k,hi)} u`. -/
theorem prod_Ico_expand_upper {R : Type*} [CommRing R] (u : ℕ → R) (lo : ℕ) :
    ∀ hi : ℕ, ∏ x ∈ Finset.Ico lo hi, u x =
      1 + ∑ k ∈ Finset.Ico lo hi, (u k - 1) * ∏ x ∈ Finset.Ioo k hi, u x
  | 0 => by simp
  | hi + 1 => by
    by_cases hlo : lo ≤ hi
    · have hI : Finset.Ioo hi (hi + 1) = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      have hK : ∀ k ∈ Finset.Ico lo hi, (u k - 1) * ∏ x ∈ Finset.Ioo k (hi + 1), u x =
          ((u k - 1) * ∏ x ∈ Finset.Ioo k hi, u x) * u hi := by
        intro k hk
        have hk' := (Finset.mem_Ico.1 hk).2
        have e : Finset.Ioo k (hi + 1) = insert hi (Finset.Ioo k hi) := by
          ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
        rw [e, Finset.prod_insert Finset.right_notMem_Ioo]
        ring
      rw [Nat.Ico_succ_right_eq_insert_Ico hlo, Finset.prod_insert Finset.right_notMem_Ico,
        Finset.sum_insert Finset.right_notMem_Ico, Finset.sum_congr rfl hK, ← Finset.sum_mul, hI,
        Finset.prod_empty, prod_Ico_expand_upper u lo hi]
      ring
    · have h1 : Finset.Ico lo (hi + 1) = ∅ := by ext x; simp; omega
      simp [h1]

/-- `∏_{[lo,hi)} u = 1 + ∑_{j ∈ [lo,hi)} (u j − 1) ∏_{[lo,j)} u`. -/
theorem prod_Ico_expand_lower {R : Type*} [CommRing R] (u : ℕ → R) (lo : ℕ) :
    ∀ hi : ℕ, ∏ x ∈ Finset.Ico lo hi, u x =
      1 + ∑ j ∈ Finset.Ico lo hi, (u j - 1) * ∏ x ∈ Finset.Ico lo j, u x
  | 0 => by simp
  | hi + 1 => by
    by_cases hlo : lo ≤ hi
    · rw [Nat.Ico_succ_right_eq_insert_Ico hlo, Finset.prod_insert Finset.right_notMem_Ico,
        Finset.sum_insert Finset.right_notMem_Ico, add_left_comm, ← prod_Ico_expand_lower u lo hi]
      ring
    · have h1 : Finset.Ico lo (hi + 1) = ∅ := by ext x; simp; omega
      simp [h1]

/-- **(R13), the earlier-product expansion** (`proof/packets.md:53–60`): with `b = u − 1`, path
positions `x < i` and a segment length `B₀`,
`∏_{x<i} u(x) = 1 + ∑_{j<i} b(j) ∏_{j<x≤min(j+B₀,i−1)} u(x)
  + ∑_{j+B₀<k<i} b(j) b(k) ∏_{j<x≤j+B₀} u(x) ∏_{k<x<i} u(x)`. -/
theorem expand_earlier {R : Type*} [CommRing R] (u : ℕ → R) (i B₀ : ℕ) :
    ∏ x ∈ Finset.range i, u x =
      1 + ∑ j ∈ Finset.range i, (u j - 1) * ∏ x ∈ Finset.Ioc j (min (j + B₀) (i - 1)), u x +
        ∑ j ∈ Finset.range i, ∑ k ∈ Finset.Ioo (j + B₀) i,
          (u j - 1) * (u k - 1) * (∏ x ∈ Finset.Ioc j (j + B₀), u x) * ∏ x ∈ Finset.Ioo k i, u x := by
  have h0 := prod_Ico_expand_upper u 0 i
  rw [Finset.range_eq_Ico, h0, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji := (Finset.mem_Ico.1 hj).2
  -- split `(j, i)` at `j + B₀`
  have hsplit : Finset.Ioo j i =
      Finset.Ioc j (min (j + B₀) (i - 1)) ∪ Finset.Ico (j + B₀ + 1) i := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ioc j (min (j + B₀) (i - 1))) (Finset.Ico (j + B₀ + 1) i) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Ioc, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj, prod_Ico_expand_upper u (j + B₀ + 1) i, mul_add, mul_one,
    mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  have hIoo : Finset.Ico (j + B₀ + 1) i = Finset.Ioo (j + B₀) i := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
  rw [hIoo]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Ioo.1 hk
  have hmin : min (j + B₀) (i - 1) = j + B₀ := by omega
  rw [hmin]
  ring

/-- **(R14), the full-product expansion** (`proof/packets.md:64–70`): on an interval
`I = [lo, hi)` of path positions, with `b = u − 1`,
`∏_{x∈I} u(x) = 1 + ∑_{k∈I} b(k) + ∑_{k<j ∈ I} b(k) b(j) ∏_{k<x<j} u(x)`. -/
theorem expand_full {R : Type*} [CommRing R] (u : ℕ → R) (lo hi : ℕ) :
    ∏ x ∈ Finset.Ico lo hi, u x =
      1 + ∑ k ∈ Finset.Ico lo hi, (u k - 1) +
        ∑ k ∈ Finset.Ico lo hi, ∑ j ∈ Finset.Ioo k hi,
          (u k - 1) * (u j - 1) * ∏ x ∈ Finset.Ioo k j, u x := by
  rw [prod_Ico_expand_upper u lo hi, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : Finset.Ioo k hi = Finset.Ico (k + 1) hi := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
  rw [e1, prod_Ico_expand_lower u (k + 1) hi, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 : Finset.Ioo k j = Finset.Ico (k + 1) j := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
  rw [e2]
  ring

/-! ## The abstract placement system -/

/-- The data of an abstract placement system (W-D §2.2–§2.3; see the module docstring). -/
structure PlacementData (A : Type*) [CommRing A] [Algebra ℂ A] where
  /-- recorded pieces (word occurrences, arrows) -/
  Piece : Type
  /-- names of implicit intervals -/
  Name : Type
  /-- physical sites (times) -/
  Site : Type
  [fPiece : Fintype Piece]
  [dPiece : DecidableEq Piece]
  [fName : Fintype Name]
  [dName : DecidableEq Name]
  [fSite : Fintype Site]
  [dSite : DecidableEq Site]
  /-- interaction (= `W`-) support of a recorded piece -/
  supp : Piece → Finset Site
  /-- padded support of an implicit interval (padded-disjointness of implicit lists) -/
  pad : Name → Finset Site
  /-- correction support of a name: its padded segment plus margins -/
  csupp : Name → Finset Site
  /-- internal validity of a recorded configuration -/
  valid : Finset Piece → Prop
  /-- weight of a recorded configuration -/
  wrec : Finset Piece → A
  /-- weight of an implicit interval -/
  xImp : Name → A
  /-- a recorded piece forbids an implicit name -/
  forbids : Piece → Name → Prop
  /-- a name is forbidden by a permanent obstacle -/
  permForb : Name → Prop
  /-- placements -/
  Pl : Type
  [fPl : Fintype Pl]
  /-- the split of a placement into its recorded part and its implicit list -/
  split : Pl → Finset Piece × Finset Name
  /-- weight of a placement -/
  wPl : Pl → A
  /-- validity of a placement -/
  PValid : Pl → Prop
  /-- order of the name phases (uniform `m`-th roots of unity) -/
  m : ℕ
  /-- the finite `W` law: values `Wv k` with probabilities `Wp k` -/
  WK : ℕ
  Wp : Fin WK → ℝ
  Wv : Fin WK → ℂ
  /-- the request expectation `Q(W, ξ)` (after averaging the request trials) -/
  Q : (Site → ℂ) → (Name → ℂ) → A
  /-- the schedule space, its law and the schedule product `S(schedule, ξ)` -/
  Sched : Type
  [fSched : Fintype Sched]
  schedLaw : Sched → ℝ
  S : Sched → (Name → ℂ) → A

attribute [instance] PlacementData.fPiece PlacementData.dPiece PlacementData.fName
  PlacementData.dName PlacementData.fSite PlacementData.dSite PlacementData.fPl
  PlacementData.fSched

namespace PlacementData

variable {A : Type*} [CommRing A] [Algebra ℂ A] (𝒟 : PlacementData A)

/-- `a` is forbidden by the recorded configuration `R`: permanently, or by one of its pieces. -/
def Forb (R : Finset 𝒟.Piece) (a : 𝒟.Name) : Prop := 𝒟.permForb a ∨ ∃ r ∈ R, 𝒟.forbids r a

/-- Two recorded configurations have pairwise disjoint piece supports. -/
def SuppDisjoint (R₁ R₂ : Finset 𝒟.Piece) : Prop :=
  ∀ r₁ ∈ R₁, ∀ r₂ ∈ R₂, Disjoint (𝒟.supp r₁) (𝒟.supp r₂)

/-- An implicit list is padded-disjoint. -/
def PadDisjoint (D : Finset 𝒟.Name) : Prop :=
  (D : Set 𝒟.Name).Pairwise fun a b => Disjoint (𝒟.pad a) (𝒟.pad b)

/-- The support of a cluster `(pieces, corrections)`: piece supports and correction supports. -/
def clusterSupp (c : Finset 𝒟.Piece × Finset 𝒟.Name) : Finset 𝒟.Site :=
  c.1.biUnion 𝒟.supp ∪ c.2.biUnion 𝒟.csupp

/-- A cluster is connected for support intersection: no split into two nonempty parts has
disjoint supports. -/
def IsConnected (c : Finset 𝒟.Piece × Finset 𝒟.Name) : Prop :=
  ∀ R₁ ⊆ c.1, ∀ F₁ ⊆ c.2, (R₁, F₁) ≠ (∅, ∅) → (R₁, F₁) ≠ c →
    ¬ Disjoint (𝒟.clusterSupp (R₁, F₁)) (𝒟.clusterSupp (c.1 \ R₁, c.2 \ F₁))

/-- A candidate cluster of (L5): nonempty, connected, internally valid, its corrections
padded-disjoint (`proof/packets.md:111–117`: the record calculation issues corrections on disjoint
sets `F` only), and every correction is forbidden within the cluster. -/
def IsCandidate (c : Finset 𝒟.Piece × Finset 𝒟.Name) : Prop :=
  c ≠ (∅, ∅) ∧ 𝒟.IsConnected c ∧ 𝒟.valid c.1 ∧ 𝒟.PadDisjoint c.2 ∧ ∀ a ∈ c.2, 𝒟.Forb c.1 a

open Classical in
/-- The candidate clusters. -/
noncomputable def candidates : Finset (Finset 𝒟.Piece × Finset 𝒟.Name) :=
  Finset.univ.filter 𝒟.IsCandidate

/-- The weight `w̃(c) = wrec(R_c) ∏_{a ∈ F_c} (-ξ̄_a)` of a candidate cluster. -/
noncomputable def clusterWeight (c : Finset 𝒟.Piece × Finset 𝒟.Name) (ξ : 𝒟.Name → ℂ) : A :=
  𝒟.wrec c.1 * ∏ a ∈ c.2, (-(algebraMap ℂ A ((starRingEnd ℂ) (ξ a))))

/-- The right side of (L5): `∏_{c candidate} (1 + w̃(c) ∏_{s ∈ supp c} W_s)`. -/
noncomputable def Qformula (W : 𝒟.Site → ℂ) (ξ : 𝒟.Name → ℂ) : A :=
  ∏ c ∈ 𝒟.candidates, (1 + 𝒟.clusterWeight c ξ * ∏ s ∈ 𝒟.clusterSupp c, algebraMap ℂ A (W s))

open Classical in
/-- The right side of (L7): `∑_{D padded-disjoint} ∏_{a ∈ D} xImp a (1 + ξ_a)`. -/
noncomputable def implicitSum (ξ : 𝒟.Name → ℂ) : A :=
  ∑ D ∈ (Finset.univ : Finset (Finset 𝒟.Name)).filter 𝒟.PadDisjoint,
    ∏ a ∈ D, 𝒟.xImp a * (1 + algebraMap ℂ A (ξ a))

end PlacementData

/-- **The hypotheses (L1)–(L7) of Lemma PD** (`WD-geometry.md` §2.3; see the module docstring). -/
structure PlacementLaws {A : Type*} [CommRing A] [Algebra ℂ A] (𝒟 : PlacementData A) : Prop where
  supp_nonempty : ∀ r, (𝒟.supp r).Nonempty
  csupp_nonempty : ∀ a, (𝒟.csupp a).Nonempty
  /-- (L1) factorization -/
  wrec_empty : 𝒟.wrec ∅ = 1
  wrec_union : ∀ R₁ R₂, 𝒟.SuppDisjoint R₁ R₂ → 𝒟.wrec (R₁ ∪ R₂) = 𝒟.wrec R₁ * 𝒟.wrec R₂
  wPl_split : ∀ 𝔭, 𝒟.wPl 𝔭 = 𝒟.wrec (𝒟.split 𝔭).1 * ∏ a ∈ (𝒟.split 𝔭).2, 𝒟.xImp a
  /-- (L2) locality of validity -/
  valid_empty : 𝒟.valid ∅
  valid_union : ∀ R₁ R₂, 𝒟.SuppDisjoint R₁ R₂ → (𝒟.valid (R₁ ∪ R₂) ↔ 𝒟.valid R₁ ∧ 𝒟.valid R₂)
  pvalid_iff : ∀ 𝔭, 𝒟.PValid 𝔭 ↔ 𝒟.valid (𝒟.split 𝔭).1 ∧ 𝒟.PadDisjoint (𝒟.split 𝔭).2 ∧
    ∀ a ∈ (𝒟.split 𝔭).2, ¬ 𝒟.Forb (𝒟.split 𝔭).1 a
  /-- (L3) intrinsic classification -/
  split_bijective : Function.Bijective 𝒟.split
  /-- (L4) exclusions meet their cause -/
  forbids_meets : ∀ r a, 𝒟.forbids r a → ¬ Disjoint (𝒟.csupp a) (𝒟.supp r)
  /-- (L5) issuance -/
  Q_eq : ∀ W ξ, 𝒟.Q W ξ = 𝒟.Qformula W ξ
  /-- (L6) the phase and `W` laws -/
  m_ge : 2 ≤ 𝒟.m
  Wp_sum : ∑ k, 𝒟.Wp k = 1
  W_mean : ∑ k, (𝒟.Wp k : ℂ) * 𝒟.Wv k = 1
  W_mom : ∀ b, 2 ≤ b → b ≤ Fintype.card (Finset 𝒟.Piece × Finset 𝒟.Name) →
    ∑ k, (𝒟.Wp k : ℂ) * 𝒟.Wv k ^ b = 0
  /-- (L7) the schedule expectation (R16) -/
  S_avg : ∀ ξ, ∑ s, (𝒟.schedLaw s : ℂ) • 𝒟.S s ξ = 𝒟.implicitSum ξ

/-- An abstract placement system: data with the hypotheses (L1)–(L7). -/
structure PlacementSystem (A : Type*) [CommRing A] [Algebra ℂ A] where
  data : PlacementData A
  laws : PlacementLaws data

/-! ### Proof of Lemma PD: decomposition into connected clusters and the combinatorial core -/

namespace PlacementData

variable {A : Type*} [CommRing A] [Algebra ℂ A] (𝒟 : PlacementData A)

theorem mem_clusterSupp {c : Finset 𝒟.Piece × Finset 𝒟.Name} {s : 𝒟.Site} :
    s ∈ 𝒟.clusterSupp c ↔ (∃ r ∈ c.1, s ∈ 𝒟.supp r) ∨ (∃ a ∈ c.2, s ∈ 𝒟.csupp a) := by
  simp [clusterSupp, Finset.mem_union, Finset.mem_biUnion]

theorem supp_subset_clusterSupp {c : Finset 𝒟.Piece × Finset 𝒟.Name} {r : 𝒟.Piece}
    (hr : r ∈ c.1) : 𝒟.supp r ⊆ 𝒟.clusterSupp c := fun _ hs =>
  (𝒟.mem_clusterSupp).2 (Or.inl ⟨r, hr, hs⟩)

theorem csupp_subset_clusterSupp {c : Finset 𝒟.Piece × Finset 𝒟.Name} {a : 𝒟.Name}
    (ha : a ∈ c.2) : 𝒟.csupp a ⊆ 𝒟.clusterSupp c := fun _ hs =>
  (𝒟.mem_clusterSupp).2 (Or.inr ⟨a, ha, hs⟩)

theorem clusterSupp_mono {c c' : Finset 𝒟.Piece × Finset 𝒟.Name} (h1 : c.1 ⊆ c'.1)
    (h2 : c.2 ⊆ c'.2) : 𝒟.clusterSupp c ⊆ 𝒟.clusterSupp c' := by
  intro s hs
  rcases (𝒟.mem_clusterSupp).1 hs with ⟨r, hr, h⟩ | ⟨a, ha, h⟩
  · exact (𝒟.mem_clusterSupp).2 (Or.inl ⟨r, h1 hr, h⟩)
  · exact (𝒟.mem_clusterSupp).2 (Or.inr ⟨a, h2 ha, h⟩)

/-- A decomposition of `(R, F)` into nonempty connected clusters with pairwise disjoint
supports. -/
def IsDecomp (p : Finset 𝒟.Piece × Finset 𝒟.Name)
    (𝔉 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)) : Prop :=
  (∀ c ∈ 𝔉, c ≠ (∅, ∅) ∧ 𝒟.IsConnected c) ∧
    (𝔉 : Set (Finset 𝒟.Piece × Finset 𝒟.Name)).Pairwise
      (fun c c' => Disjoint (𝒟.clusterSupp c) (𝒟.clusterSupp c')) ∧
    𝔉.biUnion Prod.fst = p.1 ∧ 𝔉.biUnion Prod.snd = p.2

theorem exists_decomp : ∀ (n : ℕ) (p : Finset 𝒟.Piece × Finset 𝒟.Name),
    p.1.card + p.2.card ≤ n → ∃ 𝔉, 𝒟.IsDecomp p 𝔉 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have h1 : p.1 = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 : p.2 = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨∅, by simp, by simp, by simp [h1], by simp [h2]⟩
  | succ n ih =>
    intro p hp
    by_cases h0 : p = (∅, ∅)
    · refine ⟨∅, by simp, by simp, by simp [h0], by simp [h0]⟩
    by_cases hc : 𝒟.IsConnected p
    · refine ⟨{p}, by simp [h0, hc], by simp, by simp, by simp⟩
    · simp only [IsConnected, not_forall, not_not] at hc
      obtain ⟨R₁, hR₁, F₁, hF₁, hne0, hne, hdisj⟩ := hc
      have hlt1 : R₁.card + F₁.card < p.1.card + p.2.card := by
        have a1 := Finset.card_le_card hR₁
        have a2 := Finset.card_le_card hF₁
        by_contra hge
        have e1 : R₁ = p.1 := Finset.eq_of_subset_of_card_le hR₁ (by omega)
        have e2 : F₁ = p.2 := Finset.eq_of_subset_of_card_le hF₁ (by omega)
        exact hne (by rw [e1, e2])
      have hlt2 : (p.1 \ R₁).card + (p.2 \ F₁).card < p.1.card + p.2.card := by
        rw [Finset.card_sdiff_of_subset hR₁, Finset.card_sdiff_of_subset hF₁]
        have a1 := Finset.card_le_card hR₁
        have a2 := Finset.card_le_card hF₁
        have : 0 < R₁.card + F₁.card := by
          by_contra h
          have e1 : R₁ = ∅ := Finset.card_eq_zero.1 (by omega)
          have e2 : F₁ = ∅ := Finset.card_eq_zero.1 (by omega)
          exact hne0 (by rw [e1, e2])
        omega
      obtain ⟨𝔉₁, h1a, h1b, h1c, h1d⟩ := ih (R₁, F₁) (by simp only; omega)
      obtain ⟨𝔉₂, h2a, h2b, h2c, h2d⟩ := ih (p.1 \ R₁, p.2 \ F₁) (by simp only; omega)
      refine ⟨𝔉₁ ∪ 𝔉₂, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_union.1 hc with h | h
        · exact h1a c h
        · exact h2a c h
      · have hsub1 : ∀ c ∈ 𝔉₁, 𝒟.clusterSupp c ⊆ 𝒟.clusterSupp (R₁, F₁) := by
          intro c hc
          refine 𝒟.clusterSupp_mono ?_ ?_
          · intro r hr; rw [← h1c]; exact Finset.mem_biUnion.2 ⟨c, hc, hr⟩
          · intro a ha; rw [← h1d]; exact Finset.mem_biUnion.2 ⟨c, hc, ha⟩
        have hsub2 : ∀ c ∈ 𝔉₂, 𝒟.clusterSupp c ⊆ 𝒟.clusterSupp (p.1 \ R₁, p.2 \ F₁) := by
          intro c hc
          refine 𝒟.clusterSupp_mono ?_ ?_
          · intro r hr
            have : r ∈ (p.1 \ R₁, p.2 \ F₁).1 := by rw [← h2c]; exact Finset.mem_biUnion.2 ⟨c, hc, hr⟩
            exact this
          · intro a ha
            have : a ∈ (p.1 \ R₁, p.2 \ F₁).2 := by rw [← h2d]; exact Finset.mem_biUnion.2 ⟨c, hc, ha⟩
            exact this
        intro c hc c' hc' hcc'
        rcases Finset.mem_coe.1 hc |> Finset.mem_union.1 with h | h <;>
          rcases Finset.mem_coe.1 hc' |> Finset.mem_union.1 with h' | h'
        · exact h1b h h' hcc'
        · exact (hdisj.mono (hsub1 c h) (hsub2 c' h'))
        · exact (hdisj.mono (hsub1 c' h') (hsub2 c h)).symm
        · exact h2b h h' hcc'
      · rw [Finset.union_biUnion, h1c, h2c]
        exact Finset.union_sdiff_of_subset hR₁
      · rw [Finset.union_biUnion, h1d, h2d]
        exact Finset.union_sdiff_of_subset hF₁


variable {𝒟}

theorem clusterSupp_nonempty (L : PlacementLaws 𝒟) {c : Finset 𝒟.Piece × Finset 𝒟.Name}
    (hc : c ≠ (∅, ∅)) : (𝒟.clusterSupp c).Nonempty := by
  by_cases h1 : c.1.Nonempty
  · obtain ⟨r, hr⟩ := h1
    obtain ⟨s, hs⟩ := L.supp_nonempty r
    exact ⟨s, 𝒟.supp_subset_clusterSupp hr hs⟩
  · have h2 : c.2.Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      by_contra h2
      rw [Finset.not_nonempty_iff_eq_empty] at h2
      exact hc (Prod.ext h1 h2)
    obtain ⟨a, ha⟩ := h2
    obtain ⟨s, hs⟩ := L.csupp_nonempty a
    exact ⟨s, 𝒟.csupp_subset_clusterSupp ha hs⟩

/-- In a decomposition, a piece of `p` whose support meets a block lies in that block. -/
theorem decomp_piece_mem {p : Finset 𝒟.Piece × Finset 𝒟.Name}
    {𝔊 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)} (h𝔊 : 𝒟.IsDecomp p 𝔊)
    {G : Finset 𝒟.Piece × Finset 𝒟.Name} (hG : G ∈ 𝔊) {r : 𝒟.Piece} (hr : r ∈ p.1)
    (hrG : ¬ Disjoint (𝒟.supp r) (𝒟.clusterSupp G)) : r ∈ G.1 := by
  rw [← h𝔊.2.2.1] at hr
  obtain ⟨G', hG', hrG'⟩ := Finset.mem_biUnion.1 hr
  by_cases h : G' = G
  · rw [← h]; exact hrG'
  · exact absurd ((h𝔊.2.1 hG' hG h).mono_left (𝒟.supp_subset_clusterSupp hrG')) hrG

theorem decomp_name_mem {p : Finset 𝒟.Piece × Finset 𝒟.Name}
    {𝔊 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)} (h𝔊 : 𝒟.IsDecomp p 𝔊)
    {G : Finset 𝒟.Piece × Finset 𝒟.Name} (hG : G ∈ 𝔊) {a : 𝒟.Name} (ha : a ∈ p.2)
    (haG : ¬ Disjoint (𝒟.csupp a) (𝒟.clusterSupp G)) : a ∈ G.2 := by
  rw [← h𝔊.2.2.2] at ha
  obtain ⟨G', hG', haG'⟩ := Finset.mem_biUnion.1 ha
  by_cases h : G' = G
  · rw [← h]; exact haG'
  · exact absurd ((h𝔊.2.1 hG' hG h).mono_left (𝒟.csupp_subset_clusterSupp haG')) haG

theorem decomp_block_le {p : Finset 𝒟.Piece × Finset 𝒟.Name}
    {𝔉 𝔊 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)} (h𝔉 : 𝒟.IsDecomp p 𝔉)
    (h𝔊 : 𝒟.IsDecomp p 𝔊) {B G : Finset 𝒟.Piece × Finset 𝒟.Name} (hB : B ∈ 𝔉) (hG : G ∈ 𝔊)
    (hBG : ¬ Disjoint (𝒟.clusterSupp B) (𝒟.clusterSupp G)) : B.1 ⊆ G.1 ∧ B.2 ⊆ G.2 := by
  have hBp1 : B.1 ⊆ p.1 := by
    intro r hr; rw [← h𝔉.2.2.1]; exact Finset.mem_biUnion.2 ⟨B, hB, hr⟩
  have hBp2 : B.2 ⊆ p.2 := by
    intro a ha; rw [← h𝔉.2.2.2]; exact Finset.mem_biUnion.2 ⟨B, hB, ha⟩
  set R₁ := B.1.filter (· ∈ G.1) with hR₁
  set F₁ := B.2.filter (· ∈ G.2) with hF₁
  by_contra hcon
  -- `(R₁, F₁)` is nonempty
  have hne0 : (R₁, F₁) ≠ (∅, ∅) := by
    obtain ⟨s, hsB, hsG⟩ := Finset.not_disjoint_iff.1 hBG
    intro h0
    have hR0 : R₁ = ∅ := (Prod.ext_iff.1 h0).1
    have hF0 : F₁ = ∅ := (Prod.ext_iff.1 h0).2
    rcases (𝒟.mem_clusterSupp).1 hsB with ⟨r, hr, hs⟩ | ⟨a, ha, hs⟩
    · have hrG : r ∈ G.1 := decomp_piece_mem h𝔊 hG (hBp1 hr)
        (Finset.not_disjoint_iff.2 ⟨s, hs, hsG⟩)
      have : r ∈ R₁ := Finset.mem_filter.2 ⟨hr, hrG⟩
      rw [hR0] at this; simp at this
    · have haG : a ∈ G.2 := decomp_name_mem h𝔊 hG (hBp2 ha)
        (Finset.not_disjoint_iff.2 ⟨s, hs, hsG⟩)
      have : a ∈ F₁ := Finset.mem_filter.2 ⟨ha, haG⟩
      rw [hF0] at this; simp at this
  have hneB : (R₁, F₁) ≠ B := by
    intro h
    apply hcon
    constructor
    · intro r hr
      have : r ∈ R₁ := by rw [show R₁ = B.1 from (Prod.ext_iff.1 h).1]; exact hr
      exact (Finset.mem_filter.1 this).2
    · intro a ha
      have : a ∈ F₁ := by rw [show F₁ = B.2 from (Prod.ext_iff.1 h).2]; exact ha
      exact (Finset.mem_filter.1 this).2
  have hconn := (h𝔉.1 B hB).2 R₁ (Finset.filter_subset _ _) F₁ (Finset.filter_subset _ _)
    hne0 hneB
  apply hconn
  -- the part in `G` and the part outside `G` have disjoint supports
  have h1 : 𝒟.clusterSupp (R₁, F₁) ⊆ 𝒟.clusterSupp G :=
    𝒟.clusterSupp_mono (fun r hr => (Finset.mem_filter.1 hr).2)
      (fun a ha => (Finset.mem_filter.1 ha).2)
  refine Finset.disjoint_of_subset_left h1 ?_
  rw [Finset.disjoint_left]
  intro s hsG hs
  rcases (𝒟.mem_clusterSupp).1 hs with ⟨r, hr, hsr⟩ | ⟨a, ha, hsa⟩
  · have hr' := Finset.mem_sdiff.1 hr
    have hrG : r ∈ G.1 := decomp_piece_mem h𝔊 hG (hBp1 hr'.1)
      (Finset.not_disjoint_iff.2 ⟨s, hsr, hsG⟩)
    exact hr'.2 (Finset.mem_filter.2 ⟨hr'.1, hrG⟩)
  · have ha' := Finset.mem_sdiff.1 ha
    have haG : a ∈ G.2 := decomp_name_mem h𝔊 hG (hBp2 ha'.1)
      (Finset.not_disjoint_iff.2 ⟨s, hsa, hsG⟩)
    exact ha'.2 (Finset.mem_filter.2 ⟨ha'.1, haG⟩)

theorem decomp_subset (L : PlacementLaws 𝒟) {p : Finset 𝒟.Piece × Finset 𝒟.Name}
    {𝔉 𝔊 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)} (h𝔉 : 𝒟.IsDecomp p 𝔉)
    (h𝔊 : 𝒟.IsDecomp p 𝔊) : 𝔉 ⊆ 𝔊 := by
  intro B hB
  obtain ⟨s, hs⟩ := clusterSupp_nonempty L (h𝔉.1 B hB).1
  -- a block of `𝔊` meeting `B`
  obtain ⟨G, hG, hsG⟩ : ∃ G ∈ 𝔊, s ∈ 𝒟.clusterSupp G := by
    rcases (𝒟.mem_clusterSupp).1 hs with ⟨r, hr, hsr⟩ | ⟨a, ha, hsa⟩
    · have : r ∈ p.1 := by rw [← h𝔉.2.2.1]; exact Finset.mem_biUnion.2 ⟨B, hB, hr⟩
      rw [← h𝔊.2.2.1] at this
      obtain ⟨G, hG, hrG⟩ := Finset.mem_biUnion.1 this
      exact ⟨G, hG, 𝒟.supp_subset_clusterSupp hrG hsr⟩
    · have : a ∈ p.2 := by rw [← h𝔉.2.2.2]; exact Finset.mem_biUnion.2 ⟨B, hB, ha⟩
      rw [← h𝔊.2.2.2] at this
      obtain ⟨G, hG, haG⟩ := Finset.mem_biUnion.1 this
      exact ⟨G, hG, 𝒟.csupp_subset_clusterSupp haG hsa⟩
  have hBG : ¬ Disjoint (𝒟.clusterSupp B) (𝒟.clusterSupp G) :=
    Finset.not_disjoint_iff.2 ⟨s, hs, hsG⟩
  obtain ⟨h1, h2⟩ := decomp_block_le h𝔉 h𝔊 hB hG hBG
  obtain ⟨h3, h4⟩ := decomp_block_le h𝔊 h𝔉 hG hB (fun h => hBG h.symm)
  have : B = G := Prod.ext (Finset.Subset.antisymm h1 h3) (Finset.Subset.antisymm h2 h4)
  rw [this]; exact hG

theorem decomp_unique (L : PlacementLaws 𝒟) {p : Finset 𝒟.Piece × Finset 𝒟.Name}
    {𝔉 𝔊 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)} (h𝔉 : 𝒟.IsDecomp p 𝔉)
    (h𝔊 : 𝒟.IsDecomp p 𝔊) : 𝔉 = 𝔊 :=
  Finset.Subset.antisymm (decomp_subset L h𝔉 h𝔊) (decomp_subset L h𝔊 h𝔉)

/-! ### Families of pairwise support-disjoint clusters -/

theorem suppDisjoint_biUnion {c : Finset 𝒟.Piece × Finset 𝒟.Name}
    {𝔉 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)}
    (h : ∀ c' ∈ 𝔉, Disjoint (𝒟.clusterSupp c) (𝒟.clusterSupp c')) :
    𝒟.SuppDisjoint c.1 (𝔉.biUnion Prod.fst) := by
  intro r hr r' hr'
  obtain ⟨c', hc', hr'c'⟩ := Finset.mem_biUnion.1 hr'
  exact ((h c' hc').mono_left (𝒟.supp_subset_clusterSupp hr)).mono_right
    (𝒟.supp_subset_clusterSupp hr'c')

theorem wrec_biUnion (L : PlacementLaws 𝒟) (𝔉 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name))
    (h : (𝔉 : Set (Finset 𝒟.Piece × Finset 𝒟.Name)).Pairwise
      (fun c c' => Disjoint (𝒟.clusterSupp c) (𝒟.clusterSupp c'))) :
    𝒟.wrec (𝔉.biUnion Prod.fst) = ∏ c ∈ 𝔉, 𝒟.wrec c.1 := by
  classical
  induction 𝔉 using Finset.induction_on with
  | empty => simp [L.wrec_empty]
  | insert c 𝔉 hc ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at h
    rw [Finset.biUnion_insert, Finset.prod_insert hc,
      L.wrec_union _ _ (suppDisjoint_biUnion fun c' hc' =>
        h.2 c' (Finset.mem_coe.2 hc') (fun he => hc (he ▸ hc')) |>.1), ih h.1]

theorem valid_biUnion (L : PlacementLaws 𝒟) (𝔉 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name))
    (h : (𝔉 : Set (Finset 𝒟.Piece × Finset 𝒟.Name)).Pairwise
      (fun c c' => Disjoint (𝒟.clusterSupp c) (𝒟.clusterSupp c'))) :
    𝒟.valid (𝔉.biUnion Prod.fst) ↔ ∀ c ∈ 𝔉, 𝒟.valid c.1 := by
  classical
  induction 𝔉 using Finset.induction_on with
  | empty => simp [L.valid_empty]
  | insert c 𝔉 hc ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at h
    rw [Finset.biUnion_insert,
      L.valid_union _ _ (suppDisjoint_biUnion fun c' hc' =>
        h.2 c' (Finset.mem_coe.2 hc') (fun he => hc (he ▸ hc')) |>.1), ih h.1,
      Finset.forall_mem_insert]

theorem pairwiseDisjoint_snd (L : PlacementLaws 𝒟) {𝔉 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)}
    (h : (𝔉 : Set (Finset 𝒟.Piece × Finset 𝒟.Name)).Pairwise
      (fun c c' => Disjoint (𝒟.clusterSupp c) (𝒟.clusterSupp c'))) :
    (𝔉 : Set (Finset 𝒟.Piece × Finset 𝒟.Name)).PairwiseDisjoint Prod.snd := by
  intro c hc c' hc' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨s, hs⟩ := L.csupp_nonempty a
  exact Finset.disjoint_left.1 (h hc hc' hne) (𝒟.csupp_subset_clusterSupp ha hs)
    (𝒟.csupp_subset_clusterSupp ha' hs)


theorem mem_candidates {c : Finset 𝒟.Piece × Finset 𝒟.Name} :
    c ∈ 𝒟.candidates ↔ 𝒟.IsCandidate c := by
  classical
  simp [candidates]

open Classical in
/-- The admissible families of (L5)-clusters: pairwise support-disjoint sets of candidates. -/
noncomputable def fams (𝒟 : PlacementData A) :
    Finset (Finset (Finset 𝒟.Piece × Finset 𝒟.Name)) :=
  Finset.univ.filter (fun 𝔉 => (𝔉 : Set (Finset 𝒟.Piece × Finset 𝒟.Name)).Pairwise
    (fun c c' => Disjoint (𝒟.clusterSupp c) (𝒟.clusterSupp c')) ∧ 𝔉 ⊆ 𝒟.candidates)

theorem mem_fams {𝔉 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)} :
    𝔉 ∈ 𝒟.fams ↔ (𝔉 : Set (Finset 𝒟.Piece × Finset 𝒟.Name)).Pairwise
      (fun c c' => Disjoint (𝒟.clusterSupp c) (𝒟.clusterSupp c')) ∧ 𝔉 ⊆ 𝒟.candidates := by
  classical
  simp [fams]

theorem fam_isDecomp {𝔉 : Finset (Finset 𝒟.Piece × Finset 𝒟.Name)} (h𝔉 : 𝔉 ∈ 𝒟.fams) :
    𝒟.IsDecomp (𝔉.biUnion Prod.fst, 𝔉.biUnion Prod.snd) 𝔉 := by
  rw [mem_fams] at h𝔉
  refine ⟨fun c hc => ?_, h𝔉.1, rfl, rfl⟩
  have := mem_candidates.1 (h𝔉.2 hc)
  exact ⟨this.1, this.2.1⟩

theorem Forb_mono {R R' : Finset 𝒟.Piece} (h : R ⊆ R') {a : 𝒟.Name} (ha : 𝒟.Forb R a) :
    𝒟.Forb R' a := by
  rcases ha with h1 | ⟨r, hr, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨r, h hr, h2⟩

/-- The pairs `(R, F)` with `F` padded-disjoint that are unions of admissible families are exactly
those with `valid R`, `F` padded-disjoint and every member of `F` forbidden by `R`. -/
theorem image_fams_iff (L : PlacementLaws 𝒟) (q : Finset 𝒟.Piece × Finset 𝒟.Name) :
    (∃ 𝔉 ∈ 𝒟.fams, (𝔉.biUnion Prod.fst, 𝔉.biUnion Prod.snd) = q) ∧ 𝒟.PadDisjoint q.2 ↔
      𝒟.valid q.1 ∧ 𝒟.PadDisjoint q.2 ∧ ∀ a ∈ q.2, 𝒟.Forb q.1 a := by
  constructor
  · rintro ⟨⟨𝔉, h𝔉, rfl⟩, hpd⟩
    have h𝔉' := mem_fams.1 h𝔉
    refine ⟨(valid_biUnion L 𝔉 h𝔉'.1).2 fun c hc => (mem_candidates.1 (h𝔉'.2 hc)).2.2.1, hpd,
      fun a ha => ?_⟩
    obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.1 ha
    have hcand := mem_candidates.1 (h𝔉'.2 hc)
    exact Forb_mono (fun r hr => Finset.mem_biUnion.2 ⟨c, hc, hr⟩) (hcand.2.2.2.2 a hac)
  · rintro ⟨hval, hpd, hforb⟩
    refine ⟨?_, hpd⟩
    obtain ⟨𝔉, h𝔉⟩ := 𝒟.exists_decomp _ q le_rfl
    refine ⟨𝔉, mem_fams.2 ⟨h𝔉.2.1, fun c hc => ?_⟩, by rw [h𝔉.2.2.1, h𝔉.2.2.2]⟩
    rw [mem_candidates]
    have hc1 : c.1 ⊆ q.1 := by
      intro r hr; rw [← h𝔉.2.2.1]; exact Finset.mem_biUnion.2 ⟨c, hc, hr⟩
    have hc2 : c.2 ⊆ q.2 := by
      intro a ha; rw [← h𝔉.2.2.2]; exact Finset.mem_biUnion.2 ⟨c, hc, ha⟩
    refine ⟨(h𝔉.1 c hc).1, (h𝔉.1 c hc).2, ?_, hpd.mono (Finset.coe_subset.2 hc2), ?_⟩
    · rw [← h𝔉.2.2.1] at hval
      exact (valid_biUnion L 𝔉 h𝔉.2.1).1 hval c hc
    · intro a ha
      rcases hforb a (hc2 ha) with hp | ⟨r, hr, hra⟩
      · exact Or.inl hp
      · refine Or.inr ⟨r, ?_, hra⟩
        rw [← h𝔉.2.2.1] at hr
        obtain ⟨c', hc', hrc'⟩ := Finset.mem_biUnion.1 hr
        by_cases hcc : c' = c
        · rw [← hcc]; exact hrc'
        · exfalso
          apply L.forbids_meets r a hra
          exact ((h𝔉.2.1 hc hc' (Ne.symm hcc)).mono_left
            (𝒟.csupp_subset_clusterSupp ha)).mono_right (𝒟.supp_subset_clusterSupp hrc')

open Classical in
/-- **The combinatorial core of PD** (W-D §3.1 Steps 2–3): summing the name-phase averages over the
admissible families and the padded-disjoint implicit lists gives the valid placements. -/
theorem core_identity (L : PlacementLaws 𝒟) :
    ∑ 𝔉 ∈ 𝒟.fams, ∑ D ∈ (Finset.univ : Finset (Finset 𝒟.Name)).filter 𝒟.PadDisjoint,
      𝒟.wrec (𝔉.biUnion Prod.fst) * (∏ a ∈ D, 𝒟.xImp a) *
        algebraMap ℂ A (if 𝔉.biUnion Prod.snd ⊆ D then
          (-1 : ℂ) ^ (𝔉.biUnion Prod.snd).card else 0) =
    ∑ 𝔭 ∈ Finset.univ.filter 𝒟.PValid, 𝒟.wPl 𝔭 := by
  set g : Finset 𝒟.Piece × Finset 𝒟.Name → A := fun q =>
    ∑ D ∈ (Finset.univ : Finset (Finset 𝒟.Name)).filter 𝒟.PadDisjoint,
      𝒟.wrec q.1 * (∏ a ∈ D, 𝒟.xImp a) *
        algebraMap ℂ A (if q.2 ⊆ D then (-1 : ℂ) ^ q.2.card else 0) with hg
  set Φ : Finset (Finset 𝒟.Piece × Finset 𝒟.Name) → Finset 𝒟.Piece × Finset 𝒟.Name :=
    fun 𝔉 => (𝔉.biUnion Prod.fst, 𝔉.biUnion Prod.snd) with hΦ
  change ∑ 𝔉 ∈ 𝒟.fams, g (Φ 𝔉) = _
  -- Step 1: the union map is injective on admissible families
  rw [← Finset.sum_image (fun 𝔉 h𝔉 𝔊 h𝔊 he =>
    decomp_unique L (fam_isDecomp h𝔉) (by
      have h := fam_isDecomp h𝔊
      have he' : (𝔉.biUnion Prod.fst, 𝔉.biUnion Prod.snd) =
          (𝔊.biUnion Prod.fst, 𝔊.biUnion Prod.snd) := he
      rw [he']; exact h))]
  -- Step 2: only padded-disjoint `F` contribute; identify the image
  have hg0 : ∀ q, ¬ 𝒟.PadDisjoint q.2 → g q = 0 := by
    intro q hq
    refine Finset.sum_eq_zero fun D hD => ?_
    rw [if_neg, map_zero, mul_zero]
    intro hsub
    exact hq ((Finset.mem_filter.1 hD).2.mono (Finset.coe_subset.2 hsub))
  rw [← Finset.sum_filter_of_ne (p := fun q => 𝒟.PadDisjoint q.2)
    (fun q _ hq => by_contra fun h => hq (hg0 q h))]
  have hset : (𝒟.fams.image Φ).filter (fun q => 𝒟.PadDisjoint q.2) =
      Finset.univ.filter (fun q => 𝒟.valid q.1 ∧ 𝒟.PadDisjoint q.2 ∧ ∀ a ∈ q.2, 𝒟.Forb q.1 a) := by
    ext q
    rw [Finset.mem_filter, Finset.mem_image, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact image_fams_iff L q
  rw [hset]
  -- Step 3: inclusion–exclusion over the forbidden names
  have hinner : ∀ (R : Finset 𝒟.Piece) (D : Finset 𝒟.Name), 𝒟.PadDisjoint D →
      ∑ F : Finset 𝒟.Name, (if 𝒟.PadDisjoint F ∧ ∀ a ∈ F, 𝒟.Forb R a then
        (if F ⊆ D then (-1 : ℂ) ^ F.card else 0) else 0) =
      if ∀ a ∈ D, ¬ 𝒟.Forb R a then 1 else 0 := by
    intro R D hD
    rw [← Finset.sum_subset (Finset.subset_univ (D.filter (𝒟.Forb R)).powerset)]
    · rw [Finset.sum_congr rfl (g := fun F => (-1 : ℂ) ^ F.card)]
      · have h := Finset.sum_powerset_neg_one_pow_card (x := D.filter (𝒟.Forb R))
        have hc : ∑ m ∈ (D.filter (𝒟.Forb R)).powerset, (-1 : ℂ) ^ m.card =
            ((if D.filter (𝒟.Forb R) = ∅ then 1 else 0 : ℤ) : ℂ) := by
          rw [← h]; push_cast; rfl
        rw [hc]
        by_cases h0 : ∀ a ∈ D, ¬ 𝒟.Forb R a
        · rw [if_pos h0, if_pos (Finset.filter_eq_empty_iff.2 h0)]; simp
        · rw [if_neg h0, if_neg (fun he => h0 (Finset.filter_eq_empty_iff.1 he))]; simp
      · intro F hF
        rw [Finset.mem_powerset] at hF
        have hFD : F ⊆ D := hF.trans (Finset.filter_subset _ _)
        rw [if_pos ⟨hD.mono (Finset.coe_subset.2 hFD),
          fun a ha => (Finset.mem_filter.1 (hF ha)).2⟩, if_pos hFD]
    · intro F _ hF
      rw [Finset.mem_powerset] at hF
      by_cases h1 : 𝒟.PadDisjoint F ∧ ∀ a ∈ F, 𝒟.Forb R a
      · rw [if_pos h1]
        by_cases h2 : F ⊆ D
        · exact absurd (fun a ha => Finset.mem_filter.2 ⟨h2 ha, h1.2 a ha⟩) hF
        · rw [if_neg h2]
      · rw [if_neg h1]
  -- Step 4: the right side through the split bijection
  have hRHS : ∑ 𝔭 ∈ Finset.univ.filter 𝒟.PValid, 𝒟.wPl 𝔭 =
      ∑ q : Finset 𝒟.Piece × Finset 𝒟.Name,
        if 𝒟.valid q.1 ∧ 𝒟.PadDisjoint q.2 ∧ ∀ a ∈ q.2, ¬ 𝒟.Forb q.1 a then
          𝒟.wrec q.1 * ∏ a ∈ q.2, 𝒟.xImp a else 0 := by
    rw [Finset.sum_filter, ← L.split_bijective.sum_comp]
    refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    rw [L.wPl_split 𝔭]
    exact if_congr (L.pvalid_iff 𝔭) rfl rfl
  rw [hRHS, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [hg]
  -- swap `F` and `D`
  by_cases hv : 𝒟.valid R
  · have lhs_eq : ∀ F : Finset 𝒟.Name,
        (if 𝒟.valid R ∧ 𝒟.PadDisjoint F ∧ ∀ a ∈ F, 𝒟.Forb R a then
          ∑ D ∈ (Finset.univ : Finset (Finset 𝒟.Name)).filter 𝒟.PadDisjoint,
            (𝒟.wrec R * ∏ a ∈ D, 𝒟.xImp a) *
              algebraMap ℂ A (if F ⊆ D then (-1 : ℂ) ^ F.card else 0) else 0) =
        ∑ D ∈ (Finset.univ : Finset (Finset 𝒟.Name)).filter 𝒟.PadDisjoint,
          (𝒟.wrec R * ∏ a ∈ D, 𝒟.xImp a) *
            algebraMap ℂ A (if 𝒟.PadDisjoint F ∧ ∀ a ∈ F, 𝒟.Forb R a then
              (if F ⊆ D then (-1 : ℂ) ^ F.card else 0) else 0) := by
      intro F
      by_cases h : 𝒟.PadDisjoint F ∧ ∀ a ∈ F, 𝒟.Forb R a
      · rw [if_pos ⟨hv, h⟩]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [if_pos h]
      · rw [if_neg (fun h' => h h'.2)]
        symm
        refine Finset.sum_eq_zero fun D _ => ?_
        rw [if_neg h, map_zero, mul_zero]
    rw [Finset.sum_congr rfl fun F _ => lhs_eq F, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hD : 𝒟.PadDisjoint D
    · rw [if_pos hD, ← Finset.mul_sum, ← map_sum, hinner R D hD]
      by_cases h0 : ∀ a ∈ D, ¬ 𝒟.Forb R a
      · rw [if_pos h0, if_pos ⟨hv, hD, h0⟩, map_one, mul_one]
      · rw [if_neg h0, if_neg (fun h => h0 h.2.2), map_zero, mul_zero]
    · rw [if_neg hD, if_neg (fun h => hD h.2.1)]
  · rw [Finset.sum_eq_zero (fun F _ => if_neg (fun h => hv h.1)),
      Finset.sum_eq_zero (fun D _ => if_neg (fun h => hv h.1))]

end PlacementData

open Classical in
/-- **Lemma PD (packet decomposition)** (`WD-geometry.md` §2.3, proof §3.1; `proof/packets.md`
§§2, 5; used for (R24), `proof/readout.md:109–114`; design §2.8 RD3, §3 FT-8): under (L1)–(L7),
averaging `Q · S` over the `W` phases, the name phases and the schedule gives the sum of the
weights of the valid placements: `E_{W,ξ,sched}[Q·S] = ∑_{𝔭 valid} w(𝔭)`. -/
theorem PlacementSystem.packet_decomposition {A : Type*} [CommRing A] [Algebra ℂ A]
    (𝒮 : PlacementSystem A) :
    ∑ κ : 𝒮.data.Site → Fin 𝒮.data.WK, ∑ k : 𝒮.data.Name → Fin 𝒮.data.m, ∑ s : 𝒮.data.Sched,
      ((∏ y, (𝒮.data.Wp (κ y) : ℂ)) * ((𝒮.data.m : ℂ)⁻¹ ^ Fintype.card 𝒮.data.Name) *
          (𝒮.data.schedLaw s : ℂ)) •
        (𝒮.data.Q (fun y => 𝒮.data.Wv (κ y)) (fun a => unitRoot 𝒮.data.m (k a)) *
          𝒮.data.S s (fun a => unitRoot 𝒮.data.m (k a))) =
      ∑ 𝔭 ∈ Finset.univ.filter 𝒮.data.PValid, 𝒮.data.wPl 𝔭 := by
  obtain ⟨𝒟, L⟩ := 𝒮
  dsimp only
  rw [← PlacementData.core_identity L]
  set M : ℂ := (𝒟.m : ℂ)⁻¹ ^ Fintype.card 𝒟.Name with hM
  -- the weights of the `W`-average, cluster by cluster
  set wt : (𝒟.Name → ℂ) → Finset 𝒟.Piece × Finset 𝒟.Name → A := fun ξ c =>
    if c ∈ 𝒟.candidates then 𝒟.clusterWeight c ξ else 0 with hwt
  set PDf : Finset (Finset (Finset 𝒟.Piece × Finset 𝒟.Name)) :=
    (Finset.univ : Finset (Finset (Finset 𝒟.Piece × Finset 𝒟.Name))).filter
      (fun 𝔉 => (↑𝔉 : Set (Finset 𝒟.Piece × Finset 𝒟.Name)).Pairwise
        fun c c' => Disjoint (𝒟.clusterSupp c) (𝒟.clusterSupp c')) with hPDf
  -- Step A: factor each `k`-term
  have hk : ∀ k : 𝒟.Name → Fin 𝒟.m,
      ∑ κ : 𝒟.Site → Fin 𝒟.WK, ∑ s : 𝒟.Sched,
        ((∏ y, (𝒟.Wp (κ y) : ℂ)) * M * (𝒟.schedLaw s : ℂ)) •
          (𝒟.Q (fun y => 𝒟.Wv (κ y)) (fun a => unitRoot 𝒟.m (k a)) *
            𝒟.S s (fun a => unitRoot 𝒟.m (k a))) =
      M • ((∑ 𝔉 ∈ PDf, ∏ c ∈ 𝔉, wt (fun a => unitRoot 𝒟.m (k a)) c) *
        𝒟.implicitSum (fun a => unitRoot 𝒟.m (k a))) := by
    intro k
    set ξ : 𝒟.Name → ℂ := fun a => unitRoot 𝒟.m (k a) with hξ
    have hS := L.S_avg ξ
    have hW : ∑ κ : 𝒟.Site → Fin 𝒟.WK, (∏ y, (𝒟.Wp (κ y) : ℂ)) • 𝒟.Q (fun y => 𝒟.Wv (κ y)) ξ =
        ∑ 𝔉 ∈ PDf, ∏ c ∈ 𝔉, wt ξ c := by
      have hQ : ∀ κ : 𝒟.Site → Fin 𝒟.WK, 𝒟.Q (fun y => 𝒟.Wv (κ y)) ξ =
          ∏ c, (1 + wt ξ c * ∏ x ∈ 𝒟.clusterSupp c, algebraMap ℂ A (𝒟.Wv (κ x))) := by
        intro κ
        rw [L.Q_eq, PlacementData.Qformula]
        rw [← Finset.univ_inter 𝒟.candidates, ← Finset.prod_ite_mem]
        refine Finset.prod_congr rfl fun c _ => ?_
        simp only [hwt]
        split_ifs <;> simp
      simp_rw [hQ]
      exact W_disjoint_families 𝒟.clusterSupp (wt ξ) 𝒟.Wp 𝒟.Wv L.Wp_sum L.W_mean L.W_mom
    rw [← hS, ← hW, Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [Finset.sum_comm]
  simp_rw [hk]
  -- Step B: the name-phase average of one (family, implicit list) term
  have hterm : ∀ 𝔉 ∈ PDf, ∀ D : Finset 𝒟.Name,
      ∑ k : 𝒟.Name → Fin 𝒟.m, M • ((∏ c ∈ 𝔉, wt (fun a => unitRoot 𝒟.m (k a)) c) *
        ∏ a ∈ D, 𝒟.xImp a * (1 + algebraMap ℂ A (unitRoot 𝒟.m (k a)))) =
      if 𝔉 ⊆ 𝒟.candidates then 𝒟.wrec (𝔉.biUnion Prod.fst) * (∏ a ∈ D, 𝒟.xImp a) *
        algebraMap ℂ A (if 𝔉.biUnion Prod.snd ⊆ D then
          (-1 : ℂ) ^ (𝔉.biUnion Prod.snd).card else 0) else 0 := by
    intro 𝔉 h𝔉 D
    have hpw := (Finset.mem_filter.1 h𝔉).2
    by_cases hc : 𝔉 ⊆ 𝒟.candidates
    · rw [if_pos hc]
      have e1 : ∀ k : 𝒟.Name → Fin 𝒟.m, ∏ c ∈ 𝔉, wt (fun a => unitRoot 𝒟.m (k a)) c =
          𝒟.wrec (𝔉.biUnion Prod.fst) * algebraMap ℂ A
            (∏ a ∈ 𝔉.biUnion Prod.snd, -(starRingEnd ℂ) (unitRoot 𝒟.m (k a))) := by
        intro k
        rw [Finset.prod_congr rfl (fun c hc' => if_pos (hc hc'))]
        simp only [PlacementData.clusterWeight]
        rw [map_prod]
        simp only [map_neg]
        rw [Finset.prod_mul_distrib, ← PlacementData.wrec_biUnion L 𝔉 hpw,
          Finset.prod_biUnion (PlacementData.pairwiseDisjoint_snd L hpw)]
      have e2 : ∀ k : 𝒟.Name → Fin 𝒟.m,
          ∏ a ∈ D, 𝒟.xImp a * (1 + algebraMap ℂ A (unitRoot 𝒟.m (k a))) =
            (∏ a ∈ D, 𝒟.xImp a) * algebraMap ℂ A (∏ a ∈ D, (1 + unitRoot 𝒟.m (k a))) := by
        intro k
        rw [Finset.prod_mul_distrib, map_prod]
        simp only [map_add, map_one]
      have e3 : ∀ k : 𝒟.Name → Fin 𝒟.m,
          M • ((∏ c ∈ 𝔉, wt (fun a => unitRoot 𝒟.m (k a)) c) *
            ∏ a ∈ D, 𝒟.xImp a * (1 + algebraMap ℂ A (unitRoot 𝒟.m (k a)))) =
          𝒟.wrec (𝔉.biUnion Prod.fst) * (∏ a ∈ D, 𝒟.xImp a) * algebraMap ℂ A
            (M * ((∏ a ∈ D, (1 + unitRoot 𝒟.m (k a))) *
              ∏ a ∈ 𝔉.biUnion Prod.snd, -(starRingEnd ℂ) (unitRoot 𝒟.m (k a)))) := by
        intro k
        rw [e1, e2, Algebra.smul_def]
        simp only [map_mul]
        ring
      simp_rw [e3]
      rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum,
        name_phase_identity 𝒟.m L.m_ge D (𝔉.biUnion Prod.snd)]
    · rw [if_neg hc]
      obtain ⟨c, hc𝔉, hcnot⟩ := Finset.not_subset.1 hc
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.prod_eq_zero hc𝔉 (if_neg hcnot), zero_mul, smul_zero]
  -- Step C: expand, exchange the sums and keep the admissible families
  simp only [PlacementData.implicitSum, Finset.sum_mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun 𝔉 _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_congr rfl fun 𝔉 h𝔉 => Finset.sum_congr rfl fun D _ => hterm 𝔉 h𝔉 D]
  have hfams : 𝒟.fams = PDf.filter (fun 𝔉 => 𝔉 ⊆ 𝒟.candidates) := by
    ext 𝔉
    rw [PlacementData.mem_fams, hPDf, Finset.filter_filter, Finset.mem_filter]
    simp
  rw [hfams, Finset.sum_filter (s := PDf)]
  refine Finset.sum_congr rfl fun 𝔉 _ => ?_
  split_ifs with hc
  · rfl
  · exact Finset.sum_eq_zero fun D _ => rfl

end CritFPTAS.AH
