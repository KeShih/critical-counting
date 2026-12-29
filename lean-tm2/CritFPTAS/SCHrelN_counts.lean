import CritFPTAS.SCHrelN_g3Un_counted
import CritFPTAS.SCHrelN_g3Sh_counted

/-!
# schrel nodes `g3un_count`, `g3sh_count` (the counting halves of the (G3) first bound)

Frozen statements: `lean/CritFPTAS/SCHrelNodes.lean`, theorems `CritFPTAS.SC.Hrel.g3un_count` and
`CritFPTAS.SC.Hrel.g3sh_count` (frozen v2; v1 sha256 `00f6ae21…cb8c`).  Proved here as
`CritFPTAS.SC.Hrel.N.g3un_count`, `N.g3sh_count` with the verbatim v2 types; they use the proved nodes
`N.g3Un_counted`, `N.g3Sh_counted`.  (v2, statement review v1 P7: the unused v1 premise `hinj` of
`g3sh_count` is dropped; the proof body is unchanged.)

Source: `geometry.md:42`: "Indeed (N1) bounds the first sum after fixing the split locations.
Discarded lengths have bounded mass relative to the retained prefixes and the connector costs a
bounded factor. For the shifted test fix the initial natural length on the arriving side. Its end is
an injective translate of the issuer. … Allowing all the bounded offshoots at their nominal masses
costs only a constant. This proves the first bound uniformly in the shift."

## Proof (one Fubini step, `pair_swap_le`)

Index the routes by tuples `u = ((p, c, q), (A, B), π)` with `π` a summand of
`Tlen (A, B) (p + c + q)` (test 1; `((n, p, q), (A, B), π)` with `Tlen (A, B) (p + q)` for test 2).
* Every pair passing the test is covered by one tuple (`g3Un_counted`, `g3Sh_counted`): the
  pair's indicator is at most `Σ_u g₁(u, x) g₂(u, y)`, where `g₁`, `g₂` test that the arriving
  arm extends the retained prefix of `π` and that the receiver carries the other retained prefix
  (test 2: sits at the target position).
* Fubini: the pair mass is at most `Σ_u (Σ_x μ₁ g₁)(Σ_y μ₂ g₂)`.
* H-ext (H-piv) bounds the two factors by `C₁ d^{−p}` and `C₂ d^{−q}` (`C₂`); since `π` has
  `p + c + q` edges (`p + q`) this is at most `C₁ C₂ d^D · d^{−|π|}` ("the connector costs a bounded
  factor"; the offshoot likewise).
* Summing `d^{−|π|}` over the tuples gives `Σ pairLen`; (N1a) (`n1a_path`) gives
  `pairLen m ≤ (1+m)² Z`; the length sums give `(D+1)^3 (1+r+s)^4`.
-/

namespace CritFPTAS.SC.Hrel.N

open Finset
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

variable {V : Type} [DecidableEq V]

/-- **Fubini for pair masses**: if each pair indicator is covered by a sum over tuples of products,
the pair mass is at most the sum over tuples of the products of the marginal masses. -/
theorem pair_swap_le {ι κ τ : Type*} [Fintype ι] [Fintype κ] (S : Finset τ) (μ₁ : ι → ℝ)
    (μ₂ : κ → ℝ) (hμ₁ : ∀ x, 0 ≤ μ₁ x) (hμ₂ : ∀ y, 0 ≤ μ₂ y) (f : ι → κ → ℝ) (g₁ : τ → ι → ℝ)
    (g₂ : τ → κ → ℝ) (hf : ∀ x y, f x y ≤ ∑ t ∈ S, g₁ t x * g₂ t y) (w : τ → ℝ)
    (hw : ∀ t ∈ S, (∑ x, μ₁ x * g₁ t x) * (∑ y, μ₂ y * g₂ t y) ≤ w t) :
    ∑ x, ∑ y, μ₁ x * μ₂ y * f x y ≤ ∑ t ∈ S, w t := by
  calc ∑ x, ∑ y, μ₁ x * μ₂ y * f x y
      ≤ ∑ x, ∑ y, μ₁ x * μ₂ y * ∑ t ∈ S, g₁ t x * g₂ t y :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hf x y) (mul_nonneg (hμ₁ x) (hμ₂ y))
    _ = ∑ t ∈ S, (∑ x, μ₁ x * g₁ t x) * (∑ y, μ₂ y * g₂ t y) := by
        have e1 : ∀ x y, μ₁ x * μ₂ y * ∑ t ∈ S, g₁ t x * g₂ t y =
            ∑ t ∈ S, (μ₁ x * g₁ t x) * (μ₂ y * g₂ t y) := fun x y => by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
        simp_rw [e1]
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
        exact sum_congr rfl fun t _ => (sum_mul_sum _ _ _ _).symm
    _ ≤ ∑ t ∈ S, w t := sum_le_sum hw

/-- The summands of `Tlen P A B m` as a finset. -/
noncomputable def cntRS [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V)
    (A B : SCPathCount.Label V) (m : ℕ) : Finset (List V) :=
  match SCPathCount.img P A, SCPathCount.img P B with
  | some x, some y =>
      (Walks.pl G x y).filter (fun π => π.length = m + 1 ∧ π ≠ SCPathCount.natRoute P A B)
  | _, _ => ∅

theorem cntRS_tlen [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V)
    (A B : SCPathCount.Label V) (m : ℕ) :
    SCPathCount.Tlen G d P A B m = ∑ π ∈ cntRS G P A B m, Walks.wd d π := by
  unfold SCPathCount.Tlen cntRS
  cases SCPathCount.img P A <;> cases SCPathCount.img P B <;> simp

theorem cntRS_length [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {P : List V}
    {A B : SCPathCount.Label V} {m : ℕ} {π : List V} (h : π ∈ cntRS G P A B m) :
    π.length = m + 1 := by
  unfold cntRS at h
  cases hA : SCPathCount.img P A <;> cases hB : SCPathCount.img P B <;> simp_all

/-- A `CoreCounted` route is a summand of `cntRS`. -/
theorem cntRS_of_counted [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {P : List V}
    {n a b : ℕ} {π : List V} (h : CoreCounted G P n a b π) : π ∈ cntRS G P (a, none) (b, none) n := by
  obtain ⟨-, -, x, y, hx, hy, hπ⟩ := h
  unfold cntRS
  rw [hx, hy]
  exact hπ

/-- The label pairs of `pairLen`. -/
noncomputable def cntPairs [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) :
    Finset (Σ _ : SCPathCount.Label V, SCPathCount.Label V) :=
  (SCPathCount.labels G P).sigma fun A => (SCPathCount.labels G P).erase A

/-- Summing `d^{−|π|}` over the summands at all label pairs gives `pairLen`. -/
theorem cntPairs_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V)
    (m : ℕ) :
    ∑ AB ∈ cntPairs G P, ∑ π ∈ cntRS G P AB.1 AB.2 m, Walks.wd d π =
      SCPathCount.pairLen G d P m := by
  unfold cntPairs SCPathCount.pairLen SCPathCount.pairLenOn
  rw [sum_sigma]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => (cntRS_tlen G d P A B m).symm

/-- `d^{−p} d^{−q} ≤ d^D d^{−(p+c+q)}` for `c ≤ D` (the connector costs a bounded factor). -/
theorem cnt_pow_le {d : ℕ} (hd : 1 ≤ d) {D p c q : ℕ} (hc : c ≤ D) :
    ((d : ℝ)⁻¹) ^ p * ((d : ℝ)⁻¹) ^ q ≤ (d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ (p + c + q) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e : ((d : ℝ)⁻¹) ^ p * ((d : ℝ)⁻¹) ^ q = (d : ℝ) ^ c * ((d : ℝ)⁻¹) ^ (p + c + q) := by
    rw [show p + c + q = c + (p + q) by ring, pow_add, pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 hc) (by positivity)

/-- The (N1) path cost is nonnegative. -/
theorem pcN1a_nonneg {d : ℕ} (hd : 2 ≤ d) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : List V) : 0 ≤ SCPathCount.pcN1a d V G P := by
  have h := (SCPathCount.n1a_path hd).2 V G P 0
  have h0 := SCPathCount.pairLen_nonneg (G := G) (d := d) P 0
  simp only [CharP.cast_eq_zero, add_zero, one_pow, one_mul] at h
  linarith

/-- The length sum for test 1: `Σ_{p≤r, c≤D, q≤s} (1+p+c+q)² ≤ (D+1)^3 (1+r+s)^4`. -/
theorem cnt_len_sum_un (r D s : ℕ) :
    ∑ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
        (1 + ((t.1 + t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2 ≤ ((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ) + s) ^ 4 := by
  have hb : ∀ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
      (1 + ((t.1 + t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2 ≤ (1 + (r : ℝ) + D + s) ^ 2 := by
    intro t ht
    simp only [mem_product, mem_range] at ht
    have h1 : ((t.1 + t.2.1 + t.2.2 : ℕ) : ℝ) ≤ (r : ℝ) + D + s := by
      exact_mod_cast (by omega : t.1 + t.2.1 + t.2.2 ≤ r + D + s)
    have h0 : (0 : ℝ) ≤ 1 + ((t.1 + t.2.1 + t.2.2 : ℕ) : ℝ) := by positivity
    nlinarith
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, card_product, card_product, card_range, card_range, card_range, nsmul_eq_mul]
  push_cast
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h1 : ((r : ℝ) + 1) * ((s : ℝ) + 1) ≤ (1 + (r : ℝ) + s) ^ 2 := by nlinarith
  have h2 : (1 + (r : ℝ) + D + s) ≤ ((D : ℝ) + 1) * (1 + (r : ℝ) + s) := by nlinarith
  have h2' : (1 + (r : ℝ) + D + s) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 * (1 + (r : ℝ) + s) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 2
  calc ((r : ℝ) + 1) * (((D : ℝ) + 1) * ((s : ℝ) + 1)) * (1 + (r : ℝ) + D + s) ^ 2
      = ((D : ℝ) + 1) * (((r : ℝ) + 1) * ((s : ℝ) + 1)) * (1 + (r : ℝ) + D + s) ^ 2 := by ring
    _ ≤ ((D : ℝ) + 1) * (1 + (r : ℝ) + s) ^ 2 * (((D : ℝ) + 1) ^ 2 * (1 + (r : ℝ) + s) ^ 2) := by
        gcongr
    _ = ((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ) + s) ^ 4 := by ring

/-- **Node `g3un_count`** (proof of the frozen statement). -/
theorem g3un_count {d : ℕ} (hd : 2 ≤ d) (D : ℕ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    [Fintype V] (X : FGeom V) [DecidableRel X.G.Adj] {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂]
    (r s : ℕ) (e : Λ₁ → ℕ) (E : Λ₁ → List V) (μ₁ : Λ₁ → ℝ) (l : Λ₂ → ℕ) (L : Λ₂ → List V)
    (μ₂ : Λ₂ → ℝ) (hμ₁ : ∀ x, 0 ≤ μ₁ x) (hμ₂ : ∀ y, 0 ≤ μ₂ y)
    (hE : ∀ x, (E x).length = r + 1) (hL : ∀ y, (L y).length = s + 1)
    (hext₁ : HExt d C₁ E μ₁) (hext₂ : HExt d C₂ L μ₂) :
    ∑ x, ∑ y, μ₁ x * μ₂ y * g3UnInd X D (e x) (E x) (l y) (L y) ≤
      g3C d D C₁ C₂ * (1 + (r : ℝ) + s) ^ 4 * SCPathCount.pcN1a d V X.G (bb X) := by
  classical
  set P := bb X with hP
  set Z := SCPathCount.pcN1a d V X.G P with hZ
  have hZ0 : 0 ≤ Z := pcN1a_nonneg hd X.G P
  have hd1 : 1 ≤ d := by omega
  set Idx := (range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1)) ×ˢ cntPairs X.G P with hIdx
  set Tup := Idx.sigma (fun t => cntRS X.G P t.2.1 t.2.2 (t.1.1 + t.1.2.1 + t.1.2.2)) with hTup
  let g₁ : (Σ _ : (ℕ × ℕ × ℕ) × (Σ _ : SCPathCount.Label V, SCPathCount.Label V), List V) →
      Λ₁ → ℝ := fun u x => if u.2.take (u.1.1.1 + 1) <+: E x then 1 else 0
  let g₂ : (Σ _ : (ℕ × ℕ × ℕ) × (Σ _ : SCPathCount.Label V, SCPathCount.Label V), List V) →
      Λ₂ → ℝ := fun u y => if (u.2.drop (u.1.1.1 + u.1.1.2.1)).reverse <+: L y then 1 else 0
  have hg₁ : ∀ u x, 0 ≤ g₁ u x := fun u x => by simp only [g₁]; split_ifs <;> norm_num
  have hg₂ : ∀ u y, 0 ≤ g₂ u y := fun u y => by simp only [g₂]; split_ifs <;> norm_num
  let w : (Σ _ : (ℕ × ℕ × ℕ) × (Σ _ : SCPathCount.Label V, SCPathCount.Label V), List V) → ℝ :=
    fun u => C₁ * C₂ * (d : ℝ) ^ D * Walks.wd d u.2
  have key := pair_swap_le Tup μ₁ μ₂ hμ₁ hμ₂
    (fun x y => g3UnInd X D (e x) (E x) (l y) (L y)) g₁ g₂ ?_ w ?_
  · refine key.trans ?_
    -- the sum over tuples is a sum of `pairLen`
    have hsum : ∑ u ∈ Tup, w u = C₁ * C₂ * (d : ℝ) ^ D *
        ∑ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
          SCPathCount.pairLen X.G d P (t.1 + t.2.1 + t.2.2) := by
      have e1 : ∑ u ∈ Tup, w u = C₁ * C₂ * (d : ℝ) ^ D * ∑ u ∈ Tup, Walks.wd d u.2 := by
        rw [mul_sum]
      rw [e1]
      congr 1
      rw [hTup, sum_sigma, hIdx, sum_product]
      refine sum_congr rfl fun t _ => ?_
      dsimp only
      exact cntPairs_sum X.G d P (t.1 + t.2.1 + t.2.2)
    rw [hsum]
    have hpl : ∀ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
        SCPathCount.pairLen X.G d P (t.1 + t.2.1 + t.2.2) ≤
          (1 + ((t.1 + t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2 * Z :=
      fun t _ => (SCPathCount.n1a_path hd).2 V X.G P _
    have h3 : ∑ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
          SCPathCount.pairLen X.G d P (t.1 + t.2.1 + t.2.2) ≤
        ((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ) + s) ^ 4 * Z := by
      calc ∑ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
            SCPathCount.pairLen X.G d P (t.1 + t.2.1 + t.2.2)
          ≤ ∑ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
            (1 + ((t.1 + t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2 * Z := sum_le_sum hpl
        _ = (∑ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
            (1 + ((t.1 + t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2) * Z := by rw [sum_mul]
        _ ≤ ((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ) + s) ^ 4 * Z :=
            mul_le_mul_of_nonneg_right (cnt_len_sum_un r D s) hZ0
    have hC : 0 ≤ C₁ * C₂ * (d : ℝ) ^ D := by positivity
    calc C₁ * C₂ * (d : ℝ) ^ D * ∑ t ∈ range (r + 1) ×ˢ range (D + 1) ×ˢ range (s + 1),
          SCPathCount.pairLen X.G d P (t.1 + t.2.1 + t.2.2)
        ≤ C₁ * C₂ * (d : ℝ) ^ D * (((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ) + s) ^ 4 * Z) :=
          mul_le_mul_of_nonneg_left h3 hC
      _ = g3C d D C₁ C₂ * (1 + (r : ℝ) + s) ^ 4 * Z := by unfold g3C; ring
  · -- every passing pair is covered by a tuple
    intro x y
    unfold g3UnInd
    split_ifs with hG
    · obtain ⟨p, c, q, π, hp, hq, hc, hcnt, htake, hdrop⟩ := g3Un_counted X hG
      have hmem : (⟨((p, c, q), ⟨(e x, none), (l y, none)⟩), π⟩ :
          Σ _ : (ℕ × ℕ × ℕ) × (Σ _ : SCPathCount.Label V, SCPathCount.Label V), List V) ∈ Tup := by
        rw [hTup, mem_sigma, hIdx, mem_product, mem_product, mem_product, mem_range, mem_range,
          mem_range]
        refine ⟨⟨⟨by rw [hE x] at hp; exact hp, show c < D + 1 by omega,
          by rw [hL y] at hq; exact hq⟩, ?_⟩, cntRS_of_counted hcnt⟩
        unfold cntPairs
        rw [mem_sigma]
        exact ⟨hcnt.1, hcnt.2.1⟩
      have h1 : g₁ ⟨((p, c, q), ⟨(e x, none), (l y, none)⟩), π⟩ x = 1 := by
        simp only [g₁]; rw [if_pos]; rw [htake]; exact List.take_prefix _ _
      have h2 : g₂ ⟨((p, c, q), ⟨(e x, none), (l y, none)⟩), π⟩ y = 1 := by
        simp only [g₂]; rw [if_pos]; rw [hdrop]; exact List.take_prefix _ _
      have := single_le_sum (f := fun u => g₁ u x * g₂ u y)
        (fun u _ => mul_nonneg (hg₁ u x) (hg₂ u y)) hmem
      rw [h1, h2, mul_one] at this
      exact this
    · exact sum_nonneg fun u _ => mul_nonneg (hg₁ u x) (hg₂ u y)
  · -- the marginal masses (H-ext) and the connector factor
    intro u hu
    rw [hTup, mem_sigma, hIdx, mem_product, mem_product, mem_product, mem_range, mem_range,
      mem_range] at hu
    obtain ⟨⟨⟨hp, hc, hq⟩, -⟩, hπ⟩ := hu
    have hlen := cntRS_length hπ
    set p := u.1.1.1
    set c := u.1.1.2.1
    set q := u.1.1.2.2
    have hs1 : ∑ x, μ₁ x * g₁ u x ≤ C₁ * ((d : ℝ)⁻¹) ^ p := by
      have e1 : ∑ x, μ₁ x * g₁ u x = ∑ x ∈ univ.filter (fun x => u.2.take (p + 1) <+: E x), μ₁ x := by
        rw [sum_filter]; exact sum_congr rfl fun x _ => by simp only [g₁]; split_ifs <;> simp
      rw [e1]
      exact hext₁ _ p (by rw [List.length_take]; omega)
    have hs2 : ∑ y, μ₂ y * g₂ u y ≤ C₂ * ((d : ℝ)⁻¹) ^ q := by
      have e1 : ∑ y, μ₂ y * g₂ u y =
          ∑ y ∈ univ.filter (fun y => (u.2.drop (p + c)).reverse <+: L y), μ₂ y := by
        rw [sum_filter]; exact sum_congr rfl fun y _ => by simp only [g₂]; split_ifs <;> simp
      rw [e1]
      exact hext₂ _ q (by rw [List.length_reverse, List.length_drop]; omega)
    have hn1 : 0 ≤ ∑ x, μ₁ x * g₁ u x := sum_nonneg fun x _ => mul_nonneg (hμ₁ x) (hg₁ u x)
    have hn2 : 0 ≤ ∑ y, μ₂ y * g₂ u y := sum_nonneg fun y _ => mul_nonneg (hμ₂ y) (hg₂ u y)
    calc (∑ x, μ₁ x * g₁ u x) * (∑ y, μ₂ y * g₂ u y)
        ≤ (C₁ * ((d : ℝ)⁻¹) ^ p) * (C₂ * ((d : ℝ)⁻¹) ^ q) :=
          mul_le_mul hs1 hs2 hn2 (by positivity)
      _ = C₁ * C₂ * (((d : ℝ)⁻¹) ^ p * ((d : ℝ)⁻¹) ^ q) := by ring
      _ ≤ C₁ * C₂ * ((d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ (p + c + q)) :=
          mul_le_mul_of_nonneg_left (cnt_pow_le hd1 (by omega)) (by positivity)
      _ = w u := by
          simp only [w]
          unfold Walks.wd
          rw [hlen, Nat.add_sub_cancel]
          ring

/-- The length sum for test 2: `Σ_{n≤r, p≤r, q≤D} (1+p+q)² ≤ (D+1)^3 (1+r)^4`. -/
theorem cnt_len_sum_sh (r D : ℕ) :
    ∑ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
        (1 + ((t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2 ≤ ((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ)) ^ 4 := by
  have hb : ∀ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
      (1 + ((t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2 ≤ (1 + (r : ℝ) + D) ^ 2 := by
    intro t ht
    simp only [mem_product, mem_range] at ht
    have h1 : ((t.2.1 + t.2.2 : ℕ) : ℝ) ≤ (r : ℝ) + D := by
      exact_mod_cast (by omega : t.2.1 + t.2.2 ≤ r + D)
    have h0 : (0 : ℝ) ≤ 1 + ((t.2.1 + t.2.2 : ℕ) : ℝ) := by positivity
    nlinarith
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, card_product, card_product, card_range, card_range, nsmul_eq_mul]
  push_cast
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h2 : (1 + (r : ℝ) + D) ≤ ((D : ℝ) + 1) * (1 + (r : ℝ)) := by nlinarith
  have h2' : (1 + (r : ℝ) + D) ^ 2 ≤ ((D : ℝ) + 1) ^ 2 * (1 + (r : ℝ)) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 2
  calc ((r : ℝ) + 1) * (((r : ℝ) + 1) * ((D : ℝ) + 1)) * (1 + (r : ℝ) + D) ^ 2
      = ((D : ℝ) + 1) * (1 + (r : ℝ)) ^ 2 * (1 + (r : ℝ) + D) ^ 2 := by ring
    _ ≤ ((D : ℝ) + 1) * (1 + (r : ℝ)) ^ 2 * (((D : ℝ) + 1) ^ 2 * (1 + (r : ℝ)) ^ 2) := by
        gcongr
    _ = ((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ)) ^ 4 := by ring

/-- **Node `g3sh_count`** (proof of the frozen statement). -/
theorem g3sh_count {d : ℕ} (hd : 2 ≤ d) (D : ℕ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    [Fintype V] (X : FGeom V) [DecidableRel X.G.Adj] {Λ₁ Λ₂ : Type} [Fintype Λ₁] [Fintype Λ₂] (r : ℕ) (i : Λ₁ → ℕ) (A : Λ₁ → List V)
    (μ₁ : Λ₁ → ℝ) (k : Λ₂ → ℕ) (μ₂ : Λ₂ → ℝ) (hμ₁ : ∀ x, 0 ≤ μ₁ x) (hμ₂ : ∀ y, 0 ≤ μ₂ y)
    (hA : ∀ x, (A x).length = r + 1) (hext : HExt d C₁ A μ₁) (hpiv : HPiv C₂ k μ₂) :
    ∑ x, ∑ y, μ₁ x * μ₂ y * relShInd X D (i x) (A x) (k y) ≤
      g3C d D C₁ C₂ * (1 + (r : ℝ)) ^ 4 * SCPathCount.pcN1a d V X.G (bb X) := by
  classical
  set P := bb X with hP
  set Z := SCPathCount.pcN1a d V X.G P with hZ
  have hZ0 : 0 ≤ Z := pcN1a_nonneg hd X.G P
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Idx := (range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1)) ×ˢ cntPairs X.G P with hIdx
  set Tup := Idx.sigma (fun t => cntRS X.G P t.2.1 t.2.2 (t.1.2.1 + t.1.2.2)) with hTup
  let g₁ : (Σ _ : (ℕ × ℕ × ℕ) × (Σ _ : SCPathCount.Label V, SCPathCount.Label V), List V) →
      Λ₁ → ℝ := fun u x =>
    if Phi.Filter.natRoute X.v (u.1.2.1.1 - u.1.1.1) u.1.2.1.1 ++ (u.2.take (u.1.1.2.1 + 1)).tail
      <+: A x then 1 else 0
  let g₂ : (Σ _ : (ℕ × ℕ × ℕ) × (Σ _ : SCPathCount.Label V, SCPathCount.Label V), List V) →
      Λ₂ → ℝ := fun u y => if k y = u.1.2.2.1 then 1 else 0
  have hg₁ : ∀ u x, 0 ≤ g₁ u x := fun u x => by simp only [g₁]; split_ifs <;> norm_num
  have hg₂ : ∀ u y, 0 ≤ g₂ u y := fun u y => by simp only [g₂]; split_ifs <;> norm_num
  let w : (Σ _ : (ℕ × ℕ × ℕ) × (Σ _ : SCPathCount.Label V, SCPathCount.Label V), List V) → ℝ :=
    fun u => C₁ * C₂ * (d : ℝ) ^ D * Walks.wd d u.2
  have key := pair_swap_le Tup μ₁ μ₂ hμ₁ hμ₂
    (fun x y => relShInd X D (i x) (A x) (k y)) g₁ g₂ ?_ w ?_
  · refine key.trans ?_
    have hsum : ∑ u ∈ Tup, w u = C₁ * C₂ * (d : ℝ) ^ D *
        ∑ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
          SCPathCount.pairLen X.G d P (t.2.1 + t.2.2) := by
      have e1 : ∑ u ∈ Tup, w u = C₁ * C₂ * (d : ℝ) ^ D * ∑ u ∈ Tup, Walks.wd d u.2 := by
        rw [mul_sum]
      rw [e1]
      congr 1
      rw [hTup, sum_sigma, hIdx, sum_product]
      refine sum_congr rfl fun t _ => ?_
      dsimp only
      exact cntPairs_sum X.G d P (t.2.1 + t.2.2)
    rw [hsum]
    have hpl : ∀ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
        SCPathCount.pairLen X.G d P (t.2.1 + t.2.2) ≤ (1 + ((t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2 * Z :=
      fun t _ => (SCPathCount.n1a_path hd).2 V X.G P _
    have h3 : ∑ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
          SCPathCount.pairLen X.G d P (t.2.1 + t.2.2) ≤
        ((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ)) ^ 4 * Z := by
      calc ∑ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
            SCPathCount.pairLen X.G d P (t.2.1 + t.2.2)
          ≤ ∑ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
            (1 + ((t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2 * Z := sum_le_sum hpl
        _ = (∑ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
            (1 + ((t.2.1 + t.2.2 : ℕ) : ℝ)) ^ 2) * Z := by rw [sum_mul]
        _ ≤ ((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ)) ^ 4 * Z :=
            mul_le_mul_of_nonneg_right (cnt_len_sum_sh r D) hZ0
    have hC : 0 ≤ C₁ * C₂ * (d : ℝ) ^ D := by positivity
    calc C₁ * C₂ * (d : ℝ) ^ D * ∑ t ∈ range (r + 1) ×ˢ range (r + 1) ×ˢ range (D + 1),
          SCPathCount.pairLen X.G d P (t.2.1 + t.2.2)
        ≤ C₁ * C₂ * (d : ℝ) ^ D * (((D : ℝ) + 1) ^ 3 * (1 + (r : ℝ)) ^ 4 * Z) :=
          mul_le_mul_of_nonneg_left h3 hC
      _ = g3C d D C₁ C₂ * (1 + (r : ℝ)) ^ 4 * Z := by unfold g3C; ring
  · -- every passing pair is covered by a tuple
    intro x y
    unfold relShInd
    split_ifs with hG
    · obtain ⟨p, q, π, hnp, hq, hcnt, htake⟩ := g3Sh_counted X hG
      set n := natRun X.v X.N (i x) (A x) with hn
      have hmem : (⟨((n, p, q), ⟨(i x + n, none), (k y, none)⟩), π⟩ :
          Σ _ : (ℕ × ℕ × ℕ) × (Σ _ : SCPathCount.Label V, SCPathCount.Label V), List V) ∈ Tup := by
        rw [hTup, mem_sigma, hIdx, mem_product, mem_product, mem_product, mem_range, mem_range,
          mem_range]
        rw [hA x] at hnp
        refine ⟨⟨⟨show n < r + 1 by omega, show p < r + 1 by omega, show q < D + 1 by omega⟩, ?_⟩,
          cntRS_of_counted hcnt⟩
        unfold cntPairs
        rw [mem_sigma]
        exact ⟨hcnt.1, hcnt.2.1⟩
      have h1 : g₁ ⟨((n, p, q), ⟨(i x + n, none), (k y, none)⟩), π⟩ x = 1 := by
        simp only [g₁]
        rw [if_pos]
        rw [show i x + n - n = i x by omega, ← htake]
        exact List.take_prefix _ _
      have h2 : g₂ ⟨((n, p, q), ⟨(i x + n, none), (k y, none)⟩), π⟩ y = 1 := by
        simp [g₂]
      have := single_le_sum (f := fun u => g₁ u x * g₂ u y)
        (fun u _ => mul_nonneg (hg₁ u x) (hg₂ u y)) hmem
      rw [h1, h2, mul_one] at this
      exact this
    · exact sum_nonneg fun u _ => mul_nonneg (hg₁ u x) (hg₂ u y)
  · -- the marginal masses (H-ext, H-piv) and the offshoot factor
    intro u hu
    rw [hTup, mem_sigma, hIdx, mem_product, mem_product, mem_product, mem_range, mem_range,
      mem_range] at hu
    obtain ⟨⟨⟨hn, hp, hq⟩, -⟩, hπ⟩ := hu
    have hlen := cntRS_length hπ
    set n := u.1.1.1
    set p := u.1.1.2.1
    set q := u.1.1.2.2
    set a := u.1.2.1.1
    set Q := Phi.Filter.natRoute X.v (a - n) a ++ (u.2.take (p + 1)).tail with hQ
    have hQlen : Q.length = (a + 1 - (a - n)) + p := by
      rw [hQ, List.length_append, natRoute_length, List.length_tail, List.length_take]
      omega
    have hs1 : ∑ x, μ₁ x * g₁ u x ≤ C₁ * ((d : ℝ)⁻¹) ^ p := by
      have e1 : ∑ x, μ₁ x * g₁ u x = ∑ x ∈ univ.filter (fun x => Q <+: A x), μ₁ x := by
        rw [sum_filter]; exact sum_congr rfl fun x _ => by simp only [g₁]; split_ifs <;> simp
      rw [e1]
      refine (hext Q (Q.length - 1) (by omega)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC₁
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hd1))
        (by omega)
    have hs2 : ∑ y, μ₂ y * g₂ u y ≤ C₂ := by
      have e1 : ∑ y, μ₂ y * g₂ u y = ∑ y ∈ univ.filter (fun y => k y = u.1.2.2.1), μ₂ y := by
        rw [sum_filter]; exact sum_congr rfl fun y _ => by simp only [g₂]; split_ifs <;> simp
      rw [e1]
      exact hpiv _
    have hn1 : 0 ≤ ∑ x, μ₁ x * g₁ u x := sum_nonneg fun x _ => mul_nonneg (hμ₁ x) (hg₁ u x)
    have hn2 : 0 ≤ ∑ y, μ₂ y * g₂ u y := sum_nonneg fun y _ => mul_nonneg (hμ₂ y) (hg₂ u y)
    calc (∑ x, μ₁ x * g₁ u x) * (∑ y, μ₂ y * g₂ u y)
        ≤ (C₁ * ((d : ℝ)⁻¹) ^ p) * C₂ := mul_le_mul hs1 hs2 hn2 (by positivity)
      _ = C₁ * C₂ * (((d : ℝ)⁻¹) ^ p * ((d : ℝ)⁻¹) ^ 0) := by ring
      _ ≤ C₁ * C₂ * ((d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ (p + q + 0)) :=
          mul_le_mul_of_nonneg_left (cnt_pow_le hd1 (by omega)) (by positivity)
      _ = w u := by
          simp only [w]
          unfold Walks.wd
          rw [hlen, Nat.add_zero, Nat.add_sub_cancel]
          ring

end CritFPTAS.SC.Hrel.N
