import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportN_scale

/-!
# SC-TRANSPORT-A node [Q4F] `q4_floor`: proof from [V]

`q4_floor_proof hd h_v_bundle_node : Q4FStmt d`, where `Q4FStmt d` is the Prop form of the frozen
node `SCTransport.q4_floor` (`SCTransportNodes.lean:248`, sha `bc8fbc2d…`; identity checked by
`rfl` in the scratch check file). The single `may_assume` statement of report §14 is the explicit
hypothesis `VStmt d` (the bundle [V] `v_bundle_node`). Source: transport.md §2, after (Q4): "Each
such site satisfies `V(z) ≥ c_B d^{-C_B R}` by neighbor comparison."

**Proof.** If `q4Maj … (srcSet … k) k z > 0` then some `x ∈ A_R` (`R = 2^k`) and `j ≤ B 2^k`
have `G_j(x,z) ≠ 0`, so a walk `x → z` of length `j` exists. The neighbour comparison of [V],
iterated along it, gives `V(x) ≤ C_V^j V(z) ≤ C_V^{B 2^k} V(z)`, and [SCALE]
(`scale_bounds_proof`) gives `V(x) > d^{-2·2^k/c₀}`. With `C = B log_d C_V + 2/c₀` (which depends
only on `d, C_h, B, c₀`) this is `d^{-C 2^k} ≤ V(z)`.

Imports only the sorry-free `SCTransportStmts` and the proved node file `SCTransportN_scale`.
AI work, not human-reviewed.
-/

namespace CritFPTAS
namespace SCTransport

open Finset Walks

namespace Q4FAux

/-- Iterated neighbour comparison: if `f x ≤ C f y` on every edge, then `f u ≤ C^{|p|} f v`
along every walk `p : u → v`. -/
lemma le_pow_length_mul {V : Type*} {G : SimpleGraph V} {f : V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hadj : ∀ x y, G.Adj x y → f x ≤ C * f y) {u v : V} (p : G.Walk u v) :
    f u ≤ C ^ p.length * f v := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
      rw [SimpleGraph.Walk.length_cons, pow_succ]
      calc f a ≤ C * f b := hadj _ _ hab
        _ ≤ C * (C ^ p.length * f c) := mul_le_mul_of_nonneg_left ih hC
        _ = C ^ p.length * C * f c := by ring

/-- `G_l(x,y) ≠ 0` gives a walk `x → y` of length `l` (in fact a path). -/
lemma exists_walk_of_greenLen_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d l : ℕ} {x y : V}
    (h : greenLen G d l x y ≠ 0) : ∃ p : G.Walk x y, p.length = l := by
  unfold greenLen at h
  obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1, (Finset.mem_filter.1 hp).2⟩

/-- A positive (Q4) majorant has a source `x ∈ S` and a length `j ≤ B 2^k` with
`G_j(x,z) ≠ 0`. -/
lemma exists_of_q4Maj_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {c₀ : ℝ} {B : ℕ} {h W : V → ℝ}
    {S : Finset V} {k : ℕ} {z : V} (hpos : 0 < q4Maj G d c₀ B h W S k z) :
    ∃ x ∈ S, ∃ j, j ≤ B * 2 ^ k ∧ greenLen G d j x z ≠ 0 := by
  unfold q4Maj at hpos
  have hsum : ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  exact ⟨x, hx, j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), hj0⟩

end Q4FAux

/-- **[Q4F]** from [V] (proof of the frozen node `q4_floor`). transport.md §2, after (Q4): "Each
such site satisfies `V(z) ≥ c_B d^{-C_B R}` by neighbor comparison." The constant is
`C = B log_d C_V + 2/c₀`, `C_V` the constant of [V] at `C_h`. -/
theorem q4_floor_proof {d : ℕ} (hd : 2 ≤ d) (h_v_bundle_node : VStmt d) : Q4FStmt d := by
  intro Ch B c₀ hc₀
  obtain ⟨CV, hCV, HV⟩ := h_v_bundle_node Ch
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hCV0 : (0 : ℝ) < CV := by linarith
  have hlam : 0 ≤ Real.logb d CV := Real.logb_nonneg hd1 hCV
  refine ⟨(B : ℝ) * Real.logb d CV + 2 / c₀, by positivity, ?_⟩
  intro V _ _ G _ hdeg h hh hGh W hW A k z hpos
  obtain ⟨hVbd, -, hadj, -⟩ := HV V G hdeg h hh hGh W hW
  obtain ⟨x, hxS, j, hj, hG⟩ := Q4FAux.exists_of_q4Maj_pos hpos
  obtain ⟨p, hp⟩ := Q4FAux.exists_walk_of_greenLen_ne_zero hG
  -- `x ∈ A_R`: the scale lower bound `d^{-2·2^k/c₀} < V(x)`
  have hxk : scIdx d c₀ (Vfun G d h W x) = k := (Finset.mem_filter.1 hxS).2
  have hsc := (scale_bounds_proof hd hc₀ (hVbd x).1 (hVbd x).2.1).1
  rw [hxk] at hsc
  -- neighbour comparison along the walk: `V(x) ≤ C_V^{B 2^k} V(z)`
  have hcomp := Q4FAux.le_pow_length_mul hCV0.le hadj p
  rw [hp] at hcomp
  have hz0 : 0 < Vfun G d h W z := (hVbd z).1
  have hNpow : CV ^ j ≤ CV ^ (B * 2 ^ k) := pow_le_pow_right₀ hCV hj
  have hcomp' : Vfun G d h W x ≤ CV ^ (B * 2 ^ k) * Vfun G d h W z :=
    hcomp.trans (mul_le_mul_of_nonneg_right hNpow hz0.le)
  -- `C_V^{B 2^k} = d^{log_d C_V · B 2^k}`
  have hCVpow : CV ^ (B * 2 ^ k) =
      (d : ℝ) ^ (Real.logb d CV * ((B : ℝ) * (2 : ℝ) ^ k)) := by
    rw [Real.rpow_mul hd0.le, Real.rpow_logb hd0 hd1.ne' hCV0, ← Real.rpow_natCast]
    push_cast
    rfl
  have key : (d : ℝ) ^ (-(((B : ℝ) * Real.logb d CV + 2 / c₀) * (2 : ℝ) ^ k)) *
      CV ^ (B * 2 ^ k) = (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀) := by
    rw [hCVpow, ← Real.rpow_add hd0]
    congr 1
    ring
  have hNpos : (0 : ℝ) < CV ^ (B * 2 ^ k) := pow_pos hCV0 _
  have hfin : (d : ℝ) ^ (-(((B : ℝ) * Real.logb d CV + 2 / c₀) * (2 : ℝ) ^ k)) *
      CV ^ (B * 2 ^ k) ≤ Vfun G d h W z * CV ^ (B * 2 ^ k) := by
    rw [key, mul_comm (Vfun G d h W z)]
    exact hsc.le.trans hcomp'
  exact le_of_mul_le_mul_right hfin hNpos

/-- The frozen text of `q4_floor` (`SCTransportNodes.lean:248`), copied verbatim after its
`{d : ℕ} (hd : 2 ≤ d)`, with the `may_assume` hypothesis `VStmt d` ([V]) inserted. -/
theorem q4_floor_frozen {d : ℕ} (hd : 2 ≤ d) (h_v_bundle_node : VStmt d) (Ch : ℝ) (B : ℕ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
        ∀ (A : Finset V) (k : ℕ) (z : V),
          0 < q4Maj G d c₀ B h W (srcSet G d c₀ h W A k) k z →
            (d : ℝ) ^ (-(C * (2 : ℝ) ^ k)) ≤ Vfun G d h W z :=
  q4_floor_proof hd h_v_bundle_node Ch B hc₀

end SCTransport
end CritFPTAS
