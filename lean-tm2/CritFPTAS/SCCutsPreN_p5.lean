import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCCutsPreN_p11_r_le_n
import CritFPTAS.SCPathCountBasic

/-!
# CUTS-PRE node [P5] `p5`: proof (the frozen type `P5Stmt`)

Source: cuts.md:52–60 (exterior weight bound `‖W‖₁ ≤ C · p5Cost`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p5_aux

/-! ## §0: Summability and elementary `tsum` bounds -/

lemma inv_sq_le_telescope (n : ℕ) (hn : 1 ≤ n) :
    (((n : ℝ) + 1) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsub : (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ := by
    field_simp; ring
  rw [hsub]
  exact inv_anti₀ (by positivity) (by nlinarith)

lemma sum_inv_sq_shift_le (N : ℕ) :
    ∑ j ∈ range N, ((2 + (j : ℝ)) ^ 2)⁻¹ ≤ 1 := by
  have hle : ∀ j ∈ range N,
      ((2 + (j : ℝ)) ^ 2)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹ := by
    intro j _
    have h := inv_sq_le_telescope (j + 1) (by omega)
    have e1 : (((j + 1 : ℕ) : ℝ) + 1) = 2 + (j : ℝ) := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have e3 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
    rw [e1] at h
    calc ((2 + (j : ℝ)) ^ 2)⁻¹ ≤ (((j + 1 : ℕ) : ℝ))⁻¹ - (2 + (j : ℝ))⁻¹ := h
      _ = ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹ := by rw [e2]; ring_nf
  have htel : ∀ M : ℕ, ∑ j ∈ range M, (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹) =
      1 - ((M : ℝ) + 1)⁻¹ := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  calc ∑ j ∈ range N, ((2 + (j : ℝ)) ^ 2)⁻¹
      ≤ ∑ j ∈ range N, (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹) := Finset.sum_le_sum hle
    _ = 1 - ((N : ℝ) + 1)⁻¹ := htel N
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
        linarith

lemma inv_pow6_le_inv_sq (j : ℕ) : ((2 + (j : ℝ)) ^ 6)⁻¹ ≤ ((2 + (j : ℝ)) ^ 2)⁻¹ := by
  have h1 : (1 : ℝ) ≤ 2 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  refine inv_anti₀ (by positivity) ?_
  exact pow_le_pow_right₀ h1 (by omega)

lemma summable_inv_sq_shift : Summable (fun j : ℕ => ((2 + (j : ℝ)) ^ 2)⁻¹) :=
  summable_of_sum_range_le (fun _ => by positivity) sum_inv_sq_shift_le

lemma tsum_inv_sq_shift_le : (∑' j : ℕ, ((2 + (j : ℝ)) ^ 2)⁻¹) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ => by positivity) sum_inv_sq_shift_le

lemma summable_inv_pow6_shift2 : Summable (fun j : ℕ => ((2 + (j : ℝ)) ^ 6)⁻¹) :=
  summable_inv_sq_shift.of_nonneg_of_le (fun _ => by positivity) inv_pow6_le_inv_sq

lemma summable_inv_pow6_shift1 : Summable (fun j : ℕ => ((1 + (j : ℝ)) ^ 6)⁻¹) := by
  refine (summable_nat_add_iff 1).1 ?_
  refine summable_inv_pow6_shift2.congr fun j => ?_
  push_cast; ring_nf

lemma tsum_inv_pow6_shift2_le : (∑' j : ℕ, ((2 + (j : ℝ)) ^ 6)⁻¹) ≤ 1 :=
  (summable_inv_pow6_shift2.tsum_le_tsum inv_pow6_le_inv_sq summable_inv_sq_shift).trans
    tsum_inv_sq_shift_le

lemma inv_pow6_mul_cube_le (j : ℕ) :
    ((2 + (j : ℝ)) ^ 6)⁻¹ * (((j : ℝ) + 4) ^ 3) ≤ 8 * ((2 + (j : ℝ)) ^ 2)⁻¹ := by
  have hpos : (0 : ℝ) < 2 + (j : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ 2 + (j : ℝ) := by linarith
  have h4 : (j : ℝ) + 4 ≤ 2 * (2 + (j : ℝ)) := by linarith
  have hc : ((j : ℝ) + 4) ^ 3 ≤ 8 * (2 + (j : ℝ)) ^ 3 := by
    calc ((j : ℝ) + 4) ^ 3 ≤ (2 * (2 + (j : ℝ))) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h4 3
      _ = 8 * (2 + (j : ℝ)) ^ 3 := by ring
  calc ((2 + (j : ℝ)) ^ 6)⁻¹ * ((j : ℝ) + 4) ^ 3
      ≤ ((2 + (j : ℝ)) ^ 6)⁻¹ * (8 * (2 + (j : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 8 * ((2 + (j : ℝ)) ^ 3)⁻¹ := by field_simp
    _ ≤ 8 * ((2 + (j : ℝ)) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
          (by norm_num)

lemma summable_inv_pow6_mul_cube :
    Summable (fun j : ℕ => ((2 + (j : ℝ)) ^ 6)⁻¹ * (((j : ℝ) + 4) ^ 3)) :=
  (summable_inv_sq_shift.mul_left 8).of_nonneg_of_le (fun _ => by positivity) inv_pow6_mul_cube_le

lemma tsum_inv_pow6_mul_cube_le :
    (∑' j : ℕ, ((2 + (j : ℝ)) ^ 6)⁻¹ * (((j : ℝ) + 4) ^ 3)) ≤ 8 := by
  calc ∑' j : ℕ, ((2 + (j : ℝ)) ^ 6)⁻¹ * (((j : ℝ) + 4) ^ 3)
      ≤ ∑' j : ℕ, 8 * ((2 + (j : ℝ)) ^ 2)⁻¹ :=
        summable_inv_pow6_mul_cube.tsum_le_tsum inv_pow6_mul_cube_le
          (summable_inv_sq_shift.mul_left 8)
    _ = 8 * ∑' j : ℕ, ((2 + (j : ℝ)) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left tsum_inv_sq_shift_le (by norm_num)
    _ = 8 := mul_one 8

lemma failProb_le_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d j : ℕ) (a : V) : Walks.failProb G d j a ≤ 1 := by
  rw [Walks.failProb_eq]
  linarith [Walks.survLen_nonneg (G := G) d a (j + 1)]

lemma summable_failProb_charge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    Summable (fun j : ℕ => ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j a) :=
  summable_inv_pow6_shift1.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (Walks.failProb_nonneg hd hdeg j a))
    (fun j => by
      have h1 := failProb_le_one G d j a
      have h0 : (0 : ℝ) ≤ ((1 + (j : ℝ)) ^ 6)⁻¹ := by positivity
      nlinarith)

set_option maxHeartbeats 600000 in
lemma tsum_failProb_shift3_le_cutCharge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) ≤
      64 * cutCharge G d a := by
  have hd1 : 1 ≤ d := by omega
  have hsum := summable_failProb_charge G hd1 hdeg a
  have hsum3 : Summable (fun J : ℕ =>
      ((1 + ((J + 3 : ℕ) : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) :=
    (summable_nat_add_iff 3).2 hsum
  have hpt : ∀ J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a ≤
      64 * (((1 + ((J + 3 : ℕ) : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) := by
    intro J
    have hfp := Walks.failProb_nonneg (G := G) hd1 hdeg (J + 3) a
    have h6 : ((2 + (J : ℝ)) ^ 6)⁻¹ ≤ 64 * ((1 + ((J + 3 : ℕ) : ℝ)) ^ 6)⁻¹ := by
      have e : 1 + ((J + 3 : ℕ) : ℝ) = (J : ℝ) + 4 := by push_cast; ring
      rw [e]
      have h4 : (J : ℝ) + 4 ≤ 2 * (2 + (J : ℝ)) := by linarith
      have hp : ((J : ℝ) + 4) ^ 6 ≤ 64 * (2 + (J : ℝ)) ^ 6 := by
        calc ((J : ℝ) + 4) ^ 6 ≤ (2 * (2 + (J : ℝ))) ^ 6 :=
              pow_le_pow_left₀ (by positivity) h4 6
          _ = 64 * (2 + (J : ℝ)) ^ 6 := by ring
      have hpos1 : (0 : ℝ) < (2 + (J : ℝ)) ^ 6 := by positivity
      have hpos2 : (0 : ℝ) < ((J : ℝ) + 4) ^ 6 := by positivity
      have hratio : ((2 + (J : ℝ)) ^ 6)⁻¹ * ((J : ℝ) + 4) ^ 6 ≤ 64 := by
        calc ((2 + (J : ℝ)) ^ 6)⁻¹ * ((J : ℝ) + 4) ^ 6
            ≤ ((2 + (J : ℝ)) ^ 6)⁻¹ * (64 * (2 + (J : ℝ)) ^ 6) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = 64 := by field_simp
      calc ((2 + (J : ℝ)) ^ 6)⁻¹
          = (((2 + (J : ℝ)) ^ 6)⁻¹ * ((J : ℝ) + 4) ^ 6) * (((J : ℝ) + 4) ^ 6)⁻¹ := by field_simp
        _ ≤ 64 * (((J : ℝ) + 4) ^ 6)⁻¹ := mul_le_mul_of_nonneg_right hratio (by positivity)
    calc ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a
        ≤ (64 * ((1 + ((J + 3 : ℕ) : ℝ)) ^ 6)⁻¹) * Walks.failProb G d (J + 3) a :=
          mul_le_mul_of_nonneg_right h6 hfp
      _ = 64 * (((1 + ((J + 3 : ℕ) : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) := by ring
  have hsumL : Summable (fun J : ℕ => ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) :=
    (hsum3.mul_left 64).of_nonneg_of_le
      (fun J => mul_nonneg (by positivity) (Walks.failProb_nonneg hd1 hdeg (J + 3) a)) hpt
  have htail : (∑' J : ℕ, ((1 + ((J + 3 : ℕ) : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) ≤
      ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j a := by
    rw [← hsum.sum_add_tsum_nat_add 3]
    have h0 : 0 ≤ ∑ j ∈ range 3, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j a :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (by positivity) (Walks.failProb_nonneg hd1 hdeg j a)
    linarith
  have hcc : (∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j a) ≤ cutCharge G d a := by
    unfold cutCharge
    have h2 := SCPos0.cycleSum_nonneg G d a
    have h3 : 0 ≤ SCGen.degDefect G d a := by
      unfold SCGen.degDefect
      have hda : (G.degree a : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg a
      have : (G.degree a : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hda
      linarith
    linarith
  calc ∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a
      ≤ ∑' J : ℕ, 64 * (((1 + ((J + 3 : ℕ) : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) :=
        hsumL.tsum_le_tsum hpt (hsum3.mul_left 64)
    _ = 64 * ∑' J : ℕ, ((1 + ((J + 3 : ℕ) : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a :=
        tsum_mul_left
    _ ≤ 64 * ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j a :=
        mul_le_mul_of_nonneg_left htail (by norm_num)
    _ ≤ 64 * cutCharge G d a := mul_le_mul_of_nonneg_left hcc (by norm_num)

/-! ## §1: Simple-path extension count (used in both Part 1 and Part 2) -/

section extcount

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma isChain_of_prefix {R : V → V → Prop} {a b : List V} (h : a <+: b) (hc : b.IsChain R) :
    a.IsChain R := by
  obtain ⟨t, rfl⟩ := h
  exact (List.isChain_append.1 hc).1

lemma head?_of_prefix {a b : List V} (h : a <+: b) (ha : a ≠ []) : a.head? = b.head? := by
  obtain ⟨t, rfl⟩ := h
  rcases a with _ | ⟨x, a⟩
  · exact absurd rfl ha
  · rfl

lemma prefix_dropLast_of_prefix_lt {a b : List V} (h : a <+: b) (hlen : a.length < b.length) :
    a <+: b.dropLast := by
  obtain ⟨t, rfl⟩ := h
  rcases t with _ | ⟨y, t'⟩
  · simp at hlen
  · rw [List.dropLast_append_of_ne_nil (by simp)]
    exact List.prefix_append _ _

lemma last_two_adj {G : SimpleGraph V} {l : List V} (hl : 2 ≤ l.length)
    (hc : l.IsChain G.Adj) :
    ∃ (p u : V), p ∈ l ∧ l.getLast? = some u ∧ G.Adj p u := by
  have hne : l ≠ [] := by intro h; subst h; simp at hl
  have hdl_ne : l.dropLast ≠ [] := by
    intro h
    have := l.length_dropLast
    rw [h] at this; simp at this; omega
  set u := l.getLast hne
  set p := l.dropLast.getLast hdl_ne
  have heq : l = l.dropLast.dropLast ++ [p, u] := by
    have h1 := List.dropLast_append_getLast hne
    have h2 := List.dropLast_append_getLast hdl_ne
    rw [← h1, ← h2]
    simp [u, p]
  have hp_mem : p ∈ l := by rw [heq]; simp
  have hu_last : l.getLast? = some u := List.getLast?_eq_some_getLast hne
  have hc2 : ([p, u] : List V).IsChain G.Adj := by
    rw [heq] at hc
    exact (List.isChain_append.1 hc).2.1
  exact ⟨p, u, hp_mem, hu_last, (List.isChain_cons_cons.1 hc2).1⟩

/-- Given a simple path `γ` of length `≥ 2`, there are at most `d^r` simple-path extensions of
`γ` by `r` steps in any graph of maximum degree `≤ d + 1`. -/
lemma card_pfrom_ext_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (γ : List V) (hγ2 : 2 ≤ γ.length) (r : ℕ) :
    ((Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = γ.length + r)).card ≤ d ^ r := by
  induction r with
  | zero =>
    have hsub : (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = γ.length + 0) ⊆ {γ} := by
      intro l hl
      simp only [mem_filter, mem_singleton] at hl ⊢
      exact (hl.2.1.eq_of_length (by omega)).symm
    exact (card_le_card hsub).trans (by simp)
  | succ r ih =>
    set S1 := (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = γ.length + (r + 1))
    set S0 := (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = γ.length + r)
    have hmaps : ∀ l ∈ S1, l.dropLast ∈ S0 := by
      intro l hl
      simp only [S1, S0, mem_filter, Walks.mem_pfrom] at hl ⊢
      obtain ⟨⟨hh, hnd, hch⟩, hpre, hlen⟩ := hl
      have hdl_ne : l.dropLast ≠ [] := by
        intro h; have := l.length_dropLast; rw [h] at this; simp at this; omega
      refine ⟨⟨?_, hnd.sublist l.dropLast_sublist, isChain_of_prefix l.dropLast_prefix hch⟩,
        prefix_dropLast_of_prefix_lt hpre (by omega), by rw [List.length_dropLast]; omega⟩
      rw [head?_of_prefix l.dropLast_prefix hdl_ne, hh]
    have hfib : ∀ l' ∈ S0, (S1.filter (fun l => l.dropLast = l')).card ≤ d := by
      intro l' hl'
      simp only [S0, mem_filter, Walks.mem_pfrom] at hl'
      obtain ⟨⟨_, _, hch'⟩, _, hlen'⟩ := hl'
      obtain ⟨p, u, hp_mem, hu_last, hpu⟩ := last_two_adj (by omega) hch'
      have hsub : S1.filter (fun l => l.dropLast = l') ⊆
          ((G.neighborFinset u).erase p).image (fun w => l' ++ [w]) := by
        intro l hl
        simp only [S1, mem_filter, Walks.mem_pfrom] at hl
        obtain ⟨⟨⟨_, hnd, hch⟩, _, hlen⟩, hdl⟩ := hl
        have hne : l ≠ [] := by intro h; subst h; simp at hlen
        set w := l.getLast hne
        have hl_eq : l = l' ++ [w] := by
          have := List.dropLast_append_getLast hne
          rw [hdl] at this; exact this.symm
        have hw_notin : w ∉ l' := by
          rw [hl_eq, List.nodup_append] at hnd
          intro hw; exact hnd.2.2 w hw w (by simp) rfl
        have huw : G.Adj u w := by
          rw [hl_eq] at hch
          exact (List.isChain_append.1 hch).2.2 u hu_last w rfl
        have hwp : w ≠ p := fun h => hw_notin (h ▸ hp_mem)
        exact mem_image.2 ⟨w, mem_erase.2 ⟨hwp, (SimpleGraph.mem_neighborFinset G u w).2 huw⟩,
          hl_eq.symm⟩
      calc (S1.filter (fun l => l.dropLast = l')).card
          ≤ (((G.neighborFinset u).erase p).image (fun w => l' ++ [w])).card := card_le_card hsub
        _ ≤ ((G.neighborFinset u).erase p).card := card_image_le
        _ = G.degree u - 1 := by
            rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u p).2 hpu.symm),
              SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ d := by have := hdeg u; omega
    calc S1.card = ∑ l' ∈ S0, (S1.filter (fun l => l.dropLast = l')).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _l' ∈ S0, d := Finset.sum_le_sum hfib
      _ = S0.card * d := by simp
      _ ≤ d ^ r * d := Nat.mul_le_mul_right d ih
      _ = d ^ (r + 1) := by rw [pow_succ]

end extcount

/-! ## §2: `SCPathCount` helpers (for Case 1A and Subcase (ii.2)) -/

section pathcount

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma pcN1a_ge_one (P : List V) : 1 ≤ SCPathCount.pcN1a d V G P := by
  unfold SCPathCount.pcN1a
  have h0 : (0 : ℕ) ∈ range (Fintype.card V + 1) := mem_range.2 (Nat.succ_pos _)
  have hnn : 0 ≤ SCPathCount.pairLen G d P 0 / ((1 : ℝ) + (0 : ℕ)) ^ 2 :=
    div_nonneg (SCPathCount.pairLen_nonneg P 0) (by positivity)
  have hle := Finset.le_sup' (f := fun l : ℕ => SCPathCount.pairLen G d P l / ((1 : ℝ) + l) ^ 2) h0
  linarith

lemma pairLen_le_pcN1a (P : List V) (l : ℕ) :
    SCPathCount.pairLen G d P l ≤ ((1 + (l : ℝ)) ^ 2) * SCPathCount.pcN1a d V G P := by
  by_cases hl : l < Fintype.card V + 1
  · have hmem : l ∈ range (Fintype.card V + 1) := mem_range.2 hl
    have hsup := Finset.le_sup'
      (f := fun k : ℕ => SCPathCount.pairLen G d P k / ((1 : ℝ) + k) ^ 2) hmem
    have hpc : SCPathCount.pairLen G d P l / ((1 : ℝ) + l) ^ 2 ≤ SCPathCount.pcN1a d V G P := by
      unfold SCPathCount.pcN1a; linarith
    have hpos : (0 : ℝ) < ((1 : ℝ) + l) ^ 2 := by positivity
    exact (div_le_iff₀ hpos).1 hpc |>.trans_eq (mul_comm _ _)
  · rw [SCPathCount.pairLen_eq_zero G d P (by omega)]
    exact mul_nonneg (by positivity) (le_trans zero_le_one (pcN1a_ge_one G d P))

lemma mem_of_mem_seg {P : List V} {i j : ℕ} {v : V} (hv : v ∈ SCPathCount.seg P i j) : v ∈ P := by
  unfold SCPathCount.seg at hv
  split_ifs at hv
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hv)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.1 hv))

lemma corePairLen_le_pairLen (P : List V) (l : ℕ) :
    SCPathCount.corePairLen G d P l ≤ SCPathCount.pairLen G d P l := by
  unfold SCPathCount.corePairLen SCPathCount.pairLen SCPathCount.pairLenOn SCPathCount.labels
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg subset_union_left
    fun _ _ _ => Finset.sum_nonneg fun _ _ => SCPathCount.Tlen_nonneg P _ _ l)
  refine Finset.sum_le_sum fun a _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (erase_subset_erase a subset_union_left)
      fun _ _ _ => SCPathCount.Tlen_nonneg P _ _ l

lemma head_ne_last_of_offPath {P π : List V} {a b : V} (hnd : π.Nodup) (ha : a ∈ P)
    (hh : π.head? = some a) (hl : π.getLast? = some b) (hz : ∃ z ∈ π, z ∉ P) : a ≠ b := by
  rintro rfl
  obtain ⟨z, hzπ, hzP⟩ := hz
  rcases π with _ | ⟨x, t⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst x
    rcases t with _ | ⟨y, t'⟩
    · simp only [List.mem_singleton] at hzπ; subst hzπ; exact hzP ha
    · have hmem : a ∈ y :: t' := by
        rw [List.getLast?_cons_cons] at hl
        exact List.mem_of_getLast? hl
      exact (List.nodup_cons.1 hnd).1 hmem

/-- Any set of simple paths of length `l` with endpoints in `P` and at least one vertex outside `P`
has total `wd` weight at most `pairLen G d P l`. -/
lemma sum_offPath_paths_le_pairLen (P : List V) (l : ℕ) (Q : Finset (List V))
    (hQ : ∀ π ∈ Q, π.length = l + 1 ∧ π.Nodup ∧ π.IsChain G.Adj ∧
      (∃ a ∈ P, π.head? = some a) ∧ (∃ b ∈ P, π.getLast? = some b) ∧ (∃ z ∈ π, z ∉ P)) :
    ∑ π ∈ Q, Walks.wd d π ≤ SCPathCount.pairLen G d P l := by
  classical
  refine le_trans ?_ (corePairLen_le_pairLen G d P l)
  set D := Walks.dp (SCPathCount.coreLabels P) (fun α => (SCPathCount.coreLabels P).erase α)
  -- map each `π ∈ Q` to its pair of core labels `(i, none), (j, none)`
  let g : List V → SCPathCount.Label V × SCPathCount.Label V := fun π =>
    match π.head?, π.getLast? with
    | some a, some b => ((P.idxOf a, none), (P.idxOf b, none))
    | _, _ => ((0, none), (0, none))
  have hmaps : ∀ π ∈ Q, g π ∈ D := by
    intro π hπ
    obtain ⟨_, hnd, _, ⟨a, haP, hh⟩, ⟨b, hbP, hl⟩, hz⟩ := hQ π hπ
    have hab : a ≠ b := head_ne_last_of_offPath hnd haP hh hl hz
    have hi : P.idxOf a < P.length := List.idxOf_lt_length_of_mem haP
    have hj : P.idxOf b < P.length := List.idxOf_lt_length_of_mem hbP
    have hij : P.idxOf a ≠ P.idxOf b := by
      intro heq
      have h1 : P[P.idxOf a] = a := List.getElem_idxOf hi
      have h2 : P[P.idxOf b] = b := List.getElem_idxOf hj
      exact hab (h1.symm.trans (by simp [heq, h2]))
    rw [Walks.mem_dp]
    simp only [g, hh, hl, mem_erase, SCPathCount.coreLabels, mem_image, mem_range]
    refine ⟨⟨P.idxOf a, hi, rfl⟩, ?_, P.idxOf b, hj, rfl⟩
    intro h; exact hij (Prod.mk.inj h).1.symm
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold SCPathCount.corePairLen SCPathCount.pairLenOn
  rw [← Walks.sum_dp (f := fun ab => SCPathCount.Tlen G d P ab.1 ab.2 l)]
  refine Finset.sum_le_sum fun ab hab => ?_
  rcases ab with ⟨α, β⟩
  rw [Walks.mem_dp] at hab
  obtain ⟨hα, hβ⟩ := hab
  simp only [mem_erase, SCPathCount.coreLabels, mem_image, mem_range] at hα hβ
  obtain ⟨i, hi, rfl⟩ := hα
  obtain ⟨_, j, hj, rfl⟩ := hβ
  simp only [SCPathCount.Tlen, SCPathCount.img, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Walks.wd_nonneg d _
  intro π hπ
  simp only [mem_filter] at hπ ⊢
  obtain ⟨hπQ, hg⟩ := hπ
  obtain ⟨hlen, hnd, hch, ⟨a, haP, hh⟩, ⟨b, hbP, hl⟩, ⟨z, hzπ, hzP⟩⟩ := hQ π hπQ
  simp only [g, hh, hl, Prod.mk.injEq] at hg
  have hia : P.idxOf a = i := hg.1.1
  have hjb : P.idxOf b = j := hg.2.1
  have ha_eq : P[i] = a := by simp [← hia, List.getElem_idxOf (List.idxOf_lt_length_of_mem haP)]
  have hb_eq : P[j] = b := by simp [← hjb, List.getElem_idxOf (List.idxOf_lt_length_of_mem hbP)]
  refine ⟨Walks.mem_pl.2 ⟨ha_eq ▸ hh, hb_eq ▸ hl, hnd, hch⟩, hlen, ?_⟩
  intro hnat
  have hmem : z ∈ SCPathCount.seg P i j := by
    have : SCPathCount.natRoute P (i, none) (j, none) = SCPathCount.seg P i j := by
      simp [SCPathCount.natRoute]
    rw [← this, ← hnat]; exact hzπ
  exact hzP (mem_of_mem_seg hmem)

end pathcount

/-! ## §3: Part 1 — Bounding `∑ x ∈ X, ∑' J, (2 + J)^{-6} bExt x (J + 1)` -/

section part1

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma mem_exRoots_iff {P : List V} {x : V} :
    x ∈ exRoots G P ↔ x ∉ P.toFinset ∧ ∃ a ∈ P.toFinset, G.Adj a x := by
  simp only [exRoots, SCTransport.setA, mem_sdiff, mem_union, mem_biUnion,
    SimpleGraph.mem_neighborFinset]
  tauto

lemma pivots_nonempty_of_mem_exRoots {P : List V} {x : V} (hx : x ∈ exRoots G P) :
    (pivots G P x).Nonempty := by
  obtain ⟨_, a, haP, hax⟩ := (mem_exRoots_iff G).1 hx
  exact ⟨a, mem_filter.2 ⟨haP, hax.symm⟩⟩

/-- **Case 1A**: multiply attached exterior roots are counted by `pairLen G d P 2`. -/
lemma card_multi_exRoots_le (hd : 2 ≤ d) (P : List V) :
    (((exRoots G P).filter (fun x => 2 ≤ (pivots G P x).card)).card : ℝ) ≤
      9 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P := by
  classical
  set X2 := (exRoots G P).filter (fun x => 2 ≤ (pivots G P x).card)
  have hex : ∀ x ∈ X2, ∃ a ∈ pivots G P x, ∃ b ∈ pivots G P x, a ≠ b := by
    intro x hx
    have hlt : 1 < (pivots G P x).card := by
      have := (mem_filter.1 hx).2; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hlt
    exact ⟨a, ha, b, hb, hab⟩
  let φ : V → List V := fun x =>
    if h : x ∈ X2 then
      let a := (hex x h).choose
      let b := (hex x h).choose_spec.2.choose
      [a, x, b]
    else []
  have hinj : Set.InjOn φ (X2 : Set V) := by
    intro x hx y hy hxy
    simp only [φ, dif_pos (mem_coe.1 hx), dif_pos (mem_coe.1 hy), List.cons.injEq] at hxy
    exact hxy.2.1
  have hQ : ∀ π ∈ X2.image φ, π.length = 2 + 1 ∧ π.Nodup ∧ π.IsChain G.Adj ∧
      (∃ a ∈ P, π.head? = some a) ∧ (∃ b ∈ P, π.getLast? = some b) ∧ (∃ z ∈ π, z ∉ P) := by
    intro π hπ
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hπ
    have hxX : x ∈ exRoots G P := (mem_filter.1 hx).1
    have hxP : x ∉ P := fun h => ((mem_exRoots_iff G).1 hxX).1 (List.mem_toFinset.2 h)
    set a := (hex x hx).choose
    have ha : a ∈ pivots G P x := (hex x hx).choose_spec.1
    set b := (hex x hx).choose_spec.2.choose
    have hb : b ∈ pivots G P x := (hex x hx).choose_spec.2.choose_spec.1
    have hab : a ≠ b := (hex x hx).choose_spec.2.choose_spec.2
    have haP : a ∈ P := List.mem_toFinset.1 (mem_filter.1 ha).1
    have hbP : b ∈ P := List.mem_toFinset.1 (mem_filter.1 hb).1
    have hax : G.Adj x a := (mem_filter.1 ha).2
    have hbx : G.Adj x b := (mem_filter.1 hb).2
    have hxa : x ≠ a := fun h => hxP (h ▸ haP)
    have hxb : x ≠ b := fun h => hxP (h ▸ hbP)
    simp only [φ, dif_pos hx]
    refine ⟨rfl, ?_, ?_, ⟨a, haP, rfl⟩, ⟨b, hbP, rfl⟩, ⟨x, by simp, hxP⟩⟩
    · change [a, x, b].Nodup
      simp [List.nodup_cons, hxa.symm, hab, hxb]
    · change ([a, x, b] : List V).IsChain G.Adj
      exact List.isChain_cons_cons.2 ⟨hax.symm, List.isChain_cons_cons.2 ⟨hbx, by simp⟩⟩
  have hwd : ∀ π ∈ X2.image φ, Walks.wd d π = ((d : ℝ)⁻¹) ^ 2 := by
    intro π hπ
    have hlen := (hQ π hπ).1
    simp [Walks.wd, hlen]
  have hsum : (X2.card : ℝ) * ((d : ℝ)⁻¹) ^ 2 ≤ SCPathCount.pairLen G d P 2 := by
    calc (X2.card : ℝ) * ((d : ℝ)⁻¹) ^ 2
        = ∑ _x ∈ X2, ((d : ℝ)⁻¹) ^ 2 := by simp
      _ = ∑ π ∈ X2.image φ, Walks.wd d π := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun x hx => (hwd (φ x) (mem_image_of_mem φ hx)).symm
      _ ≤ SCPathCount.pairLen G d P 2 := sum_offPath_paths_le_pairLen G d P 2 (X2.image φ) hQ
  have hpc := pairLen_le_pcN1a G d P 2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  calc (X2.card : ℝ) = ((X2.card : ℝ) * ((d : ℝ)⁻¹) ^ 2) * (d : ℝ) ^ 2 := by field_simp
    _ ≤ (SCPathCount.pairLen G d P 2) * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsum hsq.le
    _ ≤ (((1 + ((2 : ℕ) : ℝ)) ^ 2) * SCPathCount.pcN1a d V G P) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hpc hsq.le
    _ = 9 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P := by norm_num; ring

/-! ### Telescoping identity for `bPlus` without obstruction (Term (i)) -/

lemma suffix_tail_of_le {α : Type*} {τ σ : List α} {u : α} (hs : τ <:+ u :: σ)
    (hlen : τ.length ≤ σ.length) : τ <:+ σ := by
  obtain ⟨t, ht⟩ := hs
  rcases t with _ | ⟨v, t'⟩
  · simp only [List.nil_append] at ht
    have := congrArg List.length ht
    simp only [List.length_cons] at this
    omega
  · simp only [List.cons_append, List.cons.injEq] at ht
    exact ⟨t', ht.2⟩

lemma sum_liveWt_ext_succ {a : V} {τ : List V} (_hτ : Walks.IsLive G a τ) {n : ℕ}
    (hn : τ.length ≤ n) (hn1 : 1 ≤ n) :
    ∑ σ ∈ (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length = n + 1), Walks.liveWt d σ =
      ∑ σ ∈ (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length = n),
        ∑ u ∈ Walks.freshNbrs G σ, Walks.liveWt d (u :: σ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := List.tail)
    (t := (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length = n))]
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [mem_filter, Walks.mem_liveSet] at hσ
    have hfib : ((Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length = n + 1)).filter
        (fun l => l.tail = σ) = (Walks.freshNbrs G σ).image (fun u => u :: σ) := by
      ext l
      simp only [mem_filter, Walks.mem_liveSet, mem_image]
      constructor
      · rintro ⟨⟨hl, _, hlen⟩, ht⟩
        rcases l with _ | ⟨u, σ'⟩
        · simp at hlen
        · simp only [List.tail_cons] at ht
          subst ht
          refine ⟨u, ?_, rfl⟩
          rcases σ' with _ | ⟨v, rest⟩
          · exact absurd hσ.1.1 (by simp)
          · simp only [Walks.freshNbrs, mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨(List.isChain_cons_cons.1 hl.2.2).1.symm, (List.nodup_cons.1 hl.2.1).1⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨Walks.live_cons_fresh hσ.1 hu, hσ.2.1.trans (List.suffix_cons u σ),
          by simp [hσ.2.2]⟩, rfl⟩
    rw [hfib, Finset.sum_image]
    intro u _ u' _ h; simpa using h
  · intro l hl
    simp only [mem_filter, Walks.mem_liveSet] at hl ⊢
    obtain ⟨hl, hs, hlen⟩ := hl
    rcases l with _ | ⟨u, σ⟩
    · simp at hlen
    · simp only [List.tail_cons, List.length_cons] at hlen ⊢
      have hne : σ ≠ [] := by intro h; subst h; simp at hlen; omega
      have hlen' : σ.length = n := by omega
      exact ⟨Walks.live_of_suffix hl (List.suffix_cons u σ) hne,
        suffix_tail_of_le hs (by omega), hlen'⟩

lemma liveWt_sub_ext_eq_sum_disp {a : V} {τ : List V} (hτ : Walks.IsLive G a τ)
    (hτ2 : τ.length = 2) (m : ℕ) :
    Walks.liveWt d τ -
        ∑ σ ∈ (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length = m + 2),
          Walks.liveWt d σ =
      ∑ σ ∈ (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length ≤ m + 1),
        Walks.disp G d σ := by
  induction m with
  | zero =>
    have hL2 : (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length = 2) = {τ} := by
      ext l
      simp only [mem_filter, Walks.mem_liveSet, mem_singleton]
      constructor
      · rintro ⟨_, hs, hlen⟩; exact (hs.eq_of_length (by omega)).symm
      · rintro rfl; exact ⟨hτ, List.suffix_refl _, hτ2⟩
    have hL1 : (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length ≤ 1) = ∅ := by
      refine eq_empty_of_forall_notMem fun l hl => ?_
      have := (mem_filter.1 hl).2.1.length_le
      have := (mem_filter.1 hl).2.2
      omega
    rw [zero_add, zero_add, hL2, hL1, sum_singleton, sum_empty, sub_self]
  | succ m ih =>
    have hsplit : ∑ σ ∈ (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length ≤ m + 2),
          Walks.disp G d σ =
        ∑ σ ∈ (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length ≤ m + 1),
          Walks.disp G d σ +
        ∑ σ ∈ (Walks.liveSet G a).filter (fun l => τ <:+ l ∧ l.length = m + 2),
          Walks.disp G d σ := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h1 : τ <:+ σ
      · by_cases h2 : σ.length ≤ m + 1
        · rw [if_pos ⟨h1, by omega⟩, if_pos ⟨h1, h2⟩, if_neg (by omega), add_zero]
        · by_cases h3 : σ.length = m + 2
          · rw [if_pos ⟨h1, by omega⟩, if_neg (by omega), if_pos ⟨h1, h3⟩, zero_add]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1),
          add_zero]
    rw [show m + 1 + 1 = m + 2 by omega, hsplit, ← ih]
    have hstep := sum_liveWt_ext_succ G d hτ (n := m + 2) (by omega) (by omega)
    rw [show m + 1 + 2 = m + 2 + 1 by omega, hstep]
    simp only [Walks.disp, Finset.sum_sub_distrib]
    ring

lemma sum_S0_eq_mul_liveWt {a x : V} (hadj : G.Adj a x) (J : ℕ) :
    ∑ _l ∈ (Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ a ∉ l), ((d : ℝ)⁻¹) ^ J =
      ((d : ℝ) + 1) *
        ∑ σ ∈ (Walks.liveSet G a).filter (fun σ => [x, a] <:+ σ ∧ σ.length = J + 2),
          Walks.liveWt d σ := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun l _ => (a :: l).reverse) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_filter, Walks.mem_pfrom, Walks.mem_liveSet, Walks.IsLive] at hl ⊢
    obtain ⟨⟨hh, hnd, hch⟩, hlen, ha⟩ := hl
    rcases l with _ | ⟨y, t⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst y
      have hnd' : (a :: x :: t).Nodup := List.nodup_cons.2 ⟨ha, hnd⟩
      have hch' : (a :: x :: t).IsChain G.Adj := List.isChain_cons_cons.2 ⟨hadj, hch⟩
      refine ⟨⟨?_, List.nodup_reverse.2 hnd',
        List.isChain_reverse.2 (hch'.imp fun _ _ h => h.symm)⟩, ?_, ?_⟩
      · rw [List.getLast?_reverse]; rfl
      · refine ⟨t.reverse, ?_⟩
        simp [List.reverse_cons]
      · simp only [List.length_reverse, List.length_cons] at hlen ⊢; omega
  · intro l₁ _ l₂ _ h
    have h' := congrArg List.reverse h
    simp only [List.reverse_reverse, List.cons.injEq] at h'
    exact h'.2
  · intro σ hσ
    simp only [mem_filter, Walks.mem_liveSet, Walks.IsLive] at hσ
    obtain ⟨⟨_, hnd, hch⟩, hsuf, hlen⟩ := hσ
    obtain ⟨pre, hpre⟩ := hsuf
    refine ⟨x :: pre.reverse, ?_, ?_⟩
    · simp only [mem_filter, Walks.mem_pfrom]
      have hrev : σ.reverse = a :: x :: pre.reverse := by
        rw [← hpre]; simp [List.reverse_append]
      have hnd' : (a :: x :: pre.reverse).Nodup := hrev ▸ List.nodup_reverse.2 hnd
      have hch' : (a :: x :: pre.reverse).IsChain G.Adj :=
        hrev ▸ List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)
      refine ⟨⟨rfl, (List.nodup_cons.1 hnd').2, (List.isChain_cons_cons.1 hch').2⟩, ?_,
        (List.nodup_cons.1 hnd').1⟩
      have := congrArg List.length hrev
      simp only [List.length_reverse, List.length_cons] at this ⊢
      omega
    · rw [← hpre]; simp [List.reverse_cons]
  · intro l hl
    have hlen := (mem_filter.1 hl).2.1
    simp only [Walks.liveWt, List.length_reverse, List.length_cons, hlen]
    rw [if_neg (by omega), show J + 1 + 1 - 2 = J by omega]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Term (i) exact identity: `1 - ∑_{l ∈ S₀} d^{-J} = (d + 1) ∑_{[x, a] <:+ σ, |σ| ≤ J+1} disp σ`. -/
lemma one_sub_S0_eq_disp {a x : V} (hadj : G.Adj a x) (J : ℕ) :
    1 - ∑ _l ∈ (Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ a ∉ l), ((d : ℝ)⁻¹) ^ J =
      ((d : ℝ) + 1) *
        ∑ σ ∈ (Walks.liveSet G a).filter (fun σ => [x, a] <:+ σ ∧ σ.length ≤ J + 1),
          Walks.disp G d σ := by
  have hτ : Walks.IsLive G a [x, a] :=
    ⟨rfl, List.nodup_cons.2 ⟨by simp [hadj.ne.symm], List.nodup_singleton _⟩,
      List.isChain_cons_cons.2 ⟨hadj.symm, by simp⟩⟩
  have htel := liveWt_sub_ext_eq_sum_disp G d hτ rfl J
  have hwτ : Walks.liveWt d ([x, a] : List V) = ((d : ℝ) + 1)⁻¹ := by
    simp [Walks.liveWt]
  rw [hwτ] at htel
  rw [sum_S0_eq_mul_liveWt G d hadj J, ← htel, mul_sub]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma bPlus_nonneg {hd : 1 ≤ d} (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V) {a x : V}
    (hadj : G.Adj a x) (J : ℕ) : 0 ≤ bPlus G d O a x J := by
  unfold bPlus
  have hsub : (Walks.pfrom G x).filter
      (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O) ⊆
      (Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ a ∉ l) := by
    intro l hl; simp only [mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1, hl.2.2.1⟩
  have hle : ∑ _l ∈ (Walks.pfrom G x).filter
        (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O), ((d : ℝ)⁻¹) ^ J ≤
      ∑ _l ∈ (Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ a ∉ l), ((d : ℝ)⁻¹) ^ J :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h0 : 0 ≤ 1 - ∑ _l ∈ (Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ a ∉ l),
      ((d : ℝ)⁻¹) ^ J := by
    rw [one_sub_S0_eq_disp G d hadj J]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ hσ =>
      Walks.disp_nonneg a hd hdeg (mem_filter.1 hσ).1)
  linarith

lemma bPlus_le_one (O : Finset V) (a x : V) (J : ℕ) : bPlus G d O a x J ≤ 1 := by
  unfold bPlus
  have h0 : 0 ≤ ∑ _l ∈ (Walks.pfrom G x).filter
      (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O), ((d : ℝ)⁻¹) ^ J :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

lemma bExt_bounds {hd : 1 ≤ d} (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) {x : V}
    (hx : x ∈ exRoots G P) (J : ℕ) : 0 ≤ bExt G d P x J ∧ bExt G d P x J ≤ 1 := by
  unfold bExt
  split_ifs with h2
  · exact ⟨zero_le_one, le_rfl⟩
  · have hne := pivots_nonempty_of_mem_exRoots G hx
    have hcard : (pivots G P x).card = 1 := by
      have hpos := Finset.card_pos.2 hne
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
    have hadj : G.Adj a x := by
      have : a ∈ pivots G P x := by rw [ha]; exact mem_singleton_self a
      exact (mem_filter.1 this).2.symm
    rw [ha, Finset.sum_singleton]
    exact ⟨bPlus_nonneg G d (hd := hd) hdeg _ hadj J, bPlus_le_one G d _ a x J⟩

/-! ### First-hit prefix decomposition for Term (ii) -/

def takeToHit (O : Finset V) : List V → List V
  | [] => []
  | u :: rest => if u ∈ O then [u] else u :: takeToHit O rest

lemma takeToHit_prefix (O : Finset V) : ∀ t : List V, takeToHit O t <+: t
  | [] => List.prefix_refl _
  | u :: rest => by
    simp only [takeToHit]
    split_ifs
    · exact ⟨rest, rfl⟩
    · exact List.cons_prefix_cons.2 ⟨rfl, takeToHit_prefix O rest⟩

lemma takeToHit_spec (O : Finset V) : ∀ {t : List V}, (∃ v ∈ t, v ∈ O) →
    takeToHit O t ≠ [] ∧
    (∃ z ∈ O, (takeToHit O t).getLast? = some z) ∧
    (∀ v ∈ (takeToHit O t).dropLast, v ∉ O)
  | [], ⟨_, hv, _⟩ => absurd hv (by simp)
  | u :: rest, h => by
    simp only [takeToHit]
    split_ifs with hu
    · exact ⟨by simp, ⟨u, hu, rfl⟩, by simp⟩
    · obtain ⟨v, hv, hvO⟩ := h
      have hv' : v ∈ rest := by
        rcases List.mem_cons.1 hv with rfl | h1
        · exact absurd hvO hu
        · exact h1
      obtain ⟨hne, ⟨z, hzO, hzlast⟩, hdrop⟩ := takeToHit_spec O ⟨v, hv', hvO⟩
      refine ⟨by simp, ⟨z, hzO, ?_⟩, ?_⟩
      · rw [List.getLast?_cons, hzlast]; rfl
      · intro w hw
        rw [List.dropLast_cons_of_ne_nil hne] at hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hu
        · exact hdrop w hw'

def firstHitPre (O : Finset V) : List V → List V
  | [] => []
  | x :: t => x :: takeToHit O t

lemma firstHitPre_spec (O : Finset V) {x : V} {l : List V} (hl : l ∈ Walks.pfrom G x)
    (hhit : ∃ v ∈ l.tail, v ∈ O) :
    firstHitPre O l <+: l ∧
    firstHitPre O l ∈ Walks.pfrom G x ∧
    2 ≤ (firstHitPre O l).length ∧
    (firstHitPre O l).length ≤ l.length ∧
    (firstHitPre O l).getLastD x ∈ O ∧
    (∀ v ∈ (firstHitPre O l).tail.dropLast, v ∉ O) := by
  obtain ⟨hh, hnd, hch⟩ := Walks.mem_pfrom.1 hl
  rcases l with _ | ⟨y, t⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst y
    simp only [List.tail_cons] at hhit
    obtain ⟨hne, ⟨z, hzO, hzlast⟩, hdrop⟩ := takeToHit_spec O hhit
    have hpre : firstHitPre O (x :: t) <+: x :: t :=
      List.cons_prefix_cons.2 ⟨rfl, takeToHit_prefix O t⟩
    refine ⟨hpre, Walks.mem_pfrom.2 ⟨rfl, hnd.sublist hpre.sublist,
      isChain_of_prefix hpre hch⟩, ?_, hpre.length_le, ?_, ?_⟩
    · simp only [firstHitPre, List.length_cons]
      have := List.length_pos_iff.2 hne; omega
    · have hgl : (firstHitPre O (x :: t)).getLast? = some z := by
        simp only [firstHitPre, List.getLast?_cons, hzlast]; rfl
      rw [(Walks.getLastD_eq_iff (by simp [firstHitPre])).2 hgl]
      exact hzO
    · simpa [firstHitPre] using hdrop

/-- Term (ii) bound for a single singly attached root `x`: fiberwise via `firstHitPre` and
`card_pfrom_ext_le`. -/
lemma sum_Sh_le_firstHit {hd : 1 ≤ d} (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V)
    (a x : V) (J : ℕ) :
    ∑ _l ∈ (Walks.pfrom G x).filter
        (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∃ v ∈ l.tail, v ∈ O), ((d : ℝ)⁻¹) ^ J ≤
      ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.length ≤ J + 1 ∧ a ∉ γ ∧
          γ.getLastD x ∈ O ∧ ∀ v ∈ γ.tail.dropLast, v ∉ O), Walks.wd d γ := by
  set Sh := (Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∃ v ∈ l.tail, v ∈ O)
  set H1 := (Walks.pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.length ≤ J + 1 ∧ a ∉ γ ∧
    γ.getLastD x ∈ O ∧ ∀ v ∈ γ.tail.dropLast, v ∉ O)
  have hmaps : ∀ l ∈ Sh, firstHitPre O l ∈ H1 := by
    intro l hl
    simp only [Sh, H1, mem_filter] at hl ⊢
    obtain ⟨hlp, hlen, ha, hhit⟩ := hl
    obtain ⟨hpre, hp', h2, hle, hlast, hdrop⟩ := firstHitPre_spec G O hlp hhit
    exact ⟨hp', h2, by omega, fun h => ha (hpre.subset h), hlast, hdrop⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun γ hγ => ?_
  simp only [H1, mem_filter] at hγ
  obtain ⟨_, h2, hle, _, _, _⟩ := hγ
  have hsub : Sh.filter (fun l => firstHitPre O l = γ) ⊆
      (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = γ.length + (J + 1 - γ.length)) := by
    intro l hl
    simp only [Sh, mem_filter] at hl ⊢
    obtain ⟨⟨hlp, hlen, _, hhit⟩, hf⟩ := hl
    have hpre := (firstHitPre_spec G O hlp hhit).1
    rw [hf] at hpre
    exact ⟨hlp, hpre, by omega⟩
  have hcard : (Sh.filter (fun l => firstHitPre O l = γ)).card ≤ d ^ (J + 1 - γ.length) :=
    (card_le_card hsub).trans (card_pfrom_ext_le G hdeg x γ h2 (J + 1 - γ.length))
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [Finset.sum_const, nsmul_eq_mul]
  calc ((Sh.filter (fun l => firstHitPre O l = γ)).card : ℝ) * ((d : ℝ)⁻¹) ^ J
      ≤ ((d ^ (J + 1 - γ.length) : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = Walks.wd d γ := by
        unfold Walks.wd
        push_cast
        have hsplit : J = (J + 1 - γ.length) + (γ.length - 1) := by omega
        conv_lhs => arg 2; rw [hsplit, pow_add]
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0, one_pow, one_mul]

/-- A first-hit path in `P ∪ X` from a singly attached root `x` (avoiding its unique pivot `a`)
cannot end in `P`, so it ends in `X` and stays completely outside `P`. -/
lemma firstHit_in_exRoots {P : List V} {x a : V} (hx : x ∈ exRoots G P)
    (hpiv : pivots G P x = {a}) {γ : List V} (hγ : γ ∈ Walks.pfrom G x)
    (h2 : 2 ≤ γ.length) (ha : a ∉ γ) (hlast : γ.getLastD x ∈ P.toFinset ∪ exRoots G P)
    (hdrop : ∀ v ∈ γ.tail.dropLast, v ∉ P.toFinset ∪ exRoots G P) :
    γ.getLastD x ∈ exRoots G P ∧ ∀ v ∈ γ, v ∉ P.toFinset := by
  obtain ⟨hh, _, hch⟩ := Walks.mem_pfrom.1 hγ
  have hne : γ ≠ [] := Walks.ne_nil_of_head hh
  set z := γ.getLastD x
  have hgl : γ.getLast? = some z := (Walks.getLastD_eq_iff hne).1 rfl
  have hz_notP : z ∉ P.toFinset := by
    intro hzP
    have hdl_ne : γ.dropLast ≠ [] := by
      intro h; have := γ.length_dropLast; rw [h] at this; simp at this; omega
    have hz_gl : γ.getLast hne = z := by
      rw [List.getLast?_eq_some_getLast hne] at hgl; exact Option.some.inj hgl
    have hdl_eq : γ = γ.dropLast ++ [z] := by
      rw [← hz_gl]; exact (List.dropLast_append_getLast hne).symm
    have hadj_dl : G.Adj (γ.dropLast.getLast hdl_ne) z := by
      rw [hdl_eq] at hch
      exact (List.isChain_append.1 hch).2.2 _ (List.getLast?_eq_some_getLast hdl_ne) z rfl
    rcases γ with _ | ⟨y, t⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst y
      rcases t with _ | ⟨w, t'⟩
      · simp at h2
      · rcases t' with _ | ⟨w2, t''⟩
        · -- length 2: `γ = [x, w]`, so `z = w` and `G.Adj x w`
          have hzw : w = z := by
            have : ([x, w] : List V).getLast? = some w := rfl
            exact Option.some.inj (this.symm.trans hgl)
          rw [← hzw] at hzP
          have hxw : G.Adj x w := (List.isChain_cons_cons.1 hch).1
          have hw_piv : w ∈ pivots G P x := mem_filter.2 ⟨hzP, hxw⟩
          rw [hpiv, mem_singleton] at hw_piv
          subst hw_piv
          exact ha (by simp)
        · -- length ≥ 3: `γ.dropLast.getLast` is in `γ.tail.dropLast`
          set p' := (x :: w :: w2 :: t'').dropLast.getLast hdl_ne
          have hp'_mem : p' ∈ (x :: w :: w2 :: t'').tail.dropLast := by
            simp only [p', List.tail_cons, List.dropLast_cons_of_ne_nil (by simp : w :: w2 :: t'' ≠ [])]
            have hne2 : (w :: w2 :: t'').dropLast ≠ [] := by simp
            rw [List.getLast_cons hne2]
            exact List.getLast_mem hne2
          have hp'_notO := hdrop p' hp'_mem
          have hp'_notP : p' ∉ P.toFinset := fun h => hp'_notO (mem_union_left _ h)
          have hp'_inX : p' ∈ exRoots G P :=
            (mem_exRoots_iff G).2 ⟨hp'_notP, z, hzP, hadj_dl.symm⟩
          exact hp'_notO (mem_union_right _ hp'_inX)
  have hzX : z ∈ exRoots G P := (mem_union.1 hlast).resolve_left hz_notP
  refine ⟨hzX, fun v hv => ?_⟩
  rcases γ with _ | ⟨y, t⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst y
    rcases List.mem_cons.1 hv with rfl | hvt
    · exact ((mem_exRoots_iff G).1 hx).1
    · have ht_ne : t ≠ [] := by intro h; subst h; simp at hvt
      have ht_eq := List.dropLast_append_getLast ht_ne
      rw [← ht_eq, List.mem_append] at hvt
      rcases hvt with h1 | h2'
      · exact fun h => hdrop v (by simpa using h1) (mem_union_left _ h)
      · rw [List.mem_singleton] at h2'
        have : t.getLast ht_ne = z := by
          have h1 : (x :: t).getLast? = some (t.getLast ht_ne) := by
            rw [List.getLast?_cons, List.getLast?_eq_some_getLast ht_ne]; rfl
          exact Option.some.inj (h1.symm.trans hgl)
        rw [h2', this]
        exact hz_notP

/-- Compare the weights after reversal on an arbitrary source set. -/
private lemma reversed_disp_bound (a : V) (J : ℕ) (Sdp : Finset (V × List V))
    (hd1 : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hmap : ∀ xγ ∈ Sdp, (a :: xγ.2).reverse ∈
      (Walks.liveSet G a).filter (fun σ => σ.length ≤ J + 2))
    (hinj : ∀ p ∈ Sdp, ∀ q ∈ Sdp, (a :: p.2).reverse = (a :: q.2).reverse → p = q)
    (hle_wt : ∀ xγ ∈ Sdp, Walks.wd d xγ.2 ≤
      (d : ℝ) * ((d : ℝ) + 1) * Walks.disp G d (a :: xγ.2).reverse) :
    ∑ xγ ∈ Sdp, Walks.wd d xγ.2 ≤
      (d : ℝ) * ((d : ℝ) + 1) * Walks.failProb G d (J + 2) a := by
  let L := (Walks.liveSet G a).filter (fun σ => σ.length ≤ J + 2)
  have hnn : ∀ σ ∈ L, 0 ≤ (d : ℝ) * ((d : ℝ) + 1) * Walks.disp G d σ := by
    intro σ hσ
    exact mul_nonneg (by positivity) (Walks.disp_nonneg a hd1 hdeg (mem_filter.1 hσ).1)
  have h := Walks.sum_le_of_inj (S := Sdp) (T := L)
    (f := fun xγ : V × List V => Walks.wd d xγ.2)
    (g := fun σ : List V => (d : ℝ) * ((d : ℝ) + 1) * Walks.disp G d σ)
    (fun xγ : V × List V => (a :: xγ.2).reverse) hnn hmap hinj hle_wt
  rw [← Finset.mul_sum] at h
  exact h.trans_eq (congrArg (fun u : ℝ => (d : ℝ) * ((d : ℝ) + 1) * u)
    (Walks.sum_disp_len (G := G) d a (J + 2)))

set_option maxHeartbeats 750000 in
/-- Combined per-`J` bound over all singly attached exterior roots `X1`. -/
lemma sum_X1_bPlus_le {hd : 2 ≤ d} (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) (J : ℕ) :
    ∑ x ∈ (exRoots G P).filter (fun x => ¬ 2 ≤ (pivots G P x).card),
        bExt G d P x J ≤
      (((d : ℝ) + 1) ^ 2) * (∑ a ∈ P.toFinset, Walks.failProb G d (J + 2) a) +
        (d : ℝ) ^ 2 * (((J : ℝ) + 3) ^ 3) * SCPathCount.pcN1a d V G P := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set X1 := (exRoots G P).filter (fun x => ¬ 2 ≤ (pivots G P x).card)
  set O := P.toFinset ∪ exRoots G P
  -- Unique pivot for each `x ∈ X1`, and a chosen pivot for each `z ∈ exRoots G P`
  have hx1_piv : ∀ x ∈ X1, ∃ a, pivots G P x = {a} := by
    intro x hx
    have hne := pivots_nonempty_of_mem_exRoots G (mem_filter.1 hx).1
    have hlt := (mem_filter.1 hx).2
    have hpos := Finset.card_pos.2 hne
    exact Finset.card_eq_one.1 (by omega)
  let piv1 : V → V := fun x => if h : x ∈ X1 then (hx1_piv x h).choose else x
  have hpiv1_eq : ∀ x ∈ X1, pivots G P x = {piv1 x} := fun x hx => by
    simp only [piv1, dif_pos hx]; exact (hx1_piv x hx).choose_spec
  have hpiv1_mem : ∀ x ∈ X1, piv1 x ∈ P.toFinset ∧ G.Adj (piv1 x) x := fun x hx => by
    have h : piv1 x ∈ pivots G P x := by rw [hpiv1_eq x hx]; exact mem_singleton_self _
    exact ⟨(mem_filter.1 h).1, (mem_filter.1 h).2.symm⟩
  let pivOf : V → V := fun z =>
    if h : z ∈ exRoots G P then (pivots_nonempty_of_mem_exRoots G h).choose else z
  have hpivOf : ∀ z ∈ exRoots G P, pivOf z ∈ P.toFinset ∧ G.Adj z (pivOf z) := fun z hz => by
    simp only [pivOf, dif_pos hz]
    have h := (pivots_nonempty_of_mem_exRoots G hz).choose_spec
    exact ⟨(mem_filter.1 h).1, (mem_filter.1 h).2⟩
  -- Split each `x ∈ X1` into Term (i) + Term (ii)
  let H1 : V → Finset (List V) := fun x =>
    (Walks.pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.length ≤ J + 1 ∧ piv1 x ∉ γ ∧
      γ.getLastD x ∈ O ∧ ∀ v ∈ γ.tail.dropLast, v ∉ O)
  let T1 : V → ℝ := fun x =>
    ((d : ℝ) + 1) * ∑ σ ∈ (Walks.liveSet G (piv1 x)).filter
        (fun σ => [x, piv1 x] <:+ σ ∧ σ.length ≤ J + 1), Walks.disp G d σ
  have hsplit_x : ∀ x ∈ X1, bExt G d P x J ≤ T1 x + ∑ γ ∈ H1 x, Walks.wd d γ := by
    intro x hx
    have hnot2 : ¬ 2 ≤ (pivots G P x).card := (mem_filter.1 hx).2
    unfold bExt
    rw [if_neg hnot2, hpiv1_eq x hx, Finset.sum_singleton]
    unfold bPlus
    set S0 := (Walks.pfrom G x).filter (fun l => l.length = J + 1 ∧ piv1 x ∉ l)
    set Sp := (Walks.pfrom G x).filter
      (fun l => l.length = J + 1 ∧ piv1 x ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)
    set Sh := (Walks.pfrom G x).filter
      (fun l => l.length = J + 1 ∧ piv1 x ∉ l ∧ ∃ v ∈ l.tail, v ∈ O)
    have hpart : ∑ _l ∈ S0, ((d : ℝ)⁻¹) ^ J =
        ∑ _l ∈ Sp, ((d : ℝ)⁻¹) ^ J + ∑ _l ∈ Sh, ((d : ℝ)⁻¹) ^ J := by
      have hunion : S0 = Sp ∪ Sh := by
        ext l
        simp only [S0, Sp, Sh, mem_union, mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases h : ∀ v ∈ l.tail, v ∉ O
          · exact Or.inl ⟨h1, h2, h3, h⟩
          · simp only [not_forall, not_not] at h
            obtain ⟨v, hv, hvO⟩ := h
            exact Or.inr ⟨h1, h2, h3, v, hv, hvO⟩
        · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
      have hdisj : Disjoint Sp Sh := by
        rw [Finset.disjoint_left]; intro l h1 h2
        simp only [Sp, Sh, mem_filter] at h1 h2
        obtain ⟨v, hv, hvO⟩ := h2.2.2.2
        exact h1.2.2.2 v hv hvO
      rw [hunion, Finset.sum_union hdisj]
    have hterm1 := one_sub_S0_eq_disp G d (hpiv1_mem x hx).2 J
    have hterm2 := sum_Sh_le_firstHit G d (hd := hd1) hdeg O (piv1 x) x J
    change 1 - ∑ _l ∈ Sp, ((d : ℝ)⁻¹) ^ J ≤ T1 x + ∑ γ ∈ H1 x, Walks.wd d γ
    linarith
  -- Bound ∑ x ∈ X1, T1 x
  have hT1 : ∑ x ∈ X1, T1 x ≤ ((d : ℝ) + 1) * ∑ a ∈ P.toFinset, Walks.failProb G d (J + 2) a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := piv1) (t := P.toFinset)
      (fun x hx => (hpiv1_mem x hx).1), Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have hpull : ∑ x ∈ X1.filter (fun x => piv1 x = a), T1 x =
        ((d : ℝ) + 1) * ∑ x ∈ X1.filter (fun x => piv1 x = a),
          ∑ σ ∈ (Walks.liveSet G a).filter (fun σ => [x, a] <:+ σ ∧ σ.length ≤ J + 1),
            Walks.disp G d σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [T1, (mem_filter.1 hx).2]
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdisj : Set.PairwiseDisjoint (X1.filter (fun x => piv1 x = a) : Set V)
        (fun x => (Walks.liveSet G a).filter (fun σ => [x, a] <:+ σ ∧ σ.length ≤ J + 1)) := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      exact hxy (Walks.suffix_cons_inj (mem_filter.1 h1).2.1 (mem_filter.1 h2).2.1)
    rw [← Finset.sum_biUnion hdisj]
    have hsub : (X1.filter (fun x => piv1 x = a)).biUnion
        (fun x => (Walks.liveSet G a).filter (fun σ => [x, a] <:+ σ ∧ σ.length ≤ J + 1)) ⊆
        (Walks.liveSet G a).filter (fun σ => σ.length ≤ J + 2) := by
      intro σ hσ
      obtain ⟨_, _, hσ'⟩ := mem_biUnion.1 hσ
      simp only [mem_filter] at hσ' ⊢
      exact ⟨hσ'.1, by omega⟩
    calc ∑ σ ∈ (X1.filter (fun x => piv1 x = a)).biUnion _, Walks.disp G d σ
        ≤ ∑ σ ∈ (Walks.liveSet G a).filter (fun σ => σ.length ≤ J + 2), Walks.disp G d σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun σ hσ _ => Walks.disp_nonneg a hd1 hdeg (mem_filter.1 hσ).1
      _ = Walks.failProb G d (J + 2) a := Walks.sum_disp_len d a (J + 2)
  -- Split H1 x into same pivot (`pivOf (γ.getLastD x) = piv1 x`) and different pivot
  let H1s : V → Finset (List V) := fun x =>
    (H1 x).filter (fun γ => pivOf (γ.getLastD x) = piv1 x)
  let H1d : V → Finset (List V) := fun x =>
    (H1 x).filter (fun γ => pivOf (γ.getLastD x) ≠ piv1 x)
  have hH1_split : ∀ x ∈ X1, ∑ γ ∈ H1 x, Walks.wd d γ =
      ∑ γ ∈ H1s x, Walks.wd d γ + ∑ γ ∈ H1d x, Walks.wd d γ := fun x _ =>
    (Finset.sum_filter_add_sum_filter_not (H1 x)
      (fun γ => pivOf (γ.getLastD x) = piv1 x) (Walks.wd d)).symm
  -- Subcase (ii.1): same pivot → repeat of `a` in `backs`, paid by `d(d+1) failProb G d (J+2) a`
  have hSame : ∑ x ∈ X1, ∑ γ ∈ H1s x, Walks.wd d γ ≤
      (d : ℝ) * ((d : ℝ) + 1) * ∑ a ∈ P.toFinset, Walks.failProb G d (J + 2) a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := piv1) (t := P.toFinset)
      (fun x hx => (hpiv1_mem x hx).1), Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Walks.sum_dp (f := fun xγ => Walks.wd d xγ.2)]
    set Sdp := Walks.dp (X1.filter (fun x => piv1 x = a)) H1s
    have hmap : ∀ xγ ∈ Sdp, (a :: xγ.2).reverse ∈
        (Walks.liveSet G a).filter (fun σ => σ.length ≤ J + 2) := by
      intro xγ hxγ
      rw [Walks.mem_dp] at hxγ
      obtain ⟨hxF, hγs⟩ := hxγ
      have hx : xγ.1 ∈ X1 := (mem_filter.1 hxF).1
      have hpa : piv1 xγ.1 = a := (mem_filter.1 hxF).2
      have hγ := (mem_filter.1 hγs).1
      simp only [H1, mem_filter, Walks.mem_pfrom] at hγ
      obtain ⟨⟨hh, hnd, hch⟩, _, hle, ha_not, _, _⟩ := hγ
      rw [hpa] at ha_not
      have hadj : G.Adj a xγ.1 := hpa ▸ (hpiv1_mem xγ.1 hx).2
      have hnd' : (a :: xγ.2).Nodup := List.nodup_cons.2 ⟨ha_not, hnd⟩
      have hch' : (a :: xγ.2).IsChain G.Adj := by
        rcases h : xγ.2 with _ | ⟨y, t⟩
        · rw [h] at hh; simp at hh
        · rw [h] at hh hch
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
      simp only [mem_filter, Walks.mem_liveSet, Walks.IsLive]
      refine ⟨⟨by rw [List.getLast?_reverse]; rfl, List.nodup_reverse.2 hnd',
        List.isChain_reverse.2 (hch'.imp fun _ _ h => h.symm)⟩, ?_⟩
      simp only [List.length_reverse, List.length_cons]; omega
    have hinj : ∀ p ∈ Sdp, ∀ q ∈ Sdp, (a :: p.2).reverse = (a :: q.2).reverse → p = q := by
      intro p hp q hq heq
      have h2 : p.2 = q.2 := by
        have := congrArg List.reverse heq
        simp only [List.reverse_reverse, List.cons.injEq] at this
        exact this.2
      rw [Walks.mem_dp] at hp hq
      have hp1 := (Walks.mem_pfrom.1 (mem_filter.1 (mem_filter.1 hp.2).1).1).1
      have hq1 := (Walks.mem_pfrom.1 (mem_filter.1 (mem_filter.1 hq.2).1).1).1
      rw [h2] at hp1
      have h1 : p.1 = q.1 := Option.some.inj (hp1.symm.trans hq1)
      exact Prod.ext h1 h2
    have hle_wt : ∀ xγ ∈ Sdp,
        Walks.wd d xγ.2 ≤ (d : ℝ) * ((d : ℝ) + 1) * Walks.disp G d (a :: xγ.2).reverse := by
      intro xγ hxγ
      have hmem := hmap xγ hxγ
      have hlive : Walks.IsLive G a (a :: xγ.2).reverse :=
        (Walks.mem_liveSet G).1 (mem_filter.1 hmem).1
      rw [Walks.mem_dp] at hxγ
      obtain ⟨hxF, hγs⟩ := hxγ
      have hx : xγ.1 ∈ X1 := (mem_filter.1 hxF).1
      have hpa : piv1 xγ.1 = a := (mem_filter.1 hxF).2
      have hsame : pivOf (xγ.2.getLastD xγ.1) = a := hpa ▸ (mem_filter.1 hγs).2
      have hγ := (mem_filter.1 hγs).1
      simp only [H1, mem_filter] at hγ
      obtain ⟨hγp, h2, _, ha_not, hlast, hdrop⟩ := hγ
      rw [hpa] at ha_not
      have hX := (firstHit_in_exRoots G (mem_filter.1 hx).1 (hpa ▸ hpiv1_eq xγ.1 hx)
        hγp h2 ha_not hlast hdrop).1
      set z := xγ.2.getLastD xγ.1
      have hza : G.Adj z a := hsame ▸ (hpivOf z hX).2
      -- Show `a ∈ backs G (a :: xγ.2).reverse`
      have hback : a ∈ Walks.backs G (a :: xγ.2).reverse := by
        have hgl : xγ.2.getLast? = some z :=
          (Walks.getLastD_eq_iff (Walks.ne_nil_of_head (Walks.mem_pfrom.1 hγp).1)).1 rfl
        have hrev_len : 3 ≤ (a :: xγ.2).reverse.length := by
          simp only [List.length_reverse, List.length_cons]; omega
        rcases hr : (a :: xγ.2).reverse with _ | ⟨h1, _ | ⟨h2', rest⟩⟩
        · rw [hr] at hrev_len; simp at hrev_len
        · rw [hr] at hrev_len; simp at hrev_len
        · have hh1 : h1 = z := by
            have : (a :: xγ.2).reverse.head? = some z := by
              rw [List.head?_reverse, List.getLast?_cons, hgl]; rfl
            rw [hr] at this; exact Option.some.inj this
          subst hh1
          have ha_rest : a ∈ rest := by
            have hlast_rev : (a :: xγ.2).reverse.getLast? = some a := by
              rw [List.getLast?_reverse]; rfl
            rw [hr] at hlast_rev
            rcases rest with _ | ⟨r0, rs⟩
            · rw [hr] at hrev_len; simp at hrev_len
            · rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hlast_rev
              exact List.mem_of_getLast? hlast_rev
          simp only [Walks.backs, mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨hza, ha_rest⟩
      have hcard1 : (1 : ℝ) ≤ ((Walks.backs G (a :: xγ.2).reverse).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨a, hback⟩
      have hdisp := Walks.disp_ge_backs hd1 hdeg hlive
      have hwt : Walks.liveWt d (a :: xγ.2).reverse = ((d : ℝ) + 1)⁻¹ * Walks.wd d xγ.2 := by
        simp only [Walks.liveWt, Walks.wd, List.length_reverse, List.length_cons]
        rw [if_neg (by omega), show xγ.2.length + 1 - 2 = xγ.2.length - 1 by omega]
      have hpos_wt : 0 ≤ Walks.liveWt d (a :: xγ.2).reverse := Walks.liveWt_nonneg d _
      have h1 : Walks.liveWt d (a :: xγ.2).reverse / d ≤ Walks.disp G d (a :: xγ.2).reverse := by
        calc Walks.liveWt d (a :: xγ.2).reverse / d
            = Walks.liveWt d (a :: xγ.2).reverse * 1 / d := by ring
          _ ≤ Walks.liveWt d (a :: xγ.2).reverse * (Walks.backs G (a :: xγ.2).reverse).card / d :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard1 hpos_wt) hd0.le
          _ ≤ Walks.disp G d (a :: xγ.2).reverse := hdisp
      rw [hwt] at h1
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      calc Walks.wd d xγ.2 = (d : ℝ) * ((d : ℝ) + 1) * (((d : ℝ) + 1)⁻¹ * Walks.wd d xγ.2 / d) := by
            field_simp
        _ ≤ (d : ℝ) * ((d : ℝ) + 1) * Walks.disp G d (a :: xγ.2).reverse :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    exact reversed_disp_bound G d a J Sdp hd1 hdeg hmap hinj hle_wt
  -- Subcase (ii.2): different pivot → off-path route between core labels, paid by `pairLen`
  have hDiff : ∑ x ∈ X1, ∑ γ ∈ H1d x, Walks.wd d γ ≤
      (d : ℝ) ^ 2 * (((J : ℝ) + 3) ^ 3) * SCPathCount.pcN1a d V G P := by
    rw [← Walks.sum_dp (f := fun xγ => Walks.wd d xγ.2)]
    set Sdiff := Walks.dp X1 H1d
    let ψ : V × List V → List V := fun xγ => piv1 xγ.1 :: xγ.2 ++ [pivOf (xγ.2.getLastD xγ.1)]
    have hψ_inj : Set.InjOn ψ (Sdiff : Set (V × List V)) := by
      intro p hp q hq heq
      have hmid : p.2 = q.2 := by
        have h1 := congrArg (fun l => l.tail.dropLast) heq
        simpa [ψ] using h1
      rw [mem_coe, Walks.mem_dp] at hp hq
      have hp1 := (Walks.mem_pfrom.1 (mem_filter.1 (mem_filter.1 hp.2).1).1).1
      have hq1 := (Walks.mem_pfrom.1 (mem_filter.1 (mem_filter.1 hq.2).1).1).1
      rw [hmid] at hp1
      exact Prod.ext (Option.some.inj (hp1.symm.trans hq1)) hmid
    have hψ_spec : ∀ xγ ∈ Sdiff,
        (ψ xγ).length = xγ.2.length + 2 ∧ (ψ xγ).length ≤ J + 3 ∧ (ψ xγ).Nodup ∧
        (ψ xγ).IsChain G.Adj ∧ (∃ a ∈ P, (ψ xγ).head? = some a) ∧
        (∃ b ∈ P, (ψ xγ).getLast? = some b) ∧ (∃ z ∈ ψ xγ, z ∉ P) ∧
        Walks.wd d xγ.2 = (d : ℝ) ^ 2 * Walks.wd d (ψ xγ) := by
      intro xγ hxγ
      rw [Walks.mem_dp] at hxγ
      obtain ⟨hx, hγd⟩ := hxγ
      have hne_piv : pivOf (xγ.2.getLastD xγ.1) ≠ piv1 xγ.1 := (mem_filter.1 hγd).2
      have hγ := (mem_filter.1 hγd).1
      simp only [H1, mem_filter] at hγ
      obtain ⟨hγp, h2, hle, ha_not, hlast, hdrop⟩ := hγ
      obtain ⟨hh, hnd, hch⟩ := Walks.mem_pfrom.1 hγp
      obtain ⟨hzX, hγ_notP⟩ := firstHit_in_exRoots G (mem_filter.1 hx).1 (hpiv1_eq xγ.1 hx)
        hγp h2 ha_not hlast hdrop
      set a := piv1 xγ.1
      set z := xγ.2.getLastD xγ.1
      set b := pivOf z
      obtain ⟨haP, hax⟩ := hpiv1_mem xγ.1 hx
      obtain ⟨hbP, hzb⟩ := hpivOf z hzX
      have hlen : (ψ xγ).length = xγ.2.length + 2 := by simp [ψ]
      have hnd' : (ψ xγ).Nodup := by
        simp only [ψ, List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton,
          not_or, List.nodup_append]
        refine ⟨⟨ha_not, hne_piv.symm⟩, hnd, ⟨by simp, List.nodup_nil⟩, fun u hu v hv => ?_⟩
        subst hv
        exact fun h => hγ_notP u hu (h ▸ hbP)
      have hch' : (ψ xγ).IsChain G.Adj := by
        have hc1 : (a :: xγ.2).IsChain G.Adj := by
          rcases h : xγ.2 with _ | ⟨y, t⟩
          · rw [h] at hh; simp at hh
          · rw [h] at hh hch
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst hh
            exact List.isChain_cons_cons.2 ⟨hax, hch⟩
        have hgl : (a :: xγ.2).getLast? = some z := by
          rw [List.getLast?_cons, (Walks.getLastD_eq_iff (Walks.ne_nil_of_head hh)).1 rfl]; rfl
        exact List.isChain_append.2 ⟨hc1, by simp, fun u hu v hv => by
          have hu' : u = z := Option.some.inj (hu.symm.trans hgl)
          have hv' : v = b := (Option.some.inj hv).symm
          rw [hu', hv']; exact hzb⟩
      have hx_mem : xγ.1 ∈ ψ xγ := by
        simp only [ψ, List.cons_append, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (List.mem_of_head? hh))
      have hx_notP : xγ.1 ∉ P := fun h =>
        ((mem_exRoots_iff G).1 (mem_filter.1 hx).1).1 (List.mem_toFinset.2 h)
      have hwd : Walks.wd d xγ.2 = (d : ℝ) ^ 2 * Walks.wd d (ψ xγ) := by
        unfold Walks.wd
        rw [hlen, show xγ.2.length + 2 - 1 = (xγ.2.length - 1) + 2 by omega, pow_add]
        field_simp
      refine ⟨hlen, by omega, hnd', hch',
        ⟨a, List.mem_toFinset.1 haP, rfl⟩,
        ⟨b, List.mem_toFinset.1 hbP, by
          change ((a :: xγ.2) ++ [b]).getLast? = some b
          rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl⟩,
        ⟨xγ.1, hx_mem, hx_notP⟩, hwd⟩
    -- Group `Sdiff.image ψ` by edge length `l = π.length - 1 ∈ range (J + 3)`
    set Q := Sdiff.image ψ
    have hsumQ : ∑ xγ ∈ Sdiff, Walks.wd d xγ.2 = (d : ℝ) ^ 2 * ∑ π ∈ Q, Walks.wd d π := by
      rw [Finset.sum_image hψ_inj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun xγ hxγ => (hψ_spec xγ hxγ).2.2.2.2.2.2.2
    rw [hsumQ]
    have hmaps : ∀ π ∈ Q, π.length - 1 ∈ range (J + 3) := by
      intro π hπ
      obtain ⟨xγ, hxγ, rfl⟩ := mem_image.1 hπ
      have hle := (hψ_spec xγ hxγ).2.1
      have hlen := (hψ_spec xγ hxγ).1
      exact mem_range.2 (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hper : ∀ l ∈ range (J + 3),
        ∑ π ∈ Q.filter (fun π => π.length - 1 = l), Walks.wd d π ≤
          ((1 + (l : ℝ)) ^ 2) * SCPathCount.pcN1a d V G P := by
      intro l _
      refine (sum_offPath_paths_le_pairLen G d P l _ ?_).trans (pairLen_le_pcN1a G d P l)
      intro π hπ
      obtain ⟨hπQ, hl⟩ := mem_filter.1 hπ
      obtain ⟨xγ, hxγ, rfl⟩ := mem_image.1 hπQ
      obtain ⟨hlen, _, hnd, hch, ha, hb, hz, _⟩ := hψ_spec xγ hxγ
      exact ⟨by omega, hnd, hch, ha, hb, hz⟩
    have hsum_sq : ∑ l ∈ range (J + 3), ((1 + (l : ℝ)) ^ 2) ≤ ((J : ℝ) + 3) ^ 3 := by
      calc ∑ l ∈ range (J + 3), ((1 + (l : ℝ)) ^ 2)
          ≤ ∑ _l ∈ range (J + 3), ((J : ℝ) + 3) ^ 2 := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hl' : (l : ℝ) + 1 ≤ (J : ℝ) + 3 := by
              have : l < J + 3 := mem_range.1 hl
              exact_mod_cast (by omega : l + 1 ≤ J + 3)
            exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = ((J + 3 : ℕ) : ℝ) * ((J : ℝ) + 3) ^ 2 := by simp
        _ = ((J : ℝ) + 3) ^ 3 := by push_cast; ring
    calc (d : ℝ) ^ 2 * ∑ l ∈ range (J + 3),
            ∑ π ∈ Q.filter (fun π => π.length - 1 = l), Walks.wd d π
        ≤ (d : ℝ) ^ 2 * ∑ l ∈ range (J + 3), ((1 + (l : ℝ)) ^ 2) * SCPathCount.pcN1a d V G P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (by positivity)
      _ = (d : ℝ) ^ 2 * ((∑ l ∈ range (J + 3), ((1 + (l : ℝ)) ^ 2)) * SCPathCount.pcN1a d V G P) := by
          rw [← Finset.sum_mul]
      _ ≤ (d : ℝ) ^ 2 * (((J : ℝ) + 3) ^ 3 * SCPathCount.pcN1a d V G P) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsum_sq (le_trans zero_le_one (pcN1a_ge_one G d P)))
            (by positivity)
      _ = (d : ℝ) ^ 2 * (((J : ℝ) + 3) ^ 3) * SCPathCount.pcN1a d V G P := by ring
  -- Combine `hT1`, `hSame`, `hDiff`
  have hcomb : ∑ x ∈ X1, bExt G d P x J ≤
      (∑ x ∈ X1, T1 x) + (∑ x ∈ X1, ∑ γ ∈ H1s x, Walks.wd d γ) +
        (∑ x ∈ X1, ∑ γ ∈ H1d x, Walks.wd d γ) := by
    calc ∑ x ∈ X1, bExt G d P x J
        ≤ ∑ x ∈ X1, (T1 x + ∑ γ ∈ H1 x, Walks.wd d γ) := Finset.sum_le_sum hsplit_x
      _ = ∑ x ∈ X1, T1 x + ∑ x ∈ X1, (∑ γ ∈ H1s x, Walks.wd d γ + ∑ γ ∈ H1d x, Walks.wd d γ) := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl hH1_split
      _ = _ := by rw [Finset.sum_add_distrib]; ring
  calc ∑ x ∈ X1, bExt G d P x J
      ≤ ((d : ℝ) + 1) * (∑ a ∈ P.toFinset, Walks.failProb G d (J + 2) a) +
          (d : ℝ) * ((d : ℝ) + 1) * (∑ a ∈ P.toFinset, Walks.failProb G d (J + 2) a) +
          (d : ℝ) ^ 2 * (((J : ℝ) + 3) ^ 3) * SCPathCount.pcN1a d V G P := by linarith
    _ = (((d : ℝ) + 1) ^ 2) * (∑ a ∈ P.toFinset, Walks.failProb G d (J + 2) a) +
          (d : ℝ) ^ 2 * (((J : ℝ) + 3) ^ 3) * SCPathCount.pcN1a d V G P := by ring

/-- **Part 1 complete bound.** -/
lemma part1_bound {hd : 2 ≤ d} (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) :
    ∑ x ∈ exRoots G P, (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1)) ≤
      17 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P +
        64 * ((d : ℝ) + 1) ^ 2 * ∑ a ∈ SCTransport.setA G P, cutCharge G d a := by
  have hd1 : 1 ≤ d := by omega
  set X2 := (exRoots G P).filter (fun x => 2 ≤ (pivots G P x).card)
  set X1 := (exRoots G P).filter (fun x => ¬ 2 ≤ (pivots G P x).card)
  rw [← Finset.sum_filter_add_sum_filter_not (exRoots G P) (fun x => 2 ≤ (pivots G P x).card)]
  -- Case 1A (`X2`)
  have hX2 : ∑ x ∈ X2, (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1)) ≤
      9 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P := by
    have hpt : ∀ x ∈ X2, (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1)) ≤ 1 := by
      intro x hx
      have h2 : 2 ≤ (pivots G P x).card := (mem_filter.1 hx).2
      have hb : ∀ J : ℕ, bExt G d P x (J + 1) = 1 := fun J => by unfold bExt; rw [if_pos h2]
      simp_rw [hb, mul_one]
      exact tsum_inv_pow6_shift2_le
    calc ∑ x ∈ X2, (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1))
        ≤ ∑ _x ∈ X2, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = (X2.card : ℝ) := by simp
      _ ≤ 9 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P := card_multi_exRoots_le G d hd P
  -- Case 1B (`X1`)
  have hsumm_x : ∀ x ∈ X1,
      Summable (fun J : ℕ => ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1)) := by
    intro x hx
    have hxX : x ∈ exRoots G P := (mem_filter.1 hx).1
    exact summable_inv_pow6_shift2.of_nonneg_of_le
      (fun J => mul_nonneg (by positivity) (bExt_bounds G d (hd := hd1) hdeg P hxX (J + 1)).1)
      (fun J => by
        have h1 := (bExt_bounds G d (hd := hd1) hdeg P hxX (J + 1)).2
        have h0 : (0 : ℝ) ≤ ((2 + (J : ℝ)) ^ 6)⁻¹ := by positivity
        nlinarith)
  have hsumm_fp : ∀ a ∈ P.toFinset,
      Summable (fun J : ℕ => ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) := by
    intro a _
    exact summable_inv_pow6_shift2.of_nonneg_of_le
      (fun J => mul_nonneg (by positivity) (Walks.failProb_nonneg hd1 hdeg (J + 3) a))
      (fun J => by
        have h1 := failProb_le_one G d (J + 3) a
        have h0 : (0 : ℝ) ≤ ((2 + (J : ℝ)) ^ 6)⁻¹ := by positivity
        nlinarith)
  have hsumm_rhs1 : Summable (fun J : ℕ =>
      (((d : ℝ) + 1) ^ 2) * ∑ a ∈ P.toFinset,
        ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) :=
    (summable_sum hsumm_fp).mul_left _
  have hsumm_rhs2 : Summable (fun J : ℕ =>
      ((d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P) *
        (((2 + (J : ℝ)) ^ 6)⁻¹ * (((J : ℝ) + 4) ^ 3))) :=
    summable_inv_pow6_mul_cube.mul_left _
  have hX1 : ∑ x ∈ X1, (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1)) ≤
      8 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P +
        64 * ((d : ℝ) + 1) ^ 2 * ∑ a ∈ SCTransport.setA G P, cutCharge G d a := by
    rw [← Summable.tsum_finsetSum hsumm_x]
    have hpt : ∀ J : ℕ,
        ∑ x ∈ X1, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1) ≤
          (((d : ℝ) + 1) ^ 2) * (∑ a ∈ P.toFinset,
            ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) +
          ((d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P) *
            (((2 + (J : ℝ)) ^ 6)⁻¹ * (((J : ℝ) + 4) ^ 3)) := by
      intro J
      rw [← Finset.mul_sum]
      have hJ := sum_X1_bPlus_le G d (hd := hd) hdeg P (J + 1)
      have e3 : ((J + 1 : ℕ) : ℝ) + 3 = (J : ℝ) + 4 := by push_cast; ring
      rw [show J + 1 + 2 = J + 3 by omega, e3] at hJ
      have hmul := mul_le_mul_of_nonneg_left hJ (show (0 : ℝ) ≤ ((2 + (J : ℝ)) ^ 6)⁻¹ by positivity)
      refine hmul.trans_eq ?_
      rw [mul_add, ← mul_assoc, mul_comm (((2 + (J : ℝ)) ^ 6)⁻¹) (((d : ℝ) + 1) ^ 2),
        mul_assoc, Finset.mul_sum]
      ring
    calc ∑' J : ℕ, ∑ x ∈ X1, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1)
        ≤ ∑' J : ℕ, ((((d : ℝ) + 1) ^ 2) * (∑ a ∈ P.toFinset,
              ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) +
            ((d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P) *
              (((2 + (J : ℝ)) ^ 6)⁻¹ * (((J : ℝ) + 4) ^ 3))) :=
          (summable_sum hsumm_x).tsum_le_tsum hpt (hsumm_rhs1.add hsumm_rhs2)
      _ = (((d : ℝ) + 1) ^ 2) * (∑ a ∈ P.toFinset,
              ∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * Walks.failProb G d (J + 3) a) +
            ((d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P) *
              (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * (((J : ℝ) + 4) ^ 3)) := by
          rw [hsumm_rhs1.tsum_add hsumm_rhs2, tsum_mul_left, tsum_mul_left,
            Summable.tsum_finsetSum hsumm_fp]
      _ ≤ (((d : ℝ) + 1) ^ 2) * (∑ a ∈ P.toFinset, 64 * cutCharge G d a) +
            ((d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P) * 8 := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun a _ => tsum_failProb_shift3_le_cutCharge G hd hdeg a)
              (by positivity))
            (mul_le_mul_of_nonneg_left tsum_inv_pow6_mul_cube_le
              (mul_nonneg (by positivity) (le_trans zero_le_one (pcN1a_ge_one G d P))))
      _ = 8 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P +
            64 * ((d : ℝ) + 1) ^ 2 * ∑ a ∈ P.toFinset, cutCharge G d a := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 8 * (d : ℝ) ^ 2 * SCPathCount.pcN1a d V G P +
            64 * ((d : ℝ) + 1) ^ 2 * ∑ a ∈ SCTransport.setA G P, cutCharge G d a := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun a _ _ => cutCharge_nonneg hd G hdeg a) (by positivity))
  linarith

end part1

/-! ## §4: Part 2 — Bounding `∑ x ∈ X, hitMass d H S x` -/

section part2

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exG_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) : (Walks.exG G S).degree v ≤ d + 1 := by
  have hsub : (Walks.exG G S).neighborFinset v ⊆ G.neighborFinset v := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu.1
  calc (Walks.exG G S).degree v = ((Walks.exG G S).neighborFinset v).card :=
        (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ (G.neighborFinset v).card := card_le_card hsub
    _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree _ _
    _ ≤ d + 1 := hdeg v

lemma depth_of_mem (H : SimpleGraph V) (X : Finset V) {x : V} (hx : x ∈ X) :
    SCForest.depth H X x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨x, hx, SimpleGraph.Walk.nil, rfl⟩)

lemma edgeDepth_le (H : SimpleGraph V) (X : Finset V) {e : Sym2 V} {y : V} (hy : y ∈ e) :
    SCForest.edgeDepth H X e ≤ SCForest.depth H X y := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SCForest.edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

lemma walk_of_chain (H : SimpleGraph V) {γ : List V} {u v : V} (hc : γ.IsChain H.Adj)
    (hh : γ.head? = some u) (hl : γ.getLast? = some v) :
    ∃ p : H.Walk u v, p.length = γ.length - 1 := by
  have hne : γ ≠ [] := Walks.ne_nil_of_head hh
  have e1 : γ.head hne = u := by rw [List.head?_eq_some_head hne] at hh; exact Option.some.inj hh
  have e2 : γ.getLast hne = v := by
    rw [List.getLast?_eq_some_getLast hne] at hl; exact Option.some.inj hl
  exact ⟨(SimpleGraph.Walk.ofSupport γ hne hc).copy e1 e2,
    by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_ofSupport]⟩

lemma rooted_of_mem_chain (H : SimpleGraph V) (X : Finset V) {γ : List V} {x v : V}
    (hx : x ∈ X) (hh : γ.head? = some x) (hc : γ.IsChain H.Adj) (hv : v ∈ γ) :
    SCForest.Rooted H X v := by
  -- take prefix up to `v`
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hv
  have hpre : (A ++ [v]) <+: γ := ⟨B, by rw [hAB]; simp⟩
  have hc' : (A ++ [v]).IsChain H.Adj := isChain_of_prefix hpre hc
  have hh' : (A ++ [v]).head? = some x := (head?_of_prefix hpre (by simp)).trans hh
  have hl' : (A ++ [v]).getLast? = some v := by simp
  obtain ⟨p, _⟩ := walk_of_chain H hc' hh' hl'
  exact ⟨x, hx, p.reverse.reachable⟩

/-- A simple forest path starting at a vertex whose parent is absent from the path is directed
away from the root (`par v = some u` along every step `u → v`). -/
lemma forest_chain_dir (par : V → Option V) :
    ∀ (γ : List V), γ.Nodup → γ.IsChain (fun u v => SCForest.IsForestEdge par s(u, v)) →
      (∀ u v, γ.head? = some u → par u = some v → v ∉ γ) →
      γ.IsChain (fun u v => par v = some u)
  | [], _, _, _ => by simp
  | [_], _, _, _ => by simp
  | u :: v :: rest, hnd, hch, hhead => by
    obtain ⟨hfe, hch'⟩ := List.isChain_cons_cons.1 hch
    have hpv : par v = some u := by
      obtain ⟨a, b, hab, hpar⟩ := hfe
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by simp : v ∈ u :: v :: rest) (hhead u v rfl hpar)
      · exact hpar
    refine List.isChain_cons_cons.2 ⟨hpv, forest_chain_dir par (v :: rest)
      (List.nodup_cons.1 hnd).2 hch' ?_⟩
    intro w z hw hpw hz
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have hzu : z = u := Option.some.inj (hpw.symm.trans hpv)
    subst hzu
    exact (List.nodup_cons.1 hnd).1 hz

lemma forest_chain_of_root (H : SimpleGraph V) (X : Finset V) {par : V → Option V}
    (hpar : SCForest.IsBFSForest H X par) {γ : List V} {x : V} (hx : x ∈ X)
    (hh : γ.head? = some x) (hnd : γ.Nodup)
    (hch : γ.IsChain (fun u v => SCForest.IsForestEdge par s(u, v))) :
    γ.IsChain (fun u v => par v = some u) := by
  refine forest_chain_dir par γ hnd hch fun u v hu hp => ?_
  have hux : u = x := Option.some.inj (hu.symm.trans hh)
  subst hux
  rw [(hpar u).2 (Or.inl hx)] at hp
  simp at hp

/-- Uniqueness of directed forest paths from `X` to a given endpoint `y`. -/
lemma eq_of_par_chain (H : SimpleGraph V) (X : Finset V) {par : V → Option V}
    (hpar : SCForest.IsBFSForest H X par) :
    ∀ {γ₁ γ₂ : List V},
      γ₁.IsChain (fun u v => par v = some u) → γ₂.IsChain (fun u v => par v = some u) →
      (∃ x ∈ X, γ₁.head? = some x) → (∃ x ∈ X, γ₂.head? = some x) →
      γ₁.getLast? = γ₂.getLast? → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ using List.reverseRecOn with
  | nil => intro _ _ _ ⟨_, _, hh⟩ _ _; simp at hh
  | append_singleton pre₁ y ih =>
    intro γ₂ hc₁ hc₂ h1 h2 hlast
    induction γ₂ using List.reverseRecOn with
    | nil => obtain ⟨_, _, hh⟩ := h2; simp at hh
    | append_singleton pre₂ y₂ _ =>
      have hy : y = y₂ := by simpa using hlast
      subst hy
      rcases pre₁ with _ | ⟨a₁, t₁⟩
      · -- `γ₁ = [y]`, so `y ∈ X`, hence `par y = none`
        obtain ⟨x₁, hx₁, hh₁⟩ := h1
        have hyx : y = x₁ := by simpa using hh₁
        subst hyx
        rcases pre₂ with _ | ⟨a₂, t₂⟩
        · rfl
        · exfalso
          have hne₂ : a₂ :: t₂ ≠ [] := by simp
          have hstep := (List.isChain_append.1 hc₂).2.2 _ (List.getLast?_eq_some_getLast hne₂) y rfl
          rw [(hpar y).2 (Or.inl hx₁)] at hstep
          simp at hstep
      · rcases pre₂ with _ | ⟨a₂, t₂⟩
        · obtain ⟨x₂, hx₂, hh₂⟩ := h2
          have hyx : y = x₂ := by simpa using hh₂
          subst hyx
          exfalso
          have hne₁ : a₁ :: t₁ ≠ [] := by simp
          have hstep := (List.isChain_append.1 hc₁).2.2 _ (List.getLast?_eq_some_getLast hne₁) y rfl
          rw [(hpar y).2 (Or.inl hx₂)] at hstep
          simp at hstep
        · have hne₁ : a₁ :: t₁ ≠ [] := by simp
          have hne₂ : a₂ :: t₂ ≠ [] := by simp
          have hp₁ := (List.isChain_append.1 hc₁).2.2 _ (List.getLast?_eq_some_getLast hne₁) y rfl
          have hp₂ := (List.isChain_append.1 hc₂).2.2 _ (List.getLast?_eq_some_getLast hne₂) y rfl
          have hu_eq : (a₁ :: t₁).getLast hne₁ = (a₂ :: t₂).getLast hne₂ :=
            Option.some.inj (hp₁.symm.trans hp₂)
          have hpre_eq := ih (List.isChain_append.1 hc₁).1 (List.isChain_append.1 hc₂).1
            (by obtain ⟨x, hx, hh⟩ := h1; exact ⟨x, hx, (head?_of_prefix (List.prefix_append _ _) hne₁).trans hh⟩)
            (by obtain ⟨x, hx, hh⟩ := h2; exact ⟨x, hx, (head?_of_prefix (List.prefix_append _ _) hne₂).trans hh⟩)
            (by rw [List.getLast?_eq_some_getLast hne₁, List.getLast?_eq_some_getLast hne₂, hu_eq])
          rw [hpre_eq]

/-- Length of a directed forest path from `X` to `y` equals `depth H X y`. -/
lemma length_of_par_chain (H : SimpleGraph V) (X : Finset V) {par : V → Option V}
    (hpar : SCForest.IsBFSForest H X par) :
    ∀ {γ : List V} {y : V},
      γ.IsChain (fun u v => par v = some u) →
      (∃ x ∈ X, γ.head? = some x) →
      γ.getLast? = some y →
      γ.length - 1 = SCForest.depth H X y := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil => intro _ _ ⟨_, _, hh⟩ _; simp at hh
  | append_singleton pre y ih =>
    intro y' hc h1 hlast
    have hy : y = y' := by simpa using hlast
    subst hy
    rcases pre with _ | ⟨a, t⟩
    · obtain ⟨x, hx, hh⟩ := h1
      have hyx : y = x := by simpa using hh
      subst hyx
      simp [depth_of_mem H X hx]
    · have hne : a :: t ≠ [] := by simp
      set u := (a :: t).getLast hne
      have hp : par y = some u :=
        (List.isChain_append.1 hc).2.2 u (List.getLast?_eq_some_getLast hne) y rfl
      have hroot_notX : SCForest.Rooted H X y ∧ y ∉ X := by
        by_contra hc'
        have hor : y ∈ X ∨ ¬ SCForest.Rooted H X y := by tauto
        rw [(hpar y).2 hor] at hp
        simp at hp
      obtain ⟨u', hu', _, hdu⟩ := (hpar y).1 hroot_notX
      have huu : u' = u := Option.some.inj (hu'.symm.trans hp)
      subst huu
      have hih := ih (List.isChain_append.1 hc).1
        (by obtain ⟨x, hx, hh⟩ := h1; exact ⟨x, hx, (head?_of_prefix (List.prefix_append _ _) hne).trans hh⟩)
        (List.getLast?_eq_some_getLast hne)
      have hih' : t.length = SCForest.depth H X u := by
        simpa [u] using hih
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

open Classical in
/-- Longest initial pure-forest prefix of a path. -/
noncomputable def takeForestPre (par : V → Option V) : List V → List V
  | [] => []
  | [u] => [u]
  | u :: v :: rest =>
    if SCForest.IsForestEdge par s(u, v) then u :: takeForestPre par (v :: rest) else [u]

lemma takeForestPre_prefix (par : V → Option V) : ∀ γ : List V, takeForestPre par γ <+: γ
  | [] => List.prefix_refl _
  | [_] => List.prefix_refl _
  | u :: v :: rest => by
    simp only [takeForestPre]
    split_ifs
    · exact List.cons_prefix_cons.2 ⟨rfl, takeForestPre_prefix par (v :: rest)⟩
    · exact ⟨v :: rest, rfl⟩

lemma takeForestPre_chain (par : V → Option V) :
    ∀ γ : List V, (takeForestPre par γ).IsChain (fun u v => SCForest.IsForestEdge par s(u, v))
  | [] => by simp [takeForestPre]
  | [_] => by simp [takeForestPre]
  | u :: v :: rest => by
    simp only [takeForestPre]
    split_ifs with hfe
    · have ih := takeForestPre_chain par (v :: rest)
      have hhead : (takeForestPre par (v :: rest)).head? = some v := by
        cases rest with
        | nil => simp [takeForestPre]
        | cons w rest' => simp only [takeForestPre]; split_ifs <;> rfl
      rcases h : takeForestPre par (v :: rest) with _ | ⟨v', t'⟩
      · rw [h] at hhead; simp at hhead
      · rw [h] at hhead ih
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact List.isChain_cons_cons.2 ⟨hfe, ih⟩
    · simp

lemma takeForestPre_nonforest_split (par : V → Option V) :
    ∀ {γ : List V}, ¬ γ.IsChain (fun u v => SCForest.IsForestEdge par s(u, v)) →
      let pre := takeForestPre par γ
      let suf := γ.drop pre.length
      pre ≠ [] ∧ suf ≠ [] ∧ γ = pre ++ suf ∧
        ∀ y w, pre.getLast? = some y → suf.head? = some w → ¬ SCForest.IsForestEdge par s(y, w)
  | [], h => absurd (by simp) h
  | [_], h => absurd (by simp) h
  | u :: v :: rest, h => by
    simp only [takeForestPre]
    split_ifs with hfe
    · have h' : ¬ (v :: rest).IsChain (fun a b => SCForest.IsForestEdge par s(a, b)) :=
        fun hc => h (List.isChain_cons_cons.2 ⟨hfe, hc⟩)
      obtain ⟨hpne, hsne, heq, hnf⟩ := takeForestPre_nonforest_split par h'
      refine ⟨by simp, by simpa using hsne, ?_, ?_⟩
      · simp only [List.length_cons, List.drop_succ_cons, List.cons_append]
        exact congrArg (u :: ·) heq
      · intro y w hy hw
        have hy' : (takeForestPre par (v :: rest)).getLast? = some y := by
          rw [List.getLast?_cons] at hy
          rcases hq : (takeForestPre par (v :: rest)).getLast? with _ | y'
          · exact absurd (List.getLast?_eq_none_iff.1 hq) hpne
          · rw [hq] at hy; simpa using hy
        exact hnf y w hy' (by simpa using hw)
    · refine ⟨by simp, by simp, by simp, ?_⟩
      intro y w hy hw
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      simp only [List.length_singleton, List.drop_succ_cons, List.drop_zero, List.head?_cons,
        Option.some.injEq] at hw
      subst hy; subst hw
      exact hfe

/-- Crowding transfer: if chord `e` contains `w`, `z ∈ crowdSet H X par L`, and there is a walk
of length `k` from `w` to `z` in `H`, then `Crowded H X par (L + k) e`. -/
lemma crowded_of_walk_to_crowdSet (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (L k : ℕ) {e : Sym2 V} {w z : V} (hw : w ∈ e) (hz : z ∈ crowdSet H X par L)
    (p : H.Walk w z) (hp : p.length = k) : SCForest.Crowded H X par (L + k) e := by
  simp only [crowdSet, mem_filter, mem_univ, true_and] at hz
  obtain ⟨f, hf, hcf, hzf⟩ := hz
  by_cases hfe : f = e
  · subst hfe
    obtain ⟨f', hf', hne, a, ha, b, hb, q, hq⟩ := hcf
    exact ⟨f', hf', hne, a, ha, b, hb, q, le_trans hq (Nat.le_add_right L k)⟩
  · exact ⟨f, hf, hfe, w, hw, z, hzf, p, by omega⟩

lemma card_mem_sym2_le_two (e : Sym2 V) : (univ.filter (fun y : V => y ∈ e)).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hsub : univ.filter (fun y : V => y ∈ s(u, v)) ⊆ ({u, v} : Finset V) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton] at hy ⊢
      exact hy
    exact (card_le_card hsub).trans (card_le_two)

lemma card_ordered_of_sym2_le_two (e : Sym2 V) :
    (univ.filter (fun yw : V × V => s(yw.1, yw.2) = e)).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hsub : univ.filter (fun yw : V × V => s(yw.1, yw.2) = s(u, v)) ⊆
        ({(u, v), (v, u)} : Finset (V × V)) := by
      intro yw hyw
      simp only [mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.ext_iff] at hyw ⊢
      exact hyw
    exact (card_le_card hsub).trans (card_le_two)

lemma crowdW_nonneg (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V) (h : ℕ) :
    0 ≤ SCForest.crowdW H X d par h := by
  unfold SCForest.crowdW
  exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity

lemma crowdW_eq_filter (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V) (h : ℕ)
    [DecidablePred (SCForest.Crowded H X par h)] :
    SCForest.crowdW H X d par h =
      ∑ e ∈ (SCForest.chords H X par).filter (SCForest.Crowded H X par h),
        ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X e) := by
  unfold SCForest.crowdW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hc : SCForest.Crowded H X par h e <;> simp [hc]

/-- **Part 2 complete bound.** -/
lemma part2_bound {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) (par : V → Option V) (L : ℕ)
    (hpar : SCForest.IsBFSForest (Walks.exG G P.toFinset) (exRoots G P) par) :
    ∑ x ∈ exRoots G P, hitMass d (Walks.exG G P.toFinset)
        (crowdSet (Walks.exG G P.toFinset) (exRoots G P) par L) x ≤
      3 * ∑ k ∈ range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ k *
        SCForest.crowdW (Walks.exG G P.toFinset) (exRoots G P) d par (L + k) := by
  classical
  set H := Walks.exG G P.toFinset
  set X := exRoots G P
  set S := crowdSet H X par L
  have hdegH : ∀ v, H.degree v ≤ d + 1 := exG_degree_le G P.toFinset hdeg
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hdinv1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  -- Combine `∑ x ∈ X, hitMass` into a single sum over `AllPaths`
  set AllPaths := X.biUnion (fun x =>
    (Walks.pfrom H x).filter (fun γ => γ.getLastD x ∈ S ∧ ∀ v ∈ γ.dropLast, v ∉ S))
  have hdisjX : Set.PairwiseDisjoint (X : Set V)
      (fun x => (Walks.pfrom H x).filter (fun γ => γ.getLastD x ∈ S ∧ ∀ v ∈ γ.dropLast, v ∉ S)) := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h1 h2
    have e1 := (Walks.mem_pfrom.1 (mem_filter.1 h1).1).1
    have e2 := (Walks.mem_pfrom.1 (mem_filter.1 h2).1).1
    exact hxy (Option.some.inj (e1.symm.trans e2))
  have hsum_all : ∑ x ∈ X, hitMass d H S x =
      ∑ γ ∈ AllPaths, ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1)) := by
    unfold hitMass
    rw [Finset.sum_biUnion hdisjX]
  rw [hsum_all]
  -- Split `AllPaths` into pure forest paths (Case 2A) and paths using a chord (Case 2B)
  set Pfor := AllPaths.filter (fun γ => γ.IsChain (fun u v => SCForest.IsForestEdge par s(u, v)))
  set Pch := AllPaths.filter (fun γ => ¬ γ.IsChain (fun u v => SCForest.IsForestEdge par s(u, v)))
  rw [← Finset.sum_filter_add_sum_filter_not AllPaths
    (fun γ => γ.IsChain (fun u v => SCForest.IsForestEdge par s(u, v)))]
  -- Helper: extract properties of `γ ∈ AllPaths`
  have hAll : ∀ γ ∈ AllPaths, ∃ x ∈ X, γ ∈ Walks.pfrom H x ∧ γ.getLastD x ∈ S := by
    intro γ hγ
    obtain ⟨x, hx, hγ'⟩ := mem_biUnion.1 hγ
    exact ⟨x, hx, (mem_filter.1 hγ').1, (mem_filter.1 hγ').2.1⟩
  -- **Case 2A**: pure forest paths
  have hCase2A : ∑ γ ∈ Pfor, ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1)) ≤
      2 * SCForest.crowdW H X d par L := by
    -- Map `γ ∈ Pfor` injectively into `S.image some` via `List.getLast?`
    have hmap2A : ∀ γ ∈ Pfor, γ.getLast? ∈ S.image some := by
      intro γ hγ
      obtain ⟨x, _, hγp, hlast⟩ := hAll γ (mem_filter.1 hγ).1
      have hgl : γ.getLast? = some (γ.getLastD x) :=
        (Walks.getLastD_eq_iff (Walks.ne_nil_of_head (Walks.mem_pfrom.1 hγp).1)).1 rfl
      rw [hgl]; exact mem_image_of_mem some hlast
    have hinj2A : ∀ γ₁ ∈ Pfor, ∀ γ₂ ∈ Pfor, γ₁.getLast? = γ₂.getLast? → γ₁ = γ₂ := by
      intro γ₁ h₁ γ₂ h₂ hgl
      obtain ⟨x₁, hx₁, h₁p, _⟩ := hAll γ₁ (mem_filter.1 h₁).1
      obtain ⟨x₂, hx₂, h₂p, _⟩ := hAll γ₂ (mem_filter.1 h₂).1
      have hc₁ := forest_chain_of_root H X hpar hx₁ (Walks.mem_pfrom.1 h₁p).1
        (Walks.mem_pfrom.1 h₁p).2.1 (mem_filter.1 h₁).2
      have hc₂ := forest_chain_of_root H X hpar hx₂ (Walks.mem_pfrom.1 h₂p).1
        (Walks.mem_pfrom.1 h₂p).2.1 (mem_filter.1 h₂).2
      exact eq_of_par_chain H X hpar hc₁ hc₂
        ⟨x₁, hx₁, (Walks.mem_pfrom.1 h₁p).1⟩ ⟨x₂, hx₂, (Walks.mem_pfrom.1 h₂p).1⟩ hgl
    have hwt2A : ∀ γ ∈ Pfor, ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1)) ≤
        (γ.getLast?.elim (0 : ℝ) fun y => ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X y)) := by
      intro γ hγ
      obtain ⟨x, hx, hγp, _⟩ := hAll γ (mem_filter.1 hγ).1
      have hc := forest_chain_of_root H X hpar hx (Walks.mem_pfrom.1 hγp).1
        (Walks.mem_pfrom.1 hγp).2.1 (mem_filter.1 hγ).2
      have hgl : γ.getLast? = some (γ.getLastD x) :=
        (Walks.getLastD_eq_iff (Walks.ne_nil_of_head (Walks.mem_pfrom.1 hγp).1)).1 rfl
      have hlen := length_of_par_chain H X hpar hc ⟨x, hx, (Walks.mem_pfrom.1 hγp).1⟩ hgl
      rw [hgl, hlen]; simp
    have hS_le : ∑ y ∈ S, ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X y) ≤
        2 * SCForest.crowdW H X d par L := by
      set Ce := (SCForest.chords H X par).filter (SCForest.Crowded H X par L)
      have hsub : S ⊆ Ce.biUnion (fun e => univ.filter (fun y => y ∈ e)) := by
        intro y hy
        simp only [S, crowdSet, mem_filter, mem_univ, true_and] at hy
        obtain ⟨e, he, hce, hye⟩ := hy
        exact mem_biUnion.2 ⟨e, mem_filter.2 ⟨he, hce⟩, mem_filter.2 ⟨mem_univ _, hye⟩⟩
      calc ∑ y ∈ S, ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X y)
          ≤ ∑ y ∈ Ce.biUnion (fun e => univ.filter (fun y => y ∈ e)),
              ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X y) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ e ∈ Ce, ∑ y ∈ univ.filter (fun y => y ∈ e),
              ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X y) :=
            Walks.sum_biUnion_le' Ce _ _ fun _ _ _ _ => by positivity
        _ ≤ ∑ e ∈ Ce, ∑ _y ∈ univ.filter (fun y => y ∈ e),
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X e) := by
            refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun y hy => ?_
            exact pow_le_pow_of_le_one (by positivity) hdinv1
              (Nat.mul_le_mul_left 2 (edgeDepth_le H X (mem_filter.1 hy).2))
        _ ≤ ∑ e ∈ Ce, 2 * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X e) := by
            refine Finset.sum_le_sum fun e _ => ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_mem_sym2_le_two e)
              (by positivity)
        _ = 2 * SCForest.crowdW H X d par L := by
            rw [← Finset.mul_sum, crowdW_eq_filter]
    calc ∑ γ ∈ Pfor, ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1))
        ≤ ∑ oy ∈ S.image some, oy.elim (0 : ℝ) (fun y => ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X y)) :=
          Walks.sum_le_of_inj List.getLast?
            (fun oy _ => by cases oy <;> simp)
            hmap2A hinj2A hwt2A
      _ = ∑ y ∈ S, ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X y) := by
          rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]; simp
      _ ≤ 2 * SCForest.crowdW H X d par L := hS_le
  -- **Case 2B**: paths using at least one chord
  have hCase2B : ∑ γ ∈ Pch, ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1)) ≤
      ∑ k ∈ range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ k * SCForest.crowdW H X d par (L + k) := by
    -- If `Pch` is empty, trivial since RHS ≥ 0
    rcases Pch.eq_empty_or_nonempty with hEmpty | ⟨γ₀, hγ₀⟩
    · rw [hEmpty, Finset.sum_empty]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (crowdW_nonneg H X d par (L + k))
    -- Pick a dummy vertex `v₀ : V` from `γ₀`
    obtain ⟨v₀, _, _, _⟩ := hAll γ₀ (mem_filter.1 hγ₀).1
    let key : List V → ℕ × (V × V) := fun γ =>
      let pre := takeForestPre par γ
      let suf := γ.drop pre.length
      (suf.length - 1, (pre.getLastD v₀, suf.headD v₀))
    let D2B := Walks.dp (range (Fintype.card V + 1)) (fun k =>
      univ.filter (fun yw : V × V =>
        s(yw.1, yw.2) ∈ SCForest.chords H X par ∧ SCForest.Crowded H X par (L + k) s(yw.1, yw.2)))
    have hsplit_spec : ∀ γ ∈ Pch,
        let pre := takeForestPre par γ
        let suf := γ.drop pre.length
        let y := pre.getLastD v₀
        let w := suf.headD v₀
        let k := suf.length - 1
        key γ ∈ D2B ∧
        γ = pre ++ suf ∧
        y :: suf ∈ (Walks.pfrom H y).filter (fun l => [y, w] <+: l ∧ l.length = 2 + k) ∧
        γ.length - 1 = SCForest.depth H X y + 1 + k ∧
        pre.IsChain (fun u v => par v = some u) ∧
        (∃ x ∈ X, pre.head? = some x) ∧ pre.getLast? = some y := by
      intro γ hγ
      obtain ⟨x, hx, hγp, hlast⟩ := hAll γ (mem_filter.1 hγ).1
      obtain ⟨hh, hnd, hch⟩ := Walks.mem_pfrom.1 hγp
      obtain ⟨hpne, hsne, heq, hnf⟩ := takeForestPre_nonforest_split par (mem_filter.1 hγ).2
      set pre := takeForestPre par γ
      set suf := γ.drop pre.length
      set y := pre.getLastD v₀
      set w := suf.headD v₀
      set k := suf.length - 1
      have hy_last : pre.getLast? = some y := (Walks.getLastD_eq_iff hpne).1 rfl
      have hw_head : suf.head? = some w := (Walks.headD_eq_iff hsne).1 rfl
      have hpre_p : pre <+: γ := ⟨suf, heq.symm⟩
      have hpre_hh : pre.head? = some x := (head?_of_prefix hpre_p hpne).trans hh
      have hpre_par := forest_chain_of_root H X hpar hx hpre_hh
        (hnd.sublist hpre_p.sublist) (takeForestPre_chain par γ)
      have hpre_len := length_of_par_chain H X hpar hpre_par ⟨x, hx, hpre_hh⟩ hy_last
      have hyw_adj : H.Adj y w := (List.isChain_append.1 (heq ▸ hch)).2.2 y hy_last w hw_head
      have hy_mem : y ∈ γ := hpre_p.subset (List.mem_of_getLast? hy_last)
      have hw_mem : w ∈ γ := by rw [heq, List.mem_append]; exact Or.inr (List.mem_of_head? hw_head)
      have hchord : s(y, w) ∈ SCForest.chords H X par := by
        simp only [SCForest.chords, SCForest.IsChord, mem_filter, mem_univ, true_and]
        refine ⟨(SimpleGraph.mem_edgeSet H).2 hyw_adj, ?_, hnf y w hy_last hw_head⟩
        intro v hv
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact rooted_of_mem_chain H X hx hh hch hy_mem
        · exact rooted_of_mem_chain H X hx hh hch hw_mem
      -- Walk from `w` to `z ∈ S` of length `k`
      have hsuf_ch : suf.IsChain H.Adj := (List.isChain_append.1 (heq ▸ hch)).2.1
      have hgl_γ : γ.getLast? = some (γ.getLastD x) :=
        (Walks.getLastD_eq_iff (Walks.ne_nil_of_head hh)).1 rfl
      have hsuf_last : suf.getLast? = some (γ.getLastD x) := by
        conv_lhs at hgl_γ => rw [heq, List.getLast?_append_of_ne_nil _ hsne]
        exact hgl_γ
      obtain ⟨pwz, hpwz⟩ := walk_of_chain H hsuf_ch hw_head hsuf_last
      have hcrowd : SCForest.Crowded H X par (L + k) s(y, w) :=
        crowded_of_walk_to_crowdSet H X par L k (Sym2.mem_mk_right y w) hlast pwz hpwz
      have hk_lt : k < Fintype.card V + 1 := by
        have hlen_le : γ.length ≤ Fintype.card V := hnd.length_le_card
        have : suf.length ≤ γ.length := by rw [heq, List.length_append]; omega
        omega
      -- `y :: suf ∈ (pfrom H y).filter (fun l => [y, w] <+: l ∧ l.length = 2 + k)`
      have hysuf_pfrom : y :: suf ∈ Walks.pfrom H y := by
        rw [Walks.mem_pfrom]
        have hy_not_suf : y ∉ suf := by
          rw [heq, List.nodup_append] at hnd
          exact fun h => hnd.2.2 y (List.mem_of_getLast? hy_last) y h rfl
        have hsuf_nd : suf.Nodup := (List.nodup_append.1 (heq ▸ hnd)).2.1
        have hysuf_ch : (y :: suf).IsChain H.Adj := by
          rcases h : suf with _ | ⟨w', t'⟩
          · exact absurd h hsne
          · rw [h] at hw_head hsuf_ch
            simp only [List.head?_cons, Option.some.injEq] at hw_head
            subst hw_head
            exact List.isChain_cons_cons.2 ⟨hyw_adj, hsuf_ch⟩
        exact ⟨rfl, List.nodup_cons.2 ⟨hy_not_suf, hsuf_nd⟩, hysuf_ch⟩
      have hysuf_pre : [y, w] <+: y :: suf := by
        rcases h : suf with _ | ⟨w', t'⟩
        · exact absurd h hsne
        · rw [h] at hw_head
          simp only [List.head?_cons, Option.some.injEq] at hw_head
          subst hw_head
          exact ⟨t', rfl⟩
      have hlen_tot : γ.length - 1 = SCForest.depth H X y + 1 + k := by
        have h1 : 1 ≤ pre.length := List.length_pos_iff.2 hpne
        have h2 : 1 ≤ suf.length := List.length_pos_iff.2 hsne
        have h3 : γ.length = pre.length + suf.length := by rw [heq, List.length_append]
        omega
      refine ⟨Walks.mem_dp.2 ⟨mem_range.2 hk_lt,
          mem_filter.2 ⟨mem_univ _, hchord, hcrowd⟩⟩,
        heq,
        mem_filter.2 ⟨hysuf_pfrom, hysuf_pre, by
          have h2 : 1 ≤ suf.length := List.length_pos_iff.2 hsne
          change (y :: suf).length = 2 + k
          simp only [List.length_cons, k]; omega⟩,
        hlen_tot, hpre_par, ⟨x, hx, hpre_hh⟩, hy_last⟩
    -- Sum fiberwise by `key` over `D2B`
    rw [← Finset.sum_fiberwise_of_maps_to (fun γ hγ => (hsplit_spec γ hγ).1)]
    have hfib_bound : ∀ p ∈ D2B,
        ∑ γ ∈ Pch.filter (fun γ => key γ = p), ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1)) ≤
          ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ p.1 *
            ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(p.2.1, p.2.2)) := by
      intro p hp
      rcases p with ⟨k, ⟨y, w⟩⟩
      set F := Pch.filter (fun γ => key γ = (k, (y, w)))
      have hinjF : Set.InjOn (fun γ => y :: γ.drop (takeForestPre par γ).length) (F : Set (List V)) := by
        intro γ₁ h₁ γ₂ h₂ heq
        have hsuf_eq : γ₁.drop (takeForestPre par γ₁).length =
            γ₂.drop (takeForestPre par γ₂).length := (List.cons.inj heq).2
        have h1F := mem_filter.1 (mem_coe.1 h₁)
        have h2F := mem_filter.1 (mem_coe.1 h₂)
        obtain ⟨_, heq₁, _, _, hpar₁, hr₁, hl₁⟩ := hsplit_spec γ₁ h1F.1
        obtain ⟨_, heq₂, _, _, hpar₂, hr₂, hl₂⟩ := hsplit_spec γ₂ h2F.1
        have hy₁ : (takeForestPre par γ₁).getLastD v₀ = y := (Prod.mk.inj (Prod.mk.inj h1F.2).2).1
        have hy₂ : (takeForestPre par γ₂).getLastD v₀ = y := (Prod.mk.inj (Prod.mk.inj h2F.2).2).1
        rw [hy₁] at hl₁; rw [hy₂] at hl₂
        have hpre_eq := eq_of_par_chain H X hpar hpar₁ hpar₂ hr₁ hr₂ (hl₁.trans hl₂.symm)
        rw [heq₁, heq₂, hsuf_eq, hpre_eq]
      have hsubF : F.image (fun γ => y :: γ.drop (takeForestPre par γ).length) ⊆
          (Walks.pfrom H y).filter (fun l => [y, w] <+: l ∧ l.length = 2 + k) := by
        intro l hl
        obtain ⟨γ, hγF, rfl⟩ := mem_image.1 hl
        have hF := mem_filter.1 hγF
        have hsp := (hsplit_spec γ hF.1).2.2.1
        have hk_eq : (γ.drop (takeForestPre par γ).length).length - 1 = k := (Prod.mk.inj hF.2).1
        have hy_eq : (takeForestPre par γ).getLastD v₀ = y := (Prod.mk.inj (Prod.mk.inj hF.2).2).1
        have hw_eq : (γ.drop (takeForestPre par γ).length).headD v₀ = w :=
          (Prod.mk.inj (Prod.mk.inj hF.2).2).2
        rwa [hk_eq, hy_eq, hw_eq] at hsp
      have hcardF : F.card ≤ d ^ k := by
        calc F.card = (F.image (fun γ => y :: γ.drop (takeForestPre par γ).length)).card :=
              (Finset.card_image_of_injOn hinjF).symm
          _ ≤ ((Walks.pfrom H y).filter (fun l => [y, w] <+: l ∧ l.length = 2 + k)).card :=
              card_le_card hsubF
          _ ≤ d ^ k := card_pfrom_ext_le H hdegH y [y, w] (by simp) k
      have hterm : ∀ γ ∈ F, ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1)) ≤
          ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(y, w)) *
            ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * k) := by
        intro γ hγF
        have hF := mem_filter.1 hγF
        have hlen := (hsplit_spec γ hF.1).2.2.2.1
        have hk_eq : (γ.drop (takeForestPre par γ).length).length - 1 = k := (Prod.mk.inj hF.2).1
        have hy_eq : (takeForestPre par γ).getLastD v₀ = y := (Prod.mk.inj (Prod.mk.inj hF.2).2).1
        rw [hk_eq, hy_eq] at hlen
        rw [hlen, show 2 * (SCForest.depth H X y + 1 + k) =
            2 * SCForest.depth H X y + 2 + 2 * k by omega, pow_add, pow_add]
        have hdep : ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X y) ≤
            ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(y, w)) :=
          pow_le_pow_of_le_one (by positivity) hdinv1
            (Nat.mul_le_mul_left 2 (edgeDepth_le H X (Sym2.mem_mk_left y w)))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdep (by positivity)) (by positivity)
      calc ∑ γ ∈ F, ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1))
          ≤ ∑ _γ ∈ F, ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(y, w)) *
              ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * k) := Finset.sum_le_sum hterm
        _ = (F.card : ℝ) * (((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(y, w)) *
              ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * k)) := by simp
        _ ≤ ((d ^ k : ℕ) : ℝ) * (((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(y, w)) *
              ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (by positivity)
        _ = ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ k *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(y, w)) := by
            push_cast
            rw [show 2 * k = k + k by omega, pow_add]
            have hcancel : (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hd0, one_pow]
            calc (d : ℝ) ^ k * (((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(y, w)) *
                    ((d : ℝ)⁻¹) ^ 2 * (((d : ℝ)⁻¹) ^ k * ((d : ℝ)⁻¹) ^ k))
                = ((d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k) *
                    (((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ k *
                      ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(y, w))) := by ring
              _ = _ := by rw [hcancel, one_mul]
    calc ∑ p ∈ D2B, ∑ γ ∈ Pch.filter (fun γ => key γ = p), ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1))
        ≤ ∑ p ∈ D2B, ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ p.1 *
            ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(p.2.1, p.2.2)) :=
          Finset.sum_le_sum hfib_bound
      _ = ∑ k ∈ range (Fintype.card V + 1),
            ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ k *
              ∑ yw ∈ univ.filter (fun yw : V × V =>
                s(yw.1, yw.2) ∈ SCForest.chords H X par ∧
                  SCForest.Crowded H X par (L + k) s(yw.1, yw.2)),
                ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(yw.1, yw.2)) := by
          rw [Walks.sum_dp]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ range (Fintype.card V + 1),
            ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ k * (2 * SCForest.crowdW H X d par (L + k)) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          -- Fiberwise over `yw ↦ s(yw.1, yw.2)` into `(chords H X par).filter (Crowded ...)`
          set Ck := (SCForest.chords H X par).filter (SCForest.Crowded H X par (L + k))
          have hmk : ∀ yw ∈ univ.filter (fun yw : V × V =>
              s(yw.1, yw.2) ∈ SCForest.chords H X par ∧
                SCForest.Crowded H X par (L + k) s(yw.1, yw.2)),
              s(yw.1, yw.2) ∈ Ck := fun yw hyw => by
            simp only [Ck, mem_filter, mem_univ, true_and] at hyw ⊢; exact hyw
          rw [← Finset.sum_fiberwise_of_maps_to hmk, crowdW_eq_filter, Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ => ?_
          have hcongr : ∑ yw ∈ (univ.filter (fun yw : V × V =>
                s(yw.1, yw.2) ∈ SCForest.chords H X par ∧
                  SCForest.Crowded H X par (L + k) s(yw.1, yw.2))).filter
                (fun yw => s(yw.1, yw.2) = e),
                ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(yw.1, yw.2)) =
              ∑ _yw ∈ (univ.filter (fun yw : V × V =>
                s(yw.1, yw.2) ∈ SCForest.chords H X par ∧
                  SCForest.Crowded H X par (L + k) s(yw.1, yw.2))).filter
                (fun yw => s(yw.1, yw.2) = e),
                ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X e) :=
            Finset.sum_congr rfl fun yw hyw => by rw [(mem_filter.1 hyw).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : (univ.filter (fun yw : V × V =>
                s(yw.1, yw.2) ∈ SCForest.chords H X par ∧
                  SCForest.Crowded H X par (L + k) s(yw.1, yw.2))).filter
                (fun yw => s(yw.1, yw.2) = e) ⊆
              univ.filter (fun yw : V × V => s(yw.1, yw.2) = e) :=
            fun yw hyw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hyw).2⟩
          exact_mod_cast (card_le_card hsub).trans (card_ordered_of_sym2_le_two e)
      _ ≤ ∑ k ∈ range (Fintype.card V + 1),
            ((d : ℝ)⁻¹) ^ k * SCForest.crowdW H X d par (L + k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h2d : 2 * ((d : ℝ)⁻¹) ^ 2 ≤ 1 := by
            have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
            have hpos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
            rw [inv_pow, mul_inv_le_iff₀ hpos]
            nlinarith
          have hnn : 0 ≤ ((d : ℝ)⁻¹) ^ k * SCForest.crowdW H X d par (L + k) :=
            mul_nonneg (by positivity) (crowdW_nonneg H X d par (L + k))
          calc ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ k * (2 * SCForest.crowdW H X d par (L + k))
              = (2 * ((d : ℝ)⁻¹) ^ 2) * (((d : ℝ)⁻¹) ^ k * SCForest.crowdW H X d par (L + k)) := by
                ring
            _ ≤ 1 * (((d : ℝ)⁻¹) ^ k * SCForest.crowdW H X d par (L + k)) :=
                mul_le_mul_of_nonneg_right h2d hnn
            _ = ((d : ℝ)⁻¹) ^ k * SCForest.crowdW H X d par (L + k) := one_mul _
  -- Combine Case 2A (at `k = 0`) and Case 2B
  have h0_le : SCForest.crowdW H X d par L ≤
      ∑ k ∈ range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ k * SCForest.crowdW H X d par (L + k) := by
    have h0 := Finset.single_le_sum
      (f := fun k => ((d : ℝ)⁻¹) ^ k * SCForest.crowdW H X d par (L + k))
      (fun k _ => mul_nonneg (by positivity) (crowdW_nonneg H X d par (L + k)))
      (mem_range.2 (Nat.succ_pos (Fintype.card V)))
    simpa using h0
  linarith

end part2

end p5_aux

/-- **[P5]** (cuts.md:52–60). -/
theorem p5_proof {d : ℕ} (hd : 2 ≤ d) : P5Stmt d := by
  intro L
  refine ⟨64 * ((d : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro V _ _ G _ hdeg P _ _ par hpar
  -- Rewrite `∑ x, Wext` as `Part 1 + Part 2`
  have hsplit : ∑ x, Wext G d P par L x =
      (∑ x ∈ exRoots G P, (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1))) +
      (∑ x ∈ exRoots G P, hitMass d (Walks.exG G P.toFinset)
        (crowdSet (Walks.exG G P.toFinset) (exRoots G P) par L) x) := by
    unfold Wext
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_add_distrib]
  rw [hsplit]
  have hp1 := p5_aux.part1_bound G d (hd := hd) hdeg P
  have hp2 := p5_aux.part2_bound hd G hdeg P par L hpar
  have hpc_nn : 0 ≤ SCPathCount.pcN1a d V G P :=
    le_trans zero_le_one (p5_aux.pcN1a_ge_one G d P)
  have hcr_nn : 0 ≤ ∑ k ∈ range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ k *
      SCForest.crowdW (Walks.exG G P.toFinset) (exRoots G P) d par (L + k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (p5_aux.crowdW_nonneg _ _ _ _ _)
  have hc1 : 17 * (d : ℝ) ^ 2 ≤ 64 * ((d : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
  have hc2 : (3 : ℝ) ≤ 64 * ((d : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
  unfold p5Cost
  nlinarith

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p5_proof
