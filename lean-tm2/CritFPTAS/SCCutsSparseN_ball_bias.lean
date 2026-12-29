import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCCutsPreN_p6_ext
import CritFPTAS.SCCutsPreN_p8
import CritFPTAS.SCCutsPreN_p8_ext

/-!
# CUTS-SPARSE node [BALL-BIAS]: exponentially small bias on regular balls (`cuts.md:248`)

Proves `CritFPTAS.SCCutsSparse.N.ball_bias_proof : BallBiasStmt d`, the verbatim frozen statement
of `N.ball_bias` (`SCCutsSparseNodes.lean:85`), from CUTS-PRE `P4Stmt`, `P6Stmt`, `P7Stmt`.
Reuses `SCCutsPre.N.p8_aux.sRow_eq_hcOcc`, `SCCutsPre.N.p8_ext_aux.ex_hcMu_occB_eq_hcOcc`,
`SCCutsPre.N.p6_ext_aux.bPlus_nonneg`, `SCClock.hcE_congr`, `Walks.mem_pfrom`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

section helpers

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At the uniform critical activity `λ_c`, `dartOcc` equals `SCClock.hcOcc` on `univ.erase u`
(`cuts.md:73`, `large.md:§1`). -/
private lemma dartOcc_crit_eq_hcOcc {d : ℕ} {u v : V} (huv : G.Adj u v) :
    SCLarge.dartOcc G d (fun _ => lamc d) u v =
      SCClock.hcOcc G (fun _ => lamc d) (univ.erase u) v := by
  set lam' : V → ℝ := Function.update (Function.update (fun _ => lamc d) u 0) v (lamc d)
  have hne : u ≠ v := G.ne_of_adj huv
  have hu0 : lam' u = 0 := by
    simp [lam', Function.update_of_ne hne]
  have hmean : SCLarge.dartOcc G d (fun _ => lamc d) u v =
      SCCutsPre.Ex (SCProb.hcMu G lam') (SCCutsPre.occB v) := rfl
  rw [hmean, SCCutsPre.N.p8_ext_aux.ex_hcMu_occB_eq_hcOcc G lam' hu0 v]
  refine SCClock.hcE_congr (fun w hw => ?_) (SCClock.occ v)
  have hwu : w ≠ u := (Finset.mem_erase.1 hw).1
  by_cases hwv : w = v
  · simp [lam', hwv]
  · simp [lam', hwv, hwu]

/-- The last two vertices of a path in `fwdPaths` are adjacent (`large.md:§1`). -/
private lemma fwdPaths_adj_last {a x : V} {j : ℕ} {γ : List V}
    (hγ : γ ∈ SCLarge.fwdPaths G a x j) :
    G.Adj (γ.getD j a) (γ.getLastD a) := by
  simp only [SCLarge.fwdPaths, Finset.mem_filter, Walks.mem_pfrom] at hγ
  obtain ⟨⟨-, -, hch⟩, hlen, -⟩ := hγ
  have hne : γ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have h1 : γ.getD j a = γ[j]'(by omega) := List.getD_eq_getElem γ a (by omega)
  have h2 : γ.getLastD a = γ[j + 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem hne]
    congr 1; omega
  rw [h1, h2]
  exact (List.isChain_iff_getElem.1 hch) j (by omega)

/-- A length-`0` forward path from `a → x` is `[a, x]` (`large.md:§1`). -/
private lemma fwdPaths_zero_eq {a x : V} {γ : List V} (hγ : γ ∈ SCLarge.fwdPaths G a x 0) :
    γ = [a, x] := by
  simp only [SCLarge.fwdPaths, Finset.mem_filter, Walks.mem_pfrom] at hγ
  obtain ⟨⟨hhead, -, -⟩, hlen, h1⟩ := hγ
  rcases γ with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
    rw [hhead, h1]
  · simp at hlen

/-- `[a, x]` is in `fwdPaths G a x 0` whenever `G.Adj a x` (`large.md:§1`). -/
private lemma pair_mem_fwdPaths_zero {a x : V} (hax : G.Adj a x) :
    [a, x] ∈ SCLarge.fwdPaths G a x 0 := by
  simp only [SCLarge.fwdPaths, Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl⟩
  · simp [G.ne_of_adj hax]
  · simp [hax]

/-- The tail of a forward path of length `j ≥ 1` lies in `SCCutsPre.survivors G ∅` with matching
final dart (`cuts.md:67,248`). -/
private lemma fwdPaths_tail_mem_survivors {a x : V} {j : ℕ} (hj : 1 ≤ j) {γ : List V}
    (hγ : γ ∈ SCLarge.fwdPaths G a x j) :
    γ.tail ∈ SCCutsPre.survivors G ∅ a x j ∧
      γ.tail.dropLast.getLastD x = γ.getD j a ∧
      γ.tail.getLastD x = γ.getLastD a := by
  simp only [SCLarge.fwdPaths, Finset.mem_filter, Walks.mem_pfrom] at hγ
  obtain ⟨⟨hhead, hnd, hch⟩, hlen, h1⟩ := hγ
  rcases γ with _ | ⟨v0, l⟩
  · simp at hhead
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst v0
  simp only [List.length_cons] at hlen
  have hl_len : l.length = j + 1 := by omega
  have hl_ne : l ≠ [] := by intro h; rw [h] at hl_len; simp at hl_len
  have hl_head : l.head? = some x := by
    rcases l with _ | ⟨y, lt⟩
    · simp at hl_len
    · simpa using h1
  obtain ⟨ha_not, hl_nd⟩ := List.nodup_cons.1 hnd
  have hl_ch : l.IsChain G.Adj := by
    rcases l with _ | ⟨y, lt⟩
    · exact List.isChain_nil
    · exact (List.isChain_cons_cons.1 hch).2
  have hl_surv : l ∈ SCCutsPre.survivors G ∅ a x j := by
    simp only [SCCutsPre.survivors, Finset.mem_filter, Walks.mem_pfrom]
    exact ⟨⟨hl_head, hl_nd, hl_ch⟩, hl_len, ha_not, fun _ _ => Finset.notMem_empty _⟩
  have hdl_ne : l.dropLast ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hl_len] at this
    omega
  have hpar : l.dropLast.getLastD x = (a :: l).getD j a := by
    have hL : l.dropLast.getLastD x = l[j - 1]'(by omega) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hdl_ne, Option.getD_some,
        List.getLast_eq_getElem hdl_ne, List.getElem_dropLast]
      congr 1
      simp [hl_len]
    have hR : (a :: l).getD j a = l[j - 1]'(by omega) := by
      rw [List.getD_eq_getElem (a :: l) a (by simp [hl_len])]
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      simp
    rw [hL, hR]
  have hlast : l.getLastD x = (a :: l).getLastD a := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl_ne,
      List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]
    simp [List.getLast_cons hl_ne]
  exact ⟨hl_surv, hpar, hlast⟩

/-- The final dart of any `l ∈ survivors G ∅ a x j` (`j ≥ 1`) is an edge of `G` (`cuts.md:67`). -/
private lemma survivors_adj_last {a x : V} {j : ℕ} (hj : 1 ≤ j) {l : List V}
    (hl : l ∈ SCCutsPre.survivors G ∅ a x j) :
    G.Adj (l.dropLast.getLastD x) (l.getLastD x) := by
  simp only [SCCutsPre.survivors, Finset.mem_filter, Walks.mem_pfrom] at hl
  obtain ⟨⟨-, -, hch⟩, hlen, -, -⟩ := hl
  have hl_ne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hdl_ne : l.dropLast ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hlen] at this
    omega
  have h1 : l.dropLast.getLastD x = l[j - 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hdl_ne, Option.getD_some,
      List.getLast_eq_getElem hdl_ne, List.getElem_dropLast]
    congr 1; simp [hlen]
  have h2 : l.getLastD x = l[(j - 1) + 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl_ne, Option.getD_some,
      List.getLast_eq_getElem hl_ne]
    congr 1; omega
  rw [h1, h2]
  exact (List.isChain_iff_getElem.1 hch) (j - 1) (by omega)

/-- Descendant `bPlus` bound from (P6) for every forward path `γ ∈ fwdPaths G a x j`
(`cuts.md:67-71,248`). -/
private lemma bPlus_desc_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {C6 : ℝ}
    (hcmp : ∀ (O : Finset V) (a x : V) (J j : ℕ), G.Adj a x → 1 ≤ j →
      ∑ l ∈ SCCutsPre.survivors G O a x j,
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J ≤
        SCCutsPre.bPlus G d O a x (J + j))
    (h6x : ∀ (a x : V) (J : ℕ), G.Adj a x →
      SCCutsPre.bPlus G d ∅ a x J ≤ C6 * (1 + (J : ℝ)) ^ 6 * SCCutsPre.V0c G d x)
    {a x : V} (hax : G.Adj a x) {j : ℕ} {γ : List V} (hγ : γ ∈ SCLarge.fwdPaths G a x j)
    (J : ℕ) :
    SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) J ≤
      C6 * (d : ℝ) ^ j * (1 + ((J + j : ℕ) : ℝ)) ^ 6 * SCCutsPre.V0c G d x := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hbp_step : SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) J ≤
      (d : ℝ) ^ j * SCCutsPre.bPlus G d ∅ a x (J + j) := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hγ0 := fwdPaths_zero_eq G hγ
      rw [hγ0]; simp
    · obtain ⟨hl_surv, hpar, hlast⟩ := fwdPaths_tail_mem_survivors G hjpos hγ
      have hnn_all : ∀ l' ∈ SCCutsPre.survivors G ∅ a x j,
          0 ≤ ((d : ℝ)⁻¹) ^ j *
            SCCutsPre.bDart G d ∅ (l'.dropLast.getLastD x) (l'.getLastD x) J := by
        intro l' hl'
        have hadj' : G.Adj (l'.dropLast.getLastD x) (l'.getLastD x) :=
          survivors_adj_last G hjpos hl'
        have hnn : 0 ≤ SCCutsPre.bDart G d ∅ (l'.dropLast.getLastD x) (l'.getLastD x) J := by
          unfold SCCutsPre.bDart
          rw [if_neg (Finset.notMem_empty _)]
          exact SCCutsPre.N.p6_ext_aux.bPlus_nonneg (by omega) hdeg ∅ hadj'.symm J
        exact mul_nonneg (by positivity) hnn
      have hsingle : ((d : ℝ)⁻¹) ^ j *
          SCCutsPre.bDart G d ∅ (γ.tail.dropLast.getLastD x) (γ.tail.getLastD x) J ≤
          ∑ l' ∈ SCCutsPre.survivors G ∅ a x j,
            ((d : ℝ)⁻¹) ^ j *
              SCCutsPre.bDart G d ∅ (l'.dropLast.getLastD x) (l'.getLastD x) J :=
        Finset.single_le_sum hnn_all hl_surv
      have hterm_le : ((d : ℝ)⁻¹) ^ j *
          SCCutsPre.bDart G d ∅ (γ.tail.dropLast.getLastD x) (γ.tail.getLastD x) J ≤
          SCCutsPre.bPlus G d ∅ a x (J + j) :=
        hsingle.trans (hcmp ∅ a x J j hax hjpos)
      rw [hpar, hlast] at hterm_le
      have hbd : SCCutsPre.bDart G d ∅ (γ.getD j a) (γ.getLastD a) J =
          SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) J := by
        unfold SCCutsPre.bDart; rw [if_neg (Finset.notMem_empty _)]
      rw [hbd] at hterm_le
      have hmul := mul_le_mul_of_nonneg_left hterm_le (pow_nonneg hd0.le j)
      have hcancel : (d : ℝ) ^ j *
          (((d : ℝ)⁻¹) ^ j * SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) J) =
          SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) J := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
      rwa [hcancel] at hmul
  calc SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) J
      ≤ (d : ℝ) ^ j * SCCutsPre.bPlus G d ∅ a x (J + j) := hbp_step
    _ ≤ (d : ℝ) ^ j * (C6 * (1 + ((J + j : ℕ) : ℝ)) ^ 6 * SCCutsPre.V0c G d x) :=
        mul_le_mul_of_nonneg_left (h6x a x (J + j) hax) (pow_nonneg hd0.le j)
    _ = C6 * (d : ℝ) ^ j * (1 + ((J + j : ℕ) : ℝ)) ^ 6 * SCCutsPre.V0c G d x := by ring

end helpers

/-- **[BALL-BIAS]** (`BallBiasStmt`; `cuts.md:248`, frozen template `SCCutsSparseNodes.lean:85`). -/
theorem ball_bias_proof {d : ℕ} (hd : 2 ≤ d) (h4 : SCCutsPre.P4Stmt d) (h6 : SCCutsPre.P6Stmt d)
    (h7 : SCCutsPre.P7Stmt d) : BallBiasStmt d := by
  obtain ⟨C6, hC6, H6⟩ := h6
  obtain ⟨C7, hC7, H7⟩ := h7
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  set κ : ℝ := Real.log (d : ℝ) / 2 with hκ_def
  have hκ : 0 < κ := by positivity
  set Cb : ℝ := C7 * (1 + Real.sqrt (C6 * (5 : ℝ) ^ 6)) with hCb_def
  have hCb : 0 ≤ Cb := by positivity
  refine ⟨κ, Cb, hκ, hCb, fun V _ _ G _ hdeg a x s hax hs hV0 => ?_⟩
  have hmain : ∀ j ≤ ⌊(1 / 4 : ℝ) * (s : ℝ)⌋₊, ∀ γ ∈ SCLarge.fwdPaths G a x j,
      |SCClock.hcOcc G (fun _ => lamc d) (univ.erase (γ.getD j a)) (γ.getLastD a) - (d : ℝ)⁻¹| ≤
        Cb * Real.exp (-(κ * (s : ℝ))) := by
    intro j hj γ hγ
    have huv : G.Adj (γ.getD j a) (γ.getLastD a) := fwdPaths_adj_last G hγ
    have hjs : j ≤ s := by
      have h1 : (j : ℝ) ≤ (⌊(1 / 4 : ℝ) * (s : ℝ)⌋₊ : ℝ) := by exact_mod_cast hj
      have h2 : (⌊(1 / 4 : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (1 / 4 : ℝ) * (s : ℝ) :=
        Nat.floor_le (by positivity)
      have h3 : (j : ℝ) ≤ (s : ℝ) := by linarith
      exact_mod_cast h3
    set J : ℕ := d ^ s with hJ_def
    have hJ1 : 1 ≤ J := Nat.one_le_pow s d (by omega)
    have hbp_v0 := bPlus_desc_le G hd hdeg (H6 V G hdeg).1 (H6 V G hdeg).2.1 hax hγ (J + 4)
    have hpoly_nat : 1 + (J + 4 + j) ≤ 5 * J := by
      have h1 : s < 2 ^ s := Nat.lt_two_pow_self
      have h2 : 2 ^ s ≤ d ^ s := Nat.pow_le_pow_left hd s
      have h3 : 2 ≤ 2 ^ s := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      omega
    have hpoly : 1 + ((J + 4 + j : ℕ) : ℝ) ≤ 5 * (d : ℝ) ^ s := by
      have hcast : ((1 + (J + 4 + j) : ℕ) : ℝ) ≤ ((5 * J : ℕ) : ℝ) := by exact_mod_cast hpoly_nat
      simpa [hJ_def] using hcast
    have hpow6 : (1 + ((J + 4 + j : ℕ) : ℝ)) ^ 6 ≤ (5 : ℝ) ^ 6 * (d : ℝ) ^ (6 * s) := by
      calc (1 + ((J + 4 + j : ℕ) : ℝ)) ^ 6
          ≤ (5 * (d : ℝ) ^ s) ^ 6 := pow_le_pow_left₀ (by positivity) hpoly 6
        _ = (5 : ℝ) ^ 6 * ((d : ℝ) ^ s) ^ 6 := mul_pow _ _ _
        _ = (5 : ℝ) ^ 6 * (d : ℝ) ^ (6 * s) := by rw [← pow_mul, mul_comm s 6]
    have hpow_comb : (d : ℝ) ^ j * (d : ℝ) ^ (6 * s) * (d : ℝ) * ((d : ℝ)⁻¹) ^ (10 * s) ≤
        (((d : ℝ)⁻¹) ^ s) ^ 2 := by
      have hnum : (d : ℝ) ^ j * (d : ℝ) ^ (6 * s) * (d : ℝ) = (d : ℝ) ^ (j + 6 * s + 1) := by
        rw [pow_add, pow_add, pow_one]
      have hle8 : (d : ℝ) ^ (j + 6 * s + 1) ≤ (d : ℝ) ^ (8 * s) :=
        pow_le_pow_right₀ hd1.le (by omega)
      calc (d : ℝ) ^ j * (d : ℝ) ^ (6 * s) * (d : ℝ) * ((d : ℝ)⁻¹) ^ (10 * s)
          = (d : ℝ) ^ (j + 6 * s + 1) * ((d : ℝ)⁻¹) ^ (10 * s) := by rw [hnum]
        _ ≤ (d : ℝ) ^ (8 * s) * ((d : ℝ)⁻¹) ^ (10 * s) :=
            mul_le_mul_of_nonneg_right hle8 (by positivity)
        _ = (d : ℝ) ^ (8 * s) * (((d : ℝ)⁻¹) ^ (8 * s) * ((d : ℝ)⁻¹) ^ (2 * s)) := by
            rw [show 10 * s = 8 * s + 2 * s by omega, pow_add]
        _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ (8 * s) * ((d : ℝ)⁻¹) ^ (2 * s) := by
            rw [← mul_assoc, ← mul_pow]
        _ = ((d : ℝ)⁻¹) ^ (2 * s) := by rw [mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
        _ = (((d : ℝ)⁻¹) ^ s) ^ 2 := by rw [← pow_mul, mul_comm s 2]
    have hbp_bound : SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) (J + 4) ≤
        (C6 * (5 : ℝ) ^ 6) * (((d : ℝ)⁻¹) ^ s) ^ 2 := by
      calc SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) (J + 4)
          ≤ C6 * (d : ℝ) ^ j * (1 + ((J + 4 + j : ℕ) : ℝ)) ^ 6 * SCCutsPre.V0c G d x := hbp_v0
        _ ≤ C6 * (d : ℝ) ^ j * (1 + ((J + 4 + j : ℕ) : ℝ)) ^ 6 *
              ((d : ℝ) * ((d : ℝ)⁻¹) ^ (10 * s)) :=
            mul_le_mul_of_nonneg_left hV0 (by positivity)
        _ ≤ C6 * (d : ℝ) ^ j * ((5 : ℝ) ^ 6 * (d : ℝ) ^ (6 * s)) *
              ((d : ℝ) * ((d : ℝ)⁻¹) ^ (10 * s)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hpow6 (by positivity)
        _ = (C6 * (5 : ℝ) ^ 6) *
              ((d : ℝ) ^ j * (d : ℝ) ^ (6 * s) * (d : ℝ) * ((d : ℝ)⁻¹) ^ (10 * s)) := by ring
        _ ≤ (C6 * (5 : ℝ) ^ 6) * (((d : ℝ)⁻¹) ^ s) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    set E : ℝ := Real.exp (κ * (s : ℝ)) with hE_def
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_sq : E ^ 2 = (d : ℝ) ^ s := by
      calc E ^ 2 = Real.exp ((2 : ℕ) * (κ * (s : ℝ))) := (Real.exp_natCast_mul 2 _).symm
        _ = Real.exp ((s : ℝ) * Real.log (d : ℝ)) := by
            congr 1; rw [hκ_def]; push_cast; ring
        _ = (Real.exp (Real.log (d : ℝ))) ^ s := Real.exp_natCast_mul s _
        _ = (d : ℝ) ^ s := by rw [Real.exp_log hd0]
    have hJ_sqrt : 1 / Real.sqrt (J : ℝ) = Real.exp (-(κ * (s : ℝ))) := by
      have hcastJ : (J : ℝ) = E ^ 2 := by rw [hJ_def, Nat.cast_pow, hE_sq]
      rw [hcastJ, Real.sqrt_sq hE_pos.le, one_div, hE_def, Real.exp_neg]
    have hinv_le : ((d : ℝ)⁻¹) ^ s ≤ Real.exp (-(κ * (s : ℝ))) := by
      have h1leE : 1 ≤ E := Real.one_le_exp (by positivity)
      have hEinv_le : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1leE
      calc ((d : ℝ)⁻¹) ^ s = ((d : ℝ) ^ s)⁻¹ := inv_pow (d : ℝ) s
        _ = (E ^ 2)⁻¹ := by rw [hE_sq]
        _ = E⁻¹ * E⁻¹ := by rw [sq, mul_inv]
        _ ≤ E⁻¹ * 1 := mul_le_mul_of_nonneg_left hEinv_le (inv_nonneg.2 hE_pos.le)
        _ = Real.exp (-(κ * (s : ℝ))) := by rw [mul_one, hE_def, Real.exp_neg]
    have hsqrt_bp : Real.sqrt (SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) (J + 4)) ≤
        Real.sqrt (C6 * (5 : ℝ) ^ 6) * Real.exp (-(κ * (s : ℝ))) := by
      calc Real.sqrt (SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) (J + 4))
          ≤ Real.sqrt ((C6 * (5 : ℝ) ^ 6) * (((d : ℝ)⁻¹) ^ s) ^ 2) :=
            Real.sqrt_le_sqrt hbp_bound
        _ = Real.sqrt (C6 * (5 : ℝ) ^ 6) * Real.sqrt ((((d : ℝ)⁻¹) ^ s) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (C6 * (5 : ℝ) ^ 6) * ((d : ℝ)⁻¹) ^ s := by
            rw [Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt (C6 * (5 : ℝ) ^ 6) * Real.exp (-(κ * (s : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg _)
    have h7app := H7 V G hdeg (fun _ => lamc d) ∅ (fun _ => ⟨(lamc_pos hd).le, le_rfl⟩)
      (fun _ _ => rfl) (γ.getD j a) (γ.getLastD a) J huv rfl hJ1
    calc |SCClock.hcOcc G (fun _ => lamc d) (univ.erase (γ.getD j a)) (γ.getLastD a) - (d : ℝ)⁻¹|
        ≤ C7 * (1 / Real.sqrt (J : ℝ) +
            Real.sqrt (SCCutsPre.bPlus G d ∅ (γ.getD j a) (γ.getLastD a) (J + 4))) := h7app
      _ ≤ C7 * (Real.exp (-(κ * (s : ℝ))) +
            Real.sqrt (C6 * (5 : ℝ) ^ 6) * Real.exp (-(κ * (s : ℝ)))) := by
          rw [hJ_sqrt]
          exact mul_le_mul_of_nonneg_left (by linarith) hC7
      _ = Cb * Real.exp (-(κ * (s : ℝ))) := by rw [hCb_def]; ring
  constructor
  · intro j hj γ hγ
    rw [dartOcc_crit_eq_hcOcc G (fwdPaths_adj_last G hγ)]
    exact hmain j hj γ hγ
  · rw [SCCutsPre.N.p8_aux.sRow_eq_hcOcc hd G hax]
    have h0 := hmain 0 (Nat.zero_le _) [a, x] (pair_mem_fwdPaths_zero G hax)
    simpa using h0

/-- Exact match with the frozen type of `N.ball_bias`. -/
example {d : ℕ} (hd : 2 ≤ d) (h4 : SCCutsPre.P4Stmt d) (h6 : SCCutsPre.P6Stmt d)
    (h7 : SCCutsPre.P7Stmt d) :
    BallBiasStmt d = type_of% (ball_bias_proof hd h4 h6 h7) := rfl

end CritFPTAS.SCCutsSparse.N
