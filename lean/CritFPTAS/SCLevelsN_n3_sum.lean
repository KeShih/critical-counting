import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCCutsPreFinal

/-!
# SC-LEVELS node [N3-SUM] (`SCLevelsNodes.lean:118`), proved

`n3_sum_proof` has the frozen type of `N.n3_sum` (re-frozen 2026-12-25 noon, input `LVN5Stmt`).
Proof (`SCLevelsNodes.lean:109` plan): `vAct ≤ 2W_i + d^{-H_i} + d^{-F_i}` (`vAct_le`, from
`d^{-R_i} ≤ W_i`); the window `W`-sum is the (N3) hypothesis; bounded pivot multiplicity moves the
cap weights to the backbone (`n3_window_pivot_le`), and LV-N5 with `C₋, C₊ ≥ 3` sums them against
the series `Σ(1+h)⁶2^{-h}` (`capSum_le`).  Also kept: `n3_sum_of_slot_v0`, a valid conditional
lemma (its per-row hypothesis is not the source's third estimate).  No hypotheses beyond the frozen
ones.
-/

noncomputable section

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels

/-- The local row hypotheses reduce the window sum to its cardinality; `levels.md:37`. -/
private lemma n3_window_sum_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d N K Cadm CB g : ℕ} {v : ℕ → V}
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : LvRows V d ι) (m o : ι → ℕ) (m₁ o₁ : ℕ)
    (hrow : ∀ i, RowOK G d v N K Cadm CB g F i) :
    ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), F.W i ≤
      ((univ.filter (fun i => m i = m₁ ∧ o i = o₁)).card : ℝ) := by
  calc
    ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), F.W i ≤
        ∑ _i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), (1 : ℝ) := by
      exact sum_le_sum fun i _ => (hrow i).whi
    _ = ((univ.filter (fun i => m i = m₁ ∧ o i = o₁)).card : ℝ) := by simp

/-- Bounded pivot multiplicity gives the elementary window-count estimate; `levels.md:27`. -/
private lemma n3_window_card_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d N K Cadm CB g : ℕ} {v : ℕ → V}
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : LvRows V d ι) (m o : ι → ℕ) (m₁ o₁ : ℕ)
    (mult : ℝ) (hrow : ∀ i, RowOK G d v N K Cadm CB g F i)
    (hmult : ∀ p, ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁),
      Probe3LEVELS.ind (F.pos i = p) ≤ mult) :
    ((univ.filter (fun i => m i = m₁ ∧ o i = o₁)).card : ℝ) ≤ mult * (N + 1) := by
  classical
  let I := univ.filter (fun i => m i = m₁ ∧ o i = o₁)
  have hmaps : (I : Set ι).MapsTo F.pos (range (N + 1)) := by
    intro i hi
    exact mem_range.2 (Nat.lt_succ_of_le (hrow i).pos_le)
  have hcard : (I.card : ℝ) = ∑ p ∈ range (N + 1),
      ((I.filter (fun i => F.pos i = p)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ p ∈ range (N + 1), ((I.filter (fun i => F.pos i = p)).card : ℝ) ≤ mult := by
    intro p _
    calc
      ((I.filter (fun i => F.pos i = p)).card : ℝ) =
          ∑ i ∈ I, Probe3LEVELS.ind (F.pos i = p) := by
        unfold Probe3LEVELS.ind
        rw [natCast_card_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : F.pos i = p <;> simp [h]
      _ ≤ mult := hmult p
  change (I.card : ℝ) ≤ mult * (N + 1)
  calc
    (I.card : ℝ) = ∑ p ∈ range (N + 1), ((I.filter (fun i => F.pos i = p)).card : ℝ) := hcard
    _ ≤ ∑ _p ∈ range (N + 1), mult := sum_le_sum hfiber
    _ = mult * (N + 1) := by simp [nsmul_eq_mul, mul_comm]

/-- Neighbour comparability of `V₀` of the cuts (`SCTransport.v0_bundle`, `SCCutsPreFinal.lean:86`). -/
private lemma n3_v0c_nbr {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x y : V, G.Adj x y →
        SCCutsPre.V0c G d x ≤ C * SCCutsPre.V0c G d y := by
  obtain ⟨Ch, -, HC⟩ := SCCutsPre.p4_charge hd
  obtain ⟨C, hC, H0⟩ := SCTransport.v0_bundle hd Ch
  refine ⟨C, hC, fun V _ _ G _ hdeg x y hxy => ?_⟩
  obtain ⟨hh, hG, -⟩ := HC V G hdeg
  exact (H0 V G hdeg _ hh hG).2.2.2.2 x y hxy

/-- Bounded pivot multiplicity transfers a window sum of a pivot function to the backbone sum. -/
private lemma n3_window_pivot_le {V : Type} {d : ℕ} {ι : Type} (F : LvRows V d ι) (I : Finset ι)
    (N : ℕ) (mult : ℝ) (hpos : ∀ i, F.pos i ≤ N)
    (hmult : ∀ p, ∑ i ∈ I, Probe3LEVELS.ind (F.pos i = p) ≤ mult) (f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    ∑ i ∈ I, f (F.pos i) ≤ mult * ∑ p ∈ range (N + 1), f p := by
  classical
  have hmaps : ∀ i ∈ I, F.pos i ∈ range (N + 1) := fun i _ =>
    mem_range.2 (Nat.lt_succ_of_le (hpos i))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => f (F.pos i)), Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hcard : ((I.filter (fun i => F.pos i = p)).card : ℝ) ≤ mult := by
    calc
      ((I.filter (fun i => F.pos i = p)).card : ℝ) =
          ∑ i ∈ I, Probe3LEVELS.ind (F.pos i = p) := by
        unfold Probe3LEVELS.ind
        rw [natCast_card_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : F.pos i = p <;> simp [h]
      _ ≤ mult := hmult p
  calc
    ∑ i ∈ I.filter (fun i => F.pos i = p), f (F.pos i) =
        ∑ _i ∈ I.filter (fun i => F.pos i = p), f p := by
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.1 hi).2]
    _ = ((I.filter (fun i => F.pos i = p)).card : ℝ) * f p := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ mult * f p := mul_le_mul_of_nonneg_right hcard (hf p)

/-- Bounded pivot multiplicity transfers a window sum of `V₀` at the pivots to the backbone sum. -/
private lemma n3_window_v0c_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (v : ℕ → V) (N : ℕ)
    {ι : Type} (F : LvRows V d ι) (I : Finset ι) (mult : ℝ)
    (hpos : ∀ i, F.pos i ≤ N)
    (hmult : ∀ p, ∑ i ∈ I, Probe3LEVELS.ind (F.pos i = p) ≤ mult) :
    ∑ i ∈ I, SCCutsPre.V0c G d (v (F.pos i)) ≤
      mult * ∑ p ∈ range (N + 1), SCCutsPre.V0c G d (v p) :=
  n3_window_pivot_le F I N mult hpos hmult (fun p => SCCutsPre.V0c G d (v p))
    (fun p => (SCCutsPre.V0c_pos hd V G hdeg (v p)).le)

/-- The backbone sum of `V₀` as a sum over positions (`IsBackbone` is injective on `0..N`). -/
private lemma n3_bb_sum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (v : ℕ → V) (N : ℕ)
    (hbb : IsBackbone G v N) :
    ∑ p ∈ range (N + 1), SCCutsPre.V0c G d (v p) =
      ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x := by
  have himg : (bbList v N).toFinset = (range (N + 1)).image v := by
    ext x
    simp [bbList, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_image,
      Finset.mem_range]
  rw [himg, Finset.sum_image]
  intro p hp q hq hpq
  exact hbb.2 p q (Nat.lt_succ_iff.1 (mem_range.1 hp)) (Nat.lt_succ_iff.1 (mem_range.1 hq)) hpq

/-- **[N3-SUM] under the third estimate of (N3)** (`levels.md:37`, `W_i ≤ C_η e^{ηm}V₀(x_i)`): with
that per-row bound on the window, bounded pivot multiplicity gives the frozen window-sum
conclusion. -/
theorem n3_sum_of_slot_v0 {d : ℕ} (hd : 2 ≤ d) (K Cadm CB g : ℕ) (mult Cw : ℝ)
    (hmult0 : 0 ≤ mult) (hCw : 0 ≤ Cw) (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), IsBackbone G v N →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (F : LvRows V d ι) (m o : ι → ℕ) (m₁ o₁ : ℕ),
        (∀ i, RowOK G d v N K Cadm CB g F i) →
        (∀ p, ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁),
          Probe3LEVELS.ind (F.pos i = p) ≤ mult) →
        (∀ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁),
          F.W i ≤ Cw * Real.exp (η * m₁) * SCCutsPre.V0c G d (F.x i)) →
        ∑ i ∈ univ.filter (fun i => m i = m₁ ∧ o i = o₁), F.W i ≤
          C * Real.exp (η * m₁) * zN5 G d (bbList v N) := by
  obtain ⟨Cnb, hCnb, Hnb⟩ := n3_v0c_nbr hd
  have hCnb0 : (0 : ℝ) ≤ Cnb := le_trans zero_le_one hCnb
  refine ⟨Cw * Cnb * mult, by positivity, ?_⟩
  intro V _ _ G _ hdeg v N hbb ι _ _ F m o m₁ o₁ hrow hmult hW
  set I := univ.filter (fun i => m i = m₁ ∧ o i = o₁) with hI
  set E : ℝ := Real.exp (η * m₁) with hE
  have hE0 : (0 : ℝ) < E := Real.exp_pos _
  have hstep : ∑ i ∈ I, F.W i ≤ Cw * E * Cnb * ∑ i ∈ I, SCCutsPre.V0c G d (v (F.pos i)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    refine le_trans (hW i hi) ?_
    have := Hnb V G hdeg (F.x i) (v (F.pos i)) (hrow i).adj.symm
    calc Cw * E * SCCutsPre.V0c G d (F.x i)
        ≤ Cw * E * (Cnb * SCCutsPre.V0c G d (v (F.pos i))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = Cw * E * Cnb * SCCutsPre.V0c G d (v (F.pos i)) := by ring
  have hwin := n3_window_v0c_le hd hdeg v N F I mult (fun i => (hrow i).pos_le) hmult
  have hbbsum := n3_bb_sum (G := G) (d := d) v N hbb
  have hpc : (0 : ℝ) ≤ SCPathCount.pcN1a d V G (bbList v N) :=
    le_trans zero_le_one (SCCutsPre.N.p5_aux.pcN1a_ge_one G d (bbList v N))
  have hz : ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x ≤ zN5 G d (bbList v N) := by
    unfold zN5
    linarith
  have hmono : Cw * E * Cnb * ∑ i ∈ I, SCCutsPre.V0c G d (v (F.pos i)) ≤
      Cw * E * Cnb * (mult * ∑ p ∈ range (N + 1), SCCutsPre.V0c G d (v p)) :=
    mul_le_mul_of_nonneg_left hwin (by positivity)
  have hfin : Cw * E * Cnb * (mult * ∑ p ∈ range (N + 1), SCCutsPre.V0c G d (v p)) ≤
      Cw * Cnb * mult * E * zN5 G d (bbList v N) := by
    rw [hbbsum]
    have h1 : Cw * E * Cnb * (mult * ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x) =
        (Cw * Cnb * mult * E) * ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

/-! ## [N3-SUM] from the (N3) window estimate and LV-N5 -/

/-- The weight `x^H` of a cap `H ∈ ℕ∞` (`0` at `H = ∞`); `levels.md:253` `d^{-H_i}`. -/
private def capWt (x : ℝ) (H : ℕ∞) : ℝ := if H = ⊤ then 0 else x ^ H.toNat

private lemma capWt_nonneg {x : ℝ} (hx : 0 ≤ x) (H : ℕ∞) : 0 ≤ capWt x H := by
  unfold capWt; split_ifs <;> positivity

/-- `x^{min(R,H,F)} ≤ x^R + x^H + x^F` (`levels.md:51`, `ρ_i = min(R_i,H_i,F_i)`). -/
private lemma pow_rhoCap_le {x : ℝ} (hx : 0 ≤ x) (R : ℕ) (H F : ℕ∞) :
    x ^ Probe3LEVELS.rhoCap R H F ≤ x ^ R + capWt x H + capWt x F := by
  have h0 := capWt_nonneg hx H
  have h1 := capWt_nonneg hx F
  have h2 : 0 ≤ x ^ R := pow_nonneg hx R
  unfold Probe3LEVELS.rhoCap
  have hne : min (R : ℕ∞) (min H F) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top R) (min_le_left _ _)
  rcases min_choice (R : ℕ∞) (min H F) with h | h
  · rw [h, ENat.toNat_natCast]; linarith
  · rw [h] at hne ⊢
    rcases min_choice H F with h' | h'
    · rw [h'] at hne ⊢
      have : capWt x H = x ^ H.toNat := by simp [capWt, hne]
      linarith
    · rw [h'] at hne ⊢
      have : capWt x F = x ^ F.toNat := by simp [capWt, hne]
      linarith

/-- `V_i = vAct ≤ 2W_i + d^{-H_i} + d^{-F_i}` (`levels.md:253`; `d^{-R_i} ≤ W_i`). -/
private lemma vAct_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {ι : Type} [Fintype ι] (v : ℕ → V)
    (N Cm Cp : ℕ) (F : LvRows V d ι) (i : ι) (hW : 0 < F.W i) :
    vAct G v N Cm Cp F i ≤ 2 * F.W i + capWt (d : ℝ)⁻¹ (SC.Phi.Geo3.capHi G v Cm (F.pos i)) +
      capWt (d : ℝ)⁻¹ (SC.Phi.Geo3.capFi G v Cp N (F.pos i)) := by
  unfold vAct SC.Phi.Geo3.rhoN4
  have hx : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have h1 := pow_rhoCap_le hx (F.R i) (SC.Phi.Geo3.capHi G v Cm (F.pos i))
    (SC.Phi.Geo3.capFi G v Cp N (F.pos i))
  have h2 : ((d : ℝ)⁻¹) ^ F.R i ≤ F.W i := SCCutsPre.inv_pow_rIdx_le hd hW
  have h3 := capWt_nonneg hx (SC.Phi.Geo3.capHi G v Cm (F.pos i))
  have h4 := capWt_nonneg hx (SC.Phi.Geo3.capFi G v Cp N (F.pos i))
  apply max_le <;> linarith

/-- The series constant `64 Σ n⁶2^{-n} + 2 ≥ Σ (1+n)⁶ 2^{-n}`. -/
private def serT : ℝ := 64 * ∑' n : ℕ, (n : ℝ) ^ 6 * (1 / 2 : ℝ) ^ n + 2

private lemma serT_nonneg : 0 ≤ serT := by
  unfold serT
  have : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 6 * (1 / 2 : ℝ) ^ n := tsum_nonneg fun n => by positivity
  linarith

private lemma ser_partial_le (M : ℕ) :
    ∑ n ∈ range M, (1 + (n : ℝ)) ^ 6 * (1 / 2 : ℝ) ^ n ≤ serT := by
  have hs1 : Summable (fun n : ℕ => (n : ℝ) ^ 6 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 6 (by norm_num)
  have hs2 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpt : ∀ n : ℕ, (1 + (n : ℝ)) ^ 6 ≤ 64 * (n : ℝ) ^ 6 + 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
      have : (1 + (n : ℝ)) ^ 6 ≤ (2 * (n : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      nlinarith [this]
  calc ∑ n ∈ range M, (1 + (n : ℝ)) ^ 6 * (1 / 2 : ℝ) ^ n
      ≤ ∑ n ∈ range M, (64 * ((n : ℝ) ^ 6 * (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ n) := by
        refine sum_le_sum fun n _ => ?_
        have := hpt n
        have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        nlinarith
    _ = 64 * ∑ n ∈ range M, (n : ℝ) ^ 6 * (1 / 2 : ℝ) ^ n +
          ∑ n ∈ range M, (1 / 2 : ℝ) ^ n := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ 64 * ∑' n : ℕ, (n : ℝ) ^ 6 * (1 / 2 : ℝ) ^ n + ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
        gcongr
        · exact hs1.sum_le_tsum _ (fun n _ => by positivity)
        · exact hs2.sum_le_tsum _ (fun n _ => by positivity)
    _ = serT := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        unfold serT; norm_num

/-- **Cap sum** (`levels.md:253`, "by (N5)"): the (N5) count
`#{p : a_p ≤ h} ≤ C₅(1+h)⁶d^{2h+1}Z` gives `Σ_p d^{-C(1+a_p)} ≤ C₅·serT·Z` for `C ≥ 3`. -/
private lemma capSum_le {P : Type} (S : Finset P) (a : P → ℕ∞) {d : ℕ} (hd : 2 ≤ d) {C : ℕ}
    (hC : 3 ≤ C) {C5 Z : ℝ} (hC5 : 0 ≤ C5) (hZ : 0 ≤ Z)
    (hN : ∀ h : ℕ, ((S.filter (fun p => a p ≤ (h : ℕ∞))).card : ℝ) ≤
      C5 * (1 + (h : ℝ)) ^ 6 * (d : ℝ) ^ (2 * h + 1) * Z) :
    ∑ p ∈ S, capWt (d : ℝ)⁻¹ (Probe3LEVELS.capH C (a p)) ≤ C5 * serT * Z := by
  classical
  set x : ℝ := (d : ℝ)⁻¹ with hxdef
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hxdef, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have hx1 : x ≤ 1 := by linarith
  have hdx : (d : ℝ) * x = 1 := by rw [hxdef]; field_simp
  set M := S.sup (fun p => (a p).toNat) + 1 with hM
  -- each cap weight as a sum over the finite values of `a_p`
  have hstep : ∀ p ∈ S, capWt x (Probe3LEVELS.capH C (a p)) ≤
      ∑ n ∈ range M, (if a p = (n : ℕ∞) then (1 : ℝ) else 0) * x ^ (C * (1 + n)) := by
    intro p hp
    by_cases ht : a p = ⊤
    · have hC0 : (C : ℕ∞) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
      have : Probe3LEVELS.capH C (a p) = ⊤ := by
        unfold Probe3LEVELS.capH; rw [ht, add_top, ENat.mul_top hC0]
      rw [this]
      simp only [capWt, if_true]
      exact sum_nonneg fun n _ => by split_ifs <;> positivity
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 ht
      have hkM : k ∈ range M := by
        have : (a p).toNat ≤ S.sup (fun p => (a p).toNat) := Finset.le_sup (f := fun p => (a p).toNat) hp
        rw [← hk, ENat.toNat_natCast] at this
        exact mem_range.2 (by omega)
      have hcap : Probe3LEVELS.capH C (a p) = ((C * (1 + k) : ℕ) : ℕ∞) := by
        unfold Probe3LEVELS.capH; rw [← hk]; push_cast; rfl
      rw [hcap, ← hk]
      simp only [capWt, ENat.natCast_ne_top, if_false, ENat.toNat_natCast, Nat.cast_inj]
      rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hn; simp [Ne.symm hn]
      · intro h; exact absurd hkM h
  have hcnt : ∀ n : ℕ, ∑ p ∈ S, (if a p = (n : ℕ∞) then (1 : ℝ) else 0) ≤
      ((S.filter (fun p => a p ≤ (n : ℕ∞))).card : ℝ) := by
    intro n
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card fun p hp => by
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.le⟩
  have hterm : ∀ n : ℕ, (d : ℝ) ^ (2 * n + 1) * x ^ (C * (1 + n)) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have e1 : x ^ (C * (1 + n)) ≤ x ^ (3 * (1 + n)) :=
      pow_le_pow_of_le_one hx0 hx1 (Nat.mul_le_mul_right _ hC)
    have e2 : (d : ℝ) ^ (2 * n + 1) * x ^ (3 * (1 + n)) = x ^ n * x ^ 2 := by
      have : x ^ (3 * (1 + n)) = x ^ (2 * n + 1) * (x ^ n * x ^ 2) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [this, ← mul_assoc, ← mul_pow, hdx, one_pow, one_mul]
    have e3 : x ^ n * x ^ 2 ≤ (1 / 2 : ℝ) ^ n := by
      have : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
      calc x ^ n * x ^ 2 ≤ x ^ n * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = x ^ n := mul_one _
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hx0 hx2 n
    calc (d : ℝ) ^ (2 * n + 1) * x ^ (C * (1 + n))
        ≤ (d : ℝ) ^ (2 * n + 1) * x ^ (3 * (1 + n)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ n := by rw [e2]; exact e3
  calc ∑ p ∈ S, capWt x (Probe3LEVELS.capH C (a p))
      ≤ ∑ p ∈ S, ∑ n ∈ range M, (if a p = (n : ℕ∞) then (1 : ℝ) else 0) * x ^ (C * (1 + n)) :=
        sum_le_sum hstep
    _ = ∑ n ∈ range M, (∑ p ∈ S, (if a p = (n : ℕ∞) then (1 : ℝ) else 0)) * x ^ (C * (1 + n)) := by
        rw [sum_comm]; exact sum_congr rfl fun n _ => (sum_mul _ _ _).symm
    _ ≤ ∑ n ∈ range M, (C5 * (1 + (n : ℝ)) ^ 6 * (d : ℝ) ^ (2 * n + 1) * Z) * x ^ (C * (1 + n)) := by
        refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ((hcnt n).trans (hN n)) ?_
        positivity
    _ = C5 * Z * ∑ n ∈ range M, (1 + (n : ℝ)) ^ 6 *
          ((d : ℝ) ^ (2 * n + 1) * x ^ (C * (1 + n))) := by
        rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; ring
    _ ≤ C5 * Z * ∑ n ∈ range M, (1 + (n : ℝ)) ^ 6 * (1 / 2 : ℝ) ^ n := by
        gcongr with n
        exact hterm n
    _ ≤ C5 * Z * serT := by gcongr; exact ser_partial_le M
    _ = C5 * serT * Z := by ring

/-- **[N3-SUM]** (`levels.md:253`; `N3SumStmt`, re-frozen 2026-12-25 noon; template input
`LVN5Stmt`). -/
theorem n3_sum_proof {d : ℕ} (hd : 2 ≤ d) (hN5 : LVN5Stmt d) : N3SumStmt d := by
  intro K Cadm CB g Cm Cp mult hCm hCp hmult0
  obtain ⟨C5, hC5, H5⟩ := hN5
  have hT := serT_nonneg
  refine ⟨mult * (2 * (C5 * serT)), by positivity, ?_⟩
  intro V _ _ G _ hdeg v N hbb ι _ _ F m o m₁ o₁ η C₃ Zw hη hC₃ hZw hrow hmult hW
  set I := univ.filter (fun i => m i = m₁ ∧ o i = o₁) with hI
  set Z := zN5 G d (bbList v N) with hZdef
  set E : ℝ := Real.exp (η * m₁) with hEdef
  set x : ℝ := (d : ℝ)⁻¹ with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hZ : 0 ≤ Z := by
    have h1 : (1 : ℝ) ≤ SCPathCount.pcN1a d V G (bbList v N) :=
      SCCutsPre.N.p5_aux.pcN1a_ge_one G d (bbList v N)
    have h2 : 0 ≤ ∑ x ∈ (bbList v N).toFinset, SCCutsPre.V0c G d x :=
      sum_nonneg fun x _ => (SCCutsPre.V0c_pos hd V G hdeg x).le
    rw [hZdef]; unfold zN5; linarith
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hrowle : ∀ i, vAct G v N Cm Cp F i ≤
      2 * F.W i + capWt x (SC.Phi.Geo3.capHi G v Cm (F.pos i)) +
        capWt x (SC.Phi.Geo3.capFi G v Cp N (F.pos i)) := fun i =>
    vAct_le G hd v N Cm Cp F i
      (lt_of_lt_of_le (SCCutsPre.V0c_pos hd V G hdeg (F.x i)) (hrow i).wlo)
  have hpos : ∀ i, F.pos i ≤ N := fun i => (hrow i).pos_le
  have hH : ∑ i ∈ I, capWt x (SC.Phi.Geo3.capHi G v Cm (F.pos i)) ≤ mult * (C5 * serT * Z) := by
    refine (n3_window_pivot_le F I N mult hpos hmult
      (fun p => capWt x (SC.Phi.Geo3.capHi G v Cm p)) (fun p => capWt_nonneg hx0 _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hmult0
    refine capSum_le (range (N + 1)) (fun p => SC.Phi.Geo3.aMinus G v p) hd hCm hC5 hZ ?_
    intro h
    have := (H5 V G hdeg v N hbb h).1
    unfold capCntM at this
    convert this using 4
  have hF : ∑ i ∈ I, capWt x (SC.Phi.Geo3.capFi G v Cp N (F.pos i)) ≤
      mult * (C5 * serT * Z) := by
    refine (n3_window_pivot_le F I N mult hpos hmult
      (fun p => capWt x (SC.Phi.Geo3.capFi G v Cp N p)) (fun p => capWt_nonneg hx0 _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hmult0
    refine capSum_le (range (N + 1)) (fun p => SC.Phi.Geo3.aPlus G v N p) hd hCp hC5 hZ ?_
    intro h
    have := (H5 V G hdeg v N hbb h).2
    unfold capCntP at this
    convert this using 4
  have hsum : ∑ i ∈ I, vAct G v N Cm Cp F i ≤
      2 * ∑ i ∈ I, F.W i + ∑ i ∈ I, capWt x (SC.Phi.Geo3.capHi G v Cm (F.pos i)) +
        ∑ i ∈ I, capWt x (SC.Phi.Geo3.capFi G v Cp N (F.pos i)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => hrowle i
  -- final arithmetic
  set A := mult * (C5 * serT) with hA
  have hA0 : 0 ≤ A := by positivity
  have hWs : ∑ i ∈ I, F.W i ≤ C₃ * E * Zw := hW
  have k1 : 2 * (C₃ * E * Zw) ≤ 2 * C₃ * E * (Zw + Z) := by
    have : 0 ≤ C₃ * E := by positivity
    nlinarith
  have k2 : 2 * A * Z ≤ 2 * A * E * (Zw + Z) := by
    have h1 : Z ≤ E * (Zw + Z) := by nlinarith
    have : 0 ≤ 2 * A := by positivity
    calc 2 * A * Z ≤ 2 * A * (E * (Zw + Z)) := mul_le_mul_of_nonneg_left h1 this
      _ = 2 * A * E * (Zw + Z) := by ring
  have hHA : mult * (C5 * serT * Z) = A * Z := by rw [hA]; ring
  calc ∑ i ∈ I, vAct G v N Cm Cp F i
      ≤ 2 * (C₃ * E * Zw) + A * Z + A * Z := by
        rw [hHA] at hH hF; linarith
    _ ≤ (2 * C₃ + mult * (2 * (C5 * serT))) * E * (Zw + Z) := by
        have : mult * (2 * (C5 * serT)) = 2 * A := by rw [hA]; ring
        rw [this]; nlinarith

end CritFPTAS.SCLevels.N
