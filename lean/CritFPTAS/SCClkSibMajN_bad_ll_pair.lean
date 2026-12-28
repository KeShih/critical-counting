import CritFPTAS.SCClkSibMajN_bad_ll_main

/-!
# BAD-L helper (private split of `bad_ll`): the pair bound, assembled

`badll_pair`: on one exterior `T` (roots `rootsOf G T`) and one grid `j`, with the inputs ARM-BAD (at
the two sources), ARM-MAX (both forms) and a bound `Y` of the integrated squared large-row arm:
`0 ≤ L⁺ − L^{+,gg} ≤ q + κ(Φ_T(i) + Φ_T(i')) + (C_R²/2)(Y/θ)` with the bounded remainder `q`.
(pathpairs.tex, proof of Lemma `pairmajor`, "A failed test" and the last paragraph.)
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-- The test-failure coefficient `κ` of the pair bound. -/
def badllKappa (d : ℕ) (Cb cb Cm cm c CJ J θ : ℝ) (D₁ p Q₁ Q₂ L : ℕ) : ℝ :=
  (rdCR d ^ 2 * (badllPre d Cb (D₁ + p) * badllPre d Cm 0 *
      (4 * (Real.sqrt CJ * (((2 * p + 8).factorial : ℝ) * (2 / min cb (c / 2)) ^ (2 * p + 8) +
        2 ^ J) * 4 ^ p))) +
    rdCR d ^ 2 * (badllPre d Cb (D₁ + p) * badllPre d Cm 0 *
      (4 * (((2 * p + 8).factorial : ℝ) * (2 / min cb cm) ^ (2 * p + 8) * 4 ^ p))) +
    θ * (rdCR d ^ 2 * (badllPre d Cm 0 * Real.sqrt CJ * badllPre d Cb (D₁ + p) * (4 ^ p * 2)))) *
      ((1 : ℝ) / 2) ^ Q₁ +
  rdCR d ^ 2 * (badllPre d Cb (D₁ + p + 1) * (2 / (L : ℝ) * badllPre d Cm 1)) *
    (2 * badllK0 Q₁ Q₁ p + badllK0 Q₁ Q₂ p)

/-- The bound of the bounded remainder. -/
def badllKb (d : ℕ) (Cb Cm : ℝ) (D₁ p Q₁ Q₂ : ℕ) : ℝ :=
  rdCR d ^ 2 * (badllPre d Cb (D₁ + p) * (4 * (((d : ℝ) + 1) / d)) * badllPre d Cm 0) *
    (2 * badllK0 Q₁ Q₁ p + badllK0 Q₁ Q₂ p)

section pair

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d : ℕ} {A M' : ℝ} {j C₁ D D' : ℕ}

theorem badll_crude_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {N₃ : ℕ} (hN : 1 ≤ N₃)
    (x : V) (S : ℕ) (hS : 2 ≤ S) :
    armCost G T d C₁ D D' x S ≤ (S : ℝ) ^ N₃ * (4 * (((d : ℝ) + 1) / d)) := by
  have h := badll_armCost_crude hd G hdeg T C₁ D D' x S
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hd' : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  have h1 : (S : ℝ) ≤ (S : ℝ) ^ N₃ := by
    calc (S : ℝ) = (S : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (S : ℝ) ^ N₃ := pow_le_pow_right₀ (by linarith) hN
  calc armCost G T d C₁ D D' x S ≤ 2 * ((S : ℝ) + 1) * (((d : ℝ) + 1) / d) := h
    _ ≤ 4 * (S : ℝ) * (((d : ℝ) + 1) / d) := mul_le_mul_of_nonneg_right (by linarith) hd'
    _ ≤ 4 * (S : ℝ) ^ N₃ * (((d : ℝ) + 1) / d) :=
        mul_le_mul_of_nonneg_right (by linarith) hd'
    _ = _ := by ring

open Classical in
/-- **The pair bound on one instance.** -/
theorem badll_pair (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    (hα4 : α ≤ 1 / 4) {i i' : V}
    {Cb cb Cm cm c CJ J θ Y : ℝ} {D₁ D₂ N₃ : ℕ} (hCb : 0 ≤ Cb) (hcb : 0 < cb) (hCm : 0 ≤ Cm)
    (hcm : 0 < cm) (hc : 0 < c) (hCJ : 0 ≤ CJ) (hN₃ : 3 ≤ N₃) (hθ : 0 < θ)
    (hαD : α * (((D₁ + (D₂ + N₃) + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2)
    (hJ1 : (((D₂ + N₃) + 3 : ℕ) : ℝ) ≤ α * J / 2) (hJ2 : (((D₂ + N₃ : ℕ)) : ℝ) + 2 ≤ J)
    (hBi : ∀ x ∈ ({i, i'} : Finset V), ∀ k : ℕ, k ≤ j + 1 → ∀ σ : List (ℕ × ℕ), ShapeOK k σ →
      ∀ (s : ℕ) (keep : ℕ → V → Prop),
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
            armBadOne G T b δ d j C₁ D D' (keep m) σ m r x z ≤
        armFac Cb D₁ σ * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
          ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' x (armSz σ s))
    (hMg : ∀ x : V, ∀ k : ℕ, k ≤ j + 1 → ∀ (σ : List (ℕ × ℕ)) (s : ℕ) (r : List (Finset V)),
      r ∈ (rdM G T b δ j).recs k → ∀ (keep : ℕ → V → Prop) (z : V),
        ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
            rdChainK G d (rdnLCh G T b δ j r σ) x w *
              (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
          Cm ^ (σ.length + 1) * Real.exp (-(cm * SCClock.gridT (epsJ δ (j + 1)) k * s)) * s)
    (hMs : ∀ x : V, ∀ k : ℕ, k ≤ j + 1 → ∀ (σ : List (ℕ × ℕ)) (s : ℕ) (r : List (Finset V)),
      r ∈ (rdM G T b δ j).recs k → ∀ (keep : ℕ → V → Prop) (z : V),
        (∀ m w, keep m w → 1 ≤ m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w) →
        ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
            rdChainK G d (rdnLCh G T b δ j r σ) x w *
              (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
          Cm ^ (σ.length + 1) * Real.sqrt CJ *
            Real.exp (-(c / 2 * SCClock.gridT (epsJ δ (j + 1)) k * s)) * (s : ℝ) ^ (-J))
    (hk0 : ∀ q, ¬ badllChi α δ j (Fintype.card V) 0 q)
    {Q₁ Q₂ L : ℕ} (hQ : 2 * ((Q₁ : ℝ) + 1) ≤ α * ((Q₂ : ℝ) + 1)) (hL : 1 ≤ L)
    (hY : badllI2 G T b α δ d j
      (badllU G T b α δ d j (fun m w => IsLargeRow G d A M' (Nat.log 2 m) w) i') ≤ Y) :
    0 ≤ sibMajL G T b α δ d A M' j i i' - sibMajLgg G T b α δ d A M' j C₁ D D' i i' ∧
    ∃ q, 0 ≤ q ∧ q ≤ badllKb d Cb Cm D₁ (D₂ + N₃) Q₁ Q₂ ∧
      (q ≠ 0 → ∃ w : (restr G T).Walk i i', w.length ≤ 2 * L + 2 ^ (Q₁ + 1) + 2 ^ (Q₂ + 1)) ∧
      sibMajL G T b α δ d A M' j i i' - sibMajLgg G T b α δ d A M' j C₁ D D' i i' ≤
        q + badllKappa d Cb cb Cm cm c CJ J θ D₁ (D₂ + N₃) Q₁ Q₂ L *
          (badllPhi G T d C₁ D D' N₃ i + badllPhi G T d C₁ D D' N₃ i') +
        rdCR d ^ 2 / 2 * (Y / θ) := by
  have hd1 : 1 ≤ d := by omega
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hδ0' : 0 ≤ δ := hδ0.le
  have hJ0 : 0 ≤ J := by have : (0 : ℝ) ≤ ((D₂ + N₃ : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  have hxn3 : (((D₂ + N₃) + 3 : ℕ) : ℝ) ≤ ((2 * (D₂ + N₃) + 8 : ℕ) : ℝ) / 2 := by
    push_cast; linarith
  have hxn4 : (((D₂ + N₃) + 4 : ℕ) : ℝ) ≤ ((2 * (D₂ + N₃) + 8 : ℕ) : ℝ) / 2 := by
    push_cast; linarith
  have hQ12 : Q₁ ≤ Q₂ := by
    have : ((Q₁ : ℝ) + 1) ≤ (Q₂ : ℝ) + 1 := by nlinarith
    exact_mod_cast (by linarith : (Q₁ : ℝ) ≤ Q₂)
  have hΨc : (0 : ℝ) ≤ 4 * (((d : ℝ) + 1) / d) := by positivity
  have hΦi := badll_Phi_nonneg hd1 G hdeg T C₁ D D' N₃ i
  have hΦi' := badll_Phi_nonneg hd1 G hdeg T C₁ D D' N₃ i'
  have hcostΦ : ∀ x : V, ∀ S : ℕ, 2 ≤ S →
      armCost G T d C₁ D D' x S ≤ (S : ℝ) ^ N₃ * badllPhi G T d C₁ D D' N₃ x :=
    fun x S hS => badll_cost_le_Phi hd1 G hdeg T C₁ D D' N₃ hN₃ x hS
  have hcostc : ∀ x : V, ∀ S : ℕ, 2 ≤ S →
      armCost G T d C₁ D D' x S ≤ (S : ℝ) ^ N₃ * (4 * (((d : ℝ) + 1) / d)) :=
    fun x S hS => badll_crude_le hd1 hdeg (by omega) x S hS
  have hBi1 := hBi i (by simp)
  have hBi2 := hBi i' (by simp)
  -- the arms
  set B1 := badllB G T b δ d j C₁ D D' (badllK1 G α δ d A M' j) i with hB1
  set B2 := badllB G T b δ d j C₁ D D' (badllK2 α δ j) i' with hB2
  set U1 := badllU G T b α δ d j (fun m w => ¬ IsLargeRow G d A M' (Nat.log 2 m) w) i with hU1
  set U2S := badllU G T b α δ d j (fun m w => ¬ IsLargeRow G d A M' (Nat.log 2 m) w) i' with hU2S
  set U2L := badllU G T b α δ d j (fun m w => IsLargeRow G d A M' (Nat.log 2 m) w) i' with hU2L
  set B1le : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ :=
    fun k r σ m z => if Nat.log 2 m ≤ Q₁ then B1 k r σ m z else 0 with hB1le
  set B1gt : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ :=
    fun k r σ m z => if Q₁ < Nat.log 2 m then B1 k r σ m z else 0 with hB1gt
  have nB1 : ∀ k r σ m z, 0 ≤ B1 k r σ m z := badllB_nonneg hb hδ0' _ i
  have nB2 : ∀ k r σ m z, 0 ≤ B2 k r σ m z := badllB_nonneg hb hδ0' _ i'
  have nU1 : ∀ k r σ m z, 0 ≤ U1 k r σ m z := badllU_nonneg hb hδ0' _ i
  have nU2S : ∀ k r σ m z, 0 ≤ U2S k r σ m z := badllU_nonneg hb hδ0' _ i'
  have nU2L : ∀ k r σ m z, 0 ≤ U2L k r σ m z := badllU_nonneg hb hδ0' _ i'
  have nB1le : ∀ k r σ m z, 0 ≤ B1le k r σ m z := fun k r σ m z => by
    simp only [hB1le]; split_ifs; exacts [nB1 k r σ m z, le_rfl]
  have nB1gt : ∀ k r σ m z, 0 ≤ B1gt k r σ m z := fun k r σ m z => by
    simp only [hB1gt]; split_ifs; exacts [nB1 k r σ m z, le_rfl]
  have zB1 : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, B1 k r σ m z = 0 := fun k r _ σ m hm z =>
    badllB_zero (fun k m w h => h.1) i k r σ m hm z
  have zB2 : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, B2 k r σ m z = 0 := fun k r _ σ m hm z =>
    badllB_zero (fun k m w h => h) i' k r σ m hm z
  have zU1 : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, U1 k r σ m z = 0 := fun k r hr σ m hm z => badllU_zero _ i k hr σ m hm z
  have zU2S : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, U2S k r σ m z = 0 := fun k r hr σ m hm z => badllU_zero _ i' k hr σ m hm z
  have zU2L : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, U2L k r σ m z = 0 := fun k r hr σ m hm z => badllU_zero _ i' k hr σ m hm z
  have zB1le : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m, ¬ cutL α δ (j + 1) k < m →
      ∀ z, B1le k r σ m z = 0 := fun k r hr σ m hm z => by
    simp only [hB1le]; split_ifs; exacts [zB1 k r hr σ m hm z, rfl]
  have lB1 : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      B1 k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) i z :=
    fun k r _ σ m z => badllB_le_chain hb hδ0' _ i k r σ m z
  have lB2 : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      B2 k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) i' z :=
    fun k r _ σ m z => badllB_le_chain hb hδ0' _ i' k r σ m z
  have lU1 : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      U1 k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) i z :=
    fun k r _ σ m z => badllU_le_chain hb hδ0' _ i k r σ m z
  have lU2S : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      U2S k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) i' z :=
    fun k r _ σ m z => badllU_le_chain hb hδ0' _ i' k r σ m z
  have lU2L : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      U2L k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) i' z :=
    fun k r _ σ m z => badllU_le_chain hb hδ0' _ i' k r σ m z
  have lB1le : ∀ k, ∀ r ∈ (rdM G T b δ j).recs k, ∀ σ m z,
      B1le k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) i z := fun k r hr σ m z => by
    refine le_trans ?_ (lB1 k r hr σ m z)
    simp only [hB1le]; split_ifs; exacts [le_rfl, nB1 k r σ m z]
  -- ARM-BAD in the `HB` form
  have HB1Φ := badll_HB (α := α) hd1 hdeg hCb hΦi (hcostΦ i) hBi1 hb hδ0'
    (badllK1 G α δ d A M' j) B1 (fun _ _ _ _ _ => le_rfl)
  have HB1c := badll_HB (α := α) hd1 hdeg hCb hΨc (hcostc i) hBi1 hb hδ0'
    (badllK1 G α δ d A M' j) B1 (fun _ _ _ _ _ => le_rfl)
  have HB2Φ := badll_HB (α := α) hd1 hdeg hCb hΦi' (hcostΦ i') hBi2 hb hδ0'
    (badllK2 α δ j) B2 (fun _ _ _ _ _ => le_rfl)
  have HB2c := badll_HB (α := α) hd1 hdeg hCb hΨc (hcostc i') hBi2 hb hδ0'
    (badllK2 α δ j) B2 (fun _ _ _ _ _ => le_rfl)
  have hle_le : ∀ k r σ m z, B1le k r σ m z ≤ B1 k r σ m z := fun k r σ m z => by
    simp only [hB1le]; split_ifs; exacts [le_rfl, nB1 k r σ m z]
  have HB1leΦ := badll_HB (α := α) hd1 hdeg hCb hΦi (hcostΦ i) hBi1 hb hδ0'
    (badllK1 G α δ d A M' j) B1le hle_le
  have HB1lec := badll_HB (α := α) hd1 hdeg hCb hΨc (hcostc i) hBi1 hb hδ0'
    (badllK1 G α δ d A M' j) B1le hle_le
  -- ARM-MAX in the `HM` forms
  have HMsU2S := badll_HMs (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (A := A)
    (M' := M') (j := j) i' (hMs i')
  have HMsU1 := badll_HMs (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (A := A)
    (M' := M') (j := j) i (hMs i)
  have HMgU2S := badll_HMg (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
    (fun m w => ¬ IsLargeRow G d A M' (Nat.log 2 m) w) i' (hMg i')
  have HMgU1 := badll_HMg (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
    (fun m w => ¬ IsLargeRow G d A M' (Nat.log 2 m) w) i (hMg i)
  have HMgU2L := badll_HMg (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j)
    (fun m w => IsLargeRow G d A M' (Nat.log 2 m) w) i' (hMg i')
  obtain ⟨hQ0, hQle⟩ := badll_Q_bounds (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d)
    (A := A) (M' := M') (j := j) (C₁ := C₁) (D := D) (D' := D') hb hδ0' i i'
  refine ⟨hQ0, ?_⟩
  -- the decomposition of the failed-test sum
  have hdec : badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z =>
      armBadOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m₁) σ₁ m₁ r i z *
          rdnLU2 G T b α δ d j i' r σ₂ m₂ z +
        rdnLU1 G T b α δ d A M' j i r σ₁ m₁ z *
          armBadOne G T b δ d j C₁ D D' (badllK2 α δ j k m₂) σ₂ m₂ r i' z) =
      badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => B1 k r σ₁ m₁ z * U2S k r σ₂ m₂ z) +
      badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => B1le k r σ₁ m₁ z * U2L k r σ₂ m₂ z) +
      badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => B1gt k r σ₁ m₁ z * U2L k r σ₂ m₂ z) +
      badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => U1 k r σ₁ m₁ z * B2 k r σ₂ m₂ z) := by
    rw [← badllN_add, ← badllN_add, ← badllN_add]
    congr 1
    funext k r σ₁ m₁ σ₂ m₂ z
    rw [badll_U2_split (A := A) (M' := M') i' k r σ₂ m₂ z]
    have e1 : rdnLU1 G T b α δ d A M' j i r σ₁ m₁ z = U1 k r σ₁ m₁ z := rfl
    have e2 : armBadOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m₁) σ₁ m₁ r i z =
      B1 k r σ₁ m₁ z := rfl
    have e3 : armBadOne G T b δ d j C₁ D D' (badllK2 α δ j k m₂) σ₂ m₂ r i' z =
      B2 k r σ₂ m₂ z := rfl
    rw [e1, e2, e3]
    simp only [hB1le, hB1gt]
    by_cases h : Nat.log 2 m₁ ≤ Q₁
    · rw [if_pos h, if_neg (by omega)]; ring
    · rw [if_neg h, if_pos (by omega)]; ring
  -- part 1: arm 1 bad, arm 2 on small rows
  obtain ⟨qa, hqa0, hqaK, hqaW, hPa⟩ := badll_part_ts (n := 2 * (D₂ + N₃) + 8) hd1 hb hδ0 hδ1 hα
    hα4 nB1 nU2S zB1 zU2S lB1 lU2S hk0 hCb hcb hCm hcm (by positivity : (0 : ℝ) < c / 2) hCJ hJ0
    hΦi hΨc hαD hxn3 hJ1 HB1Φ HB1c HMsU2S HMgU2S Q₁ L hL
  -- part 2: arm 2 bad, arm 1 on small rows (the arms swapped)
  obtain ⟨qb, hqb0, hqbK, hqbW, hPb⟩ := badll_part_ts (n := 2 * (D₂ + N₃) + 8) hd1 hb hδ0 hδ1 hα
    hα4 nB2 nU1 zB2 zU1 lB2 lU1 hk0 hCb hcb hCm hcm (by positivity : (0 : ℝ) < c / 2) hCJ hJ0
    hΦi' hΨc hαD hxn3 hJ1 HB2Φ HB2c HMsU1 HMgU1 Q₁ L hL
  -- part 3: arm 1 bad on bounded scales, arm 2 on large rows
  obtain ⟨qc, hqc0, hqcK, hqcW, hPc⟩ := badll_part_bl (n := 2 * (D₂ + N₃) + 8) hd1 hb hδ0 hδ1 hα
    hα4 nB1le nU2L zB1le zU2L lB1le lU2L hk0 (Q₁ := Q₁) (Q₂ := Q₂)
    (fun k r σ m z h => by simp only [hB1le]; rw [if_neg (by omega)]) hQ hCb hcb hCm hcm hΦi hΨc
    hαD hxn4 HB1leΦ HB1lec HMgU2L L hL
  -- part 4: the remaining case
  have hPd := badllN_amgm (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j) hb0
    hδ0' hθ B1gt U2L
  have hIX := badll_IX_le (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (j := j) hb0 hδ0
    hδ1 nB1 hCb hCm hcb (by positivity : (0 : ℝ) < c / 2) hΦi hCJ hJ2
    (Pb := badllPre d Cb (D₁ + (D₂ + N₃))) (Pm := badllPre d Cm 0)
    (fun k hk => by
      have hαD0 : α * (((D₁ + (D₂ + N₃) + 0 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
        have : ((D₁ + (D₂ + N₃) + 0 : ℕ) : ℝ) ≤ ((D₁ + (D₂ + N₃) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        nlinarith
      refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) (badll_pre_le (G := G) (T := T)
        (b := b) (j := j) (d := d) (D := D₁ + (D₂ + N₃)) (E := 0) hCb hα hδ0 hδ1 hαD0 k hk)
      simp)
    (fun k hk => by
      refine le_trans (le_of_eq (sum_congr rfl fun σ _ => ?_)) (badll_pre_le (G := G) (T := T)
        (b := b) (j := j) (d := d) (D := 0) (E := 0) hCm hα hδ0 hδ1 (by push_cast; linarith) k hk)
      simp)
    HB1Φ
    (fun k hk σ hσ q r hr z => le_trans (sum_le_sum fun m _ =>
      badllB1_le_U1 (A := A) (M' := M') hb hδ0' i k hr σ m z) (HMsU1 k hk σ hσ q r hr z)) Q₁
  -- the four parts in the reshaped form
  have eN1 : badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => B1 k r σ₁ m₁ z * U2S k r σ₂ m₂ z) =
      badllRw G T b α δ d j B1 U2S (fun _ _ _ _ _ => 1) := by
    rw [badll_reshape, badllR_eq_Rw]
  have eN2 : badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => B1le k r σ₁ m₁ z * U2L k r σ₂ m₂ z) =
      badllRw G T b α δ d j B1le U2L (fun _ _ _ _ _ => 1) := by
    rw [badll_reshape, badllR_eq_Rw]
  have eN4 : badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => U1 k r σ₁ m₁ z * B2 k r σ₂ m₂ z) =
      badllRw G T b α δ d j B2 U1 (fun _ _ _ _ _ => 1) := by
    rw [badll_reshape, badllR_eq_Rw, badllRw_swap]
  set h := ((1 : ℝ) / 2) ^ Q₁ with hh
  set h₂ := ((1 : ℝ) / 2) ^ Q₂ with hh₂
  have hh0 : 0 ≤ h := by positivity
  have hh₂h : h₂ ≤ h := pow_le_pow_of_le_one (by norm_num) (by norm_num) hQ12
  set Ab := badllPre d Cb (D₁ + (D₂ + N₃))
  set Am := badllPre d Cm 0
  have hAb : 0 ≤ Ab := badllPre_nonneg d hCb _
  have hAm : 0 ≤ Am := badllPre_nonneg d hCm _
  set T₁ := rdCR d ^ 2 * (Ab * Am * (4 * (Real.sqrt CJ *
    (((2 * (D₂ + N₃) + 8).factorial : ℝ) * (2 / min cb (c / 2)) ^ (2 * (D₂ + N₃) + 8) + 2 ^ J) *
      4 ^ (D₂ + N₃))))
  set T₂ := rdCR d ^ 2 * (Ab * Am * (4 * (((2 * (D₂ + N₃) + 8).factorial : ℝ) *
    (2 / min cb cm) ^ (2 * (D₂ + N₃) + 8) * 4 ^ (D₂ + N₃))))
  set T₃ := rdCR d ^ 2 * (Am * Real.sqrt CJ * Ab * (4 ^ (D₂ + N₃) * 2))
  set R := rdCR d ^ 2 * (badllPre d Cb (D₁ + (D₂ + N₃) + 1) * (2 / (L : ℝ) * badllPre d Cm 1))
  set K₁₁ := badllK0 Q₁ Q₁ (D₂ + N₃)
  set K₁₂ := badllK0 Q₁ Q₂ (D₂ + N₃)
  have hmin1 : 0 < min cb (c / 2) := lt_min hcb (by positivity)
  have hmin2 : 0 < min cb cm := lt_min hcb hcm
  have hT₁ : 0 ≤ T₁ := mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hAb hAm)
    (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (by norm_num) hmin1.le) _))
        (Real.rpow_nonneg (by norm_num) _))) (pow_nonneg (by norm_num) _))))
  have hT₂ : 0 ≤ T₂ := mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hAb hAm)
    (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (by norm_num) hmin2.le) _)) (pow_nonneg (by norm_num) _))))
  have hT₃ : 0 ≤ T₃ := mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hAm
    (Real.sqrt_nonneg _)) hAb) (by positivity))
  have hR : 0 ≤ R := mul_nonneg (sq_nonneg _) (mul_nonneg (badllPre_nonneg d hCb _)
    (mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (badllPre_nonneg d hCm _)))
  have hK₁₁ : 0 ≤ K₁₁ := badllK0_nonneg _ _ _
  have hK₁₂ : 0 ≤ K₁₂ := badllK0_nonneg _ _ _
  have hPa' : badllRw G T b α δ d j B1 U2S (fun _ _ _ _ _ => 1) ≤
      qa + (T₁ * h + R * K₁₁) * badllPhi G T d C₁ D D' N₃ i := hPa.trans (le_of_eq (by ring))
  have hPb' : badllRw G T b α δ d j B2 U1 (fun _ _ _ _ _ => 1) ≤
      qb + (T₁ * h + R * K₁₁) * badllPhi G T d C₁ D D' N₃ i' := hPb.trans (le_of_eq (by ring))
  have hPc' : badllRw G T b α δ d j B1le U2L (fun _ _ _ _ _ => 1) ≤
      qc + (T₂ * h₂ + R * K₁₂) * badllPhi G T d C₁ D D' N₃ i := hPc.trans (le_of_eq (by ring))
  have hPd' : badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => B1gt k r σ₁ m₁ z * U2L k r σ₂ m₂ z) ≤
      θ * T₃ * h * badllPhi G T d C₁ D D' N₃ i + rdCR d ^ 2 / 2 * (Y / θ) := by
    refine hPd.trans ?_
    have h1 : θ * badllI2 G T b α δ d j B1gt ≤
        θ * (2 * h * ((Am * Real.sqrt CJ) * (Ab * badllPhi G T d C₁ D D' N₃ i) *
          (4 ^ (D₂ + N₃) * 2))) := mul_le_mul_of_nonneg_left hIX hθ.le
    have h2 : badllI2 G T b α δ d j U2L / θ ≤ Y / θ := div_le_div_of_nonneg_right hY hθ.le
    calc rdCR d ^ 2 / 2 * (θ * badllI2 G T b α δ d j B1gt + badllI2 G T b α δ d j U2L / θ)
        ≤ rdCR d ^ 2 / 2 * (θ * (2 * h * ((Am * Real.sqrt CJ) *
            (Ab * badllPhi G T d C₁ D D' N₃ i) * (4 ^ (D₂ + N₃) * 2))) + Y / θ) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = _ := by ring
  refine ⟨qa + qb + qc, by positivity, ?_, ?_, ?_⟩
  · unfold badllKb
    have e : rdCR d ^ 2 * (Ab * (4 * (((d : ℝ) + 1) / d)) * Am) * (2 * K₁₁ + K₁₂) =
        rdCR d ^ 2 * ((Ab * (4 * (((d : ℝ) + 1) / d))) * Am * K₁₁) +
        rdCR d ^ 2 * ((Ab * (4 * (((d : ℝ) + 1) / d))) * Am * K₁₁) +
        rdCR d ^ 2 * ((Ab * (4 * (((d : ℝ) + 1) / d))) * Am * K₁₂) := by ring
    rw [e]
    linarith
  · intro hq
    by_cases ha : qa = 0
    · by_cases hb' : qb = 0
      · have hc' : qc ≠ 0 := by intro h0; exact hq (by rw [ha, hb', h0]; ring)
        obtain ⟨w, hw⟩ := hqcW hc'
        exact ⟨w, hw⟩
      · obtain ⟨w, hw⟩ := hqbW hb'
        refine ⟨w.reverse, ?_⟩
        rw [SimpleGraph.Walk.length_reverse]
        have : 2 ^ (Q₁ + 1) ≤ 2 ^ (Q₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    · obtain ⟨w, hw⟩ := hqaW ha
      refine ⟨w, ?_⟩
      have : 2 ^ (Q₁ + 1) ≤ 2 ^ (Q₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · have hsum := hQle.trans (le_of_eq hdec)
    rw [eN1, eN2, eN4] at hsum
    have hκ : badllKappa d Cb cb Cm cm c CJ J θ D₁ (D₂ + N₃) Q₁ Q₂ L =
        (T₁ + T₂ + θ * T₃) * h + R * (2 * K₁₁ + K₁₂) := rfl
    rw [hκ]
    clear_value T₁ T₂ T₃ R K₁₁ K₁₂ h h₂ Ab Am
    have c1 : (T₁ * h + R * K₁₁ + (T₂ * h₂ + R * K₁₂) + θ * T₃ * h) ≤
        (T₁ + T₂ + θ * T₃) * h + R * (2 * K₁₁ + K₁₂) := by
      linarith only [mul_le_mul_of_nonneg_left hh₂h hT₂, mul_nonneg hR hK₁₁]
    have c2 : (T₁ * h + R * K₁₁) ≤ (T₁ + T₂ + θ * T₃) * h + R * (2 * K₁₁ + K₁₂) := by
      linarith only [mul_nonneg hT₂ hh0, mul_nonneg (mul_nonneg hθ.le hT₃) hh0,
        mul_nonneg hR hK₁₁, mul_nonneg hR hK₁₂]
    have m1 := mul_le_mul_of_nonneg_right c1 hΦi
    have m2 := mul_le_mul_of_nonneg_right c2 hΦi'
    linarith only [hsum, hPa', hPb', hPc', hPd', m1, m2]

end pair

end SM
end SCClkSib
end CritFPTAS
