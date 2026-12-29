import CritFPTAS.SCClkSibMajN_bad_ll_bdd

/-!
# BAD-L helper (private split of `bad_ll`): the arms of `L⁺` and their inputs

The block functions of the two arms of `L⁺` (bad parts `armBadOne`, kept arms in matrix form), with
the facts the region lemmas need: nonnegativity, vanishing below `cutL`, domination by the chain
kernel, the record bound from ARM-BAD (`HB` form, with `Φ` or the crude cost), and the pointwise
bounds from ARM-MAX (`HM` forms). AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

section inst

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ) (A M' : ℝ) (j C₁ D D' : ℕ)

/-- The bad part of an arm from `x` with keep predicate `kp k m`. -/
def badllB (kp : ℕ → ℕ → V → Prop) (x : V) :
    ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ := fun k r σ m z =>
  armBadOne G T b δ d j C₁ D D' (kp k m) σ m r x z

/-- A kept arm from `x` in matrix form, main start restricted by `P m w` and `cutL < m`. -/
def badllU (P : ℕ → V → Prop) [∀ m w, Decidable (P m w)] (x : V) :
    ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ := fun _ r σ m z =>
  ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) x w *
    (if cutL α δ (j + 1) r.length < m ∧ P m w then
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0)

variable {G T b α δ d A M' j C₁ D D'}

theorem badll_rdnLSel_sorted (F : ℕ → Finset ℕ) :
    ∀ k, ∀ σ ∈ rdnLSel F k, (σ.map Prod.fst).Pairwise (· < ·)
  | 0, σ, h => by simp only [rdnLSel, mem_singleton] at h; subst h; simp
  | k + 1, σ, h => by
    simp only [rdnLSel, mem_union, mem_image, mem_product] at h
    rcases h with h | ⟨⟨σ', l⟩, ⟨hσ', hl⟩, rfl⟩
    · exact badll_rdnLSel_sorted F k σ h
    · rw [List.map_append, List.pairwise_append]
      refine ⟨badll_rdnLSel_sorted F k σ' hσ', by simp, ?_⟩
      intro a ha c hc
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
      rw [hc]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact rdnLSel_fst_lt F k σ' hσ' q hq

theorem badll_shapeOK {k : ℕ} {σ : List (ℕ × ℕ)} (h : σ ∈ rdnLSel (rdnLF δ j α) k) :
    ShapeOK k σ :=
  ⟨rdnLSel_fst_lt _ k σ h, badll_rdnLSel_sorted _ k σ h⟩

theorem badllB_nonneg (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (kp : ℕ → ℕ → V → Prop)
    (x : V) (k : ℕ) (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ) (z : V) :
    0 ≤ badllB G T b δ d j C₁ D D' kp x k r σ m z :=
  badll_armSumK_nonneg hb hδ _ σ r m x z

theorem badllU_nonneg (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (P : ℕ → V → Prop)
    [∀ m w, Decidable (P m w)] (x : V) (k : ℕ) (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ)
    (z : V) : 0 ≤ badllU G T b α δ d j P x k r σ m z := by
  unfold badllU
  refine sum_nonneg fun w _ => mul_nonneg
    (rdn_lls_chain_nonneg _ (fun q hq => rdn_lls_ch_good hb hδ r σ q hq) x w) ?_
  split_ifs
  · exact rdn_lls_rdIntRowT_nonneg (fun v => (hb v).1) _ rfl m w z
  · exact le_rfl

theorem badllB_zero {kp : ℕ → ℕ → V → Prop} (hkp : ∀ k m w, kp k m w → cutL α δ (j + 1) k < m)
    (x : V) (k : ℕ) (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ)
    (hm : ¬ cutL α δ (j + 1) k < m) (z : V) : badllB G T b δ d j C₁ D D' kp x k r σ m z = 0 := by
  classical
  unfold badllB armBadOne armSumK
  rw [List.filter_eq_nil_iff.mpr (fun ps _ => by
    simp only [decide_eq_true_eq]
    exact fun h => hm (hkp k m _ h.1))]
  rfl

theorem badllU_zero (P : ℕ → V → Prop) [∀ m w, Decidable (P m w)] (x : V) (k : ℕ)
    {r : List (Finset V)} (hr : r ∈ (rdM G T b δ j).recs k) (σ : List (ℕ × ℕ)) (m : ℕ)
    (hm : ¬ cutL α δ (j + 1) k < m) (z : V) : badllU G T b α δ d j P x k r σ m z = 0 := by
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  unfold badllU
  refine sum_eq_zero fun w _ => ?_
  rw [if_neg (by rw [hlen]; exact fun h => hm h.1), mul_zero]

theorem badllU_le_chain (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (P : ℕ → V → Prop)
    [∀ m w, Decidable (P m w)] (x : V) (k : ℕ) (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ)
    (z : V) :
    badllU G T b α δ d j P x k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) x z :=
  badll_Uform_le hb hδ σ r m x z _

theorem badllB_le_chain (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (kp : ℕ → ℕ → V → Prop)
    (x : V) (k : ℕ) (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ) (z : V) :
    badllB G T b δ d j C₁ D D' kp x k r σ m z ≤ rdChainK G d (armChain G T b δ j σ r m) x z :=
  badll_armSumK_le hb hδ _ σ r m x z

/-- `F^b ≤ K` for the first arm: `armBadOne ≤ rdnLU1` (on records of length `k`). -/
theorem badllB1_le_U1 (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (x : V) (k : ℕ)
    {r : List (Finset V)} (hr : r ∈ (rdM G T b δ j).recs k) (σ : List (ℕ × ℕ)) (m : ℕ) (z : V) :
    badllB G T b δ d j C₁ D D' (badllK1 G α δ d A M' j) x k r σ m z ≤
      badllU G T b α δ d j (fun m w => ¬ IsLargeRow G d A M' (Nat.log 2 m) w) x k r σ m z := by
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have h := badll_U1_eq (C₁ := C₁) (D := D) (D' := D') (G := G) (T := T) (b := b) (α := α)
    (δ := δ) (d := d) (A := A) (M' := M') (j := j) hlen σ m x z
  have hg := badll_armSumK_nonneg (G := G) (T := T) (j := j) hb hδ
      (fun ps => badllK1 G α δ d A M' j k m (mainStart x ps) ∧
        ArmGood G (armPass G T d x (armSz σ (dyScale m)) D D') (armR C₁ (armSz σ (dyScale m))) x ps)
      σ r m x z
  have e : badllU G T b α δ d j (fun m w => ¬ IsLargeRow G d A M' (Nat.log 2 m) w) x k r σ m z =
      rdnLU1 G T b α δ d A M' j x r σ m z := rfl
  rw [e, h]
  have hg' : 0 ≤ armGoodOne G T b δ d j C₁ D D' (badllK1 G α δ d A M' j k m) σ m r x z := hg
  unfold badllB
  linarith

/-- `rdnLU2` splits into the small-row and the large-row parts. -/
theorem badll_U2_split (x : V) (k : ℕ) (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ) (z : V) :
    rdnLU2 G T b α δ d j x r σ m z =
      badllU G T b α δ d j (fun m w => ¬ IsLargeRow G d A M' (Nat.log 2 m) w) x k r σ m z +
        badllU G T b α δ d j (fun m w => IsLargeRow G d A M' (Nat.log 2 m) w) x k r σ m z := by
  unfold rdnLU2 badllU
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_add]
  congr 1
  by_cases h1 : cutL α δ (j + 1) r.length < m <;>
    by_cases h2 : IsLargeRow G d A M' (Nat.log 2 m) w <;> simp [h1, h2]

/-- **The record bound of a bad block** from ARM-BAD, in the `HB` form of the region lemmas:
`≤ C_b^{k+1} Π^{D₁+p} (2s+2)^p e^{-c_b t s} Ψ`, `p = D₂ + N₃`, for any cost majorant
`armCost(x,S) ≤ S^{N₃} Ψ`. -/
theorem badll_HB (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Cb cb Ψ : ℝ} {D₁ D₂ N₃ : ℕ} (hCb : 0 ≤ Cb) (hΨ0 : 0 ≤ Ψ) {x : V}
    (hΨ : ∀ S : ℕ, 2 ≤ S → armCost G T d C₁ D D' x S ≤ (S : ℝ) ^ N₃ * Ψ)
    (hBj : ∀ k : ℕ, k ≤ j + 1 → ∀ σ : List (ℕ × ℕ), ShapeOK k σ → ∀ (s : ℕ) (keep : ℕ → V → Prop),
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s),
            armBadOne G T b δ d j C₁ D D' (keep m) σ m r x z ≤
        armFac Cb D₁ σ * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k * s)) *
          ((armSz σ s : ℕ) : ℝ) ^ D₂ * armCost G T d C₁ D D' x (armSz σ s))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ)
    (kp : ℕ → ℕ → V → Prop) (f : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ)
    (hf : ∀ k r σ m z, f k r σ m z ≤ badllB G T b δ d j C₁ D D' kp x k r σ m z) :
    ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f k r σ m z ≤
      Cb ^ (σ.length + 1) * badllPi σ ^ (D₁ + (D₂ + N₃)) *
        ((2 * (2 : ℝ) ^ q + 2) ^ (D₂ + N₃) * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k *
          (2 : ℝ) ^ q))) * Ψ := by
  intro k hk σ hσ q
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ j
  have h1 := hBj k (by have := mem_range.mp hk; omega) σ (badll_shapeOK hσ) (2 ^ q) (kp k)
  have hle : ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
      ∑ z, ∑ m ∈ badllBlk (Fintype.card V) q, f k r σ m z ≤
      ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ∑ z, ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = 2 ^ q),
          armBadOne G T b δ d j C₁ D D' (kp k m) σ m r x z :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
      sum_le_sum fun m _ => hf k r σ m z) (SCClock.ClockData.recordProb_nonneg hM r)
  refine (hle.trans h1).trans ?_
  set S := armSz σ (2 ^ q)
  have hS2 : 2 ≤ S := badll_armSz_two_le σ _
  have hSle : (S : ℝ) ≤ (2 * (2 : ℝ) ^ q + 2) * badllPi σ := by
    have := badll_armSz_le σ (2 ^ q); push_cast at this; exact this
  have hcost := hΨ S hS2
  have hfac := badll_armFac_le hCb D₁ σ
  have hexp0 : 0 ≤ Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k * ((2 ^ q : ℕ) : ℝ))) :=
    (Real.exp_pos _).le
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hpow : (S : ℝ) ^ D₂ * ((S : ℝ) ^ N₃ * Ψ) ≤
      ((2 * (2 : ℝ) ^ q + 2) * badllPi σ) ^ (D₂ + N₃) * Ψ := by
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 hSle _) hΨ0
  have hcast : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q := by push_cast; rfl
  rw [hcast] at hexp0 ⊢
  calc armFac Cb D₁ σ * Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k * (2 : ℝ) ^ q)) *
        (S : ℝ) ^ D₂ * armCost G T d C₁ D D' x S
      ≤ (Cb ^ (σ.length + 1) * badllPi σ ^ D₁) *
          Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k * (2 : ℝ) ^ q)) *
          ((S : ℝ) ^ D₂ * ((S : ℝ) ^ N₃ * Ψ)) := by
        rw [mul_assoc _ ((S : ℝ) ^ D₂)]
        refine mul_le_mul (mul_le_mul_of_nonneg_right hfac hexp0)
          (mul_le_mul_of_nonneg_left hcost (pow_nonneg hS0 _))
          (mul_nonneg (pow_nonneg hS0 _) (badll_armCost_nonneg hd G hdeg T C₁ D D' x S))
          (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (badllPi_nonneg σ) _)) hexp0)
    _ ≤ (Cb ^ (σ.length + 1) * badllPi σ ^ D₁) *
          Real.exp (-(cb * SCClock.gridT (epsJ δ (j + 1)) k * (2 : ℝ) ^ q)) *
          (((2 * (2 : ℝ) ^ q + 2) * badllPi σ) ^ (D₂ + N₃) * Ψ) :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (badllPi_nonneg σ) _)) hexp0)
    _ = _ := by rw [mul_pow, pow_add]; ring

open Classical in
/-- **The pointwise bound of a kept block** from ARM-MAX (general form). -/
theorem badll_HMg {Cm cm : ℝ} (P : ℕ → V → Prop) [∀ m w, Decidable (P m w)] (x : V)
    (hMg : ∀ k : ℕ, k ≤ j + 1 → ∀ (σ : List (ℕ × ℕ)) (s : ℕ) (r : List (Finset V)),
      r ∈ (rdM G T b δ j).recs k → ∀ (keep : ℕ → V → Prop) (z : V),
        ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
            rdChainK G d (rdnLCh G T b δ j r σ) x w *
              (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
          Cm ^ (σ.length + 1) * Real.exp (-(cm * SCClock.gridT (epsJ δ (j + 1)) k * s)) * s) :
    ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q, badllU G T b α δ d j P x k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.exp (-(cm * SCClock.gridT (epsJ δ (j + 1)) k *
            (2 : ℝ) ^ q)) * (2 : ℝ) ^ q) := by
  intro k hk σ _ q r hr z
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have h := hMg k (by have := mem_range.mp hk; omega) σ (2 ^ q) r hr
    (fun m w => cutL α δ (j + 1) k < m ∧ P m w) z
  have hcast : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q := by push_cast; rfl
  rw [hcast] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  unfold badllBlk badllU
  refine sum_congr rfl fun m _ => sum_congr rfl fun w _ => ?_
  rw [hlen]
  congr 1
  split_ifs <;> rfl

open Classical in
/-- **The pointwise bound of a kept block on small rows** from ARM-MAX (small-row form). -/
theorem badll_HMs {Cm CJ c' J : ℝ} (x : V)
    (hMs : ∀ k : ℕ, k ≤ j + 1 → ∀ (σ : List (ℕ × ℕ)) (s : ℕ) (r : List (Finset V)),
      r ∈ (rdM G T b δ j).recs k → ∀ (keep : ℕ → V → Prop) (z : V),
        (∀ m w, keep m w → 1 ≤ m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w) →
        ∑ m ∈ (range (Fintype.card V + 1)).filter (fun m => dyScale m = s), ∑ w,
            rdChainK G d (rdnLCh G T b δ j r σ) x w *
              (if keep m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) ≤
          Cm ^ (σ.length + 1) * Real.sqrt CJ *
            Real.exp (-(c' / 2 * SCClock.gridT (epsJ δ (j + 1)) k * s)) * (s : ℝ) ^ (-J)) :
    ∀ k ∈ range (j + 1), ∀ σ ∈ rdnLSel (rdnLF δ j α) k, ∀ q : ℕ,
      ∀ r ∈ (rdM G T b δ j).recs k, ∀ z,
        ∑ m ∈ badllBlk (Fintype.card V) q,
            badllU G T b α δ d j (fun m w => ¬ IsLargeRow G d A M' (Nat.log 2 m) w) x k r σ m z ≤
          Cm ^ (σ.length + 1) * (Real.sqrt CJ * Real.exp (-(c' / 2 *
            SCClock.gridT (epsJ δ (j + 1)) k * (2 : ℝ) ^ q)) * ((2 : ℝ) ^ q) ^ (-J)) := by
  intro k hk σ _ q r hr z
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have h := hMs k (by have := mem_range.mp hk; omega) σ (2 ^ q) r hr
    (fun m w => cutL α δ (j + 1) k < m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w) z
    (fun m w h => ⟨by have := h.1; omega, h.2⟩)
  have hcast : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q := by push_cast; rfl
  rw [hcast] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  unfold badllBlk badllU
  refine sum_congr rfl fun m _ => sum_congr rfl fun w _ => ?_
  rw [hlen]
  congr 1
  split_ifs <;> rfl

end inst

end SM
end SCClkSib
end CritFPTAS
