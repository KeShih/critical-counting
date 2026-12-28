import CritFPTAS.RD4LDefs

/-!
# Proof of node `z12_hcount` (`RD4LN_z12_hcount`, sorry-free)

Source: `shortening.md:148`; `SCPhi2Vals.lean:369`.
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi

/-- F2 (`shortening.md:148`; `SCPhi2Vals.lean:369`): `HCount2` from `ReadCodeOK` and `GraphBallCardIface`. -/
theorem z12_hcount_proof (d A R0 ρ0 : ℕ) (hball : GraphBallCardIface d) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u, G.degree u ≤ d + 2)
    (X : Hid3.HidIdx3 V d) (K : PhiConst2) (hX : ReadCodeOK X G A R0 ρ0)
    (hC : Ccode d A R0 ρ0 ≤ K.CZ12) : Vals2.HCount2 K X.toV2 := by
  intro j l
  rcases hX with ⟨hℓ1, hdist, _, hA⟩
  set S : Finset (Hid2.ArdT X.toV2) :=
    univ.filter fun a => j ∈ Hid2.JA X.toV2 a ∧ Hid2.ℓA X.toV2 a = l
  by_cases hl : l = 0
  · have hSempty : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro a ha
      have hℓa : X.ℓZ a.1 = 0 := hl ▸ (mem_filter.1 ha).2.2
      have hge : 1 ≤ X.ℓZ a.1 := hℓ1 a.1 a.2
      omega
    rw [hSempty]
    simp [Real.exp_nonneg]
  · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl
    set T : Finset ℕ := X.Ard.filter fun a => j ∈ X.JZ a ∧ X.ℓZ a = l
    have hST : S.card ≤ T.card := by
      rw [← card_image_of_injective S Subtype.val_injective]
      refine card_le_card fun a ha => ?_
      rcases mem_image.1 ha with ⟨b, hb, rfl⟩
      have hb' := (mem_filter.1 hb).2
      exact mem_filter.2 ⟨b.2, hb'.1, hb'.2⟩
    let B : Finset V := univ.filter (fun u : V => G.edist (X.emIss j) u ≤ (R0 * l : ℕ))
    have hmaps : (T : Set ℕ).MapsTo X.rdIss B := by
      intro a ha
      rcases mem_filter.1 ha with ⟨haArd, hj, hℓa⟩
      have hd : G.edist (X.rdIss a) (X.emIss j) ≤ (R0 * l : ℕ) := by
        simpa [hℓa] using hdist a haArd j hj
      exact mem_filter.2 ⟨mem_univ _, by rwa [G.edist_comm]⟩
    have hcard_nat : T.card ≤ B.card * A ^ l := by
      rw [card_eq_sum_card_fiberwise hmaps]
      calc
        ∑ z ∈ B, (T.filter fun a => X.rdIss a = z).card
            ≤ ∑ z ∈ B, (X.Ard.filter fun a => X.rdIss a = z ∧ X.ℓZ a = l).card := by
              refine sum_le_sum fun z _ => card_le_card fun a ha => ?_
              rcases mem_filter.1 ha with ⟨haT, hrz⟩
              rcases mem_filter.1 haT with ⟨haArd, _, hℓa⟩
              exact mem_filter.2 ⟨haArd, hrz, hℓa⟩
        _ ≤ ∑ _z ∈ B, A ^ l := sum_le_sum fun z _ => hA z l
        _ = B.card * A ^ l := by simp
    have hball_j : (B.card : ℝ) ≤ (((d + 1) + 1 : ℕ) : ℝ) ^ (R0 * l + 1) :=
      hball V G hdeg (X.emIss j) (R0 * l)
    have hcard_real : (S.card : ℝ) ≤ ((A : ℝ) + 1) ^ l * ((d : ℝ) + 2) ^ (R0 * l + 1) := by
      have h1 : (S.card : ℝ) ≤ (B.card : ℝ) * (A : ℝ) ^ l := by
        exact_mod_cast hST.trans hcard_nat
      have h2 :
          (B.card : ℝ) * (A : ℝ) ^ l ≤ (((d + 1) + 1 : ℕ) : ℝ) ^ (R0 * l + 1) * (A : ℝ) ^ l :=
        mul_le_mul_of_nonneg_right hball_j (by positivity)
      have h3 : (((d + 1) + 1 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
      have h4 : (A : ℝ) ^ l ≤ ((A : ℝ) + 1) ^ l :=
        pow_le_pow_left₀ (Nat.cast_nonneg A) (by linarith) l
      calc
        (S.card : ℝ) ≤ (((d + 1) + 1 : ℕ) : ℝ) ^ (R0 * l + 1) * (A : ℝ) ^ l := h1.trans h2
        _ = (A : ℝ) ^ l * ((d : ℝ) + 2) ^ (R0 * l + 1) := by rw [h3, mul_comm]
        _ ≤ ((A : ℝ) + 1) ^ l * ((d : ℝ) + 2) ^ (R0 * l + 1) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
    have hlogρ : 0 ≤ Real.log ((ρ0 : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ0])
    have hlogd : 0 ≤ Real.log ((d : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    have hexp_eq :
        ((A : ℝ) + 1) ^ l * ((d : ℝ) + 2) ^ (R0 * l + 1) =
          Real.exp ((l : ℝ) * Real.log ((A : ℝ) + 1) +
            ((R0 * l + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by positivity), Real.exp_log (by positivity)]
    have hexp_le :
        (l : ℝ) * Real.log ((A : ℝ) + 1) + ((R0 * l + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) ≤
          K.CZ12 * (l : ℝ) := by
      have hstep :
          (l : ℝ) * Real.log ((A : ℝ) + 1) + ((R0 * l + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) ≤
            Ccode d A R0 ρ0 * (l : ℝ) := by
        unfold Ccode
        have h1 : 0 ≤ Real.log ((ρ0 : ℝ) + 1) * (l : ℝ) := mul_nonneg hlogρ (by linarith)
        have h2 : ((R0 * l + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) ≤
            ((R0 : ℝ) + 1) * Real.log ((d : ℝ) + 2) * (l : ℝ) := by
          push_cast
          nlinarith
        linarith
      exact hstep.trans (mul_le_mul_of_nonneg_right hC (by linarith))
    exact hcard_real.trans (by rw [hexp_eq]; exact Real.exp_le_exp.2 hexp_le)

end CritFPTAS.RD4L
