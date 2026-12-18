import CriticalCounting.Walks.Prop31.Glue.ChordAO
import CriticalCounting.Walks.Prop31.Sec8.HoloChord

/-!
# Sec8/HoloGlue: L8's `hAO` (chord rows) from the formalized analytic data

Lane L8 (analytic inputs of §8). Paper (§8, tex 627–629):

> The signed difference `Z = (-1)^{depth}(Ỹ' − Ỹ)u` satisfies the backward recursion with lifted
> coefficients `\widetilde{f b_i}`. Conditions (eq:row)–(eq:car) hold with `B² = B_0² + J`, by the
> analytic observation with offsets `y_i − y_*, y'_i − y_*, J`.

L12's `Glue.pertHyp_chordR` turns analytic data of a chord row into L8's hypothesis
`PertHyp w C_p γ (chordR …)`. Here all of its analytic inputs are supplied by `HoloChord`:

* `inpCh` (input map: `l < d ↦ y_{pl}`, `d ≤ l < 2d ↦ y'_{p(l−d)}`, `l = 2d ↦ J_p`), offsets
  `off = id`, constants `c = aCh d = (y_*, …, y_*, 0)`;
* `Mch d hd` (the bound of `chord_AOIn`), `cBch d = 1/√d`, and
  `B² = B_0² + J ≥ |X|²/d` (`sq_offset_le`: each `(x_l − aCh_l)² ≤ d (B_0² + J)`).

**`pertHyp_chordR_holo`**: for every comparison data `P` with angles in `[0,2]` and `J ∈ {0,1}`,
every row `p`, a similarity sign `s` of `Λ` (`IsSimLift`) and input closeness
`OpLe w (Λ.err s (chordIn P p x)) γ` with `γ ≤ rCh d / 4`:
`PertHyp w (Cch d hd) γ (chordR … P p)` with the fixed constant
`Cch d hd = aoConst (2d+1) (K0 …) (K1 …) 1 (Mch d hd) (rCh d) 0 (1/√d)`.

## Deviations

None (the analytic data are those of `chord_AOIn`; `l = 0`).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC
open CriticalCounting.AngularLoss.Chord CriticalCounting.Walks.Prop31.Glue Transport

variable {d : ℕ}

/-- The chord input map `Fin (2d+1) → Option (Fin d × Bool)` (L12's `chordIn` convention). -/
def inpCh (d : ℕ) (l : Fin (2 * d + 1)) : Option (Fin d × Bool) :=
  if h : (l : ℕ) < d then some (⟨l, h⟩, false)
  else if h' : (l : ℕ) < 2 * d then some (⟨l - d, by omega⟩, true) else none

lemma inpCh_iy (k : Fin d) : inpCh d (iy k) = some (k, false) := by
  simp [inpCh, iy, k.2]

lemma inpCh_iy' (k : Fin d) : inpCh d (iy' k) = some (k, true) := by
  have h1 : ¬ ((iy' k : Fin (2 * d + 1)) : ℕ) < d := by simp only [iy']; omega
  have h2 : ((iy' k : Fin (2 * d + 1)) : ℕ) < 2 * d := iy'_lt k
  rw [inpCh, dif_neg h1, dif_pos h2]
  congr 2
  ext; simp [iy']

lemma inpCh_iJ : inpCh d (iJ d) = none := by
  have h1 : ¬ ((iJ d : Fin (2 * d + 1)) : ℕ) < d := by simp only [iJ]; omega
  rw [inpCh, dif_neg h1, dif_neg iJ_not_lt]

/-- The bound of the chord rows on their tube. -/
def Mch (d : ℕ) (hd : 2 ≤ d) : ℝ := Classical.choose (chord_AOIn hd)

lemma Mch_spec (hd : 2 ≤ d) :
    AOIn (loCh d) (hiCh d) (rCh d) (chordTD hd) (UCh d) (fun i => kch d i) (Mch d hd)
      (fun _ => 1) 0 0 :=
  Classical.choose_spec (chord_AOIn hd)

/-- `c_B = 1/√d`. -/
def cBch (d : ℕ) : ℝ := (√(d : ℝ))⁻¹

/-- The fixed constant of (eq:pert) for the chord rows. -/
def Cch (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  aoConst (2 * d + 1) (FC.K0 (loCh d) (hiCh d) (rCh d / 2)) (FC.K1 (loCh d) (hiCh d) (rCh d / 2)) 1
    (Mch d hd) (rCh d) 0 (cBch d)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma chordIn_inpCh_iy (P : CmpData d ι) (p : Word d) (k : Fin d) :
    chordIn P p (inpCh d (iy k)) = P.Y1 (p ++ [k]) := by rw [inpCh_iy]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma chordIn_inpCh_iy' (P : CmpData d ι) (p : Word d) (k : Fin d) :
    chordIn P p (inpCh d (iy' k)) = P.Y2 (p ++ [k]) := by rw [inpCh_iy']; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma chordIn_inpCh_iJ (P : CmpData d ι) (p : Word d) :
    chordIn P p (inpCh d (iJ d)) = P.J p := by rw [inpCh_iJ]; rfl

/-- Every index is a `y`, a `y'` or the `J` index. -/
lemma idx_cases (l : Fin (2 * d + 1)) :
    (∃ k : Fin d, l = iy k) ∨ (∃ k : Fin d, l = iy' k) ∨ l = iJ d := by
  rcases lt_or_ge (l : ℕ) d with h | h
  · exact Or.inl ⟨⟨l, h⟩, Fin.ext (by simp [iy])⟩
  · rcases lt_or_ge (l : ℕ) (2 * d) with h' | h'
    · exact Or.inr (Or.inl ⟨⟨l - d, by omega⟩, Fin.ext (by simp [iy']; omega)⟩)
    · exact Or.inr (Or.inr (Fin.ext (by simp [iJ]; omega)))

omit [DecidableEq ι] in
/-- `B² = B_0² + J ≥ (x_l − aCh_l)²/d` for every input `l`. -/
lemma sq_offset_le (hd : 2 ≤ d) (P : CmpData d ι) (H : CmpHyp P) (p : Word d) (a : ι)
    (l : Fin (2 * d + 1)) :
    (chordIn P p (inpCh d l) a - aCh d l) ^ 2 ≤
      d * (B0sq (P.ch1 p a) (P.ch2 p a) + P.J p a) := by
  have hd0 := Sec8.d_pos hd
  have hJ0 := H.J_nonneg p a
  have hE1 := AngularLoss.energy_nonneg (P.ch1 p a)
  have hE2 := AngularLoss.energy_nonneg (P.ch2 p a)
  rcases idx_cases l with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [chordIn_inpCh_iy, aCh_iy]
    have := energy_ge_single hd (P.ch1 p a) k
    rw [div_le_iff₀ hd0] at this
    unfold B0sq; simp only [CmpData.ch1] at this ⊢; nlinarith
  · rw [chordIn_inpCh_iy', aCh_iy']
    have := energy_ge_single hd (P.ch2 p a) k
    rw [div_le_iff₀ hd0] at this
    unfold B0sq; simp only [CmpData.ch2] at this ⊢; nlinarith
  · rw [chordIn_inpCh_iJ, aCh_iJ, sub_zero, H.J_sq]
    have h1 : (1 : ℝ) ≤ d := by have := Sec8.two_le_d hd; linarith
    unfold B0sq; nlinarith

/-- **L8's `hAO` at a chord row, from the formalized analytic data.** -/
theorem pertHyp_chordR_holo (hd : 2 ≤ d) (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ s Ψ)
    (P : CmpData d ι) (H : CmpHyp P) (p : Word d) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ rCh d / 4) (hzw : ∀ x, OpLe w (Λ.err s (chordIn P p x)) γ) :
    PertHyp w (Cch d hd) γ (chordR (fun a => (hw a).le) Λ s P p) := by
  have hA := Mch_spec hd
  have hd0 : 0 < d := by omega
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Sec8.d_pos hd)
  set z : Fin (2 * d + 1) → ι → ℝ := fun l => chordIn P p (inpCh d l)
  have hsym : ∀ (f : (Fin (2 * d + 1) → ℂ) → ℂ) a,
      symOf z f a = f (ofRealV fun l => z l a) := fun _ _ => rfl
  refine pertHyp_chordR hw hΨ P p hd0 (loCh d) (hiCh d) hA.hr hγ0 hγ (loCh_le_hiCh d)
    (inpCh d) (fun l a => ?_) (fun l => hzw _) (chordTD hd) id (aCh d) (fun j a => ?_)
    hA.hU hA.hRU (fun i => kch d i) hA.hκ hA.hM (fun _ => 1) hA.h0 zero_le_one hA.hV le_rfl
    le_rfl hA.hH1 (fun i a => ?_) (inv_pos.mpr hsd) (fun a j => ?_) (fun a => ?_)
  · -- inputs in the box
    rcases idx_cases l with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
    · rw [chordIn_inpCh_iy]; simpa [loCh, hiCh, iy_lt k] using H.box1 _ a
    · rw [chordIn_inpCh_iy']; simpa [loCh, hiCh, iy'_lt k] using H.box2 _ a
    · rw [chordIn_inpCh_iJ]
      simp only [loCh, hiCh, if_neg iJ_not_lt]
      rcases H.J01 p a with h | h <;> rw [h] <;> norm_num
  · -- offsets are inputs minus constants
    rw [hsym]; simp [chordTD, constTD, nCh, ofRealV, z]
  · -- real restriction of `κ_i`
    rw [hsym, kch_ofReal]
    have e1 : (fun k => z (iy k) a) = P.ch1 p a := by
      funext k; simp only [z, chordIn_inpCh_iy]; rfl
    have e2 : (fun k => z (iy' k) a) = P.ch2 p a := by
      funext k; simp only [z, chordIn_inpCh_iy']; rfl
    have e3 : z (iJ d) a = P.J p a := by simp only [z, chordIn_inpCh_iJ]
    rw [e1, e2, e3]; rfl
  · -- `c_B |ξ_j| ≤ B`
    rw [hsym]
    have e : (chordTD hd).ξ j (ofRealV fun l => z l a) = ((z j a - aCh d j : ℝ) : ℂ) := by
      simp [chordTD, constTD, nCh, ofRealV]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have hB := sq_offset_le hd P H p a j
    have hX : 0 ≤ B0sq (P.ch1 p a) (P.ch2 p a) + P.J p a :=
      add_nonneg (B0sq_nonneg _ _) (H.J_nonneg p a)
    show (√(d : ℝ))⁻¹ * |z j a - aCh d j| ≤ √(B0sq (P.ch1 p a) (P.ch2 p a) + P.J p a)
    rw [inv_mul_le_iff₀ hsd, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hB
  · -- `c_B l ≤ B` with `l = 0`
    rw [mul_zero]; exact Real.sqrt_nonneg _

end CriticalCounting.Walks.Prop31.Sec8.Holo
