import CritFPTAS.CITNM_engCM_time

/-!
# CN-M2 helper: time and value size of a Gram entry `gEntM` (`CITNMDefs.lean:270`)

`ygFinM` (`CITNMDefs.lean:170`) costs at most `ygB V d θ B J` on every state; `gEntM` is one
`engCM` call (`CS.engCM_time_le`, `CS.engCM_size_le`) and two `mulQ`s. The grid hypothesis on the
final weight is the caller's (at `mkPar` it is `cuts_nc_ygFin_grid`, `citnN_cuts_nc.lean:273`).
Reuse: `powQ_time`, `sizeQ_pow_le`, `sizeQ_add_le`, `sizeQ_mul_le`, `sizeQ_div_le`,
`size_le_self`, `NV.ygFinM_val`. Searches: no `ygFinM_time`, `gEntM_time` in `CritFPTAS`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.CS

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS CritFPTAS.EngA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM

/-- The price of `ygFinM`. -/
def ygB (V : Type) [Fintype V] (d : ℕ) (θ B : ℚ) (J : ℕ) : ℕ :=
  2 * ceW V d + 2 * (2 * J + 4) +
    ((sizeQ θ + 3) ^ 2 + ((2 * J + 4) + ((2 * J + 2) * ((2 * J + 3) * (2 * sizeQ θ + 5) + 3) ^ 2 +
      ((2 * sizeQ B + 1) ^ 2 + ((2 * J + 2) * (2 * sizeQ θ + 5) + 2 + 2 * sizeQ B + 1) ^ 2))))

theorem ygFinM_time_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (θ B : ℚ) (J : ℕ)
    (δi δk : Option (Option V × V)) (u : CSt V J 0) :
    (ygFinM (d := d) θ B J δi δk u).time ≤ ygB V d θ B J := by
  obtain ⟨w, a, b, t⟩ := u
  unfold ygB
  have ha := a.isLt
  have hb := b.isLt
  have hsa := size_le_self a.val
  have hsb := size_le_self b.val
  have hsJ := size_le_self J
  have hla : (leN a.val J).time ≤ 2 * J + 4 := by simp only [leN_time, sizeN]; omega
  have hlb : (leN b.val J).time ≤ 2 * J + 4 := by simp only [leN_time, sizeN]; omega
  have hx : sizeQ (1 + θ) ≤ 2 * sizeQ θ + 5 := by
    have := sizeQ_add_le 1 θ; rw [sizeQ_one] at this; omega
  have hk : a.val + b.val ≤ 2 * J + 2 := by omega
  have hab : (addN a.val b.val).time ≤ 2 * J + 4 := by
    show sizeN a.val + sizeN b.val + 1 ≤ _
    simp only [sizeN]; omega
  have hadd : (addQ 1 θ).time ≤ (sizeQ θ + 3) ^ 2 := by
    show (sizeQ 1 + sizeQ θ + 1) ^ 2 ≤ _
    rw [sizeQ_one]; exact Nat.pow_le_pow_left (by omega) 2
  have hpow : (powQ (1 + θ) (a.val + b.val)).time ≤
      (2 * J + 2) * ((2 * J + 3) * (2 * sizeQ θ + 5) + 3) ^ 2 := by
    refine (powQ_time _ _).trans ?_
    have h1 : (a.val + b.val + 1) * sizeQ (1 + θ) + 3 ≤ (2 * J + 3) * (2 * sizeQ θ + 5) + 3 := by
      have := Nat.mul_le_mul (show a.val + b.val + 1 ≤ 2 * J + 3 by omega) hx
      omega
    exact Nat.mul_le_mul hk (Nat.pow_le_pow_left h1 2)
  have hB2 : (mulQ B B).time ≤ (2 * sizeQ B + 1) ^ 2 := by
    show (sizeQ B + sizeQ B + 1) ^ 2 ≤ _
    exact Nat.pow_le_pow_left (by omega) 2
  have hy : sizeQ ((1 + θ) ^ (a.val + b.val)) ≤ (2 * J + 2) * (2 * sizeQ θ + 5) + 2 := by
    refine (sizeQ_pow_le _ _).trans ?_
    have : (a.val + b.val) * sizeQ (1 + θ) ≤ (2 * J + 2) * (2 * sizeQ θ + 5) :=
      Nat.mul_le_mul hk hx
    omega
  have hdiv : (divQ ((1 + θ) ^ (a.val + b.val)) (B * B)).time ≤
      ((2 * J + 2) * (2 * sizeQ θ + 5) + 2 + 2 * sizeQ B + 1) ^ 2 := by
    show (sizeQ ((1 + θ) ^ (a.val + b.val)) + sizeQ (B * B) + 1) ^ 2 ≤ _
    have := sizeQ_mul_le B B
    exact Nat.pow_le_pow_left (by omega) 2
  simp only [ygFinM, time_bind, eqC_time]
  have hlav : (leN a.val J).val = decide (a.val ≤ J) := rfl
  have hlbv : (leN b.val J).val = decide (b.val ≤ J) := rfl
  split
  · simp only [time_bind]
    have e1 : (addQ 1 θ).val = 1 + θ := rfl
    have e2 : (addN a.val b.val).val = a.val + b.val := rfl
    have e3 : (powQ (1 + θ) (a.val + b.val)).val = (1 + θ) ^ (a.val + b.val) := powQ_val _ _
    have e4 : (mulQ B B).val = B * B := rfl
    rw [e1, e2, e3, e4]
    omega
  · simp only [time_pure]; omega

/-- **Time and value size of `gEntM`** (`d ≥ 1`, `1 ≤ MA`, `ygFin` on the grid `1/D`). -/
theorem gEntM_le : ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}, 1 ≤ d →
    ∀ (P : DirectedProblem V d) (θ B : ℚ) (J s MA D : ℕ) (c c' : HRec V d), 0 < D →
    (∀ u, OnGrid D 1 (ygFin θ B J c.u.toDart c'.u.toDart u)) → 1 ≤ MA →
      (gEntM P θ B J s MA c c').time ≤
        (s + CITN.nL d + MA + Fintype.card (CSt V J 0) + (d + 1) + 1 + Nat.size D +
          (CITN.nL d + cStepB V d ⟨J, c.D, c'.D, [], none⟩ 0 + ygB V d θ B J) +
          ceS V d J 0 + gT V d + 2) ^ C +
        ((2 * sizeQ B + 1) ^ 2 + (2 * sizeQ B + (s + CITN.nL d + MA + Nat.size D + 2) ^ C + 1) ^ 2)
      ∧ sizeQ (gEntM P θ B J s MA c c').val ≤
        2 * sizeQ B + (s + CITN.nL d + MA + Nat.size D + 2) ^ C := by
  obtain ⟨C1, hT⟩ := engCM_time_le
  obtain ⟨C2, hS⟩ := engCM_size_le
  refine ⟨C1 + C2, ?_⟩
  intro V _ _ d hd P θ B J s MA D c c' hD hg hM
  set Y := s + CITN.nL d + MA + Nat.size D + 2 with hY
  have hY1 : 1 ≤ Y := by omega
  have hfin : ∀ u, (ygFinM (d := d) θ B J c.u.toDart c'.u.toDart u).val =
      ygFin θ B J c.u.toDart c'.u.toDart u ∧
      (ygFinM (d := d) θ B J c.u.toDart c'.u.toDart u).time ≤ ygB V d θ B J :=
    fun u => ⟨NV.ygFinM_val (d := d) θ B J _ _ u, ygFinM_time_le θ B J _ _ u⟩
  have ht := hT hd P ⟨J, c.D, c'.D, [], none⟩ 0 s (ygFin θ B J c.u.toDart c'.u.toDart)
    (ygFinM (d := d) θ B J c.u.toDart c'.u.toDart) (ygB V d θ B J) D MA hD hg hfin
  dsimp only at ht
  have hs := hS hd P ⟨J, c.D, c'.D, [], none⟩ 0 s (ygFin θ B J c.u.toDart c'.u.toDart)
    (ygFinM (d := d) θ B J c.u.toDart c'.u.toDart) (ygB V d θ B J) D MA hD hg hfin hM
  have hup : ∀ X : ℕ, 1 ≤ X → X ^ C1 ≤ X ^ (C1 + C2) ∧ X ^ C2 ≤ X ^ (C1 + C2) := fun X hX =>
    ⟨Nat.pow_le_pow_right hX (by omega), Nat.pow_le_pow_right hX (by omega)⟩
  generalize hE : engCM P ⟨J, c.D, c'.D, [], none⟩ 0 s (ygFin θ B J c.u.toDart c'.u.toDart)
    (ygFinM (d := d) θ B J c.u.toDart c'.u.toDart) MA [cStart P J 0] = e at ht hs
  have hgE : gEntM P θ B J s MA c c' = (e >>= fun e => mulQ B B >>= fun B2 => mulQ B2 e) := by
    rw [← hE]; rfl
  rw [hgE]
  have hsY := (hs.trans (hup Y hY1).2)
  have hBB := sizeQ_mul_le B B
  refine ⟨?_, ?_⟩
  · simp only [time_bind]
    have h1 : (mulQ B B).time ≤ (2 * sizeQ B + 1) ^ 2 := by
      show (sizeQ B + sizeQ B + 1) ^ 2 ≤ _
      exact Nat.pow_le_pow_left (by omega) 2
    have h2 : (mulQ (mulQ B B).val e.val).time ≤ (2 * sizeQ B + Y ^ (C1 + C2) + 1) ^ 2 := by
      show (sizeQ (B * B) + sizeQ e.val + 1) ^ 2 ≤ _
      exact Nat.pow_le_pow_left (by omega) 2
    have h3 := ht.trans (hup _ (by omega)).1
    omega
  · show sizeQ (B * B * e.val) ≤ _
    exact (sizeQ_mul_le _ _).trans (by omega)

end CritFPTAS.CITNM.CS
