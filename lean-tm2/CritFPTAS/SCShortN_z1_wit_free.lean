import CritFPTAS.SCShortDefs

/-!
# Proof of `z1_wit_free` (`SCShortN_z1_wit_free`, sorry-free)

Source: `proof/shortening.md:32`, `G9-VERDICT` S1.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-- Proof of node `z1_wit_free` (`proof/shortening.md:32`). -/
theorem z1_wit_free_proof (n : ℕ) : Z1WitFreeStmt n := by
  classical
  intro L b B Bbuf δ ω lam hn hL hB hlam hlam1 V _ G v geo i o T0 R Ostar mult θ
    hθ hmult y wy g offBackbone hR arm harm hwalk hnodup hhead hlen hfwd hlast dy hed hdy
  by_contra hne
  obtain ⟨v', hv'reg, hv'pre, hv'len, hv'lt⟩ := hR.hpar
  have hnonnat : IsNonNatArm G v geo δ 0 i o arm := by
    refine ⟨hR.ho_ne, hwalk, hnodup, hhead, by omega, hfwd, wy, dy, hlast, hed, ?_, hne⟩
    have hsub : arm.length - 1 = y.length + 1 := by omega
    rw [hsub]
    simp only [Nat.cast_zero, add_zero]
    exact hdy
  have hwit : IsWitness G v geo δ i R y o := ⟨hR.hy_mem, arm, harm, hnonnat⟩
  have hy_sub : y ∈ subPos T0 v' := Finset.mem_filter.mpr ⟨hR.hy_mem, hv'pre⟩
  have ho_mem : o ∈ Ostar := hR.ho_mem
  have hd_ge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hterm_nonneg : ∀ w ∈ subPos T0 v', ∀ o' ∈ Ostar,
      0 ≤ (if IsWitness G v geo δ i R w o' then
        (mult o' : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((w.length - v'.length : ℕ) : ℝ))
      else 0) := by
    intro w _ o' _
    split_ifs
    · positivity
    · exact le_rfl
  have hsingle_o :
      (mult o : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v'.length : ℕ) : ℝ)) ≤
        ∑ o' ∈ Ostar,
          if IsWitness G v geo δ i R y o' then
            (mult o' : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v'.length : ℕ) : ℝ))
          else 0 := by
    have h := Finset.single_le_sum (f := fun o' =>
      if IsWitness G v geo δ i R y o' then
        (mult o' : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v'.length : ℕ) : ℝ))
      else 0) (fun o' ho' => hterm_nonneg y hy_sub o' ho') ho_mem
    simpa [hwit] using h
  have hsingle_w :
      (mult o : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v'.length : ℕ) : ℝ)) ≤
        ∑ w ∈ subPos T0 v', ∑ o' ∈ Ostar,
          if IsWitness G v geo δ i R w o' then
            (mult o' : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((w.length - v'.length : ℕ) : ℝ))
          else 0 :=
    hsingle_o.trans (Finset.single_le_sum
      (fun w hw => Finset.sum_nonneg (fun o' ho' => hterm_nonneg w hw o' ho')) hy_sub)
  have hmult1 : (1 : ℝ) ≤ (mult o : ℝ) := by exact_mod_cast (hmult o ho_mem).1
  have hW_ge : ((n + 1 : ℕ) : ℝ) ^ (3 * B + 3) *
      ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * (L : ℝ)) ≤
      z1W (n + 1) B lam T0 Ostar mult (IsWitness G v geo δ i R) v' := by
    unfold z1W
    rw [hv'len] at hsingle_w
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * (L : ℝ)) ≤
        (mult o : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * (L : ℝ)) := by
      have hp : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * (L : ℝ)) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left (h1.trans hsingle_w) (by positivity)
  have hBlast_ge : 4 * L ≤ B := by
    have : 4 * L ≤ Blast L b := by unfold Blast; omega
    omega
  have hexp_ge : (1 : ℝ) ≤ ((3 * B + 3 : ℕ) : ℝ) + -(1 - lam) * (L : ℝ) := by
    have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hB' : 4 * (L : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBlast_ge
    push_cast
    nlinarith
  have hpow_ge : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (3 * B + 3) *
      ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * (L : ℝ)) := by
    rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) (3 * B + 3), ← Real.rpow_add hd_pos]
    calc (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := hd_ge2
      _ = ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (((3 * B + 3 : ℕ) : ℝ) + -(1 - lam) * (L : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge
  have hθ1 : θ v' ≤ 1 := (hθ v').2
  linarith

end CritFPTAS.SCShort
