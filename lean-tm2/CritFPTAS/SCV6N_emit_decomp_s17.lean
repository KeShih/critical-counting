import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `emit_decomp_s17`: 6-emission decomposition of `ỹ − Y^0` and `(S17)+(R4)` (`proof/pivots.md:83–91`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset AH

private lemma kmat_nonneg_local {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (X : Finset V) (d : ℕ) (par : V → Option V) (i j : V) :
    0 ≤ SCSparse.KMat H X d par 0 i j := by
  unfold SCSparse.KMat
  split_ifs
  · exact le_rfl
  · refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
    refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
    · positivity
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

private lemma abs_nmat_le_kmat_local {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (X : Finset V) (d : ℕ) (par : V → Option V) (i j : V) :
    |SCForest.NMat H X d par i j| ≤ SCSparse.KMat H X d par 0 i j := by
  classical
  unfold SCForest.NMat SCSparse.KMat
  split_ifs with hij
  · simp
  · have hc : 0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) := by
      refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
      · positivity
      · rw [sub_nonneg, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    rw [abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine Finset.sum_congr ?_ fun xy _ => ?_
    · ext xy; simp
    · rw [abs_pow, abs_neg, abs_inv, Nat.abs_cast]

private lemma nmat_symm_local {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (X : Finset V) (d : ℕ) (par : V → Option V) (i j : V) :
    SCForest.NMat H X d par i j = SCForest.NMat H X d par j i := by
  classical
  unfold SCForest.NMat
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [if_neg hij, if_neg hji]
    congr 1
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      exact ⟨by simpa [Sym2.eq_swap] using hxy.1, hxy.2.2, hxy.2.1⟩
    · intro _ _ _ _ h; exact Prod.swap_injective h
    · intro xy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨xy.swap, ?_, Prod.swap_swap xy⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simpa [Sym2.eq_swap] using hxy.1, hxy.2.2, hxy.2.1⟩
    · intro xy _; simp [Nat.add_comm]

private lemma emitY0_mem_Icc {V : Type*} {d R N : ℕ} (hd : 2 ≤ d) (b : Fin N → Bool)
    (i : V) (xI : Bool) (ws : Fin R → Fin N) :
    0 ≤ emitY0 d b i xI ws ∧ emitY0 d b i xI ws ≤ 1 := by
  unfold emitY0
  have hp0 : 0 ≤ AH.p0 d := (AH.p0_pos d).le
  have hp1 : AH.p0 d ≤ 1 := (AH.p0_lt_one (d := d) (by omega)).le
  have hBr : (∏ r : Fin R, AH.b2r (b (ws r))) = 0 ∨ (∏ r : Fin R, AH.b2r (b (ws r))) = 1 := by
    by_cases hall : ∀ r : Fin R, b (ws r) = true
    · exact Or.inr (Finset.prod_eq_one fun r _ => by simp [AH.b2r, hall r])
    · push Not at hall
      obtain ⟨r, hr⟩ := hall
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [AH.b2r, hr]))
  rcases hBr with h0 | h1
  · rw [h0]; cases xI <;> simp [AH.b2r]
  · rw [h1]; constructor <;> linarith

private lemma evalPert_eq_yTilde {V : Type*} [Fintype V] [DecidableEq V] {d m t R N : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (b : Fin N → Bool) (bt : Fin N → ℂ) {ε : ℝ} (hε : 0 < ε) (x y : ℂ)
    (p : (Fin t → Bool) × (Fin (t + R) → Fin N)) (i : V) (hlt : ordOwnerNat P w i < t) :
    evalPert (ordOwnerNat P w) (emitY0 d b) (emitRvec P Qd w ρ b bt ε) (emitCoeff x y ε) p i =
      yTildeFromPair P Qd w ρ bt x y p i := by
  unfold evalPert evalEmit yTildeFromPair yTildeAt
  rw [dif_pos hlt, dif_pos hlt]
  simp only [dif_pos hlt, Fin.sum_univ_six, emitCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  unfold emitY0 emitRvec winC winSlice
  dsimp only
  set Bt : ℂ := ∏ r : Fin R, bt (p.2 ⟨ordOwnerNat P w i + r.1, by omega⟩)
  set Br : ℝ := ∏ r : Fin R, AH.b2r (b (p.2 ⟨ordOwnerNat P w i + r.1, by omega⟩))
  set xI : Bool := p.1 ⟨ordOwnerNat P w i, hlt⟩
  set D : ℝ := SCInterp.dirD P Qd w ρ i
  set E : ℝ := SCInterp.dirE P Qd w ρ i
  have hBt : Bt = (Bt.re : ℂ) + Complex.I * (Bt.im : ℂ) := by
    rw [mul_comm]; exact (Complex.re_add_im Bt).symm
  have hb2 : (AH.b2r xI : ℂ) = AH.b2c xI := by cases xI <;> simp [AH.b2r, AH.b2c]
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  push_cast
  rw [hb2]
  have h45 : (ε : ℂ) * (((Br : ℂ) - (Bt.re : ℂ)) / (ε : ℂ) * (AH.b2c xI - (AH.p0 d : ℂ))) +
      Complex.I * (ε : ℂ) * ((-(Bt.im : ℂ)) / (ε : ℂ) * (AH.b2c xI - (AH.p0 d : ℂ))) =
      ((Br : ℂ) - Bt) * (AH.b2c xI - (AH.p0 d : ℂ)) := by
    conv_rhs => rw [hBt]
    field_simp [hεc]
    ring
  have h01 : x * ((D : ℂ) * (1 - (1 - (Bt.re : ℂ)) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) +
      Complex.I * x * ((D : ℂ) * ((Bt.im : ℂ) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) =
      x * (D : ℂ) * (1 - (1 - Bt) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ)))) := by
    conv_rhs => rw [hBt]
    ring
  have h23 : y * ((E : ℂ) * (1 - (1 - (Bt.re : ℂ)) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) +
      Complex.I * y * ((E : ℂ) * ((Bt.im : ℂ) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) =
      y * (E : ℂ) * (1 - (1 - Bt) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ)))) := by
    conv_rhs => rw [hBt]
    ring
  calc (AH.p0 d : ℂ) + (1 - (Br : ℂ)) * (AH.b2c xI - (AH.p0 d : ℂ)) +
        (x * ((D : ℂ) * (1 - (1 - (Bt.re : ℂ)) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) +
        Complex.I * x * ((D : ℂ) * ((Bt.im : ℂ) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) +
        y * ((E : ℂ) * (1 - (1 - (Bt.re : ℂ)) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) +
        Complex.I * y * ((E : ℂ) * ((Bt.im : ℂ) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) +
        (ε : ℂ) * (((Br : ℂ) - (Bt.re : ℂ)) / (ε : ℂ) * (AH.b2c xI - (AH.p0 d : ℂ))) +
        Complex.I * (ε : ℂ) * ((-(Bt.im : ℂ)) / (ε : ℂ) * (AH.b2c xI - (AH.p0 d : ℂ))))
      = (AH.p0 d : ℂ) + (1 - (Br : ℂ)) * (AH.b2c xI - (AH.p0 d : ℂ)) +
        ((x * ((D : ℂ) * (1 - (1 - (Bt.re : ℂ)) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) +
          Complex.I * x * ((D : ℂ) * ((Bt.im : ℂ) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ)))))) +
         (y * ((E : ℂ) * (1 - (1 - (Bt.re : ℂ)) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ))))) +
          Complex.I * y * ((E : ℂ) * ((Bt.im : ℂ) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ)))))) +
         ((ε : ℂ) * (((Br : ℂ) - (Bt.re : ℂ)) / (ε : ℂ) * (AH.b2c xI - (AH.p0 d : ℂ))) +
          Complex.I * (ε : ℂ) * ((-(Bt.im : ℂ)) / (ε : ℂ) * (AH.b2c xI - (AH.p0 d : ℂ))))) := by ring
    _ = (AH.p0 d : ℂ) + (1 - (Br : ℂ)) * (AH.b2c xI - (AH.p0 d : ℂ)) +
        (x * (D : ℂ) * (1 - (1 - Bt) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ)))) +
         y * (E : ℂ) * (1 - (1 - Bt) * ((AH.b2c xI - (AH.p0 d : ℂ)) / (1 - (AH.p0 d : ℂ)))) +
         ((Br : ℂ) - Bt) * (AH.b2c xI - (AH.p0 d : ℂ))) := by rw [h01, h23, h45]
    _ = (AH.p0 d : ℂ) + (x * (D : ℂ) + y * (E : ℂ)) +
        (1 - (x * (D : ℂ) + y * (E : ℂ)) / (1 - (AH.p0 d : ℂ))) * (1 - Bt) *
          (AH.b2c xI - (AH.p0 d : ℂ)) := by ring

private lemma emitMean_mul_centered_zero {V β : Type*} [Fintype β] {d t R : ℕ}
    (hMean : StatMarginalMeanStmt d) (ν : Fin (t + R) → β → ℝ) (own : V → ℕ)
    (g : (Fin R → β) → ℝ) (i : V) (hlt : own i < t) (hd : 2 ≤ d) :
    emitMean d t R ν own (fun _ xI ws => g ws * (AH.b2r xI - AH.p0 d)) i = 0 := by
  unfold emitMean prodChainExp evalEmit
  simp only [dif_pos hlt]
  have hfactor : ∑ I : Fin t → Bool, AH.statLaw d t I *
        ∑ ξ : Fin (t + R) → β, indepLaw ν ξ * (g (winSlice ξ ⟨own i, hlt⟩) * (AH.b2r (I ⟨own i, hlt⟩) - AH.p0 d)) =
      (∑ I : Fin t → Bool, AH.statLaw d t I * (AH.b2r (I ⟨own i, hlt⟩) - AH.p0 d)) *
      (∑ ξ : Fin (t + R) → β, indepLaw ν ξ * g (winSlice ξ ⟨own i, hlt⟩)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => by ring
  rw [hfactor]
  have hzero : ∑ I : Fin t → Bool, AH.statLaw d t I * (AH.b2r (I ⟨own i, hlt⟩) - AH.p0 d) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hMean t ⟨own i, hlt⟩, AH.statLaw_sum hd t, one_mul, sub_self]
  rw [hzero, zero_mul]

private lemma emitRvec_mean_local {V : Type*} [Fintype V] [DecidableEq V] {d m t R N : ℕ}
    (hd : 2 ≤ d) (hMean : StatMarginalMeanStmt d) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (wt : Fin N → ℝ) (hν : IsProbFamily (fun _ : Fin (t + R) => wt))
    (b : Fin N → Bool) (bt : Fin N → ℂ) (ε : ℝ) (Y' : Finset V)
    (hlt : ∀ i ∈ Y', ordOwnerNat P w i < t) (a : Fin 6) (i : V) (hi : i ∈ Y') :
    emitMean d t R (fun _ => wt) (ordOwnerNat P w) (emitRvec P Qd w ρ b bt ε a) i =
      match a with
      | ⟨0, _⟩ => SCInterp.dirD P Qd w ρ i
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => SCInterp.dirE P Qd w ρ i
      | ⟨3, _⟩ => 0
      | ⟨4, _⟩ => 0
      | ⟨5, _⟩ => 0 := by
  have hconst_all : ∀ c : ℝ, prodChainExp d t R (fun _ => wt) (fun _ => c) = c := fun c => by
    unfold prodChainExp
    simp_rw [← Finset.sum_mul, sum_indepLaw hν, one_mul]
    rw [AH.statLaw_sum hd t, one_mul]
  fin_cases a <;> dsimp only
  · have hsplit : emitMean d t R (fun _ => wt) (ordOwnerNat P w) (emitRvec P Qd w ρ b bt ε ⟨0, by decide⟩) i =
        prodChainExp d t R (fun _ => wt) (fun _ => SCInterp.dirD P Qd w ρ i) +
        emitMean d t R (fun _ => wt) (ordOwnerNat P w) (fun _ xI ws =>
          (-(SCInterp.dirD P Qd w ρ i * (1 - (∏ r : Fin R, bt (ws r)).re) / (1 - AH.p0 d))) *
            (AH.b2r xI - AH.p0 d)) i := by
      unfold emitMean prodChainExp evalEmit emitRvec
      simp only [dif_pos (hlt i hi)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← mul_add]; congr 1; ring
    rw [hsplit, hconst_all, emitMean_mul_centered_zero hMean _ (ordOwnerNat P w) _ i (hlt i hi) hd, add_zero]
  · have heq : emitMean d t R (fun _ => wt) (ordOwnerNat P w) (emitRvec P Qd w ρ b bt ε ⟨1, by decide⟩) i =
        emitMean d t R (fun _ => wt) (ordOwnerNat P w) (fun _ xI ws =>
          (SCInterp.dirD P Qd w ρ i * (∏ r : Fin R, bt (ws r)).im / (1 - AH.p0 d)) *
            (AH.b2r xI - AH.p0 d)) i := by
      unfold emitMean prodChainExp evalEmit emitRvec
      simp only [dif_pos (hlt i hi)]
      refine Finset.sum_congr rfl fun I _ => congrArg _ (Finset.sum_congr rfl fun ξ _ => ?_)
      congr 1; ring
    rw [heq, emitMean_mul_centered_zero hMean _ (ordOwnerNat P w) _ i (hlt i hi) hd]
  · have hsplit : emitMean d t R (fun _ => wt) (ordOwnerNat P w) (emitRvec P Qd w ρ b bt ε ⟨2, by decide⟩) i =
        prodChainExp d t R (fun _ => wt) (fun _ => SCInterp.dirE P Qd w ρ i) +
        emitMean d t R (fun _ => wt) (ordOwnerNat P w) (fun _ xI ws =>
          (-(SCInterp.dirE P Qd w ρ i * (1 - (∏ r : Fin R, bt (ws r)).re) / (1 - AH.p0 d))) *
            (AH.b2r xI - AH.p0 d)) i := by
      unfold emitMean prodChainExp evalEmit emitRvec
      simp only [dif_pos (hlt i hi)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← mul_add]; congr 1; ring
    rw [hsplit, hconst_all, emitMean_mul_centered_zero hMean _ (ordOwnerNat P w) _ i (hlt i hi) hd, add_zero]
  · have heq : emitMean d t R (fun _ => wt) (ordOwnerNat P w) (emitRvec P Qd w ρ b bt ε ⟨3, by decide⟩) i =
        emitMean d t R (fun _ => wt) (ordOwnerNat P w) (fun _ xI ws =>
          (SCInterp.dirE P Qd w ρ i * (∏ r : Fin R, bt (ws r)).im / (1 - AH.p0 d)) *
            (AH.b2r xI - AH.p0 d)) i := by
      unfold emitMean prodChainExp evalEmit emitRvec
      simp only [dif_pos (hlt i hi)]
      refine Finset.sum_congr rfl fun I _ => congrArg _ (Finset.sum_congr rfl fun ξ _ => ?_)
      congr 1; ring
    rw [heq, emitMean_mul_centered_zero hMean _ (ordOwnerNat P w) _ i (hlt i hi) hd]
  · exact emitMean_mul_centered_zero hMean _ (ordOwnerNat P w) _ i (hlt i hi) hd
  · exact emitMean_mul_centered_zero hMean _ (ordOwnerNat P w) _ i (hlt i hi) hd

private lemma emitRvec_bound_local {V : Type*} [Fintype V] [DecidableEq V] {d m t R N : ℕ}
    (hd : 2 ≤ d) (hR1 : 1 ≤ R) (hWin : WinPerturbBoundStmt) (P : DirectedProblem V d)
    (Qd : AH.Quadrature d m) (w : Word d t) (ρ : Fin t → Fin m)
    (b : Fin N → Bool) (bt : Fin N → ℂ) {ε : ℝ} (hε0p : 0 < ε) (hεhalf : ε < 1 / 2)
    (hbt_err : ∀ j : Fin N, ‖bt j - AH.b2c (b j)‖ ≤ ε)
    (a : Fin 6) (i : V) (hD1 : |SCInterp.dirD P Qd w ρ i| ≤ 1)
    (hE1 : |SCInterp.dirE P Qd w ρ i| ≤ 1) (xI : Bool) (ws : Fin R → Fin N) :
    |emitRvec P Qd w ρ b bt ε a i xI ws| ≤ emitBound R := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hw := hWin R hR1 ε hε0p.le (fun r => bt (ws r)) (fun r => b (ws r)) (fun r => hbt_err _)
  have hpow_le : (1 + ε) ^ R ≤ (3 / 2 : ℝ) ^ R :=
    pow_le_pow_left₀ (by linarith) (by linarith) R
  have hpow_pred : (1 + ε) ^ (R - 1) ≤ (3 / 2 : ℝ) ^ R := by
    have h1 : (1 + ε) ^ (R - 1) ≤ (3 / 2 : ℝ) ^ (R - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 : (3 / 2 : ℝ) ^ (R - 1) ≤ (3 / 2 : ℝ) ^ R :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le R 1)
    exact h1.trans h2
  have h32_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
  have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := by linarith
  have hBt_norm : ‖∏ r : Fin R, bt (ws r)‖ ≤ (3 / 2 : ℝ) ^ R := hw.1.trans hpow_le
  have hBt_re : |(∏ r : Fin R, bt (ws r)).re| ≤ (3 / 2 : ℝ) ^ R :=
    (Complex.abs_re_le_norm _).trans hBt_norm
  have hBt_im : |(∏ r : Fin R, bt (ws r)).im| ≤ (3 / 2 : ℝ) ^ R :=
    (Complex.abs_im_le_norm _).trans hBt_norm
  have hBr_cast : ((∏ r : Fin R, AH.b2r (b (ws r)) : ℝ) : ℂ) = ∏ r : Fin R, AH.b2c (b (ws r)) := by
    push_cast; refine Finset.prod_congr rfl fun r _ => by cases b (ws r) <;> simp [AH.b2r, AH.b2c]
  have hdiff_norm : ‖((∏ r : Fin R, AH.b2r (b (ws r)) : ℝ) : ℂ) - ∏ r : Fin R, bt (ws r)‖ ≤
      (R : ℝ) * (3 / 2 : ℝ) ^ R * ε := by
    rw [hBr_cast, norm_sub_rev]
    exact hw.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_pred hRnn) hε0p.le)
  have hre_diff : |(∏ r : Fin R, AH.b2r (b (ws r))) - (∏ r : Fin R, bt (ws r)).re| ≤
      (R : ℝ) * (3 / 2 : ℝ) ^ R * ε := by
    have h := (Complex.abs_re_le_norm _).trans hdiff_norm
    rwa [Complex.sub_re, Complex.ofReal_re] at h
  have him_diff : |-(∏ r : Fin R, bt (ws r)).im| ≤ (R : ℝ) * (3 / 2 : ℝ) ^ R * ε := by
    have h := (Complex.abs_im_le_norm _).trans hdiff_norm
    rwa [Complex.sub_im, Complex.ofReal_im, zero_sub] at h
  have hdI : |AH.b2r xI - AH.p0 d| ≤ 1 := by
    have hp0 := AH.p0_pos d
    have hp1 := AH.p0_lt_one (d := d) (by omega)
    cases xI <;> simp only [AH.b2r, ↓reduceIte, Bool.false_eq_true, abs_le] <;> constructor <;> linarith
  have hcI : |(AH.b2r xI - AH.p0 d) / (1 - AH.p0 d)| ≤ 1 := by
    have hden : 0 < 1 - AH.p0 d := by linarith [AH.p0_lt_one (d := d) (by omega)]
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hp0 : AH.p0 d ≤ 1 - AH.p0 d := by
      unfold AH.p0
      have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
      rw [le_sub_iff_add_le, ← two_mul, mul_one_div, div_le_one hd0]
      linarith
    cases xI <;> simp only [AH.b2r, ↓reduceIte, Bool.false_eq_true, abs_le] <;>
      constructor <;> linarith [AH.p0_pos d]
  have hfac_re : |1 - (1 - (∏ r : Fin R, bt (ws r)).re) * ((AH.b2r xI - AH.p0 d) / (1 - AH.p0 d))| ≤
      2 + (3 / 2 : ℝ) ^ R := by
    have h1 : |1 - (∏ r : Fin R, bt (ws r)).re| ≤ 1 + (3 / 2 : ℝ) ^ R := by
      calc |1 - (∏ r : Fin R, bt (ws r)).re| ≤ |1| + |(∏ r : Fin R, bt (ws r)).re| := abs_sub _ _
        _ ≤ 1 + (3 / 2 : ℝ) ^ R := by rw [abs_one]; linarith
    have h2 : |(1 - (∏ r : Fin R, bt (ws r)).re) * ((AH.b2r xI - AH.p0 d) / (1 - AH.p0 d))| ≤
        1 + (3 / 2 : ℝ) ^ R := by
      rw [abs_mul]
      calc _ ≤ (1 + (3 / 2 : ℝ) ^ R) * 1 :=
            mul_le_mul h1 hcI (abs_nonneg _) (by positivity)
        _ = 1 + (3 / 2 : ℝ) ^ R := mul_one _
    calc |1 - (1 - (∏ r : Fin R, bt (ws r)).re) * ((AH.b2r xI - AH.p0 d) / (1 - AH.p0 d))|
        ≤ |1| + |(1 - (∏ r : Fin R, bt (ws r)).re) * ((AH.b2r xI - AH.p0 d) / (1 - AH.p0 d))| := abs_sub _ _
      _ ≤ 2 + (3 / 2 : ℝ) ^ R := by rw [abs_one]; linarith
  have hEB1 : 2 + (3 / 2 : ℝ) ^ R ≤ emitBound R := by
    unfold emitBound
    have h1 : (2 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ R := by linarith
    have h2 : (3 / 2 : ℝ) ^ R ≤ (R : ℝ) * (3 / 2 : ℝ) ^ R :=
      le_mul_of_one_le_left (by positivity) hR1r
    have h3 : (2 + (R : ℝ)) * (3 / 2 : ℝ) ^ R ≤ 4 * ((R : ℝ) + 1) * (3 / 2 : ℝ) ^ R :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hEB2 : (3 / 2 : ℝ) ^ R ≤ emitBound R := le_trans (by linarith) hEB1
  have hEB3 : (R : ℝ) * (3 / 2 : ℝ) ^ R ≤ emitBound R := by
    unfold emitBound
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold emitRvec
  fin_cases a <;> dsimp only
  · rw [abs_mul]
    calc _ ≤ 1 * (2 + (3 / 2 : ℝ) ^ R) := mul_le_mul hD1 hfac_re (abs_nonneg _) zero_le_one
      _ = 2 + (3 / 2 : ℝ) ^ R := one_mul _
      _ ≤ emitBound R := hEB1
  · rw [abs_mul, abs_mul]
    calc _ ≤ 1 * ((3 / 2 : ℝ) ^ R * 1) :=
          mul_le_mul hD1 (mul_le_mul hBt_im hcI (abs_nonneg _) (by positivity))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = (3 / 2 : ℝ) ^ R := by ring
      _ ≤ emitBound R := hEB2
  · rw [abs_mul]
    calc _ ≤ 1 * (2 + (3 / 2 : ℝ) ^ R) := mul_le_mul hE1 hfac_re (abs_nonneg _) zero_le_one
      _ = 2 + (3 / 2 : ℝ) ^ R := one_mul _
      _ ≤ emitBound R := hEB1
  · rw [abs_mul, abs_mul]
    calc _ ≤ 1 * ((3 / 2 : ℝ) ^ R * 1) :=
          mul_le_mul hE1 (mul_le_mul hBt_im hcI (abs_nonneg _) (by positivity))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = (3 / 2 : ℝ) ^ R := by ring
      _ ≤ emitBound R := hEB2
  · rw [abs_mul, abs_div, abs_of_pos hε0p]
    have hdiv : |(∏ r : Fin R, AH.b2r (b (ws r))) - (∏ r : Fin R, bt (ws r)).re| / ε ≤
        (R : ℝ) * (3 / 2 : ℝ) ^ R := (div_le_iff₀ hε0p).2 hre_diff
    calc _ ≤ ((R : ℝ) * (3 / 2 : ℝ) ^ R) * 1 :=
          mul_le_mul hdiv hdI (abs_nonneg _) (by positivity)
      _ = (R : ℝ) * (3 / 2 : ℝ) ^ R := mul_one _
      _ ≤ emitBound R := hEB3
  · rw [abs_mul, abs_div, abs_of_pos hε0p]
    have hdiv : |-(∏ r : Fin R, bt (ws r)).im| / ε ≤ (R : ℝ) * (3 / 2 : ℝ) ^ R :=
      (div_le_iff₀ hε0p).2 him_diff
    calc _ ≤ ((R : ℝ) * (3 / 2 : ℝ) ^ R) * 1 :=
          mul_le_mul hdiv hdI (abs_nonneg _) (by positivity)
      _ = (R : ℝ) * (3 / 2 : ℝ) ^ R := mul_one _
      _ ≤ emitBound R := hEB3

/-- Encoding `ỹ − Y^0` via 6 bounded real emissions and combining `(S17)` with `(R4)` (`proof/pivots.md:83–91`). -/
theorem emit_decomp_s17_proof {d : ℕ} (hd : 2 ≤ d)
    (hWin : WinPerturbBoundStmt) (hPush : PushforwardV7BernStmt)
    (hMean : StatMarginalMeanStmt d) (hDecomp : BarePathDecompStmt d) (hExt : ExtGibbsFwStmt d) :
    EmitDecompS17Stmt d := by
  intro m Qd R hR1 τs C5 C6 C15 c_v C_17 hτs hC5 hC6 hC15 hc_v hC_17
    V _ _ P t ht w hlive
  dsimp only
  intro ρ par Y' D S ε0 ω hY'ord hFar hSsub hε0 hε0'
    Aω CR4 ηR4 hA1 hCR4 hηR4 hNZ hS5 hGrad hKS hLag hDlin hElin hDD hDE hED hEE
    s ε x y hs0 hs1 hε0p hεhalf hmax_cv hR4 N wt b bt hwt0 hwt1 hwtb hbt_err hS17
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set u := omitLab d ε0 Y' S
  set F := SCSparse.Fw H X d u Y' D ω
  set own := ordOwnerNat P w
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hY'X : Y' ⊆ X := hY'ord.trans (SCInterp.ordRoots_subset P w)
  have hD := hDecomp V P ht w hlive
  have hDY' := hD.2.2.2.2.2.1 Y' hY'ord
  have hlt : ∀ i ∈ Y', own i < t := hDY'.1
  have hordDeg_le := hDY'.2.1
  have hdir_le := hD.2.2.2.2.2.2 Qd ρ
  have hExtS := hExt V P w hlive Y' D S ε0 hY'X hFar hSsub hε0 hε0'
  have hMA : SCSparse.IsMultiAffine Y' F := (hExtS.2.1 ω).1
  have hRPos : RealPosOn Y' F := (hExtS.2.1 ω).2
  have hν : IsProbFamily (fun _ : Fin (t + R) => wt) := ⟨fun _ => hwt0, fun _ => hwt1⟩
  -- `u i = p0 d` on `Y'`.
  have huY' : ∀ i ∈ Y', u i = AH.p0 d := fun i hi => by simp [u, omitLab, hi]
  have hu01 : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1 := fun i hi => by
    rw [huY' i hi]; exact ⟨(AH.p0_pos d).le, (AH.p0_lt_one (d := d) (by omega)).le⟩
  -- `emitMean` of `emitY0` equals `u` on `Y'`.
  have hY0_mean : ∀ i ∈ Y', emitMean d t R (fun _ => wt) own (emitY0 d b) i = u i := by
    intro i hi
    rw [huY' i hi]
    have h1 : emitMean d t R (fun _ => wt) own (emitY0 d b) i =
        prodChainExp d t R (fun _ => wt) (fun _ => AH.p0 d) +
        emitMean d t R (fun _ => wt) own
          (fun _ xI ws => (1 - ∏ r : Fin R, AH.b2r (b (ws r))) * (AH.b2r xI - AH.p0 d)) i := by
      unfold emitMean prodChainExp evalEmit emitY0
      simp only [dif_pos (hlt i hi), mul_add, Finset.sum_add_distrib]
    have hconst : prodChainExp d t R (fun _ => wt) (fun _ => AH.p0 d) = AH.p0 d := by
      unfold prodChainExp
      simp_rw [← Finset.sum_mul, sum_indepLaw hν, one_mul]
      rw [AH.statLaw_sum hd t, one_mul]
    rw [h1, hconst, emitMean_mul_centered_zero hMean _ own _ i (hlt i hi) hd, add_zero]
  -- `emitMean` of `emitRvec`: `dirD, 0, dirE, 0, 0, 0`.
  have hRvec_mean := emitRvec_mean_local hd hMean P Qd w ρ wt hν b bt ε Y' hlt
  -- Amplitude bound `|emitRvec a i xI ws| ≤ emitBound R`.
  have hRvec_bd : ∀ a : Fin 6, ∀ i ∈ Y', ∀ (xI : Bool) (ws : Fin R → Fin N),
      |emitRvec P Qd w ρ b bt ε a i xI ws| ≤ emitBound R :=
    fun a i hi xI ws =>
      emitRvec_bound_local hd hR1 hWin P Qd w ρ b bt hε0p hεhalf hbt_err a i
        (hdir_le i (hY'ord hi)).1 (hdir_le i (hY'ord hi)).2 xI ws
  -- Verify `S15At`.
  have hS15 : S15At Y' (fun i => SCSparse.gradLog F i (SCSparse.cl u)) (SCForest.NMat H X d par)
      (fun a i => emitMean d t R (fun _ => wt) own (emitRvec P Qd w ρ b bt ε a) i) C15 Aω := by
    have hCA0 : 0 ≤ C15 * Aω := mul_nonneg hC15 (by linarith)
    have hmean0 : ∀ i ∈ Y', emitMean d t R (fun _ => wt) own (emitRvec P Qd w ρ b bt ε 0) i =
        SCInterp.dirD P Qd w ρ i := fun i hi => hRvec_mean 0 i hi
    have hmean2 : ∀ i ∈ Y', emitMean d t R (fun _ => wt) own (emitRvec P Qd w ρ b bt ε 2) i =
        SCInterp.dirE P Qd w ρ i := fun i hi => hRvec_mean 2 i hi
    have hmean_zero : ∀ a : Fin 6, a ≠ 0 → a ≠ 2 →
        ∀ i ∈ Y', emitMean d t R (fun _ => wt) own (emitRvec P Qd w ρ b bt ε a) i = 0 := by
      intro a ha0 ha2 i hi
      have hm := hRvec_mean a i hi
      fin_cases a
      · exact absurd rfl ha0
      · exact hm
      · exact absurd rfl ha2
      · exact hm
      · exact hm
      · exact hm
    refine ⟨fun a => ?_, fun a b' => ?_⟩
    · dsimp only
      by_cases ha0 : a = 0
      · subst ha0
        rw [Finset.sum_congr rfl fun i hi => by rw [hmean0 i hi]]
        exact hDlin
      · by_cases ha2 : a = 2
        · subst ha2
          rw [Finset.sum_congr rfl fun i hi => by rw [hmean2 i hi]]
          exact hElin
        · rw [Finset.sum_eq_zero fun i hi => by rw [hmean_zero a ha0 ha2 i hi]; simp]
          simp [hCA0]
    · dsimp only
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hb0 : b' = 0
        · subst hb0
          rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
            rw [hmean0 i hi, hmean0 j hj]]
          exact hDD
        · by_cases hb2 : b' = 2
          · subst hb2
            rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
              rw [hmean0 i hi, hmean2 j hj]]
            exact hDE
          · rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
              rw [hmean_zero b' hb0 hb2 j hj]; simp]
            simp [hCA0]
      · by_cases ha2 : a = 2
        · subst ha2
          by_cases hb0 : b' = 0
          · subst hb0
            rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
              rw [hmean2 i hi, hmean0 j hj]]
            exact hED
          · by_cases hb2 : b' = 2
            · subst hb2
              rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
                rw [hmean2 i hi, hmean2 j hj]]
              exact hEE
            · rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
                rw [hmean_zero b' hb0 hb2 j hj]; simp]
              simp [hCA0]
        · rw [Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
            rw [hmean_zero a ha0 ha2 i hi]; simp]
          simp [hCA0]
  -- Apply `hS17`.
  set η : ℝ := max (max ‖x‖ ‖y‖) ε
  have hη0 : 0 ≤ η := le_trans hε0p.le (le_max_right _ _)
  have hcoeff_bd : ∀ a : Fin 6, ‖emitCoeff x y ε a‖ ≤ η := by
    intro a
    fin_cases a
    · simp [emitCoeff, η]
    · simp [emitCoeff, η]
    · simp [emitCoeff, η]
    · simp [emitCoeff, η]
    · simp [emitCoeff, η, abs_of_pos hε0p]
    · simp [emitCoeff, η, abs_of_pos hε0p]
  have hS17_app := hS17 t V (Fin N) (fun _ => wt) hν Y' F u own
    (SCForest.NMat H X d par) (SCSparse.KMat H X d par 0) (SCSparse.kStar H X d par 0) Aω
    hA1 hMA hRPos hNZ hS5 hlt
    (fun k => (hordDeg_le k).trans (Nat.sub_le d 1))
    (nmat_symm_local H X d par) (abs_nmat_le_kmat_local H X d par) (kmat_nonneg_local H X d par)
    (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hY'X
      (fun j _ _ => kmat_nonneg_local H X d par i j))
    hGrad hKS hLag hu01 (emitY0 d b) (fun i _ xI ws => emitY0_mem_Icc hd b i xI ws) hY0_mean
    (emitRvec P Qd w ρ b bt ε) hRvec_bd hS15 η (emitCoeff x y ε) hη0 hmax_cv hcoeff_bd
  -- Rewrite LHS via `hMA.1` and `evalPert_eq_yTilde`.
  have hLHS : prodChainExp d t R (fun _ => wt) (fun p => ‖F (yTildeFromPair P Qd w ρ bt x y p)‖) =
      prodChainExp d t R (fun _ => wt)
        (fun p => ‖F (evalPert own (emitY0 d b) (emitRvec P Qd w ρ b bt ε) (emitCoeff x y ε) p)‖) := by
    unfold prodChainExp
    refine Finset.sum_congr rfl fun I _ => congrArg _ (Finset.sum_congr rfl fun ξ _ => ?_)
    exact congrArg (fun z : ℂ => indepLaw (fun _ => wt) ξ * ‖z‖)
      (hMA.1 _ _ fun i hi => (evalPert_eq_yTilde P Qd w ρ b bt hε0p x y (I, ξ) i (hlt i hi)).symm)
  -- Rewrite RHS via `hMA.1` and `hPush`.
  have hRHS : prodChainExp d t R (fun _ => wt)
        (fun p => (F (SCSparse.cl (evalEmit own (emitY0 d b) p))).re) =
      binWinExp d t R s (fun I β => (F (SCSparse.cl (y0Bin d P w I β))).re) := by
    unfold prodChainExp binWinExp
    refine Finset.sum_congr rfl fun I _ => congrArg _ ?_
    have hcongr : ∀ ξ : Fin (t + R) → Fin N,
        (F (SCSparse.cl (evalEmit own (emitY0 d b) (I, ξ)))).re =
        (F (SCSparse.cl (y0Bin d P w I (fun q => b (ξ q))))).re := by
      intro ξ
      refine congrArg Complex.re (hMA.1 _ _ fun i hi => ?_)
      have hprod_eq : (∏ r : Fin R, AH.b2r (b (ξ ⟨own i + r.1, by have := hlt i hi; omega⟩))) =
          AH.winB R (AH.boolSeq (fun q => b (ξ q))) (own i) := by
        unfold AH.winB
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hlt_qr : own i + r.1 < t + R := by have := hlt i hi; omega
        simp [AH.boolSeq, hlt_qr, AH.b2r]
      have hlt' : ordOwnerNat P w i < t := hlt i hi
      simp only [SCSparse.cl, evalEmit, emitY0, y0Bin, dif_pos (hlt i hi), dif_pos hlt', winSlice]
      dsimp only [own] at hprod_eq ⊢
      rw [hprod_eq]
    simp_rw [hcongr]
    exact hPush (t + R) N wt b s hwt0 hwt1 hwtb
      (fun β => (F (SCSparse.cl (y0Bin d P w I β))).re)
  rw [hLHS]
  refine hS17_app.trans ?_
  rw [hRHS]
  calc Real.exp (C_17 * η * Aω) *
        binWinExp d t R s (fun I β => (F (SCSparse.cl (y0Bin d P w I β))).re)
      ≤ Real.exp (C_17 * η * Aω) *
          (chainJ H X d P w u Y' D ω ^ (1 - s ^ R) * Real.exp ((CR4 / (R : ℝ) + ηR4) * Aω)) :=
        mul_le_mul_of_nonneg_left hR4 (Real.exp_pos _).le
    _ = chainJ H X d P w u Y' D ω ^ (1 - s ^ R) *
          Real.exp ((CR4 / (R : ℝ) + ηR4 + C_17 * η) * Aω) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

end N
end SCV6
end CritFPTAS
