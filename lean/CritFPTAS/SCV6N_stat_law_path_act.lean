import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `stat_law_path_act`: path Gibbs activity identity (`proof/chain.md:99–101`, `proof/pivots.md:74`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset AH

private lemma lamc_mul_qd_pow_succ {d : ℕ} (hd : 2 ≤ d) :
    lamc d * qd d ^ (d + 1) = AH.pd d := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [pow_succ, ← mul_assoc, lamc_mul_qd_pow hd]
  unfold qd AH.pd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  field_simp

private lemma lamc_mul_qd_pow_eq {d : ℕ} (hd : 2 ≤ d) :
    lamc d * qd d ^ d = AH.pd d / qd d := by
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  rw [eq_div_iff hq, mul_assoc, ← pow_succ]
  exact lamc_mul_qd_pow_succ hd

private lemma nPathNb_cons_succ (t : ℕ) (k : Fin (t + 1)) :
    nPathNb (t + 2) k.succ = nPathNb (t + 1) k + if k = 0 then 1 else 0 := by
  unfold nPathNb
  cases k using Fin.cases with
  | zero => simp; omega
  | succ k' => simp

private lemma stat_law_path_act_aux {d : ℕ} (hd : 2 ≤ d) :
    ∀ (t : ℕ) (a : Fin (t + 1) → Bool),
      (∏ k : Fin t,
          if a ⟨k.1, by omega⟩ && a ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) *
        (∏ k : Fin (t + 1), if a k then lamc d * qd d ^ (d + 1 - nPathNb (t + 1) k) else 1) =
      (qd d)⁻¹ ^ (t + 1) / AH.cstar d * AH.statLaw d (t + 1) a
  | 0, a => by
    have hcs := AH.cstar_mul_eq hd
    have hq : qd d ≠ 0 := (qd_pos hd).ne'
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1p0 : 1 - AH.p0 d ≠ 0 := by linarith [AH.p0_lt_one (d := d) (by omega)]
    have hcs_ne : AH.cstar d ≠ 0 := by intro h; rw [h] at hcs; simp at hcs
    have hinv_cs : (qd d)⁻¹ / AH.cstar d = (1 - AH.p0 d)⁻¹ := by
      field_simp at hcs ⊢; linarith
    have hp0_div : AH.p0 d / (1 - AH.p0 d) = AH.pd d := by
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
      unfold AH.p0 AH.pd
      field_simp
      rw [add_sub_cancel_right, div_self hd0]
    simp only [Nat.zero_add, Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_one]
    rw [Fin.prod_univ_one]
    have hnb : nPathNb 1 0 = 0 := by simp [nPathNb]
    rw [hnb, Nat.sub_zero, hinv_cs]
    simp only [AH.statLaw, Finset.univ_eq_empty, Finset.prod_empty, mul_one, AH.chainInit]
    cases a 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (inv_mul_cancel₀ h1p0).symm
    · simp only [↓reduceIte, lamc_mul_qd_pow_succ hd]
      rw [← div_eq_inv_mul, hp0_div]
  | t + 1, a => by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hq : qd d ≠ 0 := (qd_pos hd).ne'
    have h1p0 : 1 - AH.p0 d ≠ 0 := by linarith [AH.p0_lt_one (d := d) (by omega)]
    have hp0_ne : AH.p0 d ≠ 0 := (AH.p0_pos d).ne'
    have hp0_eq : AH.p0 d = AH.pd d * (1 - AH.p0 d) := by
      unfold AH.p0 AH.pd; field_simp; ring
    set x : Bool := a 0
    set a' : Fin (t + 1) → Bool := fun k => a k.succ
    have ha_cons : a = Fin.cons x a' := by
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ k' => rfl
    have hih := stat_law_path_act_aux hd t a'
    -- Split the edge product at `k = 0`.
    have hedge : (∏ k : Fin (t + 1),
          if a ⟨k.1, by omega⟩ && a ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) =
        (if x && a' 0 then (0 : ℝ) else 1) *
          (∏ k : Fin t, if a' ⟨k.1, by omega⟩ && a' ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) := by
      rw [Fin.prod_univ_succ]
      congr 1
    -- Split the vertex activity product at `k = 0`, and adjust `k = 1` (`a' 0`) by `q⁻¹`.
    have hact : (∏ k : Fin (t + 2),
          if a k then lamc d * qd d ^ (d + 1 - nPathNb (t + 2) k) else 1) =
        (if x then lamc d * qd d ^ d else 1) * (if a' 0 then (qd d)⁻¹ else 1) *
          (∏ k : Fin (t + 1),
            if a' k then lamc d * qd d ^ (d + 1 - nPathNb (t + 1) k) else 1) := by
      rw [Fin.prod_univ_succ]
      have hnb0 : nPathNb (t + 2) 0 = 1 := by simp [nPathNb]
      rw [hnb0, Nat.add_sub_cancel]
      have htail : (∏ k : Fin (t + 1),
            if a k.succ then lamc d * qd d ^ (d + 1 - nPathNb (t + 2) k.succ) else 1) =
          (if a' 0 then (qd d)⁻¹ else 1) *
            (∏ k : Fin (t + 1),
              if a' k then lamc d * qd d ^ (d + 1 - nPathNb (t + 1) k) else 1) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        have hrest : ∀ k : Fin t, nPathNb (t + 2) k.succ.succ = nPathNb (t + 1) k.succ := fun k => by
          rw [nPathNb_cons_succ]; simp
        have h0 : nPathNb (t + 2) (0 : Fin (t + 1)).succ = nPathNb (t + 1) 0 + 1 := by
          rw [nPathNb_cons_succ]; simp
        have h0_le : nPathNb (t + 1) 0 + 1 ≤ d + 1 := by
          unfold nPathNb; split_ifs <;> omega
        rw [Finset.prod_congr rfl (fun k _ => by rw [hrest k])]
        rw [← mul_assoc]
        congr 1
        rw [h0]
        show (if a' 0 then lamc d * qd d ^ (d + 1 - (nPathNb (t + 1) 0 + 1)) else 1) =
          (if a' 0 then (qd d)⁻¹ else 1) *
            (if a' 0 then lamc d * qd d ^ (d + 1 - nPathNb (t + 1) 0) else 1)
        cases a' 0
        · simp
        · simp only [↓reduceIte]
          have hsub : d + 1 - nPathNb (t + 1) 0 = (d + 1 - (nPathNb (t + 1) 0 + 1)) + 1 := by omega
          rw [hsub, pow_succ]
          field_simp
      rw [htail]; ring
    rw [hedge, hact]
    have hrearr : ((if x && a' 0 then (0 : ℝ) else 1) *
          ∏ k : Fin t, if a' ⟨k.1, by omega⟩ && a' ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) *
        ((if x then lamc d * qd d ^ d else 1) * (if a' 0 then (qd d)⁻¹ else 1) *
          ∏ k : Fin (t + 1), if a' k then lamc d * qd d ^ (d + 1 - nPathNb (t + 1) k) else 1) =
        ((if x && a' 0 then (0 : ℝ) else 1) * (if x then lamc d * qd d ^ d else 1) *
          (if a' 0 then (qd d)⁻¹ else 1)) *
        ((∏ k : Fin t, if a' ⟨k.1, by omega⟩ && a' ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) *
          ∏ k : Fin (t + 1), if a' k then lamc d * qd d ^ (d + 1 - nPathNb (t + 1) k) else 1) := by
      ring
    rw [hrearr, hih, ha_cons, AH.statLaw_cons]
    have hstat_a' : AH.statLaw d (t + 1) a' =
        AH.chainInit d (a' 0) * ∏ k : Fin t, AH.chainTrans d (a' k.castSucc) (a' k.succ) := by
      rfl
    rw [hstat_a']
    -- Factor out `(qd d)⁻¹ ^ (t + 1) / cstar d * ∏ tail`.
    have hstep : ((if x && a' 0 then (0 : ℝ) else 1) * (if x then lamc d * qd d ^ d else 1) *
          (if a' 0 then (qd d)⁻¹ else 1)) * AH.chainInit d (a' 0) =
        (qd d)⁻¹ * (AH.chainInit d x * AH.chainTrans d x (a' 0)) := by
      rw [lamc_mul_qd_pow_eq hd]
      cases x <;> cases a' 0 <;>
        simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          AH.chainInit, AH.chainTrans]
      · field_simp
      · field_simp; linarith [hp0_eq]
      · field_simp; linarith [hp0_eq]
      · ring
    calc ((if x && a' 0 then (0 : ℝ) else 1) * (if x then lamc d * qd d ^ d else 1) *
            (if a' 0 then (qd d)⁻¹ else 1)) *
          ((qd d)⁻¹ ^ (t + 1) / AH.cstar d *
            (AH.chainInit d (a' 0) * ∏ k : Fin t, AH.chainTrans d (a' k.castSucc) (a' k.succ)))
        = (((if x && a' 0 then (0 : ℝ) else 1) * (if x then lamc d * qd d ^ d else 1) *
            (if a' 0 then (qd d)⁻¹ else 1)) * AH.chainInit d (a' 0)) *
          ((qd d)⁻¹ ^ (t + 1) / AH.cstar d *
            ∏ k : Fin t, AH.chainTrans d (a' k.castSucc) (a' k.succ)) := by ring
      _ = ((qd d)⁻¹ * (AH.chainInit d x * AH.chainTrans d x (a' 0))) *
          ((qd d)⁻¹ ^ (t + 1) / AH.cstar d *
            ∏ k : Fin t, AH.chainTrans d (a' k.castSucc) (a' k.succ)) := by rw [hstep]
      _ = (qd d)⁻¹ ^ (t + 2) / AH.cstar d *
          (AH.chainInit d x * AH.chainTrans d x (a' 0) *
            ∏ k : Fin t, AH.chainTrans d (a' k.castSucc) (a' k.succ)) := by
          rw [pow_succ]; ring

/-- Exact path Gibbs activity identity `∏ (λ_c q^{d+1−nPathNb})^{a_k} = (q^{−t}/c_*) statLaw` (`proof/chain.md:99–101`, `proof/pivots.md:74`). -/
theorem stat_law_path_act_proof {d : ℕ} (hd : 2 ≤ d) : StatLawPathActStmt d := by
  intro t ht a
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simpa using stat_law_path_act_aux hd t' a

end N
end SCV6
end CritFPTAS
