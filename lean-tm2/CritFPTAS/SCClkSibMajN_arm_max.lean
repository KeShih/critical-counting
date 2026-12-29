import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsN_intW_sq_le

/-!
# SIB-MAJ node `arm_max` ([ARM-MAX]): proof

Frozen statement: `SCClkSibMajNodes.lean:88` (`N.arm_max`), conclusion `ArmMaxStmt d`
(`SCClkSibMajDefs.lean:1967`). Sources: `paper/parts/pathpairs.tex:119-141`, `proof/clocks.md:392-399`.
Reused: `SCClkRows.NP.intW_sq_le`, `rdn_lls_piece_rowsum`, `rdn_lls_piece_sq`,
`rdn_lls_chain_rowsum`, `rdn_lls_chain_nonneg`, `rdn_lls_ch_good`, `rdn_lls_kappa_good`,
`rdn_lls_good_valid`, `rdn_lls_piece_nonneg`, `rdn_lls_paths_to_IRT`, `rd_gridT_nonneg`,
`rd_gridT_le`, `SCClock.ClockData.length_of_mem_recs`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

private lemma am_lt_two_mul_dyScale (m : ℕ) : m < 2 * dyScale m := by
  unfold dyScale
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  rwa [pow_succ'] at h

private lemma am_dyScale_le_self {m : ℕ} (hm : 1 ≤ m) : dyScale m ≤ m :=
  Nat.pow_log_le_self 2 (by omega)

private lemma am_card_filter_dyScale (N s : ℕ) :
    ((range N).filter (fun m => dyScale m = s)).card ≤ 2 * s := by
  calc ((range N).filter (fun m => dyScale m = s)).card
      ≤ (range (2 * s)).card := card_le_card (fun m hm => by
        rw [mem_filter] at hm
        rw [mem_range, ← hm.2]
        exact am_lt_two_mul_dyScale m)
    _ = 2 * s := card_range (2 * s)

private lemma am_factor_sum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {L : List (DescCfg V × ℕ)}
    {M : Finset ℕ} {f : ℕ → V → ℝ} {i : V} {R B : ℝ}
    (hK0 : ∀ w, 0 ≤ rdChainK G d L i w) (hKsum : ∑ w, rdChainK G d L i w ≤ R)
    (hB0 : 0 ≤ B) (hf : ∀ w, ∑ m ∈ M, f m w ≤ B) :
    ∑ m ∈ M, ∑ w, rdChainK G d L i w * f m w ≤ R * B := by
  rw [Finset.sum_comm]
  calc ∑ w, ∑ m ∈ M, rdChainK G d L i w * f m w
      = ∑ w, rdChainK G d L i w * ∑ m ∈ M, f m w :=
        sum_congr rfl fun w _ => (mul_sum _ _ _).symm
    _ ≤ ∑ w, rdChainK G d L i w * B :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hf w) (hK0 w)
    _ = (∑ w, rdChainK G d L i w) * B := (sum_mul _ _ _).symm
    _ ≤ R * B := mul_le_mul_of_nonneg_right hKsum hB0

private lemma filtered_sq_single {V α : Type} [Fintype V]
    (L : V → List (List α)) (f : List α → ℝ) (z : V)
    (Q R : ℕ → Prop) [DecidablePred Q] [DecidablePred R] (h : ∀ n, Q n ↔ R n) :
    (((L z).filter (fun Γ => Q Γ.length)).map f).sum ^ 2 ≤
      ∑ u, (((L u).filter (fun Γ => R Γ.length)).map f).sum ^ 2 := by
  have hf : (fun Γ : List α => decide (Q Γ.length)) = (fun Γ => decide (R Γ.length)) := by
    funext Γ
    simp only [h]
  rw [hf]
  exact Finset.single_le_sum (f := fun u => (((L u).filter
    (fun Γ => R Γ.length)).map f).sum ^ 2) (fun _ _ => sq_nonneg _) (mem_univ z)

private lemma am_blockInt_ge_sq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (κ : DescCfg V) (w z : V) (k₀ : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ n, Q n ↔ 2 ^ k₀ ≤ n ∧ n < 2 ^ (k₀ + 1)) :
    ((((SCGen.opaths κ.ord κ.T w z).filter (fun Γ => Q Γ.length)).map
      (intW G d (bDisc κ.b κ.τ))).sum) ^ 2 ≤ blockInt G d κ w k₀ := by
  exact filtered_sq_single (SCGen.opaths κ.ord κ.T w) (intW G d (bDisc κ.b κ.τ)) z
    Q (fun n => 2 ^ k₀ ≤ n ∧ n < 2 ^ (k₀ + 1)) hQ

/-- [ARM-MAX] `pathpairs.tex:119-141`; `clocks.md:392-399`. -/
theorem arm_max_proof {d : ℕ} (hd : 2 ≤ d) : ArmMaxStmt d := by
  classical
  obtain ⟨cI, CI, hcI, hCI, hI⟩ := SCClkRows.NP.intW_sq_le hd
  set c : ℝ := cI / 2 with hcdef
  set C₀ : ℝ := Real.sqrt (2 * CI) with hC₀def
  set C : ℝ := max 1 (2 * C₀ * Real.exp c) with hCdef
  have hc : 0 < c := half_pos hcI
  have h1C : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans h1C
  have hC₀0 : 0 ≤ C₀ := Real.sqrt_nonneg _
  have h2C : 2 * C₀ * Real.exp c ≤ C := le_max_right _ _
  have hC₀C : C₀ ≤ C := by
    have he1 : 1 ≤ Real.exp c := Real.one_le_exp hc.le
    calc C₀ = 1 * C₀ := (one_mul C₀).symm
      _ ≤ (2 * Real.exp c) * C₀ := mul_le_mul_of_nonneg_right (by linarith) hC₀0
      _ = 2 * C₀ * Real.exp c := by ring
      _ ≤ C := h2C
  refine ⟨c, C, hc, hC0, ?_⟩
  intro V _ _ G _ hdeg T b hb δ hδ0 hδ1 j k hk σ s r hr keep i z
  set M := (range (Fintype.card V + 1)).filter (fun m => dyScale m = s) with hMdef
  set κ := rdKappa G T b δ j (rdOrd G) r with hκdef
  set t := SCClock.gridT (epsJ δ (j + 1)) k with htdef
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have hκτ : κ.τ = t := by
    change SCClock.gridT (epsJ δ (j + 1)) r.length = t
    rw [hlen]
  have ht0 : 0 ≤ t := rd_gridT_nonneg hδ0 j k
  have ht1 : t ≤ 1 := (rd_gridT_le hδ0 j k hk).trans hδ1
  have hmin : min κ.τ 1 = t := by rw [hκτ, min_eq_left ht1]
  have hκgood : RdnLGood G d κ := rdn_lls_kappa_good hb hδ0 r
  have hchgood := rdn_lls_ch_good (G := G) (T := T) (b := b) (j := j) hb hδ0 r σ
  have hK0 : ∀ w, 0 ≤ rdChainK G d (rdnLCh G T b δ j r σ) i w := fun w =>
    rdn_lls_chain_nonneg _ hchgood i w
  have hKsum : ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) i w ≤ C₀ ^ σ.length := by
    have h := rdn_lls_chain_rowsum hC₀0 (rdnLCh G T b δ j r σ) hchgood
      (fun q hq y => rdn_lls_piece_rowsum (by omega) hdeg hcI hCI (hI V G hdeg)
        (hchgood q hq) q.2 y) i
    unfold rdnLCh at h ⊢
    rwa [List.length_map] at h
  have hCpow : C₀ ^ σ.length ≤ C ^ σ.length := pow_le_pow_left₀ hC₀0 hC₀C σ.length
  constructor
  · -- General bound: `≤ C^{|σ|+1} e^{-c t s} s`.
    set B₁ : ℝ := 2 * C₀ * Real.exp c * Real.exp (-(c * t * s)) * s
    have hB₁0 : 0 ≤ B₁ := by positivity
    have hmain₁ : ∀ w, ∑ m ∈ M, (if keep m w then rdIntRowT G d κ m w z else 0) ≤ B₁ := by
      intro w
      have hterm : ∀ m ∈ M, (if keep m w then rdIntRowT G d κ m w z else 0) ≤
          C₀ * Real.exp c * Real.exp (-(c * t * s)) := by
        intro m hm
        have hms : dyScale m = s := (mem_filter.mp hm).2
        have hir0 : 0 ≤ rdIntRowT G d κ m w z := rdn_lls_piece_nonneg hκgood m w z
        have hif : (if keep m w then rdIntRowT G d κ m w z else 0) ≤ rdIntRowT G d κ m w z := by
          split_ifs
          · exact le_rfl
          · exact hir0
        have hsq := rdn_lls_piece_sq (by omega) hdeg hCI (hI V G hdeg) hκgood m w
        have hptsq : rdIntRowT G d κ m w z ^ 2 ≤ (C₀ * Real.exp (-(c * t * m))) ^ 2 := by
          calc rdIntRowT G d κ m w z ^ 2
              ≤ ∑ z', rdIntRowT G d κ m w z' ^ 2 :=
                Finset.single_le_sum (fun z' _ => sq_nonneg _) (mem_univ z)
            _ ≤ 2 * CI * Real.exp (-(cI * min κ.τ 1 * m)) := hsq
            _ = (C₀ * Real.exp (-(c * t * m))) ^ 2 := by
                rw [hmin, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * CI),
                  ← Real.exp_nat_mul]
                congr 2; rw [hcdef]; push_cast; ring
        have hpt : rdIntRowT G d κ m w z ≤ C₀ * Real.exp (-(c * t * m)) := by
          calc rdIntRowT G d κ m w z
              = Real.sqrt (rdIntRowT G d κ m w z ^ 2) := (Real.sqrt_sq hir0).symm
            _ ≤ Real.sqrt ((C₀ * Real.exp (-(c * t * m))) ^ 2) := Real.sqrt_le_sqrt hptsq
            _ = C₀ * Real.exp (-(c * t * m)) := Real.sqrt_sq (by positivity)
        have hexp : Real.exp (-(c * t * m)) ≤ Real.exp c * Real.exp (-(c * t * s)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          by_cases hm0 : m = 0
          · have hs1 : s = 1 := by rw [← hms, hm0]; rfl
            rw [hm0, hs1]; push_cast; nlinarith
          · have hsm : (s : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (hms ▸ am_dyScale_le_self (by omega))
            nlinarith [mul_nonneg hc.le ht0]
        calc (if keep m w then rdIntRowT G d κ m w z else 0)
            ≤ rdIntRowT G d κ m w z := hif
          _ ≤ C₀ * Real.exp (-(c * t * m)) := hpt
          _ ≤ C₀ * (Real.exp c * Real.exp (-(c * t * s))) :=
              mul_le_mul_of_nonneg_left hexp hC₀0
          _ = C₀ * Real.exp c * Real.exp (-(c * t * s)) := by ring
      calc ∑ m ∈ M, (if keep m w then rdIntRowT G d κ m w z else 0)
          ≤ ∑ _m ∈ M, (C₀ * Real.exp c * Real.exp (-(c * t * s))) := sum_le_sum hterm
        _ = (M.card : ℝ) * (C₀ * Real.exp c * Real.exp (-(c * t * s))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * s : ℝ) * (C₀ * Real.exp c * Real.exp (-(c * t * s))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast am_card_filter_dyScale (Fintype.card V + 1) s
        _ = B₁ := by ring
    refine (am_factor_sum hK0 hKsum hB₁0 hmain₁).trans ?_
    calc C₀ ^ σ.length * B₁
        = C₀ ^ σ.length * (2 * C₀ * Real.exp c) * (Real.exp (-(c * t * s)) * s) := by ring
      _ ≤ C ^ σ.length * C * (Real.exp (-(c * t * s)) * s) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hCpow h2C (by positivity) (pow_nonneg hC0 _)
      _ = C ^ (σ.length + 1) * Real.exp (-(c * t * s)) * s := by rw [pow_succ]; ring
  · -- Small-row bound: `≤ C^{|σ|+1} √CJ e^{-(c'/2) t s} s^{-J}`.
    intro A M' CJ c' J hCJ hc' hblk hkeep
    set B₂ : ℝ := Real.sqrt CJ * Real.exp (-(c' / 2 * t * s)) * (s : ℝ) ^ (-J)
    have hB₂0 : 0 ≤ B₂ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (Nat.cast_nonneg s) _)
    have hmain₂ : ∀ w, ∑ m ∈ M, (if keep m w then rdIntRowT G d κ m w z else 0) ≤ B₂ := by
      intro w
      by_cases hex : w ∈ κ.T ∧ ∃ m ∈ M, keep m w
      · obtain ⟨hw, m₀, hm₀M, hm₀k⟩ := hex
        set k₀ := Nat.log 2 m₀
        have hs2 : s = 2 ^ k₀ := (mem_filter.mp hm₀M).2.symm
        have hsR : (s : ℝ) = (2 : ℝ) ^ k₀ := by rw [hs2]; push_cast; rfl
        have hspos : (0 : ℝ) < s := by rw [hsR]; positivity
        have hnotlarge : ¬ IsLargeRow G d A M' k₀ w := (hkeep m₀ w hm₀k).2
        set Q : ℕ → Prop := fun m => 2 ^ k₀ ≤ m ∧ m < 2 ^ (k₀ + 1)
        set Sw : ℝ := ∑ m ∈ M, (if keep m w then rdIntRowT G d κ m w z else 0)
        have hSw0 : 0 ≤ Sw := sum_nonneg fun m _ => by
          split_ifs
          · exact rdn_lls_piece_nonneg hκgood m w z
          · exact le_rfl
        have hSw_le_sum : Sw ≤ ∑ m ∈ range (Fintype.card V + 1),
            if Q m then rdIntRowT G d κ m w z else 0 := by
          unfold Sw
          rw [hMdef, sum_filter]
          refine sum_le_sum fun m _ => ?_
          by_cases h1 : dyScale m = s
          · rw [if_pos h1]
            by_cases h2 : keep m w
            · rw [if_pos h2]
              have hm1 : 1 ≤ m := (hkeep m w h2).1
              have hQm : Q m := by
                refine ⟨?_, ?_⟩
                · rw [← hs2, ← h1]; exact am_dyScale_le_self hm1
                · rw [pow_succ', ← hs2, ← h1]; exact am_lt_two_mul_dyScale m
              rw [if_pos hQm]
            · rw [if_neg h2]
              split_ifs
              · exact rdn_lls_piece_nonneg hκgood m w z
              · exact le_rfl
          · rw [if_neg h1]
            split_ifs
            · exact rdn_lls_piece_nonneg hκgood m w z
            · exact le_rfl
        have hpaths := rdn_lls_paths_to_IRT (G := G) (T := T) (b := b) (δ := δ) (d := d) j r Q hw z
        have hSw_le_Bz : Sw ≤ (((SCGen.opaths κ.ord κ.T w z).filter (fun Γ => Q Γ.length)).map
            (intW G d (bDisc κ.b κ.τ))).sum := hSw_le_sum.trans (le_of_eq hpaths.symm)
        have hBz_sq := am_blockInt_ge_sq (G := G) (d := d) κ w z k₀ Q (fun _ => Iff.rfl)
        have hblk_w := hblk κ w (rdn_lls_good_valid hκgood hw) k₀ hnotlarge
        have hB₂_sq : CJ * Real.exp (-(c' * min κ.τ 1 * 2 ^ k₀)) * ((2 : ℝ) ^ k₀) ^ (-(2 * J)) =
            B₂ ^ 2 := by
          rw [hmin, ← hsR]
          have hpow : ((s : ℝ) ^ (-J)) ^ 2 = (s : ℝ) ^ (-(2 * J)) := by
            rw [sq, ← Real.rpow_add hspos]; congr 1; ring
          have hexp : Real.exp (-(c' / 2 * t * s)) ^ 2 = Real.exp (-(c' * t * s)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          calc CJ * Real.exp (-(c' * t * s)) * (s : ℝ) ^ (-(2 * J))
              = Real.sqrt CJ ^ 2 * Real.exp (-(c' / 2 * t * s)) ^ 2 * ((s : ℝ) ^ (-J)) ^ 2 := by
                rw [Real.sq_sqrt hCJ, hexp, hpow]
            _ = B₂ ^ 2 := by ring
        have hSw_sq : Sw ^ 2 ≤ B₂ ^ 2 :=
          (pow_le_pow_left₀ hSw0 hSw_le_Bz 2).trans (hBz_sq.trans (hblk_w.trans (le_of_eq hB₂_sq)))
        calc Sw = Real.sqrt (Sw ^ 2) := (Real.sqrt_sq hSw0).symm
          _ ≤ Real.sqrt (B₂ ^ 2) := Real.sqrt_le_sqrt hSw_sq
          _ = B₂ := Real.sqrt_sq hB₂0
      · have hzero : ∀ m ∈ M, (if keep m w then rdIntRowT G d κ m w z else 0) = 0 := by
          intro m hm
          by_cases hkm : keep m w
          · have hnw : w ∉ κ.T := fun hw => hex ⟨hw, m, hm, hkm⟩
            rw [if_pos hkm]
            unfold rdIntRowT
            rw [if_neg hnw]
          · rw [if_neg hkm]
        rw [sum_eq_zero hzero]
        exact hB₂0
    refine (am_factor_sum hK0 hKsum hB₂0 hmain₂).trans ?_
    calc C₀ ^ σ.length * B₂
        ≤ C ^ σ.length * B₂ := mul_le_mul_of_nonneg_right hCpow hB₂0
      _ = C ^ σ.length * 1 * B₂ := by ring
      _ ≤ C ^ σ.length * C * B₂ := by
          refine mul_le_mul_of_nonneg_right ?_ hB₂0
          exact mul_le_mul_of_nonneg_left h1C (pow_nonneg hC0 _)
      _ = C ^ (σ.length + 1) * Real.sqrt CJ *
            Real.exp (-(c' / 2 * t * s)) * (s : ℝ) ^ (-J) := by rw [pow_succ]; ring

end N
end SM
end SCClkSib
end CritFPTAS
