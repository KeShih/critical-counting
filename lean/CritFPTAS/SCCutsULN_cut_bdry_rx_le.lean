import CritFPTAS.SCCutsULDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCTransportFinal

/-!
# CUTS-UL node `cut_bdry_rx_le` (proved leaf node)

Proves `CutBdryRxStmt d` (`proof/cuts.md:138`): if `flipDiff μ (Mrow μ a x T) z σ ≠ 0`, then
`z ∈ bdry d T`, so `dist_G(x, z) ≤ n + Ccut`, and neighbor comparison of `Vc` (`SCTransport.v_bundle`)
gives `1 + rx G d W z ≤ C' * 2 ^ (Nat.log 2 n)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Neighbor comparison iterated along a chain in `G`. -/
private lemma v_le_pow_mul_of_chain {V : Type*} {G : SimpleGraph V} {f : V → ℝ} {C : ℝ}
    (hC : 1 ≤ C) (hf : ∀ u, 0 ≤ f u) (hnbr : ∀ u v, G.Adj u v → f u ≤ C * f v) :
    ∀ (l : List V) (a b : V), l.head? = some a → l.getLast? = some b → l.IsChain G.Adj →
      f a ≤ C ^ (l.length - 1) * f b
  | [], _, _, h1, _, _ => by simp at h1
  | [u], a, b, h1, h2, _ => by
      simp only [List.head?_cons, Option.some.injEq] at h1
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      subst h1; subst h2; simp
  | u :: v :: rest, a, b, h1, h2, hch => by
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      have hlast : (v :: rest).getLast? = some b := by simpa using h2
      have hch' := List.isChain_cons_cons.1 hch
      have ih := v_le_pow_mul_of_chain hC hf hnbr (v :: rest) v b rfl hlast hch'.2
      have hstep := hnbr u v hch'.1
      have hlen : (u :: v :: rest).length - 1 = (v :: rest).length - 1 + 1 := by simp
      rw [hlen, pow_succ']
      calc f u ≤ C * f v := hstep
        _ ≤ C * (C ^ ((v :: rest).length - 1) * f b) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C * C ^ ((v :: rest).length - 1) * f b := by ring

/-- Support scale bound `1 + r_z ≤ C' 2^{⌊log₂ n⌋}` on cut boundary (`proof/cuts.md:138`). -/
theorem cut_bdry_rx_le_proof {d : ℕ} (hd : 2 ≤ d) : CutBdryRxStmt d := by
  intro Ccut
  obtain ⟨Ch, -, hchg⟩ := SCCutsPre.p4_charge hd
  obtain ⟨CV, hCV, Hv⟩ := SCTransport.v_bundle hd Ch
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  set L : ℝ := Real.logb d CV with hLdef
  have hL0 : 0 ≤ L := Real.logb_nonneg hd1 hCV
  set C' : ℝ := 2 * (L + 1) + (Ccut : ℝ) * L + 2 with hC'def
  refine ⟨C', by positivity, ?_⟩
  intro V _ _ G _ hdeg W hW a x pre n Vi T hcut hdep hVi_pos hVi_le hn_eq μ σ z hne
  -- Step 1: `z ∈ bdry d T`
  have hz_bdry : z ∈ SCCutsPre.bdry d T := by
    by_contra hnot
    apply hne
    unfold SCCutsPre.flipDiff
    split_ifs with h
    · have heq : SCCutsPre.Mrow μ a x T (Function.update σ z true) =
          SCCutsPre.Mrow μ a x T (Function.update σ z false) := by
        unfold SCCutsPre.Mrow SCCutsPre.Mcut SCCutsPre.condE
        have hiff : ∀ τ : V → Bool,
            (∀ w ∈ SCCutsPre.bdry d T, τ w = Function.update σ z true w) ↔
            (∀ w ∈ SCCutsPre.bdry d T, τ w = Function.update σ z false w) := fun τ =>
          forall₂_congr fun w hw => by
            have hwz : w ≠ z := fun he => hnot (he ▸ hw)
            simp [Function.update, hwz]
        congr 1 <;> refine Finset.sum_congr rfl fun τ _ => by simp only [hiff τ]
      rw [heq, sub_self]
    · rfl
  obtain ⟨γ, hγP, hγlab⟩ := Finset.mem_image.1 hz_bdry
  -- Step 2: `route d T γ` is a chain from `x` to `z` of length `γ.length + 1 ≤ n + Ccut + 1`
  have hmem := SCCutsPre.route_mem_pfrom hcut γ (Finset.mem_union_right _ hγP)
  obtain ⟨hhead, -, hch⟩ := Walks.mem_pfrom.1 hmem
  have hlast : (SCCutsPre.route d T γ).getLast? = some z := by
    rw [SCCutsPre.route_getLast?, hγlab]
  have hlen : (SCCutsPre.route d T γ).length - 1 = γ.length := by
    rw [SCCutsPre.length_route]; omega
  have hγ_le : γ.length ≤ n + Ccut := hdep.1 γ hγP
  -- Step 3: `Vc x ≤ CV^{γ.length} * Vc z`
  have hVb := Hv V G hdeg (SCCutsPre.cutCharge G d) (hchg V G hdeg).1 (hchg V G hdeg).2.1 W hW
  have hVc_pos : ∀ u, 0 < SCCutsPre.Vc G d W u := fun u => (hVb.1 u).1
  have hVc_le1 : ∀ u, SCCutsPre.Vc G d W u ≤ 1 := fun u => (hVb.1 u).2.1
  have hcmp : SCCutsPre.Vc G d W x ≤ CV ^ γ.length * SCCutsPre.Vc G d W z := by
    rw [← hlen]
    exact v_le_pow_mul_of_chain hCV (fun u => (hVc_pos u).le) hVb.2.2.1 _ x z hhead hlast hch
  -- Step 4: `rx z ≤ ⌈γ.length * L + logb d (1 / Vc x)⌉₊`
  have hrx_x_le : SCCutsPre.rx G d W x ≤ n := by
    rw [hn_eq]
    unfold SCCutsPre.rx SCTransport.rIdx
    exact Nat.ceil_mono (Real.logb_le_logb_of_le hd1 (div_pos one_pos (hVc_pos x))
      (one_div_le_one_div_of_le hVi_pos hVi_le))
  have hlog_z : Real.logb d (1 / SCCutsPre.Vc G d W z) ≤
      (γ.length : ℝ) * L + Real.logb d (1 / SCCutsPre.Vc G d W x) := by
    have h1 : 1 / SCCutsPre.Vc G d W z ≤ CV ^ γ.length * (1 / SCCutsPre.Vc G d W x) := by
      rw [mul_one_div, div_le_div_iff₀ (hVc_pos z) (hVc_pos x)]
      linarith
    have h2 : Real.logb d (1 / SCCutsPre.Vc G d W z) ≤
        Real.logb d (CV ^ γ.length * (1 / SCCutsPre.Vc G d W x)) :=
      Real.logb_le_logb_of_le hd1 (div_pos one_pos (hVc_pos z)) h1
    have hCVpos : 0 < CV := lt_of_lt_of_le zero_lt_one hCV
    rw [Real.logb_mul (pow_pos hCVpos _).ne' (div_pos one_pos (hVc_pos x)).ne', Real.logb_pow] at h2
    exact h2
  have hlog_x_le : Real.logb d (1 / SCCutsPre.Vc G d W x) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hrx_x_le)
  have hlog_z_bd : Real.logb d (1 / SCCutsPre.Vc G d W z) ≤ ((n : ℝ) + Ccut) * L + (n : ℝ) := by
    have hγr : (γ.length : ℝ) ≤ (n : ℝ) + Ccut := by exact_mod_cast hγ_le
    nlinarith
  have hrx_z_bd : (SCCutsPre.rx G d W z : ℝ) ≤ ((n : ℝ) + Ccut) * L + (n : ℝ) + 1 := by
    unfold SCCutsPre.rx SCTransport.rIdx
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.logb d (1 / SCCutsPre.Vc G d W z) from
      Real.logb_nonneg hd1 ((one_le_div (hVc_pos z)).2 (hVc_le1 z)))
    linarith
  -- Step 5: `n ≤ 2 * 2^{Nat.log 2 n}` and `1 ≤ 2^{Nat.log 2 n}`
  have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ Nat.log 2 n := by
    have hnat : n ≤ 2 * 2 ^ Nat.log 2 n := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rw [pow_succ'] at this
      omega
    exact_mod_cast hnat
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.log 2 n := by
    have : 1 ≤ 2 ^ Nat.log 2 n := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  calc 1 + (SCCutsPre.rx G d W z : ℝ)
      ≤ ((n : ℝ) + Ccut) * L + (n : ℝ) + 2 := by linarith
    _ = (L + 1) * (n : ℝ) + ((Ccut : ℝ) * L + 2) * 1 := by ring
    _ ≤ (L + 1) * (2 * (2 : ℝ) ^ Nat.log 2 n) + ((Ccut : ℝ) * L + 2) * (2 : ℝ) ^ Nat.log 2 n := by
        refine add_le_add (mul_le_mul_of_nonneg_left hn_le (by positivity))
          (mul_le_mul_of_nonneg_left h1_le (by positivity))
    _ = C' * (2 : ℝ) ^ Nat.log 2 n := by simp only [hC'def]; ring

end CritFPTAS.SCCutsUL.N
