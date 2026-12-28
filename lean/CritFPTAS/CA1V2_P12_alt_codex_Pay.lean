import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12_alt_codex_Stage
import CritFPTAS.CA1V2_P12_alt_codex_Sum

/-! # P12. Paying for recipes, slots and stages

The first degree of each word uses its two powers of the stage base.
A preceding D word has no final stage to pay for. The terminal uses
the cubic interval allowance for the slots and its final stage.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

private def rawPrice (d : ℕ) : ℝ := 15 * (4 * (d:ℝ) + 1) * 6

private theorem stage_cube (hd : 2 ≤ d) : 2 * (d:ℝ)^2 * (d+2) ≤ stageBase d :=
  (le_mul_of_one_le_right (by positivity) (le_max_left _ _)).trans (stage_floor hd)

private theorem raw_le (hd : 2 ≤ d) : rawPrice d ≤ 405 * d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold rawPrice
  linarith

private theorem d_word (hd : 2 ≤ d) : rawPrice d ≤ stageBase d ^ 2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 16 * (d:ℝ) ≤ stageBase d := by
    refine le_trans ?_ (stage_cube hd)
    have ht : 8 ≤ (d:ℝ)*(d+2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) d)]
  nlinarith [pow_le_pow_left₀ (by positivity) hs 2,raw_le hd]

private theorem terminal (hd : 2 ≤ d) (m : ℕ) (hm : 297 ≤ m) :
    (d:ℝ)^3 * rawPrice d * stagePrice d ≤
      4 * d * (1 + (m:ℝ))^3 * stageBase d ^ 2 := by
  have hm' : (297:ℝ) ≤ m := by exact_mod_cast hm
  have hc : (298:ℝ)^3 ≤ (1 + (m:ℝ))^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 2 * (d:ℝ)^3 ≤ stageBase d := by
    exact le_trans (by nlinarith) (stage_cube hd)
  have hs0 : 0 ≤ stageBase d := zero_le_one.trans (le_max_left _ _)
  have h₁ := mul_le_mul_of_nonneg_left (raw_le hd) (by positivity : 0 ≤ (d:ℝ)^3)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hc hs (by positivity) (by positivity))
    (by positivity : 0 ≤ 4 * (d:ℝ))
  have ht : (d:ℝ)^3 * rawPrice d * 2048 ≤ 4 * d * (1 + (m:ℝ))^3 * stageBase d := by
    linarith only [h₁,h₂,pow_nonneg (Nat.cast_nonneg (α:=ℝ) d) 4]
  rw [stagePrice,← mul_assoc, sq (stageBase d),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht hs0

private theorem extra (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    rawPrice d * gapPrice (D0.gap d (D0.small hd ε)) * stagePrice d ^ 2 ≤
      wordBase hd ε * stageBase d ^ 2 := by
  let g := D0.gap d (D0.small hd ε)
  have hn : rawPrice d * gapPrice g * 2048^2 ≤ wordBase hd ε := by
    refine le_trans ?_ (wordBase_large hd ε h)
    change _ ≤ 2^90 * ((g:ℝ)+2) * d
    have h₁ := mul_le_mul_of_nonneg_right (raw_le hd) (by positivity : 0 ≤ (g:ℝ)+3)
    unfold gapPrice
    linarith only [h₁,Nat.cast_nonneg (α:=ℝ) d,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) g)]
  rw [stagePrice,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)

theorem table_eq {k l G : ℕ} {z : Profile d} (hz : z ∈ profiles hd ε h k l G) :
    z.1+1 ≤ k ∧ priceTable hd ε z =
      ((2:ℝ)^d)^k * (wordBase hd ε ^ (k-(z.1+1)) * stageBase d ^ (2*k) * thetaW d ^ l) := by
  obtain ⟨r,kk,ll,gg,zz⟩ := z
  simp only [profiles,mem_sigma] at hz
  obtain ⟨hr,hk,_,_,hz⟩ := hz
  split at hz
  · rename_i hsum
    obtain ⟨hk',hl',_⟩ := hsum
    have hr' := mem_range.mp hr
    refine ⟨hr',?_⟩
    have hg : 2 ≤ D0.gap d (D0.small hd ε) :=
      (show 2 ≤ 6 by decide).trans (le_max_left _ _)
    have hw : 0 ≤ wordBase hd ε := le_trans (by positivity) (wordBase_large hd ε h)
    have hs : 0 ≤ stageBase d := zero_le_one.trans (le_max_left _ _)
    have hθ := thetaW_pos hd
    have hy (i : Fin (r+1)) : |weight hd ε (zz i)| =
        wordBase hd ε ^ (kk i - 1) * stageBase d ^ (2*kk i) * thetaW d ^ ll i := by
      have hdsc := Fintype.mem_piFinset.mp hz i
      obtain ⟨hi,hj,_⟩ := descSet_counters hg ((describes hd ε h).mp hdsc)
      rw [weight,hi,hj,abs_of_nonneg (by positivity)]
    have he : (∑ i, (kk i - 1)) = k - (r+1) := by
      have hi : ∀ i, 1 ≤ kk i := fun i => (mem_Ico.mp (Fintype.mem_piFinset.mp hk i)).1
      have hsum : (∑ i, ((kk i - 1) + 1)) = k := by
        simpa only [Nat.sub_add_cancel (hi _)] using hk'
      rw [sum_add_distrib] at hsum
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hsum
      omega
    simp only [priceTable,hy,prod_mul_distrib,prod_pow_eq_pow_sum,he,← mul_sum,hk',hl']
  · contradiction


theorem pay (Q : Quadrature d m) {k l G a : ℕ} {z : Profile d} (hz : z ∈ profiles hd ε h k l G)
    (ha : (plan hd Q ε h).block.g ≤ a) :
    (d:ℝ)^3 * routeCount hd Q ε h k z *
        (2 ^ k * scale d k (2*(k-(z.1+1))+1) l) ≤
      4 * (d:ℝ) * (1 + a)^3 * priceTable hd ε z := by
  have ha' : 297 ≤ a := by
    refine le_trans ?_ ha
    change 297 ≤ D0.gap d (D0.small hd ε)
    unfold D0.gap D0.buffer D0.disp D0.last Probe2Layout.Blast D0.len
    omega
  obtain ⟨hr,he⟩ := table_eq hd ε h hz
  rw [he]
  let g := D0.gap d (D0.small hd ε)
  let j := k-(z.1+1)
  have hk : k = 1 + z.1 + j := by omega
  have hw : 0 ≤ wordBase hd ε := le_trans (by positivity) (wordBase_large hd ε h)
  have hs : 0 ≤ stageBase d := zero_le_one.trans (le_max_left _ _)
  have hθ := thetaW_pos hd
  have hb : 0 ≤ rawPrice d := by unfold rawPrice; positivity
  have hg : 0 ≤ gapPrice g := by unfold gapPrice; positivity
  have hp := stagePrice_one d
  calc
    _ = ((d:ℝ)^3 * rawPrice d * stagePrice d) *
          rawPrice d ^ z.1 * (rawPrice d * gapPrice g * stagePrice d ^ 2) ^ j *
          (((2:ℝ)^d)^k * thetaW d ^ l) := by
      change (d:ℝ)^3 * (recipeBase d ^ k * gapPrice g ^ j) *
        (2 ^ k * scale d k (2*j+1) l) = _
      have hprice : recipeBase d ^ k * 2 ^ k * 3 ^ k = rawPrice d ^ k * (2 ^ d) ^ k := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        unfold recipeBase rawPrice
        ring
      unfold scale
      calc
        _ = (d:ℝ)^3 * (recipeBase d ^ k * 2 ^ k * 3 ^ k) *
            gapPrice g ^ j * stagePrice d ^ (2*j+1) * thetaW d ^ l := by ring
        _ = _ := by
          rw [hprice,hk]
          simp only [pow_add,mul_pow,pow_mul,pow_one]
          ring
    _ ≤ (4 * (d:ℝ) * (1 + a)^3 * stageBase d ^ 2) *
          (stageBase d ^ 2) ^ z.1 * (wordBase hd ε * stageBase d ^ 2) ^ j *
          (((2:ℝ)^d)^k * thetaW d ^ l) := by
      have hp' : 0 ≤ stagePrice d := zero_le_one.trans hp
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul (terminal hd a ha') (pow_le_pow_left₀ hb (d_word hd) _)
          (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity : 0 ≤ rawPrice d * gapPrice g * stagePrice d ^ 2)
          (extra hd ε h) _) (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      change _ = 4 * (d:ℝ) * (1 + a)^3 *
        (((2:ℝ)^d)^k * (wordBase hd ε ^ j * stageBase d ^ (2*k) * thetaW d ^ l))
      rw [hk]
      simp only [pow_add,mul_pow,pow_mul,pow_one]
      ring

end CritFPTAS.CA1V2J.P12.altCodex
end
