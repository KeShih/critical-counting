import CritFPTAS.CA1V2_D0
import CritFPTAS.RD12LFinal

/-!
# CA-1 v2, P12. Summing the word and link prices

Use the skeleton sum and the tilts from Probe2A6A4R18.lean:264,548.
The interval loss already spent on the D8 codes is ε/8.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open Finset SC.Words Probe2A6A4
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ)
set_option maxHeartbeats 1200000

def wordPrice (k l : ℕ) : ℝ :=
  (2 ^ d * D0.fibrePrice hd ε ^ 2) ^ k *
    (thetaW d * Real.exp (D0.small hd ε)) ^ l

def linkedPrice (k l g : ℕ) : ℝ :=
  wordPrice hd ε k l *
    (((d : ℝ) - 1) * |D0.proj5 hd ε| * (Real.exp (ε/128) / d) ^ g)

def skeletonPrice (m k l G : ℕ) : ℝ :=
  4 * (d : ℝ) * (1 + m) ^ 3 * skelSum (wordPrice hd ε) (linkedPrice hd ε) k l G

theorem skeleton_le (h : 0 < ε) {m k l G : ℕ} (hk : 1 ≤ k) :
    skeletonPrice hd ε m k l G ≤ (D0.staticPrice hd ε / 2) ^ k *
      Real.exp (7 * ε / 8 * m + ε * (l + (G:ℝ))) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ := by
  let δ := RD12L.rd12Tilt ε
  let tp := RD12L.rd12Tp 3 ε
  let θ := thetaW d
  let A := 2 ^ d * D0.fibrePrice hd ε ^ 2
  let X := θ * Real.exp (D0.small hd ε)
  let B := ((d : ℝ) - 1) * |D0.proj5 hd ε|
  let Y := Real.exp (ε / 128) / d
  let s := Real.exp (-δ)
  let K := 4 * A * (1 + B * s / (1-s)^2)
  let S := skelSum (wordPrice hd ε) (linkedPrice hd ε) k l G
  have ht : 0 ≤ θ := (thetaW_pos hd).le
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
  have ha : 0 ≤ A := by unfold A; positivity
  have hx : 0 ≤ X := by unfold X; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hs : 0 < s := Real.exp_pos _
  have hs' : s < 1 := Real.exp_lt_one_iff.mpr (by unfold δ RD12L.rd12Tilt; linarith)
  have htp : 0 < tp := by unfold tp RD12L.rd12Tp; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hsk : 0 ≤ S := by
    unfold S skelSum
    refine sum_nonneg fun r _ => sum_nonneg fun kk _ => sum_nonneg fun ll _ =>
      sum_nonneg fun gg _ => ?_
    split
    · exact mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hx _))
        (prod_nonneg fun i _ => mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hx _))
          (mul_nonneg hb (pow_nonneg hy _)))
    · exact le_rfl
  have hsum : S ≤ (1-s)⁻¹ * K ^ k * (X/s) ^ l * (Y/s) ^ G :=
    skelSum_le ha hx hb hy hs hs' (wordPrice hd ε) (linkedPrice hd ε)
      (fun _ _ _ => ⟨mul_nonneg (pow_nonneg ha _) (pow_nonneg hx _),le_rfl⟩)
      (fun _ _ _ _ _ => ⟨mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hx _))
        (mul_nonneg hb (pow_nonneg hy _)),le_rfl⟩) k l G
  have hXl : (X/s) ^ l ≤ θ ^ l * Real.exp (ε * l) := by
    unfold X s
    rw [mul_div_assoc,← Real.exp_sub,sub_neg_eq_add,mul_pow,← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    unfold δ RD12L.rd12Tilt
    nlinarith [mul_le_mul_of_nonneg_left (D0.small_le hd h) (Nat.cast_nonneg (α:=ℝ) l),
      Nat.cast_nonneg (α:=ℝ) l]
  have hYG : (Y/s) ^ G ≤ Real.exp (ε * G) * ((d : ℝ) ^ G)⁻¹ := by
    unfold Y s
    rw [div_right_comm,← Real.exp_sub,sub_neg_eq_add,div_pow,← Real.exp_nat_mul,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    unfold δ RD12L.rd12Tilt
    nlinarith [Nat.cast_nonneg (α:=ℝ) G]
  have hm : Real.exp ((3:ℕ) * tp * m) * Real.exp (ε/8 * (1 * m)) ≤ Real.exp (ε * m) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold tp RD12L.rd12Tp
    norm_num
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  let E := Real.exp (ε/8 * (m:ℝ))
  have he : 0 < E := Real.exp_pos _
  have hc := mul_le_mul_of_nonneg_left (poly_le_exp htp 3 m)
    (show 0 ≤ 4 * (d : ℝ) by positivity)
  have htv : E * skeletonPrice hd ε m k l G ≤ 4 * (d:ℝ) * (1+m) ^ 3 *
      ((2 * Real.exp (ε/8 * (1 * m)) * Real.exp (2 * D0.small hd ε) * Real.exp (0 * 0) ^ k) * S) := by
    change E * (_ * S) ≤ _
    rw [one_mul,zero_mul,Real.exp_zero,one_pow,mul_one,mul_left_comm E]
    have h1 : 1 ≤ Real.exp (2 * D0.small hd ε) := Real.one_le_exp (by have := D0.small_pos hd h; positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show E ≤ 2 * E * Real.exp (2 * D0.small hd ε) by nlinarith) hsk) (by positivity)
  have hu := r18_arith (θ:=θ) (εZ:=D0.small hd ε) (Cz:=0) (c:=0) hk hs hs' hK
    (div_nonneg hx hs.le) (div_nonneg hy hs.le) ht (by positivity) (by positivity)
    htp hsk htv hsum hc rfl hXl hYG hm
  apply le_of_mul_le_mul_left _ he
  refine hu.trans (le_of_eq ?_)
  rw [show ε * ((m:ℝ) + l + G) = ε/8 * m + (7 * ε / 8 * m + ε * (l + (G:ℝ))) by ring,
    Real.exp_add]
  simp only [D0.staticPrice,RD12L.rd12C,r18Const,E,K,A,B,s,tp,δ,θ]
  ring


open SC.Phi ConcreteCA1.L

theorem small_one {ε : ℝ} (h : 0 < ε) : D0.small hd ε ≤ 1 :=
  (D0.small_le_early hd h).trans ((min_le_left _ _).trans
    ((min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))))

variable (h : 0 < ε)

def descriptions (k l : ℕ) : Finset (WWord d) :=
  (((D0.words hd ε).choose_spec.2.1 _ (D0.small_pos hd h) (small_one hd h) k l).1.1).toFinset

theorem describes {z : WWord d} {k l : ℕ} :
    z ∈ descriptions hd ε h k l ↔
      z ∈ descSet (D0.gap d (D0.small hd ε)) (D0.span d (D0.small hd ε)) k l :=
  Set.Finite.mem_toFinset _

def wordBase : ℝ := (D0.words hd ε).choose / D0.small hd ε ^ 5

def stageBase (d : ℕ) : ℝ :=
  max 1 (w4C d * ((d:ℝ)+2) * (2 * (d:ℝ)) ^ 2 * KrunT ^ 4)

/-- W3 counts normalized descriptions. The remaining k-1 powers of
the counting constant are available for the internal offsets and raw
source choices which are not encoded by a WWord. -/
def weight (z : WWord d) : ℝ :=
  wordBase hd ε ^ (z.deg - 1) * stageBase d ^ (2*z.deg) * thetaW d ^ z.l

def mass (k l : ℕ) := ∑ z ∈ descriptions hd ε h k l, |weight hd ε z|

theorem mass_le (k l : ℕ) (hk : 1 ≤ k) :
    ((2:ℝ)^d)^k * mass hd ε h k l ≤ wordPrice hd ε k l := by
  have hs := D0.small_pos hd h
  have ha : 0 ≤ wordBase hd ε :=
    div_nonneg (zero_le_one.trans (D0.words hd ε).choose_spec.1) (by positivity)
  have hb : 0 ≤ stageBase d := zero_le_one.trans (le_max_left _ _)
  have hθ := (thetaW_pos hd).le
  have hg : 2 ≤ D0.gap d (D0.small hd ε) :=
    (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hn : ((descriptions hd ε h k l).card:ℝ) ≤
      wordBase hd ε ^ (1+k) * Real.exp (D0.small hd ε * l) := by
    rw [← Set.ncard_coe_finset]
    have he : (descriptions hd ε h k l : Set (WWord d)) =
        descSet (D0.gap d (D0.small hd ε)) (D0.span d (D0.small hd ε)) k l :=
      Set.ext fun _ => describes hd ε h
    rw [he]
    exact ((D0.words hd ε).choose_spec.2.1 _ hs (small_one hd h) k l).1.2
  unfold wordPrice
  rw [mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let b := wordBase hd ε ^ (k-1) * stageBase d ^ (2*k) * thetaW d ^ l
  have hw (z) (hz : z ∈ descriptions hd ε h k l) : |weight hd ε z| = b := by
    obtain ⟨hk',hl',_⟩ := descSet_counters hg ((describes hd ε h).mp hz)
    rw [weight,hk',hl',abs_of_nonneg (by positivity)]
  calc
    mass hd ε h k l = ∑ _ ∈ descriptions hd ε h k l, b := sum_congr rfl hw
    _ = ((descriptions hd ε h k l).card:ℝ) * b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (wordBase hd ε ^ (1+k) * Real.exp (D0.small hd ε * l)) * b :=
      mul_le_mul_of_nonneg_right hn (by dsimp [b]; positivity)
    _ = _ := by
      rw [← pow_mul,show D0.fibrePrice hd ε = wordBase hd ε * stageBase d from rfl,
        mul_pow,mul_pow (thetaW d),← Real.exp_nat_mul,mul_comm (l:ℝ)]
      rw [show wordBase hd ε ^ (2*k) = wordBase hd ε ^ (1+k) * wordBase hd ε ^ (k-1) by
        rw [← pow_add]; congr 1; omega]
      unfold b
      ring

def descPrice (k l : ℕ) := ((2:ℝ)^d)^k * mass hd ε h k l

def descLink (k l g : ℕ) :=
  descPrice hd ε h k l * (((d : ℝ) - 1) * |D0.proj5 hd ε| * (Real.exp (ε/128) / d) ^ g)

def descTotal (m k l G : ℕ) : ℝ :=
  4 * (d : ℝ) * (1 + m) ^ 3 * skelSum (descPrice hd ε h) (descLink hd ε h) k l G

theorem descTotal_le (m k l G : ℕ) : descTotal hd ε h m k l G ≤ skeletonPrice hd ε m k l G := by
  have ht : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 ≤ (d:ℝ) - 1 := by linarith
  have hm (a b : ℕ) : 0 ≤ descPrice hd ε h a b :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  unfold descTotal skeletonPrice skelSum
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun kk hkk =>
    sum_le_sum fun ll _ => sum_le_sum fun gg _ => ?_) (by positivity)
  split
  · have hk (i : Fin (r+1)) : 1 ≤ kk i := (mem_Ico.mp (Fintype.mem_piFinset.mp hkk i)).1
    refine mul_le_mul (mass_le hd ε h _ _ (hk 0)) (prod_le_prod₀ (fun i _ =>
      mul_nonneg (hm _ _) (by positivity)) fun i _ => ?_)
      (prod_nonneg fun i _ => mul_nonneg (hm _ _) (by positivity))
      ((hm _ _).trans (mass_le hd ε h _ _ (hk 0)))
    exact mul_le_mul_of_nonneg_right (mass_le hd ε h _ _ (hk i.succ)) (by positivity)
  · exact le_rfl

end CritFPTAS.CA1V2J.P12
end
