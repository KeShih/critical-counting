import CritFPTAS.CA1V2_P8_Step
import CritFPTAS.CA1V2_P8_Masks

/-!
# CA-1 v2, P8. The installed tube
The reserve in D0 occurs in both the reference activity and the readout
radius. This pays for the perturbation at all intermediate levels in a
regular block (shortening.md:46–61).
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P8
open AH ReadoutAsm CA2 SC.Phi D0
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private lemma rates {d : ℕ} (hd : 2 ≤ d) {a β : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1/64) (hb : 64*a ≤ β) :
    (d : ℝ) ^ (1 - β / (4*Real.log d)) * (1+a) ≤ (d : ℝ) * (1-4*a)^2 := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have he : (d : ℝ) ^ (β / (4*Real.log d)) = Real.exp (β/4) := by
    rw [Real.rpow_def_of_pos hd0]
    congr 1
    field_simp
  rw [Real.rpow_sub hd0,Real.rpow_one,he,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd0.le
  have h1 : 1 + 16*a ≤ Real.exp (β/4) := by linarith [Real.add_one_le_exp (β/4)]
  calc
    _ ≤ (1-8*a)*(1+16*a) := by nlinarith
    _ ≤ _ := mul_le_mul (by nlinarith [sq_nonneg a]) h1 (by positivity) (sq_nonneg _)

private lemma scale_cost {d : ℕ} (hd : 2 ≤ d) (L : ℕ) {a : ℝ} (ha : 0 < a) :
    (d : ℝ) * (2 * (a / ((d : ℝ)+2)^(L+4)) * (2*(d : ℝ)^L)) ≤ a := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 4*(d : ℝ) ≤ ((d : ℝ)+2)^4 := by
    refine le_trans (b := ((d : ℝ)+2)^2) (by nlinarith)
      (pow_le_pow_right₀ (by linarith) (by decide))
  have hle : 4*(d : ℝ) * (d : ℝ)^L ≤ ((d : ℝ)+2)^(L+4) := by
    rw [pow_add,mul_comm _ (((d : ℝ)+2)^4)]
    exact mul_le_mul he (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      (by positivity)
  field_simp
  linarith only [hle,mul_le_mul_of_nonneg_right hle ha.le]

private lemma rad_aux {a G E r t : ℝ} (ha : 0 < a) (hg : 0 < G) (he : 0 < E)
    (h₁ : r * E ≤ a) (h₂ : 2*t * E ≤ r) (h₃ : 10*G ≤ E*a) :
    2*t ≤ a * (a / G)^2 / 100 := by
  have heq : 2*t * E^2 ≤ a := by linarith only [mul_le_mul_of_nonneg_right h₂ he.le,h₁]
  calc
    _ ≤ a / E^2 := (le_div_iff₀ (by positivity)).mpr heq
    _ = a * (a / (E*a))^2 := by field_simp
    _ ≤ a * (a / (10*G))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ha.le (by positivity) h₃) 2) ha.le
    _ = _ := by ring

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "A" => D0.small hd ε
local notation "L₀" => plan hd Q ε h

private lemma installed :
    2*D0.tube hd ε h ≤ A * (A / ((d : ℝ)+2)^((D0.layout hd ε).Lblk+4))^2 / 100 := by
  have ha := D0.small_pos hd h
  have he := D0.envelope_pos hd ε h
  have hr := (D0.activity hd ε h).choose_spec.1
  apply rad_aux ha (by positivity) he
  · have ht : (D0.activity hd ε h).choose ≤ D0.reference hd ε h (D0.tolerance hd ε h) :=
      (D0.activity hd ε h).choose_spec.2.1.trans (min_le_right _ _)
    unfold D0.reference at ht
    refine le_trans ?_ (((le_div_iff₀ (by positivity)).mp ht).trans (min_le_left _ _))
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [he, abs_nonneg ((D0.words hd ε).choose /
      ConcreteCA1.L.epsM4T (D0.tolerance hd ε h) ^ 5)]
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (D0.tube_le_act hd ε h) (by norm_num)) he.le) ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hr,mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (D0.auxPrice d A))]
  · have hu : D0.reserve hd ε h ≤ D0.envelope hd ε h := by
      unfold D0.envelope
      have ht : 0 ≤ D0.tieCount hd ε := by unfold D0.tieCount; positivity
      repeat' apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      linarith only [ht]
    have hb : 1/A * ((d : ℝ)+2)^D0.padding hd ε ≤ D0.reserve hd ε h :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hh : (D0.layout hd ε).Lblk + 4 + 2 ≤ D0.padding hd ε := by
      change D0.len d A + 4 + 2 ≤ D0.sitePrice d A + D0.buffer d A + 4
      unfold D0.buffer D0.last Probe2Layout.Blast
      omega
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    calc
      _ ≤ ((d : ℝ)+2)^2 * ((d : ℝ)+2)^((D0.layout hd ε).Lblk + 4) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ ((d : ℝ)+2)^D0.padding hd ε := by
        rw [← pow_add,Nat.add_comm 2]
        exact pow_le_pow_right₀ (by linarith) hh
      _ = 1/A * ((d : ℝ)+2)^D0.padding hd ε * A := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans hu) ha.le

lemma plan_budget :
    ∃ B : Budget (d-1),
      B.R = ((d-1+1 : ℕ) : ℝ) ^ (1-D8.decay L₀) ∧
      2 * ((d-1+1 : ℕ) : ℝ) ^ (L₀).block.Lblk ≤ B.C^2 ∧
      ∀ w ∈ dom L₀, ∃ t, Close B w t := by
  have he : d-1+1=d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha := D0.small_pos hd h
  have ha1 : A ≤ 1/64 := (D0.small_le_early hd h).trans
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hb : 64 * A ≤ D0.beta hd ε := by
    have hl : A ≤ D0.beta hd ε / 64 := div_le_div_of_nonneg_left
      (D0.beta_pos hd h).le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (D0.cap hd ε)])
    linarith
  let L := (D0.layout hd ε).Lblk
  let G := ((d : ℝ)+2)^(L+4)
  have hg : 1 ≤ G := one_le_pow₀ (by linarith)
  have hc : 1 ≤ (d : ℝ)^L := one_le_pow₀ (by linarith)
  let B : Budget (d-1) := {
    a := A, s := A/G, C := 2*(d : ℝ)^L, R := (d : ℝ)^(1-D8.decay L₀)
    hd := by omega
    ha := ha
    ha1 := ha1
    hs := by positivity
    hs1 := (div_le_self ha.le hg).trans (by linarith)
    hc := by linarith
    hr := by positivity
    hr1 := by
      rw [he]
      exact Real.rpow_le_self_of_one_le (by linarith) (sub_le_self _ (plan_decay hd Q ε h).1.le)
    small := by rw [he]; exact scale_cost hd L ha
    rate := by rw [he]; exact rates hd ha ha1 hb }
  refine ⟨B,by rw [he],?_,?_⟩
  · rw [he]
    change 2 * (d : ℝ)^L ≤ (2 * (d : ℝ)^L)^2
    nlinarith
  · intro w hw
    obtain ⟨z,⟨t,ht,ht',hz⟩,hwz⟩ := Metric.mem_thickening_iff.mp hw
    refine ⟨t,⟨ht,ht'⟩,(norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_⟩
    rw [dist_eq_norm] at hwz
    exact (add_le_add hwz.le hz).trans (by rw [← two_mul]; exact installed hd ε h)

end CritFPTAS.CA1V2J.P8
end
