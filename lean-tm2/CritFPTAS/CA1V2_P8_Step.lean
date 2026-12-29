import CritFPTAS.SCShortDefs
import CritFPTAS.SCAngSSM

/-!
# CA-1 v2, P8. Perturbations of the forward update

We use the critical angular contraction for the real interpolation and
the same quadratic estimate for relative vacancy errors. This version
of shortening.md:46–61 needs no new lower bound on the block depths.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P8
open Finset SC.Proj SCShort Probe2Layout SCAng
set_option maxHeartbeats 1200000

variable {n : ℕ}
local notation "D" => ((n+1 : ℕ) : ℝ)

structure Budget (n : ℕ) where
  a : ℝ
  s : ℝ
  C : ℝ
  R : ℝ
  hd : 2 ≤ n+1
  ha : 0 < a
  ha1 : a ≤ 1/64
  hs : 0 < s
  hs1 : s ≤ 1
  hc : 1 ≤ C
  hr : 0 ≤ R
  hr1 : R ≤ ((n+1 : ℕ) : ℝ)
  small : ((n+1 : ℕ) : ℝ) * (2 * s * C) ≤ a
  rate : R * (1+a) ≤ ((n+1 : ℕ) : ℝ) * (1-4*a)^2

def Live (q : ℝ) := 0 ≤ q ∧ q ≤ 4/5

lemma Live.lt {q : ℝ} (hq : Live q) : q < 1 := by linarith [hq.2]

def angle (q : ℝ) := am_ang (1-q)

lemma Live.ang {q : ℝ} (hq : Live q) : 0 ≤ angle q ∧ angle q ≤ 2 := by
  have h0 : 0 ≤ angle q := am_ang_nonneg _
  refine ⟨h0, (Real.self_le_sinh_iff.mpr h0).trans ?_⟩
  rw [angle,am_ang,Real.sinh_arsinh,Real.sqrt_le_iff]
  exact ⟨by norm_num, sub_le_iff_le_add.mpr ((div_le_iff₀ (by linarith [hq.lt])).mpr
    (by linarith [hq.2]))⟩

private lemma ang_mono {q r : ℝ} (h : q ≤ r) (hr : Live r) : angle q ≤ angle r :=
  Real.arsinh_le_arsinh.mpr (Real.sqrt_le_sqrt (sub_le_sub_right
    (one_div_le_one_div_of_le (sub_pos.mpr hr.lt) (sub_le_sub_left h _)) _))

private lemma ang_lip {q r : ℝ} (hq : Live q) (hr : Live r) :
    |q-r| ≤ 2 * |angle q - angle r| := by
  have he (p : ℝ) (hp : Live p) : Real.tanh (angle p)^2 = p := by
    unfold angle
    linarith [cs_v_eq (sub_pos.mpr hp.lt) (sub_le_self 1 hp.1)]
  simpa only [he q hq, he r hr] using cs_tanh_sq_lip (angle q) (angle r)

def odds (q : Fin (n+1) → ℝ) := lamc (n+1) * ∏ i, (1 - q i)

lemma odds_nn (hd : 2 ≤ n+1) (q : Fin (n+1) → ℝ) (hq : ∀ i, q i ≤ 1) :
    0 ≤ odds q :=
  mul_nonneg (lamc_pos hd).le (prod_nonneg fun i _ => sub_nonneg.mpr (hq i))

lemma live_psi (hd : 2 ≤ n+1) (q : Fin (n+1) → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    Live (psiK q) := by
  have h := odds_nn hd q fun i => (hq i).2
  have h4 : odds q ≤ 4 := by
    refine (mul_le_of_le_one_right (lamc_pos hd).le (prod_le_one₀
      (fun i _ => sub_nonneg.mpr (hq i).2) (fun i _ => sub_le_self _ (hq i).1))).trans ?_
    rw [lamc_eq_lamC]
    exact CriticalCounting.lamC_le_four hd
  change Live (odds q / (1 + odds q))
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma psi_angle (hd : 2 ≤ n+1) (q : Fin (n+1) → ℝ) (hq : ∀ i, Live (q i)) :
    angle (psiK q) = CriticalCounting.angF (lamc (n+1)) (fun i => angle (q i)) := by
  symm
  apply angF_ang (lamc_pos hd).le (fun i => 1-q i) (fun i => sub_pos.mpr (hq i).lt)
    (fun i => sub_le_self 1 (hq i).1)
  have h := odds_nn hd q fun i => (hq i).lt.le
  change 1 / (1-odds q/(1+odds q)) = 1+odds q
  rw [one_sub_div (by positivity), add_sub_cancel_right, one_div_one_div]

variable (B : Budget n)
def scale (q : ℝ) := (1-q) * Real.sqrt (q+B.s^2)

structure Bound (w : ℂ) (M x : ℝ) (f : ℂ → ℂ) (y c : ℝ) : Prop where
  orig : Live x
  real : Live y
  ang : (angle y - angle x)^2 ≤ 4 * M
  hol : AnalyticAt ℂ f w
  err : ‖f w - y‖ ≤ c * (B.s * Real.sqrt M * scale B y)

def Near (w : ℂ) (M x : ℝ) (f : ℂ → ℂ) := ∃ y, Bound B w M x f y 1

lemma scale_nn {y : ℝ} (hy : Live y) : 0 ≤ scale B y :=
  mul_nonneg (sub_nonneg.mpr hy.lt.le) (Real.sqrt_nonneg _)

include B in
lemma Budget.d2 : 2 ≤ D := by exact_mod_cast B.hd

lemma Budget.local_small : 2 * B.s * B.C ≤ B.a :=
  (le_mul_of_one_le_left (mul_nonneg (by have := B.hs; positivity)
    (zero_le_one.trans B.hc)) (by linarith [B.d2] : 1 ≤ D)).trans B.small

lemma Budget.sqr : (D * B.s)^2 ≤ B.a := by
  have h : D * B.s ≤ B.a :=
    (mul_le_mul_of_nonneg_left (by nlinarith [B.hs, B.hc] : B.s ≤ 2 * B.s * B.C)
      (by positivity : 0 ≤ D)).trans B.small
  exact (pow_le_pow_left₀ (by have := B.hs; positivity) h 2).trans
    (by nlinarith [B.ha,B.ha1])

private lemma weight_gap (q : Fin (n+1) → ℝ) (hq : ∀ i, Live (q i)) :
    D * psiK q * (∑ i, (q i+B.s^2)) ≤ 1+B.a := by
  have h := CriticalCounting.gap_ineq B.hd q fun i => (hq i).lt.le
  rw [← lamc_eq_lamC] at h
  change odds q * (D * ∑ i, q i - 1) ≤ 1 at h
  have hg : D * psiK q * (∑ i, q i) ≤ 1 := by
    have ho := odds_nn B.hd q fun i => (hq i).lt.le
    change D * (odds q / (1+odds q)) * _ ≤ 1
    rw [← mul_div_assoc, div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
  refine add_le_add hg (le_trans ?_ B.sqr)
  have hp := (live_psi B.hd q (fun i => ⟨(hq i).1,(hq i).lt.le⟩)).lt.le
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (D * B.s))]

private lemma rms (q m : Fin (n+1) → ℝ) (hq : ∀ i, Live (q i)) (hm : ∀ i, 0 ≤ m i)
    {M : ℝ} (hM : 0 ≤ M) (ht : (∑ i, m i) ≤ B.R * M) :
    psiK q * (∑ i, Real.sqrt (m i) * Real.sqrt (q i + B.s^2)) ≤
      (1-4*B.a) * Real.sqrt M * Real.sqrt (psiK q) := by
  have hp := (live_psi B.hd q fun i => ⟨(hq i).1,(hq i).lt.le⟩).1
  have hb : 0 ≤ 1-4*B.a := by linarith [B.ha1]
  let t := ∑ i, Real.sqrt (m i) * Real.sqrt (q i + B.s^2)
  have hd : 0 < D := by positivity
  have ht' : t^2 ≤ B.R * M * ∑ i, (q i + B.s^2) := by
    refine (sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (m i))
      (fun i => Real.sqrt (q i+B.s^2))).trans ?_
    have hn (i) : 0 ≤ q i+B.s^2 := add_nonneg (hq i).1 (sq_nonneg _)
    simp only [Real.sq_sqrt (hm _), Real.sq_sqrt (hn _)]
    exact mul_le_mul_of_nonneg_right ht (sum_nonneg fun i _ => hn i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM, Real.sq_sqrt hp]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ D * ((psiK q)^2 * (B.R*M*∑ i, (q i+B.s^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)) hd.le
    _ = (D * psiK q * (∑ i, (q i+B.s^2))) * (B.R*M*psiK q) := by ring
    _ ≤ (1+B.a) * (B.R*M*psiK q) := mul_le_mul_of_nonneg_right
      (weight_gap B q hq) (by have := B.hr; positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right B.rate (mul_nonneg hM hp)]


-- Finite version of Finset.norm_prod_one_add_sub_one_le, using the
-- powerset expansion from sncubeN_b20_of_small.lean:317–326.
private lemma prod_error (g : Fin (n+1) → ℂ) :
    ‖(∏ i, (1 + g i)) - 1‖ ≤ Real.exp (∑ i, ‖g i‖) - 1 := by
  refine le_trans ?_ (sub_le_sub (Real.prod_one_add_le_exp_sum univ
    (fun i => norm_nonneg (g i))) le_rfl)
  rw [prod_one_add,prod_one_add]
  have hem : ∅ ∈ (univ : Finset (Fin (n+1))).powerset := mem_powerset.mpr (empty_subset _)
  simpa only [sum_erase_eq_sub hem,prod_empty,norm_prod,norm_one] using
    norm_sum_le ((univ : Finset (Fin (n+1))).powerset.erase ∅) (fun s => ∏ i ∈ s, g i)

private lemma perturbed {p T : ℝ} (hp : Live p) (hT : 0 ≤ T) (ht : T ≤ B.a)
    {e : ℂ} (he : ‖e‖ ≤ Real.exp T - 1) :
    1 + (p : ℂ) * e ≠ 0 ∧ ‖e / (1 + (p : ℂ)*e)‖ * (1-2*B.a) ≤ T := by
  have h0 : ‖e‖ * (1-T) ≤ T := by
    have hl : T < 1 := by linarith [B.ha1]
    have h1 := (le_div_iff₀ (sub_pos.mpr hl)).mp (Real.exp_bound_div_one_sub_of_interval hT hl)
    nlinarith only [h1,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl.le)]
  have h1 : ‖e‖ < 1 := by nlinarith [norm_nonneg e,B.ha1]
  have h2 : 1-‖e‖ ≤ ‖1+(p : ℂ)*e‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (-(p : ℂ)*e) 0
    rw [sub_zero, norm_one, neg_mul, sub_neg_eq_add, sub_zero,norm_neg,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1] at h
    nlinarith [hp.lt,norm_nonneg e]
  have hd : 0 < ‖1 + (p : ℂ) * e‖ := by linarith
  refine ⟨norm_pos_iff.mp hd, ?_⟩
  rw [norm_div,div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith only [h0,mul_le_mul_of_nonneg_left ht (norm_nonneg e),
    mul_le_mul_of_nonneg_left h2 hT]

def denom (q : Fin (n+1) → ℂ) := 1 + (lamc (n+1) : ℂ) * ∏ i, (1-q i)

include B in
private lemma update_alg (q : Fin (n+1) → ℝ) (z : Fin (n+1) → ℂ)
    (hq : ∀ i, Live (q i)) (e : ℂ)
    (he : e = (∏ i, (1 + ((q i : ℂ)-z i)/(1-q i))) - 1)
    (hn : 1 + ((psiK q : ℝ) : ℂ)*e ≠ 0) :
    denom z ≠ 0 ∧ psiK z - ((psiK q : ℝ) : ℂ) =
      ((psiK q : ℝ) : ℂ) * (1-((psiK q : ℝ) : ℂ)) * (e / (1+((psiK q : ℝ) : ℂ)*e)) := by
  have hu (i) : (1 - (q i : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hq i).lt.ne')
  have hE : (lamc (n+1) : ℂ) * ∏ i, (1-z i) = (odds q : ℂ) * (1+e) := by
    rw [he,add_sub_cancel,odds]
    push_cast
    rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    field_simp [hu i]
    ring
  have hO : 1 + (odds q : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + odds q ≠ 0 by
      have := odds_nn B.hd q fun i => (hq i).lt.le
      positivity)
  have hP : ((psiK q : ℝ) : ℂ) = (odds q : ℂ) / (1 + odds q) := by
    change ((odds q / (1+odds q) : ℝ) : ℂ) = _
    push_cast
    rfl
  have hd : denom z = (1 + (odds q : ℂ)) * (1 + ((psiK q : ℝ) : ℂ)*e) := by
    rw [denom,hE,hP]
    field_simp
    ring
  refine ⟨by rw [hd]; exact mul_ne_zero hO hn, ?_⟩
  change (lamc (n+1) : ℂ) * (∏ i, (1-z i)) / denom z - _ = _
  rw [hd,hE,div_mul_eq_div_div]
  rw [div_sub' hn]
  rw [mul_comm (odds q : ℂ), mul_div_assoc, ← hP]
  ring


lemma rel_bound {q : ℝ} (hq : Live q) {z : ℂ} {m : ℝ} (hm : m ≤ B.C^2)
    (h : ‖z-q‖ ≤ 1 * (B.s * Real.sqrt m * scale B q)) :
    ‖((q : ℂ)-z)/(1-q)‖ ≤ B.s * (Real.sqrt m * Real.sqrt (q+B.s^2)) ∧
    B.s * (Real.sqrt m * Real.sqrt (q+B.s^2)) ≤ 2 * B.s * B.C := by
  constructor
  · rw [norm_div, norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hq.lt),
      div_le_iff₀ (sub_pos.mpr hq.lt)]
    rw [scale,one_mul] at h
    exact h.trans (le_of_eq (by ring))
  · have hl : Real.sqrt m ≤ B.C := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans B.hc, hm⟩
    have hr : Real.sqrt (q+B.s^2) ≤ 2 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by nlinarith [hq.2,B.hs1,B.hs]⟩
    calc
      _ ≤ B.s * (B.C * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul hl hr (Real.sqrt_nonneg _) (zero_le_one.trans B.hc)) B.hs.le
      _ = _ := by ring

lemma Near.vac {w : ℂ} {M x : ℝ} {f : ℂ → ℂ} (h : Near B w M x f)
    (hm : M ≤ B.C^2) : 1 - f w ≠ 0 := by
  obtain ⟨y,h⟩ := h
  have hr := rel_bound B h.real hm h.err
  intro he
  have hn : (y : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.real.lt.ne)
  rw [← sub_eq_zero.mp he, ← neg_sub (1 : ℂ) y, neg_div,div_self
    (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn))),norm_neg,norm_one] at hr
  linarith [hr.1,hr.2,B.local_small,B.ha1]

lemma update (w : ℂ) (m x : Fin (n+1) → ℝ) (f : ℂ → Fin (n+1) → ℂ)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ B.C^2) {M : ℝ} (hM : 0 ≤ M)
    (ht : (∑ i, m i) ≤ B.R * M)
    (hf : ∀ i, Near B w (m i) (x i) (fun z => f z i)) :
    denom (f w) ≠ 0 ∧ ∃ y, Bound B w M (psiK x) (fun z => psiK (f z)) y (1-B.a) := by
  choose q hq using hf
  have hx (i) := (hq i).orig
  have hy (i) := (hq i).real
  have hp := live_psi B.hd q fun i => ⟨(hy i).1,(hy i).lt.le⟩
  let g (i) := ((q i : ℂ)-f w i)/(1-q i)
  let T := ∑ i, ‖g i‖
  let e := (∏ i, (1+g i))-1
  have hg (i) := rel_bound B (hy i) (hm i).2 (hq i).err
  have ht0 : 0 ≤ T := sum_nonneg fun i _ => norm_nonneg _
  have hta : T ≤ B.a := by
    calc
      _ ≤ ∑ _i : Fin (n+1), 2*B.s*B.C := sum_le_sum fun i _ => (hg i).1.trans (hg i).2
      _ ≤ _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; exact B.small
  obtain ⟨hn,he⟩ := perturbed B hp ht0 hta (prod_error g)
  obtain ⟨hd,ha⟩ := update_alg B q (f w) hy e rfl hn
  refine ⟨hd,psiK q,live_psi B.hd x (fun i => ⟨(hx i).1,(hx i).lt.le⟩),hp,?_,?_,?_⟩
  · rw [psi_angle B.hd q hy,psi_angle B.hd x hx]
    refine (rms_le B.hd (lamc_pos B.hd).le le_rfl _ _).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < D)]
    calc
      _ ≤ ∑ i, 4*m i := sum_le_sum fun i _ => (hq i).ang
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [ht,mul_le_mul_of_nonneg_right B.hr1 hM]
  · have hA : AnalyticAt ℂ (fun z => (lamc (n+1) : ℂ) * ∏ i, (1 - f z i)) w :=
      analyticAt_const.mul (univ.analyticAt_fun_prod fun i _ => analyticAt_const.sub (hq i).hol)
    exact hA.div (analyticAt_const.add hA) hd
  · have hs := B.hs
    have hbase := rms B q m hy (fun i => (hm i).1) hM ht
    have hP : psiK q * T ≤ (1-4*B.a) * (B.s * Real.sqrt M * Real.sqrt (psiK q+B.s^2)) := by
      calc
        _ ≤ psiK q * (∑ i, B.s * (Real.sqrt (m i) * Real.sqrt (q i+B.s^2))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hg i).1) hp.1
        _ ≤ (1-4*B.a) * (B.s * Real.sqrt M * Real.sqrt (psiK q)) := by
          rw [← mul_sum]
          linarith only [mul_le_mul_of_nonneg_left hbase hs.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) (by positivity))
          (by linarith [B.ha1])
    have hc : 1-4*B.a ≤ (1-B.a)*(1-2*B.a) := by nlinarith [B.ha]
    rw [ha,norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hp.1,abs_of_pos (sub_pos.mpr hp.lt),Complex.ofReal_one]
    apply le_of_mul_le_mul_right _ (show 0 < 1-2*B.a by linarith [B.ha1])
    have hv := sub_nonneg.mpr hp.lt.le
    unfold scale e
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hp.1 hv),
      mul_le_mul_of_nonneg_right hP hv,
      mul_le_mul_of_nonneg_right hc
        (show 0 ≤ B.s * Real.sqrt M * (1-psiK q) * Real.sqrt (psiK q+B.s^2) by positivity)]


lemma relax {w : ℂ} {M x y : ℝ} {f : ℂ → ℂ} (h : Bound B w M x f y (1-B.a)) :
    Near B w M x f := by
  refine ⟨y, {h with err := h.err.trans (mul_le_mul_of_nonneg_right
    (sub_le_self 1 B.ha.le) (mul_nonneg (mul_nonneg B.hs.le
      (Real.sqrt_nonneg _)) (scale_nn B h.real)))}⟩

lemma fixed {w : ℂ} {M x : ℝ} (hM : 0 ≤ M) (hx : Live x) :
    Near B w M x (fun _ => (x : ℂ)) := by
  refine ⟨x,hx,hx,by simp [hM],analyticAt_const,?_⟩
  simp only [sub_self,norm_zero,one_mul]
  exact mul_nonneg (mul_nonneg B.hs.le (Real.sqrt_nonneg _)) (scale_nn B hx)

private lemma scale_mix {x y r t : ℝ} (hx : Live x) (hy : Live y) (hr : Live r)
    (he : r=x+t*(y-x)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * scale B y ≤ scale B r := by
  unfold scale
  rcases le_total y r with h|h
  · rw [← mul_assoc]
    exact mul_le_mul (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.lt.le)]) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      (sub_nonneg.mpr hr.lt.le)
  rw [mul_left_comm]
  apply mul_le_mul (by linarith) _ (mul_nonneg ht.1 (Real.sqrt_nonneg _))
    (sub_nonneg.mpr hr.lt.le)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (add_nonneg hy.1 (sq_nonneg _)),Real.sq_sqrt
    (add_nonneg hr.1 (sq_nonneg _))]
  have ht' : t^2 ≤ t := by nlinarith [ht.1,ht.2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hx.1,
    mul_le_mul_of_nonneg_right ht' hy.1, he,
    mul_le_mul_of_nonneg_right (ht'.trans ht.2) (sq_nonneg B.s)]

def Close (w : ℂ) (t : ℝ) := t ∈ Set.Icc (0 : ℝ) 1 ∧ ‖w-t‖ ≤ B.a*B.s^2/100

lemma interpolate {w : ℂ} {t M x y : ℝ} {f : ℂ → ℂ} (hw : Close B w t) (hm : 0 ≤ M)
    (h : Bound B w M x f y (1-B.a)) :
    Near B w M x (fun z => (x : ℂ) + z * (f z - x)) := by
  let r := x+t*(y-x)
  have hr : Live r := by
    unfold r
    constructor
    · nlinarith [mul_nonneg hw.1.1 h.real.1,mul_nonneg (sub_nonneg.mpr hw.1.2) h.orig.1]
    · nlinarith [mul_le_mul_of_nonneg_left h.real.2 hw.1.1,
        mul_le_mul_of_nonneg_left h.orig.2 (sub_nonneg.mpr hw.1.2)]
  refine ⟨r,h.orig,hr,?_,analyticAt_const.add (analyticAt_id.mul
    (h.hol.sub analyticAt_const)),?_⟩
  · refine le_trans ?_ h.ang
    rcases le_total y x with h'|h'
    · have h1 := ang_mono (show y ≤ r by unfold r; nlinarith [hw.1.2]) hr
      have h2 := ang_mono (show r ≤ x by unfold r; nlinarith [hw.1.1]) h.orig
      nlinarith
    · have h1 := ang_mono (show x ≤ r by unfold r; nlinarith [hw.1.1]) hr
      have h2 := ang_mono (show r ≤ y by unfold r; nlinarith [hw.1.2]) h.real
      nlinarith
  have hs := B.hs
  have ha := B.ha
  have hs' : scale B y ≤ 2 := by
    have h1 : Real.sqrt (y+B.s^2) ≤ 2 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by nlinarith [h.real.2,B.hs1]⟩
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith [h.real.1])).trans h1
  have ht' : scale B r ≥ B.s/5 := by
    have h1 : B.s ≤ Real.sqrt (r+B.s^2) := by
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (add_nonneg hr.1 (sq_nonneg _))]; linarith [hr.1]) (Real.sqrt_nonneg _)
    unfold scale
    nlinarith [hr.2]
  have hdiff : ‖f w - x‖ ≤ 6 * Real.sqrt M := by
    have hang : |angle y - angle x| ≤ 2 * Real.sqrt M :=
      le_of_sq_le_sq (by rw [sq_abs,mul_pow,Real.sq_sqrt hm]; linarith [h.ang]) (by positivity)
    have h1 : ‖f w - y‖ ≤ 2 * Real.sqrt M := by
      refine h.err.trans ?_
      have hc : (1-B.a)*B.s*scale B y ≤ 2 := by
        exact (mul_le_of_le_one_left (scale_nn B h.real)
          (by nlinarith [B.hs1])).trans hs'
      linarith only [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg M)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y : ℂ) _).trans ?_
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith [ang_lip h.real h.orig]
  have hg : ‖(w-t)*(f w-x)‖ ≤ B.a * (B.s * Real.sqrt M * scale B r) := by
    rw [norm_mul]
    refine (mul_le_mul hw.2 hdiff (norm_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ B.a * B.s * Real.sqrt M by positivity),
      show 0 ≤ B.a*B.s^2*Real.sqrt M by positivity]
  have hmul := mul_le_mul_of_nonneg_left (scale_mix B h.orig h.real hr rfl hw.1)
    (show 0 ≤ (1-B.a)*B.s*Real.sqrt M by
      have : 0 ≤ 1-B.a := by linarith [B.ha1]
      positivity)
  rw [show (x : ℂ)+w*(f w-x)-r = (w-t)*(f w-x) + (t : ℂ)*(f w-y) by
        unfold r; push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (t : ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw.1.1]
  linarith only [hg,hmul,mul_le_mul_of_nonneg_left h.err hw.1.1]

end CritFPTAS.CA1V2J.P8
end
