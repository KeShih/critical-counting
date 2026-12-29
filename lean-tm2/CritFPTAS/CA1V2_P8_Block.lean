import CritFPTAS.CA1V2_P8_Step

/-!
# CA-1 v2, P8. The regular block
The stopped mass pays for the square of the angular displacement.
Cancellation in K2 leaves a denominator involving only pinned updates
and the vacancy at the parent (projection.md:42).
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P8
open Finset SC.Proj SCShort Probe2Layout Probe2Layout.PTree SCAng SCAn.Poisson
set_option maxHeartbeats 1200000
variable {n : ℕ} (B : Budget n)
local notation "D" => ((n+1 : ℕ) : ℝ)

def energy (l : ℝ) (S : Finset (Pos n)) (v : Pos n) : ℝ :=
  ∑ y ∈ S.filter (v <+: ·), D ^ (-(1-l) * ((y.length - v.length : ℕ) : ℝ))

lemma energy_nn (l : ℝ) (S : Finset (Pos n)) (v : Pos n) : 0 ≤ energy l S v :=
  sum_nonneg fun _ _ => by positivity

lemma energy_stop (l : ℝ) (S : Finset (Pos n)) {v : Pos n} (hv : v ∈ S) :
    1 ≤ energy l S v := by
  unfold energy
  simpa using single_le_sum (s := S.filter (v <+: ·))
    (f := fun y => D ^ (-(1-l) * ((y.length-v.length : ℕ) : ℝ)))
    (fun _ _ => by positivity) (mem_filter.mpr ⟨hv,List.prefix_rfl⟩)

lemma energy_down (l : ℝ) (S : Finset (Pos n)) (v : Pos n) :
    ∑ i, energy l S (v++[i]) ≤ D ^ (1-l) * energy l S v := by
  classical
  simp only [energy, sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  by_cases he : ∃ i, v ++ [i] <+: y
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · have hv : v <+: y := (List.prefix_append ..).trans hi
      rw [if_pos hi,if_pos hv,← Real.rpow_add (by positivity : 0 < D)]
      have h := hi.length_le
      simp only [List.length_append,List.length_singleton] at h ⊢
      rw [show y.length - v.length = y.length - (v.length + 1) + 1 by omega]
      push_cast
      apply le_of_eq
      congr 1
      ring
    · intro j _ hj
      apply if_neg
      intro hj'
      have heq : v ++ [j] = v ++ [i] := by
        rw [List.prefix_iff_eq_take] at hj' hi
        exact hj'.trans (by simpa using hi.symm)
      exact hj (by simpa using heq)
  · push Not at he
    simp only [he,↓reduceIte,sum_const_zero]
    split <;> positivity

private lemma pinned (hd : 2 ≤ n+1) (h : ℕ) (σ : Pos n → Bool) :
    ∃ y : ℝ, fullV h (fun s => bK (𝕜 := ℂ) (σ s)) = y ∧ 0 ≤ y ∧ y ≤ 1 := by
  induction h generalizing σ with
  | zero =>
    simp only [fullV,bK]
    split
    · exact ⟨1,by simp,zero_le_one,le_rfl⟩
    · exact ⟨0,by simp,le_rfl,zero_le_one⟩
  | succ h ih =>
    choose y he hy using fun i => ih (fun s => σ (i::s))
    have hp := live_psi hd y hy
    refine ⟨psiK y,?_,hp.1,hp.lt.le⟩
    simp only [fullV,he]
    simp [psiK]

private lemma transfer_den (hd : 2 ≤ n+1) (h : ℕ) (f : Pos n → ℂ)
    (σ : Pos n → Bool) (hchild : ∀ i, 1-fullV h (fun s => f (i::s)) ≠ 0)
    (hpar : denom (fun i => fullV h (fun s => f (i::s))) ≠ 0) :
    (1-fullV (h+1) f) + fullV (h+1) f * (∏ i, hK h f σ i) ≠ 0 := by
  choose y he hy using fun i => pinned hd h (fun s => σ (i::s))
  have hp := odds_nn hd y fun i => (hy i).2
  have hn : 1 + (odds y : ℂ) ≠ 0 := by exact_mod_cast (show 1 + odds y ≠ 0 by positivity)
  let a := ∏ i, (1-fullV h (fun s => f (i::s)))
  have ha : a ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hchild i
  let b := ∏ i, (1 - (y i : ℂ))
  let c := (lamc (n+1) : ℂ)
  change 1+c*a ≠ 0 at hpar
  rw [show (odds y : ℂ) = c*b by simp [odds,c,b]] at hn
  simp only [hK,he,prod_div_distrib]
  change (1 - c*a/(1+c*a)) + c*a/(1+c*a) * (b/a) ≠ 0
  convert div_ne_zero hn hpar using 1
  field_simp
  ring

private lemma transfer_analytic (hd : 2 ≤ n+1) {w : ℂ} (h : ℕ) (f : ℂ → Pos n → ℂ)
    (hchild : ∀ i, AnalyticAt ℂ (fun z => fullV h (fun s => f z (i::s))) w ∧
      1-fullV h (fun s => f w (i::s)) ≠ 0)
    (hpar : denom (fun i => fullV h (fun s => f w (i::s))) ≠ 0)
    (ha : AnalyticAt ℂ (fun z => fullV (h+1) (f z)) w)
    (σ : Pos n → Bool) (j : Fin (n+1)) (s : Pos n) :
    AnalyticAt ℂ (fun z => k2F h (f z) σ j s) w := by
  have hk (τ : Pos n → Bool) (i) : AnalyticAt ℂ (fun z => hK h (f z) τ i) w :=
    analyticAt_const.div (analyticAt_const.sub (hchild i).1) (hchild i).2
  exact ((((ha.mul (analyticAt_const.sub ha)).div (analyticAt_const.sub (hchild j).1)
    (hchild j).2).neg).mul (Finset.analyticAt_fun_prod _ fun i _ => hk σ i)).div
    ((analyticAt_const.sub ha).add (ha.mul (Finset.analyticAt_fun_prod _ fun i _ =>
      hk (Function.update σ s true) i)))
    (transfer_den hd h _ _ (fun i => (hchild i).2) hpar)


def Transfers (w : ℂ) (h : ℕ) (f : ℂ → Pos n → ℂ) : Prop :=
  ∀ σ s, AnalyticAt ℂ (fun z => blkA h (f z) σ s) w

lemma block_step (l : ℝ) (S : Finset (Pos n)) (hr : B.R = D ^ (1-l))
    (w : ℂ) (h : ℕ) (v : Pos n) (x : Pos n → ℝ) (f : ℂ → Pos n → ℂ)
    (hsize : energy l S v * D^h ≤ B.C^2)
    (hf : ∀ s : Pos n, s.length = h →
      Near B w (energy l S (v++s)) (x s) (fun z => f z s)) :
    (∃ y, Bound B w (energy l S v) (fullV h x) (fun z => fullV h (f z)) y
      (if h=0 then 1 else 1-B.a)) ∧ Transfers w h f := by
  have hD : 1 ≤ D := by linarith [B.d2]
  induction h generalizing v x f with
  | zero =>
    exact ⟨by simpa [fullV, Near] using hf [] rfl,
      fun σ s => by simp only [blkA]; exact analyticAt_const⟩
  | succ h ih =>
    let q (i : Fin (n+1)) := energy l S (v++[i])
    have hq (i) : 0 ≤ q i := energy_nn _ _ _
    have hsum : ∑ i, q i ≤ B.R * energy l S v := by rw [hr]; exact energy_down l S v
    have hq' (i) : q i * D^h ≤ B.C^2 := by
      have hu : q i ≤ D * energy l S v :=
        (single_le_sum (f := q) (fun i _ => hq i) (mem_univ i)).trans
          (hsum.trans (mul_le_mul_of_nonneg_right B.hr1 (energy_nn _ _ _)))
      rw [pow_succ] at hsize
      linarith only [hsize, mul_le_mul_of_nonneg_right hu (pow_nonneg (by positivity : 0 ≤ D) h)]
    have hm (i) : q i ≤ B.C^2 :=
      (le_mul_of_one_le_right (hq i) (one_le_pow₀ hD)).trans (hq' i)
    have hsub (i) := ih (v++[i]) (fun s => x (i::s)) (fun z s => f z (i::s)) (hq' i)
      (fun s hs => by simpa using hf (i::s) (by simp [hs]))
    let g := fun z i => fullV h (fun s => f z (i::s))
    have hn (i) : Near B w (q i) (fullV h (fun s => x (i::s))) (fun z => g z i) := by
      obtain ⟨y,hy⟩ := (hsub i).1
      split at hy
      · exact ⟨y,hy⟩
      · exact relax B hy
    obtain ⟨hd,y,hy⟩ := update B w q (fun i => fullV h (fun s => x (i::s))) g
      (fun i => ⟨hq i, hm i⟩) (energy_nn _ _ _) hsum hn
    refine ⟨⟨y,by simpa only [Nat.succ_ne_zero,↓reduceIte,fullV,g] using hy⟩,?_⟩
    intro σ s
    cases s with
    | nil => simp only [blkA]; exact analyticAt_const
    | cons j s =>
      simp only [blkA]
      exact (transfer_analytic B.hd h f (fun i => ⟨(hn i).choose_spec.hol,
        Near.vac B (hn i) (hm i)⟩) hd hy.hol σ j _).mul ((hsub j).2 _ _)

def Coefficients (w : ℂ) (h : ℕ) (f : ℂ → Pos n → ℂ) : Prop :=
  Transfers w h f ∧ ∀ σ s, AnalyticAt ℂ (fun z => blkC h (f z) σ s) w

private lemma interior {w : ℂ} {h : ℕ} {f : ℂ → Pos n → ℂ}
    (hv : AnalyticAt ℂ (fun z => fullV h (f z)) w)
    (hf : ∀ s : Pos n, s.length = h → AnalyticAt ℂ (fun z => f z s) w)
    (ht : Transfers w h f) (σ : Pos n → Bool) (z : Pos n) :
    AnalyticAt ℂ (fun u => blkC h (f u) σ z) w := by
  let S := blkFree h σ
  let W := fun (u : ℂ) (I : hcΩ (tG n) S) => blkW h (f u) σ I.val
  have hw : AnalyticAt ℂ W w := by
    refine analyticAt_pi_iff.mpr fun I => ?_
    unfold blkW
    refine (hv.sub analyticAt_const).sub
      (Finset.analyticAt_fun_sum _ fun s hs => (ht _ s).mul ?_)
    exact ((hf s ((mem_leaves_full h s).mp hs)).mul analyticAt_const).sub analyticAt_const
  let T := poissonSolve (𝕜 := ℂ) (hcWt (tG n) S (fun _ => lamc (n+1))) (hcAgree (tG n) S) S
  have ha : AnalyticAt ℂ (fun u => T (W u)) w :=
    (T.toContinuousLinearMap.analyticAt _).comp hw
  have hg (J : Finset (Pos n)) : AnalyticAt ℂ (fun u => gExt (tG n) (T (W u)) J) w := by
    unfold gExt
    split
    · exact analyticAt_pi_iff.mp ha _
    · exact analyticAt_const
  exact (hg _).sub (hg _)

lemma regular (l : ℝ) (S : Finset (Pos n)) (hr : B.R = D ^ (1-l))
    {w : ℂ} {t : ℝ} (hw : Close B w t) {L : ℕ} (hl : 1 ≤ L)
    (v : Pos n) (x : Pos n → ℝ) (f : ℂ → Pos n → ℂ)
    (hsize : energy l S v * D^L ≤ B.C^2)
    (hf : ∀ s : Pos n, s.length = L →
      Near B w (energy l S (v++s)) (x s) (fun z => f z s)) :
    Near B w (energy l S v) (fullV L x) (fun z => (fullV L x : ℝ) +
      z * (fullV L (f z) - (fullV L x : ℝ))) ∧ Coefficients w L f := by
  obtain ⟨⟨y,hy⟩,ht⟩ := block_step B l S hr w L v x f hsize hf
  rw [if_neg (by omega : L ≠ 0)] at hy
  exact ⟨interpolate B hw (energy_nn _ _ _) hy, ht,
    interior hy.hol (fun s hs => (hf s hs).choose_spec.hol) ht⟩

end CritFPTAS.CA1V2J.P8
end
