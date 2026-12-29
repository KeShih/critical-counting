import CritFPTAS.CA1V2_P3_Local
import CritFPTAS.CA1V2_D9
import CritFPTAS.ConcreteCA1L_W4
import CritFPTAS.ConcreteCA1L_W8

/-!
# CA-1 v2, P12. Bounds on local spin tables

The D9 multiplier has no priority factors. Its leaf projection is
the D3 projection, and the last successful label is left outside
the integrated W8 multiplier. We allow all assignments in [0,1],
including the formal configurations used in a later projection.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open AH CA2 ReadoutAsm SCAn.Poisson SC.Words SC.Phi D3 ConcreteCA1.L Finset
set_option maxHeartbeats 650000
variable {d : ℕ} (hd : 2 ≤ d)

def UnitSpins (σ : Spins d) : Prop :=
  (∀ i, 0 ≤ σ.a i ∧ σ.a i ≤ 1) ∧ (∀ i j, 0 ≤ σ.z i j ∧ σ.z i j ≤ 1)

theorem unit_formal (s n : ℕ) (I : Finset Site) : UnitSpins (formal d s n I) := by
  constructor
  · intro i
    simp only [formal]
    split_ifs <;> simp
  · intro i j
    simp only [formal]
    split_ifs <;> simp

theorem unit_physical (x : Instc d) (w : Word d x.t) (s : Source d x.t)
    (β : Beta d x.t) (I : Finset x.V) : UnitSpins (physical x w s β I) := by
  have ho (v : Option x.V) : 0 ≤ spinO I v ∧ spinO I v ≤ 1 := by
    cases v <;> simp [spinO,spinV]
    split <;> simp
  constructor
  · intro i
    simp only [physical,spinV]
    split_ifs <;> simp
  · intro i j
    simp only [physical]
    split
    · exact ho _
    · simp

def Bounded (u : Table d) (b : ℝ) : Prop := ∀ σ, UnitSpins σ → |u σ| ≤ b

include hd in
theorem mean_le {u : Table d} {b : ℝ} (hu : Bounded u b) (w : WWord d) :
    |D3.mean w u| ≤ b := by
  let I : Config w := ⟨∅,by
    rw [mem_indepSets_iff]
    exact ⟨empty_subset _,by simp [IsIndep]⟩⟩
  let q := Cat.catWt d (width w) (pins w)
  have hq (c : Config w) : 0 < q c :=
    hcWt_pos (Cat.catGraph d _) (fun v _ => Cat.catLam_pos hd v) c
  have hz : 0 < ∑ c, q c := sum_pos (fun c _ => hq c) ⟨I,mem_univ _⟩
  change |(∑ c, q c * restriction w u c) / ∑ c, q c| ≤ b
  rw [abs_div,abs_of_pos hz,div_le_iff₀ hz,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul,abs_of_pos (hq c),mul_comm b]
  exact mul_le_mul_of_nonneg_left (hu _ (unit_formal ..)) (hq c).le

include hd in
theorem projected_le {u : Table d} {b : ℝ} (hu : Bounded u b) (w : WWord d) (y : Site) :
    Bounded (projected w u y) (4 * w4C d * b) := by
  have hm := mean_le hd hu w
  have hb := (abs_nonneg _).trans hm
  have hc := (w4C_spec hd).1
  have hr : ‖fun I : Config w => restriction w u I - D3.mean w u‖ ≤ 2 * b := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c => ?_
    rw [Real.norm_eq_abs,two_mul]
    exact (abs_sub ..).trans (add_le_add (hu _ (unit_formal ..)) hm)
  have hv : ‖solve w u y‖ ≤ w4C d * (2*b) :=
    (((w4C_spec hd).2 _ _ _ (P3.zeroMean hd w u)).2 y).trans
      (mul_le_mul_of_nonneg_left hr hc)
  intro σ _
  unfold projected
  dsimp only
  split
  · rw [abs_zero]; positivity
  · refine (abs_sub ..).trans ?_
    exact (add_le_add ((abs_gExt_le (solve w u y) _).trans hv)
      ((abs_gExt_le (solve w u y) _).trans hv)).trans (le_of_eq (by ring))

include hd in
theorem y_le {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    |yInc d u v| ≤ 1 := by
  obtain ⟨hp,hq⟩ := pW_mem (d:=d) (by omega)
  change |pW d * (1-u) - v| ≤ 1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

include hd in
/-- Adapt ConcreteCA1L_W8.lean:321–356. The successful side j
is omitted from the product in D3, as it belongs to the new state. -/
theorem success_le {σ : Spins d} (h : UnitSpins σ) (q y : ℕ) (j : Fin (d-1)) :
    |successTail σ q y j| ≤ KtailT d := by
  let F := (univ : Finset (Fin (d-1))).powerset.filter fun B => j ∈ B
  let K := 1 + thetaW d * rhoW d + lamc d
  have hK : 0 ≤ K := by
    have := thetaW_pos hd
    have := one_lt_rhoW hd
    have := lamc_pos hd
    unfold K
    positivity
  have hn : (F.card : ℝ) ≤ 2 ^ (d-1) := by
    have : F.card ≤ 2 ^ (d-1) := by
      refine (card_filter_le ..).trans ?_
      rw [card_powerset,card_univ,Fintype.card_fin]
    exact_mod_cast this
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ _B ∈ F, K) ?_ ?_)
  · refine sum_le_sum fun B hB => ?_
    have hb : B.Nonempty := ⟨j,(mem_filter.mp hB).2⟩
    have ht : 1 ≤ (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
    have hu : |1 / (B.card:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity),div_le_one (by linarith)]
      exact ht
    have hc : |successCoeff d B (1 - σ.a y)| ≤ K := by
      have hh := abs_cBT_le hd B (sub_nonneg.mpr (h.1 y).2)
        (sub_le_self (1:ℝ) (h.1 y).1)
      rw [cBT,if_neg hb.ne_empty,zero_add] at hh
      exact hh
    have hp : |∏ k ∈ B.erase j, σ.side ⟨q,k⟩| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => y_le hd (h.1 q) (h.2 q k))
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hp).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hu).trans hc)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn hK

include hd in
theorem run_le (r : D3.Run d) : Bounded r.multiplier (KtailT d * thetaW d ^ r.integrated) := by
  intro σ h
  have ht := thetaW_pos hd
  have hr := one_lt_rhoW hd
  have hc := one_le_KtailT hd
  have hl := lamc_pos hd
  have htr : 0 ≤ thetaW d * rhoW d := by positivity
  have hy (i : ℕ) : |σ.path i r.dir| ≤ 1 := y_le hd (h.1 i) (h.1 _)
  have hv : |1 - σ.a r.start| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (h.1 _).2)]
    exact sub_le_self _ (h.1 _).1
  have hf : |(-1:ℝ) ^ r.len * (1 - σ.a r.start) * runRatio d (r.pattern σ)| ≤
      thetaW d ^ r.integrated := by
    obtain ⟨h0,h1⟩ := runRatio_le hd (r.pattern σ)
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg h0]
    have he : (r.pattern σ).length = r.integrated := by simp [D3.Run.pattern]
    rw [he] at h1
    exact (mul_le_of_le_one_left h0 hv).trans h1
  unfold D3.Run.multiplier
  dsimp only
  cases he : r.label with
  | some j =>
    rw [abs_mul,mul_comm (KtailT d)]
    exact mul_le_mul hf (success_le hd h _ _ _) (abs_nonneg _) (by positivity)
  | none =>
    dsimp only
    split
    · rename_i hz
      rw [show r.integrated = 0 by simp [D3.Run.integrated,he,hz],pow_zero,mul_one]
      exact (hy _).trans (by linarith)
    · have ha (b : Bool) : |aFac d b| ≤ KtailT d := by
        cases b
        · rw [aFac_unblocked,abs_of_nonneg htr]; linarith
        · rw [aFac_blocked,abs_of_pos ht]; nlinarith
      rw [abs_mul,abs_mul,mul_comm (KtailT d)]
      exact (mul_le_of_le_one_right (by positivity) (hy _)).trans
        (mul_le_mul hf (ha _) (abs_nonneg _) (by positivity))

include hd in
theorem runs_le (rs : List (D3.Run d)) :
    Bounded (runProduct rs).mul
      (KtailT d ^ rs.length * thetaW d ^ (rs.map D3.Run.integrated).sum) := by
  intro σ h
  change |(rs.map fun r => r.multiplier σ).prod| ≤ _
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,abs_mul,pow_add,pow_one]
    have hh := run_le hd r σ h
    exact (mul_le_mul hh ih (abs_nonneg _) ((abs_nonneg _).trans hh)).trans
      (le_of_eq (by ring))

include hd in
/-- A positive exhaustion integrates one fewer pivot. Charge at most
one inverse power of θ for each run to recover its full length. -/
theorem full_run (r : D3.Run d) :
    Bounded r.multiplier ((KtailT d / thetaW d) * thetaW d ^ r.len) := by
  have ht := thetaW_pos hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ht1 : thetaW d ≤ 1 := (thetaW_lt hd).le.trans
    ((div_le_one (by linarith : 0 < (d:ℝ)-1)).mpr (by linarith))
  have hn : r.len ≤ r.integrated + 1 := by unfold D3.Run.integrated; split <;> omega
  have hk : 0 ≤ KtailT d := by
    have := one_lt_rhoW hd
    have := lamc_pos hd
    unfold KtailT
    positivity
  intro σ h
  refine (run_le hd r σ h).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 hn) hk

include hd in
theorem full_runs (rs : List (D3.Run d)) :
    Bounded (runProduct rs).mul
      ((KtailT d / thetaW d) ^ rs.length * thetaW d ^ (rs.map D3.Run.len).sum) := by
  intro σ h
  change |(rs.map fun r => r.multiplier σ).prod| ≤ _
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,abs_mul,pow_add,pow_one]
    have hh := full_run hd r σ h
    exact (mul_le_mul hh ih (abs_nonneg _) ((abs_nonneg _).trans hh)).trans
      (le_of_eq (by ring))

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

def matchesSlots (I : Part d x.t) (β : Beta d x.t) : Prop :=
  (D8.sides I.hist).map (D8.imageSlot x w I.hist.src β) = (D8.resolved I).map some

open Classical in
def slotFraction (dir : Bool) (I : Part d x.t) : ℝ :=
  if dir then 1 else
    ((univ.filter (matchesSlots x w I)).card : ℝ) / Fintype.card (Beta d x.t)

/-- Preserve the joint slot indicator when taking absolute values.
For a D terminal there is only the vacant evaluation. -/
theorem replay_le (η : Ω L p x) (dir : Bool) (I : Part d x.t) {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ l, D9.layer L p I.hist = some l → Bounded (D9.evaluate I.hist l) b) :
    ‖D9.replay L p x w η dir I‖ ≤ b * slotFraction x w dir I := by
  classical
  have hsg : ‖PhiIn.sgnC I.recd.base.sgn‖ = 1 := by unfold PhiIn.sgnC; split <;> simp
  unfold D9.replay
  cases he : D9.layer L p I.hist with
  | none =>
    rw [norm_zero]
    unfold slotFraction
    split <;> positivity
  | some l =>
    dsimp only
    rw [norm_mul,hsg,one_mul,Complex.norm_real,Real.norm_eq_abs]
    cases dir with
    | true =>
      simp only [slotFraction,if_true,mul_one]
      exact hl l he _ (by simp [UnitSpins])
    | false =>
      simp only [slotFraction,Bool.false_eq_true,if_false,abs_div,abs_of_nonneg
        (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Beta d x.t))),← mul_div_assoc]
      refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (by positivity)
      rw [mul_comm b,← nsmul_eq_mul,← sum_const, sum_filter]
      refine sum_le_sum fun β _ => ?_
      unfold matchesSlots
      split
      · exact hl l he _ (unit_physical ..)
      · exact abs_zero.le

end CritFPTAS.CA1V2J.P12
end
