import CritFPTAS.SCChainDefs

/-!
# SC-CHAIN node `r9_pointwise` (`proof/chain.md:144–152`), proved sorry-free

`(R9)` from `(R1)` (`H_r1`) and `(R3)` (`H_r3`). Vacating one pivot costs a factor `q` in
`statLaw` and, by multiaffine zeroing with the cube gradient bound `‖g_i‖ ≤ η + gM_i`, a bounded
factor in `F` at pivots whose `gM`-mass is at most one; so the conditional active law gives such
roots and pairs a fixed probability of being active. Averaging `(R1)` on active roots bounds
`‖μ‖²` and the discounted Hessian sum by `Mbar`; the other roots cost `O(d² ∑ gM²)`. `(R3)` at
`cFun ≡ 1` bounds `|log J|`, and the `o_m(1) ‖μ‖²` error is absorbed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

/-! ### Elementary chain facts -/

section chainflip

variable {d : ℕ}

private lemma pd_nonneg' : 0 ≤ pd d := by unfold pd; positivity

private lemma pd_le_half (hd : 2 ≤ d) : pd d ≤ 1 / 2 := by
  unfold pd
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact one_div_le_one_div_of_le (by norm_num) this

private lemma pd_le_qd (hd : 2 ≤ d) : pd d ≤ qd d := by
  have h1 := pd_add_qd (d := d) (by omega)
  have h2 := pd_le_half hd
  linarith

private lemma trans_out (hd : 2 ≤ d) (x y : Bool) :
    qd d * chainTrans d x y ≤ chainTrans d false y := by
  have hq := qd_pos hd
  have hq1 := (qd_lt_one hd).le
  have hp : 0 ≤ pd d := pd_nonneg'
  cases x <;> cases y <;> simp [chainTrans] <;> nlinarith

private lemma trans_in (hd : 2 ≤ d) (x y : Bool) :
    chainTrans d x y ≤ chainTrans d x false := by
  have hpq := pd_le_qd hd
  have hq := qd_pos hd
  cases x <;> cases y <;> simp [chainTrans] <;> linarith

private lemma init_le (hd : 2 ≤ d) (x : Bool) : chainInit d x ≤ chainInit d false := by
  have h2 : (2 : ℝ) ≤ d + 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h : p0 d ≤ 1 / 2 := by
    unfold p0; exact one_div_le_one_div_of_le (by norm_num) h2
  cases x <;> simp [chainInit] <;> linarith

/-- Vacating one site of the stationary chain costs at most a factor `q`. -/
private lemma statLaw_flip (hd : 2 ≤ d) :
    ∀ (t : ℕ) (a : Fin t → Bool) (k : Fin t),
      qd d * statLaw d t a ≤ statLaw d t (Function.update a k false)
  | 0, _, k => k.elim0
  | t + 1, a, k => by
    have hq := qd_pos hd
    have hq1 := (qd_lt_one hd).le
    have hedge : ∀ e : Fin t,
        (if e.castSucc = k then qd d else 1) * chainTrans d (a e.castSucc) (a e.succ) ≤
          chainTrans d (Function.update a k false e.castSucc)
            (Function.update a k false e.succ) := by
      intro e
      by_cases h1 : e.castSucc = k
      · have h2 : e.succ ≠ k := by
          rw [← h1]; exact Fin.castSucc_lt_succ.ne'
        rw [if_pos h1, Function.update_of_ne h2, h1, Function.update_self]
        exact trans_out hd _ _
      · rw [if_neg h1, one_mul, Function.update_of_ne h1]
        by_cases h2 : e.succ = k
        · rw [h2, Function.update_self]
          exact trans_in hd _ _
        · rw [Function.update_of_ne h2]
    have hprod : qd d ≤ ∏ e : Fin t, (if e.castSucc = k then qd d else 1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hc : (univ.filter (fun e : Fin t => e.castSucc = k)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        simp only [mem_filter] at hx hy
        exact Fin.castSucc_injective _ (hx.2.trans hy.2.symm)
      calc qd d = qd d ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_of_le_one hq.le hq1 hc
    have hinit : chainInit d (a 0) ≤ chainInit d (Function.update a k false 0) := by
      by_cases h : (0 : Fin (t + 1)) = k
      · rw [h, Function.update_self]; exact init_le hd _
      · rw [Function.update_of_ne h]
    have hP0 : 0 ≤ ∏ e : Fin t, chainTrans d (a e.castSucc) (a e.succ) :=
      Finset.prod_nonneg fun e _ => chainTrans_nonneg hd _ _
    have hI0 : 0 ≤ chainInit d (a 0) := chainInit_nonneg hd _
    simp only [statLaw]
    calc qd d * (chainInit d (a 0) * ∏ e : Fin t, chainTrans d (a e.castSucc) (a e.succ))
        ≤ chainInit d (a 0) * ((∏ e : Fin t, (if e.castSucc = k then qd d else 1)) *
            ∏ e : Fin t, chainTrans d (a e.castSucc) (a e.succ)) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hP0) hI0
      _ = chainInit d (a 0) * ∏ e : Fin t, ((if e.castSucc = k then qd d else 1) *
            chainTrans d (a e.castSucc) (a e.succ)) := by rw [Finset.prod_mul_distrib]
      _ ≤ chainInit d (Function.update a k false 0) * ∏ e : Fin t,
            chainTrans d (Function.update a k false e.castSucc)
              (Function.update a k false e.succ) := by
          have hnn : ∀ e : Fin t, 0 ≤ (if e.castSucc = k then qd d else 1) *
              chainTrans d (a e.castSucc) (a e.succ) := fun e =>
            mul_nonneg (by split_ifs <;> linarith) (chainTrans_nonneg hd _ _)
          exact mul_le_mul hinit (Finset.prod_le_prod₀ (fun e _ => hnn e) (fun e _ => hedge e))
            (Finset.prod_nonneg fun e _ => hnn e) (chainInit_nonneg hd _)

/-- `boolSeq` takes values in `[0, 1]`. -/
private lemma boolSeq_mem' {t : ℕ} (I : Fin t → Bool) (m : ℕ) :
    0 ≤ boolSeq I m ∧ boolSeq I m ≤ 1 := by
  unfold boolSeq; split_ifs <;> simp

/-- Pointwise effect of `Function.update` on `boolSeq`. -/
private lemma boolSeq_update' {t : ℕ} (I : Fin t → Bool) (k : Fin t) (a : Bool) (m : ℕ) :
    boolSeq (Function.update I k a) m = if m = k.val then b2r a else boolSeq I m := by
  unfold boolSeq b2r
  by_cases hm : m < t
  · by_cases hk : m = k.val
    · have : (⟨m, hm⟩ : Fin t) = k := Fin.ext hk
      simp [hk]
    · have : (⟨m, hm⟩ : Fin t) ≠ k := fun e => hk (congrArg Fin.val e)
      simp [hm, hk, this]
  · have : m ≠ k.val := fun e => hm (e ▸ k.isLt)
    simp [hm, this]

/-- Summing `f ∘ (· ← 0 at k)` counts each vacant configuration twice. -/
private lemma sum_flip {t : ℕ} (k : Fin t) (f : (Fin t → Bool) → ℝ) :
    ∑ I, f (Function.update I k false) = 2 * ∑ I, (if I k = false then f I else 0) := by
  have hinv : Function.Involutive (fun I : Fin t → Bool => Function.update I k (!I k)) := by
    intro I; funext j
    by_cases h : j = k
    · subst h; simp
    · simp [Function.update_of_ne h]
  have h1 : ∀ I : Fin t → Bool, f (Function.update I k false) =
      (if I k = false then f I else 0) +
        (if I k = true then f (Function.update I k false) else 0) := by
    intro I
    cases h : I k
    · have : Function.update I k false = I := by rw [← h, Function.update_eq_self]
      simp [this]
    · simp
  have h2 : ∑ I : Fin t → Bool, (if I k = true then f (Function.update I k false) else 0) =
      ∑ I : Fin t → Bool, (if I k = false then f I else 0) := by
    rw [← Equiv.sum_comp (hinv.toPerm _) (fun I => if I k = false then f I else 0)]
    refine sum_congr rfl fun I _ => ?_
    simp only [Function.Involutive.coe_toPerm, Function.update_self]
    cases h : I k <;> simp
  rw [Finset.sum_congr rfl (fun I _ => h1 I), sum_add_distrib, h2]
  ring

/-- Probability lower bound: two flips each cost at most `c`, so the vacant event has mass `≥ 1/(4c²)`. -/
private lemma prob_lb {t : ℕ} (w : (Fin t → Bool) → ℝ) (hw : ∀ I, 0 ≤ w I) (c : ℝ) (hc : 0 ≤ c)
    (k l : Fin t) (hk : ∀ I, w I ≤ c * w (Function.update I k false))
    (hl : ∀ I, w I ≤ c * w (Function.update I l false)) :
    ∑ I, w I ≤ 4 * c ^ 2 * ∑ I, (if I k = false ∧ I l = false then w I else 0) := by
  have s1 : ∑ I, w I ≤ c * (2 * ∑ I, (if I k = false then w I else 0)) := by
    rw [← sum_flip k w, mul_sum]; exact sum_le_sum fun I _ => hk I
  obtain ⟨h, hh⟩ : ∃ h : (Fin t → Bool) → ℝ, ∀ J, h J = if J k = false then w J else 0 :=
    ⟨_, fun _ => rfl⟩
  have s2 : ∑ I, (if I k = false then w I else 0) ≤ c * ∑ I, h (Function.update I l false) := by
    rw [mul_sum]
    refine sum_le_sum fun I _ => ?_
    by_cases hI : I k = false
    · have hk' : (Function.update I l false) k = false := by
        by_cases hkl : k = l
        · subst hkl; simp
        · rw [Function.update_of_ne hkl]; exact hI
      rw [if_pos hI, hh, if_pos hk']
      exact hl I
    · rw [if_neg hI]
      exact mul_nonneg hc (by rw [hh]; split_ifs; exacts [hw _, le_rfl])
  have s4 : ∑ I, (if I l = false then h I else 0) =
      ∑ I, (if I k = false ∧ I l = false then w I else 0) := by
    refine sum_congr rfl fun I _ => ?_
    rw [hh]
    by_cases h1 : I k = false <;> by_cases h2 : I l = false <;> simp [h1, h2]
  rw [sum_flip l h, s4] at s2
  calc ∑ I, w I ≤ c * (2 * ∑ I, (if I k = false then w I else 0)) := s1
    _ ≤ c * (2 * (c * (2 * ∑ I, (if I k = false ∧ I l = false then w I else 0)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 zero_le_two) hc
    _ = 4 * c ^ 2 * ∑ I, (if I k = false ∧ I l = false then w I else 0) := by ring

end chainflip

/-! ### Multiaffine zeroing on the real cube -/

section zeroing

variable {V : Type*} [DecidableEq V]

private lemma cl_upd (z : V → ℝ) (i : V) (r : ℝ) :
    Function.update (SCSparse.cl z) i (r : ℂ) = SCSparse.cl (Function.update z i r) := by
  funext v
  by_cases h : v = i
  · subst h; simp [SCSparse.cl]
  · simp [SCSparse.cl, Function.update_of_ne h]

/-- One zeroing step: `F(z) ≤ F(z_a ← 0) (1 + ‖∂_a log F(z_a ← 0)‖)` on the real cube. -/
private lemma F_step {Y : Finset V} {F : (V → ℂ) → ℂ} (hMA : SCSparse.IsMultiAffine Y F)
    (hpos : ∀ y : V → ℝ, (∀ i ∈ Y, 0 ≤ y i ∧ y i ≤ 1) →
      (F (SCSparse.cl y)).im = 0 ∧ 0 < (F (SCSparse.cl y)).re)
    {z : V → ℝ} (hz : ∀ v ∈ Y, 0 ≤ z v ∧ z v ≤ 1) {a : V} (ha : a ∈ Y) :
    (F (SCSparse.cl z)).re ≤ (F (SCSparse.cl (Function.update z a 0))).re *
      (1 + ‖SCSparse.gradLog F a (SCSparse.cl (Function.update z a 0))‖) := by
  have hz0 : ∀ v ∈ Y, 0 ≤ Function.update z a 0 v ∧ Function.update z a 0 v ≤ 1 := fun v hv => by
    by_cases h : v = a
    · subst h; simp
    · simpa [Function.update_of_ne h] using hz v hv
  obtain ⟨him, hre⟩ := hpos _ hz0
  have hF0 : F (SCSparse.cl (Function.update z a 0)) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hre; exact lt_irrefl _ hre
  have e0 : Function.update (SCSparse.cl z) a 0 = SCSparse.cl (Function.update z a 0) := by
    have := cl_upd z a 0; rwa [Complex.ofReal_zero] at this
  have e1 : SCSparse.dPart F a (SCSparse.cl z) =
      SCSparse.dPart F a (SCSparse.cl (Function.update z a 0)) := by
    unfold SCSparse.dPart; rw [← e0, Function.update_idem, Function.update_idem]
  have hcz : SCSparse.cl z a = (z a : ℂ) := rfl
  have key : F (SCSparse.cl z) = F (SCSparse.cl (Function.update z a 0)) *
      (1 + (z a : ℂ) * SCSparse.gradLog F a (SCSparse.cl (Function.update z a 0))) := by
    rw [hMA.2 a ha (SCSparse.cl z), e0, e1, hcz]
    unfold SCSparse.gradLog
    field_simp
  rw [key, Complex.mul_re, him, zero_mul, sub_zero]
  apply mul_le_mul_of_nonneg_left _ hre.le
  have h1 : (1 + (z a : ℂ) * SCSparse.gradLog F a (SCSparse.cl (Function.update z a 0))).re =
      1 + z a * (SCSparse.gradLog F a (SCSparse.cl (Function.update z a 0))).re := by
    simp [Complex.mul_re]
  rw [h1]
  have h2 := Complex.re_le_norm (SCSparse.gradLog F a (SCSparse.cl (Function.update z a 0)))
  have h3 := norm_nonneg (SCSparse.gradLog F a (SCSparse.cl (Function.update z a 0)))
  have h4 := hz a ha
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.1, mul_le_mul_of_nonneg_right h4.2 h3]

/-- Iterated zeroing of the coordinates in `S ⊆ Y`. -/
private lemma F_zero {Y : Finset V} {F : (V → ℂ) → ℂ} (hMA : SCSparse.IsMultiAffine Y F)
    (hpos : ∀ y : V → ℝ, (∀ i ∈ Y, 0 ≤ y i ∧ y i ≤ 1) →
      (F (SCSparse.cl y)).im = 0 ∧ 0 < (F (SCSparse.cl y)).re)
    (K : V → ℝ)
    (hK : ∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y,
      ‖SCSparse.gradLog F i (SCSparse.cl y)‖ ≤ K i) :
    ∀ S : Finset V, S ⊆ Y → ∀ z : V → ℝ, (∀ v ∈ Y, 0 ≤ z v ∧ z v ≤ 1) →
      (F (SCSparse.cl z)).re ≤
        (F (SCSparse.cl (fun i => if i ∈ S then 0 else z i))).re * ∏ i ∈ S, (1 + K i) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ z _; simp
  | insert a S ha ih =>
    intro hS z hz
    have hS' : S ⊆ Y := (subset_insert a S).trans hS
    have haY : a ∈ Y := hS (mem_insert_self a S)
    have hz' : ∀ v ∈ Y, 0 ≤ (fun i => if i ∈ S then (0 : ℝ) else z i) v ∧
        (fun i => if i ∈ S then (0 : ℝ) else z i) v ≤ 1 := by
      intro v hv; simp only; split_ifs
      · simp
      · exact hz v hv
    have hz'' : ∀ v ∈ Y, 0 ≤ Function.update (fun i => if i ∈ S then (0 : ℝ) else z i) a 0 v ∧
        Function.update (fun i => if i ∈ S then (0 : ℝ) else z i) a 0 v ≤ 1 := fun v hv => by
      by_cases h : v = a
      · subst h; simp
      · rw [Function.update_of_ne h]; exact hz' v hv
    have e : (fun i => if i ∈ insert a S then (0 : ℝ) else z i) =
        Function.update (fun i => if i ∈ S then (0 : ℝ) else z i) a 0 := by
      funext i
      by_cases h : i = a
      · subst h; simp
      · simp [h]
    have h1 := ih hS' z hz
    have h2 := F_step hMA hpos hz' haY
    have h3 := hK _ hz'' a haY
    have hK0 : ∀ i ∈ Y, 0 ≤ 1 + K i := fun i hi => by
      linarith [hK z hz i hi, norm_nonneg (SCSparse.gradLog F i (SCSparse.cl z))]
    have hP : 0 ≤ ∏ i ∈ S, (1 + K i) := prod_nonneg fun i hi => hK0 i (hS' hi)
    have hFu := (hpos _ hz'').2
    rw [e, prod_insert ha]
    calc (F (SCSparse.cl z)).re
        ≤ (F (SCSparse.cl (fun i => if i ∈ S then (0 : ℝ) else z i))).re * ∏ i ∈ S, (1 + K i) := h1
      _ ≤ ((F (SCSparse.cl (Function.update (fun i => if i ∈ S then (0 : ℝ) else z i) a 0))).re *
            (1 + ‖SCSparse.gradLog F a (SCSparse.cl
              (Function.update (fun i => if i ∈ S then (0 : ℝ) else z i) a 0))‖)) *
            ∏ i ∈ S, (1 + K i) := mul_le_mul_of_nonneg_right h2 hP
      _ ≤ ((F (SCSparse.cl (Function.update (fun i => if i ∈ S then (0 : ℝ) else z i) a 0))).re *
            (1 + K a)) * ∏ i ∈ S, (1 + K i) := by
          apply mul_le_mul_of_nonneg_right _ hP
          apply mul_le_mul_of_nonneg_left _ hFu.le
          linarith
      _ = _ := by ring

end zeroing

/-! ### Chain labels and the active indicator -/

section labels

variable {V : Type*} [DecidableEq V] {d : ℕ}

private lemma chainY_mem {t : ℕ} (u : V → ℝ) (Y : Finset V) (kFun : V → ℕ) (I : Fin t → Bool) :
    ∀ v ∈ Y, 0 ≤ chainY d u Y kFun (fun _ => 1) I v ∧ chainY d u Y kFun (fun _ => 1) I v ≤ 1 := by
  intro v hv
  have := boolSeq_mem' I (kFun v)
  simp only [chainY, if_pos hv]
  constructor <;> linarith [this.1, this.2]

private lemma chainY_flip {t : ℕ} (u : V → ℝ) (Y : Finset V) (kFun : V → ℕ) (I : Fin t → Bool)
    (k : Fin t) :
    chainY d u Y kFun (fun _ => 1) (Function.update I k false) =
      fun i => if i ∈ Y.filter (fun i => kFun i = k.val) then 0
        else chainY d u Y kFun (fun _ => 1) I i := by
  funext i
  simp only [chainY, mem_filter, boolSeq_update']
  by_cases hi : i ∈ Y <;> by_cases hk : kFun i = k.val <;> simp [hi, hk, b2r]

/-- Indicator that root `i` is active (`I_{k(i)} = 0`). -/
private def actI {t : ℕ} (kFun : V → ℕ) (I : Fin t → Bool) (i : V) : ℝ :=
  if boolSeq I (kFun i) = 0 then 1 else 0

private lemma actI_mem {t : ℕ} (kFun : V → ℕ) (I : Fin t → Bool) (i : V) :
    0 ≤ actI kFun I i ∧ actI kFun I i ≤ 1 := by
  unfold actI; split_ifs <;> norm_num

private lemma actI_eq {t : ℕ} (kFun : V → ℕ) (I : Fin t → Bool) (i : V) (h : kFun i < t) :
    actI kFun I i = if I ⟨kFun i, h⟩ = false then 1 else 0 := by
  unfold actI boolSeq; rw [dif_pos h]; cases I ⟨kFun i, h⟩ <;> simp

private lemma sum_activeY {t : ℕ} (Y : Finset V) (kFun : V → ℕ) (I : Fin t → Bool) (f : V → ℝ) :
    ∑ i ∈ activeY Y kFun I, f i = ∑ i ∈ Y, actI kFun I i * f i := by
  unfold activeY actI
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma sum2_activeY {t : ℕ} (Y : Finset V) (kFun : V → ℕ) (I : Fin t → Bool)
    (f : V → V → ℝ) :
    ∑ i ∈ activeY Y kFun I, ∑ j ∈ (activeY Y kFun I).erase i, f i j =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, actI kFun I i * actI kFun I j * f i j := by
  unfold activeY actI
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [← filter_erase, sum_filter]
  by_cases h : boolSeq I (kFun i) = 0
  · rw [if_pos h]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : boolSeq I (kFun j) = 0 <;> simp [h, hj]
  · rw [if_neg h]; simp [h]

/-- Vacating pivot `k`: `w(I) ≤ e^{∑_{k(i)=k} K_i}/q · w(I_k ← 0)` for `w = statLaw · F(y^I)`. -/
private lemma w_flip_aux (hd : 2 ≤ d) {t : ℕ} {Y : Finset V} {F : (V → ℂ) → ℂ}
    (hMA : SCSparse.IsMultiAffine Y F)
    (hpos : ∀ y : V → ℝ, (∀ i ∈ Y, 0 ≤ y i ∧ y i ≤ 1) →
      (F (SCSparse.cl y)).im = 0 ∧ 0 < (F (SCSparse.cl y)).re)
    (u : V → ℝ) (kFun : V → ℕ) (K : V → ℝ)
    (hK : ∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y,
      ‖SCSparse.gradLog F i (SCSparse.cl y)‖ ≤ K i) (I : Fin t → Bool) (k : Fin t) :
    statLaw d t I * (F (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re ≤
      (Real.exp (∑ i ∈ Y.filter (fun i => kFun i = k.val), K i) / qd d) *
        (statLaw d t (Function.update I k false) *
          (F (SCSparse.cl (chainY d u Y kFun (fun _ => 1) (Function.update I k false)))).re) := by
  have hq := qd_pos hd
  have hcube := chainY_mem (d := d) u Y kFun I
  have hcube' := chainY_mem (d := d) u Y kFun (Function.update I k false)
  have hK0 : ∀ i ∈ Y, 0 ≤ 1 + K i := fun i hi => by
    linarith [hK _ hcube i hi,
      norm_nonneg (SCSparse.gradLog F i (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I)))]
  have hF : (F (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re ≤
      (F (SCSparse.cl (chainY d u Y kFun (fun _ => 1) (Function.update I k false)))).re *
        ∏ i ∈ Y.filter (fun i => kFun i = k.val), (1 + K i) := by
    rw [chainY_flip]
    exact F_zero hMA hpos K hK _ (filter_subset _ Y) _ hcube
  have hprod : ∏ i ∈ Y.filter (fun i => kFun i = k.val), (1 + K i) ≤
      Real.exp (∑ i ∈ Y.filter (fun i => kFun i = k.val), K i) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i hi => hK0 i (mem_filter.1 hi).1)
      (fun i _ => by linarith [Real.add_one_le_exp (K i)])
  have hsl := statLaw_flip hd t I k
  have hF1 := (hpos _ hcube').2
  have hF0 := (hpos _ hcube).2
  have hb := hF.trans (mul_le_mul_of_nonneg_left hprod hF1.le)
  have ha : statLaw d t I ≤ statLaw d t (Function.update I k false) / qd d := by
    rw [le_div_iff₀ hq]; linarith
  calc statLaw d t I * (F (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re
      ≤ (statLaw d t (Function.update I k false) / qd d) *
        ((F (SCSparse.cl (chainY d u Y kFun (fun _ => 1) (Function.update I k false)))).re *
          Real.exp (∑ i ∈ Y.filter (fun i => kFun i = k.val), K i)) :=
        mul_le_mul ha hb hF0.le (div_nonneg (statLaw_nonneg hd t _) hq.le)
    _ = _ := by ring

end labels

/-! ### Finite sums -/

section sums

variable {V : Type*} [DecidableEq V]

private lemma sum_pow_le_two {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (T : Finset ℕ) :
    ∑ n ∈ T, p ^ n ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, T ⊆ range N := ⟨T.sup id + 1, fun n hn => by
    rw [mem_range]; exact Nat.lt_succ_of_le (le_sup (f := id) hn)⟩
  have hS : 0 ≤ ∑ n ∈ range N, p ^ n := sum_nonneg fun _ _ => pow_nonneg hp0 _
  have h1 : (∑ n ∈ range N, p ^ n) * (1 - p) ≤ 1 := by
    have := geom_sum_mul p N
    have hpN : 0 ≤ p ^ N := pow_nonneg hp0 _
    nlinarith
  calc ∑ n ∈ T, p ^ n ≤ ∑ n ∈ range N, p ^ n :=
        sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => pow_nonneg hp0 _)
    _ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - p by linarith) hS]

private lemma sum_pow_dist_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (a : ℕ) (T : Finset ℕ) :
    ∑ k ∈ T, p ^ idxDist a k ≤ 4 := by
  rw [← sum_filter_add_sum_filter_not T (fun k => k ≤ a)]
  have h1 : ∑ k ∈ T.filter (fun k => k ≤ a), p ^ idxDist a k =
      ∑ n ∈ (T.filter (fun k => k ≤ a)).image (fun k => a - k), p ^ n := by
    rw [sum_image]
    · refine sum_congr rfl fun k hk => ?_
      have := (mem_filter.1 hk).2
      congr 1; unfold idxDist; omega
    · intro x hx y hy hxy
      have := (mem_filter.1 hx).2; have := (mem_filter.1 hy).2
      simp only at hxy; omega
  have h2 : ∑ k ∈ T.filter (fun k => ¬ k ≤ a), p ^ idxDist a k =
      ∑ n ∈ (T.filter (fun k => ¬ k ≤ a)).image (fun k => k - a), p ^ n := by
    rw [sum_image]
    · refine sum_congr rfl fun k hk => ?_
      have := (mem_filter.1 hk).2
      congr 1; unfold idxDist; omega
    · intro x hx y hy hxy
      have := (mem_filter.1 hx).2; have := (mem_filter.1 hy).2
      simp only at hxy; omega
  rw [h1, h2]
  linarith [sum_pow_le_two hp0 hp ((T.filter (fun k => k ≤ a)).image (fun k => a - k)),
    sum_pow_le_two hp0 hp ((T.filter (fun k => ¬ k ≤ a)).image (fun k => k - a))]

/-- Geometric lag sum over retained roots with multiplicity `≤ d`. -/
private lemma sum_pow_roots {d : ℕ} (hd : 2 ≤ d) (Y : Finset V) (kFun : V → ℕ)
    (hmult : ∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d) (a : ℕ) :
    ∑ j ∈ Y, pd d ^ idxDist a (kFun j) ≤ 4 * d := by
  rw [sum_comp (fun k => pd d ^ idxDist a k) kFun]
  calc ∑ k ∈ Y.image kFun, (Y.filter (fun j => kFun j = k)).card • pd d ^ idxDist a k
      ≤ ∑ k ∈ Y.image kFun, (d : ℝ) * pd d ^ idxDist a k := by
        refine sum_le_sum fun k _ => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult k)
          (pow_nonneg pd_nonneg' _)
    _ = (d : ℝ) * ∑ k ∈ Y.image kFun, pd d ^ idxDist a k := (mul_sum _ _ _).symm
    _ ≤ (d : ℝ) * 4 := mul_le_mul_of_nonneg_left
        (sum_pow_dist_le pd_nonneg' (pd_le_half hd) a _) (Nat.cast_nonneg d)
    _ = 4 * d := by ring

private lemma sum_sym_amgm (Y : Finset V) (a : V → V → ℝ) (x : V → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (hs : ∀ i j, a i j = a j i) :
    ∑ i ∈ Y, ∑ j ∈ Y, a i j * x i * x j ≤ ∑ i ∈ Y, x i ^ 2 * ∑ j ∈ Y, a i j := by
  have h1 : ∀ i j, a i j * x i * x j ≤ (a i j * x i ^ 2 + a j i * x j ^ 2) / 2 := by
    intro i j; rw [← hs i j]; nlinarith [mul_nonneg (ha i j) (sq_nonneg (x i - x j))]
  have hswap : ∑ i ∈ Y, ∑ j ∈ Y, a j i * x j ^ 2 = ∑ i ∈ Y, ∑ j ∈ Y, a i j * x i ^ 2 :=
    Finset.sum_comm
  calc ∑ i ∈ Y, ∑ j ∈ Y, a i j * x i * x j
      ≤ ∑ i ∈ Y, ∑ j ∈ Y, (a i j * x i ^ 2 + a j i * x j ^ 2) / 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = ((∑ i ∈ Y, ∑ j ∈ Y, a i j * x i ^ 2) + ∑ i ∈ Y, ∑ j ∈ Y, a j i * x j ^ 2) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_div]
    _ = ∑ i ∈ Y, x i ^ 2 * ∑ j ∈ Y, a i j := by
        rw [hswap, add_self_div_two]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring

private lemma sum_erase_swap (Y : Finset V) (f : V → V → ℝ) :
    ∑ i ∈ Y, ∑ j ∈ Y.erase i, f i j = ∑ j ∈ Y, ∑ i ∈ Y.erase j, f i j := by
  have h : ∀ g : V → V → ℝ,
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, g i j = ∑ i ∈ Y, ∑ j ∈ Y, g i j - ∑ i ∈ Y, g i i := by
    intro g; rw [← sum_sub_distrib]; exact sum_congr rfl fun i hi => sum_erase_eq_sub hi
  rw [h f, h (fun i j => f j i), sum_comm]

end sums

/-! ### The `|log J|` bound from `(R3)` -/

section logJ

variable {V : Type*} [DecidableEq V] {d : ℕ}

private lemma logJ_bound (hd : 2 ≤ d) (Y : Finset V) (kFun : V → ℕ)
    (hmult : ∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d) (μ : V → ℂ) (h : V → V → ℂ)
    (cFun : ℕ → ℝ) (hc : ∀ k, 0 ≤ cFun k ∧ cFun k ≤ 1) (L R : ℝ)
    (h3 : |L - (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y.erase i,
        ((h i j).re + (μ i).re * (μ j).re) * cFun (kFun i) * cFun (kFun j) *
          (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))| ≤ R) :
    |L| ≤ R + (∑ i ∈ Y, ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) * ‖h i j‖ +
      4 * d * ∑ i ∈ Y, ‖μ i‖ ^ 2) := by
  have hp0 := p0_pos d
  have hp1 := p0_lt_one (d := d) (by omega)
  have hpp : 0 ≤ p0 d * (1 - p0 d) := by nlinarith
  have hpp1 : p0 d * (1 - p0 d) ≤ 1 := by nlinarith
  have hterm : ∀ i j, |((h i j).re + (μ i).re * (μ j).re) * cFun (kFun i) * cFun (kFun j) *
      (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))| ≤
      pd d ^ idxDist (kFun i) (kFun j) * ‖h i j‖ +
        pd d ^ idxDist (kFun i) (kFun j) * (‖μ i‖ * ‖μ j‖) := by
    intro i j
    have hA : |(h i j).re + (μ i).re * (μ j).re| ≤ ‖h i j‖ + ‖μ i‖ * ‖μ j‖ := by
      refine (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) ?_)
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _) (abs_nonneg _)
        (norm_nonneg _)
    have hP : |p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)| ≤
        pd d ^ idxDist (kFun i) (kFun j) := by
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (pd_nonneg' (d := d)), abs_of_nonneg hpp]
      exact mul_le_of_le_one_left (pow_nonneg pd_nonneg' _) hpp1
    have hci : |cFun (kFun i)| ≤ 1 := abs_le.mpr ⟨by linarith [(hc (kFun i)).1], (hc (kFun i)).2⟩
    have hcj : |cFun (kFun j)| ≤ 1 := abs_le.mpr ⟨by linarith [(hc (kFun j)).1], (hc (kFun j)).2⟩
    rw [abs_mul, abs_mul, abs_mul]
    calc |(h i j).re + (μ i).re * (μ j).re| * |cFun (kFun i)| * |cFun (kFun j)| *
          |p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)|
        ≤ (‖h i j‖ + ‖μ i‖ * ‖μ j‖) * 1 * 1 * pd d ^ idxDist (kFun i) (kFun j) := by
          gcongr
      _ = _ := by ring
  have hQ : |(1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y.erase i,
        ((h i j).re + (μ i).re * (μ j).re) * cFun (kFun i) * cFun (kFun j) *
          (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))| ≤
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) * ‖h i j‖ +
        ∑ i ∈ Y, ∑ j ∈ Y, pd d ^ idxDist (kFun i) (kFun j) * ‖μ i‖ * ‖μ j‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hs1 := Finset.abs_sum_le_sum_abs (fun i => ∑ j ∈ Y.erase i,
        ((h i j).re + (μ i).re * (μ j).re) * cFun (kFun i) * cFun (kFun j) *
          (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))) Y
    have hs2 : ∑ i ∈ Y, |∑ j ∈ Y.erase i,
        ((h i j).re + (μ i).re * (μ j).re) * cFun (kFun i) * cFun (kFun j) *
          (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))| ≤
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, (pd d ^ idxDist (kFun i) (kFun j) * ‖h i j‖ +
          pd d ^ idxDist (kFun i) (kFun j) * (‖μ i‖ * ‖μ j‖)) :=
      sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hterm i j)
    have hs3 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) * (‖μ i‖ * ‖μ j‖) ≤
        ∑ i ∈ Y, ∑ j ∈ Y, pd d ^ idxDist (kFun i) (kFun j) * ‖μ i‖ * ‖μ j‖ := by
      refine sum_le_sum fun i _ => ?_
      calc ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) * (‖μ i‖ * ‖μ j‖)
          ≤ ∑ j ∈ Y, pd d ^ idxDist (kFun i) (kFun j) * (‖μ i‖ * ‖μ j‖) :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ =>
              mul_nonneg (pow_nonneg pd_nonneg' _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := sum_congr rfl fun j _ => by ring
    have hsplit : ∑ i ∈ Y, ∑ j ∈ Y.erase i, (pd d ^ idxDist (kFun i) (kFun j) * ‖h i j‖ +
          pd d ^ idxDist (kFun i) (kFun j) * (‖μ i‖ * ‖μ j‖)) =
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) * ‖h i j‖ +
          ∑ i ∈ Y, ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) * (‖μ i‖ * ‖μ j‖) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => sum_add_distrib
    have hnn : 0 ≤ |∑ i ∈ Y, ∑ j ∈ Y.erase i,
        ((h i j).re + (μ i).re * (μ j).re) * cFun (kFun i) * cFun (kFun j) *
          (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))| := abs_nonneg _
    linarith
  have hsym : ∑ i ∈ Y, ∑ j ∈ Y, pd d ^ idxDist (kFun i) (kFun j) * ‖μ i‖ * ‖μ j‖ ≤
      ∑ i ∈ Y, ‖μ i‖ ^ 2 * ∑ j ∈ Y, pd d ^ idxDist (kFun i) (kFun j) :=
    sum_sym_amgm Y (fun i j => pd d ^ idxDist (kFun i) (kFun j)) (fun i => ‖μ i‖)
      (fun _ _ => pow_nonneg pd_nonneg' _)
      (fun i j => by simp only [idxDist, Nat.add_comm])
  have hgeo : ∑ i ∈ Y, ‖μ i‖ ^ 2 * ∑ j ∈ Y, pd d ^ idxDist (kFun i) (kFun j) ≤
      4 * d * ∑ i ∈ Y, ‖μ i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (sum_pow_roots hd Y kFun hmult (kFun i)) (sq_nonneg ‖μ i‖)
    linarith
  have htri := abs_sub_abs_le_abs_sub L ((1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y.erase i,
        ((h i j).re + (μ i).re * (μ j).re) * cFun (kFun i) * cFun (kFun j) *
          (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)))
  linarith

end logJ

/-! ### The abstract averaging bound -/

/-- The flip constant `4 (e^{d+1}/q)²`. -/
private def cP (d : ℕ) : ℝ := 4 * (Real.exp ((d : ℝ) + 1) / qd d) ^ 2

private lemma cP_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cP d := by
  have := qd_pos hd
  unfold cP; positivity

private lemma sq_le_two_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b + c) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 := by
  nlinarith [mul_le_mul h h ha (add_nonneg hb hc), sq_nonneg (b - c)]

section core

variable {V : Type*} [DecidableEq V] {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- Abstract `(R9)` averaging (`chain.md:144–150`): `½‖μ‖² + ∑ p^{|k_i-k_j|}|H_ij| ≤ cP · Mbar + o(1) A`. -/
private lemma core_bound (hd : 2 ≤ d) {t : ℕ} (Y : Finset V) (kFun : V → ℕ)
    (μn : V → ℝ) (hn : V → V → ℝ) (gN : (Fin t → Bool) → V → ℝ) (HN : (Fin t → Bool) → V → V → ℝ)
    (w : (Fin t → Bool) → ℝ) (M : V → V → ℝ) (gM : V → ℝ) (η A : ℝ)
    (hk : ∀ i ∈ Y, kFun i < t)
    (hmult : ∀ k : ℕ, (Y.filter (fun i => kFun i = k)).card ≤ d)
    (hμn0 : ∀ i, 0 ≤ μn i) (hhn0 : ∀ i j, 0 ≤ hn i j)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (_hA : 0 ≤ A)
    (hμ : ∀ i ∈ Y, μn i ≤ η)
    (hrow : ∀ i ∈ Y, ∑ j ∈ Y.erase i, hn i j ≤ η)
    (hsym : ∀ i ∈ Y, ∀ j ∈ Y, hn i j = hn j i)
    (hgN0 : ∀ I i, 0 ≤ gN I i)
    (hgN : ∀ I, ∀ i ∈ Y, μn i ≤ gN I i + gM i)
    (hHN : ∀ I, ∀ i ∈ Y, ∀ j ∈ Y, hn i j ≤ HN I i j + M i j)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMs : ∑ i ∈ Y, ∑ j ∈ Y, M i j ≤ η * A)
    (hg0 : ∀ i, 0 ≤ gM i) (hgs : ∑ i ∈ Y, gM i ^ 2 ≤ η * A)
    (hw0 : ∀ I, 0 ≤ w I) (hwpos : 0 < ∑ I, w I)
    (hflip : ∀ (I : Fin t → Bool) (k : Fin t),
      w I ≤ (Real.exp (∑ i ∈ Y.filter (fun i => kFun i = k.val), (η + gM i)) / qd d) *
        w (Function.update I k false)) :
    (1 / 2 : ℝ) * ∑ i ∈ Y, μn i ^ 2 +
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) * hn i j ≤
    cP d * ∑ I : Fin t → Bool, (w I / ∑ I', w I') *
      ((∑ i ∈ activeY Y kFun I, gN I i ^ 2) +
        ∑ i ∈ activeY Y kFun I, ∑ j ∈ (activeY Y kFun I).erase i,
          pd d ^ idxDist (kFun i) (kFun j) * HN I i j) +
    (2 * cP d * η + (η ^ 2 / 2 + 2 * η) * (d : ℝ) ^ 2 * η) * A := by
  have hq := qd_pos hd
  have hCp := cP_pos hd
  have hp0 : 0 ≤ pd d := pd_nonneg'
  have hp1 : ∀ n : ℕ, pd d ^ n ≤ 1 := fun n =>
    pow_le_one₀ hp0 (by linarith [pd_le_half hd])
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = ∑ I, w I := ⟨_, rfl⟩
  rw [← hWdef]
  rw [← hWdef] at hwpos
  have hπ0 : ∀ I, 0 ≤ w I / W := fun I => div_nonneg (hw0 I) hwpos.le
  have hπ1 : ∑ I, w I / W = 1 := by rw [← sum_div, ← hWdef, div_self hwpos.ne']
  -- good positions
  obtain ⟨gi, hgi⟩ : ∃ gi : V → ℝ, ∀ i, gi i =
      if (∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i') ≤ 1 then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hgi01 : ∀ i, 0 ≤ gi i ∧ gi i ≤ 1 := fun i => by rw [hgi i]; split_ifs <;> norm_num
  -- the pair probability
  obtain ⟨P, hP⟩ : ∃ P : V → V → ℝ, ∀ i j,
      P i j = ∑ I, (w I / W) * (actI kFun I i * actI kFun I j) := ⟨_, fun _ _ => rfl⟩
  have hsumK : ∀ i ∈ Y, (∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i') ≤ 1 →
      ∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), (η + gM i') ≤ (d : ℝ) + 1 := by
    intro i _ hG
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    have hc : ((Y.filter (fun i' => kFun i' = kFun i)).card : ℝ) ≤ d := by
      exact_mod_cast hmult (kFun i)
    have hc0 : (0 : ℝ) ≤ (Y.filter (fun i' => kFun i' = kFun i)).card := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_left hη1 hc0]
  have hflipG : ∀ i (hi : i ∈ Y), (∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i') ≤ 1 →
      ∀ I, w I ≤ (Real.exp ((d : ℝ) + 1) / qd d) *
        w (Function.update I ⟨kFun i, hk i hi⟩ false) := by
    intro i hi hG I
    refine (hflip I ⟨kFun i, hk i hi⟩).trans (mul_le_mul_of_nonneg_right ?_ (hw0 _))
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (hsumK i hi hG)) hq.le
  have hpair : ∀ i ∈ Y, ∀ j ∈ Y, gi i * gi j ≤ cP d * P i j := by
    intro i hi j hj
    have hP0 : 0 ≤ P i j := by
      rw [hP]; exact sum_nonneg fun I _ => mul_nonneg (hπ0 I)
        (mul_nonneg (actI_mem kFun I i).1 (actI_mem kFun I j).1)
    by_cases hGi : (∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i') ≤ 1
    · by_cases hGj : (∑ i' ∈ Y.filter (fun i' => kFun i' = kFun j), gM i') ≤ 1
      · rw [hgi i, hgi j, if_pos hGi, if_pos hGj, one_mul]
        have hc0 : 0 ≤ Real.exp ((d : ℝ) + 1) / qd d := by positivity
        have hlb := prob_lb w hw0 _ hc0 ⟨kFun i, hk i hi⟩ ⟨kFun j, hk j hj⟩
          (hflipG i hi hGi) (hflipG j hj hGj)
        rw [← hWdef] at hlb
        have hrw : P i j = (∑ I, (if I ⟨kFun i, hk i hi⟩ = false ∧ I ⟨kFun j, hk j hj⟩ = false
            then w I else 0)) / W := by
          rw [hP, sum_div]
          refine sum_congr rfl fun I _ => ?_
          rw [actI_eq kFun I i (hk i hi), actI_eq kFun I j (hk j hj)]
          by_cases h1 : I ⟨kFun i, hk i hi⟩ = false <;>
            by_cases h2 : I ⟨kFun j, hk j hj⟩ = false <;> simp [h1, h2]
        rw [hrw, mul_div_assoc', le_div_iff₀ hwpos, one_mul]
        unfold cP
        linarith
      · rw [hgi j, if_neg hGj, mul_zero]; exact mul_nonneg hCp.le hP0
    · rw [hgi i, if_neg hGi, zero_mul]; exact mul_nonneg hCp.le hP0
  -- bad count
  have hNb : ∑ i ∈ Y, (1 - gi i) ≤ (d : ℝ) ^ 2 * ∑ i ∈ Y, gM i ^ 2 := by
    have h1 : ∀ i ∈ Y, 1 - gi i ≤
        (d : ℝ) * ∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i' ^ 2 := by
      intro i _
      have hcs := sq_sum_le_card_mul_sum_sq (s := Y.filter (fun i' => kFun i' = kFun i))
        (f := gM)
      have hcard : ((Y.filter (fun i' => kFun i' = kFun i)).card : ℝ) ≤ d := by
        exact_mod_cast hmult (kFun i)
      have hs0 : 0 ≤ ∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i' ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have hG0 : 0 ≤ ∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i' :=
        sum_nonneg fun _ _ => hg0 _
      rw [hgi i]
      split_ifs with hG
      · simp only [sub_self]; positivity
      · have hG1 : 1 ≤ (∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i') ^ 2 :=
          one_le_pow₀ (le_of_lt (not_le.mp hG))
        linarith [mul_le_mul_of_nonneg_right hcard hs0]
    have h2 : ∑ i ∈ Y, ∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i' ^ 2 ≤
        (d : ℝ) * ∑ i ∈ Y, gM i ^ 2 := by
      simp_rw [sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun i' _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : (Y.filter (fun i => kFun i' = kFun i)).card ≤ d := by
        have := hmult (kFun i')
        rwa [show Y.filter (fun i => kFun i' = kFun i) = Y.filter (fun i => kFun i = kFun i') from
          filter_congr (fun _ _ => eq_comm)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    calc ∑ i ∈ Y, (1 - gi i)
        ≤ ∑ i ∈ Y, (d : ℝ) * ∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i' ^ 2 :=
          sum_le_sum h1
      _ = (d : ℝ) * ∑ i ∈ Y, ∑ i' ∈ Y.filter (fun i' => kFun i' = kFun i), gM i' ^ 2 :=
          (mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * ((d : ℝ) * ∑ i ∈ Y, gM i ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
      _ = (d : ℝ) ^ 2 * ∑ i ∈ Y, gM i ^ 2 := by ring
  -- pointwise lower bound for `Mact`
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ i ∈ Y, gM i ^ 2 + ∑ i ∈ Y, ∑ j ∈ Y, M i j := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (Fin t → Bool) → ℝ, ∀ I, T I =
      (1 / 2 : ℝ) * ∑ i ∈ Y, (actI kFun I i * actI kFun I i) * μn i ^ 2 +
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, (actI kFun I i * actI kFun I j) *
          (pd d ^ idxDist (kFun i) (kFun j) * hn i j) := ⟨_, fun _ => rfl⟩
  have hMact : ∀ I : Fin t → Bool, T I - E ≤
      (∑ i ∈ activeY Y kFun I, gN I i ^ 2) +
        ∑ i ∈ activeY Y kFun I, ∑ j ∈ (activeY Y kFun I).erase i,
          pd d ^ idxDist (kFun i) (kFun j) * HN I i j := by
    intro I
    rw [sum_activeY, sum2_activeY, hT, hE]
    have h1 : ∀ i ∈ Y, (1 / 2 : ℝ) * ((actI kFun I i * actI kFun I i) * μn i ^ 2) - gM i ^ 2 ≤
        actI kFun I i * gN I i ^ 2 := by
      intro i hi
      have h := hgN I i hi
      have hsq := sq_le_two_sq (hμn0 i) (hgN0 I i) (hg0 i) h
      have h0 := sq_nonneg (gM i)
      unfold actI; split_ifs <;> linarith
    have h2 : ∀ i ∈ Y, ∀ j ∈ Y, (actI kFun I i * actI kFun I j) *
        (pd d ^ idxDist (kFun i) (kFun j) * hn i j) - M i j ≤
        actI kFun I i * actI kFun I j * (pd d ^ idxDist (kFun i) (kFun j) * HN I i j) := by
      intro i hi j hj
      have h := hHN I i hi j hj
      have ha := actI_mem kFun I i
      have hb := actI_mem kFun I j
      have hc0 : 0 ≤ actI kFun I i * actI kFun I j * pd d ^ idxDist (kFun i) (kFun j) :=
        mul_nonneg (mul_nonneg ha.1 hb.1) (pow_nonneg hp0 _)
      have hc1 : actI kFun I i * actI kFun I j * pd d ^ idxDist (kFun i) (kFun j) ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ ha.2 hb.1 hb.2) (pow_nonneg hp0 _) (hp1 _)
      have e1 := mul_le_mul_of_nonneg_left h hc0
      have e2 := mul_le_of_le_one_left (hM0 i j) hc1
      linarith
    have s1 := sum_le_sum h1
    have s2 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, ((actI kFun I i * actI kFun I j) *
        (pd d ^ idxDist (kFun i) (kFun j) * hn i j) - M i j) ≤
        ∑ i ∈ Y, ∑ j ∈ Y.erase i,
          actI kFun I i * actI kFun I j * (pd d ^ idxDist (kFun i) (kFun j) * HN I i j) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => h2 i hi j (mem_of_mem_erase hj)
    have s3 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, M i j ≤ ∑ i ∈ Y, ∑ j ∈ Y, M i j :=
      sum_le_sum fun i _ =>
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hM0 _ _)
    simp only [sum_sub_distrib] at s1 s2
    rw [← mul_sum] at s1
    linarith
  -- averaging
  have avg1 : ∑ I, (w I / W) * (T I - E) ≤ ∑ I : Fin t → Bool, (w I / W) *
      ((∑ i ∈ activeY Y kFun I, gN I i ^ 2) +
        ∑ i ∈ activeY Y kFun I, ∑ j ∈ (activeY Y kFun I).erase i,
          pd d ^ idxDist (kFun i) (kFun j) * HN I i j) :=
    sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hMact I) (hπ0 I)
  have avg2 : ∑ I, (w I / W) * (T I - E) = ∑ I, (w I / W) * T I - E := by
    simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hπ1, one_mul]
  have e1 : ∀ I, (w I / W) * T I =
      (1 / 2 : ℝ) * ∑ i ∈ Y, μn i ^ 2 * ((w I / W) * (actI kFun I i * actI kFun I i)) +
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, (pd d ^ idxDist (kFun i) (kFun j) * hn i j) *
          ((w I / W) * (actI kFun I i * actI kFun I j)) := by
    intro I
    rw [hT, mul_add]
    congr 1
    · simp only [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · simp only [Finset.mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : ∑ I, (w I / W) * T I =
      (1 / 2 : ℝ) * ∑ i ∈ Y, μn i ^ 2 * P i i +
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, (pd d ^ idxDist (kFun i) (kFun j) * hn i j) * P i j := by
    rw [sum_congr rfl (fun I _ => e1 I), sum_add_distrib, ← mul_sum]
    congr 1
    · congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [hP, mul_sum]
    · rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [hP, mul_sum]
  -- good part
  have g1 : ∑ i ∈ Y, (gi i * gi i) * μn i ^ 2 ≤ cP d * ∑ i ∈ Y, μn i ^ 2 * P i i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_right (hpair i hi i hi) (sq_nonneg (μn i))
    linarith
  have g2 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, (gi i * gi j) *
        (pd d ^ idxDist (kFun i) (kFun j) * hn i j) ≤
      cP d * ∑ i ∈ Y, ∑ j ∈ Y.erase i, (pd d ^ idxDist (kFun i) (kFun j) * hn i j) * P i j := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_right (hpair i hi j (mem_of_mem_erase hj))
      (mul_nonneg (pow_nonneg hp0 (idxDist (kFun i) (kFun j))) (hhn0 i j))
    linarith
  -- bad part
  have hb1 : ∑ i ∈ Y, μn i ^ 2 ≤ ∑ i ∈ Y, (gi i * gi i) * μn i ^ 2 +
      η ^ 2 * ∑ i ∈ Y, (1 - gi i) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have := hμ i hi
    have := hμn0 i
    have h2 := pow_le_pow_left₀ (hμn0 i) (hμ i hi) 2
    rw [hgi i]; split_ifs <;> linarith
  have hb2 : ∀ i ∈ Y, ∀ j ∈ Y, pd d ^ idxDist (kFun i) (kFun j) * hn i j ≤
      (gi i * gi j) * (pd d ^ idxDist (kFun i) (kFun j) * hn i j) +
        (1 - gi i) * hn i j + (1 - gi j) * hn i j := by
    intro i _ j _
    have h0 := hhn0 i j
    have h1 := mul_le_of_le_one_left h0 (hp1 (idxDist (kFun i) (kFun j)))
    have h2 := mul_nonneg hp0 h0
    rw [hgi i, hgi j]; split_ifs <;> linarith
  have hb3 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, (1 - gi i) * hn i j ≤ η * ∑ i ∈ Y, (1 - gi i) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (hrow i hi) (sub_nonneg.2 (hgi01 i).2)
    linarith
  have hb4 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, (1 - gi j) * hn i j ≤ η * ∑ i ∈ Y, (1 - gi i) := by
    rw [sum_erase_swap, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have e : ∑ i ∈ Y.erase j, (1 - gi j) * hn i j = (1 - gi j) * ∑ i ∈ Y.erase j, hn j i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [hsym i (mem_of_mem_erase hi) j hj]
    rw [e]
    have := mul_le_mul_of_nonneg_left (hrow j hj) (sub_nonneg.2 (hgi01 j).2)
    linarith
  have hb5 : ∑ i ∈ Y, ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) * hn i j ≤
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, (gi i * gi j) * (pd d ^ idxDist (kFun i) (kFun j) * hn i j) +
        ∑ i ∈ Y, ∑ j ∈ Y.erase i, (1 - gi i) * hn i j +
          ∑ i ∈ Y, ∑ j ∈ Y.erase i, (1 - gi j) * hn i j := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j hj => hb2 i hi j (mem_of_mem_erase hj)
  -- assemble
  have hNb0 : 0 ≤ ∑ i ∈ Y, (1 - gi i) := sum_nonneg fun i _ => sub_nonneg.2 (hgi01 i).2
  have hE2 : E ≤ 2 * η * A := by rw [hE]; linarith
  have hNbA : ∑ i ∈ Y, (1 - gi i) ≤ (d : ℝ) ^ 2 * (η * A) :=
    hNb.trans (mul_le_mul_of_nonneg_left hgs (sq_nonneg (d : ℝ)))
  have hco : 0 ≤ η ^ 2 / 2 + 2 * η := by positivity
  have t1 := mul_le_mul_of_nonneg_left hNbA hco
  have t2 := mul_le_mul_of_nonneg_left hE2 hCp.le
  have hMg := le_trans (le_of_eq avg2.symm) avg1
  rw [e2] at hMg
  have hfin := mul_le_mul_of_nonneg_left hMg hCp.le
  linarith [hb1, hb5, hb3, hb4, g1, g2, t1, t2, hfin]

end core

/-! ### Final arithmetic -/

private lemma final_arith {S L Hs Mg B η Cp C3 dd K : ℝ} (hS : 0 ≤ S) (hL0 : 0 ≤ L)
    (hHs : 0 ≤ Hs) (hB : 0 ≤ B) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd0 : 0 ≤ dd) (hCp : 0 ≤ Cp)
    (hC3 : 0 ≤ C3) (hKdef : K = (2 + 8 * dd) * (2 * Cp + 3 * dd ^ 2) + 1 + 2 * C3)
    (hL : L ≤ (η + C3 * (η + Real.sqrt η)) * (B + S) + (Hs + 4 * dd * S))
    (hc : (1 / 2 : ℝ) * S + Hs ≤ Cp * Mg + (2 * Cp * η + (η ^ 2 / 2 + 2 * η) * dd ^ 2 * η) * (B + S))
    (hsmall : K * Real.sqrt η ≤ 1 / 2) :
    S + L ≤ 2 * ((2 + 8 * dd) * Cp) * Mg + 2 * K * Real.sqrt η * B := by
  have hsq0 := Real.sqrt_nonneg η
  have hsq : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hη1
    have h2 := Real.sq_sqrt hη0
    nlinarith
  have hA : 0 ≤ B + S := by linarith
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hη3 : (η ^ 2 / 2 + 2 * η) * η ≤ 3 * η := by nlinarith
  have t1 : 2 * Cp * η + (η ^ 2 / 2 + 2 * η) * dd ^ 2 * η ≤ (2 * Cp + 3 * dd ^ 2) * Real.sqrt η := by
    have h := mul_le_mul_of_nonneg_left hη3 (sq_nonneg dd)
    have h' := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * Cp + 3 * dd ^ 2)
    linarith
  have t2 : η + C3 * (η + Real.sqrt η) ≤ (1 + 2 * C3) * Real.sqrt η := by
    linarith [mul_le_mul_of_nonneg_left hsq hC3]
  have hK : (2 + 8 * dd) * (2 * Cp * η + (η ^ 2 / 2 + 2 * η) * dd ^ 2 * η) +
      (η + C3 * (η + Real.sqrt η)) ≤ K * Real.sqrt η := by
    have := mul_le_mul_of_nonneg_left t1 (by positivity : (0 : ℝ) ≤ 2 + 8 * dd)
    rw [hKdef]; linarith
  have e1 : S + L ≤ (2 + 8 * dd) * ((1 / 2 : ℝ) * S + Hs) + (η + C3 * (η + Real.sqrt η)) * (B + S) := by
    linarith [mul_nonneg hd0 hHs]
  have e2 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 + 8 * dd)
  have e3 := mul_le_mul_of_nonneg_right hK hA
  have hε0 : 0 ≤ K * Real.sqrt η := by rw [hKdef]; positivity
  have e4 : S + L ≤ (2 + 8 * dd) * Cp * Mg + K * Real.sqrt η * (B + S) := by linarith
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * (K * Real.sqrt η)) hS]

/-! ### The node -/

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 19 (`proof/chain.md:144–152`): `(R9)` pointwise bound `‖μ‖² + |log J(ω)| ≤ C Mbar(ω) + η₉(m) B_ω`. -/
theorem r9_pointwise_proof (H_r1 : R1CubeStmt d) (H_r3 : R3ChainStmt d) : R9PointwiseStmt d := by
  intro Ccore κ Cμ hCcore hκ hCμ
  obtain ⟨η₁, hη₁0, hη₁lim, H1⟩ := H_r1 Ccore κ Cμ hCcore hκ hCμ
  obtain ⟨C3, hC3, H3⟩ := H_r3
  have hCp := cP_pos hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (2 + 8 * (d : ℝ)) * (2 * cP d + 3 * (d : ℝ) ^ 2) + 1 + 2 * C3 :=
    ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (2 + 8 * (d : ℝ)) * (2 * cP d + 3 * (d : ℝ) ^ 2) := by positivity
    rw [hKdef]; linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨m₀, hm₀⟩ := hη₁lim (min 1 (1 / (4 * K ^ 2))) (lt_min one_pos (by positivity))
  refine ⟨2 * ((2 + 8 * (d : ℝ)) * cP d), m₀, fun m => 2 * K * Real.sqrt (η₁ m), by positivity,
    fun m => by positivity, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m₁, hm₁⟩ := hη₁lim ((ε / (2 * K)) ^ 2) (by positivity)
    refine ⟨m₁, fun m hm => ?_⟩
    have h1 : Real.sqrt (η₁ m) ≤ ε / (2 * K) := by
      calc Real.sqrt (η₁ m) ≤ Real.sqrt ((ε / (2 * K)) ^ 2) := Real.sqrt_le_sqrt (hm₁ m hm)
        _ = ε / (2 * K) := Real.sqrt_sq (by positivity)
    calc 2 * K * Real.sqrt (η₁ m) ≤ 2 * K * (ε / (2 * K)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε := by field_simp
  · intro V _ _ H _ X par u Y D ω kFun t τ Bω m hm hYX hk hmult hCF hFar hu hext hτ hB hCore hμC
    obtain ⟨hMA, hF1, hpos, hsym, hμ, hrow, hrowsq, ⟨M, hM0, hMv, hMs⟩, ⟨gM, hg0, hgv, hgs⟩⟩ :=
      H1 V H X par u Y D ω τ Bω m hYX hCF hFar hu hext hτ hB hCore hμC
    have hmm := hm₀ m hm
    have hη0 := hη₁0 m
    have hη1 : η₁ m ≤ 1 := le_trans hmm (min_le_left _ _)
    have hη2 : η₁ m ≤ 1 / (4 * K ^ 2) := le_trans hmm (min_le_right _ _)
    have hsmall : K * Real.sqrt (η₁ m) ≤ 1 / 2 := by
      have h1 : Real.sqrt (η₁ m) ≤ 1 / (2 * K) := by
        calc Real.sqrt (η₁ m) ≤ Real.sqrt ((1 / (2 * K)) ^ 2) := by
              apply Real.sqrt_le_sqrt
              calc η₁ m ≤ 1 / (4 * K ^ 2) := hη2
                _ = (1 / (2 * K)) ^ 2 := by ring
          _ = 1 / (2 * K) := Real.sqrt_sq (by positivity)
      calc K * Real.sqrt (η₁ m) ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK0.le
        _ = 1 / 2 := by field_simp
    have hS0 : 0 ≤ ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hA : 0 ≤ Bω + ∑ i ∈ Y,
        ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2 := by linarith
    -- `(R3)` at `cFun ≡ 1`
    have h3 := H3 V Y t kFun (SCSparse.Fw H X d u Y D ω) u M
      (Bω + ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2)
      (η₁ m) (η₁ m) hk hmult hu hMA hF1 hpos hA hη0 hη0 hη1 hM0 hMv hMs hμ
      (le_add_of_nonneg_left hB) hrowsq hsym (fun _ => 1) (fun _ => ⟨zero_le_one, le_refl _⟩)
    have hL := logJ_bound hd Y kFun hmult
      (fun i => SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u))
      (fun i j => SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j (SCSparse.cl u))
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_refl _⟩) _ _ h3
    -- the gradient bound on the cube
    have hKb : ∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y,
        ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl y)‖ ≤ η₁ m + gM i := by
      intro y hy i hi
      have h1 := hgv y hy i hi
      have h2 := norm_sub_norm_le
        (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl y))
        (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u))
      linarith [hμ i hi]
    have hw0 : ∀ I : Fin t → Bool, 0 ≤ statLaw d t I *
        (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re :=
      fun I => mul_nonneg (statLaw_nonneg hd t I) (hpos _ (chainY_mem (d := d) u Y kFun I)).2.le
    have hwpos : 0 < ∑ I : Fin t → Bool, statLaw d t I *
        (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re := by
      obtain ⟨I0, -, hI0⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
        (g := statLaw d t) (by rw [statLaw_sum hd t]; simp)
      exact sum_pos' (fun I _ => hw0 I)
        ⟨I0, mem_univ _, mul_pos hI0 (hpos _ (chainY_mem (d := d) u Y kFun I0)).2⟩
    have hgN : ∀ (I : Fin t → Bool), ∀ i ∈ Y,
        ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ≤
          ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i
            (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖ + gM i := by
      intro I i hi
      have h1 := hgv _ (chainY_mem (d := d) u Y kFun I) i hi
      have h2 := norm_sub_norm_le
        (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u))
        (SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i
          (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I)))
      rw [norm_sub_rev] at h2
      linarith
    have hHN : ∀ (I : Fin t → Bool), ∀ i ∈ Y, ∀ j ∈ Y,
        ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j (SCSparse.cl u)‖ ≤
          ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j
            (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖ + M i j := by
      intro I i hi j hj
      have h1 := hMv _ (chainY_mem (d := d) u Y kFun I) i hi j hj
      have h2 := norm_sub_norm_le
        (SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j (SCSparse.cl u))
        (SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j
          (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I)))
      rw [norm_sub_rev] at h2
      linarith
    have hsymn : ∀ i ∈ Y, ∀ j ∈ Y,
        ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j (SCSparse.cl u)‖ =
          ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) j i (SCSparse.cl u)‖ :=
      fun i hi j hj => by rw [hsym i hi j hj]
    have hflip : ∀ (I : Fin t → Bool) (k : Fin t), statLaw d t I *
        (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re ≤
        (Real.exp (∑ i ∈ Y.filter (fun i => kFun i = k.val), (η₁ m + gM i)) / qd d) *
          (statLaw d t (Function.update I k false) *
            (SCSparse.Fw H X d u Y D ω (SCSparse.cl
              (chainY d u Y kFun (fun _ => 1) (Function.update I k false)))).re) :=
      fun I k => w_flip_aux hd hMA hpos u kFun (fun i => η₁ m + gM i) hKb I k
    have hc := core_bound hd Y kFun
      (fun i => ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖)
      (fun i j => ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j (SCSparse.cl u)‖)
      (fun I i => ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i
        (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖)
      (fun I i j => ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j
        (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))‖)
      (fun I => statLaw d t I *
        (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kFun (fun _ => 1) I))).re)
      M gM (η₁ m)
      (Bω + ∑ i ∈ Y, ‖SCSparse.gradLog (SCSparse.Fw H X d u Y D ω) i (SCSparse.cl u)‖ ^ 2)
      hk hmult (fun _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hη0 hη1 hA hμ hrow hsymn
      (fun _ _ => norm_nonneg _) hgN hHN hM0 hMs hg0 hgs hw0 hwpos hflip
    have hHs : 0 ≤ ∑ i ∈ Y, ∑ j ∈ Y.erase i, pd d ^ idxDist (kFun i) (kFun j) *
        ‖SCSparse.hessLog (SCSparse.Fw H X d u Y D ω) i j (SCSparse.cl u)‖ :=
      sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (pow_nonneg pd_nonneg' _) (norm_nonneg _)
    exact final_arith hS0 (abs_nonneg _) hHs hB hη0 hη1 hd0 hCp.le hC3 hKdef hL hc hsmall

end N
end SCChain
end CritFPTAS
