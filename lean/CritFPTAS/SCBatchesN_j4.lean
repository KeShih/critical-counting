import CritFPTAS.SCBatchesStmts
import CritFPTAS.snangFinal
import CritFPTAS.SCGenOrdPath
import CritFPTAS.snprobFinal
import CritFPTAS.WalksCycleA

/-!
# SC-BATCHES node [J4] `j4`: proof of `J4Stmt` (`proof/batches.md:56-58`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS CritFPTAS.SCBatches

/-! ### Bridge from `sRow (hcMu G lam)` to `SCGen.vacf` -/

private lemma sRow_eq_one_sub_vacf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam0 : ∀ v, 0 ≤ lam v)
    {p q : V} (hpq : G.Adj p q) :
    SCCutsPre.sRow (SCProb.hcMu G lam) p q = 1 - SCGen.vacf G lam (univ.erase p) q := by
  have hZpos : 0 < SCGen.Zf G lam univ := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam0 univ)
  have hZppos : 0 < SCGen.Zf G lam (univ.erase p) :=
    lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam0 (univ.erase p))
  have htot : ∑ τ : V → Bool, SCProb.hcWeight G lam τ = SCGen.Zf G lam univ := by
    have h := SCProb.hc_transfer G lam univ (by simp) (fun _ => 1)
    simpa [SCGen.Zf] using h
  have hocc_eq : ∀ (z : V) (τ : V → Bool),
      SCCutsPre.occB z τ = if z ∈ SCProb.occSet τ then 1 else 0 := by
    intro z τ; unfold SCCutsPre.occB SCProb.occSet; simp
  have hEx_q : SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB q) =
      (∑ I ∈ (indepSets G (univ.erase p)).filter (fun I => q ∈ I), ∏ v ∈ I, lam v) /
        SCGen.Zf G lam univ := by
    unfold SCCutsPre.Ex SCProb.hcMu
    rw [htot]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    have htr := SCProb.hc_transfer G lam univ (by simp) (fun I => if q ∈ I then (1 : ℝ) else 0)
    have h1 : ∑ τ : V → Bool, SCProb.hcWeight G lam τ * SCCutsPre.occB q τ =
        ∑ I ∈ indepSets G univ, (∏ v ∈ I, lam v) * (if q ∈ I then 1 else 0) := by
      rw [← htr]
      exact sum_congr rfl fun τ _ => by rw [hocc_eq]
    rw [h1, sum_filter]
    have hsub : indepSets G (univ.erase p) ⊆ indepSets G univ := fun I hI =>
      SCGen.op_mem_indepSets.2 ⟨subset_univ _, (SCGen.op_mem_indepSets.1 hI).2⟩
    refine (sum_subset hsub fun I hIu hInp => ?_).symm.trans (sum_congr rfl fun I _ => by
      split_ifs <;> simp)
    have hI := (SCGen.op_mem_indepSets.1 hIu).2
    have hpI : p ∈ I := by
      by_contra hnp
      exact hInp (SCGen.op_mem_indepSets.2
        ⟨fun z hz => mem_erase.2 ⟨fun h => hnp (h ▸ hz), mem_univ z⟩, hI⟩)
    have hnq : q ∉ I := fun hq => hI p hpI q hq hpq
    simp [hnq]
  have hEx_p : 1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB p) =
      SCGen.Zf G lam (univ.erase p) / SCGen.Zf G lam univ := by
    unfold SCCutsPre.Ex SCProb.hcMu
    rw [htot]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, one_sub_div hZpos.ne', ← htot, ← Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ τ : V → Bool,
        (SCProb.hcWeight G lam τ - SCProb.hcWeight G lam τ * SCCutsPre.occB p τ) =
        ∑ τ : V → Bool, SCProb.hcWeight G lam τ * (1 - if p ∈ SCProb.occSet τ then 1 else 0) :=
      sum_congr rfl fun τ _ => by rw [hocc_eq p τ]; ring
    rw [h1, SCProb.hc_transfer G lam univ (by simp) (fun I => 1 - if p ∈ I then 1 else 0)]
    unfold SCGen.Zf
    have hfilt : indepSets G (univ.erase p) = (indepSets G univ).filter (fun I => p ∉ I) := by
      ext I
      simp only [mem_filter, SCGen.op_mem_indepSets, subset_univ, true_and]
      constructor
      · rintro ⟨hsub, hI⟩; exact ⟨hI, fun hp => (mem_erase.1 (hsub hp)).1 rfl⟩
      · rintro ⟨hI, hnp⟩; exact ⟨fun z hz => mem_erase.2 ⟨fun h => hnp (h ▸ hz), mem_univ z⟩, hI⟩
    rw [hfilt, sum_filter]
    exact sum_congr rfl fun I _ => by split_ifs <;> ring
  have hs_occ : SCCutsPre.sRow (SCProb.hcMu G lam) p q = SCGen.occf G lam (univ.erase p) q := by
    unfold SCCutsPre.sRow SCGen.occf
    rw [hEx_q, hEx_p, div_div_div_cancel_right₀ hZpos.ne']
  have hqp : q ∈ univ.erase p := mem_erase.2 ⟨(G.ne_of_adj hpq).symm, mem_univ q⟩
  rw [hs_occ, SCGen.occf_self lam hqp, SCGen.vacf]
  have hdel := SCGen.Zf_delete (G := G) lam hqp
  have hne : SCGen.Zf G lam (univ.erase p) ≠ 0 := hZppos.ne'
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← hdel, div_self hne]

/-! ### List telescoping and `SCGen.kids` structure -/

private lemma abs_prod_map_sub_le {α : Type*} (l : List α) (f g : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x ∈ l, 0 ≤ g x ∧ g x ≤ 1) :
    |(l.map f).prod - (l.map g).prod| ≤ (l.map (fun x => |f x - g x|)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hfa := hf a List.mem_cons_self
    have hga := hg a List.mem_cons_self
    have hfl : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ 1 := fun x hx => hf x (List.mem_cons_of_mem a hx)
    have hgl : ∀ x ∈ l, 0 ≤ g x ∧ g x ≤ 1 := fun x hx => hg x (List.mem_cons_of_mem a hx)
    have hPf : 0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ 1 := by
      clear ih hfa hga hgl hg hf
      induction l with
      | nil => simp
      | cons b t iht =>
        have hb := hfl b List.mem_cons_self
        have ht := iht (fun x hx => hfl x (List.mem_cons_of_mem b hx))
        simp only [List.map_cons, List.prod_cons]
        exact ⟨mul_nonneg hb.1 ht.1, mul_le_one₀ hb.2 ht.1 ht.2⟩
    have htri : |f a * (l.map f).prod - g a * (l.map g).prod| ≤
        |f a - g a| * |(l.map f).prod| + |g a| * |(l.map f).prod - (l.map g).prod| := by
      have e : f a * (l.map f).prod - g a * (l.map g).prod =
          (f a - g a) * (l.map f).prod + g a * ((l.map f).prod - (l.map g).prod) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    calc |f a * (l.map f).prod - g a * (l.map g).prod|
        ≤ |f a - g a| * |(l.map f).prod| + |g a| * |(l.map f).prod - (l.map g).prod| := htri
      _ ≤ |f a - g a| * 1 + 1 * (l.map (fun x => |f x - g x|)).sum := by
          rw [abs_of_nonneg hPf.1, abs_of_nonneg hga.1]
          exact add_le_add (mul_le_mul_of_nonneg_left hPf.2 (abs_nonneg _))
            (mul_le_mul hga.2 (ih hfl hgl) (abs_nonneg _) zero_le_one)
      _ = |f a - g a| + (l.map (fun x => |f x - g x|)).sum := by ring

private lemma kids_map_snd {V : Type*} [DecidableEq V] (R : Finset V) (l : List V) :
    (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

private lemma mem_kids_sdiff {V : Type*} [DecidableEq V] (R0 : Finset V) :
    ∀ (D0 : Finset V) (l : List V), l.Nodup → (∀ u ∈ l, u ∉ D0) →
      ∀ p ∈ SCGen.kids (R0 \ D0) l,
        ∃ D : Finset V, p.1 = R0 \ D ∧ p.2 ∈ l ∧ p.2 ∉ D ∧ ∀ x ∈ D, x ∈ D0 ∨ x ∈ l := by
  intro D0 l
  induction l generalizing D0 with
  | nil => intro _ _ p hp; simp [SCGen.kids] at hp
  | cons u l ih =>
    intro hnd hdisj p hp
    simp only [SCGen.kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨D0, rfl, List.mem_cons_self, hdisj u List.mem_cons_self, fun x hx => Or.inl hx⟩
    · have hnd' := List.nodup_cons.1 hnd
      have he : (R0 \ D0).erase u = R0 \ insert u D0 := by
        ext x; simp only [mem_erase, mem_sdiff, mem_insert, not_or]; tauto
      rw [he] at hp
      obtain ⟨D, h1, h2, h3, h4⟩ := ih (insert u D0) hnd'.2
        (fun x hx => by
          rw [mem_insert, not_or]
          exact ⟨fun h => hnd'.1 (h ▸ hx), hdisj x (List.mem_cons_of_mem u hx)⟩) p hp
      refine ⟨D, h1, List.mem_cons_of_mem u h2, h3, fun x hx => ?_⟩
      rcases h4 x hx with hxD | hxl
      · rcases mem_insert.1 hxD with rfl | hxD0
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hxD0
      · exact Or.inr (List.mem_cons_of_mem u hxl)

/-! ### MVT for `angF` and ordered-deletion first-hit stopping set -/

private lemma tanh_mono {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hcont : Continuous Real.tanh :=
      continuous_iff_continuousAt.2 fun x => (am_hasDerivAt_tanh x).continuousAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x => 1 / Real.cosh x ^ 2)
      hlt hcont.continuousOn (fun x _ => am_hasDerivAt_tanh x)
    have hpos : 0 < 1 / Real.cosh c ^ 2 := by have := Real.cosh_pos c; positivity
    have hdiv : 0 < (Real.tanh b - Real.tanh a) / (b - a) := hc ▸ hpos
    have hsub : 0 < Real.tanh b - Real.tanh a := by
      rwa [div_pos_iff_of_pos_right (by linarith)] at hdiv
    linarith

private lemma tanh_sq_am_A0 {d : ℕ} (hd : 2 ≤ d) :
    Real.tanh (am_A0 d) ^ 2 = lamc d / (1 + lamc d) := by
  have hlam := lamc_pos hd
  have hsinh : Real.sinh (am_A0 d) = Real.sqrt (lamc d) := by
    unfold am_A0; exact Real.sinh_arsinh _
  have hcosh2 : Real.cosh (am_A0 d) ^ 2 = 1 + lamc d := by
    rw [Real.cosh_sq', hsinh, Real.sq_sqrt hlam.le]
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, hsinh, Real.sq_sqrt hlam.le, hcosh2]

private lemma angF_mvt {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam)
    (a b : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ am_A0 d) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ am_A0 d) :
    ∃ q : Fin d → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ lamc d / (1 + lamc d)) ∧
      |CriticalCounting.angF lam a - CriticalCounting.angF lam b| ≤
        ∑ i : Fin d, Real.sqrt (parentOcc lam q * q i) * |a i - b i| := by
  let f : ℝ → ℝ := fun t => CriticalCounting.angF lam (fun i => a i + t * (b i - a i))
  let df : ℝ → ℝ := fun t =>
    (Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (a i + t * (b i - a i)))⁻¹) ^ 2))⁻¹ *
      (Real.sqrt lam * ((∏ i, (Real.cosh (a i + t * (b i - a i)))⁻¹) *
        -∑ i, Real.tanh (a i + t * (b i - a i)) * (b i - a i)))
  have hderiv : ∀ t : ℝ, HasDerivAt f (df t) t := fun t =>
    CriticalCounting.hasDerivAt_angF_line lam a (fun i => b i - a i) t
  have hcont : ContinuousOn f (Set.Icc 0 1) := fun t _ =>
    (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one hcont
    (fun t _ => hderiv t)
  set z : Fin d → ℝ := fun i => a i + t * (b i - a i)
  set q : Fin d → ℝ := fun i => Real.tanh (z i) ^ 2
  have hz0 : ∀ i, 0 ≤ z i := fun i => by
    have : z i = (1 - t) * a i + t * b i := by simp only [z]; ring
    rw [this]
    exact add_nonneg (mul_nonneg (by linarith [ht.2]) (ha i).1) (mul_nonneg ht.1.le (hb i).1)
  have hzA : ∀ i, z i ≤ am_A0 d := fun i => by
    have : z i = (1 - t) * a i + t * b i := by simp only [z]; ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left (ha i).2 (show 0 ≤ 1 - t by linarith [ht.2])
    have h2 := mul_le_mul_of_nonneg_left (hb i).2 ht.1.le
    linarith
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ lamc d / (1 + lamc d) := fun i => by
    refine ⟨sq_nonneg _, ?_⟩
    rw [← tanh_sq_am_A0 hd]
    exact pow_le_pow_left₀ (cs_tanh_nonneg (hz0 i)) (tanh_mono (hzA i)) 2
  refine ⟨q, hq, ?_⟩
  have hf0 : f 0 = CriticalCounting.angF lam a := by simp [f]
  have hf1 : f 1 = CriticalCounting.angF lam b := by simp only [f, one_mul, add_sub_cancel]
  have hfeq : CriticalCounting.angF lam a - CriticalCounting.angF lam b = -df t := by
    rw [← hf0, ← hf1]
    simp only [sub_zero, div_one] at hslope
    linarith
  set S : ℝ := ∏ i, (Real.cosh (z i))⁻¹
  have hS_pos : 0 < S := prod_pos fun i _ => inv_pos.2 (Real.cosh_pos _)
  have hS2 : S ^ 2 = ∏ i, (1 - q i) := by
    simp only [S, q, ← prod_pow]
    exact prod_congr rfl fun i _ => (CriticalCounting.one_sub_tanh_sq (z i)).symm
  have hS2_inv : (S ^ 2)⁻¹ = ∏ i, (1 - q i)⁻¹ := by rw [hS2, prod_inv_distrib]
  have hP_nn : 0 ≤ parentOcc lam q := by
    unfold parentOcc
    have h1 : 0 < ∏ i, (1 - q i)⁻¹ := by rw [← hS2_inv]; exact inv_pos.2 (sq_pos_of_pos hS_pos)
    positivity
  have hP_eq : (Real.sqrt (1 + (Real.sqrt lam * S) ^ 2))⁻¹ * (Real.sqrt lam * S) =
      Real.sqrt (parentOcc lam q) := by
    have hL0 : 0 ≤ (Real.sqrt (1 + (Real.sqrt lam * S) ^ 2))⁻¹ * (Real.sqrt lam * S) := by positivity
    have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS_pos
    have hden_pos : 0 < 1 + (Real.sqrt lam * S) ^ 2 := by positivity
    refine (sq_eq_sq₀ hL0 (Real.sqrt_nonneg _)).1 ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt hP_nn, mul_pow, Real.sq_sqrt hl0]
    unfold parentOcc
    rw [← hS2_inv]
    have h1 : S ^ 2 ≠ 0 := hS2_pos.ne'
    have h2 : 1 + lam * S ^ 2 ≠ 0 := by positivity
    have h3 : (S ^ 2)⁻¹ + lam ≠ 0 := by positivity
    field_simp
  have hdf_eq : |df t| = Real.sqrt (parentOcc lam q) * |∑ i, Real.tanh (z i) * (b i - a i)| := by
    have h1 : df t = -(((Real.sqrt (1 + (Real.sqrt lam * S) ^ 2))⁻¹ * (Real.sqrt lam * S)) *
        (∑ i, Real.tanh (z i) * (b i - a i))) := by simp only [df, S, z]; ring
    rw [h1, abs_neg, hP_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hfeq, abs_neg, hdf_eq]
  calc Real.sqrt (parentOcc lam q) * |∑ i, Real.tanh (z i) * (b i - a i)|
      ≤ Real.sqrt (parentOcc lam q) * ∑ i, |Real.tanh (z i) * (b i - a i)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
    _ = ∑ i, Real.sqrt (parentOcc lam q * q i) * |a i - b i| := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (cs_tanh_nonneg (hz0 i)), abs_sub_comm,
          Real.sqrt_mul hP_nn (q i),
          show Real.sqrt (q i) = Real.tanh (z i) from Real.sqrt_sq (cs_tanh_nonneg (hz0 i))]
        ring

private lemma Zf_zero_on {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (R D : Finset V) :
    SCGen.Zf G (fun x => if x ∈ D then 0 else b x) R = SCGen.Zf G b (R \ D) := by
  unfold SCGen.Zf
  have hsub : indepSets G (R \ D) ⊆ indepSets G R := fun I hI =>
    SCGen.op_mem_indepSets.2 ⟨(SCGen.op_mem_indepSets.1 hI).1.trans sdiff_subset,
      (SCGen.op_mem_indepSets.1 hI).2⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun I hI => prod_congr rfl fun x hx => ?_
    have hxD : x ∉ D := (mem_sdiff.1 ((SCGen.op_mem_indepSets.1 hI).1 hx)).2
    simp [hxD]
  · intro I hIR hInot
    have hex : ∃ x ∈ I, x ∈ D := by
      by_contra hnone; push Not at hnone
      exact hInot (SCGen.op_mem_indepSets.2
        ⟨fun x hx => mem_sdiff.2 ⟨(SCGen.op_mem_indepSets.1 hIR).1 hx, hnone x hx⟩,
          (SCGen.op_mem_indepSets.1 hIR).2⟩)
    obtain ⟨x, hxI, hxD⟩ := hex
    exact prod_eq_zero hxI (if_pos hxD)

private lemma vacf_zero_on {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℝ) (R D : Finset V) (v : V) :
    SCGen.vacf G (fun x => if x ∈ D then 0 else b x) R v = SCGen.vacf G b (R \ D) v := by
  unfold SCGen.vacf
  rw [Zf_zero_on, Zf_zero_on]
  congr 2; ext x; simp only [mem_sdiff, mem_erase]; tauto

private lemma opState_card_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 → SCGen.opState ord p γ = some q →
      q.1.card + γ.length ≤ p.1.card ∧ q.2 ∈ q.1 := by
  intro γ
  induction γ with
  | nil =>
    intro p q hp h
    simp only [SCGen.opState, Option.some.injEq] at h; subst h; exact ⟨by simp, hp⟩
  | cons k γ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hp'root : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
        (hord p.1 p.2).1 hmem
      have hp'sub : p'.1 ⊆ p.1.erase p.2 := (SCGen.mem_kids hmem).1
      obtain ⟨hcard, hqroot⟩ := ih p' q hp'root h
      have hle : p'.1.card + 1 ≤ p.1.card := by
        have := card_le_card hp'sub
        have hpos := card_pos.2 ⟨p.2, hp⟩
        rw [card_erase_of_mem hp] at this
        omega
      exact ⟨by simp; omega, hqroot⟩

private lemma opState_none_of_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {d : ℕ}
    {R : Finset V} {v : V} (hv : v ∈ R) {γ : List (Fin d)} (hlen : R.card ≤ γ.length) :
    SCGen.opState ord (R, v) γ = none := by
  cases h : SCGen.opState ord (R, v) γ with
  | none => rfl
  | some q =>
    obtain ⟨hcard, hqroot⟩ := opState_card_le hord γ (R, v) q hv h
    have hqpos : 1 ≤ q.1.card := card_pos.2 ⟨q.2, hqroot⟩
    dsimp only at hcard
    omega

private def opTrace {V : Type*} [DecidableEq V] (ord : Finset V → V → List V) {d : ℕ} :
    Finset V × V → List (Fin d) → List V
  | p, [] => [p.2]
  | p, k :: γ =>
    match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | some p' => p.2 :: opTrace ord p' γ
    | none => [p.2]

private lemma opTrace_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 → SCGen.opState ord p γ = some q →
      (opTrace ord p γ).length = γ.length + 1 ∧
      (opTrace ord p γ).head? = some p.2 ∧
      (opTrace ord p γ).getLast? = some q.2 ∧
      (opTrace ord p γ).Nodup ∧
      (opTrace ord p γ).IsChain G.Adj ∧
      (∀ u ∈ opTrace ord p γ, u ∈ p.1) := by
  intro γ
  induction γ with
  | nil =>
    intro p q hp h
    simp only [SCGen.opState, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, List.nodup_singleton _, List.isChain_singleton _, fun u hu => ?_⟩
    have : u = p.2 := by simpa [opTrace] using hu
    exact this ▸ hp
  | cons k γ ih =>
    intro p q hp h
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      obtain ⟨hp'sub, hp'ord⟩ := SCGen.mem_kids hmem
      have hp'root : p'.2 ∈ p'.1 := SCGen.kids_root_mem (fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
        (hord p.1 p.2).1 hmem
      have hadj : G.Adj p.2 p'.2 := (((hord p.1 p.2).2 p'.2).1 hp'ord).2.2
      obtain ⟨hlen, hhead, hlast, hnd, hch, hsub⟩ := ih p' q hp'root h
      have htr : opTrace ord p (k :: γ) = p.2 :: opTrace ord p' γ := by simp [opTrace, hk]
      have hne : opTrace ord p' γ ≠ [] := by intro hnil; rw [hnil] at hhead; simp at hhead
      have hp_not_tr : p.2 ∉ opTrace ord p' γ := fun hm =>
        (mem_erase.1 (hp'sub (hsub p.2 hm))).1 rfl
      rw [htr]
      refine ⟨by simp [hlen], rfl, by simp [List.getLast?_cons, hlast],
        List.nodup_cons.2 ⟨hp_not_tr, hnd⟩, ?_, ?_⟩
      · refine List.isChain_cons.2 ⟨fun b hb => ?_, hch⟩
        have hb' : p'.2 = b := by simpa [hhead] using hb
        exact hb' ▸ hadj
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hp
        · exact (mem_erase.1 (hp'sub (hsub u hu))).2

private lemma opTrace_inj {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {d : ℕ} :
    ∀ (γ₁ γ₂ : List (Fin d)) (p q₁ q₂ : Finset V × V),
      p.2 ∈ p.1 → SCGen.opState ord p γ₁ = some q₁ → SCGen.opState ord p γ₂ = some q₂ →
      opTrace ord p γ₁ = opTrace ord p γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ with
  | nil =>
    intro γ₂ p q₁ q₂ hp h1 h2 heq
    have hl1 := (opTrace_spec hord [] p q₁ hp h1).1
    have hl2 := (opTrace_spec hord γ₂ p q₂ hp h2).1
    have : γ₂.length = 0 := by
      have := congrArg List.length heq; simp only [hl1, hl2, List.length_nil] at this; omega
    exact (List.eq_nil_of_length_eq_zero this).symm
  | cons k₁ γ₁ ih =>
    intro γ₂ p q₁ q₂ hp h1 h2 heq
    cases γ₂ with
    | nil =>
      have hl1 := (opTrace_spec hord (k₁ :: γ₁) p q₁ hp h1).1
      have hl2 := (opTrace_spec hord [] p q₂ hp h2).1
      have := congrArg List.length heq
      simp only [hl1, hl2, List.length_cons, List.length_nil] at this
      omega
    | cons k₂ γ₂ =>
      simp only [SCGen.opState] at h1 h2
      cases hk₁ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
      | none => rw [hk₁] at h1; simp at h1
      | some p₁' =>
        cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
        | none => rw [hk₂] at h2; simp at h2
        | some p₂' =>
          rw [hk₁] at h1; rw [hk₂] at h2
          simp only [opTrace, hk₁, hk₂, List.cons.injEq] at heq
          have hp₁_root : p₁'.2 ∈ p₁'.1 := SCGen.kids_root_mem (fun x hx => by
            have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
            (hord p.1 p.2).1 (List.mem_of_getElem? hk₁)
          have hp₂_root : p₂'.2 ∈ p₂'.1 := SCGen.kids_root_mem (fun x hx => by
            have := ((hord p.1 p.2).2 x).1 hx; exact mem_erase.2 ⟨this.2.1, this.1⟩)
            (hord p.1 p.2).1 (List.mem_of_getElem? hk₂)
          have hh1 := (opTrace_spec hord γ₁ p₁' q₁ hp₁_root h1).2.1
          have hh2 := (opTrace_spec hord γ₂ p₂' q₂ hp₂_root h2).2.1
          have hhead_eq : p₁'.2 = p₂'.2 := by
            have := congrArg List.head? heq.2
            rw [hh1, hh2, Option.some.injEq] at this
            exact this
          have hlt₁ : (k₁ : ℕ) < (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length :=
            (List.getElem?_eq_some_iff.1 hk₁).1
          have hlt₂ : (k₂ : ℕ) < (SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).length :=
            (List.getElem?_eq_some_iff.1 hk₂).1
          have hget₁ := (List.getElem?_eq_some_iff.1 hk₁).2
          have hget₂ := (List.getElem?_eq_some_iff.1 hk₂).2
          have hnd : ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd).Nodup := by
            rw [kids_map_snd]; exact (hord p.1 p.2).1
          have hinj := List.nodup_iff_injective_getElem.1 hnd
          have heq_snd :
              ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd)[(k₁ : ℕ)]'(by simp; exact hlt₁) =
              ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd)[(k₂ : ℕ)]'(by simp; exact hlt₂) := by
            simp only [List.getElem_map, hget₁, hget₂, hhead_eq]
          have hfin : (⟨(k₁ : ℕ), by simp; exact hlt₁⟩ :
              Fin ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2)).map Prod.snd).length) =
              ⟨(k₂ : ℕ), by simp; exact hlt₂⟩ := hinj heq_snd
          have hk_eq : k₁ = k₂ := Fin.ext (Fin.mk.inj hfin)
          subst hk_eq
          have hp'_eq : p₁' = p₂' := Option.some.inj (hk₁.symm.trans hk₂)
          subst hp'_eq
          exact congrArg (k₁ :: ·) (ih γ₂ p₁' q₁ q₂ hp₁_root h1 h2 heq.2)

private def wordsLe (d R : ℕ) : Finset (List (Fin d)) :=
  (range (R + 1)).biUnion (fun k => (univ : Finset (Fin k → Fin d)).image List.ofFn)

private lemma mem_wordsLe {d R : ℕ} {γ : List (Fin d)} (h : γ.length ≤ R) : γ ∈ wordsLe d R := by
  unfold wordsLe
  refine mem_biUnion.2 ⟨γ.length, mem_range.2 (by omega),
    mem_image.2 ⟨fun k : Fin γ.length => γ[k.1], mem_univ _, ?_⟩⟩
  exact List.ext_getElem (by simp) fun i _ _ => by simp

private def canonOrd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (v : V) : List V :=
  ((T.erase v).filter (G.Adj v)).toList

private def hitD {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (R0 : Finset V) (w : V) (D : Finset V) (γ : List (Fin d)) : Prop :=
  ∃ p, SCGen.opState (canonOrd G) (R0, w) γ = some p ∧ p.2 ∈ D

private def firstHitD {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (R0 : Finset V) (w : V) (D : Finset V) (γ : List (Fin d)) :
    Prop :=
  hitD G R0 w D γ ∧ ∀ γ', γ' <+: γ → γ' ≠ γ → ¬ hitD G R0 w D γ'

private lemma vacf_sdiff_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d)
    {z w : V} (hzw : G.Adj z w) {D : Finset V} (hwD : w ∉ D) (hDadj : ∀ u ∈ D, G.Adj z u)
    {s : ℝ} (hs : 0 < s)
    (hpsh : ∀ (lamT t occ : List (Fin d) → ℝ),
      SCAng.IsHCRows d (lamc d / (1 + lamc d)) lamT t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lamT t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - (2 + 2 * s)⁻¹)) :
    |SCGen.vacf G lam ((univ.erase z) \ D) w - SCGen.vacf G lam (univ.erase z) w| ≤
      2 * am_A0 d * (2 * (d : ℝ) ^ 2) ^ (1 - (2 + 2 * s)⁻¹) *
        cycleSum G d z ^ (1 - (2 + 2 * s)⁻¹) := by
  classical
  set R0 : Finset V := univ.erase z
  have hwR0 : w ∈ R0 := mem_erase.2 ⟨(G.ne_of_adj hzw).symm, mem_univ w⟩
  have hord : SCGen.IsSlotOrder G (canonOrd G) := SCGen.isSlotOrder_canon
  have hroot : (canonOrd G R0 w).length ≤ d := by
    unfold canonOrd
    rw [Finset.length_toList]
    have hsub : (R0.erase w).filter (G.Adj w) ⊆ (G.neighborFinset w).erase z := by
      intro x hx
      rw [mem_filter, mem_erase, mem_erase] at hx
      exact mem_erase.2 ⟨hx.1.2.1, (G.mem_neighborFinset w x).2 hx.2⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset w z).2 hzw.symm),
      G.card_neighborFinset_eq_degree] at hc
    have := hdeg w
    omega
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hlam1 : ∀ v, lam v ≤ lamc d := fun v => (hlam v).2
  set lam₁ : V → ℝ := fun x => if x ∈ D then 0 else lam x
  have hlam₁0 : ∀ v, 0 ≤ lam₁ v := fun v => by simp only [lam₁]; split_ifs <;> [exact le_rfl; exact hlam0 v]
  have hlam₁1 : ∀ v, lam₁ v ≤ lamc d := fun v => by
    simp only [lam₁]; split_ifs <;> [exact (lamc_pos hd).le; exact hlam1 v]
  set R := R0.card
  have hvt₁ := SCGen.op_isVacTree hd hdeg lam₁ hlam₁0 hlam₁1 hord R0 hwR0 hroot R
  have hvt₂ := SCGen.op_isVacTree hd hdeg lam hlam0 hlam1 hord R0 hwR0 hroot R
  have hat₁ := hvt₁.toAng hd
  have hat₂ := hvt₂.toAng hd
  set y₁ : List (Fin d) → ℝ := fun γ => am_ang (SCGen.opZ G lam₁ (canonOrd G) R0 w γ)
  set y₂ : List (Fin d) → ℝ := fun γ => am_ang (SCGen.opZ G lam (canonOrd G) R0 w γ)
  have hy₁_range : ∀ γ, γ.length ≤ R → 0 ≤ y₁ γ ∧ y₁ γ ≤ am_A0 d := fun γ hγ =>
    ⟨am_ang_nonneg _, am_ang_le hd (hvt₁.range hd γ hγ).1⟩
  have hy₂_range : ∀ γ, γ.length ≤ R → 0 ≤ y₂ γ ∧ y₂ γ ≤ am_A0 d := fun γ hγ =>
    ⟨am_ang_nonneg _, am_ang_le hd (hvt₂.range hd γ hγ).1⟩
  set S : Finset (List (Fin d)) := (wordsLe d R).filter (firstHitD (d := d) G R0 w D)
  have hS_pf : SCAng.PrefixFree S := by
    intro σ₁ h₁ σ₂ h₂ hpre
    by_contra hne
    exact (mem_filter.1 h₂).2.2 σ₁ hpre hne (mem_filter.1 h₁).2.1
  have hS_len : ∀ σ ∈ S, σ.length ≤ R := by
    intro σ hσ
    have hmem := (mem_filter.1 hσ).1
    unfold wordsLe at hmem
    obtain ⟨k, hk, hmemk⟩ := mem_biUnion.1 hmem
    obtain ⟨f, _, rfl⟩ := mem_image.1 hmemk
    simp only [List.length_ofFn]
    exact Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hβ0 : 0 ≤ lamc d / (1 + lamc d) := by have := lamc_pos hd; positivity
  have hstep_exists : ∀ γ : List (Fin d),
      ∃ q : Fin d → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ lamc d / (1 + lamc d)) ∧
        (γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          |y₁ γ - y₂ γ| ≤ ∑ i : Fin d,
            Real.sqrt (parentOcc (SCGen.opAct lam (canonOrd G) R0 w γ) q * q i) *
              |y₁ (γ ++ [i]) - y₂ (γ ++ [i])|) := by
    intro γ
    by_cases hcond : γ.length < R ∧ ∀ σ ∈ S, ¬ σ <+: γ
    · have hact_eq : SCGen.opAct lam₁ (canonOrd G) R0 w γ = SCGen.opAct lam (canonOrd G) R0 w γ := by
        unfold SCGen.opAct
        cases hst : SCGen.opState (canonOrd G) (R0, w) γ with
        | none => rfl
        | some p =>
          have hpD : p.2 ∉ D := by
            intro hpD
            have hex : ∃ n, ∃ _ : n ≤ γ.length, hitD G R0 w D (γ.take n) :=
              ⟨γ.length, le_rfl, by rw [List.take_length]; exact ⟨p, hst, hpD⟩⟩
            let n₀ := Nat.find hex
            obtain ⟨hn₀_le, hn₀_hit⟩ := Nat.find_spec hex
            have hfh : firstHitD G R0 w D (γ.take n₀) := by
              refine ⟨hn₀_hit, fun γ' hpre hne hhit' => ?_⟩
              have hlt : γ'.length < n₀ := by
                have hle' := hpre.length_le
                have hlenT : (γ.take n₀).length = n₀ := by rw [List.length_take]; omega
                have hne_len : γ'.length ≠ n₀ := fun heq => hne (hpre.eq_of_length (by omega))
                omega
              have hγ'_eq : γ' = γ.take γ'.length :=
                List.prefix_iff_eq_take.1 (hpre.trans (List.take_prefix n₀ γ))
              exact Nat.find_min hex hlt ⟨by omega, hγ'_eq ▸ hhit'⟩
            have hmemS : γ.take n₀ ∈ S :=
              mem_filter.2 ⟨mem_wordsLe (by rw [List.length_take]; omega), hfh⟩
            exact hcond.2 (γ.take n₀) hmemS (List.take_prefix n₀ γ)
          simp only [lam₁, if_neg hpD]
      have ha_r : ∀ i, 0 ≤ y₁ (γ ++ [i]) ∧ y₁ (γ ++ [i]) ≤ am_A0 d :=
        fun i => hy₁_range (γ ++ [i]) (by simp; omega)
      have hb_r : ∀ i, 0 ≤ y₂ (γ ++ [i]) ∧ y₂ (γ ++ [i]) ≤ am_A0 d :=
        fun i => hy₂_range (γ ++ [i]) (by simp; omega)
      obtain ⟨q, hq, hmvt⟩ := angF_mvt hd (hat₂.act_nonneg γ hcond.1)
        (fun i => y₁ (γ ++ [i])) (fun i => y₂ (γ ++ [i])) ha_r hb_r
      refine ⟨q, hq, fun _ _ => ?_⟩
      have hr₁ := hat₁.recur γ hcond.1
      have hr₂ := hat₂.recur γ hcond.1
      rw [hact_eq] at hr₁
      rw [hr₁, hr₂]
      exact hmvt
    · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, hβ0⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  choose qRow hqRow_mem hqRow_step using hstep_exists
  let occ : List (Fin d) → ℝ := fun w =>
    match w.reverse with
    | [] => 0
    | i :: r => qRow r.reverse i
  have hocc_child : ∀ γ (i : Fin d), occ (γ ++ [i]) = qRow γ i := by intro γ i; simp [occ]
  let lamT : List (Fin d) → ℝ := SCGen.opAct lam (canonOrd G) R0 w
  have hrows : SCAng.IsHCRows d (lamc d / (1 + lamc d)) lamT (fun _ => 0) occ :=
    { lam_nonneg := fun γ => by unfold lamT SCGen.opAct; split <;> [exact hlam0 _; exact le_rfl]
      lam_le := fun γ => by unfold lamT SCGen.opAct; split <;> [exact hlam1 _; exact (lamc_pos hd).le]
      t_nonneg := fun _ => le_rfl
      child_nonneg := fun γ i => by rw [hocc_child]; exact (hqRow_mem γ i).1
      child_le := fun γ i => by rw [hocc_child]; exact (hqRow_mem γ i).2 }
  let νW : List (Fin d) → Fin d → ℝ := fun γ i =>
    (d : ℝ)⁻¹ * SCAng.rowW d lamT (fun _ => 0) occ γ i
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hν_eq : ∀ γ i, νW γ i = Real.sqrt (parentOcc (lamT γ) (qRow γ) * qRow γ i) := by
    intro γ i
    simp only [νW, SCAng.rowW, SCAng.infW, SCAng.angW, mul_zero, neg_zero, Real.exp_zero, one_mul,
      mul_one, hocc_child]
    field_simp
  have hν0 : ∀ γ i, 0 ≤ νW γ i := fun γ i => mul_nonneg (inv_nonneg.2 hd_pos.le) (SCAng.rowW_nonneg ..)
  have hsuper := SCAng.superMean_le R νW (fun γ => |y₁ γ - y₂ γ|) S hν0 hS_pf hS_len
    (fun γ hγ hγS => by simp_rw [hν_eq]; exact hqRow_step γ hγ hγS)
    (fun γ hγ _ => by
      have hnone := opState_none_of_card hord hwR0 (by omega : R0.card ≤ γ.length)
      have hz1 : SCGen.opZ G lam₁ (canonOrd G) R0 w γ = 1 := by unfold SCGen.opZ; rw [hnone]
      have hz2 : SCGen.opZ G lam (canonOrd G) R0 w γ = 1 := by unfold SCGen.opZ; rw [hnone]
      simp [y₁, y₂, hz1, hz2])
  have hroot_eq : |y₁ [] - y₂ []| =
      |am_ang (SCGen.vacf G lam (R0 \ D) w) - am_ang (SCGen.vacf G lam R0 w)| := by
    dsimp only [y₁, y₂, SCGen.opZ, SCGen.opState, lam₁]
    rw [vacf_zero_on G lam R0 D w]
  have hdiff_le : ∀ σ ∈ S, |y₁ σ - y₂ σ| ≤ am_A0 d := fun σ hσ => by
    have h1 := hy₁_range σ (hS_len σ hσ)
    have h2 := hy₂_range σ (hS_len σ hσ)
    rw [abs_le]; constructor <;> linarith
  have hA0_nn : 0 ≤ am_A0 d := (hy₁_range [] (Nat.zero_le _)).1.trans (hy₁_range [] (Nat.zero_le _)).2
  have hang_bound : |am_ang (SCGen.vacf G lam (R0 \ D) w) - am_ang (SCGen.vacf G lam R0 w)| ≤
      am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹) := by
    rw [← hroot_eq]
    calc |y₁ [] - y₂ []|
        ≤ ∑ σ ∈ S, SCAng.pathW νW σ * |y₁ σ - y₂ σ| := hsuper
      _ ≤ ∑ σ ∈ S, SCAng.pathW νW σ * am_A0 d :=
          sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hdiff_le σ hσ) (SCAng.pathW_nonneg hν0 σ)
      _ = am_A0 d * ∑ σ ∈ S, SCAng.pathW νW σ := by rw [← sum_mul, mul_comm]
      _ ≤ am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹) :=
          mul_le_mul_of_nonneg_left (hpsh lamT (fun _ => 0) occ hrows S hS_pf) hA0_nn
  -- Convert angle difference to vacancy difference via `cs_tanh_sq_lip`
  have hvac_lip : |SCGen.vacf G lam (R0 \ D) w - SCGen.vacf G lam R0 w| ≤
      2 * |am_ang (SCGen.vacf G lam (R0 \ D) w) - am_ang (SCGen.vacf G lam R0 w)| := by
    have h1 := SCGen.vacf_bounds (G := G) hlam0 hlam1 (R0 \ D) w
    have h2 := SCGen.vacf_bounds (G := G) hlam0 hlam1 R0 w
    have hlc := lamc_pos hd
    have hp1 : 0 < SCGen.vacf G lam (R0 \ D) w := lt_of_lt_of_le (by positivity) h1.1
    have hp2 : 0 < SCGen.vacf G lam R0 w := lt_of_lt_of_le (by positivity) h2.1
    have ht1 : Real.tanh (am_ang (SCGen.vacf G lam (R0 \ D) w)) ^ 2 =
        1 - SCGen.vacf G lam (R0 \ D) w := by
      rw [am_tanh_ang hp1 h1.2, Real.sq_sqrt (by linarith [h1.2])]
    have ht2 : Real.tanh (am_ang (SCGen.vacf G lam R0 w)) ^ 2 =
        1 - SCGen.vacf G lam R0 w := by
      rw [am_tanh_ang hp2 h2.2, Real.sq_sqrt (by linarith [h2.2])]
    have hsub : SCGen.vacf G lam (R0 \ D) w - SCGen.vacf G lam R0 w =
        Real.tanh (am_ang (SCGen.vacf G lam R0 w)) ^ 2 -
          Real.tanh (am_ang (SCGen.vacf G lam (R0 \ D) w)) ^ 2 := by linarith
    rw [hsub, abs_sub_comm (am_ang (SCGen.vacf G lam (R0 \ D) w))]
    exact cs_tanh_sq_lip _ _
  -- Map each `σ ∈ S` injectively into simple paths `w → z` of length `≥ 2`
  let φ : List (Fin d) → List V := fun σ => opTrace (canonOrd G) (R0, w) σ ++ [z]
  have hφ_mem : ∀ σ ∈ S, φ σ ∈ (Walks.pl G w z).filter (fun l => 2 ≤ l.length - 1) := by
    intro σ hσ
    obtain ⟨p, hp_st, hp_D⟩ := (mem_filter.1 hσ).2.1
    obtain ⟨hlen, hhead, hlast, hnd, hch, hsub⟩ := opTrace_spec hord σ (R0, w) p hwR0 hp_st
    have hσ_ne : σ ≠ [] := by
      rintro rfl
      simp only [SCGen.opState, Option.some.injEq] at hp_st
      rw [← hp_st] at hp_D
      exact hwD hp_D
    have hσ_pos : 1 ≤ σ.length := List.length_pos_of_ne_nil hσ_ne
    have htr_ne : opTrace (canonOrd G) (R0, w) σ ≠ [] := by
      intro hnil; rw [hnil] at hhead; simp at hhead
    have hz_not : z ∉ opTrace (canonOrd G) (R0, w) σ := fun hm =>
      (mem_erase.1 (hsub z hm)).1 rfl
    rw [mem_filter, Walks.mem_pl]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [φ, List.head?_append_of_ne_nil _ htr_ne, hhead]
    · simp only [φ, List.getLast?_concat]
    · exact List.nodup_append.2 ⟨hnd, List.nodup_singleton z, fun x hx y hy => by
        rw [List.mem_singleton.1 hy]; exact fun h => hz_not (h ▸ hx)⟩
    · refine List.isChain_append.2 ⟨hch, List.isChain_singleton z, fun x hx y hy => ?_⟩
      have hx' : x = p.2 := Option.some.inj (hx.symm.trans hlast)
      have hy' : y = z := by simpa [eq_comm] using hy
      rw [hx', hy']
      exact (hDadj p.2 hp_D).symm
    · simp only [φ, List.length_append, List.length_singleton, hlen]
      omega
  have hφ_inj : Set.InjOn φ (S : Set (List (Fin d))) := by
    intro σ₁ h₁ σ₂ h₂ heq
    obtain ⟨p₁, hp₁, _⟩ := (mem_filter.1 h₁).2.1
    obtain ⟨p₂, hp₂, _⟩ := (mem_filter.1 h₂).2.1
    have htr_eq : opTrace (canonOrd G) (R0, w) σ₁ = opTrace (canonOrd G) (R0, w) σ₂ :=
      List.append_inj_left' heq rfl
    exact opTrace_inj hord σ₁ σ₂ (R0, w) p₁ p₂ hwR0 hp₁ hp₂ htr_eq
  have hmass_tail : (d : ℝ)⁻¹ * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length ≤ Walks.greenTail G d 2 w z := by
    rw [Walks.greenTail_eq_gw, Walks.gw, mul_sum]
    have hcongr : ∑ σ ∈ S, (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ σ.length = ∑ σ ∈ S, Walks.wd d (φ σ) := by
      refine sum_congr rfl fun σ hσ => ?_
      obtain ⟨p, hp_st, _⟩ := (mem_filter.1 hσ).2.1
      have hlen := (opTrace_spec hord σ (R0, w) p hwR0 hp_st).1
      unfold Walks.wd
      simp only [φ, List.length_append, List.length_singleton, hlen, Nat.add_sub_cancel, pow_succ']
    rw [hcongr, ← sum_image hφ_inj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hφ_mem)
      fun l _ _ => Walks.wd_nonneg d l
  have htail_cyc : (d : ℝ)⁻¹ * Walks.greenTail G d 2 w z ≤ 2 * cycleSum G d z := by
    unfold cycleSum
    have hw_mem : w ∈ univ.filter (G.Adj z) := mem_filter.2 ⟨mem_univ w, hzw⟩
    have hle := single_le_sum (f := fun u => (d : ℝ)⁻¹ * Walks.greenTail G d 2 u z)
      (fun u _ => mul_nonneg (inv_nonneg.2 hd_pos.le) (Walks.greenTail_nonneg G d 2 u z)) hw_mem
    linarith
  have hmass_cyc : ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length ≤ 2 * (d : ℝ) ^ 2 * cycleSum G d z := by
    have h1 : ((d : ℝ)⁻¹) ^ 2 * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length ≤ 2 * cycleSum G d z := by
      calc ((d : ℝ)⁻¹) ^ 2 * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length
          = (d : ℝ)⁻¹ * ((d : ℝ)⁻¹ * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := by ring
        _ ≤ (d : ℝ)⁻¹ * Walks.greenTail G d 2 w z :=
            mul_le_mul_of_nonneg_left hmass_tail (inv_nonneg.2 hd_pos.le)
        _ ≤ 2 * cycleSum G d z := htail_cyc
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (d : ℝ))
    have hinv : (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hd_pos.ne', one_pow]
    calc ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length
        = (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ 2 * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length := by rw [hinv, one_mul]
      _ = (d : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ 2 * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := by ring
      _ ≤ (d : ℝ) ^ 2 * (2 * cycleSum G d z) := h2
      _ = 2 * (d : ℝ) ^ 2 * cycleSum G d z := by ring
  have hν_pos : 0 < 1 - (2 + 2 * s)⁻¹ := by
    have h2 : (2 : ℝ) < 2 + 2 * s := by linarith
    have hi : (2 + 2 * s)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
    linarith
  have hcyc_nn : 0 ≤ cycleSum G d z := by
    unfold cycleSum
    exact mul_nonneg (by norm_num) (sum_nonneg fun u _ =>
      mul_nonneg (inv_nonneg.2 hd_pos.le) (Walks.greenTail_nonneg G d 2 u z))
  have hmass_nn : 0 ≤ ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length :=
    sum_nonneg fun σ _ => pow_nonneg (inv_nonneg.2 hd_pos.le) _
  have hrpow := Real.rpow_le_rpow hmass_nn hmass_cyc hν_pos.le
  rw [Real.mul_rpow (by positivity) hcyc_nn] at hrpow
  calc |SCGen.vacf G lam (R0 \ D) w - SCGen.vacf G lam R0 w|
      ≤ 2 * |am_ang (SCGen.vacf G lam (R0 \ D) w) - am_ang (SCGen.vacf G lam R0 w)| := hvac_lip
    _ ≤ 2 * (am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹)) :=
        mul_le_mul_of_nonneg_left hang_bound (by norm_num)
    _ ≤ 2 * (am_A0 d * ((2 * (d : ℝ) ^ 2) ^ (1 - (2 + 2 * s)⁻¹) *
          cycleSum G d z ^ (1 - (2 + 2 * s)⁻¹))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hA0_nn) (by norm_num)
    _ = 2 * am_A0 d * (2 * (d : ℝ) ^ 2) ^ (1 - (2 + 2 * s)⁻¹) *
          cycleSum G d z ^ (1 - (2 + 2 * s)⁻¹) := by ring

/-! ### Main theorem [J4] -/

/-- **[J4]** (`proof/batches.md:56-58`): `|e_z| ≤ C · cycleSum(z)^ν`, `ν > 1/2`. -/
theorem j4_proof {d : ℕ} (hd : 2 ≤ d) : J4Stmt d := by
  have hlc := lamc_pos hd
  have hβ0 : 0 ≤ lamc d / (1 + lamc d) := by positivity
  have hβ1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨s, hs, hpsh_all⟩ := SCAng.psh_hc hd hβ0 hβ1
  set ν : ℝ := 1 - (2 + 2 * s)⁻¹ with hν_def
  have hν_gt : 1 / 2 < ν := by
    have h2 : (2 : ℝ) < 2 + 2 * s := by linarith
    have hi : (2 + 2 * s)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
    rw [hν_def]; linarith
  have hpsh : ∀ (lamT t occ : List (Fin d) → ℝ),
      SCAng.IsHCRows d (lamc d / (1 + lamc d)) lamT t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lamT t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - (2 + 2 * s)⁻¹) :=
    hpsh_all (2 + 2 * s) (by linarith) le_rfl
  set C : ℝ := lamc d * (d : ℝ) * (2 * am_A0 d * (2 * (d : ℝ) ^ 2) ^ ν) with hC_def
  have hA0_nn : 0 ≤ am_A0 d := (cs_A0_pos hd).le
  have hC_nn : 0 ≤ C := by rw [hC_def]; positivity
  refine ⟨ν, C, hν_gt, hC_nn, ?_⟩
  intro V _ _ G _ hdeg lam hlam a z haz
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hlam1 : ∀ v, lam v ≤ lamc d := fun v => (hlam v).2
  set U : Finset V := univ.erase a
  have hzU : z ∈ U := mem_erase.2 ⟨(G.ne_of_adj haz).symm, mem_univ z⟩
  set L : List V := (kidsF G a z).toList
  have hL_nd : L.Nodup := Finset.nodup_toList _
  have hL_fin : L.toFinset = kidsF G a z := Finset.toList_toFinset _
  have hdel : (U.erase z) \ L.toFinset = delN G U z := by
    rw [hL_fin]
    ext x
    simp only [U, kidsF, delN, mem_sdiff, mem_erase, G.mem_neighborFinset, mem_filter, mem_univ,
      and_true]
    tauto
  have hZ : ∀ R ⊆ U, SCGen.Zf G lam R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam0 R)).ne'
  have hrec := SCGen.op_rec lam hzU L hdel hZ
  have hvacU_b := SCGen.vacf_bounds (G := G) hlam0 hlam1 U z
  have hvacU_pos : 0 < SCGen.vacf G lam U z := lt_of_lt_of_le (by positivity) hvacU_b.1
  have hs_az : SCCutsPre.sRow (SCProb.hcMu G lam) a z = 1 - SCGen.vacf G lam U z :=
    sRow_eq_one_sub_vacf G hlam0 haz
  have hs_prod : SCCutsPre.sRow (SCProb.hcMu G lam) a z =
      SCGen.vacf G lam U z * lam z *
        ((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam p.1 p.2)).prod := by
    rw [hs_az]
    have hmul := congrArg (fun t => SCGen.vacf G lam U z * t) hrec
    rw [mul_one_div_cancel hvacU_pos.ne'] at hmul
    linarith
  have hm_prod : mStep G lam a z =
      SCGen.vacf G lam U z * lam z *
        ((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam (univ.erase z) p.2)).prod := by
    unfold mStep
    rw [hs_az, sub_sub_cancel]
    congr 1
    have hprod_eq : ∏ w ∈ kidsF G a z, (1 - SCCutsPre.sRow (SCProb.hcMu G lam) z w) =
        ∏ w ∈ kidsF G a z, SCGen.vacf G lam (univ.erase z) w := by
      refine prod_congr rfl fun w hw => ?_
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).1 (mem_erase.1 hw).2
      rw [sRow_eq_one_sub_vacf G hlam0 hzw, sub_sub_cancel]
    rw [hprod_eq]
    have hmap : ((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam (univ.erase z) p.2)) =
        L.map (fun w => SCGen.vacf G lam (univ.erase z) w) := by
      calc ((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam (univ.erase z) p.2))
          = ((SCGen.kids (U.erase z) L).map Prod.snd).map
              (fun w => SCGen.vacf G lam (univ.erase z) w) := by rw [List.map_map]; rfl
        _ = L.map (fun w => SCGen.vacf G lam (univ.erase z) w) := by rw [kids_map_snd]
    have hprod_list : ∀ (l : List V), l.Nodup →
        ∏ w ∈ l.toFinset, SCGen.vacf G lam (univ.erase z) w =
          (l.map (fun w => SCGen.vacf G lam (univ.erase z) w)).prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons u t ih =>
        intro hnd
        have hnd' := List.nodup_cons.1 hnd
        rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd'.1), List.map_cons,
          List.prod_cons, ih hnd'.2]
    rw [hmap, ← hL_fin, hprod_list L hL_nd]
  have he_eq : eStep G lam a z = SCGen.vacf G lam U z * lam z *
      (((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam p.1 p.2)).prod -
        ((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam (univ.erase z) p.2)).prod) := by
    unfold eStep
    rw [hs_prod, hm_prod]
    ring
  have hvb : ∀ (T : Finset V) (v : V), 0 ≤ SCGen.vacf G lam T v ∧ SCGen.vacf G lam T v ≤ 1 :=
    fun T v => ⟨le_trans (by positivity) (SCGen.vacf_bounds (G := G) hlam0 hlam1 T v).1,
      (SCGen.vacf_bounds (G := G) hlam0 hlam1 T v).2⟩
  have htele := abs_prod_map_sub_le (SCGen.kids (U.erase z) L)
    (fun p => SCGen.vacf G lam p.1 p.2) (fun p => SCGen.vacf G lam (univ.erase z) p.2)
    (fun p _ => hvb p.1 p.2) (fun p _ => hvb (univ.erase z) p.2)
  have hUz_sdiff : U.erase z = (univ.erase z) \ {a} := by
    ext x; simp only [U, mem_erase, mem_sdiff, mem_singleton, mem_univ, and_true]
  have hdisj : ∀ u ∈ L, u ∉ ({a} : Finset V) := fun u hu => by
    have hu' : u ∈ kidsF G a z := by rw [← hL_fin]; exact List.mem_toFinset.2 hu
    simp only [mem_singleton]
    exact (mem_erase.1 hu').1
  set M : ℝ := 2 * am_A0 d * (2 * (d : ℝ) ^ 2) ^ ν * cycleSum G d z ^ ν
  have hterm : ∀ p ∈ SCGen.kids (U.erase z) L,
      |SCGen.vacf G lam p.1 p.2 - SCGen.vacf G lam (univ.erase z) p.2| ≤ M := by
    intro p hp
    rw [hUz_sdiff] at hp
    obtain ⟨D, hD1, hD2, hD3, hD4⟩ := mem_kids_sdiff (univ.erase z) {a} L hL_nd hdisj p hp
    have hp2_kids : p.2 ∈ kidsF G a z := by rw [← hL_fin]; exact List.mem_toFinset.2 hD2
    have hzw : G.Adj z p.2 := (G.mem_neighborFinset z p.2).1 (mem_erase.1 hp2_kids).2
    have hDadj : ∀ u ∈ D, G.Adj z u := fun u hu => by
      rcases hD4 u hu with hu1 | hu2
      · rw [mem_singleton.1 hu1]; exact haz.symm
      · have : u ∈ kidsF G a z := by rw [← hL_fin]; exact List.mem_toFinset.2 hu2
        exact (G.mem_neighborFinset z u).1 (mem_erase.1 this).2
    rw [hD1]
    exact vacf_sdiff_bound hd hdeg hlam hzw hD3 hDadj hs hpsh
  have hsum_le : ((SCGen.kids (U.erase z) L).map
      (fun p => |SCGen.vacf G lam p.1 p.2 - SCGen.vacf G lam (univ.erase z) p.2|)).sum ≤
      ((SCGen.kids (U.erase z) L).length : ℝ) * M := by
    have h1 : ∀ l : List (Finset V × V), (∀ p ∈ l, |SCGen.vacf G lam p.1 p.2 -
        SCGen.vacf G lam (univ.erase z) p.2| ≤ M) →
        (l.map (fun p => |SCGen.vacf G lam p.1 p.2 -
          SCGen.vacf G lam (univ.erase z) p.2|)).sum ≤ (l.length : ℝ) * M := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons q t iht =>
        intro hq
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hq q List.mem_cons_self
        have h2 := iht (fun p hp => hq p (List.mem_cons_of_mem q hp))
        linarith
    exact h1 _ hterm
  have hlen_le : (SCGen.kids (U.erase z) L).length ≤ d := by
    rw [SCGen.length_kids]
    simp only [L, Finset.length_toList, kidsF]
    rw [card_erase_of_mem ((G.mem_neighborFinset z a).2 haz.symm),
      G.card_neighborFinset_eq_degree]
    have := hdeg z
    omega
  have hM_nn : 0 ≤ M := by
    have hcyc_nn : 0 ≤ cycleSum G d z := by
      unfold cycleSum
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      exact mul_nonneg (by norm_num) (sum_nonneg fun u _ =>
        mul_nonneg (inv_nonneg.2 hd_pos.le) (Walks.greenTail_nonneg G d 2 u z))
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hcyc_nn ν)
  have hpref : 0 ≤ SCGen.vacf G lam U z * lam z ∧ SCGen.vacf G lam U z * lam z ≤ lamc d :=
    ⟨mul_nonneg hvacU_pos.le (hlam0 z), by
      calc SCGen.vacf G lam U z * lam z ≤ 1 * lamc d :=
            mul_le_mul hvacU_b.2 (hlam1 z) (hlam0 z) zero_le_one
        _ = lamc d := one_mul _⟩
  rw [he_eq, abs_mul, abs_of_nonneg hpref.1]
  calc SCGen.vacf G lam U z * lam z *
        |((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam p.1 p.2)).prod -
          ((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam (univ.erase z) p.2)).prod|
      ≤ lamc d * ((SCGen.kids (U.erase z) L).length : ℝ) * M := by
        calc SCGen.vacf G lam U z * lam z *
              |((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam p.1 p.2)).prod -
                ((SCGen.kids (U.erase z) L).map (fun p => SCGen.vacf G lam (univ.erase z) p.2)).prod|
            ≤ lamc d * (((SCGen.kids (U.erase z) L).length : ℝ) * M) :=
              mul_le_mul hpref.2 (htele.trans hsum_le) (abs_nonneg _) hlc.le
          _ = lamc d * ((SCGen.kids (U.erase z) L).length : ℝ) * M := by ring
    _ ≤ lamc d * (d : ℝ) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM_nn
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_le) hlc.le
    _ = C * cycleSum G d z ^ ν := by rw [hC_def]; simp only [M]; ring

end CritFPTAS.SCBatches.N

#print axioms CritFPTAS.SCBatches.N.j4_proof
