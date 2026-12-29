import CritFPTAS.SCShortDefs

/-!
# Proof of `z6_unswitched` (`SCShortN_z6_unswitched`, sorry-free)

Source: `proof/shortening.md:65–73, 89–94` (unswitched `(Z6)` coefficient bounds).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-! ## Section 1: `dpow`, polynomial-vs-exponential absorption, and `routeE`/`unionLen` -/

private lemma d_pos (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity

private lemma d_gt_one {n : ℕ} (hd : 2 ≤ n + 1) : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
  have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  linarith

private lemma dpow_pos {n : ℕ} (x : ℝ) : 0 < dpow n x :=
  Real.rpow_pos_of_pos (d_pos n) (-x)

private lemma dpow_nonneg {n : ℕ} (x : ℝ) : 0 ≤ dpow n x :=
  (dpow_pos x).le

private lemma dpow_zero {n : ℕ} : dpow n 0 = 1 := by
  simp [dpow]

private lemma dpow_add {n : ℕ} (x y : ℝ) : dpow n (x + y) = dpow n x * dpow n y := by
  unfold dpow
  rw [neg_add, Real.rpow_add (d_pos n)]

private lemma dpow_anti {n : ℕ} (hd : 2 ≤ n + 1) {x y : ℝ} (h : x ≤ y) :
    dpow n y ≤ dpow n x :=
  Real.rpow_le_rpow_of_exponent_le (d_gt_one hd).le (neg_le_neg h)

private lemma dpow_shift {n : ℕ} (hd : 2 ≤ n + 1) {α : ℝ} (hα : 0 ≤ α) {a b c : ℕ}
    (h : a ≤ b + c) :
    dpow n (α * (b : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (α * (c : ℝ)) * dpow n (α * (a : ℝ)) := by
  have h1 : dpow n (α * (b : ℝ)) =
      ((n + 1 : ℕ) : ℝ) ^ (α * (c : ℝ)) * dpow n (α * ((b + c : ℕ) : ℝ)) := by
    unfold dpow
    rw [← Real.rpow_add (d_pos n)]
    congr 1
    push_cast
    ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (d_pos n).le _)
  apply dpow_anti hd
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hα

private lemma dpow_split_eps {n : ℕ} {ε : ℝ} (x : ℝ) :
    dpow n ((1 - ε / 2) * x) = dpow n ((ε / 2) * x) * dpow n ((1 - ε) * x) := by
  rw [← dpow_add]
  congr 1
  ring

private lemma poly_sq_mul_dpow {n : ℕ} (hd : 2 ≤ n + 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * dpow n (η * (k : ℝ)) ≤ C := by
  set c : ℝ := η * Real.log ((n + 1 : ℕ) : ℝ) with hc_def
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (d_gt_one hd)
  have hc : 0 < c := mul_pos hη hlog
  refine ⟨2 + 4 / c ^ 2, ?_, fun k => ?_⟩
  · have : (0 : ℝ) ≤ 4 / c ^ 2 := by positivity
    linarith
  have hdpow : dpow n (η * (k : ℝ)) = (Real.exp (c * (k : ℝ)))⁻¹ := by
    unfold dpow
    rw [Real.rpow_def_of_pos (d_pos n), ← Real.exp_neg]
    congr 1
    rw [hc_def]
    ring
  rw [hdpow]
  have hck : 0 ≤ c * (k : ℝ) := by positivity
  have hexp := Real.sum_le_exp_of_nonneg hck 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, zero_add] at hexp
  have hexp_pos : 0 < Real.exp (c * (k : ℝ)) := Real.exp_pos _
  have h1 : (1 : ℝ) ≤ Real.exp (c * (k : ℝ)) := by linarith [sq_nonneg (c * (k : ℝ))]
  have h2 : (c * (k : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (k : ℝ)) := by
    have : ((2 : ℕ) : ℝ) = 2 := by norm_num
    linarith
  have hk2 : 2 * ((k : ℝ) ^ 2) ≤ (4 / c ^ 2) * Real.exp (c * (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 / c ^ 2 by positivity)
    have hlhs : 4 / c ^ 2 * ((c * (k : ℝ)) ^ 2 / 2) = 2 * ((k : ℝ) ^ 2) := by
      field_simp [hc.ne']
      ring
    linarith
  have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 + 4 / c ^ 2) * Real.exp (c * (k : ℝ)) := by
    push_cast
    have htri : ((k : ℝ) + 1) ^ 2 ≤ 2 * (k : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
    nlinarith
  rw [mul_inv_le_iff₀ hexp_pos]
  exact hsq

private lemma card_routeE {n : ℕ} (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hlen := congrArg List.length hij
  simp only [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ z.length),
    Nat.min_eq_left (by omega : j + 1 ≤ z.length)] at hlen
  omega

private lemma unionLen_singleton {n : ℕ} (z : Pos n) : unionLen [z] = z.length := by
  simp [unionLen, card_routeE]

private lemma unionLen_pair {n : ℕ} (a b : Pos n) :
    unionLen [a, b] = (routeE a ∪ routeE b).card := by
  simp [unionLen]

private lemma unionLen_triple {n : ℕ} (a b c : Pos n) :
    unionLen [a, b, c] = (routeE a ∪ routeE b ∪ routeE c).card := by
  simp [unionLen, Finset.union_assoc]

private lemma routeE_subset_of_prefix {n : ℕ} {p z : Pos n} (h : p <+: z) :
    routeE p ⊆ routeE z := by
  obtain ⟨t, rfl⟩ := h
  intro x hx
  unfold routeE at hx ⊢
  rw [Finset.mem_image] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  rw [Finset.mem_range] at hk
  refine ⟨k, Finset.mem_range.mpr (by simp; omega), ?_⟩
  rw [List.take_append_of_le_length (by omega)]

private lemma unionLen_pair_of_prefix {n : ℕ} {y z : Pos n} (h : y <+: z) :
    unionLen [z, y] = unionLen [z] := by
  rw [unionLen_pair, unionLen_singleton, Finset.union_eq_left.mpr (routeE_subset_of_prefix h),
    card_routeE]

private lemma unionLen_triple_of_prefix_fst {n : ℕ} {y z q : Pos n} (h : y <+: z) :
    unionLen [z, q, y] = unionLen [z, q] := by
  rw [unionLen_triple, unionLen_pair,
    Finset.union_eq_left.mpr ((routeE_subset_of_prefix h).trans Finset.subset_union_left)]

private lemma unionLen_triple_of_prefix_snd {n : ℕ} {y z q : Pos n} (h : y <+: q) :
    unionLen [z, q, y] = unionLen [z, q] := by
  rw [unionLen_triple, unionLen_pair,
    Finset.union_eq_left.mpr ((routeE_subset_of_prefix h).trans Finset.subset_union_right)]

private lemma length_le_unionLen_pair {n : ℕ} (z y : Pos n) : z.length ≤ unionLen [z, y] := by
  rw [unionLen_pair, ← card_routeE z]
  exact Finset.card_le_card Finset.subset_union_left

private lemma length_le_unionLen_triple {n : ℕ} (z q y : Pos n) :
    z.length ≤ unionLen [z, q, y] := by
  rw [unionLen_triple, ← card_routeE z]
  exact Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)

private lemma unionLen_pair_le_of_prefix {n : ℕ} {p a b : Pos n} (ha : p <+: a) (hb : p <+: b) :
    unionLen [a, b] ≤ a.length + (b.length - p.length) := by
  rw [unionLen_pair]
  have hsub : routeE a ∪ routeE b ⊆ routeE a ∪ (routeE b \ routeE p) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxa | hxb
    · exact Finset.mem_union_left _ hxa
    · by_cases hxp : x ∈ routeE p
      · exact Finset.mem_union_left _ (routeE_subset_of_prefix ha hxp)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxb, hxp⟩)
  calc (routeE a ∪ routeE b).card
      ≤ (routeE a ∪ (routeE b \ routeE p)).card := Finset.card_le_card hsub
    _ ≤ (routeE a).card + (routeE b \ routeE p).card := Finset.card_union_le _ _
    _ = a.length + (b.length - p.length) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (routeE_subset_of_prefix hb),
          card_routeE, card_routeE, card_routeE]

private lemma unionLen_triple_le_of_prefixes {n : ℕ} {p₁ p₂ z q y : Pos n}
    (h1z : p₁ <+: z) (h1q : p₁ <+: q) (h2z : p₂ <+: z) (h2y : p₂ <+: y) :
    unionLen [z, q, y] ≤ z.length + (q.length - p₁.length) + (y.length - p₂.length) := by
  rw [unionLen_triple]
  have hsub : routeE z ∪ routeE q ∪ routeE y ⊆
      routeE z ∪ (routeE q \ routeE p₁) ∪ (routeE y \ routeE p₂) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hzq | hxy
    · rcases Finset.mem_union.mp hzq with hxz | hxq
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxz)
      · by_cases hx1 : x ∈ routeE p₁
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (routeE_subset_of_prefix h1z hx1))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxq, hx1⟩))
    · by_cases hx2 : x ∈ routeE p₂
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (routeE_subset_of_prefix h2z hx2))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxy, hx2⟩)
  calc (routeE z ∪ routeE q ∪ routeE y).card
      ≤ (routeE z ∪ (routeE q \ routeE p₁) ∪ (routeE y \ routeE p₂)).card := Finset.card_le_card hsub
    _ ≤ (routeE z ∪ (routeE q \ routeE p₁)).card + (routeE y \ routeE p₂).card :=
        Finset.card_union_le _ _
    _ ≤ (routeE z).card + (routeE q \ routeE p₁).card + (routeE y \ routeE p₂).card := by
        gcongr; exact Finset.card_union_le _ _
    _ = z.length + (q.length - p₁.length) + (y.length - p₂.length) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (routeE_subset_of_prefix h1q),
          Finset.card_sdiff, Finset.inter_eq_left.mpr (routeE_subset_of_prefix h2y),
          card_routeE, card_routeE, card_routeE, card_routeE, card_routeE]

private lemma unionLenFrom_singleton {n : ℕ} {u q : Pos n} :
    unionLenFrom u [q] = q.length - u.length := by
  simp [unionLenFrom, unionLen_singleton]

private lemma routeE_subset_union_image_drop {n : ℕ} {u a : Pos n} (h : u <+: a) :
    routeE a ⊆ routeE u ∪ (routeE (a.drop u.length)).image (u ++ ·) := by
  obtain ⟨t, rfl⟩ := h
  intro x hx
  unfold routeE at hx
  rw [Finset.mem_image] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  rw [Finset.mem_range, List.length_append] at hk
  by_cases hku : k + 1 ≤ u.length
  · refine Finset.mem_union_left _ ?_
    unfold routeE
    rw [Finset.mem_image]
    exact ⟨k, Finset.mem_range.mpr (by omega), (List.take_append_of_le_length hku).symm⟩
  · refine Finset.mem_union_right _ ?_
    rw [Finset.mem_image]
    refine ⟨t.take (k + 1 - u.length), ?_, ?_⟩
    · unfold routeE
      rw [Finset.mem_image]
      refine ⟨k - u.length, Finset.mem_range.mpr (by simp; omega), ?_⟩
      simp only [List.drop_left]
      congr 1; omega
    · rw [List.take_append]
      simp [List.take_of_length_le (by omega : u.length ≤ k + 1)]

private lemma unionLen_triple_le_unionLenFrom {n : ℕ} {r u z q y : Pos n}
    (hrz : r <+: z) (hru : r <+: u) (huq : u <+: q) (huy : u <+: y) :
    unionLen [z, q, y] ≤ z.length + (u.length - r.length) + unionLenFrom u [q, y] := by
  rw [unionLen_triple]
  set E := routeE (q.drop u.length) ∪ routeE (y.drop u.length)
  have hEcard : E.card = unionLenFrom u [q, y] := by
    simp [E, unionLenFrom, unionLen_pair]
  have hsub : routeE z ∪ routeE q ∪ routeE y ⊆
      routeE z ∪ (routeE u \ routeE r) ∪ E.image (u ++ ·) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hzq | hxy
    · rcases Finset.mem_union.mp hzq with hxz | hxq
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxz)
      · rcases Finset.mem_union.mp (routeE_subset_union_image_drop huq hxq) with hxu | hxim
        · by_cases hxr : x ∈ routeE r
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (routeE_subset_of_prefix hrz hxr))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxu, hxr⟩))
        · rw [Finset.mem_image] at hxim
          obtain ⟨d, hd, rfl⟩ := hxim
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, Finset.mem_union_left _ hd, rfl⟩)
    · rcases Finset.mem_union.mp (routeE_subset_union_image_drop huy hxy) with hxu | hxim
      · by_cases hxr : x ∈ routeE r
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (routeE_subset_of_prefix hrz hxr))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxu, hxr⟩))
      · rw [Finset.mem_image] at hxim
        obtain ⟨d, hd, rfl⟩ := hxim
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, Finset.mem_union_right _ hd, rfl⟩)
  calc (routeE z ∪ routeE q ∪ routeE y).card
      ≤ (routeE z ∪ (routeE u \ routeE r) ∪ E.image (u ++ ·)).card := Finset.card_le_card hsub
    _ ≤ (routeE z ∪ (routeE u \ routeE r)).card + (E.image (u ++ ·)).card :=
        Finset.card_union_le _ _
    _ ≤ (routeE z).card + (routeE u \ routeE r).card + E.card := by
        have h1 := Finset.card_union_le (routeE z) (routeE u \ routeE r)
        have h2 := Finset.card_image_le (s := E) (f := (u ++ ·))
        omega
    _ = z.length + (u.length - r.length) + unionLenFrom u [q, y] := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (routeE_subset_of_prefix hru),
          card_routeE, card_routeE, card_routeE, hEcard]

/-! ## Section 2: Complex MVT and 2nd-order mixed difference on an open ball -/

private lemma analyticOnNhd_of_diffOn_shell {n L : ℕ} {F : (ShellIx n L → ℂ) → ℂ}
    {c : ShellIx n L → ℂ} {r : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball c r)) :
    AnalyticOnNhd ℂ F (Metric.ball c r) := by
  let e : (ShellIx n L → ℂ) ≃L[ℂ] (Fin ((n + 1) ^ L) → ℂ) :=
    (LinearEquiv.piCongrLeft' ℂ (fun _ => ℂ) (shellEquiv n L)).toContinuousLinearEquiv
  set U : Set (Fin ((n + 1) ^ L) → ℂ) := e.symm ⁻¹' Metric.ball c r
  have hU : IsOpen U := Metric.isOpen_ball.preimage e.symm.continuous
  have hG : DifferentiableOn ℂ (F ∘ e.symm) U :=
    hF.comp e.symm.differentiable.differentiableOn (fun _ hx => hx)
  have hGan : AnalyticOnNhd ℂ (F ∘ e.symm) U := SCAn.MVHol.mvhol_analyticOnNhd hU hG
  intro x hx
  have he : e x ∈ U := by
    show e.symm (e x) ∈ Metric.ball c r
    simpa using hx
  have hcomp : AnalyticAt ℂ ((F ∘ e.symm) ∘ e) x :=
    (hGan (e x) he).comp (e.toContinuousLinearMap.analyticAt x)
  have hfun : ((F ∘ e.symm) ∘ e) = F := by
    funext y
    simp
  rwa [hfun] at hcomp

private lemma norm_sub_le_of_iteratedFDeriv_le {n L : ℕ} {F : (ShellIx n L → ℂ) → ℂ}
    {c : ShellIx n L → ℂ} {r M : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball c r))
    (hM : ∀ x ∈ Metric.ball c r, ‖iteratedFDeriv ℂ 1 F x‖ ≤ M)
    {x y : ShellIx n L → ℂ} (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r) :
    ‖F x - F y‖ ≤ M * ‖x - y‖ := by
  have hconv : Convex ℝ (Metric.ball c r) := convex_ball c r
  have hdiff : ∀ z ∈ Metric.ball c r, DifferentiableAt ℝ F z := fun z hz =>
    (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).restrictScalars ℝ
  have hbd : ∀ z ∈ Metric.ball c r, ‖fderiv ℝ F z‖ ≤ M := by
    intro z hz
    have hdz : DifferentiableAt ℂ F z := hF.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hrest : fderiv ℝ F z = (fderiv ℂ F z).restrictScalars ℝ :=
      (hdz.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hrest, ContinuousLinearMap.norm_restrictScalars, ← norm_iteratedFDeriv_one F]
    exact hM z hz
  exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hy hx

private lemma norm_mixed_sub_le_of_iteratedFDeriv_le {n L : ℕ} {F : (ShellIx n L → ℂ) → ℂ}
    {c : ShellIx n L → ℂ} {r M : ℝ} (hM0 : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (Metric.ball c r))
    (hM1 : ∀ x ∈ Metric.ball c r, ‖iteratedFDeriv ℂ 1 F x‖ ≤ M)
    (hM2 : ∀ x ∈ Metric.ball c r, ‖iteratedFDeriv ℂ 2 F x‖ ≤ M)
    {x1 x0 y1 y0 : ShellIx n L → ℂ}
    (hx1 : x1 ∈ Metric.ball c r) (hx0 : x0 ∈ Metric.ball c r)
    (hy1 : y1 ∈ Metric.ball c r) (hy0 : y0 ∈ Metric.ball c r) :
    ‖(F x1 - F y1) - (F x0 - F y0)‖ ≤
      M * ‖(x1 - y1) - (x0 - y0)‖ + M * (‖x1 - x0‖ + ‖y1 - y0‖) * ‖x0 - y0‖ := by
  have hAn : AnalyticOnNhd ℂ F (Metric.ball c r) := analyticOnNhd_of_diffOn_shell hF
  have hDf_diff : ∀ z ∈ Metric.ball c r, DifferentiableAt ℝ (fderiv ℂ F) z := fun z hz =>
    ((hAn.fderiv z hz).differentiableAt).restrictScalars ℝ
  have hDf_bd : ∀ z ∈ Metric.ball c r, ‖fderiv ℝ (fderiv ℂ F) z‖ ≤ M := by
    intro z hz
    have hdz : DifferentiableAt ℂ (fderiv ℂ F) z := (hAn.fderiv z hz).differentiableAt
    have hrest : fderiv ℝ (fderiv ℂ F) z = (fderiv ℂ (fderiv ℂ F) z).restrictScalars ℝ :=
      (hdz.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hrest, ContinuousLinearMap.norm_restrictScalars, ← norm_iteratedFDeriv_one (fderiv ℂ F),
      norm_iteratedFDeriv_fderiv]
    exact hM2 z hz
  let p1 : ℝ → (ShellIx n L → ℂ) := fun t => y1 + t • (x1 - y1)
  let p0 : ℝ → (ShellIx n L → ℂ) := fun t => y0 + t • (x0 - y0)
  let g : ℝ → ℂ := fun t => F (p1 t) - F (p0 t)
  let g' : ℝ → ℂ := fun t => fderiv ℂ F (p1 t) (x1 - y1) - fderiv ℂ F (p0 t) (x0 - y0)
  have hp_mem : ∀ {a b : ShellIx n L → ℂ}, a ∈ Metric.ball c r → b ∈ Metric.ball c r →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (b - a) ∈ Metric.ball c r := by
    intro a b ha hb t ht
    have hEq : a + t • (b - a) = (1 - t) • a + t • b := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hEq]
    exact convex_ball c r ha hb (by linarith [ht.2]) ht.1 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t ht
    have hp1t : p1 t ∈ Metric.ball c r := hp_mem hy1 hx1 t ht
    have hp0t : p0 t ∈ Metric.ball c r := hp_mem hy0 hx0 t ht
    have h1_line : HasDerivAt p1 (x1 - y1) t := by
      have h := ((hasDerivAt_id t).smul_const (x1 - y1)).const_add y1
      simpa [p1, one_smul] using h
    have h0_line : HasDerivAt p0 (x0 - y0) t := by
      have h := ((hasDerivAt_id t).smul_const (x0 - y0)).const_add y0
      simpa [p0, one_smul] using h
    have hF1 : HasFDerivAt F ((fderiv ℂ F (p1 t)).restrictScalars ℝ) (p1 t) :=
      (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hp1t)).hasFDerivAt.restrictScalars ℝ
    have hF0 : HasFDerivAt F ((fderiv ℂ F (p0 t)).restrictScalars ℝ) (p0 t) :=
      (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hp0t)).hasFDerivAt.restrictScalars ℝ
    exact ((hF1.comp_hasDerivAt t h1_line).sub (hF0.comp_hasDerivAt t h0_line)).hasDerivWithinAt
  set B : ℝ := M * ‖(x1 - y1) - (x0 - y0)‖ + M * (‖x1 - x0‖ + ‖y1 - y0‖) * ‖x0 - y0‖
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ B := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hp1t : p1 t ∈ Metric.ball c r := hp_mem hy1 hx1 t htIcc
    have hp0t : p0 t ∈ Metric.ball c r := hp_mem hy0 hx0 t htIcc
    have hdecomp : g' t =
        fderiv ℂ F (p1 t) ((x1 - y1) - (x0 - y0)) +
          (fderiv ℂ F (p1 t) - fderiv ℂ F (p0 t)) (x0 - y0) := by
      simp only [g', map_sub, FunLike.coe_sub, Pi.sub_apply]
      ring
    rw [hdecomp]
    have ht1 : ‖fderiv ℂ F (p1 t) ((x1 - y1) - (x0 - y0))‖ ≤ M * ‖(x1 - y1) - (x0 - y0)‖ := by
      calc ‖fderiv ℂ F (p1 t) ((x1 - y1) - (x0 - y0))‖
          ≤ ‖fderiv ℂ F (p1 t)‖ * ‖(x1 - y1) - (x0 - y0)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖(x1 - y1) - (x0 - y0)‖ := by
            gcongr
            rw [← norm_iteratedFDeriv_one F]
            exact hM1 (p1 t) hp1t
    have hpdiff : ‖p1 t - p0 t‖ ≤ ‖x1 - x0‖ + ‖y1 - y0‖ := by
      have hEq : p1 t - p0 t = (1 - t) • (y1 - y0) + t • (x1 - x0) := by
        simp only [p1, p0, smul_sub, sub_smul, one_smul]
        abel
      rw [hEq]
      calc ‖(1 - t) • (y1 - y0) + t • (x1 - x0)‖
          ≤ ‖(1 - t) • (y1 - y0)‖ + ‖t • (x1 - x0)‖ := norm_add_le _ _
        _ = (1 - t) * ‖y1 - y0‖ + t * ‖x1 - x0‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1]
        _ ≤ 1 * ‖y1 - y0‖ + 1 * ‖x1 - x0‖ := by
            nlinarith [ht.1, ht.2, norm_nonneg (y1 - y0), norm_nonneg (x1 - x0)]
        _ = ‖x1 - x0‖ + ‖y1 - y0‖ := by ring
    have hLip : ‖fderiv ℂ F (p1 t) - fderiv ℂ F (p0 t)‖ ≤ M * ‖p1 t - p0 t‖ :=
      (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le hDf_diff hDf_bd hp0t hp1t
    have ht2 : ‖(fderiv ℂ F (p1 t) - fderiv ℂ F (p0 t)) (x0 - y0)‖ ≤
        M * (‖x1 - x0‖ + ‖y1 - y0‖) * ‖x0 - y0‖ := by
      calc ‖(fderiv ℂ F (p1 t) - fderiv ℂ F (p0 t)) (x0 - y0)‖
          ≤ ‖fderiv ℂ F (p1 t) - fderiv ℂ F (p0 t)‖ * ‖x0 - y0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖p1 t - p0 t‖) * ‖x0 - y0‖ := by gcongr
        _ ≤ (M * (‖x1 - x0‖ + ‖y1 - y0‖)) * ‖x0 - y0‖ := by gcongr
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hg10 : g 1 - g 0 = (F x1 - F y1) - (F x0 - F y0) := by
    simp only [g, p1, p0, one_smul, zero_smul, add_zero, add_sub_cancel]
    ring
  rwa [hg10] at hmv

/-! ## Section 3: Algebraic product telescoping bounds -/

private lemma prod_sub_prod_range {m : ℕ} (a b : ℕ → ℂ) :
    (∏ i ∈ range m, a i) - (∏ i ∈ range m, b i) =
      ∑ j ∈ range m, (∏ i ∈ range j, a i) * (a j - b j) * (∏ i ∈ Ico (j + 1) m, b i) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      have hsplit : (∏ i ∈ range m, a i) * a m - (∏ i ∈ range m, b i) * b m =
          ((∏ i ∈ range m, a i) - (∏ i ∈ range m, b i)) * b m +
            (∏ i ∈ range m, a i) * (a m - b m) := by ring
      rw [hsplit, ih, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j + 1 ≤ m := by rw [Finset.mem_range] at hj; omega
        rw [mul_assoc, Finset.prod_Ico_succ_top hjm]
      · simp

private lemma norm_prod_sub_prod_le {m : ℕ} (a b : ℕ → ℂ) (B D : ℕ → ℝ)
    (hB : ∀ i < m, 0 ≤ B i)
    (ha : ∀ i < m, ‖a i‖ ≤ B i) (hb : ∀ i < m, ‖b i‖ ≤ B i)
    (hD : ∀ i < m, ‖a i - b i‖ ≤ D i) :
    ‖(∏ i ∈ range m, a i) - (∏ i ∈ range m, b i)‖ ≤
      ∑ j ∈ range m, (∏ i ∈ (range m).erase j, B i) * D j := by
  rw [prod_sub_prod_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjm : j < m := Finset.mem_range.mp hj
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : ∏ i ∈ range j, ‖a i‖ ≤ ∏ i ∈ range j, B i :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi =>
      ha i (lt_trans (Finset.mem_range.mp hi) hjm))
  have h2 : ∏ i ∈ Ico (j + 1) m, ‖b i‖ ≤ ∏ i ∈ Ico (j + 1) m, B i :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi =>
      hb i (Finset.mem_Ico.mp hi).2)
  have hset : range j ∪ Ico (j + 1) m = (range m).erase j := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_erase]
    omega
  have hdisj : Disjoint (range j) (Ico (j + 1) m) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ico] at hi2
    omega
  have hprodB : (∏ i ∈ range j, B i) * (∏ i ∈ Ico (j + 1) m, B i) =
      ∏ i ∈ (range m).erase j, B i := by
    rw [← Finset.prod_union hdisj, hset]
  have hD0 : 0 ≤ D j := (norm_nonneg _).trans (hD j hjm)
  calc (∏ i ∈ range j, ‖a i‖) * ‖a j - b j‖ * (∏ i ∈ Ico (j + 1) m, ‖b i‖)
      ≤ (∏ i ∈ range j, B i) * D j * (∏ i ∈ Ico (j + 1) m, B i) :=
        mul_le_mul (mul_le_mul h1 (hD j hjm) (norm_nonneg _)
          (Finset.prod_nonneg fun i hi => hB i (lt_trans (Finset.mem_range.mp hi) hjm)))
          h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun i hi => hB i (lt_trans (Finset.mem_range.mp hi) hjm)) hD0)
    _ = ((∏ i ∈ range j, B i) * (∏ i ∈ Ico (j + 1) m, B i)) * D j := by ring
    _ = (∏ i ∈ (range m).erase j, B i) * D j := by rw [hprodB]

private lemma norm_mixed_prod_le {m : ℕ} (a1 a0 b1 b0 : ℕ → ℂ) (B D Q DQ : ℕ → ℝ)
    (hB : ∀ i < m, 0 ≤ B i)
    (ha1 : ∀ i < m, ‖a1 i‖ ≤ B i) (ha0 : ∀ i < m, ‖a0 i‖ ≤ B i)
    (hb1 : ∀ i < m, ‖b1 i‖ ≤ B i) (hb0 : ∀ i < m, ‖b0 i‖ ≤ B i)
    (hD1 : ∀ i < m, ‖a1 i - b1 i‖ ≤ D i) (hD0 : ∀ i < m, ‖a0 i - b0 i‖ ≤ D i)
    (hQa : ∀ i < m, ‖a1 i - a0 i‖ ≤ Q i) (hQb : ∀ i < m, ‖b1 i - b0 i‖ ≤ Q i)
    (hDQ : ∀ i < m, ‖(a1 i - b1 i) - (a0 i - b0 i)‖ ≤ DQ i) :
    ‖((∏ i ∈ range m, a1 i) - (∏ i ∈ range m, b1 i)) -
        ((∏ i ∈ range m, a0 i) - (∏ i ∈ range m, b0 i))‖ ≤
      (∑ j ∈ range m, (∏ i ∈ (range m).erase j, B i) * DQ j) +
      ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
        (∏ i ∈ ((range m).erase j).erase l, B i) * D j * Q l := by
  rw [prod_sub_prod_range a1 b1, prod_sub_prod_range a0 b0, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjm : j < m := Finset.mem_range.mp hj
  let u1 : ℕ → ℂ := fun i => if i < j then a1 i else if i = j then a1 j - b1 j else b1 i
  let u0 : ℕ → ℂ := fun i => if i < j then a0 i else if i = j then a0 j - b0 j else b0 i
  have hu_prod : ∀ (a b : ℕ → ℂ),
      (∏ i ∈ range j, a i) * (a j - b j) * (∏ i ∈ Ico (j + 1) m, b i) =
        ∏ i ∈ range m, (if i < j then a i else if i = j then a j - b j else b i) := by
    intro a b
    have hsplit : range m = insert j (range j ∪ Ico (j + 1) m) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
      omega
    have hnot : j ∉ range j ∪ Ico (j + 1) m := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (range j) (Ico (j + 1) m) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.prod_insert hnot, Finset.prod_union hdisj]
    have hp1 : ∏ i ∈ range j, (if i < j then a i else if i = j then a j - b j else b i) =
        ∏ i ∈ range j, a i := Finset.prod_congr rfl fun i hi => by
          rw [if_pos (Finset.mem_range.mp hi)]
    have hp2 : ∏ i ∈ Ico (j + 1) m, (if i < j then a i else if i = j then a j - b j else b i) =
        ∏ i ∈ Ico (j + 1) m, b i := Finset.prod_congr rfl fun i hi => by
          have := (Finset.mem_Ico.mp hi).1
          rw [if_neg (by omega), if_neg (by omega)]
    rw [hp1, hp2, if_neg (lt_irrefl j), if_pos rfl]
    ring
  change ‖(∏ i ∈ range j, a1 i) * (a1 j - b1 j) * (∏ i ∈ Ico (j + 1) m, b1 i) -
      (∏ i ∈ range j, a0 i) * (a0 j - b0 j) * (∏ i ∈ Ico (j + 1) m, b0 i)‖ ≤ _
  rw [hu_prod a1 b1, hu_prod a0 b0]
  let B' : ℕ → ℝ := fun i => if i = j then D j else B i
  let Q' : ℕ → ℝ := fun i => if i = j then DQ j else Q i
  have hB' : ∀ i < m, 0 ≤ B' i := fun i hi => by
    simp only [B']; split_ifs
    · exact (norm_nonneg _).trans (hD1 j hjm)
    · exact hB i hi
  have hu1 : ∀ i < m, ‖u1 i‖ ≤ B' i := fun i hi => by
    simp only [u1, B']
    by_cases h1 : i < j
    · rw [if_pos h1, if_neg (ne_of_lt h1)]; exact ha1 i hi
    · by_cases h2 : i = j
      · subst h2; rw [if_neg (lt_irrefl _), if_pos rfl, if_pos rfl]; exact hD1 i hi
      · rw [if_neg h1, if_neg h2, if_neg h2]; exact hb1 i hi
  have hu0 : ∀ i < m, ‖u0 i‖ ≤ B' i := fun i hi => by
    simp only [u0, B']
    by_cases h1 : i < j
    · rw [if_pos h1, if_neg (ne_of_lt h1)]; exact ha0 i hi
    · by_cases h2 : i = j
      · subst h2; rw [if_neg (lt_irrefl _), if_pos rfl, if_pos rfl]; exact hD0 i hi
      · rw [if_neg h1, if_neg h2, if_neg h2]; exact hb0 i hi
  have hQ' : ∀ i < m, ‖u1 i - u0 i‖ ≤ Q' i := fun i hi => by
    simp only [u1, u0, Q']
    by_cases h1 : i < j
    · simp only [h1, ne_of_lt h1, ↓reduceIte]; exact hQa i hi
    · by_cases h2 : i = j
      · subst h2; simp only [lt_irrefl, ↓reduceIte]; exact hDQ i hi
      · simp only [h1, h2, ↓reduceIte]; exact hQb i hi
  have hstep := norm_prod_sub_prod_le u1 u0 B' Q' hB' hu1 hu0 hQ'
  refine hstep.trans (le_of_eq ?_)
  rw [← Finset.add_sum_erase _ _ hj]
  congr 1
  · simp only [Q', if_pos rfl]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [B', if_neg (Finset.ne_of_mem_erase hi)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    have hj_in : j ∈ (range m).erase l := Finset.mem_erase.mpr ⟨hlj.symm, hj⟩
    rw [← Finset.mul_prod_erase _ _ hj_in]
    simp only [B', Q', if_pos rfl, if_neg hlj]
    have heq : ((range m).erase l).erase j = ((range m).erase j).erase l :=
      Finset.erase_right_comm
    rw [heq]
    have hprod : ∏ i ∈ ((range m).erase j).erase l, (if i = j then D j else B i) =
        ∏ i ∈ ((range m).erase j).erase l, B i :=
      Finset.prod_congr rfl fun i hi => by
        rw [if_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))]
    rw [hprod]
    ring

/-! ## Section 4: Tree, `promAt`, `shortAt`, `layoutT0`, `isRegOf`, `z3`, and `lastC` helpers -/

private lemma prom_promAt {n : ℕ} : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
  | .leaf, _ => Prom.refl .leaf
  | .node c, st => by
      unfold promAt
      split_ifs with h
      · obtain ⟨i, hleaf, _⟩ := h
        have hci : c i = .leaf := by
          cases hc : c i with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hleaf
        exact Prom.cut c i hci
      · exact Prom.node c _ (fun i => prom_promAt (c i) (fun δ => st (i :: δ)))

private lemma short_shortAt {n : ℕ} (b : ℕ) :
    ∀ (k : ℕ) (T : PTree n) (stopped : Pos n → Bool),
      (∀ p s, stopped p = true → T.sub p = some s → k ≤ p.length ∧ b + 1 ≤ s.mn) →
      Short b k T (shortAt b T stopped)
  | k, .leaf, _, _ => Short.refl k .leaf
  | k, .node c, stopped, h => by
      unfold shortAt
      split_ifs with hst
      · have h0 := h [] (.node c) hst (sub_nil _)
        have hk : k = 0 := by simp at h0; omega
        subst hk
        exact Short.stop (.node c) h0.2
      · cases k with
        | zero =>
            refine Short.node0 c _ (fun i => short_shortAt b 0 (c i) (fun δ => stopped (i :: δ)) ?_)
            intro p s hp hsub
            have := h (i :: p) s hp (by simpa [sub_cons] using hsub)
            exact ⟨Nat.zero_le _, this.2⟩
        | succ k' =>
            refine Short.nodeS k' c _
              (fun i => short_shortAt b k' (c i) (fun δ => stopped (i :: δ)) ?_)
            intro p s hp hsub
            have := h (i :: p) s hp (by simpa [sub_cons] using hsub)
            exact ⟨by simp at this; omega, this.2⟩

private lemma shortAt_false {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n), shortAt b T (fun _ => false) = T
  | .leaf => rfl
  | .node c => by
      simp only [shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext i; exact shortAt_false b (c i)

private lemma shortAt_sub {n : ℕ} (b : ℕ) :
    ∀ (p : Pos n) (T : PTree n) (stopped : Pos n → Bool) (s : PTree n),
      T.sub p = some s →
      (∀ k < p.length, stopped (p.take k) = false) →
      (shortAt b T stopped).sub p = some (shortAt b s (fun δ => stopped (p ++ δ)))
  | [], T, stopped, s, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub; simp only [sub_nil, List.nil_append]
  | _ :: _, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: p, .node c, stopped, s, hsub, hns => by
      have h0 : stopped [] = false := hns 0 (by simp)
      rw [sub_cons] at hsub
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte, sub_cons]
      have hns' : ∀ k < p.length, stopped (i :: p.take k) = false := fun k hk => by
        simpa [List.take_succ_cons] using hns (k + 1) (by simp; omega)
      simpa [List.cons_append] using shortAt_sub b p (c i) (fun δ => stopped (i :: δ)) s hsub hns'

private lemma promAt_sub {n : ℕ} :
    ∀ (p : Pos n) (T : PTree n) (st : Pos n → Bool) (s : PTree n),
      T.sub p = some s →
      (∀ k < p.length, ∀ s', T.sub (p.take k) = some s' → 2 ≤ s'.mn) →
      (promAt T st).sub p = some (promAt s (fun δ => st (p ++ δ)))
  | [], T, st, s, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub; simp only [sub_nil, List.nil_append]
  | _ :: _, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: p, .node c, st, s, hsub, hmn => by
      have h2 : 2 ≤ (PTree.node c).mn := hmn 0 (by simp) (.node c) (sub_nil _)
      have hno : ¬ ∃ j, isLeaf (c j) = true ∧ st [j] = true := by
        rintro ⟨j, hleaf, _⟩
        have hcj : c j = .leaf := by
          cases hc : c j with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hleaf
        have := mn_node_le c j
        rw [hcj, mn_leaf] at this; omega
      rw [sub_cons] at hsub
      simp only [promAt, hno, ↓reduceIte, sub_cons]
      have hmn' : ∀ k < p.length, ∀ s', (c i).sub (p.take k) = some s' → 2 ≤ s'.mn :=
        fun k hk s' hs' =>
          hmn (k + 1) (by simp; omega) s' (by simpa [List.take_succ_cons, sub_cons] using hs')
      simpa [List.cons_append] using promAt_sub p (c i) (fun δ => st (i :: δ)) s hsub hmn'

private lemma mem_nodes_iff_sub {n : ℕ} :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ nodes T ↔ ∃ c, T.sub γ = some (.node c)
  | .leaf, γ => by cases γ <;> simp [nodes, PTree.sub]
  | .node c, [] => by simp [nodes]
  | .node c, i :: δ => by
      simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, sub_cons]
      constructor
      · rintro ⟨j, δ', hδ', rfl, rfl⟩
        exact (mem_nodes_iff_sub (c j) δ').mp hδ'
      · intro h
        exact ⟨i, δ, (mem_nodes_iff_sub (c i) δ).mpr h, rfl, rfl⟩

private lemma mem_leaves_iff_sub {n : ℕ} :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ leaves T ↔ T.sub γ = some .leaf
  | .leaf, γ => by cases γ <;> simp [leaves, PTree.sub]
  | .node c, [] => by simp [leaves]
  | .node c, i :: δ => by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        List.cons.injEq, sub_cons]
      constructor
      · rintro ⟨j, δ', hδ', rfl, rfl⟩
        exact (mem_leaves_iff_sub (c j) δ').mp hδ'
      · intro h
        exact ⟨i, δ, (mem_leaves_iff_sub (c i) δ).mpr h, rfl, rfl⟩

private lemma length_lt_mx_of_mem_nodes {n : ℕ} {T : PTree n} {γ : Pos n} (h : γ ∈ nodes T) :
    γ.length < T.mx := by
  obtain ⟨c, hc⟩ := (mem_nodes_iff_sub T γ).mp h
  have h1 := length_add_mx_sub_le γ hc
  have h2 : 1 ≤ (PTree.node c).mx := by
    have := mn_le_mx (PTree.node c); have := one_le_mn_node c; omega
  omega

private lemma length_le_mx_of_mem_leaves {n : ℕ} {T : PTree n} {γ : Pos n} (h : γ ∈ leaves T) :
    γ.length ≤ T.mx := by
  have hc := (mem_leaves_iff_sub T γ).mp h
  have h1 := length_add_mx_sub_le γ hc
  omega

private lemma nodes_promAt_subset {n : ℕ} :
    ∀ (T : PTree n) (st : Pos n → Bool), nodes (promAt T st) ⊆ nodes T
  | .leaf, _ => by simp [promAt, nodes]
  | .node c, st => by
      unfold promAt
      split_ifs
      · simp [nodes]
      · intro γ hγ
        cases γ with
        | nil => simp [nodes]
        | cons i δ =>
            rw [mem_nodes_iff_sub, sub_cons] at hγ ⊢
            exact (mem_nodes_iff_sub (c i) δ).mp
              (nodes_promAt_subset (c i) (fun d => st (i :: d)) ((mem_nodes_iff_sub _ δ).mpr hγ))

private lemma nodes_cap_subset {n : ℕ} :
    ∀ (D : ℕ) (T : PTree n), nodes (cap D T) ⊆ nodes T
  | 0, _ => by simp [nodes]
  | _ + 1, .leaf => by simp [nodes]
  | D + 1, .node c => by
      intro γ hγ
      cases γ with
      | nil => simp [nodes]
      | cons i δ =>
          rw [mem_nodes_iff_sub, cap_node, sub_cons] at hγ
          rw [mem_nodes_iff_sub, sub_cons]
          exact (mem_nodes_iff_sub (c i) δ).mp
            (nodes_cap_subset D (c i) ((mem_nodes_iff_sub _ δ).mpr hγ))

private lemma nodes_shortAt_subset {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n) (stopped : Pos n → Bool), nodes (shortAt b T stopped) ⊆ nodes T
  | .leaf, _ => by simp [shortAt, nodes]
  | .node c, stopped => by
      unfold shortAt
      split_ifs
      · exact nodes_cap_subset (b + 1) (.node c)
      · intro γ hγ
        cases γ with
        | nil => simp [nodes]
        | cons i δ =>
            rw [mem_nodes_iff_sub, sub_cons] at hγ ⊢
            exact (mem_nodes_iff_sub (c i) δ).mp
              (nodes_shortAt_subset b (c i) (fun d => stopped (i :: d))
                ((mem_nodes_iff_sub _ δ).mpr hγ))

private lemma tfeas_promAt {n : ℕ} {T0 : PTree n} {σu : Bool} {σs : Pos n → Bool}
    (h : TFeas T0 σu σs) (st : Pos n → Bool) : TFeas (promAt T0 st) σu σs :=
  ⟨h.1, fun γ hγ => h.2 γ (nodes_promAt_subset T0 st hγ)⟩

private lemma promAt_congr_on_leaves {n : ℕ} :
    ∀ (T : PTree n) (st₁ st₂ : Pos n → Bool),
      (∀ p ∈ leaves T, st₁ p = st₂ p) → promAt T st₁ = promAt T st₂
  | .leaf, _, _, _ => rfl
  | .node c, st₁, st₂, h => by
      unfold promAt
      have hcond : (∃ i, isLeaf (c i) = true ∧ st₁ [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ st₂ [i] = true) := by
        refine exists_congr fun i => and_congr_right fun hleaf => ?_
        have hci : c i = .leaf := by
          cases hc : c i with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hleaf
        have hmem : [i] ∈ leaves (.node c) := by
          rw [mem_leaves_iff_sub, sub_cons, hci, sub_nil]
        rw [h [i] hmem]
      by_cases hc1 : ∃ i, isLeaf (c i) = true ∧ st₁ [i] = true
      · rw [if_pos hc1, if_pos (hcond.mp hc1)]
      · rw [if_neg hc1, if_neg (mt hcond.mpr hc1)]
        congr 1; funext i
        refine promAt_congr_on_leaves (c i) _ _ fun δ hδ => ?_
        apply h (i :: δ)
        rw [mem_leaves_iff_sub, sub_cons]
        exact (mem_leaves_iff_sub (c i) δ).mp hδ

private lemma promAt_update_eq_of_not_mem_leaves {n : ℕ} (T : PTree n) (st : Pos n → Bool)
    {q : Pos n} (hq : q ∉ leaves T) :
    promAt T (Function.update st q true) = promAt T (Function.update st q false) :=
  promAt_congr_on_leaves T _ _ fun p hp => by
    have hne : p ≠ q := fun h => hq (h ▸ hp)
    simp [Function.update, hne]

private lemma mem_pathsLen {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen k ↔ p.length = k
  | 0, p => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map]
      constructor
      · rintro ⟨i, q, hq, rfl⟩
        rw [List.length_cons, (mem_pathsLen k q).mp hq]
      · intro hp
        cases p with
        | nil => simp at hp
        | cons i q => exact ⟨i, q, (mem_pathsLen k q).mpr (by simpa using hp), rfl⟩

private lemma layoutAux_eq_unfold {n L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ f : ℕ, t.mx ≤ f →
      SC.Phi.Layout2.layoutAux L b f t =
        if L + b + 2 ≤ t.mn then
          ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun p =>
            match t.sub p with
            | some s => (SC.Phi.Layout2.layoutT0 L b s).map fun q => (p ++ q.1, q.2)
            | none => []
        else [([], PieceKind.last)] := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htm f htf
    by_cases hreg : L + b + 2 ≤ t.mn
    · rw [if_pos hreg]
      have hmx : 1 ≤ t.mx := by have := mn_le_mx t; omega
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      unfold SC.Phi.Layout2.layoutAux
      rw [if_pos ⟨hL, hreg⟩]
      congr 1
      refine List.flatMap_congr fun p hp => ?_
      have hplen : p.length = L := (mem_pathsLen L p).mp hp
      cases hs : t.sub p with
      | none => rfl
      | some s =>
          have hsmx : L + s.mx ≤ t.mx := by have := length_add_mx_sub_le p hs; omega
          have h1 := ih s.mx (by omega) s le_rfl f' (by omega)
          have h2 := ih s.mx (by omega) s le_rfl s.mx le_rfl
          have hEq : SC.Phi.Layout2.layoutAux L b f' s = SC.Phi.Layout2.layoutT0 L b s := by
            unfold SC.Phi.Layout2.layoutT0; rw [h1, ← h2]
          dsimp only
          rw [hEq]
    · rw [if_neg hreg]
      cases f with
      | zero => simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, if_neg hreg]
      | succ f' => unfold SC.Phi.Layout2.layoutAux; rw [if_neg (fun h => hreg h.2)]

private lemma layoutT0_unfold {n L b : ℕ} (hL : 1 ≤ L) (t : PTree n) :
    SC.Phi.Layout2.layoutT0 L b t =
      if L + b + 2 ≤ t.mn then
        ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun p =>
          match t.sub p with
          | some s => (SC.Phi.Layout2.layoutT0 L b s).map fun q => (p ++ q.1, q.2)
          | none => []
      else [([], PieceKind.last)] :=
  layoutAux_eq_unfold hL t.mx t le_rfl t.mx le_rfl

private lemma mem_regRootsT0_iff {n L b : ℕ} (T0 : PTree n) (v : Pos n) :
    v ∈ regRootsT0 L b T0 ↔ (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨p, k⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨(v, .regular), ⟨h, rfl⟩, rfl⟩

private lemma mem_layoutT0_props {n L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ {v : Pos n} {k : PieceKind},
      (v, k) ∈ SC.Phi.Layout2.layoutT0 L b t →
      L ∣ v.length ∧
      (∃ s, t.sub v = some s ∧ (k = PieceKind.regular ↔ L + b + 2 ≤ s.mn)) ∧
      (k = PieceKind.regular ∨ k = PieceKind.last) ∧
      (∀ j : ℕ, j * L < v.length →
        (v.take (j * L), PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b t) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htm v k hv
    rw [layoutT0_unfold hL] at hv
    split_ifs at hv with hreg
    · rcases List.mem_cons.mp hv with h0 | htail
      · simp only [Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        exact ⟨⟨0, by simp⟩, ⟨t, sub_nil t, by simp [hreg]⟩, Or.inl rfl, fun j hj => by simp at hj⟩
      · rw [List.mem_flatMap] at htail
        obtain ⟨p, hp, hmem⟩ := htail
        have hplen : p.length = L := (mem_pathsLen L p).mp hp
        cases hs : t.sub p with
        | none => rw [hs] at hmem; simp at hmem
        | some s =>
            rw [hs] at hmem
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨⟨q, k'⟩, hq, rfl, rfl⟩ := hmem
            have hsmx : L + s.mx ≤ t.mx := by have := length_add_mx_sub_le p hs; omega
            obtain ⟨⟨c, hc⟩, ⟨sv, hsv, hkreg⟩, hkind, hanc⟩ := ih s.mx (by omega) s le_rfl hq
            refine ⟨⟨c + 1, ?_⟩, ⟨sv, ?_, hkreg⟩, hkind, ?_⟩
            · rw [List.length_append, hplen, hc]; ring
            · rw [sub_append p q hs]; exact hsv
            · intro j hj
              cases j with
              | zero =>
                  rw [Nat.zero_mul, List.take_zero, layoutT0_unfold hL, if_pos hreg]
                  exact List.mem_cons_self
              | succ j' =>
                  have hj' : j' * L < q.length := by
                    simp only [List.length_append, hplen, Nat.succ_mul] at hj
                    omega
                  have htake : (p ++ q).take ((j' + 1) * L) = p ++ q.take (j' * L) := by
                    have heq : (j' + 1) * L = p.length + j' * L := by rw [hplen]; ring
                    rw [heq, List.take_append, List.take_of_length_le (by omega),
                      Nat.add_sub_cancel_left]
                  rw [htake, layoutT0_unfold hL, if_pos hreg]
                  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩)
                  rw [hs]
                  exact List.mem_map.mpr ⟨(q.take (j' * L), .regular), hanc j' hj', rfl⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨⟨0, by simp⟩, ⟨t, sub_nil t, by simp [hreg]⟩, Or.inr rfl, fun j hj => by simp at hj⟩

private lemma layoutT0_child_mem {n L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ {r s : Pos n},
      (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b t → s.length = L →
      ∃ k : PieceKind, (r ++ s, k) ∈ SC.Phi.Layout2.layoutT0 L b t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htm r s hr hsL
    rw [layoutT0_unfold hL] at hr
    split_ifs at hr with hreg
    · rcases List.mem_cons.mp hr with h0 | htail
      · simp only [Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, -⟩
        obtain ⟨sv, hsv, -⟩ := sub_of_le_mn (t := t) s (by omega)
        rw [List.nil_append]
        by_cases hsv_reg : L + b + 2 ≤ sv.mn
        · refine ⟨.regular, ?_⟩
          rw [layoutT0_unfold hL, if_pos hreg]
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, (mem_pathsLen L s).mpr hsL, ?_⟩)
          rw [hsv]
          refine List.mem_map.mpr ⟨([], .regular), ?_, by simp⟩
          rw [layoutT0_unfold hL, if_pos hsv_reg]; exact List.mem_cons_self
        · refine ⟨.last, ?_⟩
          rw [layoutT0_unfold hL, if_pos hreg]
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, (mem_pathsLen L s).mpr hsL, ?_⟩)
          rw [hsv]
          refine List.mem_map.mpr ⟨([], .last), ?_, by simp⟩
          rw [layoutT0_unfold hL, if_neg hsv_reg]; exact List.mem_singleton_self _
      · rw [List.mem_flatMap] at htail
        obtain ⟨p, hp, hmem⟩ := htail
        have hplen : p.length = L := (mem_pathsLen L p).mp hp
        cases hsub : t.sub p with
        | none => rw [hsub] at hmem; simp at hmem
        | some sp =>
            rw [hsub] at hmem
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨⟨q, k'⟩, hq, rfl, rfl⟩ := hmem
            have hsmx : L + sp.mx ≤ t.mx := by have := length_add_mx_sub_le p hsub; omega
            obtain ⟨k, hk⟩ := ih sp.mx (by omega) sp le_rfl hq hsL
            refine ⟨k, ?_⟩
            rw [layoutT0_unfold hL, if_pos hreg, List.append_assoc]
            refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩)
            rw [hsub]
            exact List.mem_map.mpr ⟨(q ++ s, k), hk, rfl⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hr
      cases hr.2

private lemma layoutT0_last_no_reg_below {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) {r y : Pos n}
    (hr : (r, PieceKind.last) ∈ SC.Phi.Layout2.layoutT0 L b T0)
    (hy : y ∈ regRootsT0 L b T0) : ¬ (r <+: y) := by
  intro hpref
  obtain ⟨⟨c, hc⟩, ⟨sr, hsr, hr_iff⟩, -, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hr
  have hnotreg : ¬ (L + b + 2 ≤ sr.mn) := by simpa using hr_iff
  obtain ⟨-, ⟨sy, hsy, hy_iff⟩, -, hanc⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 y).mp hy)
  have hy_reg : L + b + 2 ≤ sy.mn := hy_iff.mp rfl
  have hle : r.length ≤ y.length := hpref.length_le
  by_cases heq : r.length = y.length
  · have hry : r = y := by
      obtain ⟨t, rfl⟩ := hpref
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at heq; omega)
      simp [ht]
    subst hry
    rw [hsr] at hsy; cases hsy
    exact hnotreg hy_reg
  · have hlt : c * L < y.length := by rw [mul_comm c L, ← hc]; omega
    have htake : y.take (c * L) = r := by
      obtain ⟨t, rfl⟩ := hpref
      have : c * L = r.length := by rw [hc]; ring
      rw [this, List.take_left]
    have hreg_r := hanc c hlt
    rw [htake] at hreg_r
    obtain ⟨-, ⟨sr', hsr', hiff'⟩, -, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hreg_r
    rw [hsr] at hsr'; cases hsr'
    exact hnotreg (hiff'.mp rfl)

private lemma layoutT0_last_mx_le {n L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} (hbal : Balanced 4 T0)
    {r : Pos n} (hr : (r, PieceKind.last) ∈ SC.Phi.Layout2.layoutT0 L b T0) {s : PTree n}
    (hs : T0.sub r = some s) : s.mx ≤ Blast L b := by
  obtain ⟨-, ⟨s', hs', hiff⟩, -, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hr
  rw [hs] at hs'; cases hs'
  have hnotreg : ¬ PTree.IsRegular L b s := by
    unfold PTree.IsRegular; simpa using hiff
  exact last_piece_le (hbal.sub r hs) hnotreg

private lemma isRegOf_false_iff {n L b : ℕ} (T0 : PTree n) (r : Pos n) :
    isRegOf L b T0 (fun _ => false) r = true ↔ r ∈ regRootsT0 L b T0 := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  simp [mem_regRootsT0_iff]

private lemma isRegOf_stopped_iff {n L b : ℕ} (T0 : PTree n) (W θ : Pos n → ℝ) (r : Pos n) :
    isRegOf L b T0 (stoppedFn L b T0 W θ) r = true ↔
      r ∈ regRootsT0 L b T0 ∧ ∀ y ∈ stopSet L b T0 W θ, ¬ (y <+: r) := by
  classical
  set S := stopSet L b T0 W θ
  set stopped := stoppedFn L b T0 W θ
  have hst : ∀ u, stopped u = true ↔ u ∈ S := fun u => by simp [stopped, stoppedFn, S]
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨q, k⟩, ⟨hq_mem, hno_anc⟩, hmap⟩
    by_cases hsq : stopped q = true
    · rw [if_pos hsq] at hmap; cases hmap
    · rw [if_neg hsq] at hmap
      cases hmap
      refine ⟨(mem_regRootsT0_iff T0 r).mpr hq_mem, fun y hy hpref => ?_⟩
      by_cases hyr : y = r
      · subst hyr; exact hsq ((hst y).mpr hy)
      · have hy_lay : (y, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 :=
          (mem_regRootsT0_iff T0 y).mp (Finset.mem_filter.mp hy).1
        exact hno_anc (y, .regular) hy_lay ⟨⟨(hst y).mpr hy, hpref⟩, hyr⟩
  · rintro ⟨hr_reg, hnoS⟩
    refine ⟨(r, .regular), ⟨(mem_regRootsT0_iff T0 r).mp hr_reg, ?_⟩, ?_⟩
    · intro u _ ⟨⟨hsu, hpref⟩, _⟩
      exact hnoS u.1 ((hst u.1).mp hsu) hpref
    · have hnr : stopped r = false := Bool.eq_false_iff.mpr fun h =>
        hnoS r ((hst r).mp h) List.prefix_rfl
      rw [if_neg (by rw [hnr]; decide)]

private lemma isRegOf_stopped_iff_reached {n L b : ℕ} (T0 : PTree n) (W θ : Pos n → ℝ) (r : Pos n) :
    isRegOf L b T0 (stoppedFn L b T0 W θ) r = true ↔
      r ∈ regRootsT0 L b T0 ∧ isReached L b T0 W θ r ∧ W r < θ r := by
  classical
  rw [isRegOf_stopped_iff]
  constructor
  · rintro ⟨hr, hnoS⟩
    have hall : ∀ u ∈ regRootsT0 L b T0, u <+: r → W u < θ u := by
      by_contra hcon
      push Not at hcon
      set A := (regRootsT0 L b T0).filter (fun u => u <+: r ∧ θ u ≤ W u)
      have hAne : A.Nonempty := by
        obtain ⟨u, hu, hpref, hle⟩ := hcon
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hpref, hle⟩⟩
      obtain ⟨y, hyA, hymin⟩ := Finset.exists_min_image A List.length hAne
      obtain ⟨hy_reg, hy_pref, hy_le⟩ := Finset.mem_filter.mp hyA
      have hy_reach : isReached L b T0 W θ y := by
        refine ⟨hy_reg, fun u hu hup hne => ?_⟩
        by_contra hge
        push Not at hge
        have huA : u ∈ A := Finset.mem_filter.mpr ⟨hu, hup.trans hy_pref, hge⟩
        have hlen := hymin u huA
        have hlt : u.length < y.length := by
          obtain ⟨t, ht⟩ := hup
          have htne : t ≠ [] := by intro h0; simp [h0] at ht; exact hne ht
          have := List.length_pos_iff.mpr htne
          rw [← ht, List.length_append]; omega
        omega
      have hyS : y ∈ stopSet L b T0 W θ := Finset.mem_filter.mpr ⟨hy_reg, hy_reach, hy_le⟩
      exact hnoS y hyS hy_pref
    exact ⟨hr, ⟨hr, fun u hu hup _ => hall u hu hup⟩, hall r hr List.prefix_rfl⟩
  · rintro ⟨hr, hreach, hlt⟩
    refine ⟨hr, fun y hy hpref => ?_⟩
    obtain ⟨hy_reg, -, hy_le⟩ := Finset.mem_filter.mp hy
    by_cases hyr : y = r
    · subst hyr; linarith
    · linarith [hreach.2 y hy_reg hpref hyr]

private lemma isReached_shell_child {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (W θ : Pos n → ℝ)
    {r s : Pos n} (hr : isRegOf L b T0 (stoppedFn L b T0 W θ) r = true) (hs : s.length = L)
    (hu : r ++ s ∈ regRootsT0 L b T0) :
    isReached L b T0 W θ (r ++ s) := by
  obtain ⟨hr_reg, hreach, hlt⟩ := (isRegOf_stopped_iff_reached T0 W θ r).mp hr
  obtain ⟨⟨cr, hcr⟩, -, -, -⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 r).mp hr_reg)
  refine ⟨hu, fun v hv hpref hne => ?_⟩
  obtain ⟨⟨cv, hcv⟩, -, -, -⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 v).mp hv)
  have hlt_len : v.length < (r ++ s).length := by
    obtain ⟨t, ht⟩ := hpref
    have htne : t ≠ [] := fun h0 => hne (by simpa [h0] using ht)
    have := List.length_pos_iff.mpr htne
    rw [← ht, List.length_append]; omega
  have hle_r : v.length ≤ r.length := by
    rw [List.length_append, hs, hcr, hcv] at hlt_len
    have : cv ≤ cr := by
      have : L * cv < L * (cr + 1) := by linarith
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    rw [hcv, hcr]
    exact Nat.mul_le_mul_left L this
  have hvr : v <+: r := by
    obtain ⟨t, ht⟩ := hpref
    have htake := congrArg (List.take v.length) ht
    rw [List.take_left, List.take_append_of_le_length hle_r] at htake
    rw [htake]
    exact List.take_prefix _ _
  by_cases hvr_eq : v = r
  · subst hvr_eq; exact hlt
  · exact hreach.2 v hv hvr hvr_eq

private lemma stopSet_antichain {n L b : ℕ} (T0 : PTree n) (W θ : Pos n → ℝ)
    {y₁ y₂ : Pos n} (h1 : y₁ ∈ stopSet L b T0 W θ) (h2 : y₂ ∈ stopSet L b T0 W θ)
    (hne : y₁ ≠ y₂) : ¬ (y₁ <+: y₂) := by
  classical
  intro hpref
  obtain ⟨hy1_reg, -, hy1_le⟩ := Finset.mem_filter.mp h1
  obtain ⟨-, hy2_reach, -⟩ := Finset.mem_filter.mp h2
  linarith [hy2_reach.2 y₁ hy1_reg hpref hne]

private lemma z3_sum_le_two {n Blast L b : ℕ} {lam : ℝ} (hd : 2 ≤ n + 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ)
    (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ) (hθ : ThOK θ)
    {u : Pos n} (hu_reg : u ∈ regRootsT0 L b T0)
    (hu_reach : isReached L b T0 (z1W (n + 1) Blast lam T0 Ostar mult isWit) θ u) :
    ∑ y ∈ (stopSet L b T0 (z1W (n + 1) Blast lam T0 Ostar mult isWit) θ).filter (fun y => u <+: y),
      dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) ≤ 2 := by
  classical
  set W := z1W (n + 1) Blast lam T0 Ostar mult isWit
  set S := stopSet L b T0 W θ
  by_cases huS : u ∈ S
  · have hfil : S.filter (fun y => u <+: y) = {u} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyS, hpref⟩
        by_contra hne
        exact stopSet_antichain T0 W θ huS hyS (Ne.symm hne) hpref
      · rintro rfl; exact ⟨huS, List.prefix_rfl⟩
    rw [hfil, Finset.sum_singleton]
    simp [dpow]
  · have hWu : W u < θ u := by
      by_contra hge
      push Not at hge
      exact huS (Finset.mem_filter.mpr ⟨hu_reg, hu_reach, hge⟩)
    have hWu1 : W u ≤ 1 := le_trans hWu.le (hθ u).2
    have hstep : ∀ y ∈ S.filter (fun y => u <+: y),
        dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) ≤
          2 * (dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y) := by
      intro y hy
      obtain ⟨hyS, -⟩ := Finset.mem_filter.mp hy
      have hWy : (1 / 2 : ℝ) ≤ W y := le_trans (hθ y).1 (Finset.mem_filter.mp hyS).2.2
      have hdp : 0 ≤ dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) := dpow_nonneg _
      nlinarith
    have hsum_le : ∑ y ∈ S.filter (fun y => u <+: y),
        dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y ≤ W u := by
      set D : ℝ := ((n + 1 : ℕ) : ℝ) ^ (3 * Blast + 3)
      have hD : 0 ≤ D := by positivity
      let term : Pos n → ℝ := fun w =>
        ∑ o ∈ Ostar, if isWit w o then
          (mult o : ℝ) * dpow n ((1 - lam) * ((w.length - u.length : ℕ) : ℝ)) else 0
      have hterm_nn : ∀ w, 0 ≤ term w := fun w => Finset.sum_nonneg fun o _ => by
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (dpow_nonneg _)
        · exact le_rfl
      have hWy_eq : ∀ y ∈ S.filter (fun y => u <+: y),
          dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y =
            D * ∑ w ∈ subPos T0 y, term w := by
        intro y hy
        obtain ⟨-, huy⟩ := Finset.mem_filter.mp hy
        unfold W z1W
        rw [show ((n + 1 : ℕ) : ℝ) ^ (3 * Blast + 3) = D from rfl]
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w hw => ?_
        have hyw : y <+: w := (Finset.mem_filter.mp hw).2
        have hlen_le1 : u.length ≤ y.length := huy.length_le
        have hlen_le2 : y.length ≤ w.length := hyw.length_le
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        split_ifs
        · unfold dpow
          rw [mul_left_comm, ← Real.rpow_add (d_pos n)]
          congr 2
          have hsub_eq : (y.length - u.length : ℕ) + (w.length - y.length : ℕ) =
              w.length - u.length := by omega
          have hsub_r : ((y.length - u.length : ℕ) : ℝ) + ((w.length - y.length : ℕ) : ℝ) =
              ((w.length - u.length : ℕ) : ℝ) := by exact_mod_cast hsub_eq
          rw [← hsub_r]; ring
        · simp
      rw [Finset.sum_congr rfl hWy_eq, ← Finset.mul_sum]
      have hdisj : ((S.filter (fun y => u <+: y) : Finset (Pos n)) : Set (Pos n)).PairwiseDisjoint
          (fun y => subPos T0 y) := by
        intro y₁ hy₁ y₂ hy₂ hne
        show Disjoint (subPos T0 y₁) (subPos T0 y₂)
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have hp1 : y₁ <+: w := (Finset.mem_filter.mp hw₁).2
        have hp2 : y₂ <+: w := (Finset.mem_filter.mp hw₂).2
        rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h12 | h21
        · exact stopSet_antichain T0 W θ (Finset.mem_filter.mp hy₁).1
            (Finset.mem_filter.mp hy₂).1 hne h12
        · exact stopSet_antichain T0 W θ (Finset.mem_filter.mp hy₂).1
            (Finset.mem_filter.mp hy₁).1 hne.symm h21
      rw [← Finset.sum_biUnion hdisj]
      have hsub_bi : (S.filter (fun y => u <+: y)).biUnion (fun y => subPos T0 y) ⊆ subPos T0 u := by
        intro w hw
        rw [Finset.mem_biUnion] at hw
        obtain ⟨y, hy, hwy⟩ := hw
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwy).1,
          (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hwy).2⟩
      calc D * ∑ w ∈ (S.filter (fun y => u <+: y)).biUnion (fun y => subPos T0 y), term w
          ≤ D * ∑ w ∈ subPos T0 u, term w :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_bi
              fun w _ _ => hterm_nn w) hD
        _ = W u := by
            unfold W z1W
            simp only [D, term, dpow, neg_mul]
    calc ∑ y ∈ S.filter (fun y => u <+: y),
            dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ))
        ≤ ∑ y ∈ S.filter (fun y => u <+: y),
            2 * (dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y) :=
          Finset.sum_le_sum hstep
      _ = 2 * ∑ y ∈ S.filter (fun y => u <+: y),
            dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y := by rw [← Finset.mul_sum]
      _ ≤ 2 * W u := by linarith
      _ ≤ 2 := by linarith

private lemma exists_lastC_bound {n : ℕ} (hd : 2 ≤ n + 1) (B : ℕ) :
    ∃ M_last : ℝ, 0 ≤ M_last ∧ ∀ (s : PTree n), s.mx ≤ B →
      ∀ (σ : Pos n → Bool) (γ : Pos n), |lastC s σ γ| ≤ M_last := by
  let U : Finset (Finset (Pos n)) := (nodes (full B : PTree n)).powerset
  have hUne : U.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let M0 : ℝ := U.sup' hUne fun S =>
    SCAn.Poisson.poissonConst (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG n) S (fun _ => lamc (n + 1))) (SCAn.Poisson.hcAgree (tG n) S) S
  have hM0 : 0 ≤ M0 := by
    have h0 : (0 : ℝ) ≤ SCAn.Poisson.poissonConst (𝕜 := ℝ)
        (SCAn.Poisson.hcWt (tG n) ∅ (fun _ => lamc (n + 1))) (SCAn.Poisson.hcAgree (tG n) ∅) ∅ :=
      norm_nonneg _
    exact h0.trans (Finset.le_sup' (f := fun S => SCAn.Poisson.poissonConst (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG n) S (fun _ => lamc (n + 1))) (SCAn.Poisson.hcAgree (tG n) S) S)
      (Finset.mem_powerset.mpr (Finset.empty_subset _)))
  refine ⟨4 * M0, by linarith, fun s hs σ γ => ?_⟩
  set S : Finset (Pos n) := lastFree s σ
  have hSU : S ∈ U := by
    rw [Finset.mem_powerset]
    intro p hp
    have hpn : p ∈ nodes s := (Finset.mem_filter.mp hp).1
    exact (mem_nodes_full B p).mpr (lt_of_lt_of_le (length_lt_mx_of_mem_nodes hpn) hs)
  set W : SCAn.Poisson.hcΩ (tG n) S → ℝ := fun I => lastW s σ I.1
  set g := SCAn.Poisson.poissonSolve (𝕜 := ℝ)
    (SCAn.Poisson.hcWt (tG n) S (fun _ => lamc (n + 1))) (SCAn.Poisson.hcAgree (tG n) S) S W
  have hW_le : ‖W‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro I
    show |lastW s σ I.1| ≤ 2
    unfold lastW
    have hsp : ∀ p, 0 ≤ sp σ p ∧ sp σ p ≤ 1 := fun p => by
      unfold sp bv; split_ifs <;> norm_num
    have hv := Bridge.val_mem hd s (sp σ) hsp
    have hbv : 0 ≤ bv (lastSpin s σ I.1 []) ∧ bv (lastSpin s σ I.1 []) ≤ 1 := by
      unfold bv; split_ifs <;> norm_num
    rw [abs_le]
    constructor <;> linarith
  have hg_le : ‖g‖ ≤ 2 * M0 := by
    have h1 := SCAn.Poisson.norm_poissonSolve_le (𝕜 := ℝ)
      (SCAn.Poisson.hcWt (tG n) S (fun _ => lamc (n + 1))) (SCAn.Poisson.hcAgree (tG n) S) S W
    have h2 : SCAn.Poisson.poissonConst (𝕜 := ℝ)
        (SCAn.Poisson.hcWt (tG n) S (fun _ => lamc (n + 1))) (SCAn.Poisson.hcAgree (tG n) S) S ≤
        M0 := Finset.le_sup' (f := fun S' => SCAn.Poisson.poissonConst (𝕜 := ℝ)
          (SCAn.Poisson.hcWt (tG n) S' (fun _ => lamc (n + 1)))
          (SCAn.Poisson.hcAgree (tG n) S') S') hSU
    have hpc0 : 0 ≤ SCAn.Poisson.poissonConst (𝕜 := ℝ)
        (SCAn.Poisson.hcWt (tG n) S (fun _ => lamc (n + 1))) (SCAn.Poisson.hcAgree (tG n) S) S :=
      norm_nonneg _
    calc ‖g‖ ≤ SCAn.Poisson.poissonConst (𝕜 := ℝ)
            (SCAn.Poisson.hcWt (tG n) S (fun _ => lamc (n + 1)))
            (SCAn.Poisson.hcAgree (tG n) S) S * ‖W‖ := h1
      _ ≤ M0 * 2 := mul_le_mul h2 hW_le (norm_nonneg _) hM0
      _ = 2 * M0 := by ring
  have hgExt : ∀ J : Finset (Pos n), |SCAn.Poisson.gExt (tG n) g J| ≤ ‖g‖ := fun J => by
    unfold SCAn.Poisson.gExt
    split_ifs with hJ
    · exact norm_le_pi_norm g ⟨J, hJ⟩
    · simp
  unfold lastC poisC
  calc |SCAn.Poisson.gExt (tG n) g (insert γ (((nodes s).filter fun x => σ x = true).erase γ)) -
          SCAn.Poisson.gExt (tG n) g (((nodes s).filter fun x => σ x = true).erase γ)|
      ≤ |SCAn.Poisson.gExt (tG n) g (insert γ (((nodes s).filter fun x => σ x = true).erase γ))| +
          |SCAn.Poisson.gExt (tG n) g (((nodes s).filter fun x => σ x = true).erase γ)| :=
        abs_sub _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add (hgExt _) (hgExt _)
    _ ≤ 4 * M0 := by linarith

private lemma lC_abs_le {n : ℕ} {M_last : ℝ} (hM : 0 ≤ M_last) {B : ℕ}
    (hlast : ∀ (s : PTree n), s.mx ≤ B → ∀ (σ : Pos n → Bool) (γ : Pos n), |lastC s σ γ| ≤ M_last)
    {T : PTree n} {r γ : Pos n} {σu : Bool} {σs : Pos n → Bool}
    (hsub : ∀ s, T.sub r = some s → s.mx ≤ B) :
    |lC T σu σs r γ| ≤ M_last := by
  unfold lC
  split_ifs
  · simpa using hM
  · cases h : T.sub r with
    | none => simpa using hM
    | some s => exact hlast s (hsub s h) _ γ

/-! ## Section 5: `extV` congruence, `z4f` locality/ball membership, and chain unfolding -/

private lemma fullV_congr_len {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → 𝕜),
      (∀ γ : Pos n, γ.length = h → t₁ γ = t₂ γ) → fullV (𝕜 := 𝕜) h t₁ = fullV (𝕜 := 𝕜) h t₂
  | 0, t₁, t₂, h => by simp [fullV, h [] rfl]
  | h + 1, t₁, t₂, heq => by
      simp only [fullV]
      congr 1; funext i
      exact fullV_congr_len h _ _ fun δ hδ => heq (i :: δ) (by simp [hδ])

private lemma hK_congr_len {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t₁ t₂ : Pos n → 𝕜)
    (τ : Pos n → Bool) (k : Fin (n + 1)) (heq : ∀ γ : Pos n, γ.length = h + 1 → t₁ γ = t₂ γ) :
    hK (𝕜 := 𝕜) h t₁ τ k = hK (𝕜 := 𝕜) h t₂ τ k := by
  unfold hK
  congr 2
  exact fullV_congr_len h _ _ fun δ hδ => heq (k :: δ) (by simp [hδ])

private lemma k2F_congr_len {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t₁ t₂ : Pos n → 𝕜)
    (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n)
    (heq : ∀ γ : Pos n, γ.length = h + 1 → t₁ γ = t₂ γ) :
    k2F (𝕜 := 𝕜) h t₁ τ j s = k2F (𝕜 := 𝕜) h t₂ τ j s := by
  unfold k2F
  have hf1 : fullV (𝕜 := 𝕜) (h + 1) t₁ = fullV (𝕜 := 𝕜) (h + 1) t₂ := fullV_congr_len (h + 1) t₁ t₂ heq
  have hf2 : fullV (𝕜 := 𝕜) h (fun δ => t₁ (j :: δ)) = fullV (𝕜 := 𝕜) h (fun δ => t₂ (j :: δ)) :=
    fullV_congr_len h _ _ fun δ hδ => heq (j :: δ) (by simp [hδ])
  have hh1 : ∀ k, hK (𝕜 := 𝕜) h t₁ τ k = hK (𝕜 := 𝕜) h t₂ τ k := fun k => hK_congr_len h t₁ t₂ τ k heq
  have hh2 : ∀ k, hK (𝕜 := 𝕜) h t₁ (Function.update τ s true) k =
      hK (𝕜 := 𝕜) h t₂ (Function.update τ s true) k :=
    fun k => hK_congr_len h t₁ t₂ (Function.update τ s true) k heq
  simp only [hf1, hf2, hh1, hh2]

private lemma blkA_congr_len {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → 𝕜) (τ : Pos n → Bool) (s : Pos n),
      (∀ γ : Pos n, γ.length = h → t₁ γ = t₂ γ) →
      blkA (𝕜 := 𝕜) h t₁ τ s = blkA (𝕜 := 𝕜) h t₂ τ s
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _ => rfl
  | h + 1, t₁, t₂, τ, j :: s', heq => by
      simp only [blkA]
      rw [k2F_congr_len h t₁ t₂ τ j (j :: s') heq,
        blkA_congr_len h _ _ _ s' fun δ hδ => heq (j :: δ) (by simp [hδ])]

private lemma blkC_congr_len {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t₁ t₂ : Pos n → 𝕜)
    (σ : Pos n → Bool) (z : Pos n) (heq : ∀ γ : Pos n, γ.length = h → t₁ γ = t₂ γ) :
    blkC (𝕜 := 𝕜) h t₁ σ z = blkC (𝕜 := 𝕜) h t₂ σ z := by
  unfold blkC poisC
  have hW : (fun I : SCAn.Poisson.hcΩ (tG n) (blkFree h σ) => blkW (𝕜 := 𝕜) h t₁ σ I.1) =
      (fun I => blkW (𝕜 := 𝕜) h t₂ σ I.1) := by
    funext I
    unfold blkW
    rw [fullV_congr_len h t₁ t₂ heq]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsL : s.length = h := (mem_leaves_full h s).mp hs
    rw [blkA_congr_len h t₁ t₂ σ s heq, heq s hsL]
  rw [hW]

private lemma blkA_eq_extV {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : Pos n → 𝕜) (τ : Pos n → Bool)
    (s : Pos n) :
    blkA (𝕜 := 𝕜) L t τ s = blkA (𝕜 := 𝕜) L (extV (fun u : ShellIx n L => t u.1)) τ s :=
  blkA_congr_len L _ _ τ s fun γ hγ => by simp [extV, hγ]

private lemma blkC_eq_extV {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (t : Pos n → 𝕜) (σ : Pos n → Bool)
    (z : Pos n) :
    blkC (𝕜 := 𝕜) L t σ z = blkC (𝕜 := 𝕜) L (extV (fun u : ShellIx n L => t u.1)) σ z :=
  blkC_congr_len L _ _ σ z fun γ hγ => by simp [extV, hγ]

private lemma z4expC_chain {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (stopped st : Pos n → Bool)
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) :
    ∀ (m j0 f : ℕ), m + 1 ≤ f → (j0 + m) * L ≤ z.length →
      (∀ i < m, isRegOf L b T0 stopped (z.take ((j0 + i) * L)) = true) →
      z4expC L b T0 stopped st none σu σ w f (z.take (j0 * L)) z =
        (∏ i ∈ range m,
          z4bA L b T0 stopped st none σu σ w (z.take ((j0 + i) * L))
            ((z.take ((j0 + i + 1) * L)).drop ((j0 + i) * L))) *
        z4expC L b T0 stopped st none σu σ w (f - m) (z.take ((j0 + m) * L)) z
  | 0, j0, f, _, _, _ => by simp
  | m + 1, j0, f, hf, hlen, hreg => by
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hlen0 : j0 * L ≤ z.length := by
        have : j0 * L ≤ (j0 + (m + 1)) * L := Nat.mul_le_mul_right L (by omega)
        omega
      have hlen1 : j0 * L + L ≤ z.length := by
        have : j0 * L + L = (j0 + 1) * L := by ring
        have : (j0 + 1) * L ≤ (j0 + (m + 1)) * L := Nat.mul_le_mul_right L (by omega)
        omega
      have hreg0 : isRegOf L b T0 stopped (z.take (j0 * L)) = true := by
        simpa using hreg 0 (Nat.zero_lt_succ m)
      have htake_len : (z.take (j0 * L)).length = j0 * L := List.length_take_of_le hlen0
      conv_lhs => unfold z4expC
      rw [if_pos (List.take_prefix _ _), if_pos hreg0, htake_len, if_neg (by omega)]
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte]
      have hadd : j0 * L + L = (j0 + 1) * L := by ring
      rw [hadd]
      have hjm : j0 + 1 + m = j0 + (m + 1) := by omega
      have ih := z4expC_chain hL T0 stopped st σu σ w z m (j0 + 1) f' (by omega)
        (by rw [hjm]; exact hlen)
        (fun i hi => by
          have hi1 : j0 + 1 + i = j0 + (i + 1) := by omega
          rw [hi1]; exact hreg (i + 1) (by omega))
      rw [ih, ← mul_assoc, Finset.prod_range_succ', mul_comm (∏ _ ∈ range m, _)]
      have hfsub : f' + 1 - (m + 1) = f' - m := by omega
      rw [hfsub, hjm]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : j0 + 1 + i = j0 + (i + 1) := by omega
      rw [h1]

private lemma expC_chain {n L : ℕ} (hL : 1 ≤ L) (T : PTree n) (isReg : Pos n → Bool)
    (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    ∀ (m j0 f : ℕ), m + 1 ≤ f → (j0 + m) * L ≤ z.length →
      (∀ i < m, isReg (z.take ((j0 + i) * L)) = true) →
      expC L T isReg none σu σ f (z.take (j0 * L)) z =
        (∏ i ∈ range m,
          bA L T none σu σ (z.take ((j0 + i) * L))
            ((z.take ((j0 + i + 1) * L)).drop ((j0 + i) * L))) *
        expC L T isReg none σu σ (f - m) (z.take ((j0 + m) * L)) z
  | 0, j0, f, _, _, _ => by simp
  | m + 1, j0, f, hf, hlen, hreg => by
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hlen0 : j0 * L ≤ z.length := by
        have : j0 * L ≤ (j0 + (m + 1)) * L := Nat.mul_le_mul_right L (by omega)
        omega
      have hlen1 : j0 * L + L ≤ z.length := by
        have : j0 * L + L = (j0 + 1) * L := by ring
        have : (j0 + 1) * L ≤ (j0 + (m + 1)) * L := Nat.mul_le_mul_right L (by omega)
        omega
      have hreg0 : isReg (z.take (j0 * L)) = true := by
        simpa using hreg 0 (Nat.zero_lt_succ m)
      have htake_len : (z.take (j0 * L)).length = j0 * L := List.length_take_of_le hlen0
      conv_lhs => unfold expC
      rw [if_pos (List.take_prefix _ _), if_pos hreg0, htake_len, if_neg (by omega)]
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte]
      have hadd : j0 * L + L = (j0 + 1) * L := by ring
      rw [hadd]
      have hjm : j0 + 1 + m = j0 + (m + 1) := by omega
      have ih := expC_chain hL T isReg σu σ z m (j0 + 1) f' (by omega)
        (by rw [hjm]; exact hlen)
        (fun i hi => by
          have hi1 : j0 + 1 + i = j0 + (i + 1) := by omega
          rw [hi1]; exact hreg (i + 1) (by omega))
      rw [ih, ← mul_assoc, Finset.prod_range_succ', mul_comm (∏ _ ∈ range m, _)]
      have hfsub : f' + 1 - (m + 1) = f' - m := by omega
      rw [hfsub, hjm]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : j0 + 1 + i = j0 + (i + 1) := by omega
      rw [h1]

/-- Every strict prefix of an unstopped regular root `r` has `mn ≥ 2` in `T0` and `shortAt`. -/
private lemma reg_strict_prefix_mn {n L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (W θ : Pos n → ℝ) {r : Pos n}
    (hr : isRegOf L b T0 (stoppedFn L b T0 W θ) r = true) :
    (∀ k < r.length, ∀ s', T0.sub (r.take k) = some s' → 2 ≤ s'.mn) ∧
    (∀ k < r.length, stoppedFn L b T0 W θ (r.take k) = false) ∧
    (∀ k < r.length, ∀ s', (shortAt b T0 (stoppedFn L b T0 W θ)).sub (r.take k) = some s' →
      2 ≤ s'.mn) := by
  classical
  set S := stopSet L b T0 W θ
  set stopped := stoppedFn L b T0 W θ
  obtain ⟨hr_reg, hnoS⟩ := (isRegOf_stopped_iff T0 W θ r).mp hr
  obtain ⟨⟨cr, hcr⟩, -, -, hanc⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 r).mp hr_reg)
  have hns : ∀ k < r.length, stopped (r.take k) = false := by
    intro k _
    refine Bool.eq_false_iff.mpr fun h => ?_
    have hyS : r.take k ∈ S := by simpa [stopped, stoppedFn, S] using h
    exact hnoS (r.take k) hyS (List.take_prefix _ _)
  have hT0_mn : ∀ k < r.length, ∀ s', T0.sub (r.take k) = some s' → b + 2 ≤ s'.mn := by
    intro k hk s' hs'
    set j := k / L
    have hjL_le : j * L ≤ k := Nat.div_mul_le_self k L
    have hjL : j * L < r.length := by omega
    have hreg_j := hanc j hjL
    obtain ⟨-, ⟨sj, hsj, hjiff⟩, -, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hreg_j
    have hmn_j : L + b + 2 ≤ sj.mn := hjiff.mp rfl
    have htake : r.take k = r.take (j * L) ++ (r.take k).drop (j * L) := by
      have h1 : (r.take k).take (j * L) = r.take (j * L) := by
        rw [List.take_take, min_eq_left hjL_le]
      conv_lhs => rw [← List.take_append_drop (j * L) (r.take k), h1]
    rw [htake, sub_append _ _ hsj] at hs'
    have hdrop_le : ((r.take k).drop (j * L)).length ≤ L := by
      simp only [List.length_drop, List.length_take, min_eq_left hk.le]
      have hdiv : j * L + k % L = k := by rw [mul_comm]; exact Nat.div_add_mod k L
      have hmod := Nat.mod_lt k (by omega : 0 < L)
      omega
    have := mn_sub_le _ hs'
    omega
  have hshort_mn : ∀ k < r.length, ∀ s', (shortAt b T0 stopped).sub (r.take k) = some s' →
      2 ≤ s'.mn := by
    intro k hk s' hs'
    set j := k / L
    have hjL_le : j * L ≤ k := Nat.div_mul_le_self k L
    have hjL : j * L < r.length := by omega
    have hreg_j := hanc j hjL
    obtain ⟨-, ⟨sj, hsj, hjiff⟩, -, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hreg_j
    have hmn_j : L + b + 2 ≤ sj.mn := hjiff.mp rfl
    have hns_j : ∀ i < (r.take (j * L)).length, stopped ((r.take (j * L)).take i) = false := by
      intro i hi
      have hlen_j : (r.take (j * L)).length = j * L := List.length_take_of_le hjL.le
      have hi' : i < r.length := by omega
      have htake_i : (r.take (j * L)).take i = r.take i := by
        rw [List.take_take, min_eq_left (by omega)]
      rw [htake_i]
      exact hns i hi'
    have hsh_j := shortAt_sub b (r.take (j * L)) T0 stopped sj hsj hns_j
    have hSh : Short b L sj (shortAt b sj (fun δ => stopped (r.take (j * L) ++ δ))) := by
      refine short_shortAt b L sj _ fun p sp hsp hsub_p => ?_
      have hpS : r.take (j * L) ++ p ∈ S := by simpa [stopped, stoppedFn, S] using hsp
      have hp_reg := (Finset.mem_filter.mp hpS).1
      obtain ⟨⟨cp, hcp⟩, ⟨sp', hsp', hpiff⟩, -, -⟩ :=
        mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 _).mp hp_reg)
      have hsub_full : T0.sub (r.take (j * L) ++ p) = some sp := by
        rw [sub_append _ _ hsj]; exact hsub_p
      rw [hsub_full] at hsp'; cases hsp'
      have hmn_sp : L + b + 2 ≤ sp.mn := hpiff.mp rfl
      have hp_ne : p ≠ [] := by
        intro hp0
        rw [hp0, List.append_nil] at hpS
        exact hnoS (r.take (j * L)) hpS (List.take_prefix _ _)
      have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp_ne
      have htake_len : (r.take (j * L)).length = j * L := List.length_take_of_le hjL.le
      have hp_dvd : L ∣ p.length := by
        have hcp' : j * L + p.length = cp * L := by
          rw [List.length_append, htake_len] at hcp; rw [mul_comm L cp] at hcp; exact hcp
        have hjcp : j ≤ cp := Nat.le_of_mul_le_mul_right (by omega : j * L ≤ cp * L) (by omega)
        refine ⟨cp - j, ?_⟩
        rw [mul_comm L (cp - j), Nat.sub_mul]
        omega
      obtain ⟨dp, hdp⟩ := hp_dvd
      have hdp_pos : 1 ≤ dp := by
        rcases dp with _ | dp'
        · rw [mul_zero] at hdp; omega
        · omega
      exact ⟨by nlinarith, by omega⟩
    have hmn_shj : L + b + 1 ≤ (shortAt b sj (fun δ => stopped (r.take (j * L) ++ δ))).mn := by
      have := mn_short hSh; omega
    have htake : r.take k = r.take (j * L) ++ (r.take k).drop (j * L) := by
      have h1 : (r.take k).take (j * L) = r.take (j * L) := by
        rw [List.take_take, min_eq_left hjL_le]
      conv_lhs => rw [← List.take_append_drop (j * L) (r.take k), h1]
    rw [htake, sub_append _ _ hsh_j] at hs'
    have hdrop_le : ((r.take k).drop (j * L)).length ≤ L := by
      simp only [List.length_drop, List.length_take, min_eq_left hk.le]
      have hdiv : j * L + k % L = k := by rw [mul_comm]; exact Nat.div_add_mod k L
      have hmod := Nat.mod_lt k (by omega : 0 < L)
      omega
    have := mn_sub_le _ hs'
    omega
  exact ⟨fun k hk s' hs' => by have := hT0_mn k hk s' hs'; omega, hns, hshort_mn⟩

/-- Subtree margins at an unstopped regular root `r` after `shortAt` and `promAt`. -/
private lemma reg_sub_margins {n L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (W θ : Pos n → ℝ) (st : Pos n → Bool) {r : Pos n}
    (hr : isRegOf L b T0 (stoppedFn L b T0 W θ) r = true) :
    (∃ s0, T0.sub r = some s0 ∧ L + b + 2 ≤ s0.mn ∧
      (promAt T0 st).sub r = some (promAt s0 (fun δ => st (r ++ δ))) ∧
      L + b + 1 ≤ (promAt s0 (fun δ => st (r ++ δ))).mn ∧
      (shortAt b T0 (stoppedFn L b T0 W θ)).sub r =
        some (shortAt b s0 (fun δ => stoppedFn L b T0 W θ (r ++ δ))) ∧
      L + b + 1 ≤ (shortAt b s0 (fun δ => stoppedFn L b T0 W θ (r ++ δ))).mn ∧
      (actT b T0 (stoppedFn L b T0 W θ) st).sub r =
        some (promAt (shortAt b s0 (fun δ => stoppedFn L b T0 W θ (r ++ δ)))
          (fun δ => st (r ++ δ))) ∧
      L + b ≤ (promAt (shortAt b s0 (fun δ => stoppedFn L b T0 W θ (r ++ δ)))
        (fun δ => st (r ++ δ))).mn) := by
  classical
  set S := stopSet L b T0 W θ
  set stopped := stoppedFn L b T0 W θ
  obtain ⟨hr_reg, hnoS⟩ := (isRegOf_stopped_iff T0 W θ r).mp hr
  obtain ⟨⟨cr, hcr⟩, ⟨s0, hs0, hriff⟩, -, -⟩ :=
    mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 r).mp hr_reg)
  have hmn0 : L + b + 2 ≤ s0.mn := hriff.mp rfl
  obtain ⟨hT0_pre, hns_pre, hsh_pre⟩ := reg_strict_prefix_mn hL hb T0 W θ hr
  have hprom0 := promAt_sub r T0 st s0 hs0 hT0_pre
  have hmn_p0 : L + b + 1 ≤ (promAt s0 (fun δ => st (r ++ δ))).mn :=
    regular_after_prom hmn0 (prom_promAt s0 _)
  have hsh0 := shortAt_sub b r T0 stopped s0 hs0 hns_pre
  have hSh : Short b L s0 (shortAt b s0 (fun δ => stopped (r ++ δ))) := by
    refine short_shortAt b L s0 _ fun p sp hsp hsub_p => ?_
    have hpS : r ++ p ∈ S := by simpa [stopped, stoppedFn, S] using hsp
    have hp_reg := (Finset.mem_filter.mp hpS).1
    obtain ⟨⟨cp, hcp⟩, ⟨sp', hsp', hpiff⟩, -, -⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 _).mp hp_reg)
    have hsub_full : T0.sub (r ++ p) = some sp := by rw [sub_append _ _ hs0]; exact hsub_p
    rw [hsub_full] at hsp'; cases hsp'
    have hmn_sp : L + b + 2 ≤ sp.mn := hpiff.mp rfl
    have hp_ne : p ≠ [] := fun hp0 => hnoS r (by simpa [hp0] using hpS) List.prefix_rfl
    have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp_ne
    have hp_dvd : L ∣ p.length := by
      rw [List.length_append, hcr] at hcp
      have hcrcp : cr ≤ cp := Nat.le_of_mul_le_mul_left (by omega : L * cr ≤ L * cp) (by omega)
      refine ⟨cp - cr, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    obtain ⟨dp, hdp⟩ := hp_dvd
    have hdp_pos : 1 ≤ dp := by
      rcases dp with _ | dp'
      · rw [mul_zero] at hdp; omega
      · omega
    exact ⟨by nlinarith, by omega⟩
  have hmn_sh0 : L + b + 1 ≤ (shortAt b s0 (fun δ => stopped (r ++ δ))).mn := by
    have := mn_short hSh; omega
  have hact0 := promAt_sub r (shortAt b T0 stopped) st _ hsh0 hsh_pre
  have hmn_act0 : L + b ≤
      (promAt (shortAt b s0 (fun δ => stopped (r ++ δ))) (fun δ => st (r ++ δ))).mn :=
    regular_after_short_prom hmn0 hSh (prom_promAt _ _)
  exact ⟨s0, hs0, hmn0, hprom0, hmn_p0, hsh0, hmn_sh0, hact0, hmn_act0⟩

/-- At a last-piece root `r` of `T0` with no ancestor in `S`, `shortAt` and `actT` agree with `T0`
and `promAt T0`. -/
private lemma last_piece_agree {n L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (W θ : Pos n → ℝ) (st : Pos n → Bool) {r : Pos n}
    (hr : (r, PieceKind.last) ∈ SC.Phi.Layout2.layoutT0 L b T0)
    (hnoS : ∀ y ∈ stopSet L b T0 W θ, ¬ (y <+: r)) :
    ∃ s0, T0.sub r = some s0 ∧
      (shortAt b T0 (stoppedFn L b T0 W θ)).sub r = some s0 ∧
      (actT b T0 (stoppedFn L b T0 W θ) st).sub r = some (promAt s0 (fun δ => st (r ++ δ))) ∧
      (promAt T0 st).sub r = some (promAt s0 (fun δ => st (r ++ δ))) := by
  classical
  set S := stopSet L b T0 W θ
  set stopped := stoppedFn L b T0 W θ
  obtain ⟨⟨cr, hcr⟩, ⟨s0, hs0, -⟩, -, hanc⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hr
  have hns_pre : ∀ k < r.length, stopped (r.take k) = false := fun k _ =>
    Bool.eq_false_iff.mpr fun h =>
      hnoS (r.take k) (by simpa [stopped, stoppedFn, S] using h) (List.take_prefix _ _)
  have hns_below : (fun δ => stopped (r ++ δ)) = fun _ => false := by
    funext δ
    refine Bool.eq_false_iff.mpr fun h => ?_
    have hyS : r ++ δ ∈ S := by simpa [stopped, stoppedFn, S] using h
    exact layoutT0_last_no_reg_below hL T0 hr (Finset.mem_filter.mp hyS).1 (List.prefix_append r δ)
  have hsh0 : (shortAt b T0 stopped).sub r = some s0 := by
    rw [shortAt_sub b r T0 stopped s0 hs0 hns_pre, hns_below, shortAt_false]
  cases cr with
  | zero =>
      have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by simpa using hcr)
      subst hr0
      rw [sub_nil] at hs0; cases hs0
      refine ⟨T0, sub_nil _, hsh0, ?_, sub_nil _⟩
      unfold actT
      have hsh_eq : shortAt b T0 stopped = T0 := by
        rw [sub_nil] at hsh0; exact Option.some.inj hsh0
      rw [hsh_eq]; simp
  | succ cr' =>
      have hr_pos : 0 < r.length := by rw [hcr]; nlinarith
      have hpar_lt : cr' * L < r.length := by rw [hcr]; nlinarith
      set r_par := r.take (cr' * L)
      have hpar_reg_lay : (r_par, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 :=
        hanc cr' hpar_lt
      have hpar_reg : isRegOf L b T0 stopped r_par = true :=
        (isRegOf_stopped_iff T0 W θ r_par).mpr
          ⟨(mem_regRootsT0_iff T0 r_par).mpr hpar_reg_lay,
            fun y hy hp => hnoS y hy (hp.trans (List.take_prefix _ _))⟩
      obtain ⟨hT0_pp, -, hsh_pp⟩ := reg_strict_prefix_mn hL hb T0 W θ hpar_reg
      obtain ⟨sp, hsp, hmn_sp, -, -, hsh_p, hmn_shp, -, -⟩ := reg_sub_margins hL hb T0 W θ st hpar_reg
      have hpar_len : r_par.length = cr' * L := List.length_take_of_le hpar_lt.le
      have hT0_pre : ∀ k < r.length, ∀ s', T0.sub (r.take k) = some s' → 2 ≤ s'.mn := by
        intro k hk s' hs'
        by_cases hk' : k < r_par.length
        · have : r.take k = r_par.take k := by
            rw [List.take_take, min_eq_left (by omega)]
          rw [this] at hs'
          exact hT0_pp k hk' s' hs'
        · have htake : r.take k = r_par ++ (r.take k).drop r_par.length := by
            have : r_par.length ≤ k := by omega
            have h1 : (r.take k).take r_par.length = r_par := by
              rw [List.take_take, min_eq_left this, hpar_len]
            conv_lhs => rw [← List.take_append_drop r_par.length (r.take k), h1]
          rw [htake, sub_append _ _ hsp] at hs'
          have hdrop_le : ((r.take k).drop r_par.length).length ≤ L := by
            simp only [List.length_drop, List.length_take, min_eq_left hk.le, hpar_len]
            rw [hcr] at hk
            have : L * (cr' + 1) = cr' * L + L := by ring
            omega
          have := mn_sub_le _ hs'
          omega
      have hsh_pre : ∀ k < r.length, ∀ s', (shortAt b T0 stopped).sub (r.take k) = some s' →
          2 ≤ s'.mn := by
        intro k hk s' hs'
        by_cases hk' : k < r_par.length
        · have : r.take k = r_par.take k := by
            rw [List.take_take, min_eq_left (by omega)]
          rw [this] at hs'
          exact hsh_pp k hk' s' hs'
        · have htake : r.take k = r_par ++ (r.take k).drop r_par.length := by
            have : r_par.length ≤ k := by omega
            have h1 : (r.take k).take r_par.length = r_par := by
              rw [List.take_take, min_eq_left this, hpar_len]
            conv_lhs => rw [← List.take_append_drop r_par.length (r.take k), h1]
          rw [htake, sub_append _ _ hsh_p] at hs'
          have hdrop_le : ((r.take k).drop r_par.length).length ≤ L := by
            simp only [List.length_drop, List.length_take, min_eq_left hk.le, hpar_len]
            rw [hcr] at hk
            have : L * (cr' + 1) = cr' * L + L := by ring
            omega
          have := mn_sub_le _ hs'
          omega
      exact ⟨s0, hs0, hsh0, promAt_sub r (shortAt b T0 stopped) st s0 hsh0 hsh_pre,
        promAt_sub r T0 st s0 hs0 hT0_pre⟩

/-- `z4fAux` at a reached position depends only on `st` below `u`. -/
private lemma z4fAux_eq_of_not_prefix {n L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (W θ : Pos n → ℝ) (st : Pos n → Bool) (σs : Pos n → Bool) (w : ℂ) (q : Pos n) :
    ∀ (fuel : ℕ) (u : Pos n),
      ¬ (u <+: q) →
      (∀ k < u.length, ∀ s', T0.sub (u.take k) = some s' → 2 ≤ s'.mn) →
      (∀ k < u.length, ∀ s', (shortAt b T0 (stoppedFn L b T0 W θ)).sub (u.take k) = some s' →
        2 ≤ s'.mn) →
      z4fAux L b T0 (stoppedFn L b T0 W θ) (Function.update st q true) none σs w fuel u =
        z4fAux L b T0 (stoppedFn L b T0 W θ) (Function.update st q false) none σs w fuel u := by
  classical
  set stopped := stoppedFn L b T0 W θ
  have hst_eq : ∀ (u : Pos n), ¬ (u <+: q) →
      (fun δ => Function.update st q true (u ++ δ)) =
        (fun δ => Function.update st q false (u ++ δ)) := by
    intro u hnq; funext δ
    have hne : u ++ δ ≠ q := fun h => hnq ⟨δ, h⟩
    simp [Function.update, hne]
  have htf_act : ∀ (u : Pos n), ¬ (u <+: q) →
      (∀ k < u.length, ∀ s', (shortAt b T0 stopped).sub (u.take k) = some s' → 2 ≤ s'.mn) →
      tf (actT b T0 stopped (Function.update st q true)) σs none u =
        tf (actT b T0 stopped (Function.update st q false)) σs none u := by
    intro u hnq hsh_pre
    simp only [tf, tv, Bridge.occ, actT]
    cases hsu : (shortAt b T0 stopped).sub u with
    | none =>
        have hnone : ∀ st', (promAt (shortAt b T0 stopped) st').sub u = none := fun st' => by
          by_contra hsome
          obtain ⟨su', hsu'⟩ := Option.ne_none_iff_exists'.mp hsome
          have hsub_ex : ∀ {T : PTree n} (p : Pos n) (st'' : Pos n → Bool) {s' : PTree n},
              (promAt T st'').sub p = some s' → (T.sub p).isSome := by
            intro T p; induction p generalizing T with
            | nil => intro _ s' _; simp
            | cons i p ih =>
                intro st'' s' hp
                cases T with
                | leaf => simp [promAt, PTree.sub] at hp
                | node c =>
                    unfold promAt at hp
                    split_ifs at hp
                    · simp [PTree.sub] at hp
                    · rw [sub_cons] at hp ⊢; exact ih _ hp
          have := hsub_ex u st' hsu'
          simp [hsu] at this
        rw [hnone, hnone]
    | some su =>
        rw [promAt_sub u (shortAt b T0 stopped) _ su hsu hsh_pre,
          promAt_sub u (shortAt b T0 stopped) _ su hsu hsh_pre, hst_eq u hnq]
  have htf_orig : ∀ (u : Pos n), ¬ (u <+: q) →
      (∀ k < u.length, ∀ s', T0.sub (u.take k) = some s' → 2 ≤ s'.mn) →
      tf (promAt T0 (Function.update st q true)) σs none u =
        tf (promAt T0 (Function.update st q false)) σs none u := by
    intro u hnq hT0_pre
    simp only [tf, tv, Bridge.occ]
    cases hsu : T0.sub u with
    | none =>
        have hnone : ∀ st', (promAt T0 st').sub u = none := fun st' => by
          by_contra hsome
          obtain ⟨su', hsu'⟩ := Option.ne_none_iff_exists'.mp hsome
          have hsub_ex : ∀ {T : PTree n} (p : Pos n) (st'' : Pos n → Bool) {s' : PTree n},
              (promAt T st'').sub p = some s' → (T.sub p).isSome := by
            intro T p; induction p generalizing T with
            | nil => intro _ s' _; simp
            | cons i p ih =>
                intro st'' s' hp
                cases T with
                | leaf => simp [promAt, PTree.sub] at hp
                | node c =>
                    unfold promAt at hp
                    split_ifs at hp
                    · simp [PTree.sub] at hp
                    · rw [sub_cons] at hp ⊢; exact ih _ hp
          have := hsub_ex u st' hsu'
          simp [hsu] at this
        rw [hnone, hnone]
    | some su =>
        rw [promAt_sub u T0 _ su hsu hT0_pre, promAt_sub u T0 _ su hsu hT0_pre, hst_eq u hnq]
  intro fuel
  induction fuel with
  | zero =>
      intro u hnq _ hsh_pre
      simp only [z4fAux, htf_act u hnq hsh_pre]
  | succ fuel ih =>
      intro u hnq hT0_pre hsh_pre
      simp only [z4fAux]
      by_cases hreg : isRegOf L b T0 stopped u = true
      · rw [if_pos hreg, if_pos hreg, htf_orig u hnq hT0_pre]
        congr 2; congr 1
        refine fullV_congr_len L _ _ fun s hsL => ?_
        have hnq' : ¬ (u ++ s <+: q) := fun h => hnq ((List.prefix_append u s).trans h)
        obtain ⟨s0, hs0, hmn0, -, -, hsh0, hmn_sh0, -, -⟩ :=
          reg_sub_margins hL hb T0 W θ st hreg
        refine ih (u ++ s) hnq' ?_ ?_
        · intro k hk s' hs'
          by_cases hku : k < u.length
          · rw [List.take_append_of_le_length hku.le] at hs'
            exact hT0_pre k hku s' hs'
          · rw [List.take_append, List.take_of_length_le (by omega), sub_append _ _ hs0] at hs'
            have hle : (s.take (k - u.length)).length ≤ L := by
              rw [List.length_take]; omega
            have := mn_sub_le _ hs'; omega
        · intro k hk s' hs'
          by_cases hku : k < u.length
          · rw [List.take_append_of_le_length hku.le] at hs'
            exact hsh_pre k hku s' hs'
          · rw [List.take_append, List.take_of_length_le (by omega), sub_append _ _ hsh0] at hs'
            have hle : (s.take (k - u.length)).length ≤ L := by
              rw [List.length_take]; omega
            have := mn_sub_le _ hs'; omega
      · rw [if_neg hreg, if_neg hreg, htf_act u hnq hsh_pre]

/-- At an unstopped regular root `r`, both the `(Z4)` shell vector and the original `promAt T0`
shell vector lie in `Metric.ball (neut n L) (r₁ / 2)`. -/
private lemma shell_vecs_in_ball {n L b : ℕ} {lam σ r₁ : ℝ}
    (hd : 2 ≤ n + 1) (hL : 1 ≤ L) (hb : 2 ≤ b)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hσlam : σ ≤ 4 * lam)
    (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop)
    (θ : Pos n → ℝ) (hθ : ThOK θ) (st σs : Pos n → Bool) (w : ℂ)
    (hw_width : 2 * |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r₁ / 4)
    (hsand_rad : ∀ y ∈ SCAng.sandI (n + 1) b, ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r₁ / 4)
    (hZ5_est : ∀ v ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ v →
      ‖z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) st none
          σs w v - (tf (promAt T0 st) σs none v : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter
              (fun y => v <+: y),
            dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)))
    {r : Pos n}
    (hr : isRegOf L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) r =
      true) :
    (fun s : ShellIx n L =>
        z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          st none σs w (r ++ s.1)) ∈ Metric.ball (neut n L) (r₁ / 2) ∧
    (fun s : ShellIx n L => (tf (promAt T0 st) σs none (r ++ s.1) : ℂ)) ∈
      Metric.ball (neut n L) (r₁ / 2) := by
  classical
  set W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
  set stopped := stoppedFn L b T0 W θ
  set S := stopSet L b T0 W θ
  have hr1_pos : 0 < r₁ := by
    have h0 : (0 : ℝ) ≤ 2 * |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| :=
      by positivity
    linarith
  have hsp : ∀ p, 0 ≤ sp σs p ∧ sp σs p ≤ 1 := fun p => by
    unfold sp bv; split_ifs <;> norm_num
  obtain ⟨s0, hs0, hmn0, hprom0, hmn_p0, hsh0, hmn_sh0, hact0, hmn_act0⟩ :=
    reg_sub_margins hL hb T0 W θ st hr
  have horig_sand : ∀ s : ShellIx n L, tf (promAt T0 st) σs none (r ++ s.1) ∈ SCAng.sandI (n + 1) b := by
    intro s
    obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := promAt s0 (fun δ => st (r ++ δ))) s.1 (by
      rw [s.2]; omega)
    have hsub : (promAt T0 st).sub (r ++ s.1) = some sv := by
      rw [sub_append _ _ hprom0]; exact hsv
    have hnb : NoPinBelow b sv := (noPinBelow_iff b sv).mpr (by rw [s.2] at hmsv; omega)
    have hcrit := Bridge.isCritOccTree_of_noPinBelow hd hnb (fun δ => hsp (r ++ s.1 ++ δ))
    have hmem := SCAng.sand_mem hd (by omega : 1 ≤ b) hcrit
    have heq : tf (promAt T0 st) σs none (r ++ s.1) = Bridge.occ sv (fun δ => sp σs (r ++ s.1 ++ δ)) [] := by
      simp [tf, tv, Bridge.occ, hsub]
    rwa [heq]
  have hact_sand : ∀ s : ShellIx n L,
      tf (actT b T0 stopped st) σs none (r ++ s.1) ∈ SCAng.sandI (n + 1) b := by
    intro s
    obtain ⟨sv, hsv, hmsv⟩ :=
      sub_of_le_mn (t := promAt (shortAt b s0 (fun δ => stoppedFn L b T0 W θ (r ++ δ)))
        (fun δ => st (r ++ δ)))
        s.1 (by rw [s.2]; omega)
    have hsub : (actT b T0 stopped st).sub (r ++ s.1) = some sv := by
      rw [sub_append _ _ hact0]; exact hsv
    have hnb : NoPinBelow b sv := (noPinBelow_iff b sv).mpr (by rw [s.2] at hmsv; omega)
    have hcrit := Bridge.isCritOccTree_of_noPinBelow hd hnb (fun δ => hsp (r ++ s.1 ++ δ))
    have hmem := SCAng.sand_mem hd (by omega : 1 ≤ b) hcrit
    have heq : tf (actT b T0 stopped st) σs none (r ++ s.1) =
        Bridge.occ sv (fun δ => sp σs (r ++ s.1 ++ δ)) [] := by
      simp [tf, tv, Bridge.occ, hsub]
    rwa [heq]
  constructor
  · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by linarith)]
    intro s
    show ‖z4f L b T0 stopped st none σs w (r ++ s.1) - ((pN n : ℝ) : ℂ)‖ < r₁ / 2
    by_cases hu_reg : r ++ s.1 ∈ regRootsT0 L b T0
    · have hu_reach : isReached L b T0 W θ (r ++ s.1) :=
        isReached_shell_child hL T0 W θ hr s.2 hu_reg
      have hdiff := hZ5_est (r ++ s.1) hu_reg hu_reach
      have hsum_le : ∑ y ∈ S.filter (fun y => r ++ s.1 <+: y),
          dpow n ((1 - σ / 4) * ((y.length - (r ++ s.1).length : ℕ) : ℝ)) ≤ 2 := by
        refine (Finset.sum_le_sum fun y _ => ?_).trans
          (z3_sum_le_two hd hlam0 hlam1 T0 Ostar mult isWit θ hθ hu_reg hu_reach)
        apply dpow_anti hd
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have hdiff_lt : ‖z4f L b T0 stopped st none σs w (r ++ s.1) -
          (tf (promAt T0 st) σs none (r ++ s.1) : ℂ)‖ < r₁ / 4 := by
        calc ‖z4f L b T0 stopped st none σs w (r ++ s.1) -
                (tf (promAt T0 st) σs none (r ++ s.1) : ℂ)‖
            ≤ |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| * 2 :=
              hdiff.trans (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _))
          _ < r₁ / 4 := by linarith
      have horig_lt := hsand_rad _ (horig_sand s)
      calc ‖z4f L b T0 stopped st none σs w (r ++ s.1) - ((pN n : ℝ) : ℂ)‖
          = ‖(z4f L b T0 stopped st none σs w (r ++ s.1) -
              (tf (promAt T0 st) σs none (r ++ s.1) : ℂ)) +
              ((tf (promAt T0 st) σs none (r ++ s.1) : ℂ) - ((pN n : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ ‖z4f L b T0 stopped st none σs w (r ++ s.1) -
              (tf (promAt T0 st) σs none (r ++ s.1) : ℂ)‖ +
            ‖((tf (promAt T0 st) σs none (r ++ s.1) : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ :=
              norm_add_le _ _
        _ < r₁ / 4 + r₁ / 4 := add_lt_add hdiff_lt horig_lt
        _ = r₁ / 2 := by ring
    · have hnotreg : isRegOf L b T0 stopped (r ++ s.1) = false :=
        Bool.eq_false_iff.mpr fun h => hu_reg ((isRegOf_stopped_iff T0 W θ _).mp h).1
      have hz4_eq : z4f L b T0 stopped st none σs w (r ++ s.1) =
          (tf (actT b T0 stopped st) σs none (r ++ s.1) : ℂ) := by
        simp [z4f, z4fAux, hnotreg]
      rw [hz4_eq]
      exact (hsand_rad _ (hact_sand s)).trans (by linarith)
  · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by linarith)]
    intro s
    exact (hsand_rad _ (horig_sand s)).trans (by linarith)

/-- Piece-root decomposition of a node `z ∈ nodes T0` in `T0`. -/
private lemma piece_decomp_T0 {n L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} (hbal : Balanced 4 T0)
    {z : Pos n} (hz : z ∈ nodes T0) :
    ∃ k : ℕ, k * L ≤ z.length ∧
      (∀ j < k, z.take (j * L) ∈ regRootsT0 L b T0) ∧
      ((z.take (k * L) ∈ regRootsT0 L b T0 ∧ z.length < (k + 1) * L) ∨
        ((z.take (k * L), PieceKind.last) ∈ SC.Phi.Layout2.layoutT0 L b T0 ∧
          z.length - k * L < Blast L b)) := by
  have haux : ∀ m : ℕ, ∀ k : ℕ, k * L ≤ z.length → z.length - k * L ≤ m →
      (∀ j < k, z.take (j * L) ∈ regRootsT0 L b T0) →
      (∃ kind, (z.take (k * L), kind) ∈ SC.Phi.Layout2.layoutT0 L b T0) →
      ∃ k' : ℕ, k' * L ≤ z.length ∧
        (∀ j < k', z.take (j * L) ∈ regRootsT0 L b T0) ∧
        ((z.take (k' * L) ∈ regRootsT0 L b T0 ∧ z.length < (k' + 1) * L) ∨
          ((z.take (k' * L), PieceKind.last) ∈ SC.Phi.Layout2.layoutT0 L b T0 ∧
            z.length - k' * L < Blast L b)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk hm hprev ⟨kind, hkind⟩
      obtain ⟨-, ⟨sk, hsk, -⟩, hkl, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hkind
      rcases hkl with rfl | rfl
      · have hk_reg : z.take (k * L) ∈ regRootsT0 L b T0 :=
          (mem_regRootsT0_iff T0 _).mpr hkind
        by_cases hlt : z.length < (k + 1) * L
        · exact ⟨k, hk, hprev, Or.inl ⟨hk_reg, hlt⟩⟩
        · have hle : (k + 1) * L ≤ z.length := by omega
          set s := (z.take ((k + 1) * L)).drop (k * L)
          have hsL : s.length = L := by
            simp only [s, List.length_drop, List.length_take, min_eq_left hle]
            have : (k + 1) * L = k * L + L := by ring
            omega
          have hcat : z.take (k * L) ++ s = z.take ((k + 1) * L) := by
            simp only [s]
            have h1 : k * L ≤ (k + 1) * L := Nat.mul_le_mul_right L (by omega)
            have h2 : (z.take ((k + 1) * L)).take (k * L) = z.take (k * L) := by
              rw [List.take_take, min_eq_left h1]
            conv_rhs => rw [← List.take_append_drop (k * L) (z.take ((k + 1) * L)), h2]
          obtain ⟨kind', hkind'⟩ := layoutT0_child_mem hL T0.mx T0 le_rfl hkind hsL
          rw [hcat] at hkind'
          have hkL_eq : (k + 1) * L = k * L + L := Nat.succ_mul k L
          refine ih (z.length - (k + 1) * L) (by omega)
            (k + 1) hle le_rfl (fun j hj => ?_) ⟨kind', hkind'⟩
          by_cases hjk : j < k
          · exact hprev j hjk
          · have : j = k := by omega
            subst this; exact hk_reg
      · have hmx_le : sk.mx ≤ Blast L b := layoutT0_last_mx_le hL hbal hkind hsk
        have hz_sub : z.drop (k * L) ∈ nodes sk := by
          obtain ⟨cz, hcz⟩ := (mem_nodes_iff_sub T0 z).mp hz
          rw [mem_nodes_iff_sub]
          refine ⟨cz, ?_⟩
          rw [← sub_append (z.take (k * L)) (z.drop (k * L)) hsk, List.take_append_drop]
          exact hcz
        have hdrop_lt : (z.drop (k * L)).length < sk.mx := length_lt_mx_of_mem_nodes hz_sub
        rw [List.length_drop] at hdrop_lt
        exact ⟨k, hk, hprev, Or.inr ⟨hkind, lt_of_lt_of_le hdrop_lt hmx_le⟩⟩
  refine haux z.length 0 (by simp) (by simp) (fun j hj => by omega) ?_
  rw [Nat.zero_mul, List.take_zero]
  by_cases hreg0 : L + b + 2 ≤ T0.mn
  · refine ⟨.regular, ?_⟩; rw [layoutT0_unfold hL, if_pos hreg0]; exact List.mem_cons_self
  · refine ⟨.last, ?_⟩; rw [layoutT0_unfold hL, if_neg hreg0]; exact List.mem_singleton_self _

/-- Piece-root decomposition of a node `z ∈ nodes (shortAt b T0 stopped)` in `shortAt`. -/
private lemma piece_decomp_short {n L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {T0 : PTree n}
    (hbal : Balanced 4 T0) (W θ : Pos n → ℝ) {z : Pos n}
    (hz : z ∈ nodes (shortAt b T0 (stoppedFn L b T0 W θ))) :
    ∃ k : ℕ, k * L ≤ z.length ∧
      (∀ j < k, isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (j * L)) = true) ∧
      ((isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (k * L)) = true ∧ z.length < (k + 1) * L) ∨
        (isRegOf L b T0 (stoppedFn L b T0 W θ) (z.take (k * L)) = false ∧
          ∃ sk, (shortAt b T0 (stoppedFn L b T0 W θ)).sub (z.take (k * L)) = some sk ∧
            sk.mx ≤ Blast L b ∧ z.length - k * L < Blast L b)) := by
  classical
  set S := stopSet L b T0 W θ
  set stopped := stoppedFn L b T0 W θ
  have hz0 : z ∈ nodes T0 := nodes_shortAt_subset b T0 stopped hz
  obtain ⟨k0, hk0_le, hk0_prev, hk0_end⟩ := piece_decomp_T0 hL hbal hz0
  by_cases hhit : ∃ j ≤ k0, z.take (j * L) ∈ S
  · set A := (range (k0 + 1)).filter (fun j => z.take (j * L) ∈ S)
    have hAne : A.Nonempty := by
      obtain ⟨j, hj, hjS⟩ := hhit
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjS⟩⟩
    let k := A.min' hAne
    have hkA : k ∈ A := Finset.min'_mem A hAne
    have hk_le_k0 : k ≤ k0 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hkA).1; omega
    have hkS : z.take (k * L) ∈ S := (Finset.mem_filter.mp hkA).2
    have hk_len : k * L ≤ z.length :=
      le_trans (Nat.mul_le_mul_right L hk_le_k0) hk0_le
    have hk_prev : ∀ j < k, isRegOf L b T0 stopped (z.take (j * L)) = true := by
      intro j hj
      have hj_reg : z.take (j * L) ∈ regRootsT0 L b T0 := hk0_prev j (lt_of_lt_of_le hj hk_le_k0)
      rw [isRegOf_stopped_iff]
      refine ⟨hj_reg, fun y hyS hpref => ?_⟩
      obtain ⟨⟨cy, hcy⟩, -, -, -⟩ :=
        mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 y).mp (Finset.mem_filter.mp hyS).1)
      have hjL_le : j * L ≤ z.length :=
        le_trans (Nat.mul_le_mul_right L (by omega)) hk0_le
      have hy_le : y.length ≤ j * L := by
        have := hpref.length_le; rwa [List.length_take_of_le hjL_le] at this
      have hcy_le : cy ≤ j :=
        Nat.le_of_mul_le_mul_left (by rw [← hcy, mul_comm L j]; exact hy_le) (by omega)
      have hy_eq : y = z.take (cy * L) := by
        have hpref_z : y <+: z := hpref.trans (List.take_prefix _ _)
        obtain ⟨t, ht⟩ := hpref_z
        have h1 : (y ++ t).take (cy * L) = y := by
          rw [show cy * L = y.length by rw [hcy]; ring, List.take_left]
        rw [← h1, ht]
      have hcyA : cy ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hy_eq ▸ hyS⟩
      have := Finset.min'_le A cy hcyA
      omega
    have hk_notreg : isRegOf L b T0 stopped (z.take (k * L)) = false :=
      Bool.eq_false_iff.mpr fun h =>
        ((isRegOf_stopped_iff T0 W θ _).mp h).2 _ hkS List.prefix_rfl
    obtain ⟨-, ⟨sk0, hsk0, hiff0⟩, -, -⟩ :=
      mem_layoutT0_props hL T0.mx T0 le_rfl
        ((mem_regRootsT0_iff T0 _).mp (Finset.mem_filter.mp hkS).1)
    have hmn_sk0 : L + b + 2 ≤ sk0.mn := hiff0.mp rfl
    have hns_pre : ∀ i < (z.take (k * L)).length, stopped ((z.take (k * L)).take i) = false := by
      intro i hi
      refine Bool.eq_false_iff.mpr fun h => ?_
      have hyS : (z.take (k * L)).take i ∈ S := by simpa [stopped, stoppedFn, S] using h
      have hne : (z.take (k * L)).take i ≠ z.take (k * L) := fun heq => by
        have := congrArg List.length heq
        rw [List.length_take_of_le hi.le] at this; omega
      exact stopSet_antichain T0 W θ hyS hkS hne (List.take_prefix _ _)
    have hsh_k := shortAt_sub b (z.take (k * L)) T0 stopped sk0 hsk0 hns_pre
    obtain ⟨c0, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ sk0.mn)
    have hst_k : stopped (z.take (k * L)) = true := decide_eq_true hkS
    have hshort_eq : shortAt b (.node c0) (fun δ => stopped (z.take (k * L) ++ δ)) =
        cap (b + 1) (.node c0) := by
      simp [shortAt, hst_k]
    rw [hshort_eq] at hsh_k
    have hmx_cap : (cap (b + 1) (.node c0)).mx ≤ Blast L b := by
      have := mx_cap_le (.node c0) (b + 1); unfold Blast; omega
    have hz_sub : z.drop (k * L) ∈ nodes (cap (b + 1) (.node c0)) := by
      obtain ⟨cz, hcz⟩ := (mem_nodes_iff_sub _ z).mp hz
      rw [mem_nodes_iff_sub]
      refine ⟨cz, ?_⟩
      rw [← sub_append (z.take (k * L)) (z.drop (k * L)) hsh_k, List.take_append_drop]
      exact hcz
    have hdrop_lt : (z.drop (k * L)).length < (cap (b + 1) (.node c0)).mx :=
      length_lt_mx_of_mem_nodes hz_sub
    rw [List.length_drop] at hdrop_lt
    exact ⟨k, hk_len, hk_prev, Or.inr ⟨hk_notreg, cap (b + 1) (.node c0), hsh_k, hmx_cap,
      lt_of_lt_of_le hdrop_lt hmx_cap⟩⟩
  · push Not at hhit
    have hnoS_k0 : ∀ y ∈ S, ¬ (y <+: z.take (k0 * L)) := by
      intro y hyS hpref
      obtain ⟨⟨cy, hcy⟩, -, -, -⟩ :=
        mem_layoutT0_props hL T0.mx T0 le_rfl
          ((mem_regRootsT0_iff T0 y).mp (Finset.mem_filter.mp hyS).1)
      have hy_le : y.length ≤ k0 * L := by
        have := hpref.length_le; rwa [List.length_take_of_le hk0_le] at this
      have hcy_le : cy ≤ k0 :=
        Nat.le_of_mul_le_mul_left (by rw [← hcy, mul_comm L k0]; exact hy_le) (by omega)
      have hy_eq : y = z.take (cy * L) := by
        have hpref_z : y <+: z := hpref.trans (List.take_prefix _ _)
        obtain ⟨t, ht⟩ := hpref_z
        have h1 : (y ++ t).take (cy * L) = y := by
          rw [show cy * L = y.length by rw [hcy]; ring, List.take_left]
        rw [← h1, ht]
      exact hhit cy hcy_le (hy_eq ▸ hyS)
    have hk0_prev' : ∀ j < k0, isRegOf L b T0 stopped (z.take (j * L)) = true := by
      intro j hj
      rw [isRegOf_stopped_iff]
      refine ⟨hk0_prev j hj, fun y hyS hpref => ?_⟩
      exact hnoS_k0 y hyS (hpref.trans (by
        have h1 : j * L ≤ k0 * L := Nat.mul_le_mul_right L hj.le
        have : z.take (j * L) = (z.take (k0 * L)).take (j * L) := by
          rw [List.take_take, min_eq_left h1]
        rw [this]; exact List.take_prefix _ _))
    rcases hk0_end with ⟨hreg, hlt⟩ | ⟨hlast, hdrop_lt⟩
    · refine ⟨k0, hk0_le, hk0_prev', Or.inl ⟨?_, hlt⟩⟩
      exact (isRegOf_stopped_iff T0 W θ _).mpr ⟨hreg, hnoS_k0⟩
    · have hnotreg : isRegOf L b T0 stopped (z.take (k0 * L)) = false := by
        refine Bool.eq_false_iff.mpr fun h => ?_
        have hreg := ((isRegOf_stopped_iff T0 W θ _).mp h).1
        exact layoutT0_last_no_reg_below hL T0 hlast hreg List.prefix_rfl
      obtain ⟨sk, hsk, hshk, -, -⟩ := last_piece_agree hL hb T0 W θ (fun _ => false) hlast hnoS_k0
      have hmx_le : sk.mx ≤ Blast L b := layoutT0_last_mx_le hL hbal hlast hsk
      exact ⟨k0, hk0_le, hk0_prev', Or.inr ⟨hnotreg, sk, hshk, hmx_le, hdrop_lt⟩⟩

/-! ## Section 6: Single-block and final-piece estimates -/

/-- Uniform bound on `‖∇_q z4f u‖ + ‖∇_q f^0 u‖` at a shell child `u = r ++ s` of an unstopped
regular root `r`, when `u <+: q` and `q ∈ leaves (shortAt b T0 stopped)`. -/
private lemma shell_nablaQ_first_bound {n L b : ℕ} {lam σ C_Z7 : ℝ}
    (hd : 2 ≤ n + 1) (hL : 1 ≤ L) (hb : 2 ≤ b) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hCZ7 : 0 ≤ C_Z7) {T0 : PTree n} (hbal : Balanced 4 T0)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ)
    (st σs : Pos n → Bool) (w : ℂ) {q : Pos n}
    (hq : q ∈ leaves (shortAt b T0 (stoppedFn L b T0
      (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)))
    (hZ7_first : ∀ v ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ v → v <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0
          (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) st' none σs w v) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs none v : ℂ)) st q‖ ≤
          C_Z7 * dpow n ((1 - σ) * (unionLenFrom v [q] : ℝ)))
    {r : Pos n} (s : ShellIx n L)
    (hr : isRegOf L b T0 (stoppedFn L b T0
      (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) r = true)
    (huq : r ++ s.1 <+: q) :
    ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0
        (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) st' none σs w (r ++ s.1)) st q‖ +
      ‖nablaQ (fun st' => (tf (promAt T0 st') σs none (r ++ s.1) : ℂ)) st q‖ ≤
        max C_Z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
          dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) := by
  classical
  set W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
  set stopped := stoppedFn L b T0 W θ
  set u := r ++ s.1
  have hu_len : u.length = r.length + L := by simp [u, s.2]
  by_cases hu_reg : u ∈ regRootsT0 L b T0
  · have hu_reach : isReached L b T0 W θ u := isReached_shell_child hL T0 W θ hr s.2 hu_reg
    have h1 := hZ7_first u hu_reg hu_reach huq
    rw [unionLenFrom_singleton, hu_len] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (dpow_nonneg _))
  · have hr_reg : (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 :=
      (mem_regRootsT0_iff T0 r).mp ((isRegOf_stopped_iff T0 W θ r).mp hr).1
    obtain ⟨kind, hkind⟩ := layoutT0_child_mem hL T0.mx T0 le_rfl hr_reg s.2
    obtain ⟨-, ⟨su, hsu, -⟩, hkl, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hkind
    have hu_last : (u, PieceKind.last) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
      rcases hkl with rfl | rfl
      · exact absurd ((mem_regRootsT0_iff T0 u).mpr hkind) hu_reg
      · exact hkind
    have hmx_su : su.mx ≤ Blast L b := layoutT0_last_mx_le hL hbal hu_last hsu
    have hnoS_u : ∀ y ∈ stopSet L b T0 W θ, ¬ (y <+: u) := by
      intro y hyS hyu
      obtain ⟨⟨cy, hcy⟩, -, -, -⟩ :=
        mem_layoutT0_props hL T0.mx T0 le_rfl
          ((mem_regRootsT0_iff T0 y).mp (Finset.mem_filter.mp hyS).1)
      obtain ⟨⟨cr, hcr⟩, -, -, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hr_reg
      have hyle : y.length ≤ u.length := hyu.length_le
      have hy_ne : y ≠ u := fun h => hu_reg (h ▸ (Finset.mem_filter.mp hyS).1)
      have hylt : y.length < u.length := by
        obtain ⟨t, ht⟩ := hyu
        have htne : t ≠ [] := fun h0 => hy_ne (by simpa [h0] using ht)
        have := List.length_pos_iff.mpr htne
        rw [← ht, List.length_append]; omega
      have hyle_r : y.length ≤ r.length := by
        rw [hu_len, hcr, hcy] at hylt
        have : L * cy < L * (cr + 1) := by linarith
        have := Nat.lt_of_mul_lt_mul_left this
        rw [hcy, hcr]; exact Nat.mul_le_mul_left L (by omega)
      have hyr : y <+: r := by
        obtain ⟨t, ht⟩ := hyu
        have htake := congrArg (List.take y.length) ht
        rw [List.take_left, List.take_append_of_le_length hyle_r] at htake
        rw [htake]; exact List.take_prefix _ _
      exact ((isRegOf_stopped_iff T0 W θ r).mp hr).2 y hyS hyr
    obtain ⟨su', hsu', hsh_u, -, -⟩ := last_piece_agree hL hb T0 W θ st hu_last hnoS_u
    rw [hsu] at hsu'; cases hsu'
    have hq_leaf_su : q.drop u.length ∈ leaves su := by
      rw [mem_leaves_iff_sub] at hq ⊢
      rw [← sub_append u (q.drop u.length) hsh_u]
      have : u ++ q.drop u.length = q := by
        obtain ⟨t, rfl⟩ := huq; simp
      rwa [this]
    have hq_diff : q.length - (r.length + L) ≤ Blast L b := by
      have h1 := length_le_mx_of_mem_leaves hq_leaf_su
      rw [List.length_drop, hu_len] at h1; omega
    have hnotreg : isRegOf L b T0 stopped u = false :=
      Bool.eq_false_iff.mpr fun h => hu_reg ((isRegOf_stopped_iff T0 W θ u).mp h).1
    have hsp : ∀ p, 0 ≤ sp σs p ∧ sp σs p ≤ 1 := fun p => by
      unfold sp bv; split_ifs <;> norm_num
    have hnorm_z4 : ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w u) st q‖ ≤ 1 := by
      dsimp only [nablaQ]
      have heq : ∀ st', z4f L b T0 stopped st' none σs w u = (tf (actT b T0 stopped st') σs none u : ℂ) :=
        fun st' => by simp [z4f, z4fAux, hnotreg]
      rw [heq, heq, ← Complex.ofReal_sub, Complex.norm_real]
      have h1 := Bridge.occ_mem hd (actT b T0 stopped (Function.update st q true)) hsp u
      have h0 := Bridge.occ_mem hd (actT b T0 stopped (Function.update st q false)) hsp u
      simp only [tf, tv, Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]
    have hnorm_f0 : ‖nablaQ (fun st' => (tf (promAt T0 st') σs none u : ℂ)) st q‖ ≤ 1 := by
      dsimp only [nablaQ]
      rw [← Complex.ofReal_sub, Complex.norm_real]
      have h1 := Bridge.occ_mem hd (promAt T0 (Function.update st q true)) hsp u
      have h0 := Bridge.occ_mem hd (promAt T0 (Function.update st q false)) hsp u
      simp only [tf, tv, Real.norm_eq_abs, abs_le]; constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]
    have hdp_ge : 1 ≤ ((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
        dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) := by
      have h1 := dpow_shift (n := n) hd (α := 1 - σ) (by linarith)
        (a := q.length - (r.length + L)) (b := 0) (c := Blast L b) (by omega)
      simp only [Nat.cast_zero, mul_zero, dpow_zero] at h1
      have hpow_le : ((n + 1 : ℕ) : ℝ) ^ ((1 - σ) * (Blast L b : ℝ)) ≤
          ((n + 1 : ℕ) : ℝ) ^ (Blast L b) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (d_gt_one hd).le
          (by nlinarith [Nat.cast_nonneg (α := ℝ) (Blast L b)])
      exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (dpow_nonneg _))
    calc ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w u) st q‖ +
            ‖nablaQ (fun st' => (tf (promAt T0 st') σs none u : ℂ)) st q‖
        ≤ 2 := by linarith
      _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (Blast L b) *
            dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))) := by linarith
      _ = (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
            dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) := by ring
      _ ≤ max C_Z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
            dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (dpow_nonneg _)

/-- Bound on `‖x - x0‖` at an unstopped regular root `r` from `(Z5)`. -/
private lemma shell_diff_bound {n L b : ℕ} {lam σ : ℝ}
    (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ)
    (st σs : Pos n → Bool) (w : ℂ)
    (hZ5_est : ∀ v ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ v →
      ‖z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) st none
          σs w v - (tf (promAt T0 st) σs none v : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter
              (fun y => v <+: y),
            dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)))
    {r : Pos n}
    (hr : isRegOf L b T0 (stoppedFn L b T0
      (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) r = true) :
    ‖(fun s : ShellIx n L =>
        z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          st none σs w (r ++ s.1)) -
      (fun s : ShellIx n L => (tf (promAt T0 st) σs none (r ++ s.1) : ℂ))‖ ≤
      |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
        ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter
            (fun y => r <+: y),
          dpow n ((1 - σ / 4) * ((y.length - (r.length + L) : ℕ) : ℝ)) := by
  classical
  set W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
  set stopped := stoppedFn L b T0 W θ
  set S := stopSet L b T0 W θ
  set bw := |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0|
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))]
  intro s
  show ‖z4f L b T0 stopped st none σs w (r ++ s.1) - (tf (promAt T0 st) σs none (r ++ s.1) : ℂ)‖ ≤ _
  by_cases hu_reg : r ++ s.1 ∈ regRootsT0 L b T0
  · have hu_reach := isReached_shell_child hL T0 W θ hr s.2 hu_reg
    have h1 := hZ5_est (r ++ s.1) hu_reg hu_reach
    have hlen : (r ++ s.1).length = r.length + L := by simp [s.2]
    rw [hlen] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dpow_nonneg _)
    intro y hy
    obtain ⟨hyS, huy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyS, (List.prefix_append r s.1).trans huy⟩
  · have hr_reg : (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 :=
      (mem_regRootsT0_iff T0 r).mp ((isRegOf_stopped_iff T0 W θ r).mp hr).1
    obtain ⟨kind, hkind⟩ := layoutT0_child_mem hL T0.mx T0 le_rfl hr_reg s.2
    obtain ⟨-, -, hkl, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hkind
    have hu_last : (r ++ s.1, PieceKind.last) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
      rcases hkl with rfl | rfl
      · exact absurd ((mem_regRootsT0_iff T0 _).mpr hkind) hu_reg
      · exact hkind
    have hnoS_u : ∀ y ∈ S, ¬ (y <+: r ++ s.1) := by
      intro y hyS hyu
      obtain ⟨⟨cy, hcy⟩, -, -, -⟩ :=
        mem_layoutT0_props hL T0.mx T0 le_rfl
          ((mem_regRootsT0_iff T0 y).mp (Finset.mem_filter.mp hyS).1)
      obtain ⟨⟨cr, hcr⟩, -, -, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hr_reg
      have hy_ne : y ≠ r ++ s.1 := fun h => hu_reg (h ▸ (Finset.mem_filter.mp hyS).1)
      have hylt : y.length < r.length + L := by
        obtain ⟨t, ht⟩ := hyu
        have htne : t ≠ [] := fun h0 => hy_ne (by simpa [h0] using ht)
        have htp := List.length_pos_iff.mpr htne
        have hlen_u : (r ++ s.1).length = r.length + L := by simp [s.2]
        have hlen_y : y.length + t.length = r.length + L := by
          rw [← hlen_u, ← ht, List.length_append]
        omega
      have hyle_r : y.length ≤ r.length := by
        rw [hcr, hcy] at hylt
        have : L * cy < L * (cr + 1) := by linarith
        have := Nat.lt_of_mul_lt_mul_left this
        rw [hcy, hcr]; exact Nat.mul_le_mul_left L (by omega)
      have hyr : y <+: r := by
        obtain ⟨t, ht⟩ := hyu
        have htake := congrArg (List.take y.length) ht
        rw [List.take_left, List.take_append_of_le_length hyle_r] at htake
        rw [htake]; exact List.take_prefix _ _
      exact ((isRegOf_stopped_iff T0 W θ r).mp hr).2 y hyS hyr
    obtain ⟨su, -, -, hact_u, hprom_u⟩ := last_piece_agree hL hb T0 W θ st hu_last hnoS_u
    have hnotreg : isRegOf L b T0 stopped (r ++ s.1) = false :=
      Bool.eq_false_iff.mpr fun h => hu_reg ((isRegOf_stopped_iff T0 W θ _).mp h).1
    have hz4_eq : z4f L b T0 stopped st none σs w (r ++ s.1) =
        (tf (promAt T0 st) σs none (r ++ s.1) : ℂ) := by
      simp only [z4f, z4fAux, hnotreg, Bool.false_eq_true, ↓reduceIte, tf, tv, Bridge.occ, stopped,
        hact_u, hprom_u]
    rw [hz4_eq, sub_self, norm_zero]
    exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => dpow_nonneg _)

/-- Bound on `‖x^1 - x^0‖ + ‖x0^1 - x0^0‖` at an unstopped regular root `r`. -/
private lemma shell_nablaQ_vec_bound {n L b : ℕ} {lam σ C_Z7 : ℝ}
    (hd : 2 ≤ n + 1) (hL : 1 ≤ L) (hb : 2 ≤ b) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hCZ7 : 0 ≤ C_Z7) {T0 : PTree n} (hbal : Balanced 4 T0)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ)
    (st σs : Pos n → Bool) (w : ℂ) {q : Pos n}
    (hq : q ∈ leaves (shortAt b T0 (stoppedFn L b T0
      (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)))
    (hZ7_first : ∀ v ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ v → v <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0
          (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) st' none σs w v) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs none v : ℂ)) st q‖ ≤
          C_Z7 * dpow n ((1 - σ) * (unionLenFrom v [q] : ℝ)))
    {r : Pos n}
    (hr : isRegOf L b T0 (stoppedFn L b T0
      (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) r = true) :
    let stopped := stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ
    let x1 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped (Function.update st q true) none σs w (r ++ s.1)
    let x0 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped (Function.update st q false) none σs w (r ++ s.1)
    let y1 : ShellIx n L → ℂ := fun s => (tf (promAt T0 (Function.update st q true)) σs none (r ++ s.1) : ℂ)
    let y0 : ShellIx n L → ℂ := fun s => (tf (promAt T0 (Function.update st q false)) σs none (r ++ s.1) : ℂ)
    ‖x1 - x0‖ + ‖y1 - y0‖ ≤
      if r <+: q then
        2 * max C_Z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
          dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))
      else 0 := by
  classical
  set W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
  set stopped := stoppedFn L b T0 W θ
  intro stopped' x1 x0 y1 y0
  obtain ⟨hT0_pre, -, hsh_pre⟩ := reg_strict_prefix_mn hL hb T0 W θ hr
  obtain ⟨s0, hs0, hmn0, -, -, hsh0, hmn_sh0, -, -⟩ := reg_sub_margins hL hb T0 W θ st hr
  have hu_pre : ∀ (s : ShellIx n L),
      (∀ k < (r ++ s.1).length, ∀ s', T0.sub ((r ++ s.1).take k) = some s' → 2 ≤ s'.mn) ∧
      (∀ k < (r ++ s.1).length, ∀ s', (shortAt b T0 stopped).sub ((r ++ s.1).take k) = some s' →
        2 ≤ s'.mn) := by
    intro s
    constructor
    · intro k hk s' hs'
      by_cases hkr : k < r.length
      · rw [List.take_append_of_le_length hkr.le] at hs'
        exact hT0_pre k hkr s' hs'
      · rw [List.take_append, List.take_of_length_le (by omega), sub_append _ _ hs0] at hs'
        have hle : (s.1.take (k - r.length)).length ≤ L := by rw [List.length_take, s.2]; omega
        have := mn_sub_le _ hs'; omega
    · intro k hk s' hs'
      by_cases hkr : k < r.length
      · rw [List.take_append_of_le_length hkr.le] at hs'
        exact hsh_pre k hkr s' hs'
      · rw [List.take_append, List.take_of_length_le (by omega), sub_append _ _ hsh0] at hs'
        have hle : (s.1.take (k - r.length)).length ≤ L := by rw [List.length_take, s.2]; omega
        have := mn_sub_le _ hs'; omega
  have hzero_of_not_pref : ∀ (s : ShellIx n L), ¬ (r ++ s.1 <+: q) →
      x1 s = x0 s ∧ y1 s = y0 s := by
    intro s hnq
    obtain ⟨h1, h2⟩ := hu_pre s
    refine ⟨z4fAux_eq_of_not_prefix hL hb T0 W θ st σs w q (T0.mx + 1) (r ++ s.1) hnq h1 h2, ?_⟩
    show (tf (promAt T0 (Function.update st q true)) σs none (r ++ s.1) : ℂ) =
      (tf (promAt T0 (Function.update st q false)) σs none (r ++ s.1) : ℂ)
    congr 1
    simp only [tf, tv, Bridge.occ]
    obtain ⟨sv, hsv, -⟩ := sub_of_le_mn (t := s0) s.1 (by rw [s.2]; omega)
    have hsub : T0.sub (r ++ s.1) = some sv := by rw [sub_append _ _ hs0]; exact hsv
    rw [promAt_sub (r ++ s.1) T0 _ sv hsub h1, promAt_sub (r ++ s.1) T0 _ sv hsub h1]
    have hfun : (fun δ => Function.update st q true (r ++ s.1 ++ δ)) =
        (fun δ => Function.update st q false (r ++ s.1 ++ δ)) := by
      funext δ; have hne : r ++ (s.1 ++ δ) ≠ q := fun h => hnq ⟨δ, by rwa [List.append_assoc]⟩
      simp [Function.update, hne]
    rw [hfun]
  by_cases hrq : r <+: q
  · rw [if_pos hrq]
    set B := max C_Z7 (2 * ((n + 1 : ℕ) : ℝ) ^ (Blast L b)) *
      dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))
    have hB0 : 0 ≤ B := mul_nonneg (le_trans hCZ7 (le_max_left _ _)) (dpow_nonneg _)
    have hx_le : ‖x1 - x0‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB0]
      intro s
      by_cases huq : r ++ s.1 <+: q
      · have h := shell_nablaQ_first_bound hd hL hb hσ0 hσ1 hCZ7 hbal Ostar mult isWit θ st σs w
          hq hZ7_first s hr huq
        have hnn : 0 ≤ ‖nablaQ (fun st' => (tf (promAt T0 st') σs none (r ++ s.1) : ℂ)) st q‖ :=
          norm_nonneg _
        simpa [x1, x0, nablaQ, B] using le_trans (le_add_of_nonneg_right hnn) h
      · rw [Pi.sub_apply, (hzero_of_not_pref s huq).1, sub_self, norm_zero]
        exact hB0
    have hy_le : ‖y1 - y0‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB0]
      intro s
      by_cases huq : r ++ s.1 <+: q
      · have h := shell_nablaQ_first_bound hd hL hb hσ0 hσ1 hCZ7 hbal Ostar mult isWit θ st σs w
          hq hZ7_first s hr huq
        have hnn : 0 ≤ ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w (r ++ s.1)) st q‖ :=
          norm_nonneg _
        simpa [y1, y0, nablaQ, B] using le_trans (le_add_of_nonneg_left hnn) h
      · rw [Pi.sub_apply, (hzero_of_not_pref s huq).2, sub_self, norm_zero]
        exact hB0
    linarith
  · rw [if_neg hrq]
    have hx0 : x1 - x0 = 0 := by
      funext s; rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      exact (hzero_of_not_pref s fun h => hrq ((List.prefix_append r s.1).trans h)).1
    have hy0 : y1 - y0 = 0 := by
      funext s; rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      exact (hzero_of_not_pref s fun h => hrq ((List.prefix_append r s.1).trans h)).2
    rw [hx0, hy0, norm_zero, add_zero]

/-- Bound on `‖(x^1 - y^1) - (x^0 - y^0)‖` at an unstopped regular root `r` from `(Z7)` line 2. -/
private lemma shell_nablaQ_mixed_vec_bound {n L b : ℕ} {lam σ C_Z7 : ℝ}
    (hL : 1 ≤ L) (hb : 2 ≤ b) (hCZ7 : 0 ≤ C_Z7) {T0 : PTree n}
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ)
    (st σs : Pos n → Bool) (w : ℂ) {q : Pos n}
    (hZ7_second : ∀ v ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ v → v <+: q →
      ‖nablaQ (fun st' => z4f L b T0 (stoppedFn L b T0
          (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) st' none σs w v -
          (tf (promAt T0 st') σs none v : ℂ)) st q‖ ≤
        C_Z7 * ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter
            (fun y => v <+: y),
          dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)))
    {r : Pos n}
    (hr : isRegOf L b T0 (stoppedFn L b T0
      (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) r = true) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    let x1 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped (Function.update st q true) none σs w (r ++ s.1)
    let x0 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped (Function.update st q false) none σs w (r ++ s.1)
    let y1 : ShellIx n L → ℂ := fun s => (tf (promAt T0 (Function.update st q true)) σs none (r ++ s.1) : ℂ)
    let y0 : ShellIx n L → ℂ := fun s => (tf (promAt T0 (Function.update st q false)) σs none (r ++ s.1) : ℂ)
    ‖(x1 - y1) - (x0 - y0)‖ ≤
      if h : r <+: q ∧ r.length + L ≤ q.length then
        let u := q.take (r.length + L)
        C_Z7 * ∑ y ∈ S.filter (fun y => u <+: y),
          dpow n ((1 - σ) * (unionLenFrom u [q, y] : ℝ))
      else 0 := by
  classical
  set W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
  set stopped := stoppedFn L b T0 W θ
  set S := stopSet L b T0 W θ
  intro W' stopped' S' x1 x0 y1 y0
  obtain ⟨hT0_pre, -, hsh_pre⟩ := reg_strict_prefix_mn hL hb T0 W θ hr
  obtain ⟨s0, hs0, hmn0, -, -, hsh0, hmn_sh0, -, -⟩ := reg_sub_margins hL hb T0 W θ st hr
  have hzero_of_not_pref : ∀ (s : ShellIx n L), ¬ (r ++ s.1 <+: q) →
      x1 s = x0 s ∧ y1 s = y0 s := by
    intro s hnq
    have h1 : ∀ k < (r ++ s.1).length, ∀ s', T0.sub ((r ++ s.1).take k) = some s' → 2 ≤ s'.mn := by
      intro k hk s' hs'
      by_cases hkr : k < r.length
      · rw [List.take_append_of_le_length hkr.le] at hs'; exact hT0_pre k hkr s' hs'
      · rw [List.take_append, List.take_of_length_le (by omega), sub_append _ _ hs0] at hs'
        have hle : (s.1.take (k - r.length)).length ≤ L := by rw [List.length_take, s.2]; omega
        have := mn_sub_le _ hs'; omega
    have h2 : ∀ k < (r ++ s.1).length, ∀ s',
        (shortAt b T0 stopped).sub ((r ++ s.1).take k) = some s' → 2 ≤ s'.mn := by
      intro k hk s' hs'
      by_cases hkr : k < r.length
      · rw [List.take_append_of_le_length hkr.le] at hs'; exact hsh_pre k hkr s' hs'
      · rw [List.take_append, List.take_of_length_le (by omega), sub_append _ _ hsh0] at hs'
        have hle : (s.1.take (k - r.length)).length ≤ L := by rw [List.length_take, s.2]; omega
        have := mn_sub_le _ hs'; omega
    refine ⟨z4fAux_eq_of_not_prefix hL hb T0 W θ st σs w q (T0.mx + 1) (r ++ s.1) hnq h1 h2, ?_⟩
    show (tf (promAt T0 (Function.update st q true)) σs none (r ++ s.1) : ℂ) =
      (tf (promAt T0 (Function.update st q false)) σs none (r ++ s.1) : ℂ)
    congr 1; simp only [tf, tv, Bridge.occ]
    obtain ⟨sv, hsv, -⟩ := sub_of_le_mn (t := s0) s.1 (by rw [s.2]; omega)
    have hsub : T0.sub (r ++ s.1) = some sv := by rw [sub_append _ _ hs0]; exact hsv
    rw [promAt_sub (r ++ s.1) T0 _ sv hsub h1, promAt_sub (r ++ s.1) T0 _ sv hsub h1]
    have hfun : (fun δ => Function.update st q true (r ++ s.1 ++ δ)) =
        (fun δ => Function.update st q false (r ++ s.1 ++ δ)) := by
      funext δ; have hne : r ++ (s.1 ++ δ) ≠ q := fun h => hnq ⟨δ, by rwa [List.append_assoc]⟩
      simp [Function.update, hne]
    rw [hfun]
  have hRHS_nn : 0 ≤ if h : r <+: q ∧ r.length + L ≤ q.length then
      C_Z7 * ∑ y ∈ S.filter (fun y => q.take (r.length + L) <+: y),
        dpow n ((1 - σ) * (unionLenFrom (q.take (r.length + L)) [q, y] : ℝ)) else 0 := by
    split_ifs
    · exact mul_nonneg hCZ7 (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
    · exact le_rfl
  rw [pi_norm_le_iff_of_nonneg hRHS_nn]
  intro s
  by_cases huq : r ++ s.1 <+: q
  · have hcond : r <+: q ∧ r.length + L ≤ q.length :=
      ⟨(List.prefix_append r s.1).trans huq, by
        have := huq.length_le; rw [List.length_append, s.2] at this; exact this⟩
    rw [dif_pos hcond]
    have hu_eq : r ++ s.1 = q.take (r.length + L) := by
      obtain ⟨t, ht⟩ := huq
      have h1 : (r ++ s.1 ++ t).take (r.length + L) = r ++ s.1 := by
        rw [show r.length + L = (r ++ s.1).length by simp [s.2], List.take_left]
      rw [← h1, ht]
    by_cases hu_reg : r ++ s.1 ∈ regRootsT0 L b T0
    · have hu_reach := isReached_shell_child hL T0 W θ hr s.2 hu_reg
      have h := hZ7_second (r ++ s.1) hu_reg hu_reach huq
      simpa [x1, x0, y1, y0, nablaQ, hu_eq] using h
    · -- `r ++ s.1` is a last piece of `T0` with no ancestor in `S`, so `x^i s = y^i s`.
      have hr_reg : (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 :=
        (mem_regRootsT0_iff T0 r).mp ((isRegOf_stopped_iff T0 W θ r).mp hr).1
      obtain ⟨kind, hkind⟩ := layoutT0_child_mem hL T0.mx T0 le_rfl hr_reg s.2
      obtain ⟨-, -, hkl, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hkind
      have hu_last : (r ++ s.1, PieceKind.last) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
        rcases hkl with rfl | rfl
        · exact absurd ((mem_regRootsT0_iff T0 _).mpr hkind) hu_reg
        · exact hkind
      have hnoS_u : ∀ y ∈ S, ¬ (y <+: r ++ s.1) := by
        intro y hyS hyu
        obtain ⟨⟨cy, hcy⟩, -, -, -⟩ :=
          mem_layoutT0_props hL T0.mx T0 le_rfl
            ((mem_regRootsT0_iff T0 y).mp (Finset.mem_filter.mp hyS).1)
        obtain ⟨⟨cr, hcr⟩, -, -, -⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hr_reg
        have hy_ne : y ≠ r ++ s.1 := fun h => hu_reg (h ▸ (Finset.mem_filter.mp hyS).1)
        have hylt : y.length < r.length + L := by
          obtain ⟨t, ht⟩ := hyu
          have htne : t ≠ [] := fun h0 => hy_ne (by simpa [h0] using ht)
          have htp := List.length_pos_iff.mpr htne
          have hlen_u : (r ++ s.1).length = r.length + L := by simp [s.2]
          have hlen_y : y.length + t.length = r.length + L := by
            rw [← hlen_u, ← ht, List.length_append]
          omega
        have hyle_r : y.length ≤ r.length := by
          rw [hcr, hcy] at hylt
          have : L * cy < L * (cr + 1) := by linarith
          have := Nat.lt_of_mul_lt_mul_left this
          rw [hcy, hcr]; exact Nat.mul_le_mul_left L (by omega)
        have hyr : y <+: r := by
          obtain ⟨t, ht⟩ := hyu
          have htake := congrArg (List.take y.length) ht
          rw [List.take_left, List.take_append_of_le_length hyle_r] at htake
          rw [htake]; exact List.take_prefix _ _
        exact ((isRegOf_stopped_iff T0 W θ r).mp hr).2 y hyS hyr
      have hnotreg : isRegOf L b T0 stopped (r ++ s.1) = false :=
        Bool.eq_false_iff.mpr fun h => hu_reg ((isRegOf_stopped_iff T0 W θ _).mp h).1
      have heq1 : x1 s = y1 s := by
        obtain ⟨su, -, -, hact_u, hprom_u⟩ :=
          last_piece_agree hL hb T0 W θ (Function.update st q true) hu_last hnoS_u
        have hnr' : isRegOf L b T0 (stoppedFn L b T0 W θ) (r ++ s.1) = false := hnotreg
        simp only [x1, y1, z4f, z4fAux, stopped', W', hnr', Bool.false_eq_true, ↓reduceIte, tf, tv,
          Bridge.occ, hact_u, hprom_u]
      have heq0 : x0 s = y0 s := by
        obtain ⟨su, -, -, hact_u, hprom_u⟩ :=
          last_piece_agree hL hb T0 W θ (Function.update st q false) hu_last hnoS_u
        have hnr' : isRegOf L b T0 (stoppedFn L b T0 W θ) (r ++ s.1) = false := hnotreg
        simp only [x0, y0, z4f, z4fAux, stopped', W', hnr', Bool.false_eq_true, ↓reduceIte, tf, tv,
          Bridge.occ, hact_u, hprom_u]
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, heq1, heq0, sub_self, sub_self, sub_self,
        norm_zero]
      exact mul_nonneg hCZ7 (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
  · obtain ⟨h1, h2⟩ := hzero_of_not_pref s huq
    have h0 : ((x1 - y1) - (x0 - y0)) s = 0 := by
      simp only [Pi.sub_apply, h1, h2]; ring
    rw [h0, norm_zero]
    exact hRHS_nn

/-! ## Section 7: Main theorem `z6_unswitched_proof` -/

set_option maxHeartbeats 6000000 in
/-- Unswitched `(Z6)` bounds for `K_Γ(∞)`, `D_O K_Γ(∞)`, `∇_q`, and `D_O f` (`proof/shortening.md:65`). -/
theorem z6_unswitched_proof (n : ℕ) : Z5DiskStmt n → Z7Stmt n → Z6UnswitchedStmt n := by
  intro hZ5 hZ7 hd hK1H hK1R hK6 hLP lam ε hε0 hε1 hlam0 hlam1
  classical
  -- Choose `α = 1 - ε / 2` and `σ = min (ε / 2) (min (2 * lam) (1 / 2))`.
  set α : ℝ := 1 - ε / 2 with hα_def
  have hα_lt1 : α < 1 := by linarith
  have hα_pos : 0 < α := by linarith
  set σ : ℝ := min (ε / 2) (min (2 * lam) (1 / 2)) with hσ_def
  have hσ0 : 0 < σ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hσ1 : σ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hσ_eps : σ ≤ ε / 2 := min_le_left _ _
  have hσ_lam : σ ≤ 4 * lam := by
    have : σ ≤ 2 * lam := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h1mσ_ge_α : α ≤ 1 - σ := by linarith
  have h1mσ4_ge_α : α ≤ 1 - σ / 4 := by linarith
  -- Obtain thresholds `L₀` from `IfK1Holo`, `IfK6`, `Z5DiskStmt`, `Z7Stmt`.
  obtain ⟨L₀_K1, hL₀_K1, hK1_L⟩ := hK1H α hα_lt1
  obtain ⟨L₀_K6, b₀_K6, hL₀_K6, hb₀_K6, hK6_Lb⟩ := hK6 (1 - ε) (by linarith)
  obtain ⟨L₀_Z5, hL₀_Z5, hZ5_L⟩ := hZ5 hd hK1H hK1R hLP lam σ hσ0 hσ1 hσ_lam hlam1
  obtain ⟨L₀_Z7, hL₀_Z7, hZ7_L⟩ := hZ7 hd hK1H hK1R hLP lam σ hσ0 hσ1 hσ_lam hlam1
  refine ⟨max (max L₀_K1 L₀_K6) (max L₀_Z5 L₀_Z7),
    le_trans hL₀_K1 (le_trans (le_max_left _ _) (le_max_left _ _)), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans hL₀_K1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
  have hL_K1 : L₀_K1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hL_K6 : L₀_K6 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hL_Z5 : L₀_Z5 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hL_Z7 : L₀_Z7 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  obtain ⟨r₁, M, hr₁, hM0, hblkA_hol, hblkC_hol, -, b₀_K1, hb₀_K1, -⟩ := hK1_L L hL_K1
  obtain ⟨r_Z5, -, b₀_Z5, hb₀_Z5, hZ5_b⟩ := hZ5_L L hL_Z5
  obtain ⟨b₀_Z7, hb₀_Z7, hZ7_b⟩ := hZ7_L L hL_Z7
  -- Choose `b₀_rad` so that `sandI (n+1) b` has radius `< r₁ / 4` and `2 * width < r₁ / 4`.
  obtain ⟨C_sw, hC_sw, hsw⟩ := SCAng.sand_width hd
  obtain ⟨C_near, hC_near, hnear⟩ := SC.Proj.K5.sandI_near hd
  obtain ⟨b₀_w, hb₀_w, hb_w⟩ := SC.Proj.K5.exists_b0 (C := 2 * C_sw) (r := r₁ / 8)
    (by linarith) (by linarith)
  obtain ⟨b₀_n, hb₀_n, hb_n⟩ := SC.Proj.K5.exists_b0 (C := C_near) (r := r₁ / 8)
    hC_near (by linarith)
  set b₀ := max (max (max b₀_K1 b₀_K6) (max b₀_Z5 b₀_Z7)) (max (max b₀_w b₀_n) 2)
  have hb₀_ge2 : 2 ≤ b₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨b₀, hb₀_ge2, fun b hb => ?_⟩
  have hb2 : 2 ≤ b := le_trans hb₀_ge2 hb
  have hb_K6 : b₀_K6 ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb))
  have hb_Z5 : b₀_Z5 ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb))
  have hb_Z7 : b₀_Z7 ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb))
  have hb_w_le : b₀_w ≤ b := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))
  have hb_n_le : b₀_n ≤ b := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb))
  obtain ⟨C_K6, hC_K6, hK6_all⟩ := hK6_Lb L hL_K6 b hb_K6
  obtain ⟨τ_Z5, hτ_Z5, hZ5_main⟩ := hZ5_b b hb_Z5
  obtain ⟨τ_Z7, C_Z7, hτ_Z7, hC_Z7, hZ7_main⟩ := hZ7_b b hb_Z7
  obtain ⟨M_last, hM_last, hlast_bd⟩ := exists_lastC_bound hd (Blast L b)
  obtain ⟨C_poly, hC_poly1, hpoly⟩ := poly_sq_mul_dpow hd (η := ε / 2) (by linarith)
  -- Check the radius conditions at `b`.
  set bw : ℝ := |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0|
  have hbw_nn : 0 ≤ bw := abs_nonneg _
  have hbw_lt : 2 * bw < r₁ / 4 := by
    have h1 := hsw b (by omega)
    have h2 := hb_w b hb_w_le
    have h3 : 2 * bw ≤ 2 * C_sw / Real.sqrt b := by
      calc 2 * bw ≤ 2 * (C_sw / Real.sqrt b) := by linarith
        _ = 2 * C_sw / Real.sqrt b := by ring
    linarith
  have hsand_rad : ∀ y ∈ SCAng.sandI (n + 1) b, ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r₁ / 4 := by
    intro y hy
    have h1 := hnear b (by omega) y hy
    have h2 := hb_n b hb_n_le
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hpN : pN n = 1 / ((n + 1 : ℕ) : ℝ) := rfl
    rw [hpN]
    linarith
  -- Assemble the single uniform constant `C`.
  set dR : ℝ := ((n + 1 : ℕ) : ℝ)
  have hdR1 : 1 ≤ dR := (d_gt_one hd).le
  have hdpow_le1 : dpow n (α * (L : ℝ)) ≤ 1 := by
    have := dpow_anti hd (x := 0) (y := α * (L : ℝ)) (by positivity)
    simpa [dpow_zero] using this
  set M1 : ℝ := max M 1
  set ML : ℝ := max M_last 1
  set CZ7' : ℝ := max C_Z7 (2 * dR ^ (Blast L b))
  set S_shift : ℝ := dR ^ (4 * L + 2 * Blast L b)
  have hM1_ge1 : 1 ≤ M1 := le_max_right _ _
  have hML_ge1 : 1 ≤ ML := le_max_right _ _
  have hCZ7'_nn : 0 ≤ CZ7' := le_trans hC_Z7 (le_max_left _ _)
  have hS_ge1 : 1 ≤ S_shift := one_le_pow₀ hdR1
  have hS_shift_nn : 0 ≤ S_shift := le_trans zero_le_one hS_ge1
  have hpow_le_S : ∀ c : ℕ, c ≤ 4 * L + 2 * Blast L b → dR ^ (α * (c : ℝ)) ≤ S_shift := by
    intro c hc
    have h1 : α * (c : ℝ) ≤ ((4 * L + 2 * Blast L b : ℕ) : ℝ) := by
      have hc' : (c : ℝ) ≤ ((4 * L + 2 * Blast L b : ℕ) : ℝ) := by exact_mod_cast hc
      nlinarith
    calc dR ^ (α * (c : ℝ))
        ≤ dR ^ ((4 * L + 2 * Blast L b : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hdR1 h1
      _ = S_shift := Real.rpow_natCast dR _
  set C1 : ℝ := (M1 + ML) * S_shift
  set C2_main : ℝ := C_poly * (M1 * M * bw * S_shift * ML)
  set C2 : ℝ := max C2_main (C1 + C_K6)
  set C3 : ℝ := C_poly * (2 * M1 * M * CZ7' * S_shift * ML + 2 * ML * S_shift)
  set C4_main : ℝ := C_poly * ((M1 * M * (C_Z7 + 2 * CZ7' * bw) +
      M1 * (M * bw) * (2 * M * CZ7')) * S_shift * ML) + 2 * ML * C2_main * S_shift
  set C4 : ℝ := max C4_main (C3 + C_K6)
  set C5 : ℝ := bw
  set C : ℝ := max (max C1 C2) (max (max C3 C4) C5)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2m_nn : 0 ≤ C2_main := by positivity
  have hC2_nn : 0 ≤ C2 := le_trans hC2m_nn (le_max_left _ _)
  have hC3_nn : 0 ≤ C3 := by positivity
  have hC4m_nn : 0 ≤ C4_main := by positivity
  have hC4_nn : 0 ≤ C4 := le_trans hC4m_nn (le_max_left _ _)
  have hC_nn : 0 ≤ C := le_trans hC1_nn (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨min τ_Z5 τ_Z7, C, lt_min hτ_Z5 hτ_Z7, hC_nn, ?_⟩
  intro Bbuf ω hω0 hω1 T0 hbal Ostar mult isWit θ hθ hmult
  intro W stopped S J st σu σs hfeas w hw
  have hw5 : ‖w‖ ≤ 1 + τ_Z5 := hw.trans (by linarith [min_le_left τ_Z5 τ_Z7])
  have hw7 : ‖w‖ ≤ 1 + τ_Z7 := hw.trans (by linarith [min_le_right τ_Z5 τ_Z7])
  -- Helper: extract `(Z5)` first estimate for any `st'` and reached regular root `v`.
  have hZ5_est : ∀ (st' : Pos n → Bool) (v : Pos n), v ∈ regRootsT0 L b T0 →
      isReached L b T0 W θ v →
      ‖z4f L b T0 stopped st' none σs w v - (tf (promAt T0 st') σs none v : ℂ)‖ ≤
        bw * ∑ y ∈ S.filter (fun y => v <+: y),
          dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)) := by
    intro st' v hv hreach
    have hov : OvOK L b T0 stopped none := fun _ _ h => nomatch h
    have hnb : NotBelowOv none v := fun _ _ h => nomatch h
    exact ((hZ5_main T0 hbal Ostar mult isWit θ hθ hmult st' σs none hov).2 w hw5).1
      v hv hreach hnb
  -- Helper: extract `(Z7)` for any `q ∈ leaves (shortAt b T0 stopped)` and reached regular `v <+: q`.
  have hZ7_est : ∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) →
      ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v → v <+: q →
      ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w v) st q‖ +
        ‖nablaQ (fun st' => (tf (promAt T0 st') σs none v : ℂ)) st q‖ ≤
          C_Z7 * dpow n ((1 - σ) * (unionLenFrom v [q] : ℝ)) ∧
      ‖nablaQ (fun st' => z4f L b T0 stopped st' none σs w v -
          (tf (promAt T0 st') σs none v : ℂ)) st q‖ ≤
        C_Z7 * ∑ y ∈ S.filter (fun y => v <+: y),
          dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ)) := by
    intro q hq v hv hreach hvq
    have hov : OvOK L b T0 stopped none := fun _ _ h => nomatch h
    have hnb : NotBelowOv none v := fun _ _ h => nomatch h
    exact hZ7_main T0 hbal Ostar mult isWit θ hθ hmult st σs none hov q hq w hw7 v hv hreach hnb hvq
  -- Helper: `IfK6` bounds for `z4KOrig ... none` (unshortened `k3C` at `stopped = false`).
  have hStop_false : StopOK L b T0 (fun _ => false) := fun _ h => by simp at h
  have hK0_first : ∀ (st' : Pos n → Bool) (z : Pos n),
      ‖z4KOrig L b Bbuf ω none T0 J st' σu σs z‖ ≤
        C_K6 * dpow n ((1 - ε) * (unionLen [z] : ℝ)) := by
    intro st' z
    simp only [z4KOrig, Complex.norm_real, Real.norm_eq_abs, unionLen_singleton]
    have hact_eq : actT b T0 (fun _ => false) st' = promAt T0 st' := by
      simp [actT, shortAt_false]
    have h := hK6_all.1 T0 hbal (fun _ => false) hStop_false st' σu σs
      (by rw [hact_eq]; exact tfeas_promAt hfeas st') z
    simpa [hact_eq] using h
  have hK0_term : ∀ (q : Pos n) (z : Pos n),
      ‖nablaQ (fun st' => z4KOrig L b Bbuf ω none T0 J st' σu σs z) st q‖ ≤
        C_K6 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
    intro q z
    by_cases hq0 : q ∈ leaves T0
    · unfold nablaQ
      simp only [z4KOrig, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_sub_comm]
      set st0 := Function.update st q false
      have hupd : Function.update st0 q true = Function.update st q true := by
        funext x; by_cases hx : x = q <;> simp [st0, Function.update, hx]
      rw [← hupd]
      have hact_eq : ∀ st', actT b T0 (fun _ => false) st' = promAt T0 st' := fun st' => by
        simp [actT, shortAt_false]
      have h := hK6_all.2.1 T0 hbal (fun _ => false) hStop_false st0 σu σs q
        (by rw [shortAt_false]; exact hq0)
        (by rw [hact_eq]; exact tfeas_promAt hfeas st0)
        (by rw [hact_eq]; exact tfeas_promAt hfeas (Function.update st0 q true)) z
      simpa [hact_eq] using h
    · unfold nablaQ
      simp only [z4KOrig]
      rw [promAt_update_eq_of_not_mem_leaves T0 st hq0, sub_self, norm_zero]
      exact mul_nonneg hC_K6 (dpow_nonneg _)
  -- Helper: shell vectors lie in `ball (neut n L) (r₁ / 2) ⊆ ball (neut n L) r₁`.
  have hball : ∀ (st' : Pos n → Bool) {r : Pos n}, isRegOf L b T0 stopped r = true →
      (fun s : ShellIx n L => z4f L b T0 stopped st' none σs w (r ++ s.1)) ∈
        Metric.ball (neut n L) r₁ ∧
      (fun s : ShellIx n L => (tf (promAt T0 st') σs none (r ++ s.1) : ℂ)) ∈
        Metric.ball (neut n L) r₁ := by
    intro st' r hr
    have h := shell_vecs_in_ball hd hL1 hb2 hlam0 hlam1 hσ_lam T0 Ostar mult isWit θ hθ
      st' σs w hbw_lt hsand_rad (hZ5_est st') hr
    exact ⟨Metric.ball_subset_ball (by linarith) h.1, Metric.ball_subset_ball (by linarith) h.2⟩
  -- Helper: single-block factor bounds for `z4bA`, `z4bC`, `bA`, `bC`.
  have hz4bA_norm : ∀ (st' : Pos n → Bool) {r : Pos n} (s : Pos n),
      isRegOf L b T0 stopped r = true →
      ‖z4bA L b T0 stopped st' none σu σs w r s‖ ≤ dpow n (α * (L : ℝ)) := by
    intro st' r s hr
    unfold z4bA
    split_ifs
    · simp [dpow_nonneg]
    · rw [blkA_eq_extV]
      exact (hblkA_hol _ s).2.1 _ (hball st' hr).1
  have hbA0_norm : ∀ (st' : Pos n → Bool) {r : Pos n} (s : Pos n),
      isRegOf L b T0 stopped r = true →
      ‖(bA L (promAt T0 st') none σu σs r s : ℂ)‖ ≤ dpow n (α * (L : ℝ)) := by
    intro st' r s hr
    unfold bA
    split_ifs
    · simp [dpow_nonneg]
    · rw [← (hK1R L _).2.1, blkA_eq_extV]
      exact (hblkA_hol _ s).2.1 _ (hball st' hr).2
  have hz4bC_norm : ∀ (st' : Pos n → Bool) {r : Pos n} (γ : Pos n),
      isRegOf L b T0 stopped r = true →
      ‖z4bC L b T0 stopped st' none σu σs w r γ‖ ≤ M1 := by
    intro st' r γ hr
    unfold z4bC
    split_ifs
    · simp [le_trans zero_le_one hM1_ge1]
    · rw [blkC_eq_extV]
      have h0 := (hblkC_hol (fun δ => σs (r ++ δ)) γ).2 0 (by omega) _ (hball st' hr).1
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0.trans (le_max_left _ _)
  have hbC0_norm : ∀ (st' : Pos n → Bool) {r : Pos n} (γ : Pos n),
      isRegOf L b T0 stopped r = true →
      ‖(bC L (promAt T0 st') none σu σs r γ : ℂ)‖ ≤ M1 := by
    intro st' r γ hr
    unfold bC
    split_ifs
    · simp [le_trans zero_le_one hM1_ge1]
    · rw [← (hK1R L _).2.2, blkC_eq_extV]
      have h0 := (hblkC_hol (fun δ => σs (r ++ δ)) γ).2 0 (by omega) _ (hball st' hr).2
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0.trans (le_max_left _ _)
  -- Helper: Lipschitz differences for `z4bA - bA` and `z4bC - bC`.
  have hz4bA_sub_bA : ∀ (st' : Pos n → Bool) {r : Pos n} (s : Pos n),
      isRegOf L b T0 stopped r = true →
      ‖z4bA L b T0 stopped st' none σu σs w r s - (bA L (promAt T0 st') none σu σs r s : ℂ)‖ ≤
        M * (bw * ∑ y ∈ S.filter (fun y => r <+: y),
          dpow n ((1 - σ / 4) * ((y.length - (r.length + L) : ℕ) : ℝ))) := by
    intro st' r s hr
    unfold z4bA bA
    split_ifs
    · simp; exact mul_nonneg hM0 (mul_nonneg hbw_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
    · rw [← (hK1R L _).2.1,
        blkA_eq_extV (t := fun γ => z4f L b T0 stopped st' none σs w (r ++ γ)),
        blkA_eq_extV (t := fun γ => (tf (promAt T0 st') σs none (r ++ γ) : ℂ))]
      have hlip := norm_sub_le_of_iteratedFDeriv_le (hblkA_hol (fun δ => σs (r ++ δ)) s).1
        ((hblkA_hol (fun δ => σs (r ++ δ)) s).2.2 1 (by omega)) (hball st' hr).1 (hball st' hr).2
      exact hlip.trans (mul_le_mul_of_nonneg_left
        (shell_diff_bound hL1 hb2 T0 Ostar mult isWit θ st' σs w (hZ5_est st') hr) hM0)
  have hz4bC_sub_bC : ∀ (st' : Pos n → Bool) {r : Pos n} (γ : Pos n),
      isRegOf L b T0 stopped r = true →
      ‖z4bC L b T0 stopped st' none σu σs w r γ - (bC L (promAt T0 st') none σu σs r γ : ℂ)‖ ≤
        M * (bw * ∑ y ∈ S.filter (fun y => r <+: y),
          dpow n ((1 - σ / 4) * ((y.length - (r.length + L) : ℕ) : ℝ))) := by
    intro st' r γ hr
    unfold z4bC bC
    split_ifs
    · simp; exact mul_nonneg hM0 (mul_nonneg hbw_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
    · rw [← (hK1R L _).2.2,
        blkC_eq_extV (t := fun γ' => z4f L b T0 stopped st' none σs w (r ++ γ')),
        blkC_eq_extV (t := fun γ' => (tf (promAt T0 st') σs none (r ++ γ') : ℂ))]
      have hlip := norm_sub_le_of_iteratedFDeriv_le (hblkC_hol (fun δ => σs (r ++ δ)) γ).1
        ((hblkC_hol (fun δ => σs (r ++ δ)) γ).2 1 (by omega)) (hball st' hr).1 (hball st' hr).2
      exact hlip.trans (mul_le_mul_of_nonneg_left
        (shell_diff_bound hL1 hb2 T0 Ostar mult isWit θ st' σs w (hZ5_est st') hr) hM0)
  -- Helper: `nablaQ` bounds for single-block `z4bA`, `bA`, `z4bC`, `bC`.
  have hblock_nablaQ : ∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) →
      ∀ {r : Pos n}, isRegOf L b T0 stopped r = true →
      (∀ s : Pos n,
        ‖z4bA L b T0 stopped (Function.update st q true) none σu σs w r s -
          z4bA L b T0 stopped (Function.update st q false) none σu σs w r s‖ ≤
          (if r <+: q then 2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))
            else 0) ∧
        ‖(bA L (promAt T0 (Function.update st q true)) none σu σs r s : ℂ) -
          (bA L (promAt T0 (Function.update st q false)) none σu σs r s : ℂ)‖ ≤
          (if r <+: q then 2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))
            else 0)) ∧
      (∀ γ : Pos n,
        ‖z4bC L b T0 stopped (Function.update st q true) none σu σs w r γ -
          z4bC L b T0 stopped (Function.update st q false) none σu σs w r γ‖ ≤
          (if r <+: q then 2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))
            else 0) ∧
        ‖(bC L (promAt T0 (Function.update st q true)) none σu σs r γ : ℂ) -
          (bC L (promAt T0 (Function.update st q false)) none σu σs r γ : ℂ)‖ ≤
          (if r <+: q then 2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))
            else 0)) := by
    intro q hq r hr
    have hvec := shell_nablaQ_vec_bound hd hL1 hb2 hσ0 hσ1 hC_Z7 hbal Ostar mult isWit θ st σs w
      hq (fun v hv hrc hvq => (hZ7_est q hq v hv hrc hvq).1) hr
    have hnn : 0 ≤ if r <+: q then
        2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) else 0 := by
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hCZ7'_nn) (dpow_nonneg _)
      · exact le_rfl
    have hvec_mul : M * (‖(fun s : ShellIx n L =>
          z4f L b T0 stopped (Function.update st q true) none σs w (r ++ s.1)) -
        (fun s : ShellIx n L =>
          z4f L b T0 stopped (Function.update st q false) none σs w (r ++ s.1))‖ +
        ‖(fun s : ShellIx n L => (tf (promAt T0 (Function.update st q true)) σs none (r ++ s.1) : ℂ)) -
          (fun s : ShellIx n L => (tf (promAt T0 (Function.update st q false)) σs none (r ++ s.1) : ℂ))‖) ≤
        if r <+: q then 2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ))
        else 0 := by
      have hm := mul_le_mul_of_nonneg_left hvec hM0
      split_ifs at hm ⊢
      · linarith
      · linarith
    constructor
    · intro s
      constructor
      · unfold z4bA
        by_cases hp : parS σu σs r = true
        · simp [hp, hnn]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rw [blkA_eq_extV (t := fun γ => z4f L b T0 stopped (Function.update st q true) none σs w (r ++ γ)),
            blkA_eq_extV (t := fun γ => z4f L b T0 stopped (Function.update st q false) none σs w (r ++ γ))]
          have h1 := norm_sub_le_of_iteratedFDeriv_le (hblkA_hol (fun δ => σs (r ++ δ)) s).1
            ((hblkA_hol (fun δ => σs (r ++ δ)) s).2.2 1 (by omega))
            (hball (Function.update st q true) hr).1 (hball (Function.update st q false) hr).1
          exact h1.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hM0).trans hvec_mul)
      · unfold bA
        by_cases hp : parS σu σs r = true
        · simp [hp, hnn]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rw [← (hK1R L _).2.1, ← (hK1R L _).2.1,
            blkA_eq_extV (t := fun γ => (tf (promAt T0 (Function.update st q true)) σs none (r ++ γ) : ℂ)),
            blkA_eq_extV (t := fun γ => (tf (promAt T0 (Function.update st q false)) σs none (r ++ γ) : ℂ))]
          have h1 := norm_sub_le_of_iteratedFDeriv_le (hblkA_hol (fun δ => σs (r ++ δ)) s).1
            ((hblkA_hol (fun δ => σs (r ++ δ)) s).2.2 1 (by omega))
            (hball (Function.update st q true) hr).2 (hball (Function.update st q false) hr).2
          exact h1.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hM0).trans hvec_mul)
    · intro γ
      constructor
      · unfold z4bC
        by_cases hp : parS σu σs r = true
        · simp [hp, hnn]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rw [blkC_eq_extV (t := fun γ' => z4f L b T0 stopped (Function.update st q true) none σs w (r ++ γ')),
            blkC_eq_extV (t := fun γ' => z4f L b T0 stopped (Function.update st q false) none σs w (r ++ γ'))]
          have h1 := norm_sub_le_of_iteratedFDeriv_le (hblkC_hol (fun δ => σs (r ++ δ)) γ).1
            ((hblkC_hol (fun δ => σs (r ++ δ)) γ).2 1 (by omega))
            (hball (Function.update st q true) hr).1 (hball (Function.update st q false) hr).1
          exact h1.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hM0).trans hvec_mul)
      · unfold bC
        by_cases hp : parS σu σs r = true
        · simp [hp, hnn]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rw [← (hK1R L _).2.2, ← (hK1R L _).2.2,
            blkC_eq_extV (t := fun γ' => (tf (promAt T0 (Function.update st q true)) σs none (r ++ γ') : ℂ)),
            blkC_eq_extV (t := fun γ' => (tf (promAt T0 (Function.update st q false)) σs none (r ++ γ') : ℂ))]
          have h1 := norm_sub_le_of_iteratedFDeriv_le (hblkC_hol (fun δ => σs (r ++ δ)) γ).1
            ((hblkC_hol (fun δ => σs (r ++ δ)) γ).2 1 (by omega))
            (hball (Function.update st q true) hr).2 (hball (Function.update st q false) hr).2
          exact h1.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hM0).trans hvec_mul)
  -- Helper: single-block mixed difference bound for `z4bA - bA` and `z4bC - bC`.
  have hblock_mixed : ∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) →
      ∀ {r : Pos n}, isRegOf L b T0 stopped r = true →
      let DQ_bd : ℝ :=
        (if h : r <+: q ∧ r.length + L ≤ q.length then
          M * C_Z7 * ∑ y ∈ S.filter (fun y => q.take (r.length + L) <+: y),
            dpow n ((1 - σ) * (unionLenFrom (q.take (r.length + L)) [q, y] : ℝ))
        else 0) +
        (if r <+: q then
          M * (2 * CZ7' * bw) * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) *
            ∑ y ∈ S.filter (fun y => r <+: y),
              dpow n ((1 - σ / 4) * ((y.length - (r.length + L) : ℕ) : ℝ))
        else 0)
      (∀ s : Pos n,
        ‖(z4bA L b T0 stopped (Function.update st q true) none σu σs w r s -
            (bA L (promAt T0 (Function.update st q true)) none σu σs r s : ℂ)) -
          (z4bA L b T0 stopped (Function.update st q false) none σu σs w r s -
            (bA L (promAt T0 (Function.update st q false)) none σu σs r s : ℂ))‖ ≤ DQ_bd) ∧
      (∀ γ : Pos n,
        ‖(z4bC L b T0 stopped (Function.update st q true) none σu σs w r γ -
            (bC L (promAt T0 (Function.update st q true)) none σu σs r γ : ℂ)) -
          (z4bC L b T0 stopped (Function.update st q false) none σu σs w r γ -
            (bC L (promAt T0 (Function.update st q false)) none σu σs r γ : ℂ))‖ ≤ DQ_bd) := by
    intro q hq r hr DQ_bd
    have hDQ_nn : 0 ≤ DQ_bd := add_nonneg
      (by split_ifs
          · exact mul_nonneg (mul_nonneg hM0 hC_Z7) (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
          · exact le_rfl)
      (by split_ifs
          · exact mul_nonneg (mul_nonneg (mul_nonneg hM0 (by positivity)) (dpow_nonneg _))
              (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
          · exact le_rfl)
    have hmix_vec := shell_nablaQ_mixed_vec_bound hL1 hb2 hC_Z7 Ostar mult isWit θ st σs w
      (fun v hv hrc hvq => (hZ7_est q hq v hv hrc hvq).2) hr
    have hvec1 := shell_nablaQ_vec_bound hd hL1 hb2 hσ0 hσ1 hC_Z7 hbal Ostar mult isWit θ st σs w
      hq (fun v hv hrc hvq => (hZ7_est q hq v hv hrc hvq).1) hr
    have hdiff0 := shell_diff_bound hL1 hb2 T0 Ostar mult isWit θ (Function.update st q false)
      σs w (hZ5_est _) hr
    have hgen : ∀ (F : (ShellIx n L → ℂ) → ℂ),
        DifferentiableOn ℂ F (Metric.ball (neut n L) r₁) →
        (∀ x ∈ Metric.ball (neut n L) r₁, ‖iteratedFDeriv ℂ 1 F x‖ ≤ M) →
        (∀ x ∈ Metric.ball (neut n L) r₁, ‖iteratedFDeriv ℂ 2 F x‖ ≤ M) →
        let x1 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped (Function.update st q true) none σs w (r ++ s.1)
        let x0 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped (Function.update st q false) none σs w (r ++ s.1)
        let y1 : ShellIx n L → ℂ := fun s => (tf (promAt T0 (Function.update st q true)) σs none (r ++ s.1) : ℂ)
        let y0 : ShellIx n L → ℂ := fun s => (tf (promAt T0 (Function.update st q false)) σs none (r ++ s.1) : ℂ)
        ‖(F x1 - F y1) - (F x0 - F y0)‖ ≤ DQ_bd := by
      intro F hFd hF1 hF2 x1 x0 y1 y0
      have h1 := norm_mixed_sub_le_of_iteratedFDeriv_le hM0 hFd hF1 hF2
        (hball (Function.update st q true) hr).1 (hball (Function.update st q false) hr).1
        (hball (Function.update st q true) hr).2 (hball (Function.update st q false) hr).2
      refine h1.trans (add_le_add ?_ ?_)
      · have hm := mul_le_mul_of_nonneg_left hmix_vec hM0
        split_ifs at hm ⊢
        · linarith
        · linarith
      · have hprod : (‖x1 - x0‖ + ‖y1 - y0‖) * ‖x0 - y0‖ ≤
            (if r <+: q then
              2 * CZ7' * dpow n ((1 - σ) * ((q.length - (r.length + L) : ℕ) : ℝ)) else 0) *
            (bw * ∑ y ∈ S.filter (fun y => r <+: y),
              dpow n ((1 - σ / 4) * ((y.length - (r.length + L) : ℕ) : ℝ))) :=
          mul_le_mul hvec1 hdiff0 (norm_nonneg _)
            (by split_ifs
                · exact mul_nonneg (by positivity) (dpow_nonneg _)
                · exact le_rfl)
        have hm := mul_le_mul_of_nonneg_left hprod hM0
        rw [← mul_assoc] at hm
        refine hm.trans (le_of_eq ?_)
        split_ifs <;> ring
    constructor
    · intro s; unfold z4bA bA
      by_cases hp : parS σu σs r = true
      · simp [hp, hDQ_nn]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        rw [← (hK1R L _).2.1, ← (hK1R L _).2.1,
          blkA_eq_extV (t := fun γ => z4f L b T0 stopped (Function.update st q true) none σs w (r ++ γ)),
          blkA_eq_extV (t := fun γ => (tf (promAt T0 (Function.update st q true)) σs none (r ++ γ) : ℂ)),
          blkA_eq_extV (t := fun γ => z4f L b T0 stopped (Function.update st q false) none σs w (r ++ γ)),
          blkA_eq_extV (t := fun γ => (tf (promAt T0 (Function.update st q false)) σs none (r ++ γ) : ℂ))]
        exact hgen (fun v => blkA (𝕜 := ℂ) L (extV v) (fun δ => σs (r ++ δ)) s)
          (hblkA_hol (fun δ => σs (r ++ δ)) s).1 ((hblkA_hol (fun δ => σs (r ++ δ)) s).2.2 1 (by omega))
          ((hblkA_hol (fun δ => σs (r ++ δ)) s).2.2 2 (by omega))
    · intro γ; unfold z4bC bC
      by_cases hp : parS σu σs r = true
      · simp [hp, hDQ_nn]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        rw [← (hK1R L _).2.2, ← (hK1R L _).2.2,
          blkC_eq_extV (t := fun γ' => z4f L b T0 stopped (Function.update st q true) none σs w (r ++ γ')),
          blkC_eq_extV (t := fun γ' => (tf (promAt T0 (Function.update st q true)) σs none (r ++ γ') : ℂ)),
          blkC_eq_extV (t := fun γ' => z4f L b T0 stopped (Function.update st q false) none σs w (r ++ γ')),
          blkC_eq_extV (t := fun γ' => (tf (promAt T0 (Function.update st q false)) σs none (r ++ γ') : ℂ))]
        exact hgen (fun v => blkC (𝕜 := ℂ) L (extV v) (fun δ => σs (r ++ δ)) γ)
          (hblkC_hol (fun δ => σs (r ++ δ)) γ).1 ((hblkC_hol (fun δ => σs (r ++ δ)) γ).2 1 (by omega))
          ((hblkC_hol (fun δ => σs (r ++ δ)) γ).2 2 (by omega))
  -- Helper: bound product of `B i` over a subset of `range m` (`B i = dpow (α * L)` for `i < k`, `M1` for `i = k`).
  have hprod_reg : ∀ (k : ℕ) (m : ℕ), m ≤ k + 1 →
      ∀ (U : Finset ℕ) (c : ℕ), U ⊆ range m → k ≤ (U ∩ range k).card + c →
      (∏ i ∈ U, (if i < k then dpow n (α * (L : ℝ)) else M1)) ≤
        M1 * dpow n (α * ((k - c) * L : ℕ)) := by
    intro k m hm U c hU hc
    have hsplit : U = (U ∩ range k) ∪ (U \ range k) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (U ∩ range k) (U \ range k) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [hsplit, Finset.prod_union hdisj]
    have h1 : ∏ i ∈ U ∩ range k, (if i < k then dpow n (α * (L : ℝ)) else M1) =
        dpow n (α * ((U ∩ range k).card * L : ℕ)) := by
      have hcongr : ∏ i ∈ U ∩ range k, (if i < k then dpow n (α * (L : ℝ)) else M1) =
          ∏ _i ∈ U ∩ range k, dpow n (α * (L : ℝ)) :=
        Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_range.mp (Finset.mem_inter.mp hi).2)
      rw [hcongr, Finset.prod_const]
      unfold dpow
      rw [← Real.rpow_natCast, ← Real.rpow_mul (d_pos n).le]
      congr 1; push_cast; ring
    have h2 : ∏ i ∈ U \ range k, (if i < k then dpow n (α * (L : ℝ)) else M1) ≤ M1 := by
      have hsub : U \ range k ⊆ {k} := by
        intro i hi
        have hiU := (Finset.mem_sdiff.mp hi).1
        have hnot := (Finset.mem_sdiff.mp hi).2
        have him := Finset.mem_range.mp (hU hiU)
        rw [Finset.mem_range] at hnot
        rw [Finset.mem_singleton]; omega
      by_cases hkU : k ∈ U \ range k
      · have heq : U \ range k = {k} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hkU)
        rw [heq, Finset.prod_singleton, if_neg (lt_irrefl k)]
      · have heq : U \ range k = ∅ := by
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro hi; have := Finset.mem_singleton.mp (hsub hi); subst this; exact hkU hi
        rw [heq, Finset.prod_empty]; exact hM1_ge1
    rw [h1, mul_comm]
    refine mul_le_mul h2 ?_ (dpow_nonneg _) (by linarith)
    apply dpow_anti hd
    have hle_nat : (k - c) * L ≤ (U ∩ range k).card * L := Nat.mul_le_mul_right L (by omega)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle_nat) hα_pos.le
  -- =========================================================================
  -- BOUND 1: `‖z4K ... none ... z‖ ≤ C1 * dpow n ((1 - ε) * unionLen [z])`
  -- =========================================================================
  have hBound1 : ∀ (st' : Pos n → Bool) (z : Pos n),
      ‖z4K L b Bbuf ω none T0 J stopped st' σu σs w z‖ ≤
        C1 * dpow n ((1 - ε) * (unionLen [z] : ℝ)) := by
    intro st' z
    simp only [z4K, z4C, unionLen_singleton]
    by_cases hz_act : z ∈ nodes (actT b T0 stopped st')
    · rw [if_pos hz_act]
      have hz_sh : z ∈ nodes (shortAt b T0 stopped) := nodes_promAt_subset _ st' hz_act
      obtain ⟨k, hk_len, hk_prev, hk_end⟩ := piece_decomp_short hL1 hb2 hbal W θ hz_sh
      have hkf : k + 1 ≤ z.length + 1 := by
        have : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
        omega
      have hchain := z4expC_chain hL1 T0 stopped st' σu σs w z k 0 (z.length + 1) hkf
        (by simpa using hk_len) (by simpa using hk_prev)
      simp only [zero_add, Nat.zero_mul, List.take_zero] at hchain
      rw [hchain, norm_mul, norm_prod]
      have hprodA : ∏ i ∈ range k,
          ‖z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
            ((z.take ((i + 1) * L)).drop (i * L))‖ ≤ dpow n (α * ((k * L : ℕ) : ℝ)) := by
        calc ∏ i ∈ range k, ‖z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
                ((z.take ((i + 1) * L)).drop (i * L))‖
            ≤ ∏ _i ∈ range k, dpow n (α * (L : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                (fun i hi => hz4bA_norm st' _ (hk_prev i (Finset.mem_range.mp hi)))
          _ = dpow n (α * ((k * L : ℕ) : ℝ)) := by
              rw [Finset.prod_const, Finset.card_range]
              unfold dpow; rw [← Real.rpow_natCast, ← Real.rpow_mul (d_pos n).le]
              congr 1; push_cast; ring
      obtain ⟨f', hf'⟩ : ∃ f', z.length + 1 - k = f' + 1 := ⟨z.length - k, by omega⟩
      rw [hf']
      rcases hk_end with ⟨hk_reg, hz_lt⟩ | ⟨hk_notreg, sk, hsk, hsk_mx, hz_diff⟩
      · have hend : z4expC L b T0 stopped st' none σu σs w (f' + 1) (z.take (k * L)) z =
            z4bC L b T0 stopped st' none σu σs w (z.take (k * L)) (z.drop (k * L)) := by
          unfold z4expC
          rw [if_pos (List.take_prefix _ _), if_pos hk_reg, List.length_take_of_le hk_len,
            if_pos (by rw [Nat.succ_mul] at hz_lt; omega)]
        rw [hend]
        have hC_bd := hz4bC_norm st' (z.drop (k * L)) hk_reg
        have hshift := dpow_shift (n := n) hd hα_pos.le (a := z.length) (b := k * L) (c := L)
          (by rw [Nat.succ_mul] at hz_lt; omega)
        have hS1 : dR ^ (α * (L : ℝ)) ≤ S_shift := hpow_le_S L (by omega)
        have hanti : dpow n (α * (z.length : ℝ)) ≤ dpow n ((1 - ε) * (z.length : ℝ)) :=
          dpow_anti hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        calc (∏ i ∈ range k, ‖z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
                ((z.take ((i + 1) * L)).drop (i * L))‖) *
              ‖z4bC L b T0 stopped st' none σu σs w (z.take (k * L)) (z.drop (k * L))‖
            ≤ dpow n (α * ((k * L : ℕ) : ℝ)) * M1 :=
              mul_le_mul hprodA hC_bd (norm_nonneg _) (dpow_nonneg _)
          _ ≤ (S_shift * dpow n ((1 - ε) * (z.length : ℝ))) * M1 := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              exact hshift.trans (mul_le_mul hS1 hanti (dpow_nonneg _) (by positivity))
          _ ≤ C1 * dpow n ((1 - ε) * (z.length : ℝ)) := by
              have : M1 ≤ M1 + ML := by linarith
              calc (S_shift * dpow n ((1 - ε) * (z.length : ℝ))) * M1
                  = M1 * S_shift * dpow n ((1 - ε) * (z.length : ℝ)) := by ring
                _ ≤ (M1 + ML) * S_shift * dpow n ((1 - ε) * (z.length : ℝ)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (by linarith) hS_shift_nn) (dpow_nonneg _)
      · have hend : z4expC L b T0 stopped st' none σu σs w (f' + 1) (z.take (k * L)) z =
            (lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
          unfold z4expC
          rw [if_pos (List.take_prefix _ _), if_neg (by rw [hk_notreg]; decide),
            List.length_take_of_le hk_len]
        rw [hend, Complex.norm_real, Real.norm_eq_abs]
        have hlC_bd : |lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L))| ≤ ML := by
          refine (lC_abs_le hM_last hlast_bd fun s_act hs_act => ?_).trans (le_max_left _ _)
          -- `actT = promAt (shortAt ...)` only decreases `mx` along paths.
          have hmx_le_sk : s_act.mx ≤ sk.mx := by
            have haux : ∀ {T₁ T₂ : PTree n} (p : Pos n) {s₁ s₂ : PTree n},
                Prom T₁ T₂ → T₁.sub p = some s₁ → T₂.sub p = some s₂ → s₂.mx ≤ s₁.mx := by
              intro T₁ T₂ p; induction p generalizing T₁ T₂ with
              | nil => intro s₁ s₂ hp h1 h2; rw [sub_nil] at h1 h2; cases h1; cases h2; exact mx_prom_le hp
              | cons i p ih =>
                  intro s₁ s₂ hp h1 h2
                  cases hp with
                  | refl => rw [h1] at h2; cases h2; exact le_rfl
                  | cut => simp [PTree.sub] at h2
                  | node c c' hcc =>
                      rw [sub_cons] at h1 h2; exact ih (hcc i) h1 h2
            exact haux (z.take (k * L)) (prom_promAt _ st') hsk hs_act
          exact hmx_le_sk.trans hsk_mx
        have hshift := dpow_shift (n := n) hd hα_pos.le (a := z.length) (b := k * L) (c := Blast L b)
          (by omega)
        have hS1 : dR ^ (α * (Blast L b : ℝ)) ≤ S_shift := hpow_le_S (Blast L b) (by omega)
        have hanti : dpow n (α * (z.length : ℝ)) ≤ dpow n ((1 - ε) * (z.length : ℝ)) :=
          dpow_anti hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        calc (∏ i ∈ range k, ‖z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
                ((z.take ((i + 1) * L)).drop (i * L))‖) *
              |lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L))|
            ≤ dpow n (α * ((k * L : ℕ) : ℝ)) * ML :=
              mul_le_mul hprodA hlC_bd (abs_nonneg _) (dpow_nonneg _)
          _ ≤ (S_shift * dpow n ((1 - ε) * (z.length : ℝ))) * ML := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              exact hshift.trans (mul_le_mul hS1 hanti (dpow_nonneg _) (by positivity))
          _ ≤ C1 * dpow n ((1 - ε) * (z.length : ℝ)) := by
              have : ML ≤ M1 + ML := by linarith
              calc (S_shift * dpow n ((1 - ε) * (z.length : ℝ))) * ML
                  = ML * S_shift * dpow n ((1 - ε) * (z.length : ℝ)) := by ring
                _ ≤ (M1 + ML) * S_shift * dpow n ((1 - ε) * (z.length : ℝ)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (by linarith) hS_shift_nn) (dpow_nonneg _)
    · rw [if_neg hz_act, norm_zero]
      exact mul_nonneg hC1_nn (dpow_nonneg _)
  -- =========================================================================
  -- BOUND 2: `‖z4DO_K ... none ... z‖ ≤ C2 * ∑ y ∈ S, dpow n ((1 - ε) * unionLen [z, y])`
  -- =========================================================================
  have hBound2 : ∀ (st' : Pos n → Bool) (z : Pos n),
      ‖z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z‖ ≤
        C2 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
    intro st' z
    by_cases hhit : ∃ y ∈ S, y <+: z
    · obtain ⟨y₀, hy₀S, hy₀z⟩ := hhit
      unfold z4DO_K
      calc ‖z4K L b Bbuf ω none T0 J stopped st' σu σs w z -
              z4KOrig L b Bbuf ω none T0 J st' σu σs z‖
          ≤ ‖z4K L b Bbuf ω none T0 J stopped st' σu σs w z‖ +
              ‖z4KOrig L b Bbuf ω none T0 J st' σu σs z‖ := norm_sub_le _ _
        _ ≤ C1 * dpow n ((1 - ε) * (unionLen [z] : ℝ)) +
              C_K6 * dpow n ((1 - ε) * (unionLen [z] : ℝ)) :=
            add_le_add (hBound1 st' z) (hK0_first st' z)
        _ = (C1 + C_K6) * dpow n ((1 - ε) * (unionLen [z, y₀] : ℝ)) := by
            rw [unionLen_pair_of_prefix hy₀z]; ring
        _ ≤ C2 * dpow n ((1 - ε) * (unionLen [z, y₀] : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (dpow_nonneg _)
        _ ≤ C2 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun y => dpow n ((1 - ε) * (unionLen [z, y] : ℝ)))
                (fun y _ => dpow_nonneg _) hy₀S) hC2_nn
    · push Not at hhit
      by_cases hz0 : z ∈ nodes T0
      · obtain ⟨k, hk_len, hk_prev0, hk_end⟩ := piece_decomp_T0 hL1 hbal hz0
        have hk_prev : ∀ j < k, isRegOf L b T0 stopped (z.take (j * L)) = true := fun j hj =>
          (isRegOf_stopped_iff T0 W θ _).mpr ⟨hk_prev0 j hj,
            fun y hyS hpref => hhit y hyS (hpref.trans (List.take_prefix _ _))⟩
        have hkf : k + 1 ≤ z.length + 1 := by
          have : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
          omega
        -- Common helper for telescoping a product of `m` regular factors (`m = k` or `m = k + 1`).
        have htele : ∀ (m : ℕ) (a bF : ℕ → ℂ),
            k ≤ m → m ≤ k + 1 →
            (∀ j < m, isRegOf L b T0 stopped (z.take (j * L)) = true) →
            (∀ j < m, ‖a j‖ ≤ (if j < k then dpow n (α * (L : ℝ)) else M1)) →
            (∀ j < m, ‖bF j‖ ≤ (if j < k then dpow n (α * (L : ℝ)) else M1)) →
            (∀ j < m, ‖a j - bF j‖ ≤ M * (bw * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
              dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)))) →
            z.length ≤ k * L + Blast L b →
            ‖(∏ i ∈ range m, a i) - (∏ i ∈ range m, bF i)‖ ≤
              (C_poly * (M1 * M * bw * S_shift)) *
                ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
          intro m a bF hkm hmk _ ha hbF hdiff hz_le
          let B : ℕ → ℝ := fun i => if i < k then dpow n (α * (L : ℝ)) else M1
          let D : ℕ → ℝ := fun j => M * (bw * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
            dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)))
          have hB0 : ∀ i < m, 0 ≤ B i := fun i _ => by
            simp only [B]; split_ifs
            · exact dpow_nonneg _
            · linarith
          have hstep := norm_prod_sub_prod_le a bF B D hB0 ha hbF hdiff
          have hterm : ∀ j ∈ range m, (∏ i ∈ (range m).erase j, B i) * D j ≤
              (M1 * M * bw * S_shift) * dpow n ((ε / 2) * (k : ℝ)) *
                ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
            intro j hj
            have hjm : j < m := Finset.mem_range.mp hj
            have hcard_le : k ≤ (((range m).erase j) ∩ range k).card + 1 := by
              have hsub_rk : (range k).erase j ⊆ ((range m).erase j) ∩ range k := by
                intro i hi
                have hne := (Finset.mem_erase.mp hi).1
                have hik := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩,
                    Finset.mem_range.mpr hik⟩
              have := Finset.card_le_card hsub_rk
              by_cases hjk : j < k
              · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hjk), Finset.card_range] at this
                omega
              · rw [Finset.erase_eq_of_notMem (by simp [hjk]), Finset.card_range] at this
                omega
            have hprodB := hprod_reg k m hmk ((range m).erase j) 1
              (Finset.erase_subset j (range m)) hcard_le
            have hD0 : 0 ≤ D j :=
              mul_nonneg hM0 (mul_nonneg hbw_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
            have hmul1 : (∏ i ∈ (range m).erase j, B i) * D j ≤
                (M1 * M * bw) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                  dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                    dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) := by
              calc (∏ i ∈ (range m).erase j, B i) * D j
                  ≤ (M1 * dpow n (α * (((k - 1) * L : ℕ) : ℝ))) * D j :=
                    mul_le_mul_of_nonneg_right hprodB hD0
                _ = (M1 * M * bw) * (dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                      ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                        dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))) := by
                    simp only [D]; ring
                _ = _ := by rw [Finset.mul_sum]
            refine hmul1.trans ?_
            have hsum_y : ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                  dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) ≤
                S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                  ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
              rw [Finset.mul_sum]
              refine (Finset.sum_le_sum fun y hy => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                  fun y _ _ => mul_nonneg (mul_nonneg (by positivity) (dpow_nonneg _))
                    (dpow_nonneg _))
              have hjy : z.take (j * L) <+: y := (Finset.mem_filter.mp hy).2
              have hlen_j : (z.take (j * L)).length = j * L :=
                List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
              have hu_le : unionLen [z, y] ≤
                  ((k - 1) * L + (y.length - (j * L + L))) + (2 * L + Blast L b) := by
                have h1 := unionLen_pair_le_of_prefix (List.take_prefix (j * L) z) hjy
                rw [hlen_j] at h1
                have hk_split : k * L ≤ (k - 1) * L + L := by
                  rcases k with _ | k'
                  · simp
                  · simp [Nat.add_mul]
                omega
              have hanti1 : dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) ≤
                  dpow n (α * ((y.length - (j * L + L) : ℕ) : ℝ)) :=
                dpow_anti hd (mul_le_mul_of_nonneg_right h1mσ4_ge_α (Nat.cast_nonneg _))
              have hcomb : dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                    dpow n (α * ((y.length - (j * L + L) : ℕ) : ℝ)) =
                  dpow n (α * (((k - 1) * L + (y.length - (j * L + L)) : ℕ) : ℝ)) := by
                rw [← dpow_add]; congr 1; push_cast; ring
              have hshift := dpow_shift (n := n) hd hα_pos.le hu_le
              have hS1 : dR ^ (α * ((2 * L + Blast L b : ℕ) : ℝ)) ≤ S_shift :=
                hpow_le_S (2 * L + Blast L b) (by omega)
              have hkle_u : k ≤ unionLen [z, y] :=
                le_trans (Nat.le_mul_of_pos_right k (by omega))
                  (le_trans hk_len (length_le_unionLen_pair z y))
              have hanti_k : dpow n ((ε / 2) * (unionLen [z, y] : ℝ)) ≤
                  dpow n ((ε / 2) * (k : ℝ)) :=
                dpow_anti hd (mul_le_mul_of_nonneg_left (by exact_mod_cast hkle_u) (by linarith))
              calc dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                    dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))
                  ≤ dpow n (α * (((k - 1) * L + (y.length - (j * L + L)) : ℕ) : ℝ)) := by
                    rw [← hcomb]; exact mul_le_mul_of_nonneg_left hanti1 (dpow_nonneg _)
                _ ≤ S_shift * dpow n (α * (unionLen [z, y] : ℝ)) :=
                    hshift.trans (mul_le_mul_of_nonneg_right hS1 (dpow_nonneg _))
                _ = S_shift * (dpow n ((ε / 2) * (unionLen [z, y] : ℝ)) *
                      dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) := by
                    rw [hα_def, dpow_split_eps]
                _ ≤ S_shift * (dpow n ((ε / 2) * (k : ℝ)) *
                      dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hanti_k (dpow_nonneg _)) hS_shift_nn
                _ = S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                      dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by ring
            have hM1Mbw : 0 ≤ M1 * M * bw := by positivity
            calc (M1 * M * bw) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                    dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                      dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))
                ≤ (M1 * M * bw) * (S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                    ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) :=
                  mul_le_mul_of_nonneg_left hsum_y hM1Mbw
              _ = _ := by ring
          calc ‖(∏ i ∈ range m, a i) - (∏ i ∈ range m, bF i)‖
              ≤ ∑ j ∈ range m, (∏ i ∈ (range m).erase j, B i) * D j := hstep
            _ ≤ ∑ _j ∈ range m, (M1 * M * bw * S_shift) * dpow n ((ε / 2) * (k : ℝ)) *
                  ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) :=
                Finset.sum_le_sum hterm
            _ = (m : ℝ) * dpow n ((ε / 2) * (k : ℝ)) *
                  ((M1 * M * bw * S_shift) *
                    ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ C_poly * ((M1 * M * bw * S_shift) *
                  ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
                have hm_le_sq : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
                  have hm1 : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hmk
                  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
                  nlinarith
                exact (mul_le_mul_of_nonneg_right hm_le_sq (dpow_nonneg _)).trans (hpoly k)
            _ = _ := by ring
        -- Now apply `htele` to the regular vs last-piece case for `z`.
        obtain ⟨f', hf'⟩ : ∃ f', z.length + 1 - k = f' + 1 := ⟨z.length - k, by omega⟩
        rcases hk_end with ⟨hk_reg0, hz_lt⟩ | ⟨hk_last, hz_diff⟩
        · have hk_reg : isRegOf L b T0 stopped (z.take (k * L)) = true :=
            (isRegOf_stopped_iff T0 W θ _).mpr ⟨hk_reg0,
              fun y hyS hp => hhit y hyS (hp.trans (List.take_prefix _ _))⟩
          obtain ⟨sk, -, -, hprom_k, hmn_pk, -, -, hact_k, hmn_actk⟩ :=
            reg_sub_margins hL1 hb2 T0 W θ st' hk_reg
          have hz_lt' : z.length < k * L + L := by rw [Nat.succ_mul] at hz_lt; exact hz_lt
          have hz_act : z ∈ nodes (actT b T0 stopped st') := by
            obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := promAt
              (shortAt b sk (fun δ => stoppedFn L b T0 W θ (z.take (k * L) ++ δ)))
              (fun δ => st' (z.take (k * L) ++ δ))) (z.drop (k * L))
              (by rw [List.length_drop]; omega)
            obtain ⟨cv, rfl⟩ := mn_pos_iff.mp (by rw [List.length_drop] at hmsv; omega : 1 ≤ sv.mn)
            rw [mem_nodes_iff_sub]
            refine ⟨cv, ?_⟩
            rw [← List.take_append_drop (k * L) z, sub_append _ _ hact_k]
            exact hsv
          have hz_orig : z ∈ nodes (promAt T0 st') := by
            obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := promAt sk (fun δ => st' (z.take (k * L) ++ δ)))
              (z.drop (k * L)) (by rw [List.length_drop]; omega)
            obtain ⟨cv, rfl⟩ := mn_pos_iff.mp (by rw [List.length_drop] at hmsv; omega : 1 ≤ sv.mn)
            rw [mem_nodes_iff_sub]
            refine ⟨cv, ?_⟩
            rw [← List.take_append_drop (k * L) z, sub_append _ _ hprom_k]
            exact hsv
          let a : ℕ → ℂ := fun i =>
            if i < k then z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
              ((z.take ((i + 1) * L)).drop (i * L))
            else z4bC L b T0 stopped st' none σu σs w (z.take (k * L)) (z.drop (k * L))
          let bF : ℕ → ℂ := fun i =>
            if i < k then (bA L (promAt T0 st') none σu σs (z.take (i * L))
              ((z.take ((i + 1) * L)).drop (i * L)) : ℂ)
            else (bC L (promAt T0 st') none σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)
          have hK_eq : z4K L b Bbuf ω none T0 J stopped st' σu σs w z = ∏ i ∈ range (k + 1), a i := by
            simp only [z4K, z4C, if_pos hz_act]
            have hc := z4expC_chain hL1 T0 stopped st' σu σs w z k 0 (z.length + 1) hkf
              (by simpa using hk_len) (by simpa using hk_prev)
            simp only [zero_add, Nat.zero_mul, List.take_zero] at hc
            rw [hc, hf']
            have hend : z4expC L b T0 stopped st' none σu σs w (f' + 1) (z.take (k * L)) z =
                z4bC L b T0 stopped st' none σu σs w (z.take (k * L)) (z.drop (k * L)) := by
              unfold z4expC
              rw [if_pos (List.take_prefix _ _), if_pos hk_reg, List.length_take_of_le hk_len,
                if_pos hz_lt']
            rw [hend, Finset.prod_range_succ]
            refine congrArg₂ (fun a b : ℂ => a * b) ?_ ?_
            · exact Finset.prod_congr rfl fun i hi => by simp [a, Finset.mem_range.mp hi]
            · simp [a]
          have hK0_eq : z4KOrig L b Bbuf ω none T0 J st' σu σs z = ∏ i ∈ range (k + 1), bF i := by
            simp only [z4KOrig, k3C, if_pos hz_orig]
            have hc := expC_chain hL1 (promAt T0 st') (isRegOf L b T0 (fun _ => false)) σu σs z k 0
              (z.length + 1) hkf (by simpa using hk_len)
              (fun i hi => by simpa using (isRegOf_false_iff T0 _).mpr (hk_prev0 i hi))
            simp only [zero_add, Nat.zero_mul, List.take_zero] at hc
            rw [hc, hf']
            have hend : expC L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) none σu σs (f' + 1)
                (z.take (k * L)) z =
                bC L (promAt T0 st') none σu σs (z.take (k * L)) (z.drop (k * L)) := by
              unfold expC
              rw [if_pos (List.take_prefix _ _), if_pos ((isRegOf_false_iff T0 _).mpr hk_reg0),
                List.length_take_of_le hk_len, if_pos hz_lt']
            rw [hend, Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_range_succ]
            refine congrArg₂ (fun a b : ℂ => a * b) ?_ ?_
            · exact Finset.prod_congr rfl fun i hi => by simp [bF, Finset.mem_range.mp hi]
            · simp [bF]
          unfold z4DO_K
          rw [hK_eq, hK0_eq]
          have hmain := htele (k + 1) a bF (by omega) le_rfl
            (fun j hj => by
              by_cases hjk : j < k
              · exact hk_prev j hjk
              · have : j = k := by omega
                subst this; exact hk_reg)
            (fun j hj => by
              simp only [a]; split_ifs with hjk
              · exact hz4bA_norm st' _ (hk_prev j hjk)
              · exact hz4bC_norm st' _ hk_reg)
            (fun j hj => by
              simp only [bF]; split_ifs with hjk
              · exact hbA0_norm st' _ (hk_prev j hjk)
              · exact hbC0_norm st' _ hk_reg)
            (fun j hj => by
              have hlen_j : (z.take (j * L)).length = j * L :=
                List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
              simp only [a, bF]; split_ifs with hjk
              · simpa [hlen_j] using hz4bA_sub_bA st' _ (hk_prev j hjk)
              · have : j = k := by omega
                subst this; simpa [hlen_j] using hz4bC_sub_bC st' _ hk_reg)
            (by unfold Blast; omega)
          refine hmain.trans (mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
          calc C_poly * (M1 * M * bw * S_shift)
              ≤ C_poly * (M1 * M * bw * S_shift * ML) := by
                have hnn : 0 ≤ C_poly * (M1 * M * bw * S_shift) := by positivity
                nlinarith [hML_ge1]
            _ ≤ C2 := le_max_left _ _
        · -- Last piece `r_k` with no ancestor in `S`: `(actT ...).sub r_k = (promAt T0 ...).sub r_k`.
          have hnoS_k : ∀ y ∈ S, ¬ (y <+: z.take (k * L)) := fun y hyS hp =>
            hhit y hyS (hp.trans (List.take_prefix _ _))
          obtain ⟨sk, hsk, -, hact_k, hprom_k⟩ := last_piece_agree hL1 hb2 T0 W θ st' hk_last hnoS_k
          have hmem_iff : z ∈ nodes (actT b T0 stopped st') ↔ z ∈ nodes (promAt T0 st') := by
            rw [mem_nodes_iff_sub, mem_nodes_iff_sub, ← List.take_append_drop (k * L) z,
              sub_append _ _ hact_k, sub_append _ _ hprom_k]
          by_cases hz_act : z ∈ nodes (actT b T0 stopped st')
          · have hz_orig : z ∈ nodes (promAt T0 st') := hmem_iff.mp hz_act
            have hk_notreg : isRegOf L b T0 stopped (z.take (k * L)) = false :=
              Bool.eq_false_iff.mpr fun h =>
                layoutT0_last_no_reg_below hL1 T0 hk_last ((isRegOf_stopped_iff T0 W θ _).mp h).1
                  List.prefix_rfl
            have hk_notreg0 : isRegOf L b T0 (fun _ => false) (z.take (k * L)) = false :=
              Bool.eq_false_iff.mpr fun h =>
                layoutT0_last_no_reg_below hL1 T0 hk_last ((isRegOf_false_iff T0 _).mp h)
                  List.prefix_rfl
            have hlC_eq : lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) =
                lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L)) := by
              unfold lC; rw [hact_k, hprom_k]
            have hlC_bd : |lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L))| ≤ ML := by
              refine (lC_abs_le hM_last hlast_bd fun s' hs' => ?_).trans (le_max_left _ _)
              rw [hprom_k] at hs'; cases hs'
              exact (mx_prom_le (prom_promAt sk _)).trans (layoutT0_last_mx_le hL1 hbal hk_last hsk)
            let a : ℕ → ℂ := fun i => z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
              ((z.take ((i + 1) * L)).drop (i * L))
            let bF : ℕ → ℂ := fun i => (bA L (promAt T0 st') none σu σs (z.take (i * L))
              ((z.take ((i + 1) * L)).drop (i * L)) : ℂ)
            have hK_eq : z4K L b Bbuf ω none T0 J stopped st' σu σs w z =
                (∏ i ∈ range k, a i) *
                  (lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
              simp only [z4K, z4C, if_pos hz_act]
              have hc := z4expC_chain hL1 T0 stopped st' σu σs w z k 0 (z.length + 1) hkf
                (by simpa using hk_len) (by simpa using hk_prev)
              simp only [zero_add, Nat.zero_mul, List.take_zero] at hc
              rw [hc, hf']
              have hend : z4expC L b T0 stopped st' none σu σs w (f' + 1) (z.take (k * L)) z =
                  (lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
                unfold z4expC
                rw [if_pos (List.take_prefix _ _), if_neg (by rw [hk_notreg]; decide),
                  List.length_take_of_le hk_len]
              rw [hend, hlC_eq]
            have hK0_eq : z4KOrig L b Bbuf ω none T0 J st' σu σs z =
                (∏ i ∈ range k, bF i) *
                  (lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
              simp only [z4KOrig, k3C, if_pos hz_orig]
              have hc := expC_chain hL1 (promAt T0 st') (isRegOf L b T0 (fun _ => false)) σu σs z k 0
                (z.length + 1) hkf (by simpa using hk_len)
                (fun i hi => by simpa using (isRegOf_false_iff T0 _).mpr (hk_prev0 i hi))
              simp only [zero_add, Nat.zero_mul, List.take_zero] at hc
              rw [hc, hf']
              have hend : expC L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) none σu σs (f' + 1)
                  (z.take (k * L)) z =
                  lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L)) := by
                unfold expC
                rw [if_pos (List.take_prefix _ _), if_neg (by rw [hk_notreg0]; decide),
                  List.length_take_of_le hk_len]
              rw [hend, Complex.ofReal_mul, Complex.ofReal_prod]
            unfold z4DO_K
            rw [hK_eq, hK0_eq, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hmain := htele k a bF le_rfl (by omega) hk_prev
              (fun j hj => (hz4bA_norm st' _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
              (fun j hj => (hbA0_norm st' _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
              (fun j hj => by
                have hlen_j : (z.take (j * L)).length = j * L :=
                  List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hj.le) hk_len)
                simpa [a, bF, hlen_j] using hz4bA_sub_bA st' _ (hk_prev j hj))
              (by omega)
            calc ‖(∏ i ∈ range k, a i) - (∏ i ∈ range k, bF i)‖ *
                  |lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L))|
                ≤ (C_poly * (M1 * M * bw * S_shift) *
                    ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) * ML :=
                  mul_le_mul hmain hlC_bd (abs_nonneg _)
                    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
              _ = C2_main * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by ring
              _ ≤ C2 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _)
                    (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
          · have hz_orig : z ∉ nodes (promAt T0 st') := mt hmem_iff.mpr hz_act
            unfold z4DO_K z4K z4KOrig z4C k3C
            rw [if_neg hz_act, if_neg hz_orig, Complex.ofReal_zero, sub_self, norm_zero]
            exact mul_nonneg hC2_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
      · -- `z ∉ nodes T0`: both `K` and `K0` are `0`.
        unfold z4DO_K z4K z4KOrig z4C k3C
        have hz_act : z ∉ nodes (actT b T0 stopped st') := fun h =>
          hz0 (nodes_shortAt_subset b T0 stopped (nodes_promAt_subset _ st' h))
        have hz_orig : z ∉ nodes (promAt T0 st') := fun h => hz0 (nodes_promAt_subset T0 st' h)
        rw [if_neg hz_act, if_neg hz_orig, Complex.ofReal_zero, sub_self, norm_zero]
        exact mul_nonneg hC2_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
  -- =========================================================================
  -- BOUND 3: `‖∇_q z4K ... none ... z‖ ≤ C3 * dpow n ((1 - ε) * unionLen [z, q])`
  -- =========================================================================
  have hBound3 : ∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) → ∀ z : Pos n,
      ‖nablaQ (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) st q‖ ≤
        C3 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
    intro q hq z
    by_cases hz_sh : z ∈ nodes (shortAt b T0 stopped)
    · obtain ⟨k, hk_len, hk_prev, hk_end⟩ := piece_decomp_short hL1 hb2 hbal W θ hz_sh
      have hkf : k + 1 ≤ z.length + 1 := by
        have : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
        omega
      -- Helper for `∇_q` of a product of `m` regular factors (`m = k` or `m = k + 1`).
      have htele_q : ∀ (m : ℕ) (a1 a0 : ℕ → ℂ),
          k ≤ m → m ≤ k + 1 →
          (∀ j < m, ‖a1 j‖ ≤ (if j < k then dpow n (α * (L : ℝ)) else M1)) →
          (∀ j < m, ‖a0 j‖ ≤ (if j < k then dpow n (α * (L : ℝ)) else M1)) →
          (∀ j < m, ‖a1 j - a0 j‖ ≤
            if z.take (j * L) <+: q then
              2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ))
            else 0) →
          z.length ≤ k * L + Blast L b →
          ‖(∏ i ∈ range m, a1 i) - (∏ i ∈ range m, a0 i)‖ ≤
            (C_poly * (2 * M1 * M * CZ7' * S_shift)) *
              dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
        intro m a1 a0 hkm hmk ha1 ha0 hdiff hz_le
        let B : ℕ → ℝ := fun i => if i < k then dpow n (α * (L : ℝ)) else M1
        let Q : ℕ → ℝ := fun l => if z.take (l * L) <+: q then
          2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ)) else 0
        have hB0 : ∀ i < m, 0 ≤ B i := fun i _ => by
          simp only [B]; split_ifs
          · exact dpow_nonneg _
          · linarith
        have hstep := norm_prod_sub_prod_le a1 a0 B Q hB0 ha1 ha0 hdiff
        have hterm : ∀ l ∈ range m, (∏ i ∈ (range m).erase l, B i) * Q l ≤
            (2 * M1 * M * CZ7' * S_shift) * dpow n ((ε / 2) * (k : ℝ)) *
              dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
          intro l hl
          have hlm : l < m := Finset.mem_range.mp hl
          by_cases hlq : z.take (l * L) <+: q
          · have hcard_le : k ≤ (((range m).erase l) ∩ range k).card + 1 := by
              have hsub_rk : (range k).erase l ⊆ ((range m).erase l) ∩ range k := by
                intro i hi
                have hne := (Finset.mem_erase.mp hi).1
                have hik := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩,
                    Finset.mem_range.mpr hik⟩
              have := Finset.card_le_card hsub_rk
              by_cases hlk : l < k
              · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hlk), Finset.card_range] at this; omega
              · rw [Finset.erase_eq_of_notMem (by simp [hlk]), Finset.card_range] at this; omega
            have hprodB := hprod_reg k m hmk ((range m).erase l) 1
              (Finset.erase_subset l (range m)) hcard_le
            have hlen_l : (z.take (l * L)).length = l * L :=
              List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
            have hu_le : unionLen [z, q] ≤
                ((k - 1) * L + (q.length - (l * L + L))) + (2 * L + Blast L b) := by
              have h1 := unionLen_pair_le_of_prefix (List.take_prefix (l * L) z) hlq
              rw [hlen_l] at h1
              have hk_split : k * L ≤ (k - 1) * L + L := by
                rcases k with _ | k'
                · simp
                · simp [Nat.add_mul]
              omega
            have hanti1 : dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ)) ≤
                dpow n (α * ((q.length - (l * L + L) : ℕ) : ℝ)) :=
              dpow_anti hd (mul_le_mul_of_nonneg_right h1mσ_ge_α (Nat.cast_nonneg _))
            have hcomb : dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                  dpow n (α * ((q.length - (l * L + L) : ℕ) : ℝ)) =
                dpow n (α * (((k - 1) * L + (q.length - (l * L + L)) : ℕ) : ℝ)) := by
              rw [← dpow_add]; congr 1; push_cast; ring
            have hshift := dpow_shift (n := n) hd hα_pos.le hu_le
            have hS1 : dR ^ (α * ((2 * L + Blast L b : ℕ) : ℝ)) ≤ S_shift :=
              hpow_le_S (2 * L + Blast L b) (by omega)
            have hkle_u : k ≤ unionLen [z, q] :=
              le_trans (Nat.le_mul_of_pos_right k (by omega))
                (le_trans hk_len (length_le_unionLen_pair z q))
            have hanti_k : dpow n ((ε / 2) * (unionLen [z, q] : ℝ)) ≤
                dpow n ((ε / 2) * (k : ℝ)) :=
              dpow_anti hd (mul_le_mul_of_nonneg_left (by exact_mod_cast hkle_u) (by linarith))
            have hQ0 : 0 ≤ Q l := by
              simp only [Q, if_pos hlq]; exact mul_nonneg (by positivity) (dpow_nonneg _)
            calc (∏ i ∈ (range m).erase l, B i) * Q l
                ≤ (M1 * dpow n (α * (((k - 1) * L : ℕ) : ℝ))) *
                    (2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ))) := by
                  simpa only [Q, if_pos hlq] using mul_le_mul_of_nonneg_right hprodB hQ0
              _ = (2 * M1 * M * CZ7') * (dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                    dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ))) := by ring
              _ ≤ (2 * M1 * M * CZ7') * (S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                    dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                          dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ))
                      ≤ dpow n (α * (((k - 1) * L + (q.length - (l * L + L)) : ℕ) : ℝ)) := by
                        rw [← hcomb]; exact mul_le_mul_of_nonneg_left hanti1 (dpow_nonneg _)
                    _ ≤ S_shift * dpow n (α * (unionLen [z, q] : ℝ)) :=
                        hshift.trans (mul_le_mul_of_nonneg_right hS1 (dpow_nonneg _))
                    _ = S_shift * (dpow n ((ε / 2) * (unionLen [z, q] : ℝ)) *
                          dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) := by
                        rw [hα_def, dpow_split_eps]
                    _ ≤ S_shift * (dpow n ((ε / 2) * (k : ℝ)) *
                          dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right hanti_k (dpow_nonneg _)) hS_shift_nn
                    _ = _ := by ring
              _ = _ := by ring
          · simp only [Q, if_neg hlq, mul_zero]
            exact mul_nonneg (mul_nonneg (by positivity) (dpow_nonneg _)) (dpow_nonneg _)
        calc ‖(∏ i ∈ range m, a1 i) - (∏ i ∈ range m, a0 i)‖
            ≤ ∑ l ∈ range m, (∏ i ∈ (range m).erase l, B i) * Q l := hstep
          _ ≤ ∑ _l ∈ range m, (2 * M1 * M * CZ7' * S_shift) * dpow n ((ε / 2) * (k : ℝ)) *
                dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := Finset.sum_le_sum hterm
          _ = (m : ℝ) * dpow n ((ε / 2) * (k : ℝ)) *
                ((2 * M1 * M * CZ7' * S_shift) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ C_poly * ((2 * M1 * M * CZ7' * S_shift) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (dpow_nonneg _))
              have hm_le_sq : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
                have hm1 : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hmk
                have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
                nlinarith
              exact (mul_le_mul_of_nonneg_right hm_le_sq (dpow_nonneg _)).trans (hpoly k)
          _ = _ := by ring
      obtain ⟨f', hf'⟩ : ∃ f', z.length + 1 - k = f' + 1 := ⟨z.length - k, by omega⟩
      rcases hk_end with ⟨hk_reg, hz_lt⟩ | ⟨hk_notreg, sk, hsk, hsk_mx, hz_diff⟩
      · -- Subcase 3A: regular block `r_k`.
        have hz_lt' : z.length < k * L + L := by rw [Nat.succ_mul] at hz_lt; exact hz_lt
        have hz_act : ∀ st', z ∈ nodes (actT b T0 stopped st') := by
          intro st'
          obtain ⟨sk, -, -, -, -, -, -, hact_k, hmn_actk⟩ := reg_sub_margins hL1 hb2 T0 W θ st' hk_reg
          obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := promAt
            (shortAt b sk (fun δ => stoppedFn L b T0 W θ (z.take (k * L) ++ δ)))
            (fun δ => st' (z.take (k * L) ++ δ))) (z.drop (k * L))
            (by rw [List.length_drop]; omega)
          obtain ⟨cv, rfl⟩ := mn_pos_iff.mp (by rw [List.length_drop] at hmsv; omega : 1 ≤ sv.mn)
          rw [mem_nodes_iff_sub]
          refine ⟨cv, ?_⟩
          rw [← List.take_append_drop (k * L) z, sub_append _ _ hact_k]
          exact hsv
        let aF : (Pos n → Bool) → ℕ → ℂ := fun st' i =>
          if i < k then z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
            ((z.take ((i + 1) * L)).drop (i * L))
          else z4bC L b T0 stopped st' none σu σs w (z.take (k * L)) (z.drop (k * L))
        have hK_eq : ∀ st', z4K L b Bbuf ω none T0 J stopped st' σu σs w z =
            ∏ i ∈ range (k + 1), aF st' i := by
          intro st'
          simp only [z4K, z4C, if_pos (hz_act st')]
          have hc := z4expC_chain hL1 T0 stopped st' σu σs w z k 0 (z.length + 1) hkf
            (by simpa using hk_len) (by simpa using hk_prev)
          simp only [zero_add, Nat.zero_mul, List.take_zero] at hc
          rw [hc, hf']
          have hend : z4expC L b T0 stopped st' none σu σs w (f' + 1) (z.take (k * L)) z =
              z4bC L b T0 stopped st' none σu σs w (z.take (k * L)) (z.drop (k * L)) := by
            unfold z4expC
            rw [if_pos (List.take_prefix _ _), if_pos hk_reg, List.length_take_of_le hk_len,
              if_pos hz_lt']
          rw [hend, Finset.prod_range_succ]
          refine congrArg₂ (fun a b : ℂ => a * b) ?_ ?_
          · exact Finset.prod_congr rfl fun i hi => by simp [aF, Finset.mem_range.mp hi]
          · simp [aF]
        dsimp only [nablaQ]
        rw [hK_eq, hK_eq]
        have hmain := htele_q (k + 1) (aF (Function.update st q true)) (aF (Function.update st q false))
          (by omega) le_rfl
          (fun j hj => by
            simp only [aF]; split_ifs with hjk
            · exact hz4bA_norm _ _ (hk_prev j hjk)
            · exact hz4bC_norm _ _ hk_reg)
          (fun j hj => by
            simp only [aF]; split_ifs with hjk
            · exact hz4bA_norm _ _ (hk_prev j hjk)
            · exact hz4bC_norm _ _ hk_reg)
          (fun j hj => by
            have hlen_j : (z.take (j * L)).length = j * L :=
              List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
            by_cases hjk : j < k
            · simp only [aF, if_pos hjk]
              simpa [hlen_j] using ((hblock_nablaQ q hq (hk_prev j hjk)).1 _).1
            · have hjk_eq : j = k := by omega
              subst hjk_eq; simp only [aF, lt_irrefl, ↓reduceIte]
              simpa [hlen_j] using ((hblock_nablaQ q hq hk_reg).2 _).1)
          (by unfold Blast; omega)
        refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (dpow_nonneg _))
        have hnn1 : 0 ≤ C_poly * (2 * M1 * M * CZ7' * S_shift) := by positivity
        have hnn2 : 0 ≤ C_poly * (2 * ML * S_shift) := by positivity
        calc C_poly * (2 * M1 * M * CZ7' * S_shift)
            ≤ C_poly * (2 * M1 * M * CZ7' * S_shift) * ML := by nlinarith [hML_ge1]
          _ ≤ C_poly * (2 * M1 * M * CZ7' * S_shift * ML + 2 * ML * S_shift) := by linarith
      · -- Subcase 3B: last or shortened piece `r_k`.
        let P : (Pos n → Bool) → ℂ := fun st' =>
          ∏ i ∈ range k, z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
            ((z.take ((i + 1) * L)).drop (i * L))
        let Lind : (Pos n → Bool) → ℂ := fun st' =>
          if z ∈ nodes (actT b T0 stopped st') then
            (lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)
          else 0
        have hK_eq : ∀ st', z4K L b Bbuf ω none T0 J stopped st' σu σs w z = P st' * Lind st' := by
          intro st'
          simp only [z4K, z4C, Lind]
          by_cases hz_act : z ∈ nodes (actT b T0 stopped st')
          · rw [if_pos hz_act, if_pos hz_act]
            have hc := z4expC_chain hL1 T0 stopped st' σu σs w z k 0 (z.length + 1) hkf
              (by simpa using hk_len) (by simpa using hk_prev)
            simp only [zero_add, Nat.zero_mul, List.take_zero] at hc
            rw [hc, hf']
            have hend : z4expC L b T0 stopped st' none σu σs w (f' + 1) (z.take (k * L)) z =
                (lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
              unfold z4expC
              rw [if_pos (List.take_prefix _ _), if_neg (by rw [hk_notreg]; decide),
                List.length_take_of_le hk_len]
            rw [hend]
          · rw [if_neg hz_act, if_neg hz_act, mul_zero]
        have hLind_bd : ∀ st', ‖Lind st'‖ ≤ ML := by
          intro st'; simp only [Lind]; split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs]
            refine (lC_abs_le hM_last hlast_bd fun s_act hs_act => ?_).trans (le_max_left _ _)
            have hmx_le_sk : s_act.mx ≤ sk.mx := by
              have haux : ∀ {T₁ T₂ : PTree n} (p : Pos n) {s₁ s₂ : PTree n},
                  Prom T₁ T₂ → T₁.sub p = some s₁ → T₂.sub p = some s₂ → s₂.mx ≤ s₁.mx := by
                intro T₁ T₂ p; induction p generalizing T₁ T₂ with
                | nil => intro s₁ s₂ hp h1 h2; rw [sub_nil] at h1 h2; cases h1; cases h2; exact mx_prom_le hp
                | cons i p ih =>
                    intro s₁ s₂ hp h1 h2
                    cases hp with
                    | refl => rw [h1] at h2; cases h2; exact le_rfl
                    | cut => simp [PTree.sub] at h2
                    | node c c' hcc => rw [sub_cons] at h1 h2; exact ih (hcc i) h1 h2
              exact haux (z.take (k * L)) (prom_promAt _ st') hsk hs_act
            exact hmx_le_sk.trans hsk_mx
          · simp [le_trans zero_le_one hML_ge1]
        have hP_bd : ∀ st', ‖P st'‖ ≤ dpow n (α * ((k * L : ℕ) : ℝ)) := by
          intro st'; simp only [P, norm_prod]
          calc ∏ i ∈ range k, ‖z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
                  ((z.take ((i + 1) * L)).drop (i * L))‖
              ≤ ∏ _i ∈ range k, dpow n (α * (L : ℝ)) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                  (fun i hi => hz4bA_norm st' _ (hk_prev i (Finset.mem_range.mp hi)))
            _ = dpow n (α * ((k * L : ℕ) : ℝ)) := by
                rw [Finset.prod_const, Finset.card_range]
                unfold dpow; rw [← Real.rpow_natCast, ← Real.rpow_mul (d_pos n).le]
                congr 1; push_cast; ring
        have hLind_eq_of_not_pref : ¬ (z.take (k * L) <+: q) →
            Lind (Function.update st q true) = Lind (Function.update st q false) := by
          intro hnq
          cases k with
          | zero => exact absurd (by simp : z.take (0 * L) <+: q) hnq
          | succ k' =>
              have hr_par : isRegOf L b T0 stopped (z.take (k' * L)) = true :=
                hk_prev k' (Nat.lt_succ_self k')
              obtain ⟨-, -, hsh_pp⟩ := reg_strict_prefix_mn hL1 hb2 T0 W θ hr_par
              obtain ⟨sp, -, -, -, -, hsh_p, hmn_shp, -, -⟩ :=
                reg_sub_margins hL1 hb2 T0 W θ st hr_par
              have hsh_pre : ∀ i < (z.take ((k' + 1) * L)).length, ∀ s',
                  (shortAt b T0 stopped).sub ((z.take ((k' + 1) * L)).take i) = some s' →
                  2 ≤ s'.mn := by
                intro i hi s' hs'
                have hlen_k : (z.take ((k' + 1) * L)).length = (k' + 1) * L :=
                  List.length_take_of_le hk_len
                have hlen_p : (z.take (k' * L)).length = k' * L :=
                  List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                by_cases hip : i < k' * L
                · have h1 : (z.take ((k' + 1) * L)).take i = (z.take (k' * L)).take i := by
                    rw [List.take_take, List.take_take, min_eq_left (by omega),
                      min_eq_left (by omega)]
                  rw [h1] at hs'; exact hsh_pp i (by omega) s' hs'
                · have htake : (z.take ((k' + 1) * L)).take i =
                      z.take (k' * L) ++ ((z.take ((k' + 1) * L)).take i).drop (k' * L) := by
                    have h1 : ((z.take ((k' + 1) * L)).take i).take (k' * L) = z.take (k' * L) := by
                      rw [List.take_take, List.take_take, min_eq_left (by omega),
                        min_eq_left (by omega)]
                    conv_lhs => rw [← List.take_append_drop (k' * L) ((z.take ((k' + 1) * L)).take i), h1]
                  rw [htake, sub_append _ _ hsh_p] at hs'
                  have hdrop_le : (((z.take ((k' + 1) * L)).take i).drop (k' * L)).length ≤ L := by
                    simp only [List.length_drop, List.length_take, hlen_k, min_eq_left (by omega : i ≤ (k' + 1) * L)]
                    have : (k' + 1) * L = k' * L + L := by ring
                    omega
                  have := mn_sub_le _ hs'; omega
              have hsub_eq : (actT b T0 stopped (Function.update st q true)).sub (z.take ((k' + 1) * L)) =
                  (actT b T0 stopped (Function.update st q false)).sub (z.take ((k' + 1) * L)) := by
                unfold actT
                rw [promAt_sub _ _ _ sk hsk hsh_pre, promAt_sub _ _ _ sk hsk hsh_pre]
                congr 2; funext δ
                have hne : z.take ((k' + 1) * L) ++ δ ≠ q := fun h => hnq ⟨δ, h⟩
                simp [Function.update, hne]
              have hmem_eq : (z ∈ nodes (actT b T0 stopped (Function.update st q true))) ↔
                  (z ∈ nodes (actT b T0 stopped (Function.update st q false))) := by
                rw [mem_nodes_iff_sub, mem_nodes_iff_sub, ← List.take_append_drop ((k' + 1) * L) z]
                cases h1 : (actT b T0 stopped (Function.update st q true)).sub (z.take ((k' + 1) * L)) with
                | none =>
                    have h2 : (actT b T0 stopped (Function.update st q false)).sub (z.take ((k' + 1) * L)) = none :=
                      hsub_eq.symm.trans h1
                    have hnone : ∀ {T : PTree n} (a b : Pos n), T.sub a = none → T.sub (a ++ b) = none := by
                      intro T a; induction a generalizing T with
                      | nil => intro b h; simp at h
                      | cons j a ih =>
                          intro b h; cases T with
                          | leaf => simp [PTree.sub]
                          | node c => rw [List.cons_append, sub_cons]; rw [sub_cons] at h; exact ih b h
                    rw [hnone _ _ h1, hnone _ _ h2]
                | some sa =>
                    have h2 : (actT b T0 stopped (Function.update st q false)).sub (z.take ((k' + 1) * L)) = some sa :=
                      hsub_eq.symm.trans h1
                    rw [sub_append _ _ h1, sub_append _ _ h2]
              simp only [Lind]
              by_cases hm : z ∈ nodes (actT b T0 stopped (Function.update st q true))
              · rw [if_pos hm, if_pos (hmem_eq.mp hm)]
                congr 1; unfold lC; rw [hsub_eq]
              · rw [if_neg hm, if_neg (mt hmem_eq.mpr hm)]
        dsimp only [nablaQ]
        rw [hK_eq, hK_eq]
        have hdecomp : P (Function.update st q true) * Lind (Function.update st q true) -
              P (Function.update st q false) * Lind (Function.update st q false) =
            (P (Function.update st q true) - P (Function.update st q false)) *
              Lind (Function.update st q true) +
            P (Function.update st q false) *
              (Lind (Function.update st q true) - Lind (Function.update st q false)) := by ring
        rw [hdecomp]
        have ht1 : ‖(P (Function.update st q true) - P (Function.update st q false)) *
              Lind (Function.update st q true)‖ ≤
            (C_poly * (2 * M1 * M * CZ7' * S_shift * ML)) *
              dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
          rw [norm_mul]
          have hP_diff := htele_q k
            (fun i => z4bA L b T0 stopped (Function.update st q true) none σu σs w (z.take (i * L))
              ((z.take ((i + 1) * L)).drop (i * L)))
            (fun i => z4bA L b T0 stopped (Function.update st q false) none σu σs w (z.take (i * L))
              ((z.take ((i + 1) * L)).drop (i * L)))
            le_rfl (by omega)
            (fun j hj => (hz4bA_norm _ _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
            (fun j hj => (hz4bA_norm _ _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
            (fun j hj => by
              have hlen_j : (z.take (j * L)).length = j * L :=
                List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hj.le) hk_len)
              simpa [hlen_j] using ((hblock_nablaQ q hq (hk_prev j hj)).1 _).1)
            (by omega)
          calc ‖P (Function.update st q true) - P (Function.update st q false)‖ *
                ‖Lind (Function.update st q true)‖
              ≤ (C_poly * (2 * M1 * M * CZ7' * S_shift) *
                  dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) * ML :=
                mul_le_mul hP_diff (hLind_bd _) (norm_nonneg _) (mul_nonneg (by positivity) (dpow_nonneg _))
            _ = _ := by ring
        have ht2 : ‖P (Function.update st q false) *
              (Lind (Function.update st q true) - Lind (Function.update st q false))‖ ≤
            (C_poly * (2 * ML * S_shift)) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
          by_cases hkq : z.take (k * L) <+: q
          · rw [norm_mul]
            have hq_leaf : q.drop (k * L) ∈ leaves sk := by
              rw [mem_leaves_iff_sub] at hq ⊢
              rw [← sub_append (z.take (k * L)) (q.drop (k * L)) hsk]
              have : z.take (k * L) ++ q.drop (k * L) = q := by
                obtain ⟨t, ht⟩ := hkq
                have hlen_k : (z.take (k * L)).length = k * L := List.length_take_of_le hk_len
                have hdrop : (z.take (k * L) ++ t).drop (z.take (k * L)).length = t := List.drop_left
                rw [hlen_k, ht] at hdrop
                rw [hdrop, ht]
              rwa [this]
            have hq_diff : q.length - k * L ≤ Blast L b := by
              have := length_le_mx_of_mem_leaves hq_leaf
              rw [List.length_drop] at this; omega
            have hu_le : unionLen [z, q] ≤ k * L + 2 * Blast L b := by
              have h1 := unionLen_pair_le_of_prefix (List.take_prefix (k * L) z) hkq
              rw [List.length_take_of_le hk_len] at h1; omega
            have hshift := dpow_shift (n := n) hd hα_pos.le hu_le
            have hS1 : dR ^ (α * ((2 * Blast L b : ℕ) : ℝ)) ≤ S_shift :=
              hpow_le_S (2 * Blast L b) (by omega)
            have hanti : dpow n (α * (unionLen [z, q] : ℝ)) ≤
                dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) :=
              dpow_anti hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
            have hLd : ‖Lind (Function.update st q true) - Lind (Function.update st q false)‖ ≤ 2 * ML := by
              have h1 := hLind_bd (Function.update st q true)
              have h0 := hLind_bd (Function.update st q false)
              exact (norm_sub_le _ _).trans (by linarith)
            calc ‖P (Function.update st q false)‖ *
                  ‖Lind (Function.update st q true) - Lind (Function.update st q false)‖
                ≤ dpow n (α * ((k * L : ℕ) : ℝ)) * (2 * ML) :=
                  mul_le_mul (hP_bd _) hLd (norm_nonneg _) (dpow_nonneg _)
              _ ≤ (S_shift * dpow n ((1 - ε) * (unionLen [z, q] : ℝ))) * (2 * ML) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
                  exact hshift.trans (mul_le_mul hS1 hanti (dpow_nonneg _) (by positivity))
              _ = (2 * ML * S_shift) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by ring
              _ ≤ (C_poly * (2 * ML * S_shift)) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by
                  have hnn : 0 ≤ (2 * ML * S_shift) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) :=
                    mul_nonneg (by positivity) (dpow_nonneg _)
                  nlinarith [hC_poly1]
          · rw [hLind_eq_of_not_pref hkq, sub_self, mul_zero, norm_zero]
            exact mul_nonneg (by positivity) (dpow_nonneg _)
        calc ‖(P (Function.update st q true) - P (Function.update st q false)) *
                Lind (Function.update st q true) +
              P (Function.update st q false) *
                (Lind (Function.update st q true) - Lind (Function.update st q false))‖
            ≤ ‖(P (Function.update st q true) - P (Function.update st q false)) *
                Lind (Function.update st q true)‖ +
              ‖P (Function.update st q false) *
                (Lind (Function.update st q true) - Lind (Function.update st q false))‖ :=
              norm_add_le _ _
          _ ≤ (C_poly * (2 * M1 * M * CZ7' * S_shift * ML)) *
                dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) +
              (C_poly * (2 * ML * S_shift)) * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) :=
              add_le_add ht1 ht2
          _ = C3 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) := by ring
    · -- `z ∉ nodes (shortAt b T0 stopped)`: `K = 0` for all `st'`.
      dsimp only [nablaQ, z4K, z4C]
      have hnot : ∀ st', z ∉ nodes (actT b T0 stopped st') := fun st' h =>
        hz_sh (nodes_promAt_subset _ st' h)
      rw [if_neg (hnot _), if_neg (hnot _), sub_self, norm_zero]
      exact mul_nonneg hC3_nn (dpow_nonneg _)
  -- =========================================================================
  -- BOUND 4: `‖∇_q z4DO_K ... none ... z‖ ≤ C4 * ∑ y ∈ S, dpow n ((1 - ε) * unionLen [z, q, y])`
  -- =========================================================================
  have hBound4 : ∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) → ∀ z : Pos n,
      ‖nablaQ (fun st' => z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z) st q‖ ≤
        C4 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
    intro q hq z
    have htri_of_S : ∀ y₀ ∈ S, unionLen [z, q, y₀] = unionLen [z, q] →
        ‖nablaQ (fun st' => z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z) st q‖ ≤
          C4 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
      intro y₀ hy₀S hulen
      have hsub : nablaQ (fun st' => z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z) st q =
          nablaQ (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) st q -
          nablaQ (fun st' => z4KOrig L b Bbuf ω none T0 J st' σu σs z) st q := by
        simp only [nablaQ, z4DO_K]; ring
      rw [hsub]
      calc ‖nablaQ (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) st q -
              nablaQ (fun st' => z4KOrig L b Bbuf ω none T0 J st' σu σs z) st q‖
          ≤ ‖nablaQ (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) st q‖ +
              ‖nablaQ (fun st' => z4KOrig L b Bbuf ω none T0 J st' σu σs z) st q‖ :=
            norm_sub_le _ _
        _ ≤ C3 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) +
              C_K6 * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) :=
            add_le_add (hBound3 q hq z) (hK0_term q z)
        _ = (C3 + C_K6) * dpow n ((1 - ε) * (unionLen [z, q, y₀] : ℝ)) := by rw [hulen]; ring
        _ ≤ C4 * dpow n ((1 - ε) * (unionLen [z, q, y₀] : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (dpow_nonneg _)
        _ ≤ C4 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun y => dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)))
                (fun y _ => dpow_nonneg _) hy₀S) hC4_nn
    by_cases hhit_z : ∃ y ∈ S, y <+: z
    · obtain ⟨y₀, hy₀S, hy₀z⟩ := hhit_z
      exact htri_of_S y₀ hy₀S (unionLen_triple_of_prefix_fst hy₀z)
    · by_cases hhit_q : ∃ y ∈ S, y <+: q
      · obtain ⟨y₀, hy₀S, hy₀q⟩ := hhit_q
        exact htri_of_S y₀ hy₀S (unionLen_triple_of_prefix_snd hy₀q)
      · push Not at hhit_z hhit_q
        by_cases hz0 : z ∈ nodes T0
        · obtain ⟨k, hk_len, hk_prev0, hk_end⟩ := piece_decomp_T0 hL1 hbal hz0
          have hk_prev : ∀ j < k, isRegOf L b T0 stopped (z.take (j * L)) = true := fun j hj =>
            (isRegOf_stopped_iff T0 W θ _).mpr ⟨hk_prev0 j hj,
              fun y hyS hp => hhit_z y hyS (hp.trans (List.take_prefix _ _))⟩
          have hkf : k + 1 ≤ z.length + 1 := by
            have : k ≤ k * L := Nat.le_mul_of_pos_right k (by omega)
            omega
          -- Mixed difference bound for a product of `m` regular factors (`m = k` or `m = k + 1`).
          have hmix_prod : ∀ (m : ℕ) (a1 a0 b1 b0 : ℕ → ℂ),
              k ≤ m → m ≤ k + 1 →
              (∀ j < m, ‖a1 j‖ ≤ (if j < k then dpow n (α * (L : ℝ)) else M1)) →
              (∀ j < m, ‖a0 j‖ ≤ (if j < k then dpow n (α * (L : ℝ)) else M1)) →
              (∀ j < m, ‖b1 j‖ ≤ (if j < k then dpow n (α * (L : ℝ)) else M1)) →
              (∀ j < m, ‖b0 j‖ ≤ (if j < k then dpow n (α * (L : ℝ)) else M1)) →
              (∀ j < m, ‖a1 j - b1 j‖ ≤ M * (bw * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)))) →
              (∀ j < m, ‖a0 j - b0 j‖ ≤ M * (bw * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)))) →
              (∀ j < m, ‖a1 j - a0 j‖ ≤ if z.take (j * L) <+: q then
                2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) else 0) →
              (∀ j < m, ‖b1 j - b0 j‖ ≤ if z.take (j * L) <+: q then
                2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) else 0) →
              (∀ j < m, ‖(a1 j - b1 j) - (a0 j - b0 j)‖ ≤
                (if h : z.take (j * L) <+: q ∧ j * L + L ≤ q.length then
                  M * C_Z7 * ∑ y ∈ S.filter (fun y => q.take (j * L + L) <+: y),
                    dpow n ((1 - σ) * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ))
                else 0) +
                (if z.take (j * L) <+: q then
                  M * (2 * CZ7' * bw) * dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) *
                    ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                      dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))
                else 0)) →
              z.length ≤ k * L + Blast L b →
              ‖((∏ i ∈ range m, a1 i) - (∏ i ∈ range m, b1 i)) -
                  ((∏ i ∈ range m, a0 i) - (∏ i ∈ range m, b0 i))‖ ≤
                C_poly * ((M1 * M * (C_Z7 + 2 * CZ7' * bw) +
                  M1 * (M * bw) * (2 * M * CZ7')) * S_shift) *
                  ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
            intro m a1 a0 b1 b0 hkm hmk ha1 ha0 hb1 hb0 hD1 hD0 hQa hQb hDQ hz_le
            let B : ℕ → ℝ := fun i => if i < k then dpow n (α * (L : ℝ)) else M1
            let D : ℕ → ℝ := fun j => M * (bw * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
              dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)))
            let Q : ℕ → ℝ := fun l => if z.take (l * L) <+: q then
              2 * M * CZ7' * dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ)) else 0
            let DQ : ℕ → ℝ := fun j =>
              (if h : z.take (j * L) <+: q ∧ j * L + L ≤ q.length then
                M * C_Z7 * ∑ y ∈ S.filter (fun y => q.take (j * L + L) <+: y),
                  dpow n ((1 - σ) * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ))
              else 0) +
              (if z.take (j * L) <+: q then
                M * (2 * CZ7' * bw) * dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) *
                  ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                    dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))
              else 0)
            have hB0 : ∀ i < m, 0 ≤ B i := fun i _ => by
              simp only [B]; split_ifs
              · exact dpow_nonneg _
              · linarith
            have hstep := norm_mixed_prod_le a1 a0 b1 b0 B D Q DQ hB0 ha1 ha0 hb1 hb0 hD1 hD0 hQa hQb hDQ
            -- Bound diagonal terms `j ∈ range m`.
            have hdiag : ∑ j ∈ range m, (∏ i ∈ (range m).erase j, B i) * DQ j ≤
                (m : ℝ) * dpow n ((ε / 2) * (k : ℝ)) *
                  (M1 * M * (C_Z7 + 2 * CZ7' * bw) * S_shift *
                    ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
              have hterm : ∀ j ∈ range m, (∏ i ∈ (range m).erase j, B i) * DQ j ≤
                  dpow n ((ε / 2) * (k : ℝ)) * (M1 * M * (C_Z7 + 2 * CZ7' * bw) * S_shift *
                    ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
                intro j hj
                have hjm : j < m := Finset.mem_range.mp hj
                have hcard_le : k ≤ (((range m).erase j) ∩ range k).card + 1 := by
                  have hsub_rk : (range k).erase j ⊆ ((range m).erase j) ∩ range k := by
                    intro i hi
                    exact Finset.mem_inter.mpr
                      ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
                        Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega)⟩,
                        (Finset.mem_erase.mp hi).2⟩
                  have := Finset.card_le_card hsub_rk
                  by_cases hjk : j < k
                  · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hjk), Finset.card_range] at this; omega
                  · rw [Finset.erase_eq_of_notMem (by simp [hjk]), Finset.card_range] at this; omega
                have hprodB := hprod_reg k m hmk ((range m).erase j) 1
                  (Finset.erase_subset j (range m)) hcard_le
                have hDQ_nn : 0 ≤ DQ j := add_nonneg
                  (by split_ifs
                      · exact mul_nonneg (mul_nonneg hM0 hC_Z7) (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
                      · exact le_rfl)
                  (by split_ifs
                      · exact mul_nonneg (mul_nonneg (mul_nonneg hM0 (by positivity)) (dpow_nonneg _))
                          (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
                      · exact le_rfl)
                have hmul_b : (∏ i ∈ (range m).erase j, B i) * DQ j ≤
                    (M1 * dpow n (α * (((k - 1) * L : ℕ) : ℝ))) * DQ j :=
                  mul_le_mul_of_nonneg_right hprodB hDQ_nn
                refine hmul_b.trans ?_
                simp only [DQ, mul_add]
                -- Part (i) of `DQ j`
                have hp1 : (M1 * dpow n (α * (((k - 1) * L : ℕ) : ℝ))) *
                    (if h : z.take (j * L) <+: q ∧ j * L + L ≤ q.length then
                      M * C_Z7 * ∑ y ∈ S.filter (fun y => q.take (j * L + L) <+: y),
                        dpow n ((1 - σ) * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ))
                    else 0) ≤
                    dpow n ((ε / 2) * (k : ℝ)) * (M1 * M * C_Z7 * S_shift *
                      ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
                  split_ifs with hcond
                  · obtain ⟨hjq, hqlen⟩ := hcond
                    have hlen_j : (z.take (j * L)).length = j * L :=
                      List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                    have hru : z.take (j * L) <+: q.take (j * L + L) := by
                      obtain ⟨t, ht⟩ := hjq
                      have h1 : (q.take (j * L + L)).take (j * L) = z.take (j * L) := by
                        rw [List.take_take, min_eq_left (by omega), ← ht,
                          List.take_append_of_le_length hlen_j.ge, List.take_of_length_le hlen_j.le]
                      rw [← h1]; exact List.take_prefix _ _
                    have hsum_y : ∑ y ∈ S.filter (fun y => q.take (j * L + L) <+: y),
                        dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                          dpow n ((1 - σ) * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ)) ≤
                        S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                          ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
                      rw [Finset.mul_sum]
                      refine (Finset.sum_le_sum fun y hy => ?_).trans
                        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                          fun y _ _ => mul_nonneg (mul_nonneg (by positivity) (dpow_nonneg _))
                            (dpow_nonneg _))
                      have huy : q.take (j * L + L) <+: y := (Finset.mem_filter.mp hy).2
                      have hu_le : unionLen [z, q, y] ≤
                          ((k - 1) * L + unionLenFrom (q.take (j * L + L)) [q, y]) +
                            (2 * L + Blast L b) := by
                        have h1 := unionLen_triple_le_unionLenFrom (List.take_prefix (j * L) z)
                          hru (List.take_prefix (j * L + L) q) huy
                        rw [List.length_take_of_le hqlen, hlen_j] at h1
                        have hk_split : k * L ≤ (k - 1) * L + L := by
                          rcases k with _ | k'; simp; simp [Nat.add_mul]
                        omega
                      have hanti1 : dpow n ((1 - σ) * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ)) ≤
                          dpow n (α * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ)) :=
                        dpow_anti hd (mul_le_mul_of_nonneg_right h1mσ_ge_α (Nat.cast_nonneg _))
                      have hcomb : dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n (α * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ)) =
                          dpow n (α * (((k - 1) * L + unionLenFrom (q.take (j * L + L)) [q, y] : ℕ) : ℝ)) := by
                        rw [← dpow_add]; congr 1; push_cast; ring
                      have hshift := dpow_shift (n := n) hd hα_pos.le hu_le
                      have hS1 : dR ^ (α * ((2 * L + Blast L b : ℕ) : ℝ)) ≤ S_shift :=
                        hpow_le_S (2 * L + Blast L b) (by omega)
                      have hkle_u : k ≤ unionLen [z, q, y] :=
                        le_trans (Nat.le_mul_of_pos_right k (by omega))
                          (le_trans hk_len (length_le_unionLen_triple z q y))
                      have hanti_k : dpow n ((ε / 2) * (unionLen [z, q, y] : ℝ)) ≤
                          dpow n ((ε / 2) * (k : ℝ)) :=
                        dpow_anti hd (mul_le_mul_of_nonneg_left (by exact_mod_cast hkle_u) (by linarith))
                      calc dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n ((1 - σ) * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ))
                          ≤ dpow n (α * (((k - 1) * L + unionLenFrom (q.take (j * L + L)) [q, y] : ℕ) : ℝ)) := by
                            rw [← hcomb]; exact mul_le_mul_of_nonneg_left hanti1 (dpow_nonneg _)
                        _ ≤ S_shift * dpow n (α * (unionLen [z, q, y] : ℝ)) :=
                            hshift.trans (mul_le_mul_of_nonneg_right hS1 (dpow_nonneg _))
                        _ = S_shift * (dpow n ((ε / 2) * (unionLen [z, q, y] : ℝ)) *
                              dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
                            rw [hα_def, dpow_split_eps]
                        _ ≤ S_shift * (dpow n ((ε / 2) * (k : ℝ)) *
                              dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_right hanti_k (dpow_nonneg _)) hS_shift_nn
                        _ = _ := by ring
                    have hEq1 : (M1 * dpow n (α * (((k - 1) * L : ℕ) : ℝ))) *
                        (M * C_Z7 * ∑ y ∈ S.filter (fun y => q.take (j * L + L) <+: y),
                          dpow n ((1 - σ) * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ))) =
                        (M1 * M * C_Z7) * ∑ y ∈ S.filter (fun y => q.take (j * L + L) <+: y),
                          dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n ((1 - σ) * (unionLenFrom (q.take (j * L + L)) [q, y] : ℝ)) := by
                      rw [← Finset.mul_sum]; ring
                    rw [hEq1]
                    calc (M1 * M * C_Z7) * _ ≤ (M1 * M * C_Z7) * (S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                          ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                          mul_le_mul_of_nonneg_left hsum_y (by positivity)
                      _ = _ := by ring
                  · rw [mul_zero]
                    exact mul_nonneg (dpow_nonneg _)
                      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
                -- Part (ii) of `DQ j`
                have hp2 : (M1 * dpow n (α * (((k - 1) * L : ℕ) : ℝ))) *
                    (if z.take (j * L) <+: q then
                      M * (2 * CZ7' * bw) * dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) *
                        ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                          dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))
                    else 0) ≤
                    dpow n ((ε / 2) * (k : ℝ)) * (M1 * M * (2 * CZ7' * bw) * S_shift *
                      ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
                  split_ifs with hjq
                  · have hlen_j : (z.take (j * L)).length = j * L :=
                      List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                    have hsum_y : ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                        dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                          dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) *
                          dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) ≤
                        S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                          ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
                      rw [Finset.mul_sum]
                      refine (Finset.sum_le_sum fun y hy => ?_).trans
                        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                          fun y _ _ => mul_nonneg (mul_nonneg (by positivity) (dpow_nonneg _))
                            (dpow_nonneg _))
                      have hjy : z.take (j * L) <+: y := (Finset.mem_filter.mp hy).2
                      have hu_le : unionLen [z, q, y] ≤
                          ((k - 1) * L + (q.length - (j * L + L)) + (y.length - (j * L + L))) +
                            (3 * L + Blast L b) := by
                        have h1 := unionLen_triple_le_of_prefixes (List.take_prefix (j * L) z) hjq
                          (List.take_prefix (j * L) z) hjy
                        rw [hlen_j] at h1
                        have hk_split : k * L ≤ (k - 1) * L + L := by
                          rcases k with _ | k'; simp; simp [Nat.add_mul]
                        omega
                      have hanti1 : dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) ≤
                          dpow n (α * ((q.length - (j * L + L) : ℕ) : ℝ)) :=
                        dpow_anti hd (mul_le_mul_of_nonneg_right h1mσ_ge_α (Nat.cast_nonneg _))
                      have hanti2 : dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) ≤
                          dpow n (α * ((y.length - (j * L + L) : ℕ) : ℝ)) :=
                        dpow_anti hd (mul_le_mul_of_nonneg_right h1mσ4_ge_α (Nat.cast_nonneg _))
                      have hcomb : dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n (α * ((q.length - (j * L + L) : ℕ) : ℝ)) *
                            dpow n (α * ((y.length - (j * L + L) : ℕ) : ℝ)) =
                          dpow n (α * (((k - 1) * L + (q.length - (j * L + L)) +
                            (y.length - (j * L + L)) : ℕ) : ℝ)) := by
                        rw [← dpow_add, ← dpow_add]; congr 1; push_cast; ring
                      have hshift := dpow_shift (n := n) hd hα_pos.le hu_le
                      have hS1 : dR ^ (α * ((3 * L + Blast L b : ℕ) : ℝ)) ≤ S_shift :=
                        hpow_le_S (3 * L + Blast L b) (by omega)
                      have hkle_u : k ≤ unionLen [z, q, y] :=
                        le_trans (Nat.le_mul_of_pos_right k (by omega))
                          (le_trans hk_len (length_le_unionLen_triple z q y))
                      have hanti_k : dpow n ((ε / 2) * (unionLen [z, q, y] : ℝ)) ≤
                          dpow n ((ε / 2) * (k : ℝ)) :=
                        dpow_anti hd (mul_le_mul_of_nonneg_left (by exact_mod_cast hkle_u) (by linarith))
                      calc dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) *
                            dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))
                          ≤ dpow n (α * (((k - 1) * L + (q.length - (j * L + L)) +
                              (y.length - (j * L + L)) : ℕ) : ℝ)) := by
                            rw [← hcomb]
                            exact mul_le_mul (mul_le_mul_of_nonneg_left hanti1 (dpow_nonneg _)) hanti2
                              (dpow_nonneg _) (mul_nonneg (dpow_nonneg _) (dpow_nonneg _))
                        _ ≤ S_shift * dpow n (α * (unionLen [z, q, y] : ℝ)) :=
                            hshift.trans (mul_le_mul_of_nonneg_right hS1 (dpow_nonneg _))
                        _ = S_shift * (dpow n ((ε / 2) * (unionLen [z, q, y] : ℝ)) *
                              dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
                            rw [hα_def, dpow_split_eps]
                        _ ≤ S_shift * (dpow n ((ε / 2) * (k : ℝ)) *
                              dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_right hanti_k (dpow_nonneg _)) hS_shift_nn
                        _ = _ := by ring
                    have hEq2 : (M1 * dpow n (α * (((k - 1) * L : ℕ) : ℝ))) *
                        (M * (2 * CZ7' * bw) * dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) *
                          ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                            dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))) =
                        (M1 * M * (2 * CZ7' * bw)) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                          dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n ((1 - σ) * ((q.length - (j * L + L) : ℕ) : ℝ)) *
                            dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) := by
                      rw [← Finset.mul_sum]; ring
                    rw [hEq2]
                    calc (M1 * M * (2 * CZ7' * bw)) * _ ≤
                          (M1 * M * (2 * CZ7' * bw)) * (S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                            ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                          mul_le_mul_of_nonneg_left hsum_y (by positivity)
                      _ = _ := by ring
                  · rw [mul_zero]
                    exact mul_nonneg (dpow_nonneg _)
                      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
                calc _ ≤ dpow n ((ε / 2) * (k : ℝ)) * (M1 * M * C_Z7 * S_shift *
                        ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) +
                      dpow n ((ε / 2) * (k : ℝ)) * (M1 * M * (2 * CZ7' * bw) * S_shift *
                        ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := add_le_add hp1 hp2
                  _ = _ := by ring
              calc ∑ j ∈ range m, (∏ i ∈ (range m).erase j, B i) * DQ j
                  ≤ ∑ _j ∈ range m, dpow n ((ε / 2) * (k : ℝ)) *
                      (M1 * M * (C_Z7 + 2 * CZ7' * bw) * S_shift *
                        ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                    Finset.sum_le_sum hterm
                _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            -- Bound off-diagonal terms `j ∈ range m`, `l ∈ (range m).erase j`.
            have hoff : ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
                (∏ i ∈ ((range m).erase j).erase l, B i) * D j * Q l ≤
                (m : ℝ) ^ 2 * dpow n ((ε / 2) * (k : ℝ)) *
                  (M1 * (M * bw) * (2 * M * CZ7') * S_shift *
                    ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
              have hterm : ∀ j ∈ range m, ∀ l ∈ (range m).erase j,
                  (∏ i ∈ ((range m).erase j).erase l, B i) * D j * Q l ≤
                  dpow n ((ε / 2) * (k : ℝ)) * (M1 * (M * bw) * (2 * M * CZ7') * S_shift *
                    ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
                intro j hj l hl
                have hjm : j < m := Finset.mem_range.mp hj
                have hlm : l < m := Finset.mem_range.mp (Finset.mem_of_mem_erase hl)
                by_cases hlq : z.take (l * L) <+: q
                · have hcard_le : k ≤ ((((range m).erase j).erase l) ∩ range k).card + 2 := by
                    have hsub_rk : ((range k).erase j).erase l ⊆
                        (((range m).erase j).erase l) ∩ range k := by
                      intro i hi
                      have hne1 := (Finset.mem_erase.mp hi).1
                      have hi' := (Finset.mem_erase.mp hi).2
                      have hne2 := (Finset.mem_erase.mp hi').1
                      have hik := Finset.mem_range.mp (Finset.mem_erase.mp hi').2
                      exact Finset.mem_inter.mpr
                        ⟨Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr
                          ⟨hne2, Finset.mem_range.mpr (by omega)⟩⟩,
                          Finset.mem_range.mpr hik⟩
                    have h1 := Finset.card_le_card hsub_rk
                    have h2 : k - 2 ≤ (((range k).erase j).erase l).card := by
                      have hca := Finset.card_erase_le (s := range k) (a := j)
                      have hcb := Finset.card_erase_le (s := (range k).erase j) (a := l)
                      have hlb1 : (range k).card - 1 ≤ ((range k).erase j).card := by
                        by_cases h : j ∈ range k
                        · rw [Finset.card_erase_of_mem h]
                        · rw [Finset.erase_eq_of_notMem h]; omega
                      have hlb2 : ((range k).erase j).card - 1 ≤ (((range k).erase j).erase l).card := by
                        by_cases h : l ∈ (range k).erase j
                        · rw [Finset.card_erase_of_mem h]
                        · rw [Finset.erase_eq_of_notMem h]; omega
                      rw [Finset.card_range] at hlb1
                      omega
                    omega
                  have hprodB := hprod_reg k m hmk (((range m).erase j).erase l) 2
                    ((Finset.erase_subset l _).trans (Finset.erase_subset j (range m))) hcard_le
                  have hD0 : 0 ≤ D j :=
                    mul_nonneg hM0 (mul_nonneg hbw_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
                  have hQ0 : 0 ≤ Q l := by
                    simp only [Q, if_pos hlq]; exact mul_nonneg (by positivity) (dpow_nonneg _)
                  have hlen_j : (z.take (j * L)).length = j * L :=
                    List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                  have hlen_l : (z.take (l * L)).length = l * L :=
                    List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                  have hsum_y : ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                      dpow n (α * (((k - 2) * L : ℕ) : ℝ)) *
                        dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) *
                        dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ)) ≤
                      S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                        ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
                    rw [Finset.mul_sum]
                    refine (Finset.sum_le_sum fun y hy => ?_).trans
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                        fun y _ _ => mul_nonneg (mul_nonneg (by positivity) (dpow_nonneg _))
                          (dpow_nonneg _))
                    have hjy : z.take (j * L) <+: y := (Finset.mem_filter.mp hy).2
                    have hu_le : unionLen [z, q, y] ≤
                        ((k - 2) * L + (y.length - (j * L + L)) + (q.length - (l * L + L))) +
                          (4 * L + Blast L b) := by
                      have h1 := unionLen_triple_le_of_prefixes (List.take_prefix (l * L) z) hlq
                        (List.take_prefix (j * L) z) hjy
                      rw [hlen_l, hlen_j] at h1
                      have hk_split : k * L ≤ (k - 2) * L + 2 * L := by
                        rcases k with _ | _ | k'
                        · simp
                        · simp; omega
                        · simp [Nat.add_mul]; ring_nf; omega
                      omega
                    have hanti1 : dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) ≤
                        dpow n (α * ((y.length - (j * L + L) : ℕ) : ℝ)) :=
                      dpow_anti hd (mul_le_mul_of_nonneg_right h1mσ4_ge_α (Nat.cast_nonneg _))
                    have hanti2 : dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ)) ≤
                        dpow n (α * ((q.length - (l * L + L) : ℕ) : ℝ)) :=
                      dpow_anti hd (mul_le_mul_of_nonneg_right h1mσ_ge_α (Nat.cast_nonneg _))
                    have hcomb : dpow n (α * (((k - 2) * L : ℕ) : ℝ)) *
                          dpow n (α * ((y.length - (j * L + L) : ℕ) : ℝ)) *
                          dpow n (α * ((q.length - (l * L + L) : ℕ) : ℝ)) =
                        dpow n (α * (((k - 2) * L + (y.length - (j * L + L)) +
                          (q.length - (l * L + L)) : ℕ) : ℝ)) := by
                      rw [← dpow_add, ← dpow_add]; congr 1; push_cast; ring
                    have hshift := dpow_shift (n := n) hd hα_pos.le hu_le
                    have hS1 : dR ^ (α * ((4 * L + Blast L b : ℕ) : ℝ)) ≤ S_shift :=
                      hpow_le_S (4 * L + Blast L b) (by omega)
                    have hkle_u : k ≤ unionLen [z, q, y] :=
                      le_trans (Nat.le_mul_of_pos_right k (by omega))
                        (le_trans hk_len (length_le_unionLen_triple z q y))
                    have hanti_k : dpow n ((ε / 2) * (unionLen [z, q, y] : ℝ)) ≤
                        dpow n ((ε / 2) * (k : ℝ)) :=
                      dpow_anti hd (mul_le_mul_of_nonneg_left (by exact_mod_cast hkle_u) (by linarith))
                    calc dpow n (α * (((k - 2) * L : ℕ) : ℝ)) *
                          dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) *
                          dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ))
                        ≤ dpow n (α * (((k - 2) * L + (y.length - (j * L + L)) +
                            (q.length - (l * L + L)) : ℕ) : ℝ)) := by
                          rw [← hcomb]
                          exact mul_le_mul (mul_le_mul_of_nonneg_left hanti1 (dpow_nonneg _)) hanti2
                            (dpow_nonneg _) (mul_nonneg (dpow_nonneg _) (dpow_nonneg _))
                      _ ≤ S_shift * dpow n (α * (unionLen [z, q, y] : ℝ)) :=
                          hshift.trans (mul_le_mul_of_nonneg_right hS1 (dpow_nonneg _))
                      _ = S_shift * (dpow n ((ε / 2) * (unionLen [z, q, y] : ℝ)) *
                            dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) := by
                          rw [hα_def, dpow_split_eps]
                      _ ≤ S_shift * (dpow n ((ε / 2) * (k : ℝ)) *
                            dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_right hanti_k (dpow_nonneg _)) hS_shift_nn
                      _ = _ := by ring
                  calc (∏ i ∈ ((range m).erase j).erase l, B i) * D j * Q l
                      ≤ (M1 * dpow n (α * (((k - 2) * L : ℕ) : ℝ))) * D j * Q l := by
                        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprodB hD0) hQ0
                    _ = (M1 * (M * bw) * (2 * M * CZ7')) *
                          ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                            dpow n (α * (((k - 2) * L : ℕ) : ℝ)) *
                              dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) *
                              dpow n ((1 - σ) * ((q.length - (l * L + L) : ℕ) : ℝ)) := by
                        simp only [D, Q, if_pos hlq, Finset.mul_sum, Finset.sum_mul]
                        refine Finset.sum_congr rfl fun y _ => by ring
                    _ ≤ (M1 * (M * bw) * (2 * M * CZ7')) *
                          (S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                            ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                        mul_le_mul_of_nonneg_left hsum_y (by positivity)
                    _ = _ := by ring
                · simp only [Q, if_neg hlq, mul_zero]
                  exact mul_nonneg (dpow_nonneg _)
                    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
              calc ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
                      (∏ i ∈ ((range m).erase j).erase l, B i) * D j * Q l
                  ≤ ∑ j ∈ range m, ∑ _l ∈ (range m).erase j,
                      dpow n ((ε / 2) * (k : ℝ)) * (M1 * (M * bw) * (2 * M * CZ7') * S_shift *
                        ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => hterm j hj l hl
                _ ≤ ∑ _j ∈ range m, (m : ℝ) * (dpow n ((ε / 2) * (k : ℝ)) *
                      (M1 * (M * bw) * (2 * M * CZ7') * S_shift *
                        ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)))) := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [Finset.sum_const, nsmul_eq_mul]
                    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (dpow_nonneg _)
                      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _)))
                    have : ((range m).erase j).card ≤ m :=
                      (Finset.card_erase_le).trans (by rw [Finset.card_range])
                    exact_mod_cast this
                _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            have hm1_sq : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
              have hm1 : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hmk
              have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
              nlinarith
            have hm2_sq : (m : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
              have hm1 : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hmk
              nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have hpoly1 : (m : ℝ) * dpow n ((ε / 2) * (k : ℝ)) ≤ C_poly :=
              (mul_le_mul_of_nonneg_right hm1_sq (dpow_nonneg _)).trans (hpoly k)
            have hpoly2 : (m : ℝ) ^ 2 * dpow n ((ε / 2) * (k : ℝ)) ≤ C_poly :=
              (mul_le_mul_of_nonneg_right hm2_sq (dpow_nonneg _)).trans (hpoly k)
            calc ‖((∏ i ∈ range m, a1 i) - (∏ i ∈ range m, b1 i)) -
                    ((∏ i ∈ range m, a0 i) - (∏ i ∈ range m, b0 i))‖
                ≤ (∑ j ∈ range m, (∏ i ∈ (range m).erase j, B i) * DQ j) +
                    ∑ j ∈ range m, ∑ l ∈ (range m).erase j,
                      (∏ i ∈ ((range m).erase j).erase l, B i) * D j * Q l := hstep
              _ ≤ C_poly * (M1 * M * (C_Z7 + 2 * CZ7' * bw) * S_shift *
                      ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) +
                    C_poly * (M1 * (M * bw) * (2 * M * CZ7') * S_shift *
                      ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) :=
                  add_le_add
                    (hdiag.trans (mul_le_mul_of_nonneg_right hpoly1
                      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))))
                    (hoff.trans (mul_le_mul_of_nonneg_right hpoly2
                      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))))
              _ = _ := by ring
          obtain ⟨f', hf'⟩ : ∃ f', z.length + 1 - k = f' + 1 := ⟨z.length - k, by omega⟩
          rcases hk_end with ⟨hk_reg0, hz_lt⟩ | ⟨hk_last, hz_diff⟩
          · -- Subcase 4.4A: regular block `r_k`.
            have hz_lt' : z.length < k * L + L := by rw [Nat.succ_mul] at hz_lt; exact hz_lt
            have hk_reg : isRegOf L b T0 stopped (z.take (k * L)) = true :=
              (isRegOf_stopped_iff T0 W θ _).mpr ⟨hk_reg0,
                fun y hyS hp => hhit_z y hyS (hp.trans (List.take_prefix _ _))⟩
            have hz_both : ∀ st', z ∈ nodes (actT b T0 stopped st') ∧ z ∈ nodes (promAt T0 st') := by
              intro st'
              obtain ⟨sk, -, -, hprom_k, hmn_pk, -, -, hact_k, hmn_actk⟩ :=
                reg_sub_margins hL1 hb2 T0 W θ st' hk_reg
              constructor
              · obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := promAt
                  (shortAt b sk (fun δ => stoppedFn L b T0 W θ (z.take (k * L) ++ δ)))
                  (fun δ => st' (z.take (k * L) ++ δ))) (z.drop (k * L))
                  (by rw [List.length_drop]; omega)
                obtain ⟨cv, rfl⟩ := mn_pos_iff.mp (by rw [List.length_drop] at hmsv; omega : 1 ≤ sv.mn)
                rw [mem_nodes_iff_sub]; refine ⟨cv, ?_⟩
                rw [← List.take_append_drop (k * L) z, sub_append _ _ hact_k]; exact hsv
              · obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := promAt sk (fun δ => st' (z.take (k * L) ++ δ)))
                  (z.drop (k * L)) (by rw [List.length_drop]; omega)
                obtain ⟨cv, rfl⟩ := mn_pos_iff.mp (by rw [List.length_drop] at hmsv; omega : 1 ≤ sv.mn)
                rw [mem_nodes_iff_sub]; refine ⟨cv, ?_⟩
                rw [← List.take_append_drop (k * L) z, sub_append _ _ hprom_k]; exact hsv
            let aF : (Pos n → Bool) → ℕ → ℂ := fun st' i =>
              if i < k then z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
                ((z.take ((i + 1) * L)).drop (i * L))
              else z4bC L b T0 stopped st' none σu σs w (z.take (k * L)) (z.drop (k * L))
            let bF : (Pos n → Bool) → ℕ → ℂ := fun st' i =>
              if i < k then (bA L (promAt T0 st') none σu σs (z.take (i * L))
                ((z.take ((i + 1) * L)).drop (i * L)) : ℂ)
              else (bC L (promAt T0 st') none σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)
            have hK_eq : ∀ st', z4K L b Bbuf ω none T0 J stopped st' σu σs w z =
                ∏ i ∈ range (k + 1), aF st' i := by
              intro st'
              simp only [z4K, z4C, if_pos (hz_both st').1]
              have hc := z4expC_chain hL1 T0 stopped st' σu σs w z k 0 (z.length + 1) hkf
                (by simpa using hk_len) (by simpa using hk_prev)
              simp only [zero_add, Nat.zero_mul, List.take_zero] at hc
              rw [hc, hf']
              have hend : z4expC L b T0 stopped st' none σu σs w (f' + 1) (z.take (k * L)) z =
                  z4bC L b T0 stopped st' none σu σs w (z.take (k * L)) (z.drop (k * L)) := by
                unfold z4expC
                rw [if_pos (List.take_prefix _ _), if_pos hk_reg, List.length_take_of_le hk_len,
                  if_pos hz_lt']
              rw [hend, Finset.prod_range_succ]
              refine congrArg₂ (fun a b : ℂ => a * b) ?_ ?_
              · exact Finset.prod_congr rfl fun i hi => by simp [aF, Finset.mem_range.mp hi]
              · simp [aF]
            have hK0_eq : ∀ st', z4KOrig L b Bbuf ω none T0 J st' σu σs z =
                ∏ i ∈ range (k + 1), bF st' i := by
              intro st'
              simp only [z4KOrig, k3C, if_pos (hz_both st').2]
              have hc := expC_chain hL1 (promAt T0 st') (isRegOf L b T0 (fun _ => false)) σu σs z k 0
                (z.length + 1) hkf (by simpa using hk_len)
                (fun i hi => by simpa using (isRegOf_false_iff T0 _).mpr (hk_prev0 i hi))
              simp only [zero_add, Nat.zero_mul, List.take_zero] at hc
              rw [hc, hf']
              have hend : expC L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) none σu σs (f' + 1)
                  (z.take (k * L)) z =
                  bC L (promAt T0 st') none σu σs (z.take (k * L)) (z.drop (k * L)) := by
                unfold expC
                rw [if_pos (List.take_prefix _ _), if_pos ((isRegOf_false_iff T0 _).mpr hk_reg0),
                  List.length_take_of_le hk_len, if_pos hz_lt']
              rw [hend, Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_range_succ]
              refine congrArg₂ (fun a b : ℂ => a * b) ?_ ?_
              · exact Finset.prod_congr rfl fun i hi => by simp [bF, Finset.mem_range.mp hi]
              · simp [bF]
            dsimp only [nablaQ, z4DO_K]
            rw [hK_eq, hK_eq, hK0_eq, hK0_eq]
            have hmain := hmix_prod (k + 1)
              (aF (Function.update st q true)) (aF (Function.update st q false))
              (bF (Function.update st q true)) (bF (Function.update st q false))
              (by omega) le_rfl
              (fun j hj => by
                simp only [aF]; split_ifs with hjk
                · exact hz4bA_norm _ _ (hk_prev j hjk)
                · exact hz4bC_norm _ _ hk_reg)
              (fun j hj => by
                simp only [aF]; split_ifs with hjk
                · exact hz4bA_norm _ _ (hk_prev j hjk)
                · exact hz4bC_norm _ _ hk_reg)
              (fun j hj => by
                simp only [bF]; split_ifs with hjk
                · exact hbA0_norm _ _ (hk_prev j hjk)
                · exact hbC0_norm _ _ hk_reg)
              (fun j hj => by
                simp only [bF]; split_ifs with hjk
                · exact hbA0_norm _ _ (hk_prev j hjk)
                · exact hbC0_norm _ _ hk_reg)
              (fun j hj => by
                have hlen_j : (z.take (j * L)).length = j * L :=
                  List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                by_cases hjk : j < k
                · simp only [aF, bF, if_pos hjk]
                  simpa [hlen_j] using hz4bA_sub_bA _ _ (hk_prev j hjk)
                · have hjk_eq : j = k := by omega
                  subst hjk_eq; simp only [aF, bF, lt_irrefl, ↓reduceIte]
                  simpa [hlen_j] using hz4bC_sub_bC _ _ hk_reg)
              (fun j hj => by
                have hlen_j : (z.take (j * L)).length = j * L :=
                  List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                by_cases hjk : j < k
                · simp only [aF, bF, if_pos hjk]
                  simpa [hlen_j] using hz4bA_sub_bA _ _ (hk_prev j hjk)
                · have hjk_eq : j = k := by omega
                  subst hjk_eq; simp only [aF, bF, lt_irrefl, ↓reduceIte]
                  simpa [hlen_j] using hz4bC_sub_bC _ _ hk_reg)
              (fun j hj => by
                have hlen_j : (z.take (j * L)).length = j * L :=
                  List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                by_cases hjk : j < k
                · simp only [aF, if_pos hjk]
                  simpa [hlen_j] using ((hblock_nablaQ q hq (hk_prev j hjk)).1 _).1
                · have hjk_eq : j = k := by omega
                  subst hjk_eq; simp only [aF, lt_irrefl, ↓reduceIte]
                  simpa [hlen_j] using ((hblock_nablaQ q hq hk_reg).2 _).1)
              (fun j hj => by
                have hlen_j : (z.take (j * L)).length = j * L :=
                  List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                by_cases hjk : j < k
                · simp only [bF, if_pos hjk]
                  simpa [hlen_j] using ((hblock_nablaQ q hq (hk_prev j hjk)).1 _).2
                · have hjk_eq : j = k := by omega
                  subst hjk_eq; simp only [bF, lt_irrefl, ↓reduceIte]
                  simpa [hlen_j] using ((hblock_nablaQ q hq hk_reg).2 _).2)
              (fun j hj => by
                have hlen_j : (z.take (j * L)).length = j * L :=
                  List.length_take_of_le (le_trans (Nat.mul_le_mul_right L (by omega)) hk_len)
                by_cases hjk : j < k
                · simp only [aF, bF, if_pos hjk]
                  simpa [hlen_j] using (hblock_mixed q hq (hk_prev j hjk)).1 _
                · have hjk_eq : j = k := by omega
                  subst hjk_eq; simp only [aF, bF, lt_irrefl, ↓reduceIte]
                  simpa [hlen_j] using (hblock_mixed q hq hk_reg).2 _)
              (by unfold Blast; omega)
            refine hmain.trans (mul_le_mul_of_nonneg_right ?_
              (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
            have hnn1 : 0 ≤ C_poly * ((M1 * M * (C_Z7 + 2 * CZ7' * bw) +
                M1 * (M * bw) * (2 * M * CZ7')) * S_shift) := by positivity
            have hnn2 : 0 ≤ 2 * ML * C2_main * S_shift := by positivity
            calc C_poly * ((M1 * M * (C_Z7 + 2 * CZ7' * bw) +
                    M1 * (M * bw) * (2 * M * CZ7')) * S_shift)
                ≤ C_poly * ((M1 * M * (C_Z7 + 2 * CZ7' * bw) +
                    M1 * (M * bw) * (2 * M * CZ7')) * S_shift) * ML := by nlinarith [hML_ge1]
              _ ≤ C4_main := by simp only [C4_main]; linarith
              _ ≤ C4 := le_max_left _ _
          · -- Subcase 4.4B: last piece `r_k` with no ancestor in `S`.
            have hnoS_k : ∀ y ∈ S, ¬ (y <+: z.take (k * L)) := fun y hyS hp =>
              hhit_z y hyS (hp.trans (List.take_prefix _ _))
            have hk_notreg : isRegOf L b T0 stopped (z.take (k * L)) = false :=
              Bool.eq_false_iff.mpr fun h =>
                layoutT0_last_no_reg_below hL1 T0 hk_last ((isRegOf_stopped_iff T0 W θ _).mp h).1
                  List.prefix_rfl
            have hk_notreg0 : isRegOf L b T0 (fun _ => false) (z.take (k * L)) = false :=
              Bool.eq_false_iff.mpr fun h =>
                layoutT0_last_no_reg_below hL1 T0 hk_last ((isRegOf_false_iff T0 _).mp h)
                  List.prefix_rfl
            let P : (Pos n → Bool) → ℂ := fun st' =>
              ∏ i ∈ range k, z4bA L b T0 stopped st' none σu σs w (z.take (i * L))
                ((z.take ((i + 1) * L)).drop (i * L))
            let P0 : (Pos n → Bool) → ℂ := fun st' =>
              ∏ i ∈ range k, (bA L (promAt T0 st') none σu σs (z.take (i * L))
                ((z.take ((i + 1) * L)).drop (i * L)) : ℂ)
            let Lind : (Pos n → Bool) → ℂ := fun st' =>
              if z ∈ nodes (promAt T0 st') then
                (lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ)
              else 0
            have hKK0 : ∀ st', z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z =
                (P st' - P0 st') * Lind st' := by
              intro st'
              obtain ⟨sk, hsk, -, hact_k, hprom_k⟩ := last_piece_agree hL1 hb2 T0 W θ st' hk_last hnoS_k
              have hmem_iff : z ∈ nodes (actT b T0 stopped st') ↔ z ∈ nodes (promAt T0 st') := by
                rw [mem_nodes_iff_sub, mem_nodes_iff_sub, ← List.take_append_drop (k * L) z,
                  sub_append _ _ hact_k, sub_append _ _ hprom_k]
              have hlC_eq : lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) =
                  lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L)) := by
                unfold lC; rw [hact_k, hprom_k]
              unfold z4DO_K z4K z4KOrig z4C k3C
              simp only [Lind]
              by_cases hz_orig : z ∈ nodes (promAt T0 st')
              · have hz_act : z ∈ nodes (actT b T0 stopped st') := hmem_iff.mpr hz_orig
                rw [if_pos hz_act, if_pos hz_orig, if_pos hz_orig]
                have hc1 := z4expC_chain hL1 T0 stopped st' σu σs w z k 0 (z.length + 1) hkf
                  (by simpa using hk_len) (by simpa using hk_prev)
                have hc2 := expC_chain hL1 (promAt T0 st') (isRegOf L b T0 (fun _ => false)) σu σs
                  z k 0 (z.length + 1) hkf (by simpa using hk_len)
                  (fun i hi => by simpa using (isRegOf_false_iff T0 _).mpr (hk_prev0 i hi))
                simp only [zero_add, Nat.zero_mul, List.take_zero] at hc1 hc2
                rw [hc1, hc2, hf']
                have hend1 : z4expC L b T0 stopped st' none σu σs w (f' + 1) (z.take (k * L)) z =
                    (lC (actT b T0 stopped st') σu σs (z.take (k * L)) (z.drop (k * L)) : ℂ) := by
                  unfold z4expC
                  rw [if_pos (List.take_prefix _ _), if_neg (by rw [hk_notreg]; decide),
                    List.length_take_of_le hk_len]
                have hend2 : expC L (promAt T0 st') (isRegOf L b T0 (fun _ => false)) none σu σs
                    (f' + 1) (z.take (k * L)) z =
                    lC (promAt T0 st') σu σs (z.take (k * L)) (z.drop (k * L)) := by
                  unfold expC
                  rw [if_pos (List.take_prefix _ _), if_neg (by rw [hk_notreg0]; decide),
                    List.length_take_of_le hk_len]
                rw [hend1, hend2, hlC_eq, Complex.ofReal_mul, Complex.ofReal_prod, ← sub_mul]
              · have hz_act : z ∉ nodes (actT b T0 stopped st') := mt hmem_iff.mp hz_orig
                rw [if_neg hz_act, if_neg hz_orig, if_neg hz_orig, Complex.ofReal_zero, sub_self, mul_zero]
            have hLind_bd : ∀ st', ‖Lind st'‖ ≤ ML := by
              intro st'
              obtain ⟨sk, hsk, -, -, hprom_k⟩ := last_piece_agree hL1 hb2 T0 W θ st' hk_last hnoS_k
              simp only [Lind]; split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs]
                refine (lC_abs_le hM_last hlast_bd fun s' hs' => ?_).trans (le_max_left _ _)
                rw [hprom_k] at hs'; cases hs'
                exact (mx_prom_le (prom_promAt sk _)).trans (layoutT0_last_mx_le hL1 hbal hk_last hsk)
              · simp [le_trans zero_le_one hML_ge1]
            have hLind_eq_of_not_pref : ¬ (z.take (k * L) <+: q) →
                Lind (Function.update st q true) = Lind (Function.update st q false) := by
              intro hnq
              obtain ⟨sk, hsk, -, -, hprom1⟩ :=
                last_piece_agree hL1 hb2 T0 W θ (Function.update st q true) hk_last hnoS_k
              obtain ⟨sk', hsk', -, -, hprom0⟩ :=
                last_piece_agree hL1 hb2 T0 W θ (Function.update st q false) hk_last hnoS_k
              rw [hsk] at hsk'; cases hsk'
              have hfun : (fun δ => Function.update st q true (z.take (k * L) ++ δ)) =
                  (fun δ => Function.update st q false (z.take (k * L) ++ δ)) := by
                funext δ; have hne : z.take (k * L) ++ δ ≠ q := fun h => hnq ⟨δ, h⟩
                simp [Function.update, hne]
              have hsub_eq : (promAt T0 (Function.update st q true)).sub (z.take (k * L)) =
                  (promAt T0 (Function.update st q false)).sub (z.take (k * L)) := by
                rw [hprom1, hprom0, hfun]
              have hmem_eq : (z ∈ nodes (promAt T0 (Function.update st q true))) ↔
                  (z ∈ nodes (promAt T0 (Function.update st q false))) := by
                rw [mem_nodes_iff_sub, mem_nodes_iff_sub, ← List.take_append_drop (k * L) z,
                  sub_append _ _ hprom1, sub_append _ _ hprom0, hfun]
              simp only [Lind]
              by_cases hm : z ∈ nodes (promAt T0 (Function.update st q true))
              · rw [if_pos hm, if_pos (hmem_eq.mp hm)]; congr 1; unfold lC; rw [hsub_eq]
              · rw [if_neg hm, if_neg (mt hmem_eq.mpr hm)]
            dsimp only [nablaQ]
            rw [hKK0, hKK0]
            have hdecomp : (P (Function.update st q true) - P0 (Function.update st q true)) *
                  Lind (Function.update st q true) -
                (P (Function.update st q false) - P0 (Function.update st q false)) *
                  Lind (Function.update st q false) =
                ((P (Function.update st q true) - P0 (Function.update st q true)) -
                  (P (Function.update st q false) - P0 (Function.update st q false))) *
                  Lind (Function.update st q true) +
                (P (Function.update st q false) - P0 (Function.update st q false)) *
                  (Lind (Function.update st q true) - Lind (Function.update st q false)) := by ring
            rw [hdecomp]
            have ht1 : ‖((P (Function.update st q true) - P0 (Function.update st q true)) -
                  (P (Function.update st q false) - P0 (Function.update st q false))) *
                  Lind (Function.update st q true)‖ ≤
                C_poly * ((M1 * M * (C_Z7 + 2 * CZ7' * bw) +
                  M1 * (M * bw) * (2 * M * CZ7')) * S_shift * ML) *
                  ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
              rw [norm_mul]
              have hmix := hmix_prod k
                (fun i => z4bA L b T0 stopped (Function.update st q true) none σu σs w (z.take (i * L))
                  ((z.take ((i + 1) * L)).drop (i * L)))
                (fun i => z4bA L b T0 stopped (Function.update st q false) none σu σs w (z.take (i * L))
                  ((z.take ((i + 1) * L)).drop (i * L)))
                (fun i => (bA L (promAt T0 (Function.update st q true)) none σu σs (z.take (i * L))
                  ((z.take ((i + 1) * L)).drop (i * L)) : ℂ))
                (fun i => (bA L (promAt T0 (Function.update st q false)) none σu σs (z.take (i * L))
                  ((z.take ((i + 1) * L)).drop (i * L)) : ℂ))
                le_rfl (by omega)
                (fun j hj => (hz4bA_norm _ _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
                (fun j hj => (hz4bA_norm _ _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
                (fun j hj => (hbA0_norm _ _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
                (fun j hj => (hbA0_norm _ _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
                (fun j hj => by
                  have hlen_j : (z.take (j * L)).length = j * L :=
                    List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hj.le) hk_len)
                  simpa [hlen_j] using hz4bA_sub_bA _ _ (hk_prev j hj))
                (fun j hj => by
                  have hlen_j : (z.take (j * L)).length = j * L :=
                    List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hj.le) hk_len)
                  simpa [hlen_j] using hz4bA_sub_bA _ _ (hk_prev j hj))
                (fun j hj => by
                  have hlen_j : (z.take (j * L)).length = j * L :=
                    List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hj.le) hk_len)
                  simpa [hlen_j] using ((hblock_nablaQ q hq (hk_prev j hj)).1 _).1)
                (fun j hj => by
                  have hlen_j : (z.take (j * L)).length = j * L :=
                    List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hj.le) hk_len)
                  simpa [hlen_j] using ((hblock_nablaQ q hq (hk_prev j hj)).1 _).2)
                (fun j hj => by
                  have hlen_j : (z.take (j * L)).length = j * L :=
                    List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hj.le) hk_len)
                  simpa [hlen_j] using (hblock_mixed q hq (hk_prev j hj)).1 _)
                (by omega)
              calc ‖((P (Function.update st q true) - P0 (Function.update st q true)) -
                    (P (Function.update st q false) - P0 (Function.update st q false)))‖ *
                    ‖Lind (Function.update st q true)‖
                  ≤ (C_poly * ((M1 * M * (C_Z7 + 2 * CZ7' * bw) +
                      M1 * (M * bw) * (2 * M * CZ7')) * S_shift) *
                      ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) * ML :=
                    mul_le_mul hmix (hLind_bd _) (norm_nonneg _)
                      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
                _ = _ := by ring
            have ht2 : ‖(P (Function.update st q false) - P0 (Function.update st q false)) *
                  (Lind (Function.update st q true) - Lind (Function.update st q false))‖ ≤
                (2 * ML * C2_main * S_shift) *
                  ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
              by_cases hkq : z.take (k * L) <+: q
              · rw [norm_mul]
                obtain ⟨sk, hsk, hsh_k, -, -⟩ :=
                  last_piece_agree hL1 hb2 T0 W θ (Function.update st q false) hk_last hnoS_k
                have hsk_mx : sk.mx ≤ Blast L b := layoutT0_last_mx_le hL1 hbal hk_last hsk
                have hq_leaf : q.drop (k * L) ∈ leaves sk := by
                  rw [mem_leaves_iff_sub] at hq ⊢
                  rw [← sub_append (z.take (k * L)) (q.drop (k * L)) hsh_k]
                  have : z.take (k * L) ++ q.drop (k * L) = q := by
                    obtain ⟨t, ht⟩ := hkq
                    have hlen_k : (z.take (k * L)).length = k * L := List.length_take_of_le hk_len
                    have hdrop : (z.take (k * L) ++ t).drop (z.take (k * L)).length = t := List.drop_left
                    rw [hlen_k, ht] at hdrop
                    rw [hdrop, ht]
                  rwa [this]
                have hq_diff : q.length - k * L ≤ Blast L b := by
                  have := length_le_mx_of_mem_leaves hq_leaf
                  rw [List.length_drop] at this; omega
                -- Telescope `P^0 - P0^0` directly (same bound as `htele` in `hBound2`).
                have hP_diff : ‖P (Function.update st q false) - P0 (Function.update st q false)‖ ≤
                    C2_main * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
                  let B : ℕ → ℝ := fun i => if i < k then dpow n (α * (L : ℝ)) else M1
                  let D : ℕ → ℝ := fun j => M * (bw * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                    dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)))
                  have hstep := norm_prod_sub_prod_le
                    (fun i => z4bA L b T0 stopped (Function.update st q false) none σu σs w
                      (z.take (i * L)) ((z.take ((i + 1) * L)).drop (i * L)))
                    (fun i => (bA L (promAt T0 (Function.update st q false)) none σu σs
                      (z.take (i * L)) ((z.take ((i + 1) * L)).drop (i * L)) : ℂ))
                    B D (fun i hi => by simp only [B, if_pos hi]; exact dpow_nonneg _)
                    (fun j hj => (hz4bA_norm _ _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
                    (fun j hj => (hbA0_norm _ _ (hk_prev j hj)).trans_eq (if_pos hj).symm)
                    (fun j hj => by
                      have hlen_j : (z.take (j * L)).length = j * L :=
                        List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hj.le) hk_len)
                      simpa [D, hlen_j] using hz4bA_sub_bA _ _ (hk_prev j hj))
                  have hterm : ∀ j ∈ range k, (∏ i ∈ (range k).erase j, B i) * D j ≤
                      (M1 * M * bw * S_shift) * dpow n ((ε / 2) * (k : ℝ)) *
                        ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
                    intro j hj
                    have hjk : j < k := Finset.mem_range.mp hj
                    have hcard_le : k ≤ (((range k).erase j) ∩ range k).card + 1 := by
                      have : ((range k).erase j) ∩ range k = (range k).erase j :=
                        Finset.inter_eq_left.mpr (Finset.erase_subset j (range k))
                      rw [this, Finset.card_erase_of_mem hj, Finset.card_range]; omega
                    have hprodB := hprod_reg k k (by omega) ((range k).erase j) 1
                      (Finset.erase_subset j (range k)) hcard_le
                    have hD0 : 0 ≤ D j :=
                      mul_nonneg hM0 (mul_nonneg hbw_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
                    have hmul1 : (∏ i ∈ (range k).erase j, B i) * D j ≤
                        (M1 * M * bw) * ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                          dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) := by
                      calc (∏ i ∈ (range k).erase j, B i) * D j
                          ≤ (M1 * dpow n (α * (((k - 1) * L : ℕ) : ℝ))) * D j :=
                            mul_le_mul_of_nonneg_right hprodB hD0
                        _ = (M1 * M * bw) * (dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                              ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                                dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))) := by
                            simp only [D]; ring
                        _ = _ := by rw [Finset.mul_sum]
                    refine hmul1.trans ?_
                    have hsum_y : ∑ y ∈ S.filter (fun y => z.take (j * L) <+: y),
                        dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                          dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) ≤
                        S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                          ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
                      rw [Finset.mul_sum]
                      refine (Finset.sum_le_sum fun y hy => ?_).trans
                        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                          fun y _ _ => mul_nonneg (mul_nonneg (by positivity) (dpow_nonneg _))
                            (dpow_nonneg _))
                      have hjy : z.take (j * L) <+: y := (Finset.mem_filter.mp hy).2
                      have hlen_j : (z.take (j * L)).length = j * L :=
                        List.length_take_of_le (le_trans (Nat.mul_le_mul_right L hjk.le) hk_len)
                      have hu_le : unionLen [z, y] ≤
                          ((k - 1) * L + (y.length - (j * L + L))) + (2 * L + Blast L b) := by
                        have h1 := unionLen_pair_le_of_prefix (List.take_prefix (j * L) z) hjy
                        rw [hlen_j] at h1
                        have hk_split : k * L ≤ (k - 1) * L + L := by
                          rcases k with _ | k'; simp; simp [Nat.add_mul]
                        omega
                      have hanti1 : dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ)) ≤
                          dpow n (α * ((y.length - (j * L + L) : ℕ) : ℝ)) :=
                        dpow_anti hd (mul_le_mul_of_nonneg_right h1mσ4_ge_α (Nat.cast_nonneg _))
                      have hcomb : dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n (α * ((y.length - (j * L + L) : ℕ) : ℝ)) =
                          dpow n (α * (((k - 1) * L + (y.length - (j * L + L)) : ℕ) : ℝ)) := by
                        rw [← dpow_add]; congr 1; push_cast; ring
                      have hshift := dpow_shift (n := n) hd hα_pos.le hu_le
                      have hS1 : dR ^ (α * ((2 * L + Blast L b : ℕ) : ℝ)) ≤ S_shift :=
                        hpow_le_S (2 * L + Blast L b) (by omega)
                      have hkle_u : k ≤ unionLen [z, y] :=
                        le_trans (Nat.le_mul_of_pos_right k (by omega))
                          (le_trans hk_len (length_le_unionLen_pair z y))
                      have hanti_k : dpow n ((ε / 2) * (unionLen [z, y] : ℝ)) ≤
                          dpow n ((ε / 2) * (k : ℝ)) :=
                        dpow_anti hd (mul_le_mul_of_nonneg_left (by exact_mod_cast hkle_u) (by linarith))
                      calc dpow n (α * (((k - 1) * L : ℕ) : ℝ)) *
                            dpow n ((1 - σ / 4) * ((y.length - (j * L + L) : ℕ) : ℝ))
                          ≤ dpow n (α * (((k - 1) * L + (y.length - (j * L + L)) : ℕ) : ℝ)) := by
                            rw [← hcomb]; exact mul_le_mul_of_nonneg_left hanti1 (dpow_nonneg _)
                        _ ≤ S_shift * dpow n (α * (unionLen [z, y] : ℝ)) :=
                            hshift.trans (mul_le_mul_of_nonneg_right hS1 (dpow_nonneg _))
                        _ = S_shift * (dpow n ((ε / 2) * (unionLen [z, y] : ℝ)) *
                              dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) := by
                            rw [hα_def, dpow_split_eps]
                        _ ≤ S_shift * (dpow n ((ε / 2) * (k : ℝ)) *
                              dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_right hanti_k (dpow_nonneg _)) hS_shift_nn
                        _ = _ := by ring
                    calc (M1 * M * bw) * _ ≤ (M1 * M * bw) * (S_shift * dpow n ((ε / 2) * (k : ℝ)) *
                          ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) :=
                          mul_le_mul_of_nonneg_left hsum_y (by positivity)
                      _ = _ := by ring
                  calc ‖P (Function.update st q false) - P0 (Function.update st q false)‖
                      ≤ ∑ j ∈ range k, (∏ i ∈ (range k).erase j, B i) * D j := hstep
                    _ ≤ ∑ _j ∈ range k, (M1 * M * bw * S_shift) * dpow n ((ε / 2) * (k : ℝ)) *
                          ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := Finset.sum_le_sum hterm
                    _ = (k : ℝ) * dpow n ((ε / 2) * (k : ℝ)) *
                          ((M1 * M * bw * S_shift) *
                            ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) := by
                        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
                    _ ≤ C_poly * ((M1 * M * bw * S_shift) *
                          ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) := by
                        refine mul_le_mul_of_nonneg_right ?_
                          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
                        have hk_sq : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
                          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
                        exact (mul_le_mul_of_nonneg_right hk_sq (dpow_nonneg _)).trans (hpoly k)
                    _ ≤ C2_main * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) := by
                        have hnn : 0 ≤ C_poly * (M1 * M * bw * S_shift) := by positivity
                        rw [← mul_assoc]
                        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
                        simp only [C2_main]; nlinarith [hML_ge1]
                have hshift_sum : ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) ≤
                    S_shift * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun y _ => ?_
                  have hu_le : unionLen [z, q, y] ≤ unionLen [z, y] + Blast L b := by
                    rw [unionLen_triple, unionLen_pair]
                    have hsub : routeE z ∪ routeE q ∪ routeE y ⊆
                        (routeE z ∪ routeE y) ∪ (routeE q \ routeE (z.take (k * L))) := by
                      intro x hx
                      rcases Finset.mem_union.mp hx with hzq | hxy
                      · rcases Finset.mem_union.mp hzq with hxz | hxq
                        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxz)
                        · by_cases hxr : x ∈ routeE (z.take (k * L))
                          · exact Finset.mem_union_left _ (Finset.mem_union_left _
                              (routeE_subset_of_prefix (List.take_prefix (k * L) z) hxr))
                          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxq, hxr⟩)
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxy)
                    calc (routeE z ∪ routeE q ∪ routeE y).card
                        ≤ ((routeE z ∪ routeE y) ∪ (routeE q \ routeE (z.take (k * L)))).card :=
                          Finset.card_le_card hsub
                      _ ≤ (routeE z ∪ routeE y).card + (routeE q \ routeE (z.take (k * L))).card :=
                          Finset.card_union_le _ _
                      _ = (routeE z ∪ routeE y).card + (q.length - k * L) := by
                          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (routeE_subset_of_prefix hkq),
                            card_routeE, card_routeE, List.length_take_of_le hk_len]
                      _ ≤ (routeE z ∪ routeE y).card + Blast L b := by omega
                  have hsh := dpow_shift (n := n) hd (α := 1 - ε) (by linarith) hu_le
                  have hS1 : dR ^ ((1 - ε) * (Blast L b : ℝ)) ≤ S_shift := by
                    have h1 : dR ^ ((1 - ε) * (Blast L b : ℝ)) ≤ dR ^ (α * (Blast L b : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le hdR1
                        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
                    exact h1.trans (hpow_le_S (Blast L b) (by omega))
                  exact hsh.trans (mul_le_mul_of_nonneg_right hS1 (dpow_nonneg _))
                have hLd : ‖Lind (Function.update st q true) - Lind (Function.update st q false)‖ ≤
                    2 * ML := by
                  have h1 := hLind_bd (Function.update st q true)
                  have h0 := hLind_bd (Function.update st q false)
                  exact (norm_sub_le _ _).trans (by linarith)
                calc ‖P (Function.update st q false) - P0 (Function.update st q false)‖ *
                      ‖Lind (Function.update st q true) - Lind (Function.update st q false)‖
                    ≤ (C2_main * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) * (2 * ML) :=
                      mul_le_mul hP_diff hLd (norm_nonneg _)
                        (mul_nonneg hC2m_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _))
                  _ ≤ (C2_main * (S_shift * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)))) *
                        (2 * ML) := by
                      refine mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hshift_sum hC2m_nn) (by linarith)
                  _ = _ := by ring
              · rw [hLind_eq_of_not_pref hkq, sub_self, mul_zero, norm_zero]
                exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
            calc ‖((P (Function.update st q true) - P0 (Function.update st q true)) -
                    (P (Function.update st q false) - P0 (Function.update st q false))) *
                    Lind (Function.update st q true) +
                  (P (Function.update st q false) - P0 (Function.update st q false)) *
                    (Lind (Function.update st q true) - Lind (Function.update st q false))‖
                ≤ ‖((P (Function.update st q true) - P0 (Function.update st q true)) -
                      (P (Function.update st q false) - P0 (Function.update st q false))) *
                      Lind (Function.update st q true)‖ +
                    ‖(P (Function.update st q false) - P0 (Function.update st q false)) *
                      (Lind (Function.update st q true) - Lind (Function.update st q false))‖ :=
                  norm_add_le _ _
              _ ≤ C_poly * ((M1 * M * (C_Z7 + 2 * CZ7' * bw) +
                      M1 * (M * bw) * (2 * M * CZ7')) * S_shift * ML) *
                      ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) +
                    (2 * ML * C2_main * S_shift) *
                      ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := add_le_add ht1 ht2
              _ = C4_main * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) := by ring
              _ ≤ C4 * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _)
                    (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
        · -- `z ∉ nodes T0`: both `K` and `K0` are `0` for all `st'`.
          dsimp only [nablaQ, z4DO_K, z4K, z4KOrig, z4C, k3C]
          have hnot1 : ∀ st', z ∉ nodes (actT b T0 stopped st') := fun st' h =>
            hz0 (nodes_shortAt_subset b T0 stopped (nodes_promAt_subset _ st' h))
          have hnot2 : ∀ st', z ∉ nodes (promAt T0 st') := fun st' h =>
            hz0 (nodes_promAt_subset T0 st' h)
          rw [if_neg (hnot1 _), if_neg (hnot2 _), if_neg (hnot1 _), if_neg (hnot2 _),
            Complex.ofReal_zero, sub_self, norm_zero]
          exact mul_nonneg hC4_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
  -- =========================================================================
  -- BOUND 5: `‖z4DO_f ...‖ ≤ C5 * ∑ y ∈ S, dpow n ((1 - ε) * y.length)`
  -- =========================================================================
  have hBound5 : ‖z4DO_f L b T0 stopped st σs w‖ ≤
      C5 * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
    unfold z4DO_f
    by_cases hroot : ([] : Pos n) ∈ regRootsT0 L b T0
    · have hreach : isReached L b T0 W θ [] := ⟨hroot, fun u _ hpref hne =>
        absurd (List.prefix_nil.mp hpref) hne⟩
      have h1 := hZ5_est st [] hroot hreach
      have hfil : S.filter (fun y => ([] : Pos n) <+: y) = S := by
        ext y; simp
      rw [hfil] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hbw_nn)
      simp only [List.length_nil, Nat.sub_zero]
      exact dpow_anti hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    · have hS_empty : S = ∅ := by
        ext y; simp only [Finset.notMem_empty, iff_false]
        intro hyS
        have hy_reg := (Finset.mem_filter.mp hyS).1
        obtain ⟨-, -, -, hanc⟩ :=
          mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 y).mp hy_reg)
        by_cases hy0 : y = []
        · subst hy0; exact hroot hy_reg
        · have hpos : 0 < y.length := List.length_pos_iff.mpr hy0
          have h0 := hanc 0 (by simpa using hpos)
          simp only [Nat.zero_mul, List.take_zero] at h0
          exact hroot ((mem_regRootsT0_iff T0 []).mpr h0)
      have hstop_false : stopped = fun _ => false := by
        funext u; simp only [stopped, stoppedFn]
        rw [show stopSet L b T0 W θ = ∅ from hS_empty]; simp
      have hnotreg : isRegOf L b T0 stopped [] = false :=
        Bool.eq_false_iff.mpr fun h => hroot ((isRegOf_stopped_iff T0 W θ []).mp h).1
      have hz4_eq : z4f L b T0 stopped st none σs w [] = (tf (promAt T0 st) σs none [] : ℂ) := by
        rw [z4f, z4fAux, if_neg (by rw [hnotreg]; decide)]
        simp only [actT, hstop_false, shortAt_false]
      rw [hz4_eq, sub_self, norm_zero]
      exact mul_nonneg hbw_nn (Finset.sum_nonneg fun _ _ => dpow_nonneg _)
  -- Combine all 5 bounds with the common constant `C`.
  have hC1_le : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2_le : C2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3_le : C3 ≤ C := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC4_le : C4 ≤ C := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC5_le : C5 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨fun z => ⟨(hBound1 st z).trans (mul_le_mul_of_nonneg_right hC1_le (dpow_nonneg _)),
      (hBound2 st z).trans (mul_le_mul_of_nonneg_right hC2_le
        (Finset.sum_nonneg fun _ _ => dpow_nonneg _))⟩,
    fun q hq z => ⟨(hBound3 q hq z).trans (mul_le_mul_of_nonneg_right hC3_le (dpow_nonneg _)),
      (hBound4 q hq z).trans (mul_le_mul_of_nonneg_right hC4_le
        (Finset.sum_nonneg fun _ _ => dpow_nonneg _))⟩,
    hBound5.trans (mul_le_mul_of_nonneg_right hC5_le
      (Finset.sum_nonneg fun _ _ => dpow_nonneg _))⟩

end CritFPTAS.SCShort
