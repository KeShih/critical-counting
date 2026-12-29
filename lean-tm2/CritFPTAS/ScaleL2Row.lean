import CritFPTAS.ScaleL2Defs

/-!
# Lemma 2 (round 6): the row bound (L2-PAIRDEC + L2-LOG)

Source: `proof/scale.md` §4 lines 93–103. At a far live row (all children far enough for
`near_fixed_point`), identity (1) bounds `2|g|` by the order average of the log-vacancy changes
`D(π,k) = x_u(J - z) - x_u(J)`; by `vac_ratio_psi`, `D = log(1 + p_u Ψ_J(u,z)/(1 - p_z))`, and by
`psiWalk_eq`, `psiWalk_le_arr`, `√p_u |Ψ| ≤` the `W`-weighted first arrival at `z` from the child
selecting `u`. Linearising the logarithm with `p_u, p_z → 1/d` gives

`2|g| ≤ (1+η) (√(1-q)/q) (1/d) Σ_k (k+1)(d-1-k) (1/d!) Σ_σ AW(σ,k)`,

where `AW(σ,k)` is the `W`-weighted first arrival at the target of slot `σ(k+1)` from the child
selecting slot `σ(k)` (`awV`), and `√(1-q)/q = √d/(d-1)`.
-/

namespace CritFPTAS

open Finset DeletionTree

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `AW(σ,k)`: the `W`-weighted first arrival at the target `z` of slot `σ(k+1)` from the child
selecting slot `σ(k)` (scale.md (5); zero if `k + 1 ≥ d` or the slot is empty). -/
noncomputable def awV (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (σ : Equiv.Perm (Fin d)) (k : ℕ) : ℝ :=
  if h : k + 1 < d then
    match P.tgt w (σ ⟨k + 1, h⟩) with
    | some z => P.arrWeight hd (P.toTree hd).wFac z P.S.card (t + 1) (ext w (σ, ⟨k, by omega⟩))
    | none => 0
  else 0

theorem arrWeight_nonneg (hd : 2 ≤ d) {g : Factor d} (hg : ∀ t w ℓ, 0 ≤ g t w ℓ) (z : V) :
    ∀ (k t : ℕ) (w : Word d t), 0 ≤ P.arrWeight hd g z k t w
  | 0, _, _ => le_rfl
  | k + 1, t, w => by
    simp only [arrWeight]
    split
    · exact le_rfl
    · split_ifs
      · exact Real.sqrt_nonneg _
      · exact am_avgL_nonneg fun ℓ => mul_nonneg (hg _ _ _) (arrWeight_nonneg hd hg z k _ _)

theorem wFac_nonneg (hd : 2 ≤ d) : ∀ t (w : Word d t) ℓ, 0 ≤ (P.toTree hd).wFac t w ℓ := by
  intro t w ℓ
  show 0 ≤ (P.toTree hd).angW w ℓ
  unfold DeletionTree.angW
  split_ifs <;> positivity

theorem awV_nonneg (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (σ : Equiv.Perm (Fin d)) (k : ℕ) :
    0 ≤ P.awV hd w σ k := by
  unfold awV
  split_ifs with h
  · split
    · exact P.arrWeight_nonneg hd (P.wFac_nonneg hd) _ _ _ _
    · exact le_rfl
  · exact le_rfl

/-! ## Scalar facts -/

theorem l2_abs_log_le (x : ℝ) (hx : 0 < x) :
    |Real.log x| ≤ Real.exp |Real.log x| * |x - 1| := by
  set y := Real.log x with hy
  have hxe : x = Real.exp y := (Real.exp_log hx).symm
  rw [hxe]
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
    have h1 := Real.add_one_le_exp y
    have h2 : 1 ≤ Real.exp y := Real.one_le_exp h
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos y, Real.exp_pos (-y)]

theorem l2_abs_log_sub_le {x q δ : ℝ} (hq : 0 < q) (hδq : δ < q) (hx : |x - q| ≤ δ) :
    |Real.log x - Real.log q| ≤ δ / (q - δ) := by
  have hqd : 0 < q - δ := by linarith
  have hx0 : q - δ ≤ x := by linarith [(abs_le.1 hx).1]
  have hxpos : 0 < x := by linarith
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hx
  rw [abs_le]
  constructor
  · -- log q - log x ≤ (q - x)/x ≤ δ/(q-δ)
    have h1 : Real.log q - Real.log x ≤ q / x - 1 := by
      rw [← Real.log_div hq.ne' hxpos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hq hxpos)
    have h2 : q / x - 1 ≤ δ / (q - δ) := by
      rw [div_sub_one hxpos.ne', div_le_div_iff₀ hxpos hqd]
      have : q - x ≤ δ := by linarith [(abs_le.1 hx).1]
      nlinarith
    linarith
  · have h1 : Real.log x - Real.log q ≤ x / q - 1 := by
      rw [← Real.log_div hxpos.ne' hq.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hxpos hq)
    have h2 : x / q - 1 ≤ δ / (q - δ) := by
      rw [div_sub_one hq.ne', div_le_div_iff₀ hq hqd]
      have : x - q ≤ δ := (abs_le.1 hx).2
      nlinarith
    linarith

/-- The linearisation constant `K(δ) = e^{2δ/(q-δ)} √(1-q+δ)/(q-δ)`. -/
noncomputable def l2K (d : ℕ) (δ : ℝ) : ℝ :=
  Real.exp (2 * δ / (qd d - δ)) * Real.sqrt (1 - qd d + δ) / (qd d - δ)

/-! ## One ordered pair -/

theorem l2_earlier_swap (st : WalkState V) (σ : Equiv.Perm (Fin d)) (k : ℕ) (h : k + 1 < d)
    {z : V} (hz : P.slots st.cur st.pred (σ ⟨k + 1, h⟩) = some z) :
    P.earlier st (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩) ⟨k + 1, h⟩ =
      insert z (P.earlier st σ ⟨k, by omega⟩) ∧
    P.earlier st (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩) ⟨k, by omega⟩ =
      P.earlier st σ ⟨k, by omega⟩ := by
  set i : Fin d := ⟨k, by omega⟩ with hi
  set i1 : Fin d := ⟨k + 1, h⟩ with hi1
  have hτ : ∀ j : Fin d, j < i → (σ * Equiv.swap i i1) j = σ j := by
    intro j hj
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hj)
      (ne_of_lt (lt_trans hj (show i < i1 by rw [Fin.lt_def]; simp [hi, hi1])))]
  constructor
  · ext x
    rw [P.mem_earlier, Finset.mem_insert, P.mem_earlier]
    constructor
    · rintro ⟨j, hj, hjx⟩
      by_cases hji : j = i
      · left
        subst hji
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hz] at hjx
        exact (Option.some.inj hjx).symm
      · right
        have hj' : j < i := by
          have h1 : (j : ℕ) < k + 1 := hj
          have h2 : (j : ℕ) ≠ k := fun h' => hji (Fin.ext h')
          show (j : ℕ) < k
          omega
        exact ⟨j, hj', by rw [← hτ j hj']; exact hjx⟩
    · rintro (rfl | ⟨j, hj, hjx⟩)
      · refine ⟨i, by rw [Fin.lt_def]; simp [hi, hi1], ?_⟩
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hz]
      · exact ⟨j, lt_trans hj (by rw [Fin.lt_def]; simp [hi, hi1]), by rw [hτ j hj]; exact hjx⟩
  · ext x
    rw [P.mem_earlier, P.mem_earlier]
    constructor
    · rintro ⟨j, hj, hjx⟩; exact ⟨j, hj, by rw [← hτ j hj]; exact hjx⟩
    · rintro ⟨j, hj, hjx⟩; exact ⟨j, hj, by rw [hτ j hj]; exact hjx⟩

/-- **The pair bound.** At a live row with all children live and all child vacancies within `δ`
of `q` (`δ < q`), `|D(σ·(k k+1), k)| ≤ K(δ) · AW(σ,k)`. -/
theorem l2_pair_bound (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.live w)
    (hall : ∀ ℓ : Letter d, P.live (ext w ℓ)) {δ : ℝ} (hδq : δ < qd d)
    (hdev : ∀ ℓ : Letter d, |(P.toTree hd).z (ext w ℓ) - qd d| ≤ δ)
    (σ : Equiv.Perm (Fin d)) (k : ℕ) (h : k + 1 < d) :
    |(P.toTree hd).xc w (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩) ⟨k + 1, h⟩ -
        (P.toTree hd).xc w σ ⟨k, by omega⟩| ≤ l2K d δ * P.awV hd w σ k := by
  classical
  set T := P.toTree hd with hT
  set i : Fin d := ⟨k, by omega⟩ with hi
  set i1 : Fin d := ⟨k + 1, h⟩ with hi1
  set π' := σ * Equiv.swap i i1 with hπ'
  have hq := qd_pos hd
  have hl := (lamc_pos hd).le
  obtain ⟨st, hst⟩ := (P.en_live_iff w).1 hw
  have I := P.run_inv w st hst
  -- the three children
  have hrun : ∀ ℓ : Letter d, ∃ st', P.run (ext w ℓ) = some st' ∧ P.step st ℓ = some st' := by
    intro ℓ
    obtain ⟨st', h'⟩ := (P.en_live_iff _).1 (hall ℓ)
    exact ⟨st', h', by rw [P.run_ext, hst] at h'; exact h'⟩
  obtain ⟨st₂, hr₂, hs₂⟩ := hrun (σ, i)
  obtain ⟨st₁, hr₁, hs₁⟩ := hrun (π', i1)
  obtain ⟨st₃, hr₃, hs₃⟩ := hrun (π', i)
  obtain ⟨u, hu, -, rfl⟩ := P.step_eq_some hs₂
  obtain ⟨u₁, hu₁, -, rfl⟩ := P.step_eq_some hs₁
  obtain ⟨z, hz, -, rfl⟩ := P.step_eq_some hs₃
  have hπ'i1 : π' i1 = σ i := by rw [hπ', Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hπ'i : π' i = σ i1 := by rw [hπ', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  simp only at hu₁ hz
  rw [hπ'i1, hu] at hu₁
  obtain rfl := Option.some.inj hu₁
  rw [hπ'i] at hz
  obtain ⟨hE1, hE0⟩ := P.l2_earlier_swap st σ k h hz
  rw [← hi, ← hi1, ← hπ'] at hE1 hE0
  set J := (st.R.erase st.cur) \ P.earlier st σ i with hJ
  have hJ1 : (st.R.erase st.cur) \ P.earlier st π' i1 = J.erase z := by
    rw [hE1, Finset.sdiff_insert]
  have hJ3 : (st.R.erase st.cur) \ P.earlier st π' i = J := by rw [hE0]
  -- membership facts
  have I₂ := P.run_inv _ _ hr₂
  have I₃ := P.run_inv _ _ hr₃
  have huJ : u ∈ J := I₂.cur_mem
  have hzJ : z ∈ J := by have := I₃.cur_mem; simp only at this; rwa [hJ3] at this
  have huz : u ≠ z := by
    intro hu'
    subst hu'
    have := P.slot_inj _ _ _ _ _ hu hz
    have := σ.injective this
    rw [hi, hi1, Fin.ext_iff] at this
    simp at this
  -- the vacancies
  have hzc : ∀ (π : Equiv.Perm (Fin d)) (j : Fin d), T.zc w π j = T.z (ext w (π, j)) := by
    intro π j; unfold DeletionTree.zc; exact if_pos (hall (π, j))
  have hz₁ : T.z (ext w (π', i1)) = vac P.G (lamc d) (J.erase z) u := by
    show P.zw (lamc d) _ = _
    unfold zw; rw [hr₁]; simp only; rw [hJ1]
  have hz₂ : T.z (ext w (σ, i)) = vac P.G (lamc d) J u := by
    show P.zw (lamc d) _ = _
    unfold zw; rw [hr₂]
  have hz₃ : T.z (ext w (π', i)) = vac P.G (lamc d) J z := by
    show P.zw (lamc d) _ = _
    unfold zw; rw [hr₃]; simp only; rw [hJ3]
  set a := vac P.G (lamc d) (J.erase z) u with ha
  set b := vac P.G (lamc d) J u with hb
  set c := vac P.G (lamc d) J z with hc
  have ha0 : 0 < a := vac_pos hl _ _
  have hb0 : 0 < b := vac_pos hl _ _
  have hc0 : 0 < c := vac_pos hl _ _
  have hb1 : b ≤ 1 := vac_le_one hl _ _
  have hdev₁ : |a - qd d| ≤ δ := by rw [← hz₁]; exact hdev _
  have hdev₂ : |b - qd d| ≤ δ := by rw [← hz₂]; exact hdev _
  have hdev₃ : |c - qd d| ≤ δ := by rw [← hz₃]; exact hdev _
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hdev₁
  have hqδ : 0 < qd d - δ := by linarith
  -- the ratio identity and the influence bound
  have hratio := vac_ratio_psi P.G hl huJ huz
  rw [← ha, ← hb, ← hc] at hratio
  set Ψ := psiG P.G (lamc d) J u z with hΨ
  have hpsi := P.psiWalk_eq hd (ext w (σ, i)) _ hr₂ z hzJ (Ne.symm huz)
  simp only at hpsi
  have harr := P.psiWalk_le_arr hd z P.S.card (t + 1) (ext w (σ, i))
  rw [← hpsi] at harr
  have hocc : T.occ (ext w (σ, i)) = 1 - b := by
    show 1 - T.z _ = _; rw [hz₂]
  change Real.sqrt (T.occ (ext w (σ, i))) * |Ψ| ≤ _ at harr
  rw [hocc] at harr
  have hAW : P.awV hd w σ k = P.arrWeight hd T.wFac z P.S.card (t + 1) (ext w (σ, i)) := by
    unfold awV
    rw [dif_pos h]
    have : P.tgt w (σ ⟨k + 1, h⟩) = some z := by
      unfold tgt; rw [hst]; exact hz
    rw [this]
  rw [← hAW] at harr
  -- D = log(a/b)
  have hD : T.xc w π' i1 - T.xc w σ i = Real.log (a / b) := by
    unfold DeletionTree.xc
    rw [hzc π' i1, hzc σ i, hz₁, hz₂, Real.log_div ha0.ne' hq.ne',
      Real.log_div hb0.ne' hq.ne', Real.log_div ha0.ne' hb0.ne']
    ring
  rw [hD]
  have hab : 0 < a / b := div_pos ha0 hb0
  have hlog := l2_abs_log_le (a / b) hab
  have hlogab : |Real.log (a / b)| ≤ 2 * δ / (qd d - δ) := by
    rw [Real.log_div ha0.ne' hb0.ne']
    have h1 := l2_abs_log_sub_le hq hδq hdev₁
    have h2 := l2_abs_log_sub_le hq hδq hdev₂
    calc |Real.log a - Real.log b| = |(Real.log a - Real.log (qd d)) - (Real.log b - Real.log (qd d))| := by
          ring_nf
      _ ≤ |Real.log a - Real.log (qd d)| + |Real.log b - Real.log (qd d)| := abs_sub _ _
      _ ≤ δ / (qd d - δ) + δ / (qd d - δ) := add_le_add h1 h2
      _ = 2 * δ / (qd d - δ) := by ring
  have hexp : Real.exp |Real.log (a / b)| ≤ Real.exp (2 * δ / (qd d - δ)) := Real.exp_le_exp.2 hlogab
  have hx1 : |a / b - 1| = (1 - b) * |Ψ| / c := by
    rw [hratio, add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b),
      abs_of_pos hc0]
  have hsq : (1 - b) * |Ψ| ≤ Real.sqrt (1 - qd d + δ) * P.awV hd w σ k := by
    have hsb := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - b by linarith)
    have hs0 := Real.sqrt_nonneg (1 - b)
    have hs1 : Real.sqrt (1 - b) ≤ Real.sqrt (1 - qd d + δ) :=
      Real.sqrt_le_sqrt (by linarith [(abs_le.1 hdev₂).1])
    calc (1 - b) * |Ψ| = Real.sqrt (1 - b) * (Real.sqrt (1 - b) * |Ψ|) := by
          rw [← mul_assoc, ← sq, hsb]
      _ ≤ Real.sqrt (1 - qd d + δ) * P.awV hd w σ k :=
          mul_le_mul hs1 harr (mul_nonneg hs0 (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hc' : qd d - δ ≤ c := by linarith [(abs_le.1 hdev₃).1]
  have hAW0 := P.awV_nonneg hd w σ k
  calc |Real.log (a / b)| ≤ Real.exp |Real.log (a / b)| * |a / b - 1| := hlog
    _ ≤ Real.exp (2 * δ / (qd d - δ)) * ((1 - b) * |Ψ| / c) := by
        rw [hx1]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
    _ ≤ Real.exp (2 * δ / (qd d - δ)) * (Real.sqrt (1 - qd d + δ) * P.awV hd w σ k / (qd d - δ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc (1 - b) * |Ψ| / c ≤ Real.sqrt (1 - qd d + δ) * P.awV hd w σ k / c :=
              div_le_div_of_nonneg_right hsq hc0.le
          _ ≤ Real.sqrt (1 - qd d + δ) * P.awV hd w σ k / (qd d - δ) :=
              div_le_div_of_nonneg_left (by positivity) hqδ hc'
    _ = l2K d δ * P.awV hd w σ k := by unfold l2K; ring

/-! ## The row bound -/

/-- Identity (1) as an inequality: `2|g| ≤ (1/d) Σ_k c_k (1/d!) Σ_σ |D(σ·(k k+1), k)|`. -/
theorem l2_pairdec (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.live w) :
    2 * |(P.toTree hd).gSib w| ≤ (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
        (if h : k + 1 < d then
          |(P.toTree hd).xc w (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩) ⟨k + 1, h⟩ -
            (P.toTree hd).xc w σ ⟨k, by omega⟩| else 0)) := by
  set T := P.toTree hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hg := T.gSib_eq_pairs hd w hw
  have hck : ∀ k ∈ range (d - 1), 0 ≤ ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) := by
    intro k hk
    have hk' : k + 1 < d := by rw [Finset.mem_range] at hk; omega
    have : (k : ℝ) + 1 < d := by exact_mod_cast hk'
    exact mul_nonneg (by positivity) (by linarith)
  have hterm : ∀ k ∈ range (d - 1),
      |(if h : k + 1 < d then T.aPos w ⟨k + 1, h⟩ else 0) - (if h : k < d then T.aPos w ⟨k, h⟩ else 0)| ≤
        (1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d),
          (if h : k + 1 < d then |T.xc w (σ * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩) ⟨k + 1, h⟩ -
            T.xc w σ ⟨k, by omega⟩| else 0) := by
    intro k hk
    have hk' : k + 1 < d := by rw [Finset.mem_range] at hk; omega
    rw [dif_pos hk', dif_pos (by omega : k < d), T.aPos_succ_sub w k hk', abs_mul,
      abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (⟨k, by omega⟩ : Fin d) ⟨k + 1, hk'⟩)) _ _
      (fun π => ?_)
    rw [dif_pos hk']
    simp only [Equiv.coe_mulRight, mul_assoc, Equiv.swap_mul_self, mul_one]
  calc 2 * |T.gSib w| = |2 * T.gSib w| := by rw [abs_mul, abs_two]
    _ = (1 / (d : ℝ)) * |∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
          ((if h : k + 1 < d then T.aPos w ⟨k + 1, h⟩ else 0) -
            (if h : k < d then T.aPos w ⟨k, h⟩ else 0))| := by
        rw [hg, abs_mul, abs_neg, abs_of_pos (by positivity)]
    _ ≤ (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
          |(if h : k + 1 < d then T.aPos w ⟨k + 1, h⟩ else 0) -
            (if h : k < d then T.aPos w ⟨k, h⟩ else 0)| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [abs_mul, abs_of_nonneg (hck k hk)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hterm k hk) (hck k hk)

/-- `K(δ) → √(1-q)/q` as `δ → 0`: eventually `K(δ) < (1+η)√(1-q)/q`. -/
theorem l2K_near (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < qd d ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → l2K d δ ≤ (1 + η) * (Real.sqrt (1 - qd d) / qd d) := by
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hcont : ContinuousAt (l2K d) 0 := by
    unfold l2K
    have h : qd d - 0 ≠ 0 := by linarith
    fun_prop (disch := simp; linarith)
  have hK0 : l2K d 0 = Real.sqrt (1 - qd d) / qd d := by unfold l2K; simp
  have hpos : 0 < Real.sqrt (1 - qd d) / qd d := div_pos (Real.sqrt_pos.2 (by linarith)) hq
  have hlt : l2K d 0 < (1 + η) * (Real.sqrt (1 - qd d) / qd d) := by
    rw [hK0]; nlinarith
  have hev := hcont.eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (ε / 2) (qd d / 2), lt_min (by linarith) (by linarith), by
    have := min_le_right (ε / 2) (qd d / 2); linarith, fun δ hδ0 hδ => ?_⟩
  have h1 : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]
    have := min_le_left (ε / 2) (qd d / 2); linarith
  exact (hball h1).le

theorem l2_wsum_le {d : ℕ} (K : ℝ) (c : ℕ → ℝ) (a b : ℕ → Equiv.Perm (Fin d) → ℝ)
    (hc : ∀ k ∈ range (d - 1), 0 ≤ c k) (hab : ∀ k ∈ range (d - 1), ∀ σ, a k σ ≤ K * b k σ) :
    (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), c k * ((1 / (d.factorial : ℝ)) * ∑ σ, a k σ) ≤
      K * ((1 / (d : ℝ)) * ∑ k ∈ range (d - 1), c k * ((1 / (d.factorial : ℝ)) * ∑ σ, b k σ)) := by
  have hd0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hf0 : (0 : ℝ) ≤ 1 / (d.factorial : ℝ) := by positivity
  calc (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), c k * ((1 / (d.factorial : ℝ)) * ∑ σ, a k σ)
      ≤ (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), c k * ((1 / (d.factorial : ℝ)) * ∑ σ, K * b k σ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) hd0
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun σ _ => hab k hk σ) hf0) (hc k hk)
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
        ring

/-- **L2-PAIRDEC + L2-LOG.** For every `η > 0` and all sufficiently large far scales `Nf`, at every
live far row `2|g| ≤ (1+η)(√(1-q)/q) (1/d) Σ_k (k+1)(d-1-k) (1/d!) Σ_σ AW(σ,k)`. -/
theorem l2_row_log (hd : 2 ≤ d) : ∀ η : ℝ, 0 < η → ∃ N₁ : ℕ, ∀ Nf : ℕ, N₁ ≤ Nf →
    ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d) (t : ℕ) (w : Word d t), P.live w →
      (P.toTree hd).FullR Nf w →
        2 * |(P.toTree hd).gSib w| ≤ (1 + η) * (Real.sqrt (1 - qd d) / qd d) *
          ((1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
            ((1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d), P.awV hd w σ k)) := by
  intro η hη
  obtain ⟨C, hC⟩ := near_fixed_point hd
  obtain ⟨δ₀, hδ₀, hδ₀q, hK⟩ := l2K_near hd hη
  -- choose N₁ with |C|/√N₁ ≤ δ₀
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((|C| / δ₀) ^ 2)
  refine ⟨N₁ + 1, fun Nf hNf V _ P t w hw hfar => ?_⟩
  obtain ⟨N', rfl⟩ : ∃ N', Nf = N' + 1 := ⟨Nf - 1, by omega⟩
  have hfar' : ∀ ℓ : Letter d, (P.toTree hd).live (ext w ℓ) ∧ (P.toTree hd).FullR N' (ext w ℓ) :=
    hfar
  have hall : ∀ ℓ : Letter d, P.live (ext w ℓ) := fun ℓ => (hfar' ℓ).1
  set δ : ℝ := |C| / Real.sqrt ((N' : ℝ) + 1) with hδ
  have hsN : 0 < Real.sqrt ((N' : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hδ0 : 0 ≤ δ := by positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδ, div_le_iff₀ hsN]
    have h1 : |C| / δ₀ < Real.sqrt ((N' : ℝ) + 1) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ |C| / δ₀)]
      apply Real.sqrt_lt_sqrt (by positivity)
      have : (N₁ : ℝ) ≤ N' := by exact_mod_cast (by omega : N₁ ≤ N')
      linarith
    rw [div_lt_iff₀ hδ₀] at h1
    linarith
  have hdev : ∀ ℓ : Letter d, |(P.toTree hd).z (ext w ℓ) - qd d| ≤ δ := by
    intro ℓ
    refine le_trans (hC _ (P.toTree hd) _ _ (hfar' ℓ).1 N' (hfar' ℓ).2) ?_
    exact div_le_div_of_nonneg_right (le_abs_self C) hsN.le
  have hδq : δ < qd d := lt_of_le_of_lt hδδ₀ hδ₀q
  have hpair := P.l2_pair_bound hd w hw hall hδq hdev
  have hKle := hK δ hδ0 hδδ₀
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hKpos : 0 ≤ l2K d δ := by
    unfold l2K
    have : 0 < qd d - δ := by linarith
    positivity
  have hck : ∀ k ∈ range (d - 1), 0 ≤ ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) := by
    intro k hk
    have hk' : k + 1 < d := by rw [Finset.mem_range] at hk; omega
    have : (k : ℝ) + 1 < d := by exact_mod_cast hk'
    exact mul_nonneg (by positivity) (by linarith)
  have hS0 : 0 ≤ (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((1 / (d.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin d), P.awV hd w σ k) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => mul_nonneg (hck k hk) ?_)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => P.awV_nonneg hd w σ k)
  refine le_trans (P.l2_pairdec hd w hw)
    (le_trans (l2_wsum_le (l2K d δ) _ _ _ hck ?_) (mul_le_mul_of_nonneg_right hKle hS0))
  intro k _ σ
  split_ifs with h
  · exact hpair σ k h
  · exact mul_nonneg hKpos (P.awV_nonneg hd w σ k)

end DirectedProblem

end CritFPTAS
