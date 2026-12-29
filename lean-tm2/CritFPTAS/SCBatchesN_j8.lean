import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCAngSSM

/-!
# SC-BATCHES node [J8] `j8`: proof of `J8Stmt` (proof/batches.md:90-93)

Sorry-free proof of `CritFPTAS.SCBatches.N.j8_proof : J8Stmt d`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS CritFPTAS.SCBatches

namespace J8Aux

/-! ## Section 1: Analytic and algebraic preliminaries -/

lemma qd_eq_one_sub_inv {d : ℕ} (hd : 2 ≤ d) : qd d = 1 - (d : ℝ)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold qd; field_simp

lemma d_mul_lamc_mul_qd_pow {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) * lamc d * qd d ^ (d + 1) = 1 := by
  have h1 := lamc_eq hd
  have hq := qd_pos hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hden : (d : ℝ) * qd d ^ (d + 1) ≠ 0 := by positivity
  rw [h1]; field_simp

lemma one_lt_qd_mul_one_add_lamc {d : ℕ} (hd : 2 ≤ d) :
    1 < qd d * (1 + lamc d) := by
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hfix := fixed_point hd
  have hl := lamc_pos hd
  have hpow : qd d ^ d < 1 := pow_lt_one₀ hq.le hq1 (by omega)
  have h1 : 1 / (1 + lamc d) < 1 / (1 + lamc d * qd d ^ d) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  rw [hfix] at h1
  rw [div_lt_iff₀ (by positivity)] at h1
  linarith

lemma qd_mul_one_add_lamc_eq {d : ℕ} (hd : 2 ≤ d) :
    qd d * (1 + lamc d) = ((d : ℝ) - 1 + (qd d ^ d)⁻¹) / d := by
  have hq := qd_pos hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hpow := lamc_mul_qd_pow hd
  have hqpow : qd d ^ d ≠ 0 := by positivity
  have hlam : lamc d = (1 / ((d : ℝ) - 1)) * (qd d ^ d)⁻¹ := by
    rw [← hpow]; field_simp
  rw [hlam]
  unfold qd
  field_simp

/-- Single-coordinate global contraction of `angF lam` for `0 ≤ lam ≤ lamc d` (batches.md:90). -/
lemma angF_single_lip {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (i₀ : Fin d) (y y' : Fin d → ℝ) (hother : ∀ i, i ≠ i₀ → y i = y' i) :
    |CriticalCounting.angF lam y - CriticalCounting.angF lam y'| ≤
      Real.sqrt (lamc d / (1 + lamc d)) * |y i₀ - y' i₀| := by
  set ρ : ℝ := Real.sqrt (lamc d / (1 + lamc d)) with hρ
  have hlamc := lamc_pos hd
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set δ : Fin d → ℝ := fun i => y i - y' i with hδ
  have hδ_zero : ∀ i, i ≠ i₀ → δ i = 0 := fun i hi => by simp [hδ, hother i hi]
  have hφ := CriticalCounting.hasDerivAt_angF_line lam y' δ
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * (ρ * |δ i₀|)) (ρ * |δ i₀|) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const (ρ * |δ i₀|)
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    set x : Fin d → ℝ := fun i => y' i + r * δ i with hx
    set P := ∏ i, (Real.cosh (x i))⁻¹ with hP
    have hP0 : 0 ≤ P := prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
    set S := Real.sqrt lam * P with hS
    have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) hP0
    have hR : 0 < Real.sqrt (1 + S ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsum : ∑ i, Real.tanh (x i) * δ i = Real.tanh (x i₀) * δ i₀ := by
      rw [Finset.sum_eq_single i₀]
      · intro i _ hi; simp [hδ_zero i hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hderiv_eq : (Real.sqrt (1 + (Real.sqrt lam * P) ^ 2))⁻¹ *
        (Real.sqrt lam * (P * -∑ i, Real.tanh (x i) * δ i)) =
        -((Real.sqrt (1 + S ^ 2))⁻¹ * S * Real.tanh (x i₀)) * δ i₀ := by
      rw [hsum, hS]; ring
    rw [hderiv_eq, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (1 + S ^ 2))⁻¹ * S)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    -- bound `(S / √(1 + S^2)) * |tanh(x i₀)| ≤ √(λ_c / (1 + λ_c))`
    set Pother := ∏ i ∈ univ.erase i₀, (Real.cosh (x i))⁻¹ with hPo
    have hPo0 : 0 ≤ Pother := prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
    have hPo1 : Pother ≤ 1 := prod_le_one₀ (fun i _ => (inv_pos.2 (Real.cosh_pos _)).le)
      (fun i _ => inv_le_one_of_one_le₀ (Real.one_le_cosh _))
    have hP_split : P = (Real.cosh (x i₀))⁻¹ * Pother := by
      rw [hP, hPo, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i₀)]
    set A : ℝ := lam * Pother ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    have hA_le : A ≤ lamc d := by
      have hPo2 : Pother ^ 2 ≤ 1 := by nlinarith
      nlinarith
    set u : ℝ := (Real.cosh (x i₀))⁻¹ ^ 2 with hu
    have hu0 : 0 < u := by positivity
    have hcosh_pos : 0 < Real.cosh (x i₀) := Real.cosh_pos _
    have htanh2 : Real.tanh (x i₀) ^ 2 = 1 - u := by
      rw [hu, Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow]
      have hc := Real.cosh_sq' (x i₀)
      have hne : Real.cosh (x i₀) ^ 2 ≠ 0 := by positivity
      field_simp
      linarith
    have hS2 : S ^ 2 = A * u := by
      rw [hS, hP_split, mul_pow, Real.sq_sqrt hl0, mul_pow, hA, hu]; ring
    have hsq_le : ((Real.sqrt (1 + S ^ 2))⁻¹ * S * |Real.tanh (x i₀)|) ^ 2 ≤
        lamc d / (1 + lamc d) := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), sq_abs, hS2, htanh2]
      have h1 : 0 < 1 + A * u := by positivity
      have h2 : 0 < 1 + lamc d := by positivity
      have h3 : (1 + A * u)⁻¹ * (A * u) * (1 - u) = A * u * (1 - u) / (1 + A * u) := by ring
      rw [h3, div_le_div_iff₀ h1 h2]
      -- Goal: `A * u * (1 - u) * (1 + λ_c) ≤ λ_c * (1 + A * u)`
      -- Since `A ≤ λ_c`, suffices `(1 + A)(1 + A u^2) ≥ 1 + A u`, i.e. `A u(1-u)(1+A) ≤ A(1+Au)`
      have hkey : A * u * (1 - u) * (1 + A) ≤ A * (1 + A * u) := by
        nlinarith [sq_nonneg (u - 1 / 2), mul_nonneg hA0 (sq_nonneg u)]
      have h4 : A * (1 + A * u) * (1 + lamc d) ≤ lamc d * (1 + A * u) * (1 + A) := by
        nlinarith [mul_nonneg hA0 hu0.le]
      have h5 : 0 < 1 + A := by positivity
      nlinarith
    calc (Real.sqrt (1 + S ^ 2))⁻¹ * S * |Real.tanh (x i₀)|
        = Real.sqrt (((Real.sqrt (1 + S ^ 2))⁻¹ * S * |Real.tanh (x i₀)|) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (lamc d / (1 + lamc d)) := Real.sqrt_le_sqrt hsq_le)
  have e1 : (fun i => y' i + 1 * δ i) = y := by funext i; simp [hδ]
  have e0 : (fun i => y' i + 0 * δ i) = y' := by funext i; simp
  rw [e1, e0] at hcmp
  simpa [hδ, hρ] using hcmp

/-- Product perturbation bound: `|∏ r_s - 1| ≤ exp(∑ δ_s) - 1` when `|r_s - 1| ≤ δ_s`. -/
lemma prod_ratio_diff_le {α : Type*} [DecidableEq α] (S : Finset α) (r δ : α → ℝ)
    (h : ∀ s ∈ S, 0 ≤ δ s ∧ |r s - 1| ≤ δ s) :
    |∏ s ∈ S, r s - 1| ≤ Real.exp (∑ s ∈ S, δ s) - 1 := by
  have hkey : 1 + |∏ s ∈ S, r s - 1| ≤ ∏ s ∈ S, (1 + δ s) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha' := h a (Finset.mem_insert_self a S)
      have hS := ih (fun s hs => h s (Finset.mem_insert_of_mem hs))
      set P := ∏ s ∈ S, r s
      have hP : |P| ≤ 1 + |P - 1| := by
        calc |P| = |(P - 1) + 1| := by ring_nf
          _ ≤ |P - 1| + |1| := abs_add_le _ _
          _ = 1 + |P - 1| := by rw [abs_one]; ring
      have hsplit : r a * P - 1 = (r a - 1) * P + (P - 1) := by ring
      have hdiff : |r a * P - 1| ≤ δ a * (1 + |P - 1|) + |P - 1| := by
        rw [hsplit]
        calc |(r a - 1) * P + (P - 1)|
            ≤ |(r a - 1) * P| + |P - 1| := abs_add_le _ _
          _ = |r a - 1| * |P| + |P - 1| := by rw [abs_mul]
          _ ≤ δ a * (1 + |P - 1|) + |P - 1| := by
              have := mul_le_mul ha'.2 hP (abs_nonneg _) ha'.1
              linarith
      have hprod : (1 + δ a) * (1 + |P - 1|) ≤ (1 + δ a) * ∏ s ∈ S, (1 + δ s) :=
        mul_le_mul_of_nonneg_left hS (by linarith [ha'.1])
      linarith
  have hexp : ∏ s ∈ S, (1 + δ s) ≤ Real.exp (∑ s ∈ S, δ s) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun s hs => by linarith [(h s hs).1])
      (fun s _ => by linarith [Real.add_one_le_exp (δ s)])
  linarith

lemma exp_sub_one_le_mul {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ Real.exp M * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have h3 : Real.exp x - 1 ≤ Real.exp x * x := by linarith
  have h4 : Real.exp x * x ≤ Real.exp M * x :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hxM) hx
  linarith

lemma geom_tail_sum_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {t₀ t₁ : ℕ} (ht : t₀ ≤ t₁) :
    ∑ s ∈ Ico t₀ t₁, ρ ^ s ≤ ρ ^ t₀ / (1 - ρ) := by
  have h1 : (1 - ρ) * ∑ s ∈ Ico t₀ t₁, ρ ^ s = ρ ^ t₀ - ρ ^ t₁ := by
    induction t₁, ht using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, mul_add, ih, pow_succ]; ring
  have hden : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ hden, mul_comm, h1]
  linarith [pow_nonneg hρ0 t₁]

lemma R_mul_exp_neg_le {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) :
    x * Real.exp (-(κ * x)) ≤ 1 / κ := by
  have h1 : 1 + κ * x ≤ Real.exp (κ * x) := by linarith [Real.add_one_le_exp (κ * x)]
  have h2 : κ * x ≤ Real.exp (κ * x) := by linarith
  have h3 : Real.exp (-(κ * x)) * (κ * x) ≤ Real.exp (-(κ * x)) * Real.exp (κ * x) :=
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
  rw [le_div_iff₀ hκ]; linarith

lemma prod_sub_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (f g : α → ℝ) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ S, |f x| ≤ B) (hg : ∀ x ∈ S, |g x| ≤ B) (hd : ∀ x ∈ S, |f x - g x| ≤ ε) :
    |∏ x ∈ S, f x - ∏ x ∈ S, g x| ≤ (S.card : ℝ) * B ^ (S.card - 1) * ε := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hfa := hf a (Finset.mem_insert_self a S)
    have hga := hg a (Finset.mem_insert_self a S)
    have hda := hd a (Finset.mem_insert_self a S)
    have hS := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      (fun x hx => hd x (Finset.mem_insert_of_mem hx))
    have hprod_g : |∏ x ∈ S, g x| ≤ B ^ S.card := by
      rw [Finset.abs_prod]
      calc ∏ x ∈ S, |g x| ≤ ∏ _x ∈ S, B :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun x hx => hg x (Finset.mem_insert_of_mem hx))
        _ = B ^ S.card := by simp
    have hsplit : f a * ∏ x ∈ S, f x - g a * ∏ x ∈ S, g x =
        (f a - g a) * ∏ x ∈ S, g x + f a * (∏ x ∈ S, f x - ∏ x ∈ S, g x) := by ring
    rw [hsplit]
    calc |(f a - g a) * ∏ x ∈ S, g x + f a * (∏ x ∈ S, f x - ∏ x ∈ S, g x)|
        ≤ |(f a - g a) * ∏ x ∈ S, g x| + |f a * (∏ x ∈ S, f x - ∏ x ∈ S, g x)| := abs_add_le _ _
      _ = |f a - g a| * |∏ x ∈ S, g x| + |f a| * |∏ x ∈ S, f x - ∏ x ∈ S, g x| := by
          rw [abs_mul, abs_mul]
      _ ≤ ε * B ^ S.card + B * ((S.card : ℝ) * B ^ (S.card - 1) * ε) := by
          gcongr
      _ ≤ ((S.card + 1 : ℕ) : ℝ) * B ^ (S.card + 1 - 1) * ε := by
          cases hSc : S.card with
          | zero => simp
          | succ m =>
            have hsub : m + 1 - 1 = m := by omega
            have hEq : ε * B ^ (m + 1) + B * (((m + 1 : ℕ) : ℝ) * B ^ m * ε) =
                (((m + 1) + 1 : ℕ) : ℝ) * B ^ ((m + 1) + 1 - 1) * ε := by
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              rw [pow_succ']; ring
            rw [hsub, hEq]

/-! ## Section 2: `bPlus` monotonicity, `sRow = hcOcc`, and `hcMu` spatial Markov -/

section graph_prob

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Surviving paths of length `k` from `z` avoiding `a` and `O` after the start. -/
def survFull (O : Finset V) (a z : V) (k : ℕ) : Finset (List V) :=
  (Walks.pfrom G z).filter (fun l => l.length = k + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)

def prevV (a z : V) (p : List V) : V :=
  if p.length = 1 then a else p.dropLast.getLastD z

lemma bPlus_eq_card (d : ℕ) (O : Finset V) (a z : V) (k : ℕ) :
    SCCutsPre.bPlus G d O a z k = 1 - ((survFull G O a z k).card : ℝ) * ((d : ℝ)⁻¹) ^ k := by
  simp [SCCutsPre.bPlus, survFull]

lemma split_dropLast_getLastD {l : List V} (hl : l ≠ []) (x : V) :
    l.dropLast ++ [l.getLastD x] = l := by
  have h1 : l.getLastD x = l.getLast hl := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl]; rfl
  rw [h1, List.dropLast_append_getLast hl]

lemma adj_prevV_end {O : Finset V} {a z : V} (haz : G.Adj a z) {k : ℕ} {p : List V}
    (hp : p ∈ survFull G O a z k) :
    G.Adj (p.getLastD z) (prevV a z p) := by
  simp only [survFull, mem_filter, Walks.mem_pfrom] at hp
  obtain ⟨⟨hhead, -, hch⟩, hlen, -⟩ := hp
  by_cases h1 : p.length = 1
  · rcases p with _ | ⟨y, _ | ⟨w, t⟩⟩
    · simp at h1
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead; simp [prevV, haz.symm]
    · simp at h1
  · have hpne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hpdl_ne : p.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hsplit : p.dropLast ++ [p.getLastD z] = p := split_dropLast_getLastD hpne z
    rw [← hsplit] at hch
    have hadj := (List.isChain_append.1 hch).2.2 (p.dropLast.getLastD z)
      ((Walks.getLastD_eq_iff hpdl_ne).1 rfl) (p.getLastD z) (by simp)
    simp only [prevV, h1, ↓reduceIte]
    exact hadj.symm

lemma card_survFull_succ_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V)
    {a z : V} (haz : G.Adj a z) (k : ℕ) :
    (survFull G O a z (k + 1)).card ≤ d * (survFull G O a z k).card := by
  set T := (survFull G O a z k).sigma
    (fun p => (G.neighborFinset (p.getLastD z)).erase (prevV a z p))
  have hinj : ∀ l ∈ survFull G O a z (k + 1),
      (⟨l.dropLast, l.getLastD z⟩ : Σ _ : List V, V) ∈ T := by
    intro l hl
    simp only [survFull, mem_filter, Walks.mem_pfrom] at hl
    obtain ⟨⟨hhead, hnd, hch⟩, hlen, ha, hO⟩ := hl
    have hlne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hdl_ne : l.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hsplit : l.dropLast ++ [l.getLastD z] = l := split_dropLast_getLastD hlne z
    have hdl_len : l.dropLast.length = k + 1 := by simp [hlen]
    have hdl_head : l.dropLast.head? = some z := by
      rw [← hsplit, List.head?_append_of_ne_nil _ hdl_ne] at hhead; exact hhead
    have hdl_nd : l.dropLast.Nodup := by
      rw [← hsplit] at hnd; exact (List.nodup_append.1 hnd).1
    have hdl_ch : l.dropLast.IsChain G.Adj := by
      rw [← hsplit] at hch; exact (List.isChain_append.1 hch).1
    have hdl_a : a ∉ l.dropLast := fun h => ha (by rw [← hsplit]; exact List.mem_append_left _ h)
    have hdl_O : ∀ v ∈ l.dropLast.tail, v ∉ O := fun v hv => by
      apply hO v
      rcases l with _ | ⟨hd, tl⟩
      · simp at hlne
      · rcases tl with _ | ⟨hd2, tl2⟩
        · simp at hlen
        · simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil hd2 tl2),
            List.tail_cons] at hv ⊢
          exact List.dropLast_subset _ hv
    have hdl_mem : l.dropLast ∈ survFull G O a z k := by
      simp only [survFull, mem_filter, Walks.mem_pfrom]
      exact ⟨⟨hdl_head, hdl_nd, hdl_ch⟩, hdl_len, hdl_a, hdl_O⟩
    have hadj : G.Adj (l.dropLast.getLastD z) (l.getLastD z) := by
      rw [← hsplit] at hch
      exact (List.isChain_append.1 hch).2.2 _ ((Walks.getLastD_eq_iff hdl_ne).1 rfl) _ (by simp)
    have hne_prev : l.getLastD z ≠ prevV a z l.dropLast := by
      unfold prevV
      split_ifs with h1
      · intro heq; apply ha; rw [← heq]; rw [← hsplit]; simp
      · have hdl2_ne : l.dropLast.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hprev_mem : l.dropLast.dropLast.getLastD z ∈ l.dropLast := by
          have := split_dropLast_getLastD hdl_ne z
          rw [← this]; apply List.mem_append_left
          have := split_dropLast_getLastD hdl2_ne z
          rw [← this]; simp
        intro heq
        rw [← hsplit] at hnd
        have hdisj := (List.nodup_append.1 hnd).2.2
        exact hdisj _ (heq ▸ hprev_mem) (l.getLastD z) (by simp) rfl
    exact Finset.mem_sigma.2 ⟨hdl_mem, Finset.mem_erase.2 ⟨hne_prev,
      (G.mem_neighborFinset _ _).2 hadj⟩⟩
  have hcard_le : (survFull G O a z (k + 1)).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun l => ⟨l.dropLast, l.getLastD z⟩) hinj ?_
    intro l₁ hl₁ l₂ hl₂ heq
    have h1ne : l₁ ≠ [] := by
      simp only [survFull] at hl₁; intro h; rw [h] at hl₁; simp at hl₁
    have h2ne : l₂ ≠ [] := by
      simp only [survFull] at hl₂; intro h; rw [h] at hl₂; simp at hl₂
    have hdl : l₁.dropLast = l₂.dropLast := congrArg Sigma.fst heq
    have hlast : l₁.getLastD z = l₂.getLastD z := by
      have := congrArg Sigma.snd heq; simpa using this
    rw [← split_dropLast_getLastD h1ne z, ← split_dropLast_getLastD h2ne z, hdl, hlast]
  have hT_le : T.card ≤ d * (survFull G O a z k).card := by
    rw [Finset.card_sigma]
    calc ∑ p ∈ survFull G O a z k, ((G.neighborFinset (p.getLastD z)).erase (prevV a z p)).card
        ≤ ∑ _p ∈ survFull G O a z k, d := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hadj := adj_prevV_end G haz hp
          have hmem : prevV a z p ∈ G.neighborFinset (p.getLastD z) :=
            (G.mem_neighborFinset _ _).2 hadj
          rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
          have := hdeg (p.getLastD z); omega
      _ = d * (survFull G O a z k).card := by simp [mul_comm]
  exact hcard_le.trans hT_le

lemma bPlus_mono {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V)
    {a z : V} (haz : G.Adj a z) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    SCCutsPre.bPlus G d O a z k₁ ≤ SCCutsPre.bPlus G d O a z k₂ := by
  have hdpos : (0 : ℝ) < d := by positivity
  induction k₂, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine ih.trans ?_
    rw [bPlus_eq_card, bPlus_eq_card]
    have hstep : ((survFull G O a z (k + 1)).card : ℝ) ≤
        (d : ℝ) * ((survFull G O a z k).card : ℝ) := by
      exact_mod_cast card_survFull_succ_le G hdeg O haz k
    have h1 : ((survFull G O a z (k + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (k + 1) ≤
        ((survFull G O a z k).card : ℝ) * ((d : ℝ)⁻¹) ^ k := by
      rw [pow_succ']
      calc ((survFull G O a z (k + 1)).card : ℝ) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ k)
          ≤ ((d : ℝ) * (survFull G O a z k).card) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ k) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = ((d : ℝ) * (d : ℝ)⁻¹) * ((survFull G O a z k).card * ((d : ℝ)⁻¹) ^ k) := by ring
        _ = (survFull G O a z k).card * ((d : ℝ)⁻¹) ^ k := by
            rw [mul_inv_cancel₀ hdpos.ne', one_mul]
    linarith

lemma bPlus_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V)
    {a z : V} (haz : G.Adj a z) (k : ℕ) :
    0 ≤ SCCutsPre.bPlus G d O a z k := by
  refine le_trans ?_ (bPlus_mono G hd hdeg O haz (Nat.zero_le k))
  rw [bPlus_eq_card, pow_zero, mul_one]
  have hsub : survFull G O a z 0 ⊆ {[z]} := by
    intro l hl
    simp only [survFull, mem_filter, Walks.mem_pfrom] at hl
    rcases l with _ | ⟨y, _ | ⟨w, t⟩⟩
    · simp at hl
    · simp only [List.head?_cons, Option.some.injEq] at hl
      rw [hl.1.1, mem_singleton]
    · simp at hl
  have hc : (survFull G O a z 0).card ≤ 1 := by simpa using Finset.card_le_card hsub
  have hc' : ((survFull G O a z 0).card : ℝ) ≤ 1 := by exact_mod_cast hc
  linarith

lemma bDart_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (O : Finset V)
    {a z : V} (haz : G.Adj a z) (k : ℕ) :
    0 ≤ SCCutsPre.bDart G d O a z k := by
  unfold SCCutsPre.bDart
  split_ifs
  · exact zero_le_one
  · exact bPlus_nonneg G hd hdeg O haz k

/-- `sRow (hcMu G lam) a x = SCClock.hcOcc G lam (univ.erase a) x` for any `lam ≥ 0` and `a ~ x`. -/
lemma sRow_eq_hcOcc_gen {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a x : V} (hax : G.Adj a x) :
    SCCutsPre.sRow (SCProb.hcMu G lam) a x = SCClock.hcOcc G lam (univ.erase a) x := by
  have hZpos : 0 < SCClock.Zw G lam univ := SCClock.Zw_pos hlam univ
  have hZapos : 0 < SCClock.Zw G lam (univ.erase a) := SCClock.Zw_pos hlam (univ.erase a)
  have htot : ∑ τ : V → Bool, SCProb.hcWeight G lam τ = SCClock.Zw G lam univ := by
    have h := SCProb.hc_transfer G lam univ (by simp) (fun _ => 1)
    simpa [SCClock.Zw] using h
  have hocc_eq : ∀ (z : V) (τ : V → Bool), SCCutsPre.occB z τ = SCClock.occ z (SCProb.occSet τ) :=
    fun z τ => by unfold SCCutsPre.occB SCClock.occ SCProb.occSet; simp
  have hEx_x : SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB x) =
      (∑ I ∈ indepSets G univ, (∏ v ∈ I, lam v) * SCClock.occ x I) / SCClock.Zw G lam univ := by
    unfold SCCutsPre.Ex SCProb.hcMu
    rw [htot]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    rw [← SCProb.hc_transfer G lam univ (by simp) (SCClock.occ x)]
    exact Finset.sum_congr rfl fun τ _ => by rw [hocc_eq x τ]
  have hEx_a : 1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) =
      SCClock.Zw G lam (univ.erase a) / SCClock.Zw G lam univ := by
    unfold SCCutsPre.Ex SCProb.hcMu
    rw [htot]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, one_sub_div hZpos.ne', ← htot, ← Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ τ : V → Bool, (SCProb.hcWeight G lam τ -
          SCProb.hcWeight G lam τ * SCCutsPre.occB a τ) =
        ∑ τ : V → Bool, SCProb.hcWeight G lam τ * (1 - SCClock.occ a (SCProb.occSet τ)) :=
      Finset.sum_congr rfl fun τ _ => by rw [hocc_eq a τ]; ring
    rw [h1, SCProb.hc_transfer G lam univ (by simp) (fun I => 1 - SCClock.occ a I)]
    unfold SCClock.Zw
    have hfilt : indepSets G (univ.erase a) = (indepSets G univ).filter (fun I => a ∉ I) := by
      ext I
      simp only [Finset.mem_filter, SCClock.mem_indepSets, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hsub, hI⟩ => ⟨hI, fun ha => (Finset.mem_erase.1 (hsub ha)).1 rfl⟩,
        fun ⟨hI, hna⟩ => ⟨fun z hz => Finset.mem_erase.2 ⟨fun h => hna (h ▸ hz), Finset.mem_univ z⟩,
          hI⟩⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold SCClock.occ; split_ifs <;> ring
  have hnum_eq : ∑ I ∈ indepSets G univ, (∏ v ∈ I, lam v) * SCClock.occ x I =
      ∑ I ∈ indepSets G (univ.erase a), (∏ v ∈ I, lam v) * SCClock.occ x I := by
    have hsub : indepSets G (univ.erase a) ⊆ indepSets G univ := fun I hI =>
      SCClock.mem_indepSets.2 ⟨Finset.subset_univ _, (SCClock.mem_indepSets.1 hI).2⟩
    refine (Finset.sum_subset hsub fun I hIu hIna => ?_).symm
    have hI := (SCClock.mem_indepSets.1 hIu).2
    have haI : a ∈ I := by
      by_contra hna
      exact hIna (SCClock.mem_indepSets.2
        ⟨fun z hz => Finset.mem_erase.2 ⟨fun h => hna (h ▸ hz), Finset.mem_univ z⟩, hI⟩)
    have hnx : x ∉ I := fun hxI => hI a haI x hxI hax
    simp [SCClock.occ, hnx]
  unfold SCCutsPre.sRow SCClock.hcOcc SCClock.hcE
  rw [hEx_x, hEx_a, hnum_eq, div_div_div_cancel_right₀ hZpos.ne']

lemma hcOcc_bounds {d : ℕ} (hd : 2 ≤ d) {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d)
    (T : Finset V) (z : V) :
    0 ≤ SCClock.hcOcc G lam T z ∧ SCClock.hcOcc G lam T z ≤ lamc d / (1 + lamc d) := by
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hlamc := lamc_pos hd
  by_cases hz : z ∈ T
  · rw [SCClock.hcOcc_eq hlam0 hz, SCClock.Zw_delete lam hz]
    have hA : 0 < SCClock.Zw G lam (T.erase z) := SCClock.Zw_pos hlam0 _
    have hB : 0 < SCClock.Zw G lam (delN G T z) := SCClock.Zw_pos hlam0 _
    have hBA : SCClock.Zw G lam (delN G T z) ≤ SCClock.Zw G lam (T.erase z) := by
      unfold SCClock.Zw
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => ?_)
        (fun I _ _ => Finset.prod_nonneg fun v _ => hlam0 v)
      rw [SCClock.mem_indepSets] at hI ⊢
      exact ⟨hI.1.trans (Finset.filter_subset _ _), hI.2⟩
    have hnum0 : 0 ≤ lam z * SCClock.Zw G lam (delN G T z) := mul_nonneg (hlam0 z) hB.le
    have hden : 0 < SCClock.Zw G lam (T.erase z) + lam z * SCClock.Zw G lam (delN G T z) := by
      linarith
    refine ⟨div_nonneg hnum0 hden.le, ?_⟩
    rw [div_le_div_iff₀ hden (by linarith)]
    have h1 : lam z * SCClock.Zw G lam (delN G T z) ≤ lamc d * SCClock.Zw G lam (T.erase z) :=
      mul_le_mul (hlam z).2 hBA hB.le hlamc.le
    nlinarith
  · rw [SCClock.hcOcc_of_notMem lam hz]
    exact ⟨le_rfl, div_nonneg hlamc.le (by linarith)⟩

/-- `Zw` factorizes across two disjoint subsets with no edges between them. -/
lemma Zw_union_of_no_adj (lam : V → ℝ) {A B : Finset V} (hdisj : Disjoint A B)
    (hnoadj : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    SCClock.Zw G lam (A ∪ B) = SCClock.Zw G lam A * SCClock.Zw G lam B := by
  unfold SCClock.Zw
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun K _ => (K ∩ A, K ∩ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    rw [SCClock.mem_indepSets] at hK
    rw [Finset.mem_product, SCClock.mem_indepSets, SCClock.mem_indepSets]
    exact ⟨⟨Finset.inter_subset_right, fun x hx y hy =>
      hK.2 x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy)⟩,
      ⟨Finset.inter_subset_right, fun x hx y hy =>
      hK.2 x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy)⟩⟩
  · intro p hp
    rw [Finset.mem_product, SCClock.mem_indepSets, SCClock.mem_indepSets] at hp
    rw [SCClock.mem_indepSets]
    refine ⟨Finset.union_subset_union hp.1.1 hp.2.1, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact hp.1.2 x hx y hy
    · exact hnoadj x (hp.1.1 hx) y (hp.2.1 hy)
    · exact fun h => hnoadj y (hp.1.1 hy) x (hp.2.1 hx) h.symm
    · exact hp.2.2 x hx y hy
  · intro K hK
    rw [SCClock.mem_indepSets] at hK
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases Finset.mem_union.1 (hK.1 hx) with hA | hB
      · exact Or.inl ⟨hx, hA⟩
      · exact Or.inr ⟨hx, hB⟩
  · intro p hp
    rw [Finset.mem_product, SCClock.mem_indepSets, SCClock.mem_indepSets] at hp
    refine Prod.ext ?_ ?_
    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hA⟩ => h.elim id (fun h2 => absurd (hp.2.1 h2) (Finset.disjoint_left.1 hdisj hA)),
        fun h1 => ⟨Or.inl h1, hp.1.1 h1⟩⟩
    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hB⟩ => h.elim (fun h1 => absurd (hp.1.1 h1) (Finset.disjoint_right.1 hdisj hB)) id,
        fun h2 => ⟨Or.inr h2, hp.2.1 h2⟩⟩
  · intro K hK
    have hKAB : Disjoint (K ∩ A) (K ∩ B) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have heq : (K ∩ A) ∪ (K ∩ B) = K := by
      rw [SCClock.mem_indepSets] at hK
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hx => (Finset.mem_union.1 (hK.1 hx)).elim (fun hA => Or.inl ⟨hx, hA⟩)
          (fun hB => Or.inr ⟨hx, hB⟩)⟩
    conv_lhs => rw [← heq]
    exact Finset.prod_union hKAB

lemma Zw_biUnion_of_pairwise_no_adj {α : Type*} [DecidableEq α] (lam : V → ℝ) (S : Finset α)
    (f : α → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i) (f j))
    (hnoadj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, ¬ G.Adj x y) :
    SCClock.Zw G lam (S.biUnion f) = ∏ i ∈ S, SCClock.Zw G lam (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty, SCClock.Zw]
    have : indepSets G (∅ : Finset V) = {∅} := by
      ext I; simp only [SCClock.mem_indepSets, Finset.subset_empty, Finset.mem_singleton]
      exact ⟨And.left, fun h => ⟨h, by subst h; intro x hx; simp at hx⟩⟩
    rw [this]; simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hda : Disjoint (f a) (S.biUnion f) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun b hb =>
        hdisj a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb)
          (fun h => ha (h ▸ hb))
    have hna : ∀ x ∈ f a, ∀ y ∈ S.biUnion f, ¬ G.Adj x y := fun x hx y hy => by
      obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
      exact hnoadj a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb)) x hx y hyb
    rw [Zw_union_of_no_adj G lam hda hna, ih
      (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi j hj => hnoadj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

lemma one_sub_hcOcc_eq {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (T : Finset V) (v : V) :
    1 - SCClock.hcOcc G lam T v = SCClock.Zw G lam (T.erase v) / SCClock.Zw G lam T := by
  have hZ := (SCClock.Zw_pos (G := G) hlam T).ne'
  by_cases hv : v ∈ T
  · rw [SCClock.hcOcc_eq hlam hv, one_sub_div hZ, SCClock.Zw_delete lam hv]; ring
  · rw [SCClock.hcOcc_of_notMem lam hv, sub_zero, Finset.erase_eq_of_notMem hv, div_self hZ]

/-- Tree star recursion for `SCClock.hcOcc`: deleting `v ∈ T` splits `T.erase v` into pairwise
disjoint, mutually non-adjacent components `f i`, and `delN G T v` erases `c i` from each `f i`. -/
lemma hcOcc_star_recur {α : Type*} [DecidableEq α] {lam : V → ℝ} (hlam : ∀ w, 0 ≤ lam w)
    {T : Finset V} {v : V} (hv : v ∈ T) (S : Finset α) (f : α → Finset V) (c : α → V)
    (herase : T.erase v = S.biUnion f)
    (hdelN : delN G T v = S.biUnion (fun i => (f i).erase (c i)))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i) (f j))
    (hnoadj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, ¬ G.Adj x y) :
    SCClock.hcOcc G lam T v =
      (lam v * ∏ i ∈ S, (1 - SCClock.hcOcc G lam (f i) (c i))) /
        (1 + lam v * ∏ i ∈ S, (1 - SCClock.hcOcc G lam (f i) (c i))) := by
  have hdisj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint ((f i).erase (c i)) ((f j).erase (c j)) :=
    fun i hi j hj hij => (hdisj i hi j hj hij).mono (Finset.erase_subset _ _)
      (Finset.erase_subset _ _)
  have hnoadj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ x ∈ (f i).erase (c i), ∀ y ∈ (f j).erase (c j), ¬ G.Adj x y :=
    fun i hi j hj hij x hx y hy =>
      hnoadj i hi j hj hij x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  have hZe : SCClock.Zw G lam (T.erase v) = ∏ i ∈ S, SCClock.Zw G lam (f i) := by
    rw [herase]; exact Zw_biUnion_of_pairwise_no_adj G lam S f hdisj hnoadj
  have hZd : SCClock.Zw G lam (delN G T v) = ∏ i ∈ S, SCClock.Zw G lam ((f i).erase (c i)) := by
    rw [hdelN]; exact Zw_biUnion_of_pairwise_no_adj G lam S _ hdisj' hnoadj'
  have hprod : ∏ i ∈ S, (1 - SCClock.hcOcc G lam (f i) (c i)) =
      SCClock.Zw G lam (delN G T v) / SCClock.Zw G lam (T.erase v) := by
    rw [hZd, hZe, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => one_sub_hcOcc_eq G hlam (f i) (c i)
  have hZe_pos : (0 : ℝ) < SCClock.Zw G lam (T.erase v) := SCClock.Zw_pos hlam _
  have hZd_pos : (0 : ℝ) < SCClock.Zw G lam (delN G T v) := SCClock.Zw_pos hlam _
  have hZT_pos : (0 : ℝ) < SCClock.Zw G lam T := SCClock.Zw_pos hlam _
  rw [SCClock.hcOcc_eq hlam hv, SCClock.Zw_delete lam hv, hprod]
  have hden : 0 < 1 + lam v * (SCClock.Zw G lam (delN G T v) / SCClock.Zw G lam (T.erase v)) := by
    have := hlam v; positivity
  field_simp

lemma sum_hcWeight_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ τ : V → Bool, SCProb.hcWeight G lam τ := by
  have h0 : 0 ≤ ∑ τ : V → Bool, SCProb.hcWeight G lam τ :=
    Finset.sum_nonneg fun τ _ => by
      unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun v _ => hlam v
      · exact le_rfl
  have hfalse : SCProb.hcWeight G lam (fun _ => false) = 1 := by
    unfold SCProb.hcWeight
    have hocc : SCProb.occSet (fun _ : V => false) = ∅ := by ext v; simp [SCProb.occSet]
    have hind : IsIndep G (∅ : Finset V) := fun x hx => absurd hx (Finset.notMem_empty x)
    rw [hocc, if_pos hind]
    simp
  have hle := Finset.single_le_sum (f := fun τ => SCProb.hcWeight G lam τ)
    (fun τ _ => by
      unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun v _ => hlam v
      · exact le_rfl) (Finset.mem_univ (fun _ => false))
  linarith

lemma hcMu_pos_update_false {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) (z : V) :
    0 < SCProb.hcMu G lam (Function.update σ z false) := by
  have hZ := sum_hcWeight_pos G hlam
  unfold SCProb.hcMu at hσ ⊢
  rw [div_pos_iff_of_pos_right hZ] at hσ ⊢
  unfold SCProb.hcWeight at hσ ⊢
  split_ifs at hσ with hI
  · have hocc : SCProb.occSet (Function.update σ z false) = (SCProb.occSet σ).erase z := by
      ext x; simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      by_cases hx : x = z
      · subst hx; simp
      · simp [Function.update, hx]
    have hI' : IsIndep G (SCProb.occSet (Function.update σ z false)) := by
      rw [hocc]
      exact fun x hx y hy => hI x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    rw [if_pos hI', hocc]
    refine Finset.prod_pos fun x hx => ?_
    have hx' := Finset.mem_of_mem_erase hx
    rcases (hlam x).lt_or_eq with hp | hz0
    · exact hp
    · exfalso
      have := Finset.prod_eq_zero hx' hz0.symm
      linarith
  · linarith

/-- Spatial Markov property of `SCCutsPre.condE (SCProb.hcMu G lam)` (adapted from `SCLargeN_large_L2`). -/
lemma condE_spatial_markov {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    (I_int S : Finset V) (hdisj : Disjoint I_int S)
    (hsep : ∀ x ∈ I_int, ∀ y, G.Adj x y → y ∈ I_int ∨ y ∈ S)
    {v : V} (hv : v ∈ I_int) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB v) σ =
      SCClock.hcOcc G lam (I_int.filter fun x => ∀ y ∈ S, G.Adj x y → σ y = false) v := by
  have hZ := sum_hcWeight_pos G hlam
  set T_free := I_int.filter fun x => ∀ y ∈ S, G.Adj x y → σ y = false
  set FS := univ.filter (fun τ : V → Bool => ∀ x ∈ S, τ x = σ x)
  set OutSet := univ.filter (fun τ : V → Bool =>
    (∀ x ∈ I_int, τ x = false) ∧ (∀ x ∈ S, τ x = σ x))
  let split_out : (V → Bool) → (V → Bool) := fun τ x => if x ∈ I_int then false else τ x
  let split_in : (V → Bool) → Finset V := fun τ => SCProb.occSet τ ∩ I_int
  let merge : (V → Bool) → Finset V → (V → Bool) :=
    fun τ_out J x => if x ∈ I_int then decide (x ∈ J) else τ_out x
  have hfac : ∀ g : Finset V → ℝ,
      ∑ τ ∈ FS, SCProb.hcWeight G lam τ * g (split_in τ) =
        (∑ τ_out ∈ OutSet, SCProb.hcWeight G lam τ_out) *
          ∑ J ∈ indepSets G T_free, (∏ x ∈ J, lam x) * g J := by
    intro g
    have hbij : ∑ τ ∈ FS, SCProb.hcWeight G lam τ * g (split_in τ) =
        ∑ p ∈ OutSet ×ˢ I_int.powerset,
          SCProb.hcWeight G lam (merge p.1 p.2) * g p.2 := by
      refine Finset.sum_bij' (fun τ _ => (split_out τ, split_in τ)) (fun p _ => merge p.1 p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro τ hτ
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.mem_univ _, fun x hx => by simp [split_out, hx], fun x hx => ?_⟩,
          Finset.inter_subset_right⟩
        have hxI : x ∉ I_int := Finset.disjoint_right.1 hdisj hx
        simp [split_out, hxI, (Finset.mem_filter.1 hτ).2 x hx]
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
        have hxI : x ∉ I_int := Finset.disjoint_right.1 hdisj hx
        simp [merge, hxI, hp.1.2.2 x hx]
      · intro τ _
        funext x
        by_cases hxI : x ∈ I_int
        · cases hτx : τ x <;> simp [merge, split_in, SCProb.occSet, hxI, hτx]
        · simp [merge, split_out, hxI]
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
        refine Prod.ext ?_ ?_
        · funext x
          by_cases hxI : x ∈ I_int
          · simp [split_out, hxI, hp.1.2.1 x hxI]
          · simp [split_out, merge, hxI]
        · ext x
          simp only [split_in, Finset.mem_inter, SCProb.occSet, Finset.mem_filter, Finset.mem_univ,
            true_and, merge]
          by_cases hxI : x ∈ I_int
          · simp [hxI]
          · exact ⟨fun h => absurd h.2 hxI, fun h => absurd (hp.2 h) hxI⟩
      · intro τ _
        have hmerg : merge (split_out τ) (split_in τ) = τ := by
          funext x
          by_cases hxI : x ∈ I_int
          · cases hτx : τ x <;> simp [merge, split_in, SCProb.occSet, hxI, hτx]
          · simp [merge, split_out, hxI]
        rw [hmerg]
    rw [hbij, Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun τ_out hτ_out => ?_
    obtain ⟨-, hτI, hτS⟩ := Finset.mem_filter.1 hτ_out
    have hdisj_occ : Disjoint (SCProb.occSet τ_out) I_int := by
      rw [Finset.disjoint_right]
      intro x hxI hxocc
      have := (Finset.mem_filter.1 hxocc).2
      rw [hτI x hxI] at this; exact Bool.noConfusion this
    have hsub_ind : indepSets G T_free ⊆ I_int.powerset := fun J hJ =>
      Finset.mem_powerset.2 ((SCClock.mem_indepSets.1 hJ).1.trans (Finset.filter_subset _ _))
    rw [← Finset.sum_subset hsub_ind]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJI : J ⊆ I_int := Finset.mem_powerset.1 (hsub_ind hJ)
      have hJT : J ⊆ T_free := (SCClock.mem_indepSets.1 hJ).1
      have hJind : IsIndep G J := (SCClock.mem_indepSets.1 hJ).2
      have hocc : SCProb.occSet (merge τ_out J) = SCProb.occSet τ_out ∪ J := by
        ext x
        simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          merge]
        by_cases hxI : x ∈ I_int
        · simp [hxI, hτI x hxI]
        · simp only [hxI, ↓reduceIte]
          exact ⟨Or.inl, fun h => h.elim id (fun hxJ => absurd (hJI hxJ) hxI)⟩
      have hind_iff : IsIndep G (SCProb.occSet τ_out ∪ J) ↔ IsIndep G (SCProb.occSet τ_out) := by
        constructor
        · intro h x hx y hy
          exact h x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)
        · intro h x hx y hy hadj
          rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
          · exact h x hx y hy hadj
          · have hyI : y ∈ I_int := hJI hy
            rcases hsep y hyI x hadj.symm with hxI | hxS
            · exact Finset.disjoint_left.1 hdisj_occ hx hxI
            · have hxtrue : τ_out x = true := (Finset.mem_filter.1 hx).2
              have hσx : σ x = false := (Finset.mem_filter.1 (hJT hy)).2 x hxS hadj.symm
              rw [hτS x hxS, hσx] at hxtrue; exact Bool.noConfusion hxtrue
          · have hxI : x ∈ I_int := hJI hx
            rcases hsep x hxI y hadj with hyI | hyS
            · exact Finset.disjoint_left.1 hdisj_occ hy hyI
            · have hytrue : τ_out y = true := (Finset.mem_filter.1 hy).2
              have hσy : σ y = false := (Finset.mem_filter.1 (hJT hx)).2 y hyS hadj
              rw [hτS y hyS, hσy] at hytrue; exact Bool.noConfusion hytrue
          · exact hJind x hx y hy hadj
      have hdisj_J : Disjoint (SCProb.occSet τ_out) J :=
        Finset.disjoint_of_subset_right hJI hdisj_occ
      unfold SCProb.hcWeight
      rw [hocc]
      by_cases ho : IsIndep G (SCProb.occSet τ_out)
      · rw [if_pos (hind_iff.2 ho), if_pos ho, Finset.prod_union hdisj_J]; ring
      · rw [if_neg (mt hind_iff.1 ho), if_neg ho]; ring
    · intro J hJpow hJnind
      have hJI : J ⊆ I_int := Finset.mem_powerset.1 hJpow
      have hocc : SCProb.occSet (merge τ_out J) = SCProb.occSet τ_out ∪ J := by
        ext x
        simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          merge]
        by_cases hxI : x ∈ I_int
        · simp [hxI, hτI x hxI]
        · simp only [hxI, ↓reduceIte]
          exact ⟨Or.inl, fun h => h.elim id (fun hxJ => absurd (hJI hxJ) hxI)⟩
      have hnot : ¬ IsIndep G (SCProb.occSet (merge τ_out J)) := by
        rw [hocc]
        intro hU
        apply hJnind
        rw [SCClock.mem_indepSets]
        refine ⟨fun x hxJ => Finset.mem_filter.2 ⟨hJI hxJ, fun y hyS hadj => ?_⟩,
          fun x hx y hy => hU x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)⟩
        by_contra hny
        have hytrue : σ y = true := Bool.eq_true_of_not_eq_false hny
        have hyτ : τ_out y = true := by rw [hτS y hyS, hytrue]
        have hyocc : y ∈ SCProb.occSet τ_out := Finset.mem_filter.2 ⟨Finset.mem_univ y, hyτ⟩
        exact hU x (Finset.mem_union_right _ hxJ) y (Finset.mem_union_left _ hyocc) hadj
      unfold SCProb.hcWeight
      rw [if_neg hnot, zero_mul]
  -- OutSet sum is strictly positive (witnessed by `split_out σ`)
  have hOut_pos : 0 < ∑ τ_out ∈ OutSet, SCProb.hcWeight G lam τ_out := by
    have hmem : split_out σ ∈ OutSet := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx => by simp [split_out, hx], fun x hx => ?_⟩
      have hxI : x ∉ I_int := Finset.disjoint_right.1 hdisj hx
      simp [split_out, hxI]
    have hpos_so : 0 < SCProb.hcWeight G lam (split_out σ) := by
      unfold SCProb.hcMu at hσ
      rw [div_pos_iff_of_pos_right hZ] at hσ
      unfold SCProb.hcWeight at hσ ⊢
      split_ifs at hσ with hI
      · have hsub : SCProb.occSet (split_out σ) ⊆ SCProb.occSet σ := by
          intro x hx
          simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and, split_out] at hx ⊢
          by_cases hxI : x ∈ I_int
          · simp [hxI] at hx
          · simpa [hxI] using hx
        have hI' : IsIndep G (SCProb.occSet (split_out σ)) :=
          fun x hx y hy => hI x (hsub hx) y (hsub hy)
        rw [if_pos hI']
        refine Finset.prod_pos fun x hx => ?_
        rcases (hlam x).lt_or_eq with hp | hz0
        · exact hp
        · exfalso; have := Finset.prod_eq_zero (hsub hx) hz0.symm; linarith
      · linarith
    have hnn : ∀ τ_out ∈ OutSet, 0 ≤ SCProb.hcWeight G lam τ_out := fun τ _ => by
      unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun x _ => hlam x
      · exact le_rfl
    exact lt_of_lt_of_le hpos_so (Finset.single_le_sum hnn hmem)
  -- Put numerator and denominator together
  have hcond_eq : SCCutsPre.condE (SCProb.hcMu G lam) S (SCCutsPre.occB v) σ =
      (∑ τ ∈ FS, SCProb.hcWeight G lam τ * SCCutsPre.occB v τ) /
        (∑ τ ∈ FS, SCProb.hcWeight G lam τ) := by
    unfold SCCutsPre.condE SCProb.hcMu
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have h1 : ∑ τ ∈ FS, SCProb.hcWeight G lam τ / (∑ τ', SCProb.hcWeight G lam τ') *
          SCCutsPre.occB v τ =
        (∑ τ ∈ FS, SCProb.hcWeight G lam τ * SCCutsPre.occB v τ) /
          ∑ τ', SCProb.hcWeight G lam τ' := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ _ => by ring
    have h2 : ∑ τ ∈ FS, SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ' =
        (∑ τ ∈ FS, SCProb.hcWeight G lam τ) / ∑ τ', SCProb.hcWeight G lam τ' := by
      rw [Finset.sum_div]
    rw [h1, h2, div_div_div_cancel_right₀ hZ.ne']
  rw [hcond_eq]
  have hnum : ∑ τ ∈ FS, SCProb.hcWeight G lam τ * SCCutsPre.occB v τ =
      ∑ τ ∈ FS, SCProb.hcWeight G lam τ * SCClock.occ v (split_in τ) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    unfold SCCutsPre.occB SCClock.occ split_in SCProb.occSet
    simp [hv]
  have hden : ∑ τ ∈ FS, SCProb.hcWeight G lam τ =
      ∑ τ ∈ FS, SCProb.hcWeight G lam τ * (1 : ℝ) := by simp
  rw [hnum, hden, hfac (SCClock.occ v), hfac (fun _ => 1)]
  simp only [mul_one]
  rw [mul_div_mul_left _ _ hOut_pos.ne']
  rfl

end graph_prob

/-! ## Section 3: Batch structure (`batches`, `batAt`, `batOf`, `totLen`) -/

section batches_sec

lemma mem_parSet_iff {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)} :
    θ ∈ parSet c0 K R ↔
      (∀ h : Fin K, θ.1 h ∈ lenSet c0 R) ∧
      (∀ (h : Fin K) (b : Fin (nbMax c0)), θ.2 h b ∈ depSet R) := by
  simp [parSet, Fintype.mem_piFinset]

lemma len_pos_of_mem_lenSet {c0 : ℝ} (hc0 : 0 < c0) {R ℓ : ℕ} (hR : 1 ≤ R)
    (hℓ : ℓ ∈ lenSet c0 R) : 1 ≤ ℓ := by
  simp only [lenSet, mem_filter, mem_Icc] at hℓ
  have h1 : (0 : ℝ) < 5 * (R : ℝ) / c0 := by positivity
  have h2 : 1 ≤ ⌈5 * (R : ℝ) / c0⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h1).ne'
  omega

lemma nbIn_pos {R ℓ : ℕ} (hR : 1 ≤ R) (hℓ : 1 ≤ ℓ) : 1 ≤ nbIn R ℓ := by
  unfold nbIn
  exact Nat.div_pos (by omega) (by omega)

lemma depAt_bounds {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (h : Fin K) (b : ℕ) : 2 * R ≤ depAt θ R h b ∧ depAt θ R h b ≤ 3 * R := by
  unfold depAt
  split_ifs with hb
  · have := (mem_parSet_iff.1 hθ).2 h ⟨b, hb⟩
    simpa [depSet, mem_Icc] using this
  · omega

lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  simp [blkStart]

lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ ((h : ℕ) + 1) = blkStart θ (h : ℕ) + θ.1 h := by
  unfold blkStart
  have hsplit : ∀ h' : Fin K,
      (if (h' : ℕ) < (h : ℕ) + 1 then θ.1 h' else 0) =
      (if (h' : ℕ) < (h : ℕ) then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases hlt : (h' : ℕ) < (h : ℕ)
    · have hne : h' ≠ h := fun he => by subst he; exact lt_irrefl _ hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : h' = h
      · subst heq; simp
      · have hgt : ¬ (h' : ℕ) < (h : ℕ) + 1 := by
          intro h1; exact heq (Fin.ext (by omega))
        simp [hlt, heq, hgt]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- A list of batches `L` cleanly partitions `[s₀, s₁)` into nonempty batches of length `≤ R`. -/
def BatChain (R s₀ s₁ : ℕ) (L : List Bat) : Prop :=
  (L = [] → s₀ = s₁) ∧
  (∀ B ∈ L, 1 ≤ B.len ∧ B.len ≤ R ∧ 2 * R ≤ B.dep ∧ B.dep ≤ 3 * R) ∧
  (∀ hne : 0 < L.length, (L.getD 0 ⟨0, 0, 0, 0, true⟩).start = s₀) ∧
  (∀ k, k + 1 < L.length →
    (L.getD (k + 1) ⟨0, 0, 0, 0, true⟩).start =
      (L.getD k ⟨0, 0, 0, 0, true⟩).start + (L.getD k ⟨0, 0, 0, 0, true⟩).len) ∧
  (∀ hne : 0 < L.length,
    (L.getD (L.length - 1) ⟨0, 0, 0, 0, true⟩).start +
      (L.getD (L.length - 1) ⟨0, 0, 0, 0, true⟩).len = s₁)

lemma batChain_append {R s₀ s₁ s₂ : ℕ} {L₁ L₂ : List Bat}
    (h₁ : BatChain R s₀ s₁ L₁) (h₂ : BatChain R s₁ s₂ L₂) :
    BatChain R s₀ s₂ (L₁ ++ L₂) := by
  set d0 : Bat := ⟨0, 0, 0, 0, true⟩
  obtain ⟨he1, hb1, hs1, hc1, hlast1⟩ := h₁
  obtain ⟨he2, hb2, hs2, hc2, hlast2⟩ := h₂
  refine ⟨fun he => by
      have ⟨h1, h2⟩ := List.append_eq_nil_iff.1 he
      exact (he1 h1).trans (he2 h2),
    fun B hB => (List.mem_append.1 hB).elim (hb1 B) (hb2 B), ?_, ?_, ?_⟩
  · intro hne
    by_cases h1 : L₁ = []
    · subst h1; rw [he1 rfl]; simpa using hs2 (by simpa using hne)
    · have h1p : 0 < L₁.length := List.length_pos_iff.2 h1
      have : (L₁ ++ L₂).getD 0 d0 = L₁.getD 0 d0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1p]
      rw [this]; exact hs1 h1p
  · intro k hk
    rw [List.length_append] at hk
    by_cases h1 : k + 1 < L₁.length
    · have hk1 : k < L₁.length := by omega
      have e1 : (L₁ ++ L₂).getD (k + 1) d0 = L₁.getD (k + 1) d0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
      have e2 : (L₁ ++ L₂).getD k d0 = L₁.getD k d0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk1]
      rw [e1, e2]; exact hc1 k h1
    · by_cases h2 : k + 1 = L₁.length
      · have h1p : 0 < L₁.length := by omega
        have h2p : 0 < L₂.length := by omega
        have e1 : (L₁ ++ L₂).getD (k + 1) d0 = L₂.getD 0 d0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h2,
            List.getElem?_append_right le_rfl, Nat.sub_self]
        have e2 : (L₁ ++ L₂).getD k d0 = L₁.getD (L₁.length - 1) d0 := by
          have hk' : k = L₁.length - 1 := by omega
          rw [hk']
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : L₁.length - 1 < L₁.length)]
        rw [e1, e2, hs2 h2p, hlast1 h1p]
      · have hk1 : L₁.length ≤ k := by omega
        have hsub : k + 1 - L₁.length = (k - L₁.length) + 1 := by omega
        have e1 : (L₁ ++ L₂).getD (k + 1) d0 = L₂.getD ((k - L₁.length) + 1) d0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : L₁.length ≤ k + 1),
            hsub]
        have e2 : (L₁ ++ L₂).getD k d0 = L₂.getD (k - L₁.length) d0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hk1]
        rw [e1, e2]
        exact hc2 (k - L₁.length) (by omega)
  · intro hne
    rw [List.length_append] at hne ⊢
    by_cases h2 : L₂ = []
    · subst h2; rw [← he2 rfl]; simp only [List.length_nil, add_zero, List.append_nil] at hne ⊢
      exact hlast1 hne
    · have h2p : 0 < L₂.length := List.length_pos_iff.2 h2
      have hge : L₁.length ≤ L₁.length + L₂.length - 1 := by omega
      have hsub : L₁.length + L₂.length - 1 - L₁.length = L₂.length - 1 := by omega
      have e : (L₁ ++ L₂).getD (L₁.length + L₂.length - 1) d0 = L₂.getD (L₂.length - 1) d0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub]
      rw [e]; exact hlast2 h2p

lemma blkBats_chain {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    BatChain R (blkStart θ h) (blkStart θ ((h : ℕ) + 1))
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩)) := by
  set ℓ := θ.1 h
  have hℓ : 1 ≤ ℓ := len_pos_of_mem_lenSet hc0 hR ((mem_parSet_iff.1 hθ).1 h)
  have hnb : 1 ≤ nbIn R ℓ := nbIn_pos hR hℓ
  have hlt : ∀ b < nbIn R ℓ, b * R < ℓ := by
    intro b hb
    unfold nbIn at hb
    by_contra hge
    have h1 : ℓ ≤ b * R := by omega
    have h2 : (ℓ + R - 1) / R ≤ b := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have : R * b = b * R := mul_comm R b
      omega
    omega
  have hlast_le : ℓ ≤ nbIn R ℓ * R := by
    unfold nbIn
    have h1 := Nat.div_add_mod (ℓ + R - 1) R
    have h2 := Nat.mod_lt (ℓ + R - 1) (show 0 < R by omega)
    have h3 : (ℓ + R - 1) / R * R = R * ((ℓ + R - 1) / R) := mul_comm _ _
    omega
  set f : ℕ → Bat := fun b =>
    ⟨h, blkStart θ h + b * R, min R (ℓ - b * R), depAt θ R h b, decide (b + 1 = nbIn R ℓ)⟩
  set L := (List.range (nbIn R ℓ)).map f
  have hlenL : L.length = nbIn R ℓ := by simp [L]
  have hget : ∀ k < nbIn R ℓ, L.getD k ⟨0, 0, 0, 0, true⟩ = f k := by
    intro k hk
    simp [L, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  refine ⟨fun he => by
      have := congrArg List.length he; rw [hlenL] at this; simp at this; omega,
    fun B hB => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
      have hb' : b < nbIn R ℓ := List.mem_range.1 hb
      have hblt := hlt b hb'
      have hdB := depAt_bounds hθ h b
      exact ⟨by simp [f]; omega, by simp [f], hdB.1, hdB.2⟩,
    fun _ => by rw [hget 0 (by omega)]; simp [f],
    fun k hk => by
      rw [hlenL] at hk
      rw [hget (k + 1) hk, hget k (by omega)]
      have h1 : (k + 1) * R < ℓ := hlt (k + 1) hk
      have h2 : (k + 1) * R = k * R + R := by ring
      have hmin : min R (ℓ - k * R) = R := min_eq_left (by omega)
      simp only [f, hmin]
      ring,
    fun _ => by
      rw [hlenL, hget (nbIn R ℓ - 1) (by omega)]
      have h1 : (nbIn R ℓ - 1) * R < ℓ := hlt (nbIn R ℓ - 1) (by omega)
      have h2 : ℓ - (nbIn R ℓ - 1) * R ≤ R := by
        have : (nbIn R ℓ - 1) * R + R = nbIn R ℓ * R := by
          cases hn : nbIn R ℓ with
          | zero => omega
          | succ m => simp [Nat.add_mul]
        omega
      have hmin : min R (ℓ - (nbIn R ℓ - 1) * R) = ℓ - (nbIn R ℓ - 1) * R := min_eq_right h2
      simp only [f, hmin]
      rw [blkStart_succ θ h]
      omega⟩

lemma batches_chain {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    BatChain R 0 (totLen θ) (batches R θ) := by
  -- Prove by induction on prefix `m ≤ K` of `List.finRange K`
  set g : Fin K → List Bat := fun h => (List.range (nbIn R (θ.1 h))).map (fun b =>
    ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
      decide (b + 1 = nbIn R (θ.1 h))⟩)
  have hprefix : ∀ m (hm : m ≤ K),
      BatChain R 0 (blkStart θ m) (((List.finRange K).take m).flatMap g) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [blkStart_zero, BatChain]
    | succ m ih =>
      intro hm
      have htake : (List.finRange K).take (m + 1) =
          (List.finRange K).take m ++ [⟨m, hm⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hm, Nat.min_eq_left (Nat.le_of_succ_le hm)]
        · intro i h1 h2
          simp only [List.length_take, List.length_finRange, Nat.min_eq_left hm] at h1
          by_cases him : i < m
          · rw [List.getElem_append_left (by simp [Nat.min_eq_left (Nat.le_of_succ_le hm)]; omega)]
            simp
          · have hi : i = m := by omega
            subst hi
            rw [List.getElem_append_right (by simp [Nat.min_eq_left (Nat.le_of_succ_le hm)])]
            simp [Nat.min_eq_left (Nat.le_of_succ_le hm)]
      rw [htake, List.flatMap_append, List.flatMap_singleton]
      exact batChain_append (ih (Nat.le_of_succ_le hm)) (blkBats_chain hc0 hR hθ ⟨m, hm⟩)
  have hfull := hprefix K le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull

lemma batAt_eq_getD {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) (d0 : Bat) :
    batAt R θ k = (batches R θ).getD k d0 := by
  unfold nBat at hk
  unfold batAt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

lemma batAt_bounds {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hch := batches_chain hc0 hR hθ
  have hmem : batAt R θ k ∈ batches R θ := by
    unfold nBat at hk
    unfold batAt
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  exact hch.2.1 _ hmem

lemma batAt_start_zero {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (hne : 0 < nBat R θ) :
    (batAt R θ 0).start = 0 := by
  have hch := batches_chain hc0 hR hθ
  rw [batAt_eq_getD R θ hne ⟨0, 0, 0, 0, true⟩]
  exact hch.2.2.1 hne

lemma batAt_start_succ {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k + 1 < nBat R θ) :
    (batAt R θ (k + 1)).start = (batAt R θ k).start + (batAt R θ k).len := by
  have hch := batches_chain hc0 hR hθ
  rw [batAt_eq_getD R θ hk ⟨0, 0, 0, 0, true⟩, batAt_eq_getD R θ (by omega) ⟨0, 0, 0, 0, true⟩]
  exact hch.2.2.2.1 k hk

lemma batAt_last_end {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (hne : 0 < nBat R θ) :
    (batAt R θ (nBat R θ - 1)).start + (batAt R θ (nBat R θ - 1)).len = totLen θ := by
  have hch := batches_chain hc0 hR hθ
  rw [batAt_eq_getD R θ (by omega : nBat R θ - 1 < nBat R θ) ⟨0, 0, 0, 0, true⟩]
  exact hch.2.2.2.2 hne

lemma batAt_start_strictMono {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k₁ k₂ : ℕ}
    (hk : k₁ < k₂) (hk2 : k₂ < nBat R θ) :
    (batAt R θ k₁).start < (batAt R θ k₂).start := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    have hsucc := batAt_start_succ hc0 hR hθ hk2
    have hlen := (batAt_bounds hc0 hR hθ (by omega : m < nBat R θ)).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · exact lt_trans (ih hlt (by omega)) (by omega)
    · omega

lemma batAt_end_le_start {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k₁ k₂ : ℕ}
    (hk : k₁ < k₂) (hk2 : k₂ < nBat R θ) :
    (batAt R θ k₁).start + (batAt R θ k₁).len ≤ (batAt R θ k₂).start := by
  rw [← batAt_start_succ hc0 hR hθ (by omega : k₁ + 1 < nBat R θ)]
  rcases Nat.lt_or_eq_of_le (show k₁ + 1 ≤ k₂ by omega) with hlt | rfl
  · exact (batAt_start_strictMono hc0 hR hθ hlt hk2).le
  · exact le_rfl

lemma batAt_end_le_totLen {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len ≤ totLen θ := by
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | heq
  · have h1 := batAt_end_le_start hc0 hR hθ hlt (by omega : nBat R θ - 1 < nBat R θ)
    have h2 := batAt_last_end hc0 hR hθ (by omega : 0 < nBat R θ)
    omega
  · rw [heq]; exact (batAt_last_end hc0 hR hθ (by omega)).le

lemma batOf_spec {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {s : ℕ} (hs : s < totLen θ) :
    batOf R θ s < nBat R θ ∧
      (batAt R θ (batOf R θ s)).start ≤ s ∧
      s < (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len := by
  have hch := batches_chain hc0 hR hθ
  have hne : 0 < nBat R θ := by
    by_contra h0
    have hnil : batches R θ = [] := List.length_eq_zero_iff.1 (by unfold nBat at h0; omega)
    have := hch.1 hnil; omega
  -- Find the unique `k` containing `s`
  have hex : ∃ k < nBat R θ, (batAt R θ k).start ≤ s ∧
      s < (batAt R θ k).start + (batAt R θ k).len := by
    -- Largest `k < nBat R θ` with `(batAt R θ k).start ≤ s`
    set S := (range (nBat R θ)).filter (fun k => (batAt R θ k).start ≤ s)
    have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hne,
      by rw [batAt_start_zero hc0 hR hθ hne]; exact Nat.zero_le s⟩
    set k := S.max' ⟨0, h0S⟩
    have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    obtain ⟨hklt, hkle⟩ := Finset.mem_filter.1 hkS
    rw [Finset.mem_range] at hklt
    refine ⟨k, hklt, hkle, ?_⟩
    by_cases hlast : k + 1 < nBat R θ
    · rw [← batAt_start_succ hc0 hR hθ hlast]
      by_contra hge
      have hmem : k + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlast, by omega⟩
      have := Finset.le_max' S (k + 1) hmem
      omega
    · have hk_eq : k = nBat R θ - 1 := by omega
      rw [hk_eq, batAt_last_end hc0 hR hθ hne]
      exact hs
  obtain ⟨k, hk, hle, hlt⟩ := hex
  -- Show `batOf R θ s = k` by splitting `batches R θ` at `k + 1`
  have hcount : ((batches R θ).filter (fun B => decide (B.start ≤ s))).length = k + 1 := by
    set p : Bat → Bool := fun B => decide (B.start ≤ s)
    have hk_len : k < (batches R θ).length := hk
    have hsplit : batches R θ = (batches R θ).take (k + 1) ++ (batches R θ).drop (k + 1) :=
      (List.take_append_drop (k + 1) (batches R θ)).symm
    have h1 : ((batches R θ).take (k + 1)).filter p = (batches R θ).take (k + 1) := by
      rw [List.filter_eq_self]
      intro B hB
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hB
      simp only [List.length_take] at hi
      have hilt : i < nBat R θ := by unfold nBat; omega
      have hbi : ((batches R θ).take (k + 1))[i] = batAt R θ i := by
        rw [List.getElem_take]
        unfold batAt; rw [List.getD_eq_getElem _ _ hilt]; rfl
      rw [hbi]
      simp only [p, decide_eq_true_eq]
      rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with hlt' | rfl
      · exact (batAt_start_strictMono hc0 hR hθ hlt' hk).le.trans hle
      · exact hle
    have h2 : ((batches R θ).drop (k + 1)).filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro B hB
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hB
      simp only [List.length_drop] at hi
      have hilt : k + 1 + i < nBat R θ := by unfold nBat; omega
      have hbi : ((batches R θ).drop (k + 1))[i] = batAt R θ (k + 1 + i) := by
        rw [List.getElem_drop]
        unfold batAt; rw [List.getD_eq_getElem _ _ hilt]; rfl
      rw [hbi]
      simp only [p, decide_eq_true_eq, not_le]
      have h3 := batAt_end_le_start hc0 hR hθ (by omega : k < k + 1 + i) hilt
      omega
    rw [hsplit, List.filter_append, h1, h2, List.append_nil, List.length_take]
    omega
  have hbo : batOf R θ s = k := by unfold batOf; rw [hcount]; omega
  rw [hbo]
  exact ⟨hk, hle, hlt⟩

lemma batOf_succ {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {s : ℕ} (hs : s + 1 < totLen θ) :
    (s + 1 < (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len ∧
      batOf R θ (s + 1) = batOf R θ s) ∨
    (s + 1 = (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len ∧
      batOf R θ (s + 1) = batOf R θ s + 1) := by
  obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
  obtain ⟨hk', hle', hlt'⟩ := batOf_spec hc0 hR hθ hs
  set k := batOf R θ s
  set k' := batOf R θ (s + 1)
  have hk_le : k ≤ k' := by
    by_contra hgt
    have h1 := batAt_end_le_start hc0 hR hθ (by omega : k' < k) hk
    omega
  by_cases hsame : s + 1 < (batAt R θ k).start + (batAt R θ k).len
  · left
    refine ⟨hsame, ?_⟩
    by_contra hne
    have h1 := batAt_end_le_start hc0 hR hθ (by omega : k < k') hk'
    omega
  · right
    have heq : s + 1 = (batAt R θ k).start + (batAt R θ k).len := by omega
    refine ⟨heq, ?_⟩
    have hlt_k : k < k' := by
      by_contra hge
      have : k = k' := by omega
      rw [← this] at hlt'; omega
    by_contra hne
    have h1 := batAt_end_le_start hc0 hR hθ (by omega : k + 1 < k') hk'
    have h2 := batAt_start_succ hc0 hR hθ (by omega : k + 1 < nBat R θ)
    have h3 := (batAt_bounds hc0 hR hθ (by omega : k + 1 < nBat R θ)).1
    omega

end batches_sec

/-! ## Section 4: Route and forward-tree geometry -/

section geom_sec

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma mem_fwdPaths_iff {p v : V} {j : ℕ} {q : List V} :
    q ∈ SCLarge.fwdPaths G p v j ↔
      q.head? = some p ∧ q.Nodup ∧ q.IsChain G.Adj ∧ q.length = j + 2 ∧ q[1]? = some v := by
  simp only [SCLarge.fwdPaths, mem_filter, Walks.mem_pfrom]
  tauto

lemma fwdPaths_getElem_zero {p v : V} {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    q[0]'(by have := (mem_fwdPaths_iff G).1 hq; omega) = p := by
  have h := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := by intro he; rw [he] at h; simp at h
  have := h.1
  rw [List.head?_eq_getElem?] at this
  rw [List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this

lemma fwdPaths_getElem_one {p v : V} {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    q[1]'(by have := (mem_fwdPaths_iff G).1 hq; omega) = v := by
  have h := (mem_fwdPaths_iff G).1 hq
  have := h.2.2.2.2
  rw [List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this

lemma fwdPaths_getLastD_eq {p v : V} {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    q.getLastD p = q[j + 1]'(by have := (mem_fwdPaths_iff G).1 hq; omega) := by
  have h := (mem_fwdPaths_iff G).1 hq
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by omega : q.length - 1 < q.length)]
  simp only [Option.getD_some]
  congr 1; omega

lemma fwdPaths_dropLast_getLastD_eq {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) :
    q.dropLast.getLastD p = q[j]'(by have := (mem_fwdPaths_iff G).1 hq; omega) := by
  have h := (mem_fwdPaths_iff G).1 hq
  have hdl_len : q.dropLast.length = j + 1 := by simp [h.2.2.2.1]
  have hdl_ne : q.dropLast ≠ [] := by intro he; rw [he] at hdl_len; simp at hdl_len
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hdl_len]
  simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega : j < q.dropLast.length),
    Option.getD_some, List.getElem_dropLast]

lemma fwdPaths_adj_par {p v : V} {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    G.Adj (q.dropLast.getLastD p) (q.getLastD p) := by
  have h := (mem_fwdPaths_iff G).1 hq
  rw [fwdPaths_dropLast_getLastD_eq G hq, fwdPaths_getLastD_eq G hq]
  exact List.isChain_iff_getElem.1 h.2.2.1 j (by omega)

lemma fwdPaths_getLastD_ne_start {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) : q.getLastD p ≠ p := by
  have h := (mem_fwdPaths_iff G).1 hq
  have h0 := fwdPaths_getElem_zero G hq
  rw [fwdPaths_getLastD_eq G hq]
  intro heq
  have heq' : q[j + 1]'(by omega) = q[0]'(by omega) := heq.trans h0.symm
  have := (List.nodup_iff_injective_getElem.1 h.2.1)
    (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) heq'
  simp at this

lemma fwdPaths_zero_iff {p v : V} (hpv : G.Adj p v) {q : List V} :
    q ∈ SCLarge.fwdPaths G p v 0 ↔ q = [p, v] := by
  rw [mem_fwdPaths_iff]
  constructor
  · rintro ⟨hh, -, -, hlen, h1⟩
    rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      rw [hh, h1]
    · simp at hlen
  · rintro rfl
    refine ⟨rfl, ?_, ?_, rfl, rfl⟩
    · simp [hpv.ne]
    · simp [hpv]

lemma fwdPaths_dropLast {p v : V} {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v (j + 1)) :
    q.dropLast ∈ SCLarge.fwdPaths G p v j := by
  have h := (mem_fwdPaths_iff G).1 hq
  rw [mem_fwdPaths_iff]
  have hdl_len : q.dropLast.length = j + 2 := by simp [h.2.2.2.1]
  have hne : q ≠ [] := by intro he; rw [he] at h; simp at h
  have hdl_ne : q.dropLast ≠ [] := by intro he; rw [he] at hdl_len; simp at hdl_len
  have hsp := split_dropLast_getLastD hne p
  refine ⟨?_, ?_, ?_, hdl_len, ?_⟩
  · have := h.1; rw [← hsp, List.head?_append_of_ne_nil _ hdl_ne] at this; exact this
  · rw [← hsp] at h; exact (List.nodup_append.1 h.2.1).1
  · rw [← hsp] at h; exact (List.isChain_append.1 h.2.2.1).1
  · have := h.2.2.2.2
    rw [← hsp, List.getElem?_append_left (by omega : 1 < q.dropLast.length)] at this
    exact this

lemma mem_fwdSet_iff {p v : V} {D : ℕ} {y : V} :
    y ∈ fwdSet G p v D ↔ ∃ j < D, ∃ q ∈ SCLarge.fwdPaths G p v j, q.getLastD p = y := by
  simp [fwdSet, mem_biUnion, mem_range, mem_image]

lemma start_notMem_fwdSet {p v : V} {D : ℕ} : p ∉ fwdSet G p v D := by
  rw [mem_fwdSet_iff]
  rintro ⟨j, -, q, hq, heq⟩
  exact fwdPaths_getLastD_ne_start G hq heq

lemma root_mem_fwdSet {p v : V} (hpv : G.Adj p v) {D : ℕ} (hD : 1 ≤ D) :
    v ∈ fwdSet G p v D := by
  rw [mem_fwdSet_iff]
  exact ⟨0, by omega, [p, v], (fwdPaths_zero_iff G hpv).2 rfl, rfl⟩

lemma fwdSet_one {p v : V} (hpv : G.Adj p v) : fwdSet G p v 1 = {v} := by
  ext y
  rw [mem_fwdSet_iff, mem_singleton]
  constructor
  · rintro ⟨j, hj, q, hq, rfl⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [(fwdPaths_zero_iff G hpv).1 hq]; rfl
  · intro hy; rw [hy]
    exact ⟨0, by omega, [p, v], (fwdPaths_zero_iff G hpv).2 rfl, rfl⟩

/-- No back-edges or cross-edges inside a `chkFwd` forward tree. -/
lemma chkFwd_adj_or_par {d : ℕ} {O Inc : Finset V} {p v : V} {D : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) {j : ℕ} (hj : j < D)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) {w : V}
    (hadj : G.Adj (q.getLastD p) w) :
    w = q.dropLast.getLastD p ∨ q ++ [w] ∈ SCLarge.fwdPaths G p v (j + 1) := by
  by_cases hpar : w = q.dropLast.getLastD p
  · exact Or.inl hpar
  · right
    have h := (mem_fwdPaths_iff G).1 hq
    have hne : q ≠ [] := by intro he; rw [he] at h; simp at h
    -- Show `w ∉ q`
    have hwq : w ∉ q := by
      intro hmem
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hmem
      have hm_ne_last : m ≠ j + 1 := by
        intro heq; subst heq
        rw [fwdPaths_getLastD_eq G hq] at hadj
        exact G.irrefl hadj
      have hm_ne_par : m ≠ j := by
        intro heq; subst heq
        rw [fwdPaths_dropLast_getLastD_eq G hq] at hpar
        exact hpar rfl
      have hmlt : m < j := by omega
      have hj1 : 1 ≤ j := by omega
      by_cases hm0 : m = 0
      · subst hm0
        rw [fwdPaths_getElem_zero G hq] at hadj
        exact (hfwd.2.2 j hj1 hj.le q hq).2.2 p hpInc hadj
      · -- `1 ≤ m < j`: shortcut `q.take (m + 1) ++ [q.getLastD p]` contradicts injectivity
        set q' := q.take (m + 1) ++ [q.getLastD p]
        have hlen_t : (q.take (m + 1)).length = m + 1 := by simp; omega
        have ht_ne : q.take (m + 1) ≠ [] := by intro he; rw [he] at hlen_t; simp at hlen_t
        have hq'mem : q' ∈ SCLarge.fwdPaths G p v m := by
          rw [mem_fwdPaths_iff]
          refine ⟨?_, ?_, ?_, by simp [q', hlen_t], ?_⟩
          · rw [List.head?_append_of_ne_nil _ ht_ne, List.head?_take]
            simp [h.1]
          · rw [List.nodup_append]
            refine ⟨h.2.1.sublist (List.take_sublist _ _), List.nodup_singleton _, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb; subst hb
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
            rw [List.getElem_take]
            rw [fwdPaths_getLastD_eq G hq]
            intro heq
            have hinj := (List.nodup_iff_injective_getElem.1 h.2.1)
              (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) heq
            simp only [Fin.mk.injEq] at hinj
            omega
          · rw [List.isChain_append]
            refine ⟨h.2.2.1.take _, List.isChain_singleton _, ?_⟩
            intro a ha b hb
            rw [Option.mem_def] at ha hb
            simp only [List.head?_singleton, Option.some.injEq] at hb; subst hb
            have hat : a = q[m] := by
              rw [List.getLast?_eq_getElem?, hlen_t] at ha
              simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega : m < (q.take (m + 1)).length),
                Option.some.injEq, List.getElem_take] at ha
              exact ha.symm
            rw [hat]; exact hadj.symm
          · rw [List.getElem?_append_left (by omega : 1 < (q.take (m + 1)).length),
              List.getElem?_take_of_lt (by omega : 1 < m + 1)]
            exact h.2.2.2.2
        have hlast' : q'.getLastD p = q.getLastD p := by simp [q']
        have heq := hfwd.2.1 m (by omega) j hj.le q' hq'mem q hq hlast'
        have := congrArg List.length heq
        simp [q', hlen_t, h.2.2.2.1] at this
        omega
    rw [mem_fwdPaths_iff]
    refine ⟨by rw [List.head?_append_of_ne_nil _ hne]; exact h.1,
      List.nodup_append.2 ⟨h.2.1, List.nodup_singleton _,
        fun a ha b hb => by simp only [List.mem_singleton] at hb; subst hb; exact fun he => hwq (he ▸ ha)⟩,
      List.isChain_append.2 ⟨h.2.2.1, List.isChain_singleton _,
        fun a ha b hb => by
          rw [Option.mem_def] at ha hb
          simp only [List.head?_singleton, Option.some.injEq] at hb; subst hb
          have ha' : a = q.getLastD p := ((Walks.getLastD_eq_iff hne).2 ha).symm
          rw [ha']; exact hadj⟩,
      by simp [h.2.2.2.1],
      by rw [List.getElem?_append_left (by omega : 1 < q.length)]; exact h.2.2.2.2⟩

lemma chkFwd_mem_kidsF_iff {d : ℕ} {O Inc : Finset V} {p v : V} {D : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) {j : ℕ} (hj : j < D)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) (w : V) :
    w ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p) ↔
      q ++ [w] ∈ SCLarge.fwdPaths G p v (j + 1) := by
  constructor
  · intro hw
    simp only [kidsF, mem_erase, SimpleGraph.mem_neighborFinset] at hw
    rcases chkFwd_adj_or_par G hfwd hpInc hj hq hw.2 with heq | hmem
    · exact absurd heq hw.1
    · exact hmem
  · intro hqw
    have h := (mem_fwdPaths_iff G).1 hqw
    have hq' := (mem_fwdPaths_iff G).1 hq
    have hne : q ≠ [] := by intro he; rw [he] at hq'; simp at hq'
    simp only [kidsF, mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · intro heq
      have hpar_mem : q.dropLast.getLastD p ∈ q := by
        rw [fwdPaths_dropLast_getLastD_eq G hq]; exact List.getElem_mem _
      exact (List.nodup_append.1 h.2.1).2.2 _ hpar_mem w (by simp) heq.symm
    · exact (List.isChain_append.1 h.2.2.1).2.2 _ ((Walks.getLastD_eq_iff hne).1 rfl) _ (by simp)

lemma chkFwd_card_kidsF {d : ℕ} {O Inc : Finset V} {p v : V} {D : ℕ}
    (hfwd : chkFwd G d O Inc p v D) {j : ℕ} (hj : j < D)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    (kidsF G (q.dropLast.getLastD p) (q.getLastD p)).card = d := by
  unfold kidsF
  have hmem : q.dropLast.getLastD p ∈ G.neighborFinset (q.getLastD p) :=
    (G.mem_neighborFinset _ _).2 (fwdPaths_adj_par G hq).symm
  rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree,
    hfwd.1 j hj q hq]
  omega

/-- Adjacent vertices in a `chkFwd` tree are parent and child. -/
lemma chkFwd_path_adj_iff {d : ℕ} {O Inc : Finset V} {p v : V} {D : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < D) (hj₂ : j₂ ≤ D)
    {q₁ q₂ : List V} (hq₁ : q₁ ∈ SCLarge.fwdPaths G p v j₁) (hq₂ : q₂ ∈ SCLarge.fwdPaths G p v j₂)
    (hadj : G.Adj (q₁.getLastD p) (q₂.getLastD p)) :
    (1 ≤ j₁ ∧ q₂ = q₁.dropLast) ∨ q₂ = q₁ ++ [q₂.getLastD p] := by
  rcases chkFwd_adj_or_par G hfwd hpInc hj₁ hq₁ hadj with hpar | hchild
  · left
    by_cases hj0 : j₁ = 0
    · subst hj0
      have hdl : q₁.dropLast.getLastD p = p := by
        rw [fwdPaths_dropLast_getLastD_eq G hq₁, fwdPaths_getElem_zero G hq₁]
      rw [hdl] at hpar
      exact absurd hpar (fwdPaths_getLastD_ne_start G hq₂)
    · have hj1 : 1 ≤ j₁ := by omega
      have hq1' : q₁.dropLast ∈ SCLarge.fwdPaths G p v (j₁ - 1) := by
        have : j₁ = (j₁ - 1) + 1 := by omega
        rw [this] at hq₁; exact fwdPaths_dropLast G hq₁
      exact ⟨hj1, hfwd.2.1 j₂ hj₂ (j₁ - 1) (by omega) q₂ hq₂ q₁.dropLast hq1' hpar⟩
  · right
    exact hfwd.2.1 j₂ hj₂ (j₁ + 1) (by omega) q₂ hq₂ (q₁ ++ [q₂.getLastD p]) hchild (by simp)

/-- Subtree paths inject into global `fwdPaths` of the batch. -/
lemma chkFwd_subtree_fwd {d : ℕ} {O Inc : Finset V} {p v : V} {D : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc)
    {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    ∀ m, j + m ≤ D → ∀ r ∈ SCLarge.fwdPaths G (q.dropLast.getLastD p) (q.getLastD p) m,
      q ++ r.drop 2 ∈ SCLarge.fwdPaths G p v (j + m) ∧
        (q ++ r.drop 2).getLastD p = r.getLastD (q.dropLast.getLastD p) := by
  intro m
  induction m with
  | zero =>
    intro hm r hr
    have hadj := fwdPaths_adj_par G hq
    rw [(fwdPaths_zero_iff G hadj).1 hr]
    exact ⟨by simpa using hq, by simp⟩
  | succ m ih =>
    intro hm r hr
    have hrm := (mem_fwdPaths_iff G).1 hr
    have hr_ne : r ≠ [] := by intro he; rw [he] at hrm; simp at hrm
    have hdl_mem := fwdPaths_dropLast G hr
    obtain ⟨hqm, hlastm⟩ := ih (by omega) r.dropLast hdl_mem
    have hsp := split_dropLast_getLastD hr_ne (q.dropLast.getLastD p)
    have hdrop : r.drop 2 = r.dropLast.drop 2 ++ [r.getLastD (q.dropLast.getLastD p)] := by
      have hdl_len : 2 ≤ r.dropLast.length := by simp [hrm.2.2.2.1]
      conv_lhs => rw [← hsp]
      rw [List.drop_append_of_le_length hdl_len]
    set q' := q ++ r.dropLast.drop 2
    set w := r.getLastD (q.dropLast.getLastD p)
    have hadj_rw : G.Adj (q'.getLastD p) w := by
      rw [hlastm]; exact fwdPaths_adj_par G hr
    have hpar_eq : q'.dropLast.getLastD p = r.dropLast.dropLast.getLastD (q.dropLast.getLastD p) := by
      have hqm_len := ((mem_fwdPaths_iff G).1 hqm).2.2.2.1
      have hq_len := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
      have hdl_len := ((mem_fwdPaths_iff G).1 hdl_mem).2.2.2.1
      cases m with
      | zero =>
        have hdl_eq := (fwdPaths_zero_iff G (fwdPaths_adj_par G hq)).1 hdl_mem
        simp [q', hdl_eq]
      | succ m' =>
        have hql2 : (q ++ r.dropLast.drop 2).length = j + (m' + 1) + 2 := hqm_len
        rw [fwdPaths_dropLast_getLastD_eq G hqm, fwdPaths_dropLast_getLastD_eq G hdl_mem]
        cases m' with
        | zero =>
          rw [fwdPaths_getElem_one G hdl_mem]
          change (q ++ r.dropLast.drop 2)[j + 1]'(by omega) = q.getLastD p
          rw [List.getElem_append_left (by omega : j + 1 < q.length), fwdPaths_getLastD_eq G hq]
        | succ m'' =>
          have hidx : q.length ≤ j + (m'' + 1 + 1) := by omega
          change (q ++ r.dropLast.drop 2)[j + (m'' + 1 + 1)]'(by omega) =
            r.dropLast[m'' + 1 + 1]'(by omega)
          rw [List.getElem_append_right hidx, List.getElem_drop]
          congr 1; omega
    have hne_par : w ≠ q'.dropLast.getLastD p := by
      rw [hpar_eq]
      intro heq
      have h1 : r.dropLast.dropLast.getLastD (q.dropLast.getLastD p) ∈ r.dropLast := by
        have hdl_len := ((mem_fwdPaths_iff G).1 hdl_mem).2.2.2.1
        have hdl_ne : r.dropLast ≠ [] := by intro he; rw [he] at hdl_len; simp at hdl_len
        have hdl2_ne : r.dropLast.dropLast ≠ [] := by
          intro he; have := congrArg List.length he; simp [hdl_len] at this
        rw [← split_dropLast_getLastD hdl_ne (q.dropLast.getLastD p)]
        apply List.mem_append_left
        rw [← split_dropLast_getLastD hdl2_ne (q.dropLast.getLastD p)]
        simp
      rw [← hsp] at hrm
      exact (List.nodup_append.1 hrm.2.1).2.2 _ h1 w (by simp) heq.symm
    rcases chkFwd_adj_or_par G hfwd hpInc (by omega) hqm hadj_rw with heq | hmem
    · exact absurd heq hne_par
    · rw [hdrop, ← List.append_assoc]
      exact ⟨by simpa [q', Nat.add_assoc] using hmem, by simp [w]⟩

/-- Global `fwdPaths` extending `q` project onto subtree `fwdPaths`. -/
lemma chkFwd_subtree_back {p v : V} {j m : ℕ} {q q' : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hq' : q' ∈ SCLarge.fwdPaths G p v (j + m))
    (hpre : q <+: q') :
    q'.drop j ∈ SCLarge.fwdPaths G (q.dropLast.getLastD p) (q.getLastD p) m ∧
      (q'.drop j).getLastD (q.dropLast.getLastD p) = q'.getLastD p := by
  have h1 := (mem_fwdPaths_iff G).1 hq
  have h2 := (mem_fwdPaths_iff G).1 hq'
  obtain ⟨t, rfl⟩ := hpre
  have htlen : t.length = m := by simp [h1.2.2.2.1] at h2; omega
  have hdrop_eq : (q ++ t).drop j = q.dropLast.getLastD p :: q.getLastD p :: t := by
    apply List.ext_getElem
    · simp [h1.2.2.2.1, htlen]; omega
    · intro i hi1 hi2
      rw [List.getElem_drop]
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [List.getElem_append_left (by omega : j < q.length), fwdPaths_dropLast_getLastD_eq G hq]
      | succ i =>
        cases i with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [List.getElem_append_left (by omega : j + 1 < q.length), fwdPaths_getLastD_eq G hq]
        | succ i =>
          simp only [List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega : q.length ≤ j + (i + 1 + 1))]
          congr 1; omega
  constructor
  · rw [mem_fwdPaths_iff]
    refine ⟨by rw [hdrop_eq]; rfl, h2.2.1.sublist (List.drop_sublist _ _),
      h2.2.2.1.drop _, by rw [hdrop_eq]; simp [htlen], by rw [hdrop_eq]; rfl⟩
  · have hlen1 : ((q ++ t).drop j).length = m + 2 := by rw [hdrop_eq]; simp [htlen]
    have hlen2 : (q ++ t).length = j + m + 2 := h2.2.2.2.1
    simp_rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    rw [List.getElem?_eq_getElem (by omega : ((q ++ t).drop j).length - 1 < ((q ++ t).drop j).length),
      List.getElem?_eq_getElem (by omega : (q ++ t).length - 1 < (q ++ t).length)]
    simp only [Option.getD_some, List.getElem_drop]
    congr 1; omega

lemma chkFwd_mem_fwdSet_subtree_iff {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) (z : V) :
    z ∈ fwdSet G (q.dropLast.getLastD p) (q.getLastD p) (T - j) ↔
      ∃ m < T - j, ∃ q' ∈ SCLarge.fwdPaths G p v (j + m), q <+: q' ∧ q'.getLastD p = z := by
  rw [mem_fwdSet_iff]
  constructor
  · rintro ⟨m, hm, r, hr, rfl⟩
    obtain ⟨hq', hlast⟩ := chkFwd_subtree_fwd G hfwd hpInc hq m (by omega) r hr
    exact ⟨m, hm, q ++ r.drop 2, hq', List.prefix_append _ _, hlast⟩
  · rintro ⟨m, hm, q', hq', hpre, rfl⟩
    obtain ⟨hr, hlast⟩ := chkFwd_subtree_back G hq hq' hpre
    exact ⟨m, hm, q'.drop j, hr, hlast⟩

lemma chkFwd_mem_fwdSet_child_iff {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j + 1 < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j)
    {w : V} (hw : w ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p)) (z : V) :
    z ∈ fwdSet G (q.getLastD p) w (T - j - 1) ↔
      ∃ m < T - (j + 1), ∃ q' ∈ SCLarge.fwdPaths G p v (j + 1 + m),
        q ++ [w] <+: q' ∧ q'.getLastD p = z := by
  have hqw := (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hq w).1 hw
  have h1 : (q ++ [w]).dropLast.getLastD p = q.getLastD p := by simp
  have h2 : (q ++ [w]).getLastD p = w := by simp
  have hT' : T - j - 1 = T - (j + 1) := by omega
  have hsub := chkFwd_mem_fwdSet_subtree_iff G hfwd hpInc hTD hj hqw z
  simpa only [h1, h2, ← hT'] using hsub

lemma chkFwd_fwdSet_subtree_subset {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    fwdSet G (q.dropLast.getLastD p) (q.getLastD p) (T - j) ⊆ fwdSet G p v T := by
  intro z hz
  obtain ⟨m, hm, q', hq', -, rfl⟩ := (chkFwd_mem_fwdSet_subtree_iff G hfwd hpInc hTD hj hq z).1 hz
  exact (mem_fwdSet_iff G).2 ⟨j + m, by omega, q', hq', rfl⟩

lemma chkFwd_fwdSet_decomp {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    fwdSet G (q.dropLast.getLastD p) (q.getLastD p) (T - j) =
      insert (q.getLastD p) ((kidsF G (q.dropLast.getLastD p) (q.getLastD p)).biUnion
        (fun w => fwdSet G (q.getLastD p) w (T - j - 1))) := by
  have hqlen := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
  ext z
  rw [chkFwd_mem_fwdSet_subtree_iff G hfwd hpInc hTD hj hq z, mem_insert, mem_biUnion]
  constructor
  · rintro ⟨m, hm, q', hq', hpre, rfl⟩
    cases m with
    | zero =>
      left
      obtain ⟨t, rfl⟩ := hpre
      have hq'len := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
      have htlen0 : t.length = 0 := by rw [List.length_append, hqlen] at hq'len; omega
      have ht : t = [] := List.eq_nil_of_length_eq_zero htlen0
      simp [ht]
    | succ m' =>
      right
      obtain ⟨t, rfl⟩ := hpre
      have hq'len := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
      rcases t with _ | ⟨w, t'⟩
      · simp [hqlen] at hq'len
      · have hqw : q ++ [w] ∈ SCLarge.fwdPaths G p v (j + 1) := by
          have h1 := (mem_fwdPaths_iff G).1 hq'
          have hadj : G.Adj (q.getLastD p) w := by
            have hne : q ≠ [] := by intro he; rw [he] at hqlen; simp at hqlen
            exact (List.isChain_append.1 h1.2.2.1).2.2 _ ((Walks.getLastD_eq_iff hne).1 rfl) w rfl
          have hne_par : w ≠ q.dropLast.getLastD p := by
            intro heq
            have hpmem : q.dropLast.getLastD p ∈ q := by
              rw [fwdPaths_dropLast_getLastD_eq G hq]; exact List.getElem_mem _
            exact (List.nodup_append.1 h1.2.1).2.2 _ hpmem w (by simp) heq.symm
          rcases chkFwd_adj_or_par G hfwd hpInc (by omega) hq hadj with heq | hmem
          · exact absurd heq hne_par
          · exact hmem
        have hwk : w ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p) :=
          (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hq w).2 hqw
        refine ⟨w, hwk, ?_⟩
        rw [chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD (by omega) hq hwk]
        refine ⟨m', by omega, q ++ w :: t',
          by rw [show j + 1 + m' = j + (m' + 1) by omega]; exact hq',
          ⟨t', by simp⟩, rfl⟩
  · rintro (rfl | ⟨w, hwk, hzw⟩)
    · exact ⟨0, by omega, q, hq, List.prefix_refl _, rfl⟩
    · by_cases hj1 : j + 1 < T
      · rw [chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj1 hq hwk] at hzw
        obtain ⟨m', hm', q', hq', hpre', rfl⟩ := hzw
        exact ⟨m' + 1, by omega, q',
          by rw [show j + (m' + 1) = j + 1 + m' by omega]; exact hq',
          (List.prefix_append q [w]).trans hpre', rfl⟩
      · have hzero : T - j - 1 = 0 := by omega
        rw [hzero] at hzw; simp [fwdSet] at hzw

lemma chkFwd_kids_disjoint_and_noadj {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j + 1 < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p))
    (hw₂ : w₂ ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p)) (hne : w₁ ≠ w₂) :
    Disjoint (fwdSet G (q.getLastD p) w₁ (T - j - 1)) (fwdSet G (q.getLastD p) w₂ (T - j - 1)) ∧
      ∀ a ∈ fwdSet G (q.getLastD p) w₁ (T - j - 1),
        ∀ b ∈ fwdSet G (q.getLastD p) w₂ (T - j - 1), ¬ G.Adj a b := by
  have hqlen := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
  have hget_w : ∀ (w : V) (q' : List V), q ++ [w] <+: q' →
      ∀ hlt : j + 2 < q'.length, q'[j + 2]'hlt = w := by
    intro w q' hpre hlt
    obtain ⟨t, rfl⟩ := hpre
    rw [List.getElem_append_left (by simp [hqlen] : j + 2 < (q ++ [w]).length)]
    rw [List.getElem_append_right (by omega : q.length ≤ j + 2)]
    simp [hqlen]
  constructor
  · rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨m₁, hm₁, q₁, hq₁, hp₁, rfl⟩ :=
      (chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw₁ a).1 ha₁
    obtain ⟨m₂, hm₂, q₂, hq₂, hp₂, heq⟩ :=
      (chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw₂ _).1 ha₂
    have hqeq := hfwd.2.1 (j + 1 + m₁) (by omega) (j + 1 + m₂) (by omega) q₁ hq₁ q₂ hq₂ heq.symm
    subst hqeq
    have hlen1 := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1
    exact hne ((hget_w w₁ q₁ hp₁ (by omega)).symm.trans (hget_w w₂ q₁ hp₂ (by omega)))
  · intro a ha b hb hadj
    obtain ⟨m₁, hm₁, q₁, hq₁, hp₁, rfl⟩ :=
      (chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw₁ a).1 ha
    obtain ⟨m₂, hm₂, q₂, hq₂, hp₂, rfl⟩ :=
      (chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw₂ b).1 hb
    have hlen1 := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1
    have hlen2 := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1
    rcases chkFwd_path_adj_iff G hfwd hpInc (by omega) (by omega) hq₁ hq₂ hadj with ⟨-, rfl⟩ | hch
    · have h1 := hget_w w₁ q₁ hp₁ (by omega)
      have h2 := hget_w w₂ q₁.dropLast hp₂ (by omega)
      rw [List.getElem_dropLast] at h2
      exact hne (h1.symm.trans h2)
    · have h1 := hget_w w₁ q₁ hp₁ (by omega)
      have hp₂' : q ++ [w₂] <+: q₁ ++ [q₂.getLastD p] := by rwa [← hch]
      have h2 := hget_w w₂ (q₁ ++ [q₂.getLastD p]) hp₂' (by simp [hlen1]; omega)
      rw [List.getElem_append_left (by omega)] at h2
      exact hne (h1.symm.trans h2)

lemma chkFwd_child_adj_root_iff {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j + 1 < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j)
    {w : V} (hw : w ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p))
    {z : V} (hz : z ∈ fwdSet G (q.getLastD p) w (T - j - 1)) :
    G.Adj (q.getLastD p) z ↔ z = w := by
  have hqlen := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
  rw [chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw] at hz
  obtain ⟨m, hm, q', hq', hpre, rfl⟩ := hz
  constructor
  · intro hadj
    rcases chkFwd_path_adj_iff G hfwd hpInc (by omega) (by omega) hq hq' hadj with ⟨-, heq⟩ | heq
    · have hlen := congrArg List.length heq
      have hq'len := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
      simp [hqlen, hq'len] at hlen; omega
    · obtain ⟨t, ht⟩ := hpre
      have hlen := congrArg List.length (ht.trans heq)
      simp [hqlen] at hlen
      subst hlen; simp at ht; rw [← ht]; simp
  · intro heq
    rw [heq]; exact (G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hw)

/-- Every neighbor of a vertex inside a child subtree `S_w` is in `S_w`, or is the parent `y`
(only at `w`), or is at depth `T` (outside `Inc ∪ fwdSet G p v T`). -/
lemma chkFwd_subtree_nbr {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j + 1 < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j)
    {w : V} (hw : w ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p))
    {z : V} (hz : z ∈ fwdSet G (q.getLastD p) w (T - j - 1)) {u' : V} (hadj : G.Adj z u') :
    u' ∈ fwdSet G (q.getLastD p) w (T - j - 1) ∨
      u' = q.getLastD p ∨
      (u' ∉ Inc ∧ u' ∉ fwdSet G p v T) := by
  have hqw := (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hq w).1 hw
  rw [chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw] at hz ⊢
  obtain ⟨m, hm, q', hq', hpre, rfl⟩ := hz
  rcases chkFwd_adj_or_par G hfwd hpInc (by omega) hq' hadj with hpar | hchild
  · cases m with
    | zero =>
      right; left
      obtain ⟨t, rfl⟩ := hpre
      have hlen1 := ((mem_fwdPaths_iff G).1 hqw).2.2.2.1
      have hlen2 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by simp at hlen1 hlen2; omega)
      subst ht0; simpa using hpar
    | succ m' =>
      left
      refine ⟨m', by omega, q'.dropLast, fwdPaths_dropLast G hq', ?_, hpar.symm⟩
      obtain ⟨t, rfl⟩ := hpre
      have hlen1 := ((mem_fwdPaths_iff G).1 hqw).2.2.2.1
      have hlen2 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
      have htne : t ≠ [] := by intro he; subst he; rw [List.append_nil, hlen1] at hlen2; omega
      rw [List.dropLast_append_of_ne_nil htne]
      exact List.prefix_append _ _
  · by_cases hlt : j + 1 + m + 1 < T
    · left
      exact ⟨m + 1, by omega, q' ++ [u'], by simpa [Nat.add_assoc] using hchild,
        hpre.trans (List.prefix_append _ _), by simp⟩
    · right; right
      have hTeq : j + 1 + m + 1 = T := by omega
      have hqT : q' ++ [u'] ∈ SCLarge.fwdPaths G p v T := by rwa [← hTeq]
      refine ⟨?_, ?_⟩
      · have := (hfwd.2.2 T (by omega) hTD (q' ++ [u']) hqT).2.1
        simpa using this
      · rw [mem_fwdSet_iff]
        rintro ⟨j', hj', q'', hq'', heq⟩
        have hqeq := hfwd.2.1 T hTD j' (by omega) (q' ++ [u']) hqT q'' hq'' (by simpa using heq.symm)
        have hlen := congrArg List.length hqeq
        have hlen1 := ((mem_fwdPaths_iff G).1 hqT).2.2.2.1
        have hlen2 := ((mem_fwdPaths_iff G).1 hq'').2.2.2.1
        omega

lemma chkFwd_subtree_notMem_O {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j + 1 < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j)
    {w : V} (hw : w ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p))
    {z : V} (hz : z ∈ fwdSet G (q.getLastD p) w (T - j - 1)) : z ∉ O := by
  rw [chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw] at hz
  obtain ⟨m, hm, q', hq', -, rfl⟩ := hz
  exact (hfwd.2.2 (j + 1 + m) (by omega) (by omega) q' hq').1

lemma chkFwd_subtree_disjoint_inc {d : ℕ} {O Inc : Finset V} {p v : V} {D T : ℕ}
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc) (hTD : T ≤ D)
    {j : ℕ} (hj : j + 1 < T) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j)
    {w : V} (hw : w ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p)) :
    Disjoint (fwdSet G (q.getLastD p) w (T - j - 1)) Inc ∧
      ∀ z ∈ fwdSet G (q.getLastD p) w (T - j - 1), ∀ a ∈ Inc, ¬ G.Adj z a := by
  constructor
  · rw [Finset.disjoint_left]
    intro z hz
    rw [chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw] at hz
    obtain ⟨m, hm, q', hq', -, rfl⟩ := hz
    exact (hfwd.2.2 (j + 1 + m) (by omega) (by omega) q' hq').2.1
  · intro z hz a ha
    rw [chkFwd_mem_fwdSet_child_iff G hfwd hpInc hTD hj hq hw] at hz
    obtain ⟨m, hm, q', hq', -, rfl⟩ := hz
    exact (hfwd.2.2 (j + 1 + m) (by omega) (by omega) q' hq').2.2 a ha

/-! ### Route prefixes `rtPre` and batch trees `retInt`, `bInt` -/

lemma rtPre_props {a₀ x : V} {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = t₁ + 1 ∧ a₀ ∉ u := by
  simp only [rtPre, mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

lemma rtPre_vtx_eq {a₀ x : V} {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    {s : ℕ} (hs : s ≤ t₁) :
    vtx x u s = u[s]'(by have := (rtPre_props G hu).2.2.2.1; omega) := by
  have hlen := (rtPre_props G hu).2.2.2.1
  unfold vtx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

lemma rtPre_vtx_zero {a₀ x : V} {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁) :
    vtx x u 0 = x := by
  have hp := rtPre_props G hu
  rw [rtPre_vtx_eq G hu (Nat.zero_le _)]
  have := hp.1
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this

lemma rtPre_prd_succ {a₀ x : V} {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    {s : ℕ} (hs : s ≤ t₁) :
    prd a₀ u (s + 1) = vtx x u s := by
  have hlen := (rtPre_props G hu).2.2.2.1
  unfold prd vtx
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]

lemma rtPre_adj_prd_vtx {a₀ x : V} (hax : G.Adj a₀ x) {t₁ : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t₁) {s : ℕ} (hs : s ≤ t₁) :
    G.Adj (prd a₀ u s) (vtx x u s) := by
  cases s with
  | zero =>
    rw [rtPre_vtx_zero G hu]; simpa [prd] using hax
  | succ s =>
    rw [rtPre_prd_succ G hu (by omega), rtPre_vtx_eq G hu (by omega), rtPre_vtx_eq G hu hs]
    have hp := rtPre_props G hu
    exact List.isChain_iff_getElem.1 hp.2.2.1 s (by omega)

lemma rtPre_vtx_succ_mem_kidsF {a₀ x : V} {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    {s : ℕ} (hs : s < t₁) :
    vtx x u (s + 1) ∈ kidsF G (prd a₀ u s) (vtx x u s) := by
  have hp := rtPre_props G hu
  simp only [kidsF, mem_erase, SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · cases s with
    | zero =>
      simp only [prd, ↓reduceIte]
      rw [rtPre_vtx_eq G hu (by omega)]
      intro heq
      exact hp.2.2.2.2 (heq ▸ List.getElem_mem _)
    | succ s =>
      rw [rtPre_prd_succ G hu (by omega), rtPre_vtx_eq G hu (by omega), rtPre_vtx_eq G hu (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hp.2.1)
        (a₁ := ⟨s + 2, by omega⟩) (a₂ := ⟨s, by omega⟩) heq
      simp at this
  · rw [rtPre_vtx_eq G hu (by omega), rtPre_vtx_eq G hu (by omega)]
    exact List.isChain_iff_getElem.1 hp.2.2.1 s (by omega)

/-- The route segment from step `s₀` for `j` steps is a `fwdPath` from `prd s₀ → vtx s₀`. -/
lemma route_fwdPath {a₀ x : V} (hax : G.Adj a₀ x) {t₁ : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t₁) {s₀ j : ℕ} (hsj : s₀ + j ≤ t₁) :
    let q := prd a₀ u s₀ :: (u.drop s₀).take (j + 1)
    q ∈ SCLarge.fwdPaths G (prd a₀ u s₀) (vtx x u s₀) j ∧
      q.getLastD (prd a₀ u s₀) = vtx x u (s₀ + j) ∧
      q.dropLast.getLastD (prd a₀ u s₀) = prd a₀ u (s₀ + j) := by
  have hp := rtPre_props G hu
  set seg := (u.drop s₀).take (j + 1)
  have hseg_len : seg.length = j + 1 := by simp [seg, hp.2.2.2.1]; omega
  have hseg_get : ∀ i (hi : i < seg.length), seg[i]'hi = u[s₀ + i]'(by omega) := by
    intro i hi; simp [seg, List.getElem_take, List.getElem_drop]
  have hprd_notMem : prd a₀ u s₀ ∉ seg := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hmem
    rw [hseg_get i hi] at heq
    cases s₀ with
    | zero =>
      simp only [prd, ↓reduceIte] at heq
      exact hp.2.2.2.2 (heq ▸ List.getElem_mem _)
    | succ s₀' =>
      rw [rtPre_prd_succ G hu (by omega), rtPre_vtx_eq G hu (by omega)] at heq
      have := (List.nodup_iff_injective_getElem.1 hp.2.1)
        (a₁ := ⟨s₀' + 1 + i, by omega⟩) (a₂ := ⟨s₀', by omega⟩) heq
      simp at this; omega
  have hseg_head : seg.head? = some (vtx x u s₀) := by
    have h0 := hseg_get 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < seg.length),
      h0, rtPre_vtx_eq G hu (by omega)]
  have hq_mem : prd a₀ u s₀ :: seg ∈ SCLarge.fwdPaths G (prd a₀ u s₀) (vtx x u s₀) j := by
    rw [mem_fwdPaths_iff]
    refine ⟨rfl, List.nodup_cons.2 ⟨hprd_notMem,
      hp.2.1.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))⟩, ?_,
      by simp [hseg_len], by simpa [List.getElem?_cons_succ, ← List.head?_eq_getElem?] using hseg_head⟩
    have hch_seg : seg.IsChain G.Adj := (hp.2.2.1.drop s₀).take (j + 1)
    rcases seg_eq : seg with _ | ⟨y, tl⟩
    · rw [seg_eq] at hseg_len; simp at hseg_len
    · rw [seg_eq] at hseg_head hch_seg
      simp only [List.head?_cons, Option.some.injEq] at hseg_head
      rw [List.isChain_cons_cons]
      exact ⟨hseg_head ▸ rtPre_adj_prd_vtx G hax hu (by omega), hch_seg⟩
  refine ⟨hq_mem, ?_, ?_⟩
  · rw [fwdPaths_getLastD_eq G hq_mem]
    simp only [List.getElem_cons_succ, hseg_get j (by omega)]
    exact (rtPre_vtx_eq G hu hsj).symm
  · rw [fwdPaths_dropLast_getLastD_eq G hq_mem]
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.getElem_cons_succ, hseg_get j' (by omega)]
      rw [show s₀ + (j' + 1) = (s₀ + j') + 1 by omega, rtPre_prd_succ G hu (by omega),
        rtPre_vtx_eq G hu (by omega)]

lemma prd_mem_inc {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hax : G.Adj a₀ x) {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    {k : ℕ} (hk : k < nBat R θ) (hstart : (batAt R θ k).start ≤ t₁) :
    prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k) := by
  cases k with
  | zero =>
    rw [batAt_start_zero hc0 hR hθ (by omega)]; simp [prd]
  | succ k' =>
    apply Finset.mem_insert_of_mem
    unfold retInt
    rw [Finset.mem_biUnion]
    refine ⟨k', Finset.mem_range.2 (Nat.lt_succ_self k'), Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
    · have hb := batAt_bounds hc0 hR hθ (by omega : k' < nBat R θ)
      have hsucc := batAt_start_succ hc0 hR hθ hk
      have hlen1 : 1 ≤ (batAt R θ k').len := hb.1
      have hpr := route_fwdPath G hax hu (s₀ := (batAt R θ k').start)
        (j := (batAt R θ k').len - 1) (by omega)
      have hpar_eq : prd a₀ u (batAt R θ (k' + 1)).start =
          vtx x u ((batAt R θ k').start + ((batAt R θ k').len - 1)) := by
        rw [hsucc, show (batAt R θ k').start + (batAt R θ k').len =
          ((batAt R θ k').start + ((batAt R θ k').len - 1)) + 1 by omega,
          rtPre_prd_succ G hu (by omega)]
      rw [hpar_eq, ← hpr.2.1]
      exact (mem_fwdSet_iff G).2 ⟨(batAt R θ k').len - 1, by omega, _, hpr.1, rfl⟩
    · rw [← batAt_start_succ hc0 hR hθ hk]
      exact start_notMem_fwdSet G

lemma disjoint_retInt_fwdSet {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {k : ℕ} (hk : k < nBat R θ) (hstart : (batAt R θ k).start < t₁) :
    Disjoint (retInt G R θ a₀ x u k)
      (fwdSet G (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start) (batAt R θ k).dep) := by
  have hb := batAt_bounds hc0 hR hθ hk
  have hfwd := (hchk k hk hstart).2.2
  rw [Finset.disjoint_right]
  intro y hy
  obtain ⟨j, hj, q, hq, rfl⟩ := (mem_fwdSet_iff G).1 hy
  cases j with
  | zero =>
    have hadj := rtPre_adj_prd_vtx G hax hu hstart.le
    rw [(fwdPaths_zero_iff G hadj).1 hq]
    simp
    cases k with
    | zero => simp [retInt]
    | succ k' =>
      have hk' : k' < nBat R θ := by omega
      have hsucc := batAt_start_succ hc0 hR hθ hk
      have hb' := batAt_bounds hc0 hR hθ hk'
      have hstart' : (batAt R θ k').start < t₁ := by omega
      have hfwd' := (hchk k' hk' hstart').2.2
      unfold retInt
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.mem_union]
      push Not
      constructor
      · -- Not in batch `k'`'s retained part (since it's the root of the dropped subtree!)
        rw [Finset.mem_sdiff, not_and, not_not]
        intro _
        rw [← hsucc]
        exact root_mem_fwdSet G hadj (by omega)
      · -- Not in `retInt k'` (since depth `len_{k'} ≥ 1` in batch `k'`'s forward tree!)
        have hpr := route_fwdPath G hax hu (s₀ := (batAt R θ k').start) (j := (batAt R θ k').len)
          (by omega)
        have hlast : (prd a₀ u (batAt R θ k').start ::
            (u.drop (batAt R θ k').start).take ((batAt R θ k').len + 1)).getLastD
            (prd a₀ u (batAt R θ k').start) = vtx x u (batAt R θ (k' + 1)).start := by
          rw [hpr.2.1, hsucc]
        have hnotInc := (hfwd'.2.2 (batAt R θ k').len hb'.1 (by omega) _ hpr.1).2.1
        rw [hlast] at hnotInc
        exact fun hmem => hnotInc (Finset.mem_insert_of_mem hmem)
  | succ j' =>
    have hnotInc := (hfwd.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
    exact fun hmem => hnotInc (Finset.mem_insert_of_mem hmem)

lemma retInt_succ_eq {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {k : ℕ} (hk : k + 1 < nBat R θ) (hstart : (batAt R θ k).start < t₁)
    (hend : (batAt R θ k).start + (batAt R θ k).len ≤ t₁) :
    retInt G R θ a₀ x u (k + 1) =
      bInt G R θ a₀ x u k \
        fwdSet G (prd a₀ u ((batAt R θ k).start + (batAt R θ k).len))
          (vtx x u ((batAt R θ k).start + (batAt R θ k).len))
          ((batAt R θ k).dep - (batAt R θ k).len) := by
  have hk0 : k < nBat R θ := by omega
  have hdisj := disjoint_retInt_fwdSet G hc0 hR hθ hax hu hchk hk0 hstart
  have hb := batAt_bounds hc0 hR hθ hk0
  have hfwd := (hchk k hk0 hstart).2.2
  have hpInc := prd_mem_inc G hc0 hR hθ hax hu hk0 hstart.le
  have hpr := route_fwdPath G hax hu (s₀ := (batAt R θ k).start) (j := (batAt R θ k).len) hend
  have hsub : fwdSet G (prd a₀ u ((batAt R θ k).start + (batAt R θ k).len))
      (vtx x u ((batAt R θ k).start + (batAt R θ k).len)) ((batAt R θ k).dep - (batAt R θ k).len) ⊆
      fwdSet G (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start) (batAt R θ k).dep := by
    rw [← hpr.2.2, ← hpr.2.1]
    exact chkFwd_fwdSet_subtree_subset G hfwd hpInc hb.2.2.2 (by omega) hpr.1
  have hdisj_drop : Disjoint (retInt G R θ a₀ x u k)
      (fwdSet G (prd a₀ u ((batAt R θ k).start + (batAt R θ k).len))
        (vtx x u ((batAt R θ k).start + (batAt R θ k).len))
        ((batAt R θ k).dep - (batAt R θ k).len)) :=
    hdisj.mono_right hsub
  unfold bInt
  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj_drop]
  unfold retInt
  rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

lemma a0_notMem_bInt {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {k : ℕ} (hk : k < nBat R θ) (hstart : (batAt R θ k).start < t₁) :
    a₀ ∉ bInt G R θ a₀ x u k := by
  have hp := rtPre_props G hu
  have hnot_fwd : ∀ k' ≤ k,
      a₀ ∉ fwdSet G (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start)
        (batAt R θ k').dep := by
    intro k' hk'
    have hk'lt : k' < nBat R θ := by omega
    have hst' : (batAt R θ k').start < t₁ := by
      rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
      · exact lt_trans (batAt_start_strictMono hc0 hR hθ hlt hk) hstart
      · exact hstart
    have hb' := batAt_bounds hc0 hR hθ hk'lt
    have hfwd' := (hchk k' hk'lt hst').2.2
    rw [mem_fwdSet_iff]
    rintro ⟨j, hj, q, hq, heq⟩
    cases j with
    | zero =>
      rw [(fwdPaths_zero_iff G (rtPre_adj_prd_vtx G hax hu hst'.le)).1 hq] at heq
      simp at heq
      have hmem : vtx x u (batAt R θ k').start ∈ u := by
        rw [rtPre_vtx_eq G hu hst'.le]; exact List.getElem_mem _
      exact hp.2.2.2.2 (heq ▸ hmem)
    | succ j' =>
      have hnotInc := (hfwd'.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
      rw [heq] at hnotInc
      exact hnotInc (Finset.mem_insert_self a₀ _)
  unfold bInt retInt
  rw [Finset.mem_union, not_or]
  refine ⟨?_, hnot_fwd k le_rfl⟩
  rw [Finset.mem_biUnion]
  rintro ⟨k', hk', hmem⟩
  exact hnot_fwd k' (by rw [Finset.mem_range] at hk'; omega) (Finset.mem_sdiff.1 hmem).1

lemma vtx_notMem_O {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k) :
    (∀ s, 1 ≤ s → s < t₁ → vtx x u s ∉ O) ∧
    (∀ s, s < t₁ → ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), w ∉ O) := by
  have hp := rtPre_props G hu
  constructor
  · intro s hs1 hst
    obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
    set k := batOf R θ s
    have hst_k : (batAt R θ k).start < t₁ := by omega
    have hb := batAt_bounds hc0 hR hθ hk
    by_cases h0 : s = (batAt R θ k).start
    · -- `vtx x u s ∈ (u.take (start_k + 1)).tail` so `chkPre` applies
      have hpre := (hchk k hk hst_k).1
      apply hpre (vtx x u s)
      rw [← h0, rtPre_vtx_eq G hu hst.le]
      have hlen_t : (u.take (s + 1)).length = s + 1 := by simp [hp.2.2.2.1]; omega
      have hmem_tail : u[s]'(by omega) ∈ (u.take (s + 1)).tail := by
        rw [List.mem_iff_getElem]
        refine ⟨s - 1, by simp [hlen_t]; omega, ?_⟩
        rw [List.getElem_tail, List.getElem_take]
        congr 1; omega
      exact hmem_tail
    · have hj1 : 1 ≤ s - (batAt R θ k).start := by omega
      have hpr := route_fwdPath G hax hu (s₀ := (batAt R θ k).start)
        (j := s - (batAt R θ k).start) (by omega)
      have hfwd := (hchk k hk hst_k).2.2
      have := (hfwd.2.2 (s - (batAt R θ k).start) hj1 (by omega) _ hpr.1).1
      rw [hpr.2.1, show (batAt R θ k).start + (s - (batAt R θ k).start) = s by omega] at this
      exact this
  · intro s hst w hw
    obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
    set k := batOf R θ s
    have hst_k : (batAt R θ k).start < t₁ := by omega
    have hb := batAt_bounds hc0 hR hθ hk
    have hfwd := (hchk k hk hst_k).2.2
    have hpInc := prd_mem_inc G hc0 hR hθ hax hu hk hst_k.le
    have hpr := route_fwdPath G hax hu (s₀ := (batAt R θ k).start)
      (j := s - (batAt R θ k).start) (by omega)
    have hpar : (prd a₀ u (batAt R θ k).start :: (u.drop (batAt R θ k).start).take
        (s - (batAt R θ k).start + 1)).dropLast.getLastD (prd a₀ u (batAt R θ k).start) =
        prd a₀ u s := by
      rw [hpr.2.2, show (batAt R θ k).start + (s - (batAt R θ k).start) = s by omega]
    have hlast : (prd a₀ u (batAt R θ k).start :: (u.drop (batAt R θ k).start).take
        (s - (batAt R θ k).start + 1)).getLastD (prd a₀ u (batAt R θ k).start) =
        vtx x u s := by
      rw [hpr.2.1, show (batAt R θ k).start + (s - (batAt R θ k).start) = s by omega]
    rw [← hpar, ← hlast] at hw
    have hqw := (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hpr.1 w).1 hw
    have := (hfwd.2.2 (s - (batAt R θ k).start + 1) (by omega) (by omega) _ hqw).1
    rwa [List.getLastD_concat] at this

end geom_sec

/-! ## Section 5: Forward and incoming recursions, uniform bounds, and contraction -/

section rec_sec

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On a `chkFwd` tree, the free-site hard-core occupancy of any descendant subtree equals `fwdOcc`. -/
lemma hcOcc_fwdTree_eq_fwdOcc {d : ℕ} (hd : 2 ≤ d) {p v : V} {D T : ℕ} {O Inc I_tot : Finset V}
    (hInc_sub : I_tot ⊆ Inc ∪ fwdSet G p v T) (hfwd_sub : fwdSet G p v T ⊆ I_tot)
    {lam : V → ℝ} (hlam0 : ∀ y, 0 ≤ lam y) (hcrit : ∀ y, y ∉ O → lam y = lamc d)
    (hfwd : chkFwd G d O Inc p v D) (hpInc : p ∈ Inc)
    (hTD : T ≤ D) (σ : V → Bool) :
    ∀ n : ℕ, 1 ≤ n → n < T → ∀ q_w ∈ SCLarge.fwdPaths G p v (T - n),
      SCClock.hcOcc G lam
        ((fwdSet G (q_w.dropLast.getLastD p) (q_w.getLastD p) n).filter
          (fun z => ∀ u', G.Adj z u' → u' ∉ I_tot → σ u' = false))
        (q_w.getLastD p) =
      SCLarge.fwdOcc G d σ n (q_w.dropLast.getLastD p) (q_w.getLastD p) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hmT q_w hqw
    set y := q_w.dropLast.getLastD p
    set w := q_w.getLastD p
    set j := T - (m + 1)
    have hj1 : 1 ≤ j := by omega
    have hjT : j < T := by omega
    have hlamw : lam w = lamc d := hcrit w (hfwd.2.2 j hj1 (by omega) q_w hqw).1
    set Tf := (fwdSet G y w (m + 1)).filter
      (fun z => ∀ u', G.Adj z u' → u' ∉ I_tot → σ u' = false)
    cases m with
    | zero =>
      -- Base case `n = 1`: `fwdSet G y w 1 = {w}`, children of `w` are at depth `T` (outside `I_tot`)
      have hadj_yw : G.Adj y w := fwdPaths_adj_par G hqw
      have hfs1 : fwdSet G y w 1 = {w} := fwdSet_one G hadj_yw
      have hy_mem : y ∈ I_tot := by
        apply hfwd_sub
        have hdl : q_w.dropLast ∈ SCLarge.fwdPaths G p v (j - 1) := by
          have : j = (j - 1) + 1 := by omega
          rw [this] at hqw; exact fwdPaths_dropLast G hqw
        exact (mem_fwdSet_iff G).2 ⟨j - 1, by omega, q_w.dropLast, hdl, rfl⟩
      have hkids_out : ∀ c ∈ kidsF G y w, c ∉ I_tot := by
        intro c hc hcin
        have hqwc := (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hqw c).1 hc
        have hjT' : j + 1 = T := by omega
        rw [hjT'] at hqwc
        rcases Finset.mem_union.1 (hInc_sub hcin) with hInc' | hfs'
        · exact (hfwd.2.2 T (by omega) hTD (q_w ++ [c]) hqwc).2.1 (by simpa using hInc')
        · obtain ⟨j', hj', q', hq', heq⟩ := (mem_fwdSet_iff G).1 hfs'
          have hqeq := hfwd.2.1 T hTD j' (by omega) (q_w ++ [c]) hqwc q' hq' (by simpa using heq.symm)
          have hlen := congrArg List.length hqeq
          have hlen1 := ((mem_fwdPaths_iff G).1 hqwc).2.2.2.1
          have hlen2 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
          omega
      have hw_iff : w ∈ Tf ↔ ∀ c ∈ kidsF G y w, σ c = false := by
        simp only [Tf, hfs1, mem_filter, mem_singleton, true_and]
        constructor
        · intro h c hc
          exact h c ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hc)) (hkids_out c hc)
        · intro h u' hadj hu'out
          have hne_y : u' ≠ y := fun he => hu'out (he ▸ hy_mem)
          exact h u' (Finset.mem_erase.2 ⟨hne_y, (G.mem_neighborFinset _ _).2 hadj⟩)
      by_cases hall : ∀ c ∈ kidsF G y w, σ c = false
      · have hTf_eq : Tf = {w} := by
          ext z; simp only [Tf, hfs1, mem_filter, mem_singleton]
          exact ⟨And.left, fun hz => ⟨hz, by rw [hz]; exact (mem_filter.1 (hw_iff.2 hall)).2⟩⟩
        rw [hTf_eq]
        have hocc_sing : SCClock.hcOcc G lam {w} w = lam w / (1 + lam w) := by
          rw [SCClock.hcOcc_eq hlam0 (Finset.mem_singleton_self w),
            SCClock.Zw_delete lam (Finset.mem_singleton_self w)]
          have he1 : ({w} : Finset V).erase w = ∅ := Finset.erase_singleton w
          have he2 : delN G {w} w = ∅ := by
            ext z; simp [delN]
          have hZ0 : SCClock.Zw G lam ∅ = 1 := by
            unfold SCClock.Zw
            have : indepSets G (∅ : Finset V) = {∅} := by
              ext I; simp only [SCClock.mem_indepSets, Finset.subset_empty, Finset.mem_singleton]
              exact ⟨And.left, fun h => ⟨h, by subst h; intro a ha; simp at ha⟩⟩
            rw [this]; simp
          rw [he1, he2, hZ0]; ring
        rw [hocc_sing, hlamw]
        simp only [SCLarge.fwdOcc]
        have hprod : ∏ c ∈ (G.neighborFinset w).erase y, (1 - SCPositive.spinR σ c) = 1 :=
          Finset.prod_eq_one fun c hc => by
            have := hall c hc
            simp [SCPositive.spinR, this]
        rw [hprod, mul_one]
      · have hwnot : w ∉ Tf := fun hm => hall (hw_iff.1 hm)
        rw [SCClock.hcOcc_of_notMem lam hwnot]
        push Not at hall
        obtain ⟨c, hc, hctrue⟩ := hall
        have hc' : σ c = true := Bool.eq_true_of_not_eq_false hctrue
        simp only [SCLarge.fwdOcc]
        have hprod : ∏ c' ∈ (G.neighborFinset w).erase y, (1 - SCPositive.spinR σ c') = 0 :=
          Finset.prod_eq_zero hc (by simp [SCPositive.spinR, hc'])
        rw [hprod, mul_zero, zero_div]
    | succ m' =>
      -- Inductive step `n = m' + 2`: `w ∈ Tf`, decompose into child subtrees `c ∈ kidsF G y w`
      have hdecomp : fwdSet G y w (m' + 2) =
          insert w ((kidsF G y w).biUnion (fun c => fwdSet G w c (m' + 1))) := by
        have h1 : T - j = m' + 2 := by omega
        have h2 : T - j - 1 = m' + 1 := by omega
        simpa [h1, h2, y, w] using chkFwd_fwdSet_decomp G hfwd hpInc hTD hjT hqw
      have hw_mem : w ∈ Tf := by
        refine Finset.mem_filter.2 ⟨root_mem_fwdSet G (fwdPaths_adj_par G hqw) (by omega), ?_⟩
        intro u' hadj hu'out
        exfalso; apply hu'out
        rcases chkFwd_adj_or_par G hfwd hpInc (by omega) hqw hadj with hpar | hch
        · apply hfwd_sub
          have hdl : q_w.dropLast ∈ SCLarge.fwdPaths G p v (j - 1) := by
            have : j = (j - 1) + 1 := by omega
            rw [this] at hqw; exact fwdPaths_dropLast G hqw
          exact (mem_fwdSet_iff G).2 ⟨j - 1, by omega, q_w.dropLast, hdl, hpar.symm⟩
        · apply hfwd_sub
          exact (mem_fwdSet_iff G).2 ⟨j + 1, by omega, q_w ++ [u'], hch, by simp⟩
      set fc : V → Finset V := fun c =>
        (fwdSet G w c (m' + 1)).filter (fun z => ∀ u', G.Adj z u' → u' ∉ I_tot → σ u' = false)
      have herase : Tf.erase w = (kidsF G y w).biUnion fc := by
        ext z
        simp only [Tf, fc, mem_erase, mem_filter, hdecomp, mem_insert, mem_biUnion]
        constructor
        · rintro ⟨hne, ⟨rfl | ⟨c, hc, hzc⟩, hfilt⟩⟩
          · exact absurd rfl hne
          · exact ⟨c, hc, hzc, hfilt⟩
        · rintro ⟨c, hc, hzc, hfilt⟩
          have hne : z ≠ w := fun he => start_notMem_fwdSet G (he ▸ hzc)
          exact ⟨hne, Or.inr ⟨c, hc, hzc⟩, hfilt⟩
      have hdelN : delN G Tf w = (kidsF G y w).biUnion (fun c => (fc c).erase c) := by
        ext z
        simp only [delN, mem_filter, herase, mem_biUnion, mem_erase]
        constructor
        · rintro ⟨⟨c, hc, hzc⟩, hnadj⟩
          refine ⟨c, hc, ?_, hzc⟩
          intro heq; subst heq
          exact hnadj ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hc))
        · rintro ⟨c, hc, hne, hzc⟩
          refine ⟨⟨c, hc, hzc⟩, ?_⟩
          have h1 : T - j - 1 = m' + 1 := by omega
          have hz_fs : z ∈ fwdSet G w c (T - j - 1) := h1 ▸ (Finset.mem_filter.1 hzc).1
          rw [chkFwd_child_adj_root_iff G hfwd hpInc hTD (by omega) hqw hc hz_fs]
          exact hne
      have hdisj : ∀ c₁ ∈ kidsF G y w, ∀ c₂ ∈ kidsF G y w, c₁ ≠ c₂ → Disjoint (fc c₁) (fc c₂) := by
        intro c₁ hc₁ c₂ hc₂ hne
        have h1 : T - j - 1 = m' + 1 := by omega
        have hd' := (chkFwd_kids_disjoint_and_noadj G hfwd hpInc hTD (by omega) hqw hc₁ hc₂ hne).1
        rw [h1] at hd'
        exact hd'.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hnoadj : ∀ c₁ ∈ kidsF G y w, ∀ c₂ ∈ kidsF G y w, c₁ ≠ c₂ →
          ∀ a ∈ fc c₁, ∀ b ∈ fc c₂, ¬ G.Adj a b := by
        intro c₁ hc₁ c₂ hc₂ hne a ha b hb
        have h1 : T - j - 1 = m' + 1 := by omega
        have hna := (chkFwd_kids_disjoint_and_noadj G hfwd hpInc hTD (by omega) hqw hc₁ hc₂ hne).2
        rw [h1] at hna
        exact hna a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1
      rw [hcOcc_star_recur G hlam0 hw_mem (kidsF G y w) fc id herase hdelN hdisj hnoadj, hlamw]
      have hprod_eq : ∏ c ∈ kidsF G y w, (1 - SCClock.hcOcc G lam (fc c) c) =
          ∏ c ∈ (G.neighborFinset w).erase y, (1 - SCLarge.fwdOcc G d σ (m' + 1) w c) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        congr 1
        have hqwc := (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hqw c).1 hc
        have hT' : j + 1 = T - (m' + 1) := by omega
        rw [hT'] at hqwc
        have hpar : (q_w ++ [c]).dropLast.getLastD p = w := by simp [w]
        have hlast : (q_w ++ [c]).getLastD p = c := by simp
        have hih := ih (by omega) (by omega) (q_w ++ [c]) hqwc
        rw [hpar, hlast] at hih
        exact hih
      simp only [id_eq]
      rw [hprod_eq]
      rfl

/-- Exact equality of `pst` on forward children with `fwdOcc` (batches.md:89). -/
lemma pst_fwd_eq_fwdOcc {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam0 : ∀ y, 0 ≤ lam y) {O : Finset V} (hcrit : ∀ y, y ∉ O → lam y = lamc d)
    {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    {s : ℕ} (hs : s < t₁) {w : V} (hw : w ∈ kidsF G (prd a₀ u s) (vtx x u s)) :
    pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u (batOf R θ s)) (vtx x u s) w σ =
      SCLarge.fwdOcc G d σ
        ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1)
        (vtx x u s) w := by
  obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
  set k := batOf R θ s
  set t0 := (batAt R θ k).start
  set T := (batAt R θ k).dep
  set j := s - t0
  have hst_k : t0 < t₁ := by omega
  have hb := batAt_bounds hc0 hR hθ hk
  have hfwd := (hchk k hk hst_k).2.2
  have hpInc := prd_mem_inc G hc0 hR hθ hax hu hk hst_k.le
  have hpr := route_fwdPath G hax hu (s₀ := t0) (j := j) (by omega)
  set q := prd a₀ u t0 :: (u.drop t0).take (j + 1)
  have hq : q ∈ SCLarge.fwdPaths G (prd a₀ u t0) (vtx x u t0) j := hpr.1
  have hq_last : q.getLastD (prd a₀ u t0) = vtx x u s := by
    rw [hpr.2.1, show t0 + j = s by omega]
  have hq_par : q.dropLast.getLastD (prd a₀ u t0) = prd a₀ u s := by
    rw [hpr.2.2, show t0 + j = s by omega]
  have hw' : w ∈ kidsF G (q.dropLast.getLastD (prd a₀ u t0)) (q.getLastD (prd a₀ u t0)) := by
    rwa [hq_par, hq_last]
  have hqw := (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hq w).1 hw'
  set Sw := fwdSet G (vtx x u s) w (T - j - 1)
  set S_cond := insert (vtx x u s) (univ \ bInt G R θ a₀ x u k)
  have hSw_sub : Sw ⊆ bInt G R θ a₀ x u k := by
    intro z hz
    apply Finset.mem_union_right
    have h1 : (q ++ [w]).dropLast.getLastD (prd a₀ u t0) = vtx x u s := by
      rw [List.dropLast_concat, hq_last]
    have h2 : (q ++ [w]).getLastD (prd a₀ u t0) = w := List.getLastD_concat
    have hT' : T - j - 1 = T - (j + 1) := by omega
    have hz' : z ∈ fwdSet G ((q ++ [w]).dropLast.getLastD (prd a₀ u t0))
        ((q ++ [w]).getLastD (prd a₀ u t0)) (T - (j + 1)) := by rwa [h1, h2, ← hT']
    exact chkFwd_fwdSet_subtree_subset G hfwd hpInc hb.2.2.2 (by omega) hqw hz'
  have hdisj : Disjoint Sw S_cond := by
    rw [Finset.disjoint_right]
    intro z hz hzin
    rcases Finset.mem_insert.1 hz with rfl | hzout
    · exact start_notMem_fwdSet G hzin
    · exact (Finset.mem_sdiff.1 hzout).2 (hSw_sub hzin)
  have hsep : ∀ z ∈ Sw, ∀ u', G.Adj z u' → u' ∈ Sw ∨ u' ∈ S_cond := by
    intro z hz u' hadj
    have hz' : z ∈ fwdSet G (q.getLastD (prd a₀ u t0)) w (T - j - 1) := by rwa [hq_last]
    rcases chkFwd_subtree_nbr G hfwd hpInc hb.2.2.2 (by omega) hq hw' hz' hadj with
      h1 | h2 | ⟨hnoInc, hnoFs⟩
    · left; rw [hq_last] at h1; exact h1
    · right; rw [hq_last] at h2; rw [h2]; exact Finset.mem_insert_self _ _
    · right; apply Finset.mem_insert_of_mem
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_union.1 hmem with hret | hfs
      · exact hnoInc (Finset.mem_insert_of_mem hret)
      · exact hnoFs hfs
  have hw_mem : w ∈ Sw := root_mem_fwdSet G ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hw))
    (by omega)
  have hσ' := hcMu_pos_update_false G hlam0 hσ (vtx x u s)
  unfold pst
  rw [condE_spatial_markov G hlam0 Sw S_cond hdisj hsep hw_mem hσ']
  -- Identify the free-site filter with `u' ∉ bInt k → σ u' = false`
  have hfilt_eq : Sw.filter (fun z => ∀ u' ∈ S_cond, G.Adj z u' →
        Function.update σ (vtx x u s) false u' = false) =
      Sw.filter (fun z => ∀ u', G.Adj z u' → u' ∉ bInt G R θ a₀ x u k → σ u' = false) := by
    ext z
    simp only [mem_filter]
    refine and_congr_right fun hz => ⟨fun h u' hadj hu' => ?_, fun h u' hu' hadj => ?_⟩
    · have hne : u' ≠ vtx x u s := by
        intro heq; apply hu'; rw [heq]
        apply Finset.mem_union_right
        exact (mem_fwdSet_iff G).2 ⟨j, by omega, q, hq, hq_last⟩
      have hu'S : u' ∈ S_cond := Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu'⟩)
      simpa [Function.update, hne] using h u' hu'S hadj
    · rcases Finset.mem_insert.1 hu' with rfl | hu'out
      · simp
      · have hnot : u' ∉ bInt G R θ a₀ x u k := (Finset.mem_sdiff.1 hu'out).2
        have hne : u' ≠ vtx x u s := by
          intro heq; apply hnot; rw [heq]
          apply Finset.mem_union_right
          exact (mem_fwdSet_iff G).2 ⟨j, by omega, q, hq, hq_last⟩
        simpa [Function.update, hne] using h u' hadj hnot
  rw [hfilt_eq]
  have hInc_sub : bInt G R θ a₀ x u k ⊆
      insert a₀ (retInt G R θ a₀ x u k) ∪ fwdSet G (prd a₀ u t0) (vtx x u t0) T :=
    Finset.union_subset_union_left (Finset.subset_insert _ _)
  have hfwd_sub : fwdSet G (prd a₀ u t0) (vtx x u t0) T ⊆ bInt G R θ a₀ x u k :=
    Finset.subset_union_right
  have hT_eq : j + 1 = T - (T - j - 1) := by omega
  have hqw' : q ++ [w] ∈ SCLarge.fwdPaths G (prd a₀ u t0) (vtx x u t0) (T - (T - j - 1)) := by
    rwa [← hT_eq]
  have hres := hcOcc_fwdTree_eq_fwdOcc G hd hInc_sub hfwd_sub hlam0 hcrit hfwd hpInc hb.2.2.2 σ
    (T - j - 1) (by omega) (by omega) (q ++ [w]) hqw'
  have h1 : (q ++ [w]).dropLast.getLastD (prd a₀ u t0) = vtx x u s := by
    rw [List.dropLast_concat, hq_last]
  have h2 : (q ++ [w]).getLastD (prd a₀ u t0) = w := List.getLastD_concat
  rw [h1, h2] at hres
  exact hres

/-- The incoming component `C_s` behind edge `z_s → v_s`. -/
def inComp {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (s : ℕ) : Finset V :=
  bInt G R θ a₀ x u (batOf R θ s) \
    fwdSet G (vtx x u s) (vtx x u (s + 1))
      ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1)

/-- The free sites of `inComp s` under `σ` with `v_s` fixed vacant. -/
def inFree {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (σ : V → Bool)
    (s : ℕ) : Finset V :=
  (inComp G R θ a₀ x u s).filter
    (fun z => ∀ u', G.Adj z u' → u' ∉ insert (vtx x u (s + 1)) (inComp G R θ a₀ x u s) → σ u' = false)

/-- At `s + 1 < t₁`, `pst` of the incoming vertex `z_s` equals `SCClock.hcOcc` on `inFree s`. -/
lemma pst_in_eq_hcOcc {d : ℕ} {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam0 : ∀ y, 0 ≤ lam y) {O : Finset V} {W : V → ℝ}
    {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    {s : ℕ} (hs : s + 1 < t₁) :
    pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u (batOf R θ (s + 1)))
        (vtx x u (s + 1)) (vtx x u s) σ =
      SCClock.hcOcc G lam (inFree G R θ a₀ x u σ s) (vtx x u s) := by
  obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
  set k := batOf R θ s
  set t0 := (batAt R θ k).start
  set T := (batAt R θ k).dep
  set j := s - t0
  have hst_k : t0 < t₁ := by omega
  have hb := batAt_bounds hc0 hR hθ hk
  have hfwd := (hchk k hk hst_k).2.2
  have hpInc := prd_mem_inc G hc0 hR hθ hax hu hk hst_k.le
  have hpr := route_fwdPath G hax hu (s₀ := t0) (j := j) (by omega)
  set q := prd a₀ u t0 :: (u.drop t0).take (j + 1)
  have hq_last : q.getLastD (prd a₀ u t0) = vtx x u s := by
    rw [hpr.2.1, show t0 + j = s by omega]
  have hq_par : q.dropLast.getLastD (prd a₀ u t0) = prd a₀ u s := by
    rw [hpr.2.2, show t0 + j = s by omega]
  have hv_kid : vtx x u (s + 1) ∈ kidsF G (prd a₀ u s) (vtx x u s) :=
    rtPre_vtx_succ_mem_kidsF G hu (by omega)
  have hv_kid' : vtx x u (s + 1) ∈ kidsF G (q.dropLast.getLastD (prd a₀ u t0))
      (q.getLastD (prd a₀ u t0)) := by rwa [hq_par, hq_last]
  have hqv := (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hpr.1 (vtx x u (s + 1))).1 hv_kid'
  set Cs := inComp G R θ a₀ x u s
  set I' := bInt G R θ a₀ x u (batOf R θ (s + 1))
  set S_cond := insert (vtx x u (s + 1)) (univ \ I')
  have hzs_mem : vtx x u s ∈ Cs := by
    rw [show Cs = bInt G R θ a₀ x u k \ fwdSet G (vtx x u s) (vtx x u (s + 1)) (T - j - 1) from rfl,
      Finset.mem_sdiff]
    refine ⟨Finset.mem_union_right _ ((mem_fwdSet_iff G).2 ⟨j, by omega, q, hpr.1, hq_last⟩),
      start_notMem_fwdSet G⟩
  have hdisj_sep : Disjoint Cs S_cond ∧ ∀ z ∈ Cs, ∀ u', G.Adj z u' → u' ∈ Cs ∨ u' ∈ S_cond := by
    rcases batOf_succ hc0 hR hθ (by omega : s + 1 < totLen θ) with ⟨hsame, hbo⟩ | ⟨hend, hbo⟩
    · -- Same batch `batOf (s + 1) = k`
      have hI' : I' = bInt G R θ a₀ x u k := by simp [I', hbo, k]
      have hFv_sub : fwdSet G (vtx x u s) (vtx x u (s + 1)) (T - j - 1) ⊆ bInt G R θ a₀ x u k := by
        intro z hz
        apply Finset.mem_union_right
        have h1 : (q ++ [vtx x u (s + 1)]).dropLast.getLastD (prd a₀ u t0) = vtx x u s := by
          rw [List.dropLast_concat, hq_last]
        have h2 : (q ++ [vtx x u (s + 1)]).getLastD (prd a₀ u t0) = vtx x u (s + 1) :=
          List.getLastD_concat
        have hT' : T - j - 1 = T - (j + 1) := by omega
        have hz' : z ∈ fwdSet G ((q ++ [vtx x u (s + 1)]).dropLast.getLastD (prd a₀ u t0))
            ((q ++ [vtx x u (s + 1)]).getLastD (prd a₀ u t0)) (T - (j + 1)) := by
          rwa [h1, h2, ← hT']
        exact chkFwd_fwdSet_subtree_subset G hfwd hpInc hb.2.2.2 (by omega) hqv hz'
      have hCs_def : Cs = bInt G R θ a₀ x u k \ fwdSet G (vtx x u s) (vtx x u (s + 1)) (T - j - 1) := rfl
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_right]
        intro z hz hzin
        dsimp only [S_cond] at hz
        rw [hI'] at hz
        rcases Finset.mem_insert.1 hz with rfl | hzout
        · rw [hCs_def] at hzin
          exact (Finset.mem_sdiff.1 hzin).2
            (root_mem_fwdSet G ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hv_kid)) (by omega))
        · exact (Finset.mem_sdiff.1 hzout).2 (Finset.mem_sdiff.1 hzin).1
      · intro z hz u' hadj
        by_cases hu'C : u' ∈ Cs
        · exact Or.inl hu'C
        · right
          dsimp only [S_cond]
          rw [hI']
          by_cases hu'I : u' ∈ bInt G R θ a₀ x u k
          · have hu'F : u' ∈ fwdSet G (vtx x u s) (vtx x u (s + 1)) (T - j - 1) := by
              by_contra hnf; exact hu'C (Finset.mem_sdiff.2 ⟨hu'I, hnf⟩)
            -- Use `chkFwd_fwdSet_decomp` at `q ++ [vtx (s+1)]` to show `u' = vtx (s+1)`
            have h1 : (q ++ [vtx x u (s + 1)]).dropLast.getLastD (prd a₀ u t0) = vtx x u s := by
              rw [List.dropLast_concat, hq_last]
            have h2 : (q ++ [vtx x u (s + 1)]).getLastD (prd a₀ u t0) = vtx x u (s + 1) :=
              List.getLastD_concat
            have hT' : T - j - 1 = T - (j + 1) := by omega
            have hdec := chkFwd_fwdSet_decomp G hfwd hpInc hb.2.2.2 (by omega) hqv
            rw [h1, h2] at hdec
            have hu'F' : u' ∈ insert (vtx x u (s + 1))
                ((kidsF G (vtx x u s) (vtx x u (s + 1))).biUnion
                  fun w => fwdSet G (vtx x u (s + 1)) w (T - (j + 1) - 1)) := by
              rwa [hT', hdec] at hu'F
            rcases Finset.mem_insert.1 hu'F' with rfl | hbi
            · exact Finset.mem_insert_self _ _
            · exfalso
              obtain ⟨w', hw', hu'w'⟩ := Finset.mem_biUnion.1 hbi
              by_cases hj2 : j + 1 + 1 < T
              · have hnbr := chkFwd_subtree_nbr G hfwd hpInc hb.2.2.2 hj2 hqv
                  (by rw [h1, h2]; exact hw') (by rw [h2]; exact hu'w') hadj.symm
                rw [hCs_def] at hz
                rcases hnbr with hza | hzb | ⟨hznoI, hznofs⟩
                · -- `z ∈ fwdSet G v_s w' (T - (j+1) - 1) ⊆ F_v`
                  have hzF : z ∈ fwdSet G (vtx x u s) (vtx x u (s + 1)) (T - j - 1) := by
                    rw [hT', hdec]
                    exact Finset.mem_insert_of_mem
                      (Finset.mem_biUnion.2 ⟨w', hw', by rw [h2] at hza; exact hza⟩)
                  exact (Finset.mem_sdiff.1 hz).2 hzF
                · rw [h2] at hzb
                  rw [hzb] at hz
                  exact (Finset.mem_sdiff.1 hz).2 (root_mem_fwdSet G
                    ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hv_kid)) (by omega))
                · rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hz).1 with hret | hfs
                  · exact hznoI (Finset.mem_insert_of_mem hret)
                  · exact hznofs hfs
              · have h0 : T - (j + 1) - 1 = 0 := by omega
                rw [h0] at hu'w'; simp [fwdSet] at hu'w'
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu'I⟩)
    · -- Batch boundary: `batOf (s + 1) = k + 1`, `Cs = retInt (k + 1)`
      change s + 1 = (batAt R θ k).start + (batAt R θ k).len at hend
      have hk1 : k + 1 < nBat R θ := by
        have := (batOf_spec hc0 hR hθ (by omega : s + 1 < totLen θ)).1
        rwa [hbo] at this
      have hst1 : (batAt R θ (k + 1)).start < t₁ := by
        rw [batAt_start_succ hc0 hR hθ hk1]; omega
      have hCs_eq : Cs = retInt G R θ a₀ x u (k + 1) := by
        have hlen_eq : T - j - 1 = T - (batAt R θ k).len := by dsimp only [T, j, t0]; omega
        have hret := retInt_succ_eq G hc0 hR hθ hax hu hchk hk1 hst_k (by omega)
        have hprd_eq : prd a₀ u ((batAt R θ k).start + (batAt R θ k).len) = vtx x u s := by
          rw [← hend, rtPre_prd_succ G hu (by omega)]
        rw [hret, hprd_eq, ← hend, ← hlen_eq]
        rfl
      have hI' : I' = bInt G R θ a₀ x u (k + 1) := by simp [I', hbo, k]
      have hdisj1 := disjoint_retInt_fwdSet G hc0 hR hθ hax hu hchk hk1 hst1
      have hfwd1 := (hchk (k + 1) hk1 hst1).2.2
      have hb1 := batAt_bounds hc0 hR hθ hk1
      have hst1_eq : (batAt R θ (k + 1)).start = s + 1 := by
        rw [batAt_start_succ hc0 hR hθ hk1]; omega
      refine ⟨?_, ?_⟩
      · rw [hCs_eq, Finset.disjoint_right]
        intro z hz hzin
        dsimp only [S_cond] at hz
        rw [hI'] at hz
        rcases Finset.mem_insert.1 hz with rfl | hzout
        · have hv_mem : vtx x u (s + 1) ∈ fwdSet G (prd a₀ u (batAt R θ (k + 1)).start)
              (vtx x u (batAt R θ (k + 1)).start) (batAt R θ (k + 1)).dep := by
            rw [hst1_eq]
            exact root_mem_fwdSet G (rtPre_adj_prd_vtx G hax hu (by omega)) (by omega)
          exact Finset.disjoint_left.1 hdisj1 hzin hv_mem
        · exact (Finset.mem_sdiff.1 hzout).2 (Finset.mem_union_left _ hzin)
      · intro z hz u' hadj
        by_cases hu'C : u' ∈ Cs
        · exact Or.inl hu'C
        · right
          dsimp only [S_cond]
          rw [hI']
          by_cases hu'I : u' ∈ bInt G R θ a₀ x u (k + 1)
          · have hu'fs : u' ∈ fwdSet G (prd a₀ u (batAt R θ (k + 1)).start)
                (vtx x u (batAt R θ (k + 1)).start) (batAt R θ (k + 1)).dep := by
              rcases Finset.mem_union.1 hu'I with hret | hfs
              · exact absurd (hCs_eq ▸ hret) hu'C
              · exact hfs
            obtain ⟨m, hm, q', hq', rfl⟩ := (mem_fwdSet_iff G).1 hu'fs
            cases m with
            | zero =>
              rw [(fwdPaths_zero_iff G (rtPre_adj_prd_vtx G hax hu hst1.le)).1 hq']
              change vtx x u (batAt R θ (k + 1)).start ∈ _
              rw [hst1_eq]
              exact Finset.mem_insert_self _ _
            | succ m' =>
              exfalso
              have hna := (hfwd1.2.2 (m' + 1) (by omega) (by omega) q' hq').2.2
              exact hna z (Finset.mem_insert_of_mem (hCs_eq ▸ hz)) hadj.symm
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu'I⟩)
  have hσ' := hcMu_pos_update_false G hlam0 hσ (vtx x u (s + 1))
  unfold pst
  rw [condE_spatial_markov G hlam0 Cs S_cond hdisj_sep.1 hdisj_sep.2 hzs_mem hσ']
  congr 1
  ext z
  simp only [inFree, mem_filter]
  refine and_congr_right fun hz => ⟨fun h u' hadj hu' => ?_, fun h u' hu' hadj => ?_⟩
  · have hne : u' ≠ vtx x u (s + 1) := fun he => hu' (he ▸ Finset.mem_insert_self _ _)
    have hnotC : u' ∉ Cs := fun hm => hu' (Finset.mem_insert_of_mem hm)
    have hu'S : u' ∈ S_cond := (hdisj_sep.2 z hz u' hadj).resolve_left hnotC
    simpa [Function.update, hne] using h u' hu'S hadj
  · rcases Finset.mem_insert.1 hu' with rfl | hu'out
    · simp
    · have hne : u' ≠ vtx x u (s + 1) := by
        intro heq; subst heq
        have hnot := (Finset.mem_sdiff.1 hu'out).2
        -- Wait: `vtx x u (s + 1) ∈ I'`!
        apply hnot
        obtain ⟨hk', hle', hlt'⟩ := batOf_spec hc0 hR hθ (by omega : s + 1 < totLen θ)
        have hst' : (batAt R θ (batOf R θ (s + 1))).start < t₁ := by omega
        have hb' := batAt_bounds hc0 hR hθ hk'
        have hpr' := route_fwdPath G hax hu (s₀ := (batAt R θ (batOf R θ (s + 1))).start)
          (j := s + 1 - (batAt R θ (batOf R θ (s + 1))).start) (by omega)
        apply Finset.mem_union_right
        exact (mem_fwdSet_iff G).2 ⟨s + 1 - (batAt R θ (batOf R θ (s + 1))).start, by omega, _,
          hpr'.1, by rw [hpr'.2.1]; congr 1; omega⟩
      have hnotC : u' ∉ Cs := Finset.disjoint_right.1 hdisj_sep.1 hu'
      have hnotIns : u' ∉ insert (vtx x u (s + 1)) Cs := by simp [hne, hnotC]
      simpa [Function.update, hne] using h u' hadj hnotIns

/-- Exact recursion for the incoming prediction `p_in (s + 1)` from `p_in s` and `fwdOcc`. -/
lemma pst_in_recur {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam0 : ∀ y, 0 ≤ lam y) {O : Finset V} (hcrit : ∀ y, y ∉ O → lam y = lamc d)
    {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    {s : ℕ} (hs : s + 1 < t₁) :
    let k := batOf R θ s
    let p_in : ℕ → ℝ := fun r =>
      pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u (batOf R θ r)) (vtx x u r) (prd a₀ u r) σ
    let P := (1 - p_in s) * ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
      (1 - SCLarge.fwdOcc G d σ ((batAt R θ k).dep - (s - (batAt R θ k).start) - 1) (vtx x u s) w)
    p_in (s + 1) = (lam (vtx x u s) * P) / (1 + lam (vtx x u s) * P) := by
  intro k p_in P
  obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
  change k < nBat R θ at hk
  change (batAt R θ k).start ≤ s at hle
  change s < (batAt R θ k).start + (batAt R θ k).len at hlt
  set t0 := (batAt R θ k).start
  set T := (batAt R θ k).dep
  set j := s - t0
  have hst_k : t0 < t₁ := by omega
  have hb := batAt_bounds hc0 hR hθ hk
  have hfwd := (hchk k hk hst_k).2.2
  have hpInc := prd_mem_inc G hc0 hR hθ hax hu hk hst_k.le
  have hpr := route_fwdPath G hax hu (s₀ := t0) (j := j) (by omega)
  set q := prd a₀ u t0 :: (u.drop t0).take (j + 1)
  have hq_last : q.getLastD (prd a₀ u t0) = vtx x u s := by
    rw [hpr.2.1, show t0 + j = s by omega]
  have hq_par : q.dropLast.getLastD (prd a₀ u t0) = prd a₀ u s := by
    rw [hpr.2.2, show t0 + j = s by omega]
  have hv_kid : vtx x u (s + 1) ∈ kidsF G (prd a₀ u s) (vtx x u s) :=
    rtPre_vtx_succ_mem_kidsF G hu (by omega)
  -- Express `p_in (s + 1)` as `SCClock.hcOcc G lam (inFree s) (vtx x u s)`
  have hp_succ : p_in (s + 1) = SCClock.hcOcc G lam (inFree G R θ a₀ x u σ s) (vtx x u s) := by
    dsimp only [p_in]
    rw [rtPre_prd_succ G hu (by omega)]
    exact pst_in_eq_hcOcc G hc0 hR hθ hlam0 hax ht₁ hu hchk hσ hs
  rw [hp_succ]
  set zs := vtx x u s
  set ps := prd a₀ u s
  set vs := vtx x u (s + 1)
  set K_other := (kidsF G ps zs).erase vs
  set Fs := fwdSet G ps zs (T - j)
  set Fv := fwdSet G zs vs (T - j - 1)
  set Sw : V → Finset V := fun w => fwdSet G zs w (T - j - 1)
  set Tw : V → Finset V := fun w =>
    (Sw w).filter (fun z => ∀ u', G.Adj z u' → u' ∉ bInt G R θ a₀ x u k → σ u' = false)
  have hFs_sub : Fs ⊆ bInt G R θ a₀ x u k := by
    intro z hz
    apply Finset.mem_union_right
    have hz' : z ∈ fwdSet G (q.dropLast.getLastD (prd a₀ u t0)) (q.getLastD (prd a₀ u t0)) (T - j) := by
      rwa [hq_par, hq_last]
    exact chkFwd_fwdSet_subtree_subset G hfwd hpInc hb.2.2.2 (by omega) hpr.1 hz'
  have hFs_decomp : Fs = insert zs ((kidsF G ps zs).biUnion Sw) := by
    have hdec := chkFwd_fwdSet_decomp G hfwd hpInc hb.2.2.2 (by omega) hpr.1
    rw [hq_par, hq_last] at hdec
    exact hdec
  have hTw_eq_fwdOcc : ∀ w ∈ K_other,
      SCClock.hcOcc G lam (Tw w) w = SCLarge.fwdOcc G d σ (T - j - 1) zs w := by
    intro w hw
    have hw_k : w ∈ kidsF G ps zs := Finset.mem_of_mem_erase hw
    have hqw := (chkFwd_mem_kidsF_iff G hfwd hpInc (by omega) hpr.1 w).1 (by rwa [hq_par, hq_last])
    have hT_eq : j + 1 = T - (T - j - 1) := by omega
    have hqw' : q ++ [w] ∈ SCLarge.fwdPaths G (prd a₀ u t0) (vtx x u t0) (T - (T - j - 1)) := by
      rwa [← hT_eq]
    have hres := hcOcc_fwdTree_eq_fwdOcc G hd
      (Finset.union_subset_union_left (Finset.subset_insert _ _)) Finset.subset_union_right
      hlam0 hcrit hfwd hpInc hb.2.2.2 σ (T - j - 1) (by omega) (by omega) (q ++ [w]) hqw'
    have h1 : (q ++ [w]).dropLast.getLastD (prd a₀ u t0) = zs := by
      rw [List.dropLast_concat, hq_last]
    have h2 : (q ++ [w]).getLastD (prd a₀ u t0) = w := List.getLastD_concat
    rw [h1, h2] at hres
    exact hres
  have hSw_disj_sdiff : ∀ w ∈ K_other, Disjoint (Sw w) (bInt G R θ a₀ x u k \ Fs) ∧
      ∀ a ∈ Sw w, ∀ b ∈ bInt G R θ a₀ x u k \ Fs, ¬ G.Adj a b := by
    intro w hw
    have hw_k : w ∈ kidsF G ps zs := Finset.mem_of_mem_erase hw
    have hSw_sub_Fs : Sw w ⊆ Fs := fun z hz => by
      rw [hFs_decomp]; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨w, hw_k, hz⟩)
    refine ⟨disjoint_sdiff_self_right.mono_left hSw_sub_Fs, fun a ha b hb' hadj => ?_⟩
    rcases chkFwd_subtree_nbr G hfwd hpInc hb.2.2.2 (by omega) hpr.1
        (by rwa [hq_par, hq_last]) (by rwa [hq_last]) hadj with h1 | h2 | ⟨hnoI, hnofs⟩
    · exact (Finset.mem_sdiff.1 hb').2 (hSw_sub_Fs (by rw [hq_last] at h1; exact h1))
    · rw [hq_last] at h2
      exact (Finset.mem_sdiff.1 hb').2 (by rw [h2, hFs_decomp]; exact Finset.mem_insert_self _ _)
    · rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hb').1 with hret | hfs
      · exact hnoI (Finset.mem_insert_of_mem hret)
      · exact hnofs hfs
  have hSw_disj_Fv : ∀ w ∈ K_other, Disjoint (Sw w) Fv := by
    intro w hw
    have h1 := (chkFwd_kids_disjoint_and_noadj G hfwd hpInc hb.2.2.2 (by omega) hpr.1
      (by rw [hq_par, hq_last]; exact Finset.mem_of_mem_erase hw)
      (by rw [hq_par, hq_last]; exact hv_kid)
      (Finset.mem_erase.1 hw).1).1
    rw [hq_last] at h1
    exact h1
  have hTw_disj_noadj : ∀ w₁ ∈ K_other, ∀ w₂ ∈ K_other, w₁ ≠ w₂ →
      Disjoint (Tw w₁) (Tw w₂) ∧ ∀ a ∈ Tw w₁, ∀ b ∈ Tw w₂, ¬ G.Adj a b := by
    intro w₁ hw₁ w₂ hw₂ hne
    have hkn := chkFwd_kids_disjoint_and_noadj G hfwd hpInc hb.2.2.2 (by omega) hpr.1
      (by rw [hq_par, hq_last]; exact Finset.mem_of_mem_erase hw₁)
      (by rw [hq_par, hq_last]; exact Finset.mem_of_mem_erase hw₂) hne
    rw [hq_last] at hkn
    exact ⟨hkn.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
      fun a ha b hb' => hkn.2 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb').1⟩
  -- Decompose `inComp s` into `{zs}`, `bInt k \ Fs`, and `K_other.biUnion Sw`
  have hinComp_eq : inComp G R θ a₀ x u s =
      insert zs ((bInt G R θ a₀ x u k \ Fs) ∪ K_other.biUnion Sw) := by
    ext z
    simp only [inComp, mem_sdiff, mem_insert, mem_union, mem_biUnion]
    change z ∈ bInt G R θ a₀ x u k ∧ z ∉ Fv ↔ z = zs ∨ (z ∈ bInt G R θ a₀ x u k ∧ z ∉ Fs) ∨
      ∃ w ∈ K_other, z ∈ Sw w
    constructor
    · rintro ⟨hzb, hznFv⟩
      by_cases hzFs : z ∈ Fs
      · rw [hFs_decomp, Finset.mem_insert, Finset.mem_biUnion] at hzFs
        rcases hzFs with rfl | ⟨w, hwk, hzw⟩
        · exact Or.inl rfl
        · right; right
          have hne : w ≠ vs := fun he => hznFv (by dsimp only [Fv]; rw [← he]; exact hzw)
          exact ⟨w, Finset.mem_erase.2 ⟨hne, hwk⟩, hzw⟩
      · exact Or.inr (Or.inl ⟨hzb, hzFs⟩)
    · rintro (rfl | ⟨hzb, hznFs⟩ | ⟨w, hw, hzw⟩)
      · exact ⟨hFs_sub (by rw [hFs_decomp]; exact Finset.mem_insert_self _ _), start_notMem_fwdSet G⟩
      · have hFv_sub_Fs : Fv ⊆ Fs := fun y hy => by
          rw [hFs_decomp]; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨vs, hv_kid, hy⟩)
        exact ⟨hzb, fun hy => hznFs (hFv_sub_Fs hy)⟩
      · have hSw_sub_Fs : Sw w ⊆ Fs := fun y hy => by
          rw [hFs_decomp]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨w, Finset.mem_of_mem_erase hw, hy⟩)
        exact ⟨hFs_sub (hSw_sub_Fs hzw), Finset.disjoint_left.1 (hSw_disj_Fv w hw) hzw⟩
  -- For `w ∈ K_other`, `z ∈ Sw w` belongs to `inFree s` iff `z ∈ Tw w`
  have hTw_iff : ∀ w ∈ K_other, ∀ z ∈ Sw w, z ∈ inFree G R θ a₀ x u σ s ↔ z ∈ Tw w := by
    intro w hw z hz
    have hzk : z ∈ inComp G R θ a₀ x u s := by
      rw [hinComp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hw, hz⟩))
    simp only [inFree, Tw, mem_filter, hzk, hz, true_and]
    refine ⟨fun h u' hadj hu' => h u' hadj (fun hm => ?_), fun h u' hadj hu' => h u' hadj (fun hm => ?_)⟩
    · rcases Finset.mem_insert.1 hm with rfl | hmc
      · exact hu' (hFs_sub (by
          rw [hFs_decomp]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨vs, hv_kid,
            root_mem_fwdSet G ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hv_kid)) (by omega)⟩)))
      · exact hu' (Finset.mem_sdiff.1 hmc).1
    · rcases chkFwd_subtree_nbr G hfwd hpInc hb.2.2.2 (by omega) hpr.1
        (by rw [hq_par, hq_last]; exact Finset.mem_of_mem_erase hw) (by rwa [hq_last] : z ∈ _) hadj with
        h1 | h2 | ⟨hnoI, hnofs⟩
      · exact hu' (Finset.mem_insert_of_mem (by
          rw [hinComp_eq]; exact Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hw, by rw [hq_last] at h1; exact h1⟩))))
      · rw [hq_last] at h2
        exact hu' (Finset.mem_insert_of_mem (by rw [hinComp_eq, h2]; exact Finset.mem_insert_self _ _))
      · rcases Finset.mem_union.1 hm with hret | hfs
        · exact hnoI (Finset.mem_insert_of_mem hret)
        · exact hnofs hfs
  cases s with
  | zero =>
    -- At `s = 0`, `k = 0`, `t0 = 0`, `bInt 0 = Fs`, `bInt 0 \ Fs = ∅`, `ps = a₀ ∉ bInt 0`
    have hk0 : k = 0 := by
      have h0 := batAt_start_zero hc0 hR hθ (by omega : 0 < nBat R θ)
      by_contra hne
      have := batAt_start_strictMono hc0 hR hθ (by omega : 0 < k) hk
      omega
    have ht0_0 : t0 = 0 := by simp [t0, hk0, batAt_start_zero hc0 hR hθ (by omega : 0 < nBat R θ)]
    have hj0 : j = 0 := by omega
    have hps_a0 : ps = a₀ := rfl
    have hzs_x : zs = x := rtPre_vtx_zero G hu
    have hbInt0 : bInt G R θ a₀ x u k \ Fs = ∅ := by
      ext z; simp only [mem_sdiff, notMem_empty, iff_false, not_and, not_not]
      intro hzb
      have hret0 : retInt G R θ a₀ x u k = ∅ := by simp [retInt, hk0]
      unfold bInt at hzb; rw [hret0, Finset.empty_union] at hzb
      have ht0_start : (batAt R θ k).start = 0 := ht0_0
      simpa [Fs, T, hj0, ps, zs, ht0_start] using hzb
    have ha0_not : a₀ ∉ bInt G R θ a₀ x u k := a0_notMem_bInt G hc0 hR hθ hax hu hchk hk hst_k
    have hp0_eq : p_in 0 = SCCutsPre.occB a₀ σ := by
      dsimp only [p_in]
      unfold pst SCCutsPre.condE
      have ha0_in : a₀ ∈ insert (vtx x u 0) (univ \ bInt G R θ a₀ x u (batOf R θ 0)) :=
        Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha0_not⟩)
      have ha0_ne : a₀ ≠ vtx x u 0 := by rw [rtPre_vtx_zero G hu]; exact hax.ne
      have hσ0 := hcMu_pos_update_false G hlam0 hσ (vtx x u 0)
      have hden_pos : 0 < ∑ τ, if ∀ z ∈ insert (vtx x u 0) (univ \ bInt G R θ a₀ x u (batOf R θ 0)),
          τ z = Function.update σ (vtx x u 0) false z then SCProb.hcMu G lam τ else 0 := by
        refine lt_of_lt_of_le hσ0 (Finset.single_le_sum (f := fun τ =>
          if ∀ z ∈ insert (vtx x u 0) (univ \ bInt G R θ a₀ x u (batOf R θ 0)),
            τ z = Function.update σ (vtx x u 0) false z then SCProb.hcMu G lam τ else 0)
          (fun τ _ => by split_ifs; exact (SCProb.hcMu_prob G lam hlam0).1 τ; exact le_rfl)
          (Finset.mem_univ (Function.update σ (vtx x u 0) false)) |> fun h => by simpa using h)
      have hnum : ∑ τ, (if ∀ z ∈ insert (vtx x u 0) (univ \ bInt G R θ a₀ x u (batOf R θ 0)),
            τ z = Function.update σ (vtx x u 0) false z then
            SCProb.hcMu G lam τ * SCCutsPre.occB a₀ τ else 0) =
          (∑ τ, if ∀ z ∈ insert (vtx x u 0) (univ \ bInt G R θ a₀ x u (batOf R θ 0)),
            τ z = Function.update σ (vtx x u 0) false z then SCProb.hcMu G lam τ else 0) *
            SCCutsPre.occB a₀ σ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        split_ifs with h
        · have := h a₀ ha0_in
          simp only [Function.update, ha0_ne, ↓reduceDIte] at this
          simp [SCCutsPre.occB, this]
        · ring
      simp only [prd, ↓reduceIte]
      rw [hnum, mul_div_cancel_left₀ _ hden_pos.ne']
    -- Check `σ a₀ = true` vs `σ a₀ = false`
    by_cases ha0t : σ a₀ = true
    · have hP0 : P = 0 := by
        simp [P, hp0_eq, SCCutsPre.occB, ha0t]
      rw [hP0, mul_zero, zero_div]
      have hx_not : zs ∉ inFree G R θ a₀ x u σ 0 := by
        intro hm
        have h1 := (Finset.mem_filter.1 hm).2 a₀ (by rw [hzs_x]; exact hax.symm) (fun hmem => by
          rcases Finset.mem_insert.1 hmem with heq | hmc
          · have hvs_mem : vtx x u (0 + 1) ∈ bInt G R θ a₀ x u k := hFs_sub (by
              rw [hFs_decomp]
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨vs, hv_kid,
                root_mem_fwdSet G ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hv_kid)) (by omega)⟩))
            rw [← heq] at hvs_mem
            exact ha0_not hvs_mem
          · exact ha0_not (Finset.mem_sdiff.1 hmc).1)
        rw [ha0t] at h1; exact Bool.noConfusion h1
      exact SCClock.hcOcc_of_notMem lam hx_not
    · have ha0f : σ a₀ = false := Bool.eq_false_iff.2 ha0t
      have h1p0 : 1 - p_in 0 = 1 := by simp [hp0_eq, SCCutsPre.occB, ha0f]
      have hzs_mem : zs ∈ inFree G R θ a₀ x u σ 0 := by
        refine Finset.mem_filter.2 ⟨by rw [hinComp_eq]; exact Finset.mem_insert_self _ _, ?_⟩
        intro u' hadj hu'not
        by_cases hu'a : u' = a₀
        · rw [hu'a, ha0f]
        · exfalso; apply hu'not
          have hu'k : u' ∈ kidsF G ps zs := Finset.mem_erase.2 ⟨hu'a, (G.mem_neighborFinset _ _).2 hadj⟩
          by_cases hu'v : u' = vs
          · rw [hu'v]; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            rw [hinComp_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_biUnion.2 ⟨u', Finset.mem_erase.2 ⟨hu'v, hu'k⟩,
                root_mem_fwdSet G hadj (by omega)⟩))
      have herase : (inFree G R θ a₀ x u σ 0).erase zs = K_other.biUnion Tw := by
        ext z
        simp only [mem_erase, mem_biUnion]
        constructor
        · rintro ⟨hne, hzf⟩
          have hzc := (Finset.mem_filter.1 hzf).1
          rw [hinComp_eq, hbInt0, Finset.empty_union, Finset.mem_insert, Finset.mem_biUnion] at hzc
          rcases hzc with rfl | ⟨w, hw, hzw⟩
          · exact absurd rfl hne
          · exact ⟨w, hw, (hTw_iff w hw z hzw).1 hzf⟩
        · rintro ⟨w, hw, hzw⟩
          have hzSw := (Finset.mem_filter.1 hzw).1
          exact ⟨fun he => start_notMem_fwdSet G (by rw [he] at hzSw; exact hzSw),
            (hTw_iff w hw z hzSw).2 hzw⟩
      have hdelN : delN G (inFree G R θ a₀ x u σ 0) zs = K_other.biUnion (fun w => (Tw w).erase w) := by
        ext z
        simp only [delN, mem_filter, herase, mem_biUnion, mem_erase]
        constructor
        · rintro ⟨⟨w, hw, hzw⟩, hnadj⟩
          refine ⟨w, hw, ?_, hzw⟩
          intro heq; subst heq
          exact hnadj ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
        · rintro ⟨w, hw, hne, hzw⟩
          refine ⟨⟨w, hw, hzw⟩, ?_⟩
          have hzSw : z ∈ fwdSet G (q.getLastD (prd a₀ u t0)) w (T - j - 1) := by
            rw [hq_last]; exact (Finset.mem_filter.1 hzw).1
          have hch := chkFwd_child_adj_root_iff G hfwd hpInc hb.2.2.2 (by omega) hpr.1
            (by rw [hq_par, hq_last]; exact Finset.mem_of_mem_erase hw) hzSw
          rw [hq_last] at hch
          exact mt hch.1 hne
      have hdisj : ∀ w₁ ∈ K_other, ∀ w₂ ∈ K_other, w₁ ≠ w₂ → Disjoint (Tw w₁) (Tw w₂) :=
        fun w₁ hw₁ w₂ hw₂ hne => (hTw_disj_noadj w₁ hw₁ w₂ hw₂ hne).1
      have hnoadj : ∀ w₁ ∈ K_other, ∀ w₂ ∈ K_other, w₁ ≠ w₂ →
          ∀ a ∈ Tw w₁, ∀ b ∈ Tw w₂, ¬ G.Adj a b :=
        fun w₁ hw₁ w₂ hw₂ hne => (hTw_disj_noadj w₁ hw₁ w₂ hw₂ hne).2
      rw [hcOcc_star_recur G hlam0 hzs_mem K_other Tw id herase hdelN hdisj hnoadj]
      have hP_eq : P = ∏ w ∈ K_other, (1 - SCClock.hcOcc G lam (Tw w) w) := by
        dsimp only [P]
        rw [h1p0, one_mul]
        exact Finset.prod_congr rfl fun w hw => by rw [hTw_eq_fwdOcc w hw]
      rw [hP_eq]; rfl
  | succ s' =>
    -- Case `s = s' + 1 ≥ 1`: `bInt k \ Fs = inComp s'`, and `p_in (s' + 1) = hcOcc (inFree s') ps`
    have hinComp_prev : bInt G R θ a₀ x u k \ Fs = inComp G R θ a₀ x u s' := by
      rcases batOf_succ hc0 hR hθ (by omega : s' + 1 < totLen θ) with ⟨hsame, hbo⟩ | ⟨hend, hbo⟩
      · have hk_eq : k = batOf R θ s' := hbo
        have hle' := (batOf_spec hc0 hR hθ (by omega : s' < totLen θ)).2.1
        have hj_eq : T - j = (batAt R θ (batOf R θ s')).dep - (s' - (batAt R θ (batOf R θ s')).start) - 1 := by
          simp only [T, j, t0, hk_eq]; omega
        have hprd_s : prd a₀ u (s' + 1) = vtx x u s' := rtPre_prd_succ G hu (by omega)
        unfold inComp
        rw [← hj_eq, ← hk_eq]
        simp only [Fs, ps, zs, hprd_s]
      · have hk' : batOf R θ s' + 1 < nBat R θ := by rwa [← hbo]
        have hk_eq : k = batOf R θ s' + 1 := hbo
        have hst_prev : (batAt R θ (batOf R θ s')).start < t₁ := by
          have := (batOf_spec hc0 hR hθ (by omega : s' < totLen θ)).2.1; omega
        have ht0_eq : t0 = s' + 1 := by
          simp only [t0, hk_eq, batAt_start_succ hc0 hR hθ hk']; omega
        have hj0 : j = 0 := by omega
        have hdisj_k := disjoint_retInt_fwdSet G hc0 hR hθ hax hu hchk hk hst_k
        have hFs_eq : Fs = fwdSet G (prd a₀ u t0) (vtx x u t0) T := by
          simp [Fs, ht0_eq, hj0, ps, zs]
        have hlhs : bInt G R θ a₀ x u k \ Fs = retInt G R θ a₀ x u k := by
          unfold bInt; rw [hFs_eq, Finset.union_sdiff_cancel_right hdisj_k]
        rw [hlhs, hk_eq, retInt_succ_eq G hc0 hR hθ hax hu hchk hk' hst_prev (by omega)]
        unfold inComp
        have hlen_eq : (batAt R θ (batOf R θ s')).dep - (batAt R θ (batOf R θ s')).len =
            (batAt R θ (batOf R θ s')).dep - (s' - (batAt R θ (batOf R θ s')).start) - 1 := by
          have := (batOf_spec hc0 hR hθ (by omega : s' < totLen θ)).2.1; omega
        rw [← hend, rtPre_prd_succ G hu (by omega), hlen_eq]
    have hps_mem_prev : ps ∈ inComp G R θ a₀ x u s' := by
      rw [← hinComp_prev]
      -- `ps = vtx s' ∈ inComp s'`
      have hp_eq : ps = vtx x u s' := rtPre_prd_succ G hu (by omega)
      rw [hinComp_prev, hp_eq]
      obtain ⟨hk', hle', hlt'⟩ := batOf_spec hc0 hR hθ (by omega : s' < totLen θ)
      have hb' := batAt_bounds hc0 hR hθ hk'
      have hpr' := route_fwdPath G hax hu (s₀ := (batAt R θ (batOf R θ s')).start)
        (j := s' - (batAt R θ (batOf R θ s')).start) (by omega)
      refine Finset.mem_sdiff.2 ⟨Finset.mem_union_right _
        ((mem_fwdSet_iff G).2 ⟨s' - (batAt R θ (batOf R θ s')).start, by omega, _, hpr'.1,
          by rw [hpr'.2.1]; congr 1; omega⟩), start_notMem_fwdSet G⟩
    have hprev_free_iff : ∀ z ∈ inComp G R θ a₀ x u s',
        z ∈ inFree G R θ a₀ x u σ (s' + 1) ↔ z ∈ inFree G R θ a₀ x u σ s' := by
      intro z hz
      have hzc : z ∈ inComp G R θ a₀ x u (s' + 1) := by
        rw [hinComp_eq, hinComp_prev]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
      have hzb : z ∈ bInt G R θ a₀ x u k ∧ z ∉ Fs := Finset.mem_sdiff.1 (by rwa [hinComp_prev])
      simp only [inFree, mem_filter, hzc, hz, true_and]
      -- Every neighbor `u'` of `z ∈ inComp s'` is either in `insert zs (inComp s')`, or outside `bInt k`
      have hnbr_prev : ∀ u', G.Adj z u' → u' ∈ inComp G R θ a₀ x u s' ∨ u' = zs ∨ u' ∉ bInt G R θ a₀ x u k := by
        intro u' hadj
        by_cases hu'1 : u' ∈ inComp G R θ a₀ x u s'
        · exact Or.inl hu'1
        · by_cases hu'b : u' ∈ bInt G R θ a₀ x u k
          · have hu'Fs : u' ∈ Fs := by
              by_contra hnf; exact hu'1 (by rw [← hinComp_prev]; exact Finset.mem_sdiff.2 ⟨hu'b, hnf⟩)
            rw [hFs_decomp, Finset.mem_insert, Finset.mem_biUnion] at hu'Fs
            rcases hu'Fs with rfl | ⟨w, hwk, hu'w⟩
            · exact Or.inr (Or.inl rfl)
            · exfalso
              have hnbr := chkFwd_subtree_nbr G hfwd hpInc hb.2.2.2 (by omega) hpr.1
                (by rwa [hq_par, hq_last] : w ∈ _) (by rwa [hq_last] : u' ∈ _) hadj.symm
              rcases hnbr with hza | hzb' | ⟨hnoI, hnofs⟩
              · exact hzb.2 (by
                  rw [hFs_decomp]
                  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨w, hwk, by rw [hq_last] at hza; exact hza⟩))
              · rw [hq_last] at hzb'
                exact hzb.2 (by rw [hzb', hFs_decomp]; exact Finset.mem_insert_self _ _)
              · rcases Finset.mem_union.1 hzb.1 with hret | hfs
                · exact hnoI (Finset.mem_insert_of_mem hret)
                · exact hnofs hfs
          · exact Or.inr (Or.inr hu'b)
      refine ⟨fun h u' hadj hu' => h u' hadj (fun hm => ?_), fun h u' hadj hu' => h u' hadj (fun hm => ?_)⟩
      · rcases hnbr_prev u' hadj with h1 | rfl | h3
        · exact hu' (Finset.mem_insert_of_mem h1)
        · exact hu' (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.1 hm with rfl | hmc
          · exact h3 (hFs_sub (by
              rw [hFs_decomp]
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨vs, hv_kid,
                root_mem_fwdSet G ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hv_kid)) (by omega)⟩)))
          · exact h3 (Finset.mem_sdiff.1 hmc).1
      · rcases Finset.mem_insert.1 hm with rfl | h1
        · exact hu' (Finset.mem_insert_of_mem (by rw [hinComp_eq]; exact Finset.mem_insert_self _ _))
        · exact hu' (Finset.mem_insert_of_mem (by
            rw [hinComp_eq, hinComp_prev]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)))
    have hzs_mem : zs ∈ inFree G R θ a₀ x u σ (s' + 1) := by
      refine Finset.mem_filter.2 ⟨by rw [hinComp_eq]; exact Finset.mem_insert_self _ _, ?_⟩
      intro u' hadj hu'not
      exfalso; apply hu'not
      by_cases hu'p : u' = ps
      · apply Finset.mem_insert_of_mem
        rw [hinComp_eq, hinComp_prev, hu'p]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hps_mem_prev)
      · have hu'k : u' ∈ kidsF G ps zs := Finset.mem_erase.2 ⟨hu'p, (G.mem_neighborFinset _ _).2 hadj⟩
        by_cases hu'v : u' = vs
        · rw [hu'v]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rw [hinComp_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨u', Finset.mem_erase.2 ⟨hu'v, hu'k⟩,
              root_mem_fwdSet G hadj (by omega)⟩))
    -- Apply `hcOcc_star_recur` with index set `S_idx := insert ps K_other`
    have hps_notMem_K : ps ∉ K_other := fun hm =>
      (Finset.mem_erase.1 (Finset.mem_of_mem_erase hm)).1 rfl
    set S_idx := insert ps K_other
    let f_idx : V → Finset V := fun w => if w = ps then inFree G R θ a₀ x u σ s' else Tw w
    have hps_disj : ∀ w ∈ K_other, Disjoint (inFree G R θ a₀ x u σ s') (Tw w) ∧
        ∀ a ∈ inFree G R θ a₀ x u σ s', ∀ b ∈ Tw w, ¬ G.Adj a b := by
      intro w hw
      have h1 := hSw_disj_sdiff w hw
      rw [hinComp_prev] at h1
      exact ⟨h1.1.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
        fun a ha b hb hadj => h1.2 b (Finset.mem_filter.1 hb).1 a (Finset.mem_filter.1 ha).1 hadj.symm⟩
    have herase : (inFree G R θ a₀ x u σ (s' + 1)).erase zs = S_idx.biUnion f_idx := by
      ext z
      simp only [S_idx, Finset.biUnion_insert, f_idx, ↓reduceIte, mem_erase, mem_union, mem_biUnion]
      constructor
      · rintro ⟨hne, hzf⟩
        have hzc := (Finset.mem_filter.1 hzf).1
        rw [hinComp_eq, hinComp_prev, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion] at hzc
        rcases hzc with rfl | hz1 | ⟨w, hw, hzw⟩
        · exact absurd rfl hne
        · exact Or.inl ((hprev_free_iff z hz1).1 hzf)
        · right; refine ⟨w, hw, ?_⟩
          have hne_p : w ≠ ps := fun he => hps_notMem_K (he ▸ hw)
          simpa [hne_p] using (hTw_iff w hw z hzw).1 hzf
      · rintro (hz1 | ⟨w, hw, hzw⟩)
        · have hzC := (Finset.mem_filter.1 hz1).1
          have hne : z ≠ zs := fun he => by
            have hzC' : zs ∈ bInt G R θ a₀ x u k \ Fs := by rw [hinComp_prev, ← he]; exact hzC
            exact (Finset.mem_sdiff.1 hzC').2 (by rw [hFs_decomp]; exact Finset.mem_insert_self _ _)
          exact ⟨hne, (hprev_free_iff z hzC).2 hz1⟩
        · have hne_p : w ≠ ps := fun he => hps_notMem_K (he ▸ hw)
          simp only [hne_p, ↓reduceIte] at hzw
          have hzSw := (Finset.mem_filter.1 hzw).1
          exact ⟨fun he => start_notMem_fwdSet G (by rw [he] at hzSw; exact hzSw),
            (hTw_iff w hw z hzSw).2 hzw⟩
    have hdelN : delN G (inFree G R θ a₀ x u σ (s' + 1)) zs =
        S_idx.biUnion (fun w => (f_idx w).erase w) := by
      ext z
      simp only [delN, mem_filter, herase, S_idx, Finset.biUnion_insert, f_idx, ↓reduceIte,
        mem_union, mem_biUnion, mem_erase]
      constructor
      · rintro ⟨hz1 | ⟨w, hw, hzw⟩, hnadj⟩
        · left
          refine ⟨?_, hz1⟩
          intro heq; subst heq
          exact hnadj (rtPre_adj_prd_vtx G hax hu (by omega)).symm
        · right
          have hne_p : w ≠ ps := fun he => hps_notMem_K (he ▸ hw)
          simp only [hne_p, ↓reduceIte] at hzw
          refine ⟨w, hw, ?_, by simpa [hne_p] using hzw⟩
          intro heq; subst heq
          exact hnadj ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
      · rintro (⟨hne, hz1⟩ | ⟨w, hw, hzw⟩)
        · refine ⟨Or.inl hz1, ?_⟩
          intro hadj
          have hzk : z ∈ kidsF G ps zs := Finset.mem_erase.2 ⟨hne, (G.mem_neighborFinset _ _).2 hadj⟩
          have hzFs : z ∈ Fs := by
            rw [hFs_decomp]
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨z, hzk, root_mem_fwdSet G hadj (by omega)⟩)
          exact (Finset.mem_sdiff.1 (by rw [hinComp_prev]; exact (Finset.mem_filter.1 hz1).1)).2 hzFs
        · have hne_p : w ≠ ps := fun he => hps_notMem_K (he ▸ hw)
          simp only [hne_p, ↓reduceIte] at hzw
          refine ⟨Or.inr ⟨w, hw, by simp [hne_p, hzw.2]⟩, ?_⟩
          have hzSw : z ∈ fwdSet G (q.getLastD (prd a₀ u t0)) w (T - j - 1) := by
            rw [hq_last]; exact (Finset.mem_filter.1 hzw.2).1
          have hch := chkFwd_child_adj_root_iff G hfwd hpInc hb.2.2.2 (by omega) hpr.1
            (by rw [hq_par, hq_last]; exact Finset.mem_of_mem_erase hw) hzSw
          rw [hq_last] at hch
          exact mt hch.1 hzw.1
    have hdisj_idx : ∀ w₁ ∈ S_idx, ∀ w₂ ∈ S_idx, w₁ ≠ w₂ → Disjoint (f_idx w₁) (f_idx w₂) := by
      intro w₁ hw₁ w₂ hw₂ hne
      rcases Finset.mem_insert.1 hw₁ with rfl | hw₁' <;> rcases Finset.mem_insert.1 hw₂ with rfl | hw₂'
      · exact absurd rfl hne
      · have hne2 : w₂ ≠ ps := fun he => hps_notMem_K (he ▸ hw₂')
        simp only [f_idx, ↓reduceIte, hne2]
        exact (hps_disj w₂ hw₂').1
      · have hne1 : w₁ ≠ ps := fun he => hps_notMem_K (he ▸ hw₁')
        simp only [f_idx, ↓reduceIte, hne1]
        exact (hps_disj w₁ hw₁').1.symm
      · have hne1 : w₁ ≠ ps := fun he => hps_notMem_K (he ▸ hw₁')
        have hne2 : w₂ ≠ ps := fun he => hps_notMem_K (he ▸ hw₂')
        simp only [f_idx, hne1, hne2, ↓reduceIte]
        exact (hTw_disj_noadj w₁ hw₁' w₂ hw₂' hne).1
    have hnoadj_idx : ∀ w₁ ∈ S_idx, ∀ w₂ ∈ S_idx, w₁ ≠ w₂ →
        ∀ a ∈ f_idx w₁, ∀ b ∈ f_idx w₂, ¬ G.Adj a b := by
      intro w₁ hw₁ w₂ hw₂ hne a ha b hb'
      rcases Finset.mem_insert.1 hw₁ with rfl | hw₁' <;> rcases Finset.mem_insert.1 hw₂ with rfl | hw₂'
      · exact absurd rfl hne
      · have hne2 : w₂ ≠ ps := fun he => hps_notMem_K (he ▸ hw₂')
        simp only [f_idx, ↓reduceIte, hne2] at ha hb'
        exact (hps_disj w₂ hw₂').2 a ha b hb'
      · have hne1 : w₁ ≠ ps := fun he => hps_notMem_K (he ▸ hw₁')
        simp only [f_idx, ↓reduceIte, hne1] at ha hb'
        exact fun hadj => (hps_disj w₁ hw₁').2 b hb' a ha hadj.symm
      · have hne1 : w₁ ≠ ps := fun he => hps_notMem_K (he ▸ hw₁')
        have hne2 : w₂ ≠ ps := fun he => hps_notMem_K (he ▸ hw₂')
        simp only [f_idx, hne1, hne2, ↓reduceIte] at ha hb'
        exact (hTw_disj_noadj w₁ hw₁' w₂ hw₂' hne).2 a ha b hb'
    rw [hcOcc_star_recur G hlam0 hzs_mem S_idx f_idx id herase hdelN hdisj_idx hnoadj_idx]
    have hps_prev_eq : p_in (s' + 1) = SCClock.hcOcc G lam (inFree G R θ a₀ x u σ s') ps := by
      dsimp only [p_in, ps]
      rw [rtPre_prd_succ G hu (by omega)]
      exact pst_in_eq_hcOcc G hc0 hR hθ hlam0 hax ht₁ hu hchk hσ (by omega)
    have hP_eq : ∏ w ∈ S_idx, (1 - SCClock.hcOcc G lam (f_idx w) w) = P := by
      rw [Finset.prod_insert hps_notMem_K]
      simp only [f_idx, ↓reduceIte, ← hps_prev_eq]
      dsimp only [P]
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hne_p : w ≠ ps := fun he => hps_notMem_K (he ▸ hw)
      simp only [hne_p, ↓reduceIte, hTw_eq_fwdOcc w hw]; rfl
    dsimp only [id]
    rw [hP_eq]

/-! ### Uniform bounds on `fwdOcc`, `gRef`, `aRef`, `T0Ref`, and `-stepF` -/

lemma fwdOcc_bounds {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) :
    ∀ n u v, 0 ≤ SCLarge.fwdOcc G d σ n u v ∧
      SCLarge.fwdOcc G d σ n u v ≤ (if n = 0 then 1 else lamc d / (1 + lamc d)) := by
  have hl := lamc_pos hd
  intro n
  induction n with
  | zero =>
    intro u v
    simp only [SCLarge.fwdOcc, ↓reduceIte]
    exact ⟨SCPositive.spinR_nonneg σ v, SCPositive.spinR_le_one σ v⟩
  | succ m ih =>
    intro u v
    simp only [SCLarge.fwdOcc, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    set P := ∏ w ∈ (G.neighborFinset v).erase u, (1 - SCLarge.fwdOcc G d σ m v w)
    have hle1 : ∀ w, SCLarge.fwdOcc G d σ m v w ≤ 1 := fun w => by
      have := (ih v w).2
      split_ifs at this
      · exact this
      · exact this.trans ((div_le_one (by linarith)).2 (by linarith))
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ => by linarith [hle1 w]
    have hP1 : P ≤ 1 := Finset.prod_le_one₀ (fun w _ => by linarith [hle1 w])
      (fun w _ => by linarith [(ih v w).1])
    refine ⟨div_nonneg (mul_nonneg hl.le hP0) (by positivity), ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma one_add_gRef_eq {d : ℕ} (hd : 2 ≤ d) {K NB : ℕ} (R : ℕ) (θ : RPar K NB)
    (x : V) (u : List V) (s : ℕ) (w : V) (σ : V → Bool) :
    1 + gRef d G R θ x u s w σ =
      (1 - SCLarge.fwdOcc G d σ
        ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1)
        (vtx x u s) w) / qd d := by
  have hq := qd_pos hd
  unfold gRef
  rw [← qd_eq_one_sub_inv hd]
  have h1 : (d : ℝ)⁻¹ = 1 - qd d := by linarith [qd_eq_one_sub_inv hd]
  rw [h1]
  field_simp
  ring

lemma one_add_gRef_bounds {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (x : V) (u : List V)
    (s : ℕ) (hs : s < totLen θ) (w : V) (σ : V → Bool) :
    (qd d * (1 + lamc d))⁻¹ ≤ 1 + gRef d G R θ x u s w σ ∧
      1 + gRef d G R θ x u s w σ ≤ (qd d)⁻¹ := by
  obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ hs
  have hb := batAt_bounds hc0 hR hθ hk
  have hn : 1 ≤ (batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1 := by omega
  have hf := fwdOcc_bounds G hd σ
    ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1) (vtx x u s) w
  have hne0 : (batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1 ≠ 0 := by omega
  simp only [hne0, ↓reduceIte] at hf
  have hq := qd_pos hd
  have hl := lamc_pos hd
  rw [one_add_gRef_eq G hd]
  constructor
  · have h1 : 1 / (1 + lamc d) ≤ 1 - SCLarge.fwdOcc G d σ
        ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1)
        (vtx x u s) w := by
      have : 1 - lamc d / (1 + lamc d) = 1 / (1 + lamc d) := by field_simp; ring
      linarith [hf.2]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hq]
    have h2 : 1 ≤ (1 + lamc d) * (1 - SCLarge.fwdOcc G d σ
        ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1)
        (vtx x u s) w) := by
      rw [div_le_iff₀ (by linarith)] at h1; linarith
    nlinarith
  · rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [hf.1]) hq.le

lemma one_add_aRef_bounds {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hax : G.Adj a₀ x) {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x t₁) (σ : V → Bool) :
    ∀ s ≤ t₁, (qd d * (1 + lamc d))⁻¹ ≤ 1 + aRef d G R θ a₀ x u σ s ∧
      1 + aRef d G R θ a₀ x u σ s ≤ (qd d)⁻¹ := by
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hl := lamc_pos hd
  have hgt1 := one_lt_qd_mul_one_add_lamc hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  intro s
  induction s with
  | zero =>
    intro _
    simp only [aRef, add_zero]
    exact ⟨inv_le_one_of_one_le₀ hgt1.le, one_le_inv₀ hq |>.2 hq1.le⟩
  | succ s ih =>
    intro hs
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    set S := (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1))
    set P := (1 + aRef d G R θ a₀ x u σ s) * prodOne S (fun w => gRef d G R θ x u s w σ)
    have hP_pos : 0 < P := mul_pos (lt_of_lt_of_le (by positivity) ih1)
      (Finset.prod_pos fun w _ => lt_of_lt_of_le (by positivity)
        (one_add_gRef_bounds G hd hc0 hR hθ x u s (by omega) w σ).1)
    have hcard : S.card ≤ d - 1 := by
      have hv_in : vtx x u (s + 1) ∈ kidsF G (prd a₀ u s) (vtx x u s) :=
        rtPre_vtx_succ_mem_kidsF G hu (by omega)
      have hp_in : prd a₀ u s ∈ G.neighborFinset (vtx x u s) :=
        (G.mem_neighborFinset _ _).2 (rtPre_adj_prd_vtx G hax hu (by omega)).symm
      rw [Finset.card_erase_of_mem hv_in]
      unfold kidsF
      rw [Finset.card_erase_of_mem hp_in, SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg (vtx x u s); omega
    have hP_le : P ≤ (qd d ^ d)⁻¹ := by
      have h1 : prodOne S (fun w => gRef d G R θ x u s w σ) ≤ (qd d)⁻¹ ^ S.card := by
        unfold prodOne
        calc ∏ w ∈ S, (1 + gRef d G R θ x u s w σ)
            ≤ ∏ _w ∈ S, (qd d)⁻¹ := Finset.prod_le_prod₀
              (fun w _ => le_trans (by positivity)
                (one_add_gRef_bounds G hd hc0 hR hθ x u s (by omega) w σ).1)
              (fun w _ => (one_add_gRef_bounds G hd hc0 hR hθ x u s (by omega) w σ).2)
          _ = (qd d)⁻¹ ^ S.card := by simp
      have h2 : (qd d)⁻¹ ^ S.card ≤ (qd d)⁻¹ ^ (d - 1) :=
        pow_le_pow_right₀ (one_le_inv₀ hq |>.2 hq1.le) hcard
      calc P ≤ (qd d)⁻¹ * (qd d)⁻¹ ^ (d - 1) :=
            mul_le_mul ih2 (h1.trans h2) (Finset.prod_nonneg fun w _ => le_trans (by positivity)
              (one_add_gRef_bounds G hd hc0 hR hθ x u s (by omega) w σ).1) (by positivity)
        _ = (qd d)⁻¹ ^ d := by
            have : (d - 1) + 1 = d := by omega
            rw [← pow_succ', this]
        _ = (qd d ^ d)⁻¹ := inv_pow _ _
    have hden_pos : 0 < (d : ℝ) - 1 + P := by linarith
    have heq : 1 + aRef d G R θ a₀ x u σ (s + 1) = (d : ℝ) / ((d : ℝ) - 1 + P) := by
      change 1 + (1 - P) / ((d : ℝ) - 1 + P) = (d : ℝ) / ((d : ℝ) - 1 + P)
      field_simp; ring
    rw [heq]
    constructor
    · rw [qd_mul_one_add_lamc_eq hd, inv_div]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
    · rw [show (qd d)⁻¹ = (d : ℝ) / ((d : ℝ) - 1) by unfold qd; rw [inv_div]]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

lemma T0Ref_bounds {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hax : G.Adj a₀ x) {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x t₁) (σ : V → Bool) {s : ℕ} (hs : s < t₁) :
    ((qd d * (1 + lamc d))⁻¹) ^ d ≤ T0Ref d G R θ a₀ x u s σ ∧
      T0Ref d G R θ a₀ x u s σ ≤ ((qd d)⁻¹) ^ d := by
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hl := lamc_pos hd
  have hgt1 := one_lt_qd_mul_one_add_lamc hd
  set c0d : ℝ := (qd d * (1 + lamc d))⁻¹
  set C0d : ℝ := (qd d)⁻¹
  have hc0d_pos : 0 < c0d := by positivity
  have hc0d_le1 : c0d ≤ 1 := inv_le_one_of_one_le₀ hgt1.le
  have h1_le_C0d : 1 ≤ C0d := (one_le_inv₀ hq).2 hq1.le
  set S := (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1))
  have hcard : S.card ≤ d - 1 := by
    have hv_in := rtPre_vtx_succ_mem_kidsF G hu hs
    have hp_in : prd a₀ u s ∈ G.neighborFinset (vtx x u s) :=
      (G.mem_neighborFinset _ _).2 (rtPre_adj_prd_vtx G hax hu hs.le).symm
    rw [Finset.card_erase_of_mem hv_in]
    unfold kidsF
    rw [Finset.card_erase_of_mem hp_in, SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg (vtx x u s); omega
  have ha := one_add_aRef_bounds G hd hdeg hc0 hR hθ hax ht₁ hu σ s hs.le
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c0d ^ (d - 1) ≤ ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) ∧
      ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) ≤ C0d ^ (d - 1) := by
    intro t ht
    have hfac : ∀ w ∈ S, c0d ≤ 1 + t * gRef d G R θ x u s w σ ∧
        1 + t * gRef d G R θ x u s w σ ≤ C0d := fun w _ => by
      have hg := one_add_gRef_bounds G hd hc0 hR hθ x u s (by omega) w σ
      have heq : 1 + t * gRef d G R θ x u s w σ =
          (1 - t) * 1 + t * (1 + gRef d G R θ x u s w σ) := by ring
      rw [heq]
      constructor
      · nlinarith [ht.1, ht.2, hc0d_le1, hg.1]
      · nlinarith [ht.1, ht.2, h1_le_C0d, hg.2]
    constructor
    · calc c0d ^ (d - 1) ≤ c0d ^ S.card := pow_le_pow_of_le_one hc0d_pos.le hc0d_le1 hcard
        _ = ∏ _w ∈ S, c0d := by simp
        _ ≤ ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) :=
            Finset.prod_le_prod₀ (fun _ _ => hc0d_pos.le) (fun w hw => (hfac w hw).1)
    · calc ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)
          ≤ ∏ _w ∈ S, C0d := Finset.prod_le_prod₀
            (fun w hw => le_trans hc0d_pos.le (hfac w hw).1) (fun w hw => (hfac w hw).2)
        _ = C0d ^ S.card := by simp
        _ ≤ C0d ^ (d - 1) := pow_le_pow_right₀ h1_le_C0d hcard
  have hcont : Continuous (fun t : ℝ => ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)) :=
    continuous_finsetProd S fun w _ => continuous_const.add (continuous_id.mul continuous_const)
  have hint_lo : c0d ^ (d - 1) ≤ ∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) zero_le_one
      intervalIntegrable_const (hcont.intervalIntegrable 0 1) (fun t ht => (hpt t ht).1)
    simpa using this
  have hint_hi : (∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)) ≤ C0d ^ (d - 1) := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) zero_le_one
      (hcont.intervalIntegrable 0 1) intervalIntegrable_const (fun t ht => (hpt t ht).2)
    simpa using this
  have hd_pow : (d - 1) + 1 = d := by omega
  unfold T0Ref
  constructor
  · calc c0d ^ d = c0d * c0d ^ (d - 1) := by rw [← pow_succ', hd_pow]
      _ ≤ (1 + aRef d G R θ a₀ x u σ s) *
          ∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) :=
          mul_le_mul ha.1 hint_lo (by positivity) (le_trans hc0d_pos.le ha.1)
  · calc (1 + aRef d G R θ a₀ x u σ s) *
        ∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)
      ≤ C0d * C0d ^ (d - 1) := mul_le_mul ha.2 hint_hi
          (le_trans (by positivity) hint_lo) (by positivity)
      _ = C0d ^ d := by rw [← pow_succ', hd_pow]

/-- Uniform nonnegativity and upper bound on `-stepF s = dAStep s` for all `s < t₁` (incl. `s = 0`). -/
lemma neg_stepF_bounds {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d)
    {a₀ x : V} (hax : G.Adj a₀ x) {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V}
    (hu : u ∈ rtPre G a₀ x t₁) (σ : V → Bool) {s : ℕ} (hs : s < t₁) :
    0 ≤ -stepF G d lam R θ a₀ x u s σ ∧
      -stepF G d lam R θ a₀ x u s σ ≤ (d : ℝ) * lamc d * (1 + lamc d) ^ d := by
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hl := lamc_pos hd
  have hμ := (SCProb.hcMu_prob G lam hlam0).1
  have hsRow_bd : ∀ a b : V, G.Adj a b →
      0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a b ∧
        SCCutsPre.sRow (SCProb.hcMu G lam) a b ≤ lamc d / (1 + lamc d) := fun a b hab => by
    rw [sRow_eq_hcOcc_gen G hlam0 hab]
    exact hcOcc_bounds G hd hlam _ b
  have hpst_bd : ∀ (I : Finset V) (z w : V),
      0 ≤ pst (SCProb.hcMu G lam) I z w σ ∧ pst (SCProb.hcMu G lam) I z w σ ≤ 1 := by
    intro I z w
    unfold pst SCCutsPre.condE
    set B := insert z (univ \ I)
    set σ' := Function.update σ z false
    have hD : 0 ≤ ∑ τ, if ∀ y ∈ B, τ y = σ' y then SCProb.hcMu G lam τ else 0 :=
      Finset.sum_nonneg fun τ _ => by split_ifs; exact hμ τ; exact le_rfl
    have hN0 : 0 ≤ ∑ τ, if ∀ y ∈ B, τ y = σ' y then SCProb.hcMu G lam τ * SCCutsPre.occB w τ else 0 :=
      Finset.sum_nonneg fun τ _ => by
        split_ifs
        · exact mul_nonneg (hμ τ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
        · exact le_rfl
    have hN1 : ∑ τ, (if ∀ y ∈ B, τ y = σ' y then SCProb.hcMu G lam τ * SCCutsPre.occB w τ else 0) ≤
        ∑ τ, if ∀ y ∈ B, τ y = σ' y then SCProb.hcMu G lam τ else 0 :=
      Finset.sum_le_sum fun τ _ => by
        split_ifs
        · have h1 : SCCutsPre.occB w τ ≤ 1 := by unfold SCCutsPre.occB; split_ifs <;> norm_num
          nlinarith [hμ τ]
        · exact le_rfl
    rcases hD.lt_or_eq with hDp | hD0
    · exact ⟨div_nonneg hN0 hDp.le, (div_le_one hDp).2 hN1⟩
    · rw [← hD0, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  set k := batOf R θ s
  set I := bInt G R θ a₀ x u k
  set ps := prd a₀ u s
  set zs := vtx x u s
  set vs := vtx x u (s + 1)
  set S := (kidsF G ps zs).erase vs
  have hadj_pz : G.Adj ps zs := rtPre_adj_prd_vtx G hax hu hs.le
  have hadj_zv : G.Adj zs vs := (G.mem_neighborFinset _ _).1
    (Finset.mem_of_mem_erase (rtPre_vtx_succ_mem_kidsF G hu hs))
  have hs_pz := hsRow_bd ps zs hadj_pz
  have hs_zv := hsRow_bd zs vs hadj_zv
  have h1s_pos : ∀ a b, G.Adj a b → (1 + lamc d)⁻¹ ≤ 1 - SCCutsPre.sRow (SCProb.hcMu G lam) a b ∧
      1 - SCCutsPre.sRow (SCProb.hcMu G lam) a b ≤ 1 := fun a b hab => by
    have h := hsRow_bd a b hab
    have h1 : 1 - lamc d / (1 + lamc d) = (1 + lamc d)⁻¹ := by field_simp; ring
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hm_bd : 0 ≤ mStep G lam ps zs ∧ mStep G lam ps zs ≤ lamc d := by
    unfold mStep
    have hq0 := h1s_pos ps zs hadj_pz
    have hprod0 : 0 ≤ ∏ w ∈ kidsF G ps zs, (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w) :=
      Finset.prod_nonneg fun w hw => le_trans (by positivity)
        (h1s_pos zs w ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hw))).1
    have hprod1 : ∏ w ∈ kidsF G ps zs, (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w) ≤ 1 :=
      Finset.prod_le_one₀ (fun w hw => le_trans (by positivity)
        (h1s_pos zs w ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hw))).1)
        (fun w hw => (h1s_pos zs w ((G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hw))).2)
    refine ⟨mul_nonneg (mul_nonneg (le_trans (by positivity) hq0.1) (hlam0 zs)) hprod0, ?_⟩
    have h1 : (1 - SCCutsPre.sRow (SCProb.hcMu G lam) ps zs) * lam zs ≤ 1 * lamc d :=
      mul_le_mul hq0.2 (hlam zs).2 (hlam0 zs) zero_le_one
    nlinarith
  have hcard : S.card ≤ d - 1 := by
    have hv_in := rtPre_vtx_succ_mem_kidsF G hu hs
    have hp_in : ps ∈ G.neighborFinset zs := (G.mem_neighborFinset _ _).2 hadj_pz.symm
    rw [Finset.card_erase_of_mem hv_in]
    unfold kidsF
    rw [Finset.card_erase_of_mem hp_in, SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg zs; omega
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ∏ w ∈ S, (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w -
          pst (SCProb.hcMu G lam) I zs w σ) / (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w))) ∧
      ∏ w ∈ S, (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w -
          pst (SCProb.hcMu G lam) I zs w σ) / (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w))) ≤
        (1 + lamc d) ^ (d - 1) := by
    intro t ht
    have hfac : ∀ w ∈ S,
        0 ≤ 1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w - pst (SCProb.hcMu G lam) I zs w σ) /
            (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w)) ∧
        1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w - pst (SCProb.hcMu G lam) I zs w σ) /
            (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w)) ≤ 1 + lamc d := fun w hw => by
      have hadj_zw : G.Adj zs w :=
        (G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
      have hq := h1s_pos zs w hadj_zw
      have hqpos : 0 < 1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w := lt_of_lt_of_le (by positivity) hq.1
      have hp := hpst_bd I zs w
      have hratio : 1 + (SCCutsPre.sRow (SCProb.hcMu G lam) zs w - pst (SCProb.hcMu G lam) I zs w σ) /
          (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w) =
          (1 - pst (SCProb.hcMu G lam) I zs w σ) / (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w) := by
        field_simp; ring
      have heq : 1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w - pst (SCProb.hcMu G lam) I zs w σ) /
          (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w)) =
          (1 - t) * 1 + t * ((1 - pst (SCProb.hcMu G lam) I zs w σ) /
            (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w)) := by
        rw [← hratio]; ring
      rw [heq]
      have h0 : 0 ≤ (1 - pst (SCProb.hcMu G lam) I zs w σ) /
          (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w) :=
        div_nonneg (by linarith [hp.2]) hqpos.le
      have h1 : (1 - pst (SCProb.hcMu G lam) I zs w σ) /
          (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w) ≤ 1 + lamc d := by
        rw [div_le_iff₀ hqpos]
        have h2 : 1 ≤ (1 + lamc d) * (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w) := by
          have := mul_le_mul_of_nonneg_left hq.1 (show 0 ≤ 1 + lamc d by linarith)
          rwa [mul_inv_cancel₀ (by linarith)] at this
        linarith [hp.1]
      exact ⟨by nlinarith [ht.1, ht.2, h0], by nlinarith [ht.1, ht.2, h1, hl]⟩
    constructor
    · exact Finset.prod_nonneg fun w hw => (hfac w hw).1
    · calc _ ≤ ∏ _w ∈ S, (1 + lamc d) := Finset.prod_le_prod₀ (fun w hw => (hfac w hw).1)
            (fun w hw => (hfac w hw).2)
        _ = (1 + lamc d) ^ S.card := by simp
        _ ≤ (1 + lamc d) ^ (d - 1) := pow_le_pow_right₀ (by linarith) hcard
  have hcont : Continuous (fun t : ℝ => ∏ w ∈ S,
      (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w - pst (SCProb.hcMu G lam) I zs w σ) /
        (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w)))) :=
    continuous_finsetProd S fun w _ => continuous_const.add (continuous_id.mul continuous_const)
  have hint0 : 0 ≤ ∫ t in (0 : ℝ)..1, ∏ w ∈ S,
      (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w - pst (SCProb.hcMu G lam) I zs w σ) /
        (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w))) := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
      zero_le_one (intervalIntegrable_const (c := (0 : ℝ))) (hcont.intervalIntegrable 0 1)
      (fun t ht => (hpt t ht).1)
    simpa using this
  have hint1 : (∫ t in (0 : ℝ)..1, ∏ w ∈ S,
      (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w - pst (SCProb.hcMu G lam) I zs w σ) /
        (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w)))) ≤ (1 + lamc d) ^ (d - 1) := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) zero_le_one
      (hcont.intervalIntegrable 0 1) intervalIntegrable_const (fun t ht => (hpt t ht).2)
    simpa using this
  unfold stepF dAStep
  rw [neg_neg]
  have hp_in := hpst_bd I zs ps
  have hqv := h1s_pos zs vs hadj_zv
  have hqv_pos : 0 < 1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs vs := lt_of_lt_of_le (by positivity) hqv.1
  have hpref0 : 0 ≤ mStep G lam ps zs * (1 - pst (SCProb.hcMu G lam) I zs ps σ) /
      (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs vs) :=
    div_nonneg (mul_nonneg hm_bd.1 (by linarith [hp_in.2])) hqv_pos.le
  have hpref1 : mStep G lam ps zs * (1 - pst (SCProb.hcMu G lam) I zs ps σ) /
      (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs vs) ≤ lamc d * (1 + lamc d) := by
    rw [div_le_iff₀ hqv_pos]
    have h1 : mStep G lam ps zs * (1 - pst (SCProb.hcMu G lam) I zs ps σ) ≤ lamc d * 1 :=
      mul_le_mul hm_bd.2 (by linarith [hp_in.1]) (by linarith [hp_in.2]) hl.le
    have h2 : 1 ≤ (1 + lamc d) * (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs vs) := by
      have := mul_le_mul_of_nonneg_left hqv.1 (show 0 ≤ 1 + lamc d by linarith)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    nlinarith
  have hd_pow : (d - 1) + 1 = d := by omega
  refine ⟨mul_nonneg (by positivity) (mul_nonneg hpref0 hint0), ?_⟩
  calc (d : ℝ) * (mStep G lam ps zs * (1 - pst (SCProb.hcMu G lam) I zs ps σ) /
          (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs vs) *
        ∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) zs w -
          pst (SCProb.hcMu G lam) I zs w σ) / (1 - SCCutsPre.sRow (SCProb.hcMu G lam) zs w))))
      ≤ (d : ℝ) * (lamc d * (1 + lamc d) * (1 + lamc d) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpref1 hint1 hint0 (by positivity)) (by positivity)
    _ = (d : ℝ) * lamc d * (1 + lamc d) ^ d := by
        rw [mul_assoc (lamc d), ← pow_succ', hd_pow]; ring

/-- Exponential contraction of the actual incoming message toward `aRef` for `1 ≤ s < t₁`. -/
lemma aAct_sub_aRef_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d)
    {O : Finset V} (hcrit : ∀ y, y ∉ O → lam y = lamc d)
    {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    let ρ := Real.sqrt (lamc d / (1 + lamc d))
    ∀ s, 1 ≤ s → s < t₁ →
      |((d : ℝ)⁻¹ - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u (batOf R θ s))
            (vtx x u s) (prd a₀ u s) σ) / qd d -
          aRef d G R θ a₀ x u σ s| ≤
        (2 * am_A0 d / (qd d * ρ)) * ρ ^ s := by
  intro ρ
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hρ_pos : 0 < ρ := Real.sqrt_pos.2 (div_pos hl (by linarith))
  set p_in : ℕ → ℝ := fun s =>
    pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u (batOf R θ s)) (vtx x u s) (prd a₀ u s) σ
  set v_act : ℕ → ℝ := fun s => 1 - p_in s
  set v_ref : ℕ → ℝ := fun s => qd d * (1 + aRef d G R θ a₀ x u σ s)
  have hnotO := (vtx_notMem_O G hc0 hR hθ hax ht₁ hu hchk).1
  -- Range `[1/(1+λ_c), 1]` for both `v_act s` and `v_ref s` when `1 ≤ s < t₁`
  have hv_act_range : ∀ s, 1 ≤ s → s < t₁ → (1 + lamc d)⁻¹ ≤ v_act s ∧ v_act s ≤ 1 := by
    intro s hs1 hst
    have hocc : p_in s = SCClock.hcOcc G lam (inFree G R θ a₀ x u σ (s - 1)) (vtx x u (s - 1)) := by
      have hs' : s = (s - 1) + 1 := by omega
      dsimp only [p_in]
      conv_lhs => rw [hs', rtPre_prd_succ G hu (by omega)]
      exact pst_in_eq_hcOcc G hc0 hR hθ hlam0 hax ht₁ hu hchk hσ (by omega)
    have hbd := hcOcc_bounds G hd hlam (inFree G R θ a₀ x u σ (s - 1)) (vtx x u (s - 1))
    rw [← hocc] at hbd
    have h1 : 1 - lamc d / (1 + lamc d) = (1 + lamc d)⁻¹ := by field_simp; ring
    exact ⟨by dsimp [v_act]; linarith [hbd.2], by dsimp [v_act]; linarith [hbd.1]⟩
  have hv_ref_range : ∀ s, s ≤ t₁ → (1 + lamc d)⁻¹ ≤ v_ref s ∧ v_ref s ≤ 1 := by
    intro s hst
    have hbd := one_add_aRef_bounds G hd hdeg hc0 hR hθ hax ht₁ hu σ s hst
    dsimp only [v_ref]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hbd.1 hq.le
      have h2 : qd d * (qd d * (1 + lamc d))⁻¹ = (1 + lamc d)⁻¹ := by field_simp
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hbd.2 hq.le
      rwa [mul_inv_cancel₀ hq.ne'] at h1
  -- Angle contraction step for `1 ≤ s`, `s + 1 < t₁`
  have hstep : ∀ s, 1 ≤ s → s + 1 < t₁ →
      |am_ang (v_act (s + 1)) - am_ang (v_ref (s + 1))| ≤
        ρ * |am_ang (v_act s) - am_ang (v_ref s)| := by
    intro s hs1 hst
    obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
    set k := batOf R θ s
    set t0 := (batAt R θ k).start
    set T := (batAt R θ k).dep
    set j := s - t0
    have hst_k : t0 < t₁ := by omega
    have hb := batAt_bounds hc0 hR hθ hk
    have hfwd := (hchk k hk hst_k).2.2
    have hpr := route_fwdPath G hax hu (s₀ := t0) (j := j) (by omega)
    have hq_last : (prd a₀ u t0 :: (u.drop t0).take (j + 1)).getLastD (prd a₀ u t0) = vtx x u s := by
      rw [hpr.2.1, show t0 + j = s by omega]
    have hq_par : (prd a₀ u t0 :: (u.drop t0).take (j + 1)).dropLast.getLastD (prd a₀ u t0) =
        prd a₀ u s := by
      rw [hpr.2.2, show t0 + j = s by omega]
    set S := (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1))
    have hcard_S : S.card = d - 1 := by
      have hcard_k := chkFwd_card_kidsF G hfwd (by omega) hpr.1
      rw [hq_par, hq_last] at hcard_k
      rw [Finset.card_erase_of_mem (rtPre_vtx_succ_mem_kidsF G hu (by omega)), hcard_k]
    have hlam_s : lam (vtx x u s) = lamc d := hcrit _ (hnotO s hs1 (by omega))
    -- Equivalence `Fin (d - 1) ≃ S` to build `Fin d` child vectors
    have hfe : Fintype.card S = d - 1 := by rw [Fintype.card_coe, hcard_S]
    let e : Fin (d - 1) ≃ S := (Fintype.equivFinOfCardEq hfe).symm
    let fw : V → ℝ := fun w => 1 - SCLarge.fwdOcc G d σ (T - j - 1) (vtx x u s) w
    have hfw_range : ∀ w : S, (1 + lamc d)⁻¹ ≤ fw w.1 ∧ fw w.1 ≤ 1 := fun w => by
      have hbd := fwdOcc_bounds G hd σ (T - j - 1) (vtx x u s) w.1
      have hne0 : T - j - 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hbd
      have h1 : 1 - lamc d / (1 + lamc d) = (1 + lamc d)⁻¹ := by field_simp; ring
      exact ⟨by dsimp [fw]; linarith [hbd.2], by dsimp [fw]; linarith [hbd.1]⟩
    -- Build `Fin d` inputs using `Fin.cast` from `Fin ((d - 1) + 1)`
    let castD : Fin d ≃ Fin ((d - 1) + 1) := finCongr (by omega)
    let zc_act : Fin d → ℝ := fun i =>
      Fin.cases (v_act s) (fun r : Fin (d - 1) => fw (e r).1) (castD i)
    let zc_ref : Fin d → ℝ := fun i =>
      Fin.cases (v_ref s) (fun r : Fin (d - 1) => fw (e r).1) (castD i)
    have hprod_eq : ∀ (x0 : ℝ),
        ∏ i : Fin d, Fin.cases x0 (fun r : Fin (d - 1) => fw (e r).1) (castD i) =
          x0 * ∏ w ∈ S, fw w := by
      intro x0
      rw [Equiv.prod_comp castD, Fin.prod_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      congr 1
      rw [Equiv.prod_comp e (fun w : S => fw w.1)]
      exact Finset.prod_coe_sort S fw
    -- Verify the recursion `1 / v_act (s + 1) = 1 + λ_c * ∏ zc_act`
    have hrec_act : 1 / v_act (s + 1) = 1 + lamc d * ∏ i : Fin d, zc_act i := by
      have hrec := pst_in_recur G hd hc0 hR hθ hlam0 hcrit hax ht₁ hu hchk hσ hst
      dsimp only at hrec
      rw [hlam_s] at hrec
      set Q := v_act s * ∏ w ∈ S, fw w
      have hQ0 : 0 ≤ Q := mul_nonneg (le_trans (by positivity) (hv_act_range s hs1 (by omega)).1)
        (Finset.prod_nonneg fun w hw => le_trans (by positivity) (hfw_range ⟨w, hw⟩).1)
      have hv1 : v_act (s + 1) = 1 / (1 + lamc d * Q) := by
        dsimp only [v_act, p_in]
        rw [hrec]
        field_simp; ring
      rw [hv1, one_div_one_div, hprod_eq]
    -- Verify the recursion `1 / v_ref (s + 1) = 1 + λ_c * ∏ zc_ref`
    have hrec_ref : 1 / v_ref (s + 1) = 1 + lamc d * ∏ i : Fin d, zc_ref i := by
      have hprod_g : prodOne S (fun w => gRef d G R θ x u s w σ) =
          (∏ w ∈ S, fw w) / qd d ^ (d - 1) := by
        unfold prodOne
        have h1 : ∏ w ∈ S, (1 + gRef d G R θ x u s w σ) = ∏ w ∈ S, (fw w / qd d) :=
          Finset.prod_congr rfl fun w _ => one_add_gRef_eq G hd R θ x u s w σ
        rw [h1, Finset.prod_div_distrib, Finset.prod_const, hcard_S]
      set P0 := (1 + aRef d G R θ a₀ x u σ s) * prodOne S (fun w => gRef d G R θ x u s w σ)
      have hP0_eq : P0 = (v_ref s * ∏ w ∈ S, fw w) / qd d ^ d := by
        dsimp only [P0, v_ref]
        rw [hprod_g]
        have : qd d * qd d ^ (d - 1) = qd d ^ d := by
          have hd1 : (d - 1) + 1 = d := by omega
          rw [← pow_succ', hd1]
        have hq0 : qd d ≠ 0 := hq.ne'
        have hqd0 : qd d ^ (d - 1) ≠ 0 := by positivity
        field_simp
        rw [← this]; ring
      have hP0_pos : 0 < P0 := by
        rw [hP0_eq]
        exact div_pos (mul_pos (lt_of_lt_of_le (by positivity) (hv_ref_range s (by omega)).1)
          (Finset.prod_pos fun w hw => lt_of_lt_of_le (by positivity) (hfw_range ⟨w, hw⟩).1))
          (by positivity)
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hden_pos : 0 < (d : ℝ) - 1 + P0 := by linarith
      have hv1 : 1 + aRef d G R θ a₀ x u σ (s + 1) = (d : ℝ) / ((d : ℝ) - 1 + P0) := by
        change 1 + (1 - P0) / ((d : ℝ) - 1 + P0) = (d : ℝ) / ((d : ℝ) - 1 + P0)
        field_simp; ring
      have hv2 : 1 / v_ref (s + 1) = ((d : ℝ) - 1 + P0) / ((d : ℝ) - 1) := by
        dsimp only [v_ref]
        rw [hv1]
        unfold qd
        have hd0 : (d : ℝ) ≠ 0 := by linarith
        have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [hv2, hP0_eq, hprod_eq]
      have hpow := lamc_mul_qd_pow hd
      have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
      have hqd0 : qd d ^ d ≠ 0 := by positivity
      have hlam_eq : lamc d = 1 / (((d : ℝ) - 1) * qd d ^ d) := by
        rw [eq_div_iff (mul_ne_zero hdm1 hqd0), mul_comm ((d : ℝ) - 1), ← mul_assoc, hpow]
        field_simp
      rw [hlam_eq]
      field_simp
    -- Convert to angles via `SCAng.angF_ang` and apply `angF_single_lip`
    have hzc_act_pos : ∀ i, 0 < zc_act i := fun i => by
      dsimp only [zc_act]
      cases hci : castD i using Fin.cases with
      | zero => exact lt_of_lt_of_le (by positivity) (hv_act_range s hs1 (by omega)).1
      | succ r => exact lt_of_lt_of_le (by positivity) (hfw_range (e r)).1
    have hzc_act_le1 : ∀ i, zc_act i ≤ 1 := fun i => by
      dsimp only [zc_act]
      cases hci : castD i using Fin.cases with
      | zero => exact (hv_act_range s hs1 (by omega)).2
      | succ r => exact (hfw_range (e r)).2
    have hzc_ref_pos : ∀ i, 0 < zc_ref i := fun i => by
      dsimp only [zc_ref]
      cases hci : castD i using Fin.cases with
      | zero => exact lt_of_lt_of_le (by positivity) (hv_ref_range s (by omega)).1
      | succ r => exact lt_of_lt_of_le (by positivity) (hfw_range (e r)).1
    have hzc_ref_le1 : ∀ i, zc_ref i ≤ 1 := fun i => by
      dsimp only [zc_ref]
      cases hci : castD i using Fin.cases with
      | zero => exact (hv_ref_range s (by omega)).2
      | succ r => exact (hfw_range (e r)).2
    have hang_act := SCAng.angF_ang hl.le zc_act hzc_act_pos hzc_act_le1 hrec_act
    have hang_ref := SCAng.angF_ang hl.le zc_ref hzc_ref_pos hzc_ref_le1 hrec_ref
    rw [← hang_act, ← hang_ref]
    set i₀ : Fin d := castD.symm 0
    have hother : ∀ i, i ≠ i₀ → am_ang (zc_act i) = am_ang (zc_ref i) := by
      intro i hi
      congr 1
      dsimp only [zc_act, zc_ref]
      have hne0 : castD i ≠ 0 := fun h => hi (by rw [← castD.symm_apply_apply i, h])
      cases hci : castD i using Fin.cases with
      | zero => exact absurd hci hne0
      | succ r => simp
    have hlip := angF_single_lip hd hl.le le_rfl i₀ (fun i => am_ang (zc_act i))
      (fun i => am_ang (zc_ref i)) hother
    have hi0_act : zc_act i₀ = v_act s := by simp [zc_act, i₀]
    have hi0_ref : zc_ref i₀ = v_ref s := by simp [zc_ref, i₀]
    simpa [hi0_act, hi0_ref, ρ] using hlip
  -- Induct on `s ≥ 1`
  have hang_bd : ∀ s, 1 ≤ s → s < t₁ →
      |am_ang (v_act s) - am_ang (v_ref s)| ≤ am_A0 d * ρ ^ (s - 1) := by
    intro s hs1 hst
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    clear hs1
    induction m with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      have ha1 := hv_act_range 1 le_rfl hst
      have hr1 := hv_ref_range 1 hst.le
      have h1 : 0 ≤ am_ang (v_act 1) ∧ am_ang (v_act 1) ≤ am_A0 d :=
        ⟨am_ang_nonneg _, am_ang_le hd (by simpa [one_div] using ha1.1)⟩
      have h2 : 0 ≤ am_ang (v_ref 1) ∧ am_ang (v_ref 1) ≤ am_A0 d :=
        ⟨am_ang_nonneg _, am_ang_le hd (by simpa [one_div] using hr1.1)⟩
      rw [abs_le]; constructor <;> linarith
    | succ m ih =>
      have hih := ih (by omega)
      have hs' := hstep (m + 1) (by omega) hst
      calc |am_ang (v_act (m + 1 + 1)) - am_ang (v_ref (m + 1 + 1))|
          ≤ ρ * |am_ang (v_act (m + 1)) - am_ang (v_ref (m + 1))| := hs'
        _ ≤ ρ * (am_A0 d * ρ ^ m) := mul_le_mul_of_nonneg_left hih hρ_pos.le
        _ = am_A0 d * ρ ^ (m + 1) := by rw [pow_succ']; ring
  -- Convert angle difference back to normalized vacancy difference
  intro s hs1 hst
  have ha := hv_act_range s hs1 hst
  have hr := hv_ref_range s hst.le
  have he1 := cs_v_eq (lt_of_lt_of_le (by positivity) ha.1) ha.2
  have he2 := cs_v_eq (lt_of_lt_of_le (by positivity) hr.1) hr.2
  have hv_diff : |v_act s - v_ref s| ≤ 2 * am_A0 d * ρ ^ (s - 1) := by
    calc |v_act s - v_ref s|
        = |Real.tanh (am_ang (v_ref s)) ^ 2 - Real.tanh (am_ang (v_act s)) ^ 2| := by
          congr 1; linarith
      _ ≤ 2 * |am_ang (v_ref s) - am_ang (v_act s)| := cs_tanh_sq_lip _ _
      _ = 2 * |am_ang (v_act s) - am_ang (v_ref s)| := by rw [abs_sub_comm]
      _ ≤ 2 * (am_A0 d * ρ ^ (s - 1)) := by linarith [hang_bd s hs1 hst]
      _ = 2 * am_A0 d * ρ ^ (s - 1) := by ring
  have hdiff_eq : ((d : ℝ)⁻¹ - p_in s) / qd d - aRef d G R θ a₀ x u σ s =
      (v_act s - v_ref s) / qd d := by
    have h1 : (d : ℝ)⁻¹ = 1 - qd d := by linarith [qd_eq_one_sub_inv hd]
    dsimp only [v_act, v_ref]
    rw [h1]
    field_simp; ring
  rw [hdiff_eq, abs_div, abs_of_pos hq]
  have hpow : ρ ^ s = ρ * ρ ^ (s - 1) := by
    have : (s - 1) + 1 = s := by omega
    conv_lhs => rw [← this, pow_succ']
  calc |v_act s - v_ref s| / qd d
      ≤ (2 * am_A0 d * ρ ^ (s - 1)) / qd d := div_le_div_of_nonneg_right hv_diff hq.le
    _ = (2 * am_A0 d / (qd d * ρ)) * ρ ^ s := by rw [hpow]; field_simp

end rec_sec

/-! ## Section 6: Bias from (P6) and (P7), step-ratio bound, and main theorem -/

section main_sec

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Bias of `sRow` along the route and its forward children from `(J1)`, `(P6)`, and `(P7)`. -/
lemma sRow_bias_of_chkAt {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {C7 : ℝ} (hC7 : 0 ≤ C7)
    (hP6cmp : ∀ (O : Finset V) (a x : V) (J j : ℕ), G.Adj a x → 1 ≤ j →
      ∑ l ∈ SCCutsPre.survivors G O a x j,
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J ≤
        SCCutsPre.bPlus G d O a x (J + j))
    (hP7app : ∀ (lam : V → ℝ) (O : Finset V), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
      (∀ v, v ∉ O → lam v = lamc d) → ∀ (a z : V) (J : ℕ), G.Adj a z → lam z = lamc d → 1 ≤ J →
        |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹| ≤
          C7 * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O a z (J + 4))))
    {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d)
    {O : Finset V} (hcrit : ∀ y, y ∉ O → lam y = lamc d)
    {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t₁) :
    let κ := Real.log d / 2
    |SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u s) (vtx x u s) - (d : ℝ)⁻¹| ≤
        2 * C7 * Real.exp (-(κ * (R : ℝ))) ∧
      ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
        |SCCutsPre.sRow (SCProb.hcMu G lam) (vtx x u s) w - (d : ℝ)⁻¹| ≤
          2 * C7 * Real.exp (-(κ * (R : ℝ))) := by
  intro κ
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hnotO := vtx_notMem_O G hc0 hR hθ hax ht₁ hu hchk
  obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
  set k := batOf R θ s
  set t0 := (batAt R θ k).start
  set j := s - t0
  have hst_k : t0 < t₁ := by omega
  have hb := batAt_bounds hc0 hR hθ hk
  have hchk_k := hchk k hk hst_k
  have hpInc := prd_mem_inc G hc0 hR hθ hax hu hk hst_k.le
  -- From `chkJ1`, `bPlus O (prd t0) (vtx t0) (jHor d R) ≤ (d⁻¹)^(1000 * R)`
  have hbPlus_start : SCCutsPre.bPlus G d O (prd a₀ u t0) (vtx x u t0) (jHor d R) ≤
      ((d : ℝ)⁻¹) ^ (1000 * R) := by
    have hJ1 : (if decide (t0 = 0) then SCCutsPre.bPlus G d O (prd a₀ u t0) (vtx x u t0) (jHor d R)
        else SCCutsPre.bDart G d O (prd a₀ u t0) (vtx x u t0) (jHor d R)) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) :=
      hchk_k.2.1.2
    by_cases ht00 : t0 = 0
    · simp only [decide_eq_true ht00, ↓reduceIte] at hJ1; exact hJ1
    · simp only [decide_eq_false ht00, Bool.false_eq_true, ↓reduceIte] at hJ1
      have hv_notO : vtx x u t0 ∉ O := hnotO.1 t0 (by omega) hst_k
      rwa [SCCutsPre.bDart, if_neg hv_notO] at hJ1
  -- Express `1 / √(d^R)` as `exp(-(κ * R))`
  have hexp_eq : 1 / Real.sqrt ((d ^ R : ℕ) : ℝ) = Real.exp (-(κ * (R : ℝ))) := by
    have hsq : Real.sqrt ((d ^ R : ℕ) : ℝ) = Real.exp (κ * (R : ℝ)) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (Real.exp_pos _).le, ← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (κ * (R : ℝ)) = Real.log d * (R : ℝ) := by
        dsimp only [κ]; push_cast; ring
      rw [harg, Real.exp_mul, Real.exp_log hd_pos, Real.rpow_natCast, Nat.cast_pow]
    rw [hsq, one_div, Real.exp_neg]
  have hJ_pos : 1 ≤ d ^ R := Nat.one_le_pow R d (by omega)
  have hjHor_ge : ∀ m ≤ R, d ^ R + 4 + m ≤ jHor d R := by
    intro m hm
    unfold jHor
    have hceil : d ^ R ≤ ⌈(d : ℝ) ^ R⌉₊ := by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
      exact Nat.le_ceil ((d : ℝ) ^ R)
    omega
  -- Helper: from `bPlus a z (d^R + 4) ≤ (d⁻¹)^(999*R)` deduce the `2 * C7 * exp(-(κ * R))` bound
  have hfrom_bPlus : ∀ a z : V, G.Adj a z → z ∉ O →
      SCCutsPre.bPlus G d O a z (d ^ R + 4) ≤ ((d : ℝ)⁻¹) ^ (999 * R) →
      |SCCutsPre.sRow (SCProb.hcMu G lam) a z - (d : ℝ)⁻¹| ≤
        2 * C7 * Real.exp (-(κ * (R : ℝ))) := by
    intro a z haz hzO hbP
    rw [sRow_eq_hcOcc_gen G hlam0 haz]
    have h7 := hP7app lam O hlam hcrit a z (d ^ R) haz (hcrit z hzO) hJ_pos
    have hsqrt_le : Real.sqrt (SCCutsPre.bPlus G d O a z (d ^ R + 4)) ≤
        Real.exp (-(κ * (R : ℝ))) := by
      have h1 : ((d : ℝ)⁻¹) ^ (999 * R) ≤ ((d : ℝ)⁻¹) ^ R :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd_gt1.le) (by omega)
      calc Real.sqrt (SCCutsPre.bPlus G d O a z (d ^ R + 4))
          ≤ Real.sqrt (((d : ℝ)⁻¹) ^ R) := Real.sqrt_le_sqrt (hbP.trans h1)
        _ = 1 / Real.sqrt ((d ^ R : ℕ) : ℝ) := by
            rw [inv_pow, Real.sqrt_inv, Nat.cast_pow, one_div]
        _ = Real.exp (-(κ * (R : ℝ))) := hexp_eq
    rw [hexp_eq] at h7
    calc |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹|
        ≤ C7 * (Real.exp (-(κ * (R : ℝ))) + Real.sqrt (SCCutsPre.bPlus G d O a z (d ^ R + 4))) := h7
      _ ≤ C7 * (Real.exp (-(κ * (R : ℝ))) + Real.exp (-(κ * (R : ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt_le) hC7
      _ = 2 * C7 * Real.exp (-(κ * (R : ℝ))) := by ring
  -- Helper: from any `q ∈ fwdPaths G (prd t0) (vtx t0) m` with `1 ≤ m ≤ R` deduce `bPlus ≤ (d⁻¹)^(999*R)`
  have hsurv_bPlus : ∀ m : ℕ, 1 ≤ m → m ≤ R →
      ∀ q ∈ SCLarge.fwdPaths G (prd a₀ u t0) (vtx x u t0) m,
        SCCutsPre.bPlus G d O (q.dropLast.getLastD (prd a₀ u t0)) (q.getLastD (prd a₀ u t0))
          (d ^ R + 4) ≤ ((d : ℝ)⁻¹) ^ (999 * R) := by
    intro m hm1 hmR q hq
    have hqm := (mem_fwdPaths_iff G).1 hq
    have hq_ne : q ≠ [] := by intro he; rw [he] at hqm; simp at hqm
    have hqt_mem : q.tail ∈ SCCutsPre.survivors G O (prd a₀ u t0) (vtx x u t0) m := by
      simp only [SCCutsPre.survivors, mem_filter, Walks.mem_pfrom]
      rcases q with _ | ⟨a', tl⟩
      · simp at hq_ne
      · simp only [List.head?_cons, Option.some.injEq] at hqm
        obtain ⟨rfl, hnd, hch, hlen, h1⟩ := hqm
        simp only [List.tail_cons, List.length_cons] at hlen ⊢
        have htl_head : tl.head? = some (vtx x u t0) := by
          simpa [List.head?_eq_getElem?] using h1
        have hnd' := List.nodup_cons.1 hnd
        have hch' : tl.IsChain G.Adj := (List.isChain_cons.1 hch).2
        refine ⟨⟨htl_head, hnd'.2, hch'⟩, by omega, hnd'.1, fun y hy => ?_⟩
        -- Every vertex in `tl.tail.dropLast` is at depth `1 ≤ r < m` along `q`
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hy
        have hlen_tdl : tl.tail.dropLast.length = m - 1 := by simp; omega
        have hr_lt : r + 1 < m := by omega
        have hql : (prd a₀ u t0 :: tl).length = m + 2 := by simp; omega
        have hget : tl.tail.dropLast[r]'hr = (prd a₀ u t0 :: tl)[r + 2]'(by omega) := by
          rw [List.getElem_dropLast, List.getElem_tail]
          rfl
        rw [hget]
        -- Take prefix of `q` of length `r + 3`, which is in `fwdPaths G (prd t0) (vtx t0) (r + 1)`
        set qpre := (prd a₀ u t0 :: tl).take (r + 3)
        have hqpre : qpre ∈ SCLarge.fwdPaths G (prd a₀ u t0) (vtx x u t0) (r + 1) := by
          rw [mem_fwdPaths_iff]
          refine ⟨by rw [List.head?_take]; simp, hnd.sublist (List.take_sublist _ _),
            hch.take _, by simp [qpre]; omega,
            by rw [List.getElem?_take_of_lt (by omega)]; exact h1⟩
        have hlast_pre : qpre.getLastD (prd a₀ u t0) = (prd a₀ u t0 :: tl)[r + 2]'(by omega) := by
          rw [fwdPaths_getLastD_eq G hqpre]
          simp [qpre, List.getElem_take]
        rw [← hlast_pre]
        exact (hchk_k.2.2.2.2 (r + 1) (by omega) (by omega) qpre hqpre).1
    have hlast_eq : q.tail.getLastD (vtx x u t0) = q.getLastD (prd a₀ u t0) := by
      rcases q with _ | ⟨a', _ | ⟨b', tl⟩⟩
      · simp at hqm
      · simp at hqm
      · simp only [List.tail_cons, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
          List.getLast?_eq_some_getLast (List.cons_ne_nil b' tl), Option.getD_some]
    have hdl_eq : q.tail.dropLast.getLastD (vtx x u t0) = q.dropLast.getLastD (prd a₀ u t0) := by
      rcases q with _ | ⟨a', _ | ⟨b', tl⟩⟩
      · simp at hqm
      · simp at hqm
      · simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b' tl)]
        cases tl with
        | nil => simp at hqm; omega
        | cons c tl' =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c tl'),
            List.getLastD_eq_getLast?, List.getLast?_cons_cons,
            List.getLast?_eq_some_getLast (List.cons_ne_nil b' _), Option.getD_some]
    have hsum := hP6cmp O (prd a₀ u t0) (vtx x u t0) (d ^ R + 4) m
      (rtPre_adj_prd_vtx G hax hu hst_k.le) hm1
    have hsingle : ((d : ℝ)⁻¹) ^ m *
        SCCutsPre.bDart G d O (q.tail.dropLast.getLastD (vtx x u t0))
          (q.tail.getLastD (vtx x u t0)) (d ^ R + 4) ≤
        ∑ l ∈ SCCutsPre.survivors G O (prd a₀ u t0) (vtx x u t0) m,
          ((d : ℝ)⁻¹) ^ m * SCCutsPre.bDart G d O (l.dropLast.getLastD (vtx x u t0))
            (l.getLastD (vtx x u t0)) (d ^ R + 4) := by
      refine Finset.single_le_sum (f := fun l => ((d : ℝ)⁻¹) ^ m *
        SCCutsPre.bDart G d O (l.dropLast.getLastD (vtx x u t0))
          (l.getLastD (vtx x u t0)) (d ^ R + 4))
        (fun l hl => mul_nonneg (by positivity) ?_) hqt_mem
      -- Show `G.Adj (l.dropLast.getLastD (vtx t0)) (l.getLastD (vtx t0))` for `l ∈ survivors`
      simp only [SCCutsPre.survivors, mem_filter, Walks.mem_pfrom] at hl
      have hlne : l ≠ [] := by intro he; rw [he] at hl; simp at hl
      have hdlne : l.dropLast ≠ [] := by
        intro he; have := congrArg List.length he; simp [hl.2.1] at this; omega
      have hsp := split_dropLast_getLastD hlne (vtx x u t0)
      have hadj_l : G.Adj (l.dropLast.getLastD (vtx x u t0)) (l.getLastD (vtx x u t0)) := by
        have hch := hl.1.2.2; rw [← hsp] at hch
        exact (List.isChain_append.1 hch).2.2 _ ((Walks.getLastD_eq_iff hdlne).1 rfl) _ (by simp)
      exact bDart_nonneg G hd hdeg O hadj_l _
    have hmono := bPlus_mono G hd hdeg O (rtPre_adj_prd_vtx G hax hu hst_k.le) (hjHor_ge m hmR)
    have hq_notO : q.getLastD (prd a₀ u t0) ∉ O := (hchk_k.2.2.2.2 m hm1 (by omega) q hq).1
    rw [hlast_eq, hdl_eq, SCCutsPre.bDart, if_neg hq_notO] at hsingle
    have hbd : ((d : ℝ)⁻¹) ^ m * SCCutsPre.bPlus G d O (q.dropLast.getLastD (prd a₀ u t0))
        (q.getLastD (prd a₀ u t0)) (d ^ R + 4) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) :=
      hsingle.trans (hsum.trans (hmono.trans hbPlus_start))
    have hdm_pos : (0 : ℝ) < ((d : ℝ)⁻¹) ^ m := by positivity
    have hpow_le : ((d : ℝ)⁻¹) ^ (1000 * R) ≤ ((d : ℝ)⁻¹) ^ m * ((d : ℝ)⁻¹) ^ (999 * R) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd_gt1.le) (by omega)
    have hbd2 := hbd.trans hpow_le
    exact le_of_mul_le_mul_left hbd2 hdm_pos
  have hpr := route_fwdPath G hax hu (s₀ := t0) (j := j) (by omega)
  set q := prd a₀ u t0 :: (u.drop t0).take (j + 1)
  have hq_last : q.getLastD (prd a₀ u t0) = vtx x u s := by
    rw [hpr.2.1, show t0 + j = s by omega]
  have hq_par : q.dropLast.getLastD (prd a₀ u t0) = prd a₀ u s := by
    rw [hpr.2.2, show t0 + j = s by omega]
  constructor
  · apply hfrom_bPlus (prd a₀ u s) (vtx x u s) (rtPre_adj_prd_vtx G hax hu hst.le) (hnotO.1 s hs1 hst)
    by_cases hj0 : j = 0
    · have hs0 : s = t0 := by omega
      rw [hs0]
      have h1 := bPlus_mono G hd hdeg O (rtPre_adj_prd_vtx G hax hu hst_k.le) (hjHor_ge 0 (by omega))
      have h2 : ((d : ℝ)⁻¹) ^ (1000 * R) ≤ ((d : ℝ)⁻¹) ^ (999 * R) :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd_gt1.le) (by omega)
      have h1' : SCCutsPre.bPlus G d O (prd a₀ u t0) (vtx x u t0) (d ^ R + 4) ≤
          SCCutsPre.bPlus G d O (prd a₀ u t0) (vtx x u t0) (jHor d R) := by simpa using h1
      exact h1'.trans (hbPlus_start.trans h2)
    · have := hsurv_bPlus j (by omega) (by omega) q hpr.1
      rwa [hq_par, hq_last] at this
  · intro w hw
    have hadj_zw : G.Adj (vtx x u s) w := (G.mem_neighborFinset _ _).1 (Finset.mem_of_mem_erase hw)
    apply hfrom_bPlus (vtx x u s) w hadj_zw (hnotO.2 s hst w hw)
    have hqw := (chkFwd_mem_kidsF_iff G hchk_k.2.2 hpInc (by omega) hpr.1 w).1
      (by rwa [hq_par, hq_last])
    have := hsurv_bPlus (j + 1) (by omega) (by omega) (q ++ [w]) hqw
    rw [List.dropLast_concat, hq_last, List.getLastD_concat] at this
    exact this

/-- Two-factor ratio perturbation: `|A*B - 1| ≤ a + b + a*b` when `|A - 1| ≤ a`, `|B - 1| ≤ b`. -/
lemma ratio_mul_sub_one_le {A B a b : ℝ} (ha : |A - 1| ≤ a) (hb : |B - 1| ≤ b) :
    |A * B - 1| ≤ a + b + a * b := by
  have h1 : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by ring
  rw [h1]
  have h2 : |(A - 1) + (B - 1) + (A - 1) * (B - 1)| ≤
      |A - 1| + |B - 1| + |A - 1| * |B - 1| := by
    calc |(A - 1) + (B - 1) + (A - 1) * (B - 1)|
        ≤ |(A - 1) + (B - 1)| + |(A - 1) * (B - 1)| := abs_add_le _ _
      _ ≤ |A - 1| + |B - 1| + |A - 1| * |B - 1| := by
          rw [abs_mul]; linarith [abs_add_le (A - 1) (B - 1)]
  have h3 : |A - 1| * |B - 1| ≤ a * b :=
    mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  linarith

/-- Single-step ratio comparison for `1 ≤ s < t₁` when `ε_R ≤ qd d / 2`. -/
lemma step_ratio_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {C7 : ℝ} (hC7 : 0 ≤ C7)
    (hP6cmp : ∀ (O : Finset V) (a x : V) (J j : ℕ), G.Adj a x → 1 ≤ j →
      ∑ l ∈ SCCutsPre.survivors G O a x j,
          ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD x) (l.getLastD x) J ≤
        SCCutsPre.bPlus G d O a x (J + j))
    (hP7app : ∀ (lam : V → ℝ) (O : Finset V), (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) →
      (∀ v, v ∉ O → lam v = lamc d) → ∀ (a z : V) (J : ℕ), G.Adj a z → lam z = lamc d → 1 ≤ J →
        |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹| ≤
          C7 * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O a z (J + 4))))
    {c0 : ℝ} (hc0 : 0 < c0) {K R : ℕ} (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d)
    {O : Finset V} (hcrit : ∀ y, y ∉ O → lam y = lamc d)
    {W : V → ℝ} {a₀ x : V} (hax : G.Adj a₀ x)
    {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    (heps : 2 * C7 * Real.exp (-(Real.log d / 2 * (R : ℝ))) ≤ qd d / 2)
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t₁) :
    let ρ := Real.sqrt (lamc d / (1 + lamc d))
    let ε := 2 * C7 * Real.exp (-(Real.log d / 2 * (R : ℝ)))
    let Ca := 2 * am_A0 d * (1 + lamc d) / ρ
    let Cq := Real.exp ((d : ℝ) / 2) * ((d : ℝ) / qd d)
    let Ci := ((d - 1 : ℕ) : ℝ) * (2 / qd d) ^ (d - 1) * (2 / qd d ^ 2) * (qd d * (1 + lamc d)) ^ (d - 1)
    let Cε := (Cq + Ci + Cq * Ci * (qd d / 2)) * (1 + Ca)
    |(-stepF G d lam R θ a₀ x u s σ) / T0Ref d G R θ a₀ x u s σ - 1| ≤
      Ca * ρ ^ s + Cε * ε := by
  intro ρ ε Ca Cq Ci Cε
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hρ_pos : 0 < ρ := Real.sqrt_pos.2 (div_pos hl (by linarith))
  have hρ_le1 : ρ ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (div_le_one (by linarith)).2 (by linarith)
  have hε0 : 0 ≤ ε := by positivity
  obtain ⟨hk, hle, hlt⟩ := batOf_spec hc0 hR hθ (by omega : s < totLen θ)
  set k := batOf R θ s
  set t0 := (batAt R θ k).start
  set T := (batAt R θ k).dep
  set j := s - t0
  have hst_k : t0 < t₁ := by omega
  have hb := batAt_bounds hc0 hR hθ hk
  have hfwd := (hchk k hk hst_k).2.2
  have hpr := route_fwdPath G hax hu (s₀ := t0) (j := j) (by omega)
  have hq_last : (prd a₀ u t0 :: (u.drop t0).take (j + 1)).getLastD (prd a₀ u t0) = vtx x u s := by
    rw [hpr.2.1, show t0 + j = s by omega]
  have hq_par : (prd a₀ u t0 :: (u.drop t0).take (j + 1)).dropLast.getLastD (prd a₀ u t0) =
      prd a₀ u s := by
    rw [hpr.2.2, show t0 + j = s by omega]
  set ps := prd a₀ u s
  set zs := vtx x u s
  set vs := vtx x u (s + 1)
  set S := (kidsF G ps zs).erase vs
  have hv_in : vs ∈ kidsF G ps zs := rtPre_vtx_succ_mem_kidsF G hu hst
  have hcard_k : (kidsF G ps zs).card = d := by
    have := chkFwd_card_kidsF G hfwd (by omega) hpr.1
    rwa [hq_par, hq_last] at this
  have hcard_S : S.card = d - 1 := by
    rw [Finset.card_erase_of_mem hv_in, hcard_k]
  have hnotO := vtx_notMem_O G hc0 hR hθ hax ht₁ hu hchk
  have hlam_z : lam zs = lamc d := hcrit zs (hnotO.1 s hs1 hst)
  have hbias := sRow_bias_of_chkAt G hd hdeg hC7 hP6cmp hP7app hc0 hR hθ hlam hcrit hax ht₁ hu hchk hs1 hst
  set s0 := SCCutsPre.sRow (SCProb.hcMu G lam) ps zs
  set sw : V → ℝ := fun w => SCCutsPre.sRow (SCProb.hcMu G lam) zs w
  set q0 := 1 - s0
  set qw : V → ℝ := fun w => 1 - sw w
  have hq0_diff : |q0 - qd d| ≤ ε := by
    have : q0 - qd d = -(s0 - (d : ℝ)⁻¹) := by dsimp [q0]; linarith [qd_eq_one_sub_inv hd]
    rw [this, abs_neg]; exact hbias.1
  have hqw_diff : ∀ w ∈ kidsF G ps zs, |qw w - qd d| ≤ ε := fun w hw => by
    have : qw w - qd d = -(sw w - (d : ℝ)⁻¹) := by dsimp [qw]; linarith [qd_eq_one_sub_inv hd]
    rw [this, abs_neg]; exact hbias.2 w hw
  have hqw_lo : ∀ w ∈ kidsF G ps zs, qd d / 2 ≤ qw w := fun w hw => by
    have := (abs_le.1 (hqw_diff w hw)).1; linarith
  have hqv_pos : 0 < qw vs := lt_of_lt_of_le (by linarith) (hqw_lo vs hv_in)
  -- Express `(-stepF s) / T0Ref s` as a product of 3 ratios: `R_q * R_a * R_I`
  set I_act := ∫ t in (0 : ℝ)..1, ∏ w ∈ S,
    (1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w))
  set I_ref := ∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)
  set a_act := ((d : ℝ)⁻¹ - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs ps σ) / qd d
  set a_ref := aRef d G R θ a₀ x u σ s
  set R_q := (q0 / qd d) * ∏ w ∈ S, (qw w / qd d)
  set R_a := (1 + a_act) / (1 + a_ref)
  set R_I := I_act / I_ref
  have ha_ref_bd := one_add_aRef_bounds G hd hdeg hc0 hR hθ hax ht₁ hu σ s hst.le
  have ha_ref_pos : 0 < 1 + a_ref := lt_of_lt_of_le (by positivity) ha_ref_bd.1
  have hI_ref_lo : ((qd d * (1 + lamc d))⁻¹) ^ (d - 1) ≤ I_ref := by
    have hgt1 := one_lt_qd_mul_one_add_lamc hd
    set c0d : ℝ := (qd d * (1 + lamc d))⁻¹
    have hc0d_le1 : c0d ≤ 1 := inv_le_one_of_one_le₀ hgt1.le
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, c0d ^ (d - 1) ≤ ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) := by
      intro t ht
      have hfac : ∀ w ∈ S, c0d ≤ 1 + t * gRef d G R θ x u s w σ := fun w _ => by
        have hg := one_add_gRef_bounds G hd hc0 hR hθ x u s (by omega) w σ
        calc c0d = (1 - t) * c0d + t * c0d := by ring
          _ ≤ (1 - t) * 1 + t * (1 + gRef d G R θ x u s w σ) :=
              add_le_add (mul_le_mul_of_nonneg_left hc0d_le1 (by linarith [ht.2]))
                (mul_le_mul_of_nonneg_left hg.1 ht.1)
          _ = 1 + t * gRef d G R θ x u s w σ := by ring
      calc c0d ^ (d - 1) = ∏ _w ∈ S, c0d := by rw [Finset.prod_const, hcard_S]
        _ ≤ ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac
    have hcont : Continuous (fun t : ℝ => ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)) :=
      continuous_finsetProd S fun w _ => continuous_const.add (continuous_id.mul continuous_const)
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) zero_le_one
      intervalIntegrable_const (hcont.intervalIntegrable 0 1) hpt
    simpa using this
  have hI_ref_pos : 0 < I_ref := lt_of_lt_of_le (by positivity) hI_ref_lo
  have hratio_eq : (-stepF G d lam R θ a₀ x u s σ) / T0Ref d G R θ a₀ x u s σ = R_q * R_a * R_I := by
    have h1a_act : 1 - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs ps σ = qd d * (1 + a_act) := by
      have h1 : (d : ℝ)⁻¹ = 1 - qd d := by linarith [qd_eq_one_sub_inv hd]
      dsimp only [a_act]; rw [h1]; field_simp; ring
    have hprod_qw : ∏ w ∈ kidsF G ps zs, qw w = qw vs * ∏ w ∈ S, qw w :=
      (Finset.mul_prod_erase (kidsF G ps zs) qw hv_in).symm
    have hstep_eq : -stepF G d lam R θ a₀ x u s σ =
        R_q * (1 + a_act) * I_act := by
      unfold stepF dAStep mStep
      rw [neg_neg, hlam_z]
      change (d : ℝ) * (q0 * lamc d * (∏ w ∈ kidsF G ps zs, qw w) *
          (1 - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs ps σ) / qw vs * I_act) =
          R_q * (1 + a_act) * I_act
      rw [hprod_qw, h1a_act]
      dsimp only [R_q]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard_S]
      have hmagic := d_mul_lamc_mul_qd_pow hd
      have hq_pow : qd d ^ 2 * qd d ^ (d - 1) = qd d ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      have hqne : qd d ≠ 0 := hq.ne'
      have hqpne : qd d ^ (d - 1) ≠ 0 := by positivity
      have hqvne : qw vs ≠ 0 := hqv_pos.ne'
      field_simp
      calc (d : ℝ) * q0 * lamc d * (∏ w ∈ S, qw w) * qd d ^ 2 * (1 + a_act) * I_act * qd d ^ (d - 1)
          = ((d : ℝ) * lamc d * (qd d ^ 2 * qd d ^ (d - 1))) *
              (q0 * (∏ w ∈ S, qw w) * (1 + a_act) * I_act) := by ring
        _ = 1 * (q0 * (∏ w ∈ S, qw w) * (1 + a_act) * I_act) := by rw [hq_pow, hmagic]
        _ = q0 * (∏ w ∈ S, qw w) * (1 + a_act) * I_act := one_mul _
    rw [hstep_eq]
    change (R_q * (1 + a_act) * I_act) / ((1 + a_ref) * I_ref) = R_q * ((1 + a_act) / (1 + a_ref)) * (I_act / I_ref)
    have ha0 : 1 + a_ref ≠ 0 := ha_ref_pos.ne'
    have hI0 : I_ref ≠ 0 := hI_ref_pos.ne'
    field_simp
  -- Bound 1: `|R_q - 1| ≤ Cq * ε`
  have hRq : |R_q - 1| ≤ Cq * ε := by
    -- Express `R_q` as a product over `Option V` or `insert ps S`
    have hps_notS : ps ∉ S := fun hm =>
      (Finset.mem_erase.1 (Finset.mem_of_mem_erase hm)).1 rfl
    set S_q := insert ps S
    let r_q : V → ℝ := fun w => (if w = ps then q0 else qw w) / qd d
    have hRq_prod : R_q = ∏ w ∈ S_q, r_q w := by
      dsimp only [R_q, S_q]
      rw [Finset.prod_insert hps_notS]
      simp only [r_q, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hne : w ≠ ps := fun he => hps_notS (he ▸ hw)
      simp [hne]
    rw [hRq_prod]
    have heach : ∀ w ∈ S_q, 0 ≤ ε / qd d ∧ |r_q w - 1| ≤ ε / qd d := by
      intro w hw
      refine ⟨div_nonneg hε0 hq.le, ?_⟩
      dsimp only [r_q]
      rw [div_sub_one hq.ne', abs_div, abs_of_pos hq]
      refine div_le_div_of_nonneg_right ?_ hq.le
      split_ifs with hwp
      · exact hq0_diff
      · exact hqw_diff w (Finset.mem_of_mem_erase ((Finset.mem_insert.1 hw).resolve_left hwp))
    have hcard_Sq : S_q.card = d := by
      rw [Finset.card_insert_of_notMem hps_notS, hcard_S]; omega
    have hsum_eq : ∑ _w ∈ S_q, ε / qd d = (d : ℝ) * (ε / qd d) := by
      rw [Finset.sum_const, hcard_Sq, nsmul_eq_mul]
    have hsum_le : (d : ℝ) * (ε / qd d) ≤ (d : ℝ) / 2 := by
      have h1 : ε / qd d ≤ 1 / 2 := by rw [div_le_iff₀ hq]; linarith
      nlinarith
    calc |∏ w ∈ S_q, r_q w - 1|
        ≤ Real.exp (∑ _w ∈ S_q, ε / qd d) - 1 := prod_ratio_diff_le S_q r_q (fun _ => ε / qd d) heach
      _ ≤ Real.exp ((d : ℝ) / 2) * (∑ _w ∈ S_q, ε / qd d) :=
          exp_sub_one_le_mul (by rw [hsum_eq]; positivity) (by rw [hsum_eq]; exact hsum_le)
      _ = Cq * ε := by rw [hsum_eq]; dsimp only [Cq]; ring
  -- Bound 2: `|R_a - 1| ≤ Ca * ρ ^ s`
  have hRa : |R_a - 1| ≤ Ca * ρ ^ s := by
    have hact := aAct_sub_aRef_le G hd hdeg hc0 hR hθ hlam hcrit hax ht₁ hu hchk hσ s hs1 hst
    dsimp only [R_a]
    rw [div_sub_one ha_ref_pos.ne', abs_div, abs_of_pos ha_ref_pos]
    have hdiff : 1 + a_act - (1 + a_ref) = a_act - a_ref := by ring
    rw [hdiff]
    have hinv_le : (1 + a_ref)⁻¹ ≤ qd d * (1 + lamc d) := by
      rw [inv_le_comm₀ ha_ref_pos (by positivity)]
      exact ha_ref_bd.1
    calc |a_act - a_ref| / (1 + a_ref)
        = (1 + a_ref)⁻¹ * |a_act - a_ref| := by rw [div_eq_inv_mul]
      _ ≤ (qd d * (1 + lamc d)) * ((2 * am_A0 d / (qd d * ρ)) * ρ ^ s) :=
          mul_le_mul hinv_le hact (abs_nonneg _) (by positivity)
      _ = Ca * ρ ^ s := by dsimp only [Ca]; field_simp
  -- Bound 3: `|R_I - 1| ≤ Ci * ε`
  have hRI : |R_I - 1| ≤ Ci * ε := by
    dsimp only [R_I]
    rw [div_sub_one hI_ref_pos.ne', abs_div, abs_of_pos hI_ref_pos]
    -- Compare integrands pointwise on `[0, 1]`
    have hpst_eq : ∀ w ∈ S,
        pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ =
          SCLarge.fwdOcc G d σ (T - j - 1) zs w := fun w hw =>
      pst_fwd_eq_fwdOcc G hd hc0 hR hθ hlam0 hcrit hax ht₁ hu hchk hσ hst (Finset.mem_of_mem_erase hw)
    set f_act : ℝ → ℝ := fun t => ∏ w ∈ S,
      (1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w))
    set f_ref : ℝ → ℝ := fun t => ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)
    have hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |f_act t - f_ref t| ≤ ((d - 1 : ℕ) : ℝ) * (2 / qd d) ^ (d - 1) * (2 / qd d ^ 2 * ε) := by
      intro t ht
      have hB0 : 0 ≤ 2 / qd d := by positivity
      have hfac_diff : ∀ w ∈ S,
          |(1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w)) -
            (1 + t * gRef d G R θ x u s w σ)| ≤ 2 / qd d ^ 2 * ε := by
        intro w hw
        have hwk := Finset.mem_of_mem_erase hw
        have hqwp : 0 < qw w := lt_of_lt_of_le (by linarith) (hqw_lo w hwk)
        have hgw := one_add_gRef_bounds G hd hc0 hR hθ x u s (by omega) w σ
        have h1gw_eq := one_add_gRef_eq G hd R θ x u s w σ
        have h1 : (sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w -
            gRef d G R θ x u s w σ = (sw w - (d : ℝ)⁻¹) / qw w * (1 + gRef d G R θ x u s w σ) := by
          rw [hpst_eq w hw]
          have hq_eq : 1 - (d : ℝ)⁻¹ = qd d := (qd_eq_one_sub_inv hd).symm
          have hsw_eq : sw w = 1 - qw w := by dsimp [qw]; ring
          have hg_def : gRef d G R θ x u s w σ =
              ((d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ (T - j - 1) zs w) / qd d := by
            unfold gRef; rw [hq_eq]
          have h1gw_def : 1 + gRef d G R θ x u s w σ =
              (1 - SCLarge.fwdOcc G d σ (T - j - 1) zs w) / qd d := h1gw_eq
          rw [h1gw_def, hg_def, hsw_eq]
          have hqne : qd d ≠ 0 := hq.ne'
          have hqwne : qw w ≠ 0 := hqwp.ne'
          have hdne : (d : ℝ) ≠ 0 := by positivity
          have hdq : (d : ℝ) * qd d = (d : ℝ) - 1 := by unfold qd; field_simp
          field_simp
          rw [mul_assoc _ (d : ℝ) (qd d), hdq]; ring
        have heq : (1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w)) -
            (1 + t * gRef d G R θ x u s w σ) =
            t * ((sw w - (d : ℝ)⁻¹) / qw w * (1 + gRef d G R θ x u s w σ)) := by
          rw [← h1]; ring
        rw [heq, abs_mul, abs_of_nonneg ht.1, abs_mul, abs_div, abs_of_pos hqwp,
          abs_of_nonneg (le_trans (by positivity) hgw.1)]
        have h1t : t ≤ 1 := ht.2
        have h2s : |sw w - (d : ℝ)⁻¹| ≤ ε := hbias.2 w hwk
        have h3q : (qw w)⁻¹ ≤ 2 / qd d := by
          rw [inv_le_comm₀ hqwp (by positivity)]
          have : (2 / qd d)⁻¹ = qd d / 2 := by field_simp
          rw [this]; exact hqw_lo w hwk
        calc t * (|sw w - (d : ℝ)⁻¹| / qw w * (1 + gRef d G R θ x u s w σ))
            ≤ 1 * ((ε * (2 / qd d)) * (qd d)⁻¹) := by
              refine mul_le_mul h1t ?_
                (mul_nonneg (div_nonneg (abs_nonneg _) hqwp.le) (le_trans (by positivity) hgw.1))
                zero_le_one
              rw [div_eq_mul_inv]
              exact mul_le_mul (mul_le_mul h2s h3q (by positivity) hε0) hgw.2
                (le_trans (by positivity) hgw.1) (by positivity)
          _ = 2 / qd d ^ 2 * ε := by field_simp
      have hconv_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ (1 - t) * 1 + t * y := fun y hy =>
        add_nonneg (mul_nonneg (by linarith [ht.2]) zero_le_one) (mul_nonneg ht.1 hy)
      have hconv_le : ∀ y : ℝ, y ≤ (qd d)⁻¹ → (1 - t) * 1 + t * y ≤ (qd d)⁻¹ := fun y hy => by
        have h1_le : (1 : ℝ) ≤ (qd d)⁻¹ := (one_le_inv₀ hq).2 hq1.le
        calc (1 - t) * 1 + t * y ≤ (1 - t) * (qd d)⁻¹ + t * (qd d)⁻¹ :=
              add_le_add (mul_le_mul_of_nonneg_left h1_le (by linarith [ht.2]))
                (mul_le_mul_of_nonneg_left hy ht.1)
          _ = (qd d)⁻¹ := by ring
      have hfac_ref1 : ∀ w ∈ S, |1 + t * gRef d G R θ x u s w σ| ≤ (qd d)⁻¹ := by
        intro w _
        have hg := one_add_gRef_bounds G hd hc0 hR hθ x u s (by omega) w σ
        have heq : 1 + t * gRef d G R θ x u s w σ =
            (1 - t) * 1 + t * (1 + gRef d G R θ x u s w σ) := by ring
        rw [heq, abs_of_nonneg (hconv_nn _ (le_trans (by positivity) hg.1))]
        exact hconv_le _ hg.2
      have hfac_ref : ∀ w ∈ S, |1 + t * gRef d G R θ x u s w σ| ≤ 2 / qd d := by
        intro w hw
        have h2 : (qd d)⁻¹ ≤ 2 / qd d := by
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hq.le
        exact (hfac_ref1 w hw).trans h2
      have hfac_act : ∀ w ∈ S,
          |1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w)| ≤
            2 / qd d := by
        intro w hw
        have h1 := hfac_ref1 w hw
        have h2 : 2 / qd d ^ 2 * ε ≤ (qd d)⁻¹ := by
          have h3 : 2 / qd d ^ 2 * ε ≤ 2 / qd d ^ 2 * (qd d / 2) :=
            mul_le_mul_of_nonneg_left heps (by positivity)
          have h4 : 2 / qd d ^ 2 * (qd d / 2) = (qd d)⁻¹ := by field_simp
          linarith
        have htri : |1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w)| ≤
            |1 + t * gRef d G R θ x u s w σ| +
              |(1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w)) -
                (1 + t * gRef d G R θ x u s w σ)| := by
          have := abs_add_le (1 + t * gRef d G R θ x u s w σ)
            ((1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w)) -
              (1 + t * gRef d G R θ x u s w σ))
          simpa using this
        have h2q : (qd d)⁻¹ + (qd d)⁻¹ = 2 / qd d := by field_simp; ring
        linarith [hfac_diff w hw]
      have hps := prod_sub_prod_le S
        (fun w => 1 + t * ((sw w - pst (SCProb.hcMu G lam) (bInt G R θ a₀ x u k) zs w σ) / qw w))
        (fun w => 1 + t * gRef d G R θ x u s w σ) hB0 (by positivity) hfac_act hfac_ref hfac_diff
      rw [hcard_S] at hps
      have hBge1 : 1 ≤ 2 / qd d := by rw [one_le_div hq]; linarith
      have hpow_le : (2 / qd d) ^ (d - 1 - 1) ≤ (2 / qd d) ^ (d - 1) :=
        pow_le_pow_right₀ hBge1 (Nat.sub_le _ _)
      refine hps.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) (by positivity)
    have hcont_act : Continuous f_act :=
      continuous_finsetProd S fun w _ => continuous_const.add (continuous_id.mul continuous_const)
    have hcont_ref : Continuous f_ref :=
      continuous_finsetProd S fun w _ => continuous_const.add (continuous_id.mul continuous_const)
    have hI_diff : |I_act - I_ref| ≤ ((d - 1 : ℕ) : ℝ) * (2 / qd d) ^ (d - 1) * (2 / qd d ^ 2 * ε) := by
      have hsub : I_act - I_ref = ∫ t in (0 : ℝ)..1, (f_act t - f_ref t) :=
        (intervalIntegral.integral_sub (hcont_act.intervalIntegrable 0 1)
          (hcont_ref.intervalIntegrable 0 1)).symm
      rw [hsub]
      have := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 1) zero_le_one (f := fun t => f_act t - f_ref t)
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) zero_le_one
        ((hcont_act.sub hcont_ref).abs.intervalIntegrable 0 1) intervalIntegrable_const hf_diff
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
      exact this.trans hmono
    have hinv_I : I_ref⁻¹ ≤ (qd d * (1 + lamc d)) ^ (d - 1) := by
      rw [inv_le_comm₀ hI_ref_pos (by positivity), ← inv_pow]
      exact hI_ref_lo
    calc |I_act - I_ref| / I_ref
        = I_ref⁻¹ * |I_act - I_ref| := by rw [div_eq_inv_mul]
      _ ≤ (qd d * (1 + lamc d)) ^ (d - 1) *
            (((d - 1 : ℕ) : ℝ) * (2 / qd d) ^ (d - 1) * (2 / qd d ^ 2 * ε)) :=
          mul_le_mul hinv_I hI_diff (abs_nonneg _) (by positivity)
      _ = Ci * ε := by dsimp only [Ci]; ring
  -- Combine `R_q * R_I * R_a`
  have hRqI : |R_q * R_I - 1| ≤ (Cq + Ci + Cq * Ci * (qd d / 2)) * ε := by
    have h1 := ratio_mul_sub_one_le hRq hRI
    have hCq0 : 0 ≤ Cq := by positivity
    have hCi0 : 0 ≤ Ci := by positivity
    have h2 : (Cq * ε) * (Ci * ε) ≤ (Cq * Ci * (qd d / 2)) * ε := by
      have : (Cq * ε) * (Ci * ε) = Cq * Ci * ε * ε := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps (by positivity)) hε0
    linarith
  have hCa0 : 0 ≤ Ca := by
    have := cs_A0_pos hd; positivity
  have hρs1 : ρ ^ s ≤ 1 := pow_le_one₀ hρ_pos.le hρ_le1
  rw [hratio_eq, show R_q * R_a * R_I = (R_q * R_I) * R_a by ring]
  have hcomb := ratio_mul_sub_one_le hRqI hRa
  have hmul : ((Cq + Ci + Cq * Ci * (qd d / 2)) * ε) * (Ca * ρ ^ s) ≤
      ((Cq + Ci + Cq * Ci * (qd d / 2)) * Ca) * ε := by
    have : ((Cq + Ci + Cq * Ci * (qd d / 2)) * ε) * (Ca * ρ ^ s) =
        ((Cq + Ci + Cq * Ci * (qd d / 2)) * Ca * ε) * ρ ^ s := by ring
    rw [this]
    have hnn : 0 ≤ (Cq + Ci + Cq * Ci * (qd d / 2)) * Ca * ε := by positivity
    calc _ ≤ ((Cq + Ci + Cq * Ci * (qd d / 2)) * Ca * ε) * 1 :=
          mul_le_mul_of_nonneg_left hρs1 hnn
      _ = ((Cq + Ci + Cq * Ci * (qd d / 2)) * Ca) * ε := by ring
  dsimp only [Cε]
  linarith

end main_sec

end J8Aux

/-- **[J8]**: product comparison on successful intervals (proof/batches.md:90-93). -/
theorem j8_proof {d : ℕ} (hd : 2 ≤ d) (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d)
    (hJ7 : J7Stmt d) : J8Stmt d := by
  open J8Aux in
  obtain ⟨_, -, hP6all⟩ := hP6
  obtain ⟨C7, hC7, hP7all⟩ := hP7
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  set ρ : ℝ := Real.sqrt (lamc d / (1 + lamc d)) with hρ_def
  set κ : ℝ := Real.log d / 2 with hκ_def
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (div_pos hl (by linarith))
  have hρ1 : ρ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]; linarith
  have hκ0 : 0 < κ := div_pos (Real.log_pos hd_gt1) zero_lt_two
  intro lamLo Cb hlo hCb
  refine ⟨1, one_pos, fun c0 hc0 _ => ⟨ρ, κ, hρ0, hρ1, hκ0, fun K => ?_⟩⟩
  -- Constants for the large-`R` regime (`R ≥ R₁`)
  set Ca : ℝ := 2 * am_A0 d * (1 + lamc d) / ρ
  set Cq : ℝ := Real.exp ((d : ℝ) / 2) * ((d : ℝ) / qd d)
  set Ci : ℝ := ((d - 1 : ℕ) : ℝ) * (2 / qd d) ^ (d - 1) * (2 / qd d ^ 2) * (qd d * (1 + lamc d)) ^ (d - 1)
  set Cε : ℝ := (Cq + Ci + Cq * Ci * (qd d / 2)) * (1 + Ca)
  set C2 : ℝ := Cε * (2 * C7)
  have hCa0 : 0 ≤ Ca := by have := cs_A0_pos hd; positivity
  have hCε0 : 0 ≤ Cε := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  set M_sum : ℝ := Ca / (1 - ρ) + C2 * (Bc c0 K : ℝ) * (1 / κ)
  set C_ge1 : ℝ := Real.exp M_sum * max (Ca / (1 - ρ)) (C2 * (Bc c0 K : ℝ))
  have hC_ge1_nn : 0 ≤ C_ge1 := by
    have : 0 ≤ max (Ca / (1 - ρ)) (C2 * (Bc c0 K : ℝ)) :=
      le_max_of_le_left (div_nonneg hCa0 (by linarith))
    positivity
  -- Uniform per-step ratio upper bound `C_step / c_min`
  set C_step : ℝ := (d : ℝ) * lamc d * (1 + lamc d) ^ d
  set c_min : ℝ := ((qd d * (1 + lamc d))⁻¹) ^ d
  have hC_step0 : 0 ≤ C_step := by positivity
  have hc_min0 : 0 < c_min := by positivity
  set C_t0 : ℝ := (C_step / c_min) * (1 + C_ge1 * (1 + 1 / κ)) + 1
  -- Threshold `R₁` ensuring `2 * C7 * exp(-(κ * R)) ≤ qd d / 2` for all `R ≥ R₁`
  set R₁ : ℕ := ⌈4 * C7 / (qd d * κ)⌉₊ + 1
  have hR₁_eps : ∀ R : ℕ, R₁ ≤ R → 2 * C7 * Real.exp (-(κ * (R : ℝ))) ≤ qd d / 2 := by
    intro R hR
    have hRpos : (0 : ℝ) < R := by
      have : 1 ≤ R := le_trans (Nat.le_add_left 1 _) hR
      exact_mod_cast this
    have h1 : 1 + κ * (R : ℝ) ≤ Real.exp (κ * (R : ℝ)) := by linarith [Real.add_one_le_exp (κ * (R : ℝ))]
    have h2 : Real.exp (-(κ * (R : ℝ))) ≤ 1 / (κ * (R : ℝ)) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have h3 : 4 * C7 / (qd d * κ) ≤ (R : ℝ) := by
      have hceil := Nat.le_ceil (4 * C7 / (qd d * κ))
      have hcast : (⌈4 * C7 / (qd d * κ)⌉₊ : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) hR
      linarith
    have h4 : 2 * C7 / (κ * (R : ℝ)) ≤ qd d / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h3
      linarith
    calc 2 * C7 * Real.exp (-(κ * (R : ℝ)))
        ≤ 2 * C7 * (1 / (κ * (R : ℝ))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * C7 / (κ * (R : ℝ)) := by ring
      _ ≤ qd d / 2 := h4
  -- Small-`R` constant (`R < R₁`)
  set C_small : ℝ := ((C_step / c_min) ^ (Bc c0 K * R₁) + 1) * Real.exp (κ * (R₁ : ℝ))
  have hC_small0 : 0 ≤ C_small := by positivity
  set C_fin : ℝ := max (max C_ge1 C_t0) C_small
  have hC_fin0 : 0 ≤ C_fin := le_trans hC_small0 (le_max_right _ _)
  refine ⟨C_fin, hC_fin0, ?_⟩
  intro V _ _ G _ hdeg lam O W a₀ x hRow θ hθ t₀ t₁ ht₀₁ ht₁ hlen_bd u hu hchk σ hσ
  set R := Rsc G d c0 W x
  have hR1 : 1 ≤ R := Nat.one_le_pow _ 2 (by omega)
  have hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d := fun v => by
    rcases hRow.lam_ok v with h0 | ⟨h1, h2⟩
    · rw [h0]; exact ⟨le_rfl, hl.le⟩
    · exact ⟨hlo.le.trans h1, h2⟩
  have hT0_pos : ∀ s < t₁, c_min ≤ T0Ref d G R θ a₀ x u s σ := fun s hs =>
    (T0Ref_bounds G hd hdeg hc0 hR1 hθ hRow.dart ht₁ hu σ hs).1
  have hprod_T0_pos : ∀ a b, a ≤ b → b ≤ t₁ →
      0 < ∏ s ∈ Ico a b, T0Ref d G R θ a₀ x u s σ := fun a b _ hb =>
    Finset.prod_pos fun s hs => lt_of_lt_of_le hc_min0 (hT0_pos s (by
      have := (Finset.mem_Ico.1 hs).2; omega))
  -- Split on `R < R₁` vs `R₁ ≤ R`
  by_cases hRsmall : R < R₁
  · -- Small-`R` case: use uniform step bounds and `R * exp(-(κ * R)) ≥ exp(-(κ * R₁))`
    have hratio_le : ∀ s ∈ Ico t₀ t₁,
        (-stepF G d lam R θ a₀ x u s σ) / T0Ref d G R θ a₀ x u s σ ≤ C_step / c_min := by
      intro s hs
      have hst : s < t₁ := (Finset.mem_Ico.1 hs).2
      have hst_bd := neg_stepF_bounds G hd hdeg hc0 hR1 hθ hlam hRow.dart ht₁ hu σ hst
      have hT := hT0_pos s hst
      exact div_le_div₀ hC_step0 hst_bd.2 hc_min0 hT
    have hprod_le : ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) ≤
        (C_step / c_min) ^ (t₁ - t₀) * ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by
      have hpos := hprod_T0_pos t₀ t₁ ht₀₁ le_rfl
      rw [← div_le_iff₀ hpos, ← Finset.prod_div_distrib]
      calc ∏ s ∈ Ico t₀ t₁, ((-stepF G d lam R θ a₀ x u s σ) / T0Ref d G R θ a₀ x u s σ)
          ≤ ∏ _s ∈ Ico t₀ t₁, (C_step / c_min) := Finset.prod_le_prod₀
            (fun s hs => div_nonneg (neg_stepF_bounds G hd hdeg hc0 hR1 hθ hlam hRow.dart ht₁ hu σ
              (Finset.mem_Ico.1 hs).2).1 (lt_of_lt_of_le hc_min0 (hT0_pos s (Finset.mem_Ico.1 hs).2)).le)
            hratio_le
        _ = (C_step / c_min) ^ (t₁ - t₀) := by rw [Finset.prod_const, Nat.card_Ico]
    have hCsc_ge1 : 1 ≤ C_step / c_min := by
      rw [one_le_div hc_min0]
      have h1 : c_min ≤ 1 := pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (one_lt_qd_mul_one_add_lamc hd).le)
      have h2 : 1 ≤ C_step := by
        have h1l : (1 : ℝ) ≤ 1 + lamc d := by linarith
        have hpow : (1 : ℝ) ≤ (1 + lamc d) ^ d := one_le_pow₀ h1l
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        -- `d * λ_c = 1 / q^{d+1} ≥ 1`
        have hdl : 1 ≤ (d : ℝ) * lamc d := by
          have := d_mul_lamc_mul_qd_pow hd
          have hqp : qd d ^ (d + 1) ≤ 1 := pow_le_one₀ hq.le (qd_lt_one hd).le
          nlinarith [pow_pos hq (d + 1)]
        nlinarith
      linarith
    have hpow_bd : (C_step / c_min) ^ (t₁ - t₀) ≤ (C_step / c_min) ^ (Bc c0 K * R₁) :=
      pow_le_pow_right₀ hCsc_ge1 (hlen_bd.trans (Nat.mul_le_mul_left _ hRsmall.le))
    have hprod_nn : 0 ≤ ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) :=
      Finset.prod_nonneg fun s hs => (neg_stepF_bounds G hd hdeg hc0 hR1 hθ hlam hRow.dart ht₁ hu σ
        (Finset.mem_Ico.1 hs).2).1
    have hpos := hprod_T0_pos t₀ t₁ ht₀₁ le_rfl
    have hRe_ge : Real.exp (-(κ * (R₁ : ℝ))) ≤ (R : ℝ) * Real.exp (-(κ * (R : ℝ))) := by
      have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      have h2 : Real.exp (-(κ * (R₁ : ℝ))) ≤ Real.exp (-(κ * (R : ℝ))) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hRsmall.le) hκ0.le))
      exact h2.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1)
    have hscale : ((C_step / c_min) ^ (Bc c0 K * R₁) + 1) ≤
        C_small * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) := by
      have h1 : 1 ≤ Real.exp (κ * (R₁ : ℝ)) * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) := by
        calc (1 : ℝ) = Real.exp (κ * (R₁ : ℝ)) * Real.exp (-(κ * (R₁ : ℝ))) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ Real.exp (κ * (R₁ : ℝ)) * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) :=
              mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hρ0.le t₀]) (Real.exp_pos _).le
      dsimp only [C_small]
      have : ((C_step / c_min) ^ (Bc c0 K * R₁) + 1) * Real.exp (κ * (R₁ : ℝ)) *
          (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) =
          ((C_step / c_min) ^ (Bc c0 K * R₁) + 1) *
            (Real.exp (κ * (R₁ : ℝ)) * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ))))) := by ring
      rw [this]
      exact le_mul_of_one_le_right (by positivity) h1
    have hdiff_le : |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) -
          ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ| ≤
        ((C_step / c_min) ^ (Bc c0 K * R₁) + 1) * ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by
      have h1 : |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ| ≤
          ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) +
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by
        rw [abs_le]; constructor <;> linarith
      have h2 : ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) ≤
          (C_step / c_min) ^ (Bc c0 K * R₁) * ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ :=
        hprod_le.trans (mul_le_mul_of_nonneg_right hpow_bd hpos.le)
      linarith
    refine hdiff_le.trans ?_
    refine mul_le_mul_of_nonneg_right (hscale.trans ?_) hpos.le
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · -- Large-`R` case (`R₁ ≤ R`)
    have hRge : R₁ ≤ R := Nat.le_of_not_lt hRsmall
    have heps := hR₁_eps R hRge
    -- Helper proving the `C_ge1` bound on any subinterval `[a, t₁)` with `1 ≤ a ≤ t₁` and `t₁ - a ≤ Bc * R`
    have hge1 : ∀ a : ℕ, 1 ≤ a → a ≤ t₁ → t₁ - a ≤ Bc c0 K * R →
        |∏ s ∈ Ico a t₁, (-stepF G d lam R θ a₀ x u s σ) -
            ∏ s ∈ Ico a t₁, T0Ref d G R θ a₀ x u s σ| ≤
          C_ge1 * (ρ ^ a + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            ∏ s ∈ Ico a t₁, T0Ref d G R θ a₀ x u s σ := by
      intro a ha1 hat1 hlen_a
      have hpos := hprod_T0_pos a t₁ hat1 le_rfl
      have hfac : ∏ s ∈ Ico a t₁, (-stepF G d lam R θ a₀ x u s σ) -
            ∏ s ∈ Ico a t₁, T0Ref d G R θ a₀ x u s σ =
          (∏ s ∈ Ico a t₁, ((-stepF G d lam R θ a₀ x u s σ) / T0Ref d G R θ a₀ x u s σ) - 1) *
            ∏ s ∈ Ico a t₁, T0Ref d G R θ a₀ x u s σ := by
        rw [Finset.prod_div_distrib, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
      rw [hfac, abs_mul, abs_of_pos hpos]
      refine mul_le_mul_of_nonneg_right ?_ hpos.le
      set δ : ℕ → ℝ := fun s => Ca * ρ ^ s + C2 * Real.exp (-(κ * (R : ℝ)))
      have hδ_each : ∀ s ∈ Ico a t₁, 0 ≤ δ s ∧
          |(-stepF G d lam R θ a₀ x u s σ) / T0Ref d G R θ a₀ x u s σ - 1| ≤ δ s := by
        intro s hs
        obtain ⟨hsa, hst⟩ := Finset.mem_Ico.1 hs
        refine ⟨by positivity, ?_⟩
        have hst_r := step_ratio_bound G hd hdeg hC7 (hP6all V G hdeg).1 (hP7all V G hdeg)
          hc0 hR1 hθ hlam hRow.crit hRow.dart ht₁ hu hchk hσ heps (by omega) hst
        change |(-stepF G d lam R θ a₀ x u s σ) / T0Ref d G R θ a₀ x u s σ - 1| ≤
            Ca * ρ ^ s + Cε * (2 * C7 * Real.exp (-(κ * (R : ℝ)))) at hst_r
        have hC2_eq : Cε * (2 * C7 * Real.exp (-(κ * (R : ℝ)))) =
            C2 * Real.exp (-(κ * (R : ℝ))) := by dsimp only [C2]; ring
        dsimp only [δ]
        rwa [← hC2_eq]
      have hsum_bd : ∑ s ∈ Ico a t₁, δ s ≤
          (Ca / (1 - ρ)) * ρ ^ a + (C2 * (Bc c0 K : ℝ)) * ((R : ℝ) * Real.exp (-(κ * (R : ℝ)))) := by
        dsimp only [δ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have h1 : Ca * ∑ s ∈ Ico a t₁, ρ ^ s ≤ Ca * (ρ ^ a / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (geom_tail_sum_le hρ0.le hρ1 hat1) hCa0
        have h2 : ((t₁ - a : ℕ) : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by exact_mod_cast hlen_a
        have h3 : ((t₁ - a : ℕ) : ℝ) * (C2 * Real.exp (-(κ * (R : ℝ)))) ≤
            ((Bc c0 K : ℝ) * (R : ℝ)) * (C2 * Real.exp (-(κ * (R : ℝ)))) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        have h4 : Ca * (ρ ^ a / (1 - ρ)) = (Ca / (1 - ρ)) * ρ ^ a := by ring
        have h5 : ((Bc c0 K : ℝ) * (R : ℝ)) * (C2 * Real.exp (-(κ * (R : ℝ)))) =
            (C2 * (Bc c0 K : ℝ)) * ((R : ℝ) * Real.exp (-(κ * (R : ℝ)))) := by ring
        exact add_le_add (h1.trans_eq h4) (h3.trans_eq h5)
      have hsum_M : ∑ s ∈ Ico a t₁, δ s ≤ M_sum := by
        have hρa : ρ ^ a ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
        have hRe := R_mul_exp_neg_le hκ0 (Nat.cast_nonneg R)
        have h1 : (Ca / (1 - ρ)) * ρ ^ a ≤ Ca / (1 - ρ) :=
          mul_le_of_le_one_right (div_nonneg hCa0 (sub_nonneg.2 hρ1.le)) hρa
        have h2 : (C2 * (Bc c0 K : ℝ)) * ((R : ℝ) * Real.exp (-(κ * (R : ℝ)))) ≤
            C2 * (Bc c0 K : ℝ) * (1 / κ) :=
          mul_le_mul_of_nonneg_left hRe (by positivity)
        exact hsum_bd.trans (add_le_add h1 h2)
      have hsum_nn : 0 ≤ ∑ s ∈ Ico a t₁, δ s := Finset.sum_nonneg fun s hs => (hδ_each s hs).1
      calc |∏ s ∈ Ico a t₁, ((-stepF G d lam R θ a₀ x u s σ) / T0Ref d G R θ a₀ x u s σ) - 1|
          ≤ Real.exp (∑ s ∈ Ico a t₁, δ s) - 1 := prod_ratio_diff_le (Ico a t₁) _ δ hδ_each
        _ ≤ Real.exp M_sum * ∑ s ∈ Ico a t₁, δ s := exp_sub_one_le_mul hsum_nn hsum_M
        _ ≤ Real.exp M_sum * ((Ca / (1 - ρ)) * ρ ^ a +
              (C2 * (Bc c0 K : ℝ)) * ((R : ℝ) * Real.exp (-(κ * (R : ℝ))))) :=
            mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos _).le
        _ ≤ C_ge1 * (ρ ^ a + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) := by
            dsimp only [C_ge1]
            rw [mul_assoc (Real.exp M_sum)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have h1 := le_max_left (Ca / (1 - ρ)) (C2 * (Bc c0 K : ℝ))
            have h2 := le_max_right (Ca / (1 - ρ)) (C2 * (Bc c0 K : ℝ))
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ0.le a))
              (mul_le_mul_of_nonneg_right h2
                (mul_nonneg (Nat.cast_nonneg R) (Real.exp_pos (-(κ * (R : ℝ)))).le))
    cases t₀ with
    | zero =>
      cases t₁ with
      | zero =>
        simp only [Ico_self, prod_empty, sub_self, abs_zero, mul_one]
        exact mul_nonneg hC_fin0
          (add_nonneg (pow_nonneg hρ0.le 0) (mul_nonneg (Nat.cast_nonneg R) (Real.exp_pos _).le))
      | succ t1' =>
        have hpos_full := hprod_T0_pos 0 (t1' + 1) (Nat.zero_le _) le_rfl
        have hpos_tail := hprod_T0_pos 1 (t1' + 1) (by omega) le_rfl
        have htail := hge1 1 le_rfl (by omega) (by omega)
        have htail_le : ∏ s ∈ Ico 1 (t1' + 1), (-stepF G d lam R θ a₀ x u s σ) ≤
            (1 + C_ge1 * (1 + 1 / κ)) * ∏ s ∈ Ico 1 (t1' + 1), T0Ref d G R θ a₀ x u s σ := by
          have h1 := (abs_le.1 htail).2
          have hRe := R_mul_exp_neg_le hκ0 (Nat.cast_nonneg R)
          have hρ_1 : ρ ^ 1 ≤ 1 := by simp [hρ1.le]
          have h2 : C_ge1 * (ρ ^ 1 + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) ≤ C_ge1 * (1 + 1 / κ) :=
            mul_le_mul_of_nonneg_left (add_le_add hρ_1 hRe) hC_ge1_nn
          have h3 := mul_le_mul_of_nonneg_right h2 hpos_tail.le
          linarith only [h1, h3]
        have hs0_bd := neg_stepF_bounds G hd hdeg hc0 hR1 hθ hlam hRow.dart ht₁ hu σ (Nat.zero_lt_succ t1')
        have hT0_0 := hT0_pos 0 (Nat.zero_lt_succ t1')
        have hs0_ratio : -stepF G d lam R θ a₀ x u 0 σ ≤ (C_step / c_min) * T0Ref d G R θ a₀ x u 0 σ := by
          calc -stepF G d lam R θ a₀ x u 0 σ ≤ C_step := hs0_bd.2
            _ = (C_step / c_min) * c_min := by field_simp
            _ ≤ (C_step / c_min) * T0Ref d G R θ a₀ x u 0 σ :=
                mul_le_mul_of_nonneg_left hT0_0 (div_nonneg hC_step0 hc_min0.le)
        have hIco : (Ico 0 (t1' + 1)).erase 0 = Ico 1 (t1' + 1) := by
          ext s; simp only [mem_erase, mem_Ico]; omega
        have hsplit1 : ∏ s ∈ Ico 0 (t1' + 1), (-stepF G d lam R θ a₀ x u s σ) =
            (-stepF G d lam R θ a₀ x u 0 σ) * ∏ s ∈ Ico 1 (t1' + 1), (-stepF G d lam R θ a₀ x u s σ) := by
          rw [← hIco]
          exact (Finset.mul_prod_erase (Ico 0 (t1' + 1)) _ (Finset.mem_Ico.2 ⟨le_rfl, Nat.zero_lt_succ t1'⟩)).symm
        have hsplit2 : ∏ s ∈ Ico 0 (t1' + 1), T0Ref d G R θ a₀ x u s σ =
            T0Ref d G R θ a₀ x u 0 σ * ∏ s ∈ Ico 1 (t1' + 1), T0Ref d G R θ a₀ x u s σ := by
          rw [← hIco]
          exact (Finset.mul_prod_erase (Ico 0 (t1' + 1)) _ (Finset.mem_Ico.2 ⟨le_rfl, Nat.zero_lt_succ t1'⟩)).symm
        have hprod_nn : 0 ≤ ∏ s ∈ Ico 1 (t1' + 1), (-stepF G d lam R θ a₀ x u s σ) :=
          Finset.prod_nonneg fun s hs => (neg_stepF_bounds G hd hdeg hc0 hR1 hθ hlam hRow.dart ht₁ hu σ
            (Finset.mem_Ico.1 hs).2).1
        have hfull_le : ∏ s ∈ Ico 0 (t1' + 1), (-stepF G d lam R θ a₀ x u s σ) ≤
            ((C_step / c_min) * (1 + C_ge1 * (1 + 1 / κ))) *
              ∏ s ∈ Ico 0 (t1' + 1), T0Ref d G R θ a₀ x u s σ := by
          rw [hsplit1, hsplit2]
          calc (-stepF G d lam R θ a₀ x u 0 σ) * ∏ s ∈ Ico 1 (t1' + 1), (-stepF G d lam R θ a₀ x u s σ)
              ≤ ((C_step / c_min) * T0Ref d G R θ a₀ x u 0 σ) *
                  ((1 + C_ge1 * (1 + 1 / κ)) * ∏ s ∈ Ico 1 (t1' + 1), T0Ref d G R θ a₀ x u s σ) :=
                mul_le_mul hs0_ratio htail_le hprod_nn (mul_nonneg (div_nonneg hC_step0 hc_min0.le)
                  (lt_of_lt_of_le hc_min0 hT0_0).le)
            _ = _ := by ring
        have hfull_nn : 0 ≤ ∏ s ∈ Ico 0 (t1' + 1), (-stepF G d lam R θ a₀ x u s σ) :=
          mul_nonneg hs0_bd.1 hprod_nn |> fun h => by rwa [← hsplit1] at h
        have hA_nn : 0 ≤ (C_step / c_min) * (1 + C_ge1 * (1 + 1 / κ)) :=
          mul_nonneg (div_nonneg hC_step0 hc_min0.le)
            (add_nonneg zero_le_one (mul_nonneg hC_ge1_nn
              (add_nonneg zero_le_one (div_nonneg zero_le_one hκ0.le))))
        have hAP_nn : 0 ≤ ((C_step / c_min) * (1 + C_ge1 * (1 + 1 / κ))) *
            ∏ s ∈ Ico 0 (t1' + 1), T0Ref d G R θ a₀ x u s σ :=
          mul_nonneg hA_nn hpos_full.le
        have hdiff_le : |∏ s ∈ Ico 0 (t1' + 1), (-stepF G d lam R θ a₀ x u s σ) -
              ∏ s ∈ Ico 0 (t1' + 1), T0Ref d G R θ a₀ x u s σ| ≤
            C_t0 * ∏ s ∈ Ico 0 (t1' + 1), T0Ref d G R θ a₀ x u s σ := by
          dsimp only [C_t0]
          rw [abs_le]; constructor <;> linarith only [hfull_le, hfull_nn, hpos_full, hAP_nn]
        refine hdiff_le.trans ?_
        have h1le : 1 ≤ ρ ^ 0 + (R : ℝ) * Real.exp (-(κ * (R : ℝ))) := by
          rw [pow_zero]
          exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg R) (Real.exp_pos _).le)
        have hC_t0_le : C_t0 ≤ C_fin := le_trans (le_max_right _ _) (le_max_left _ _)
        have hC_t0_nn : 0 ≤ C_t0 := add_nonneg hA_nn zero_le_one
        calc C_t0 * ∏ s ∈ Ico 0 (t1' + 1), T0Ref d G R θ a₀ x u s σ
            ≤ C_fin * (ρ ^ 0 + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
                ∏ s ∈ Ico 0 (t1' + 1), T0Ref d G R θ a₀ x u s σ :=
              mul_le_mul_of_nonneg_right
                (hC_t0_le.trans (le_mul_of_one_le_right (le_trans hC_t0_nn hC_t0_le) h1le))
                hpos_full.le
    | succ t0' =>
      have hbd := hge1 (t0' + 1) (by omega) ht₀₁ hlen_bd
      refine hbd.trans ?_
      have hpos := hprod_T0_pos (t0' + 1) t₁ ht₀₁ le_rfl
      have hC_le : C_ge1 ≤ C_fin := le_trans (le_max_left _ _) (le_max_left _ _)
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le
          (add_nonneg (pow_nonneg hρ0.le _) (mul_nonneg (Nat.cast_nonneg R) (Real.exp_pos _).le)))
        hpos.le

end CritFPTAS.SCBatches.N

#print axioms CritFPTAS.SCBatches.N.j8_proof
