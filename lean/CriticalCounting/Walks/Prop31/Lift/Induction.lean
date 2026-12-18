import CriticalCounting.Walks.Prop31.Lift.PerturbM
import CriticalCounting.Walks.Prop31.Lift.Shift
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Walks Prop 3.1, lane L6: the induction (eq:induction) from Proposition 6.1 (blueprint B2 §5)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 497–521):

> Use the tree of internally legal prefixes [...] **Proposition 6.1 (One added word).** If
> (eq:trial) holds on `ℋ_s` for all directed starts and priors of cost `≤ V + 100P`, then
> `𝔼 Σ_{j<σ} ∫ ‖(Ỹ^{D ∪ D_χ}_{π_j} − Ỹ^D_{π_j}) u‖² dχ ≤ P ‖u‖²` (eq:one) [...]
> *Proof of Lemma 4.1 from Proposition 6.1.* Induct on `q = 1, …, R`:
> `c_q² 𝔼 Σ_{j<σ} Σ_{|Q|=q} 𝔼_Q |∂_Q Y^D_{π_j}(∅)|² ≤ α² P / q²`  (eq:induction)
> for all priors of cost `≤ 1000(R − q + 2)P`. (eq:diag) with `b_k = αP^{1/2}/k` gives (eq:trial)
> on `ℋ_{q−1}` [...]; the empty input in (eq:blocks) gives (eq:mixed) [...]

Blueprint B2 §5: Definition (Trial), Proposition 6.1 (exact interface), S6.12 (induction),
S6.13 (root perturbation at order `R`).

## The abstract setting (`Sys`)

To keep the graph out of the induction, the data of B2 O2–O4, O10 are abstracted:
`ρ` (word laws on their supports), `Dw` (erasure sets `D_j(ω)`), for each directed start `st` a
finite prefix tree `tree st` with weights `P st p ≥ 0` and a root (weight `1`), the angle
functional `Ang st p E` (angle at the last vertex of `p` with the vacancy set `E`), admissibility
`Adm st D` (upward closed), and the cost predicate `Cst D c` ("`b(D) ≤ c`": monotone in `c`,
subadditive under unions, `Cst ∅ 0`, `Cst (D_j(ω)) S`). The angle multiplier is
`Y^D_p(a) = Ang st p (D ∪ U(a))` (`Sys.Y`, O10). The concrete instance is in `Inst.lean`.

## Main statements

* `Sys.Trial` (eq:trial), `Sys.oneWord` (the left side of (eq:one)), `Sys.Prop61At`
  (Proposition 6.1 for one instance and given exponents, B2 §5 verbatim, with
  `α₀(β) = (β/L)^{C_α}`, the weakest admissible threshold).
* `Sys.trial_of_ind` (S6.12 Step 1), `Sys.ind_of_oneWord` (S6.12),
  `Sys.ind_of_prop61` (S6.12 from Prop 6.1), `Sys.root_perturb` (S6.13).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function

namespace CriticalCounting.Walks.Prop31.Lift

open Asg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] {V : Type*} [DecidableEq V]

/-- The abstract data of paper §6 (B2 O2–O4, O10). -/
structure Sys (Ω : ι → Type*) (V : Type*) (St Pr : Type*) where
  /-- word laws `ρ_j` (on their supports) -/
  ρ : ∀ j, Ω j → ℝ
  /-- erasure sets `D_j(ω)` -/
  Dw : ∀ j, Ω j → Finset V
  /-- the prefix tree of a directed start -/
  tree : St → Finset Pr
  /-- prefix weights `P(p) = d^{-t}` -/
  P : St → Pr → ℝ
  /-- the root prefix -/
  root : St → Pr
  /-- angle at the last vertex of a prefix, given the vacancy set -/
  Ang : St → Pr → Finset V → ℝ
  /-- admissible priors of a directed start -/
  Adm : St → Finset V → Prop
  /-- the cost bound `b(D) ≤ c` -/
  Cst : Finset V → ℝ → Prop

namespace Sys

variable {St Pr : Type*} (A : Sys Ω V St Pr)

/-- The angle multiplier `Y^D_p(a) = Ang st p (D ∪ U(a))` (B2 O10). -/
def Y (st : St) (p : Pr) (D : Finset V) : Asg Ω → ℂ :=
  priorFn A.Dw (fun E => (A.Ang st p E : ℂ)) D

/-- Standing hypotheses on the abstract data. -/
structure Good (S : ℝ) : Prop where
  ρ_pos : ∀ j ω, 0 < A.ρ j ω
  P_nonneg : ∀ st, ∀ p ∈ A.tree st, 0 ≤ A.P st p
  root_mem : ∀ st, A.root st ∈ A.tree st
  P_root : ∀ st, A.P st (A.root st) = 1
  adm_mono : ∀ st D D', A.Adm st D → D ⊆ D' → A.Adm st D'
  cst_mono : ∀ D c c', A.Cst D c → c ≤ c' → A.Cst D c'
  cst_union : ∀ D D' c c', A.Cst D c → A.Cst D' c' → A.Cst (D ∪ D') (c + c')
  cst_empty : A.Cst ∅ 0
  cst_word : ∀ j ω, A.Cst (A.Dw j ω) S
  S_nonneg : 0 ≤ S

/-- The budget `V_q = 1000 (R − q + 2) S` of (eq:induction). -/
def Vq (R : ℕ) (S : ℝ) (q : ℕ) : ℝ := 1000 * ((R : ℝ) - q + 2) * S

/-- **(eq:trial)** `Trial(s, V, β)` (B2 §5): for both signs, every directed start and every
admissible prior of cost `≤ V + 100 S`, `Σ_p P(p) ‖(Ỹ^{D,σ}_p − Y^D_p) u‖² ≤ β² ‖u‖²` on `ℋ_s`. -/
def Trial (α S : ℝ) (s : ℕ) (Vb β : ℝ) : Prop :=
  ∀ (σ : Sgn) (st : St) (D : Finset V), A.Adm st D → A.Cst D (Vb + 100 * S) →
    ∀ u : Asg Ω → ℂ,
      ∑ p ∈ A.tree st, A.P st p *
          nrm2 A.ρ s (fun a => lift A.ρ α s σ (A.Y st p D) u a - mulF (A.Y st p D) u a)
        ≤ β ^ 2 * nrm2 A.ρ s u

/-- The left side of **(eq:one)**:
`Σ_p P(p) Σ_j Σ_ω ρ_j(ω) ‖(Ỹ^{D ∪ D_j(ω),σ}_p − Ỹ^{D,σ}_p) u‖²` on `ℋ_s`. -/
def oneWord (α : ℝ) (s : ℕ) (σ : Sgn) (st : St) (D : Finset V) (u : Asg Ω → ℂ) : ℝ :=
  ∑ p ∈ A.tree st, A.P st p * ∑ j, ∑ ω, A.ρ j ω *
    nrm2 A.ρ s (fun a => lift A.ρ α s σ (A.Y st p (D ∪ A.Dw j ω)) u a
      - lift A.ρ α s σ (A.Y st p D) u a)

/-- **Proposition 6.1** for one instance (B2 §5, exact statement), with exponents
`C₁, C_β, C_α` and threshold `α₀(β) = (β/L)^{C_α}`. -/
def Prop61At (S : ℝ) (R : ℕ) (L : ℝ) (C₁ Cβ Cα : ℕ) : Prop :=
  ∀ s, s ≤ R → ∀ Vb : ℝ, S ≤ Vb → Vb ≤ 2000 * ((R : ℝ) + 2) * S →
    ∀ β : ℝ, 0 < β → β ≤ (L ^ Cβ)⁻¹ → ∀ α : ℝ, 0 < α → α ≤ (β / L) ^ Cα →
      A.Trial α S s Vb β → ∀ st D, A.Adm st D → A.Cst D Vb →
        ∀ σ u, A.oneWord α s σ st D u ≤ L ^ C₁ * nrm2 A.ρ s u

/-- The left side of **(eq:induction)** at order `q`. -/
def indSum (α : ℝ) (q : ℕ) (st : St) (D : Finset V) : ℝ :=
  cK α q ^ 2 * ∑ p ∈ A.tree st, A.P st p *
    ∑ a ∈ univ.filter (fun a : Asg Ω => sz a = q), wt A.ρ a * ‖mdiff (A.Y st p D) emp a‖ ^ 2

variable {A}

/-! ### Costs of assignments -/

lemma Good.cst_biUnion {S : ℝ} (hA : A.Good S) (T : Finset ι) (g : ι → Finset V) (c : ι → ℝ)
    (h : ∀ j ∈ T, A.Cst (g j) (c j)) : A.Cst (T.biUnion g) (∑ j ∈ T, c j) := by
  induction T using Finset.induction_on with
  | empty => simpa using hA.cst_empty
  | insert j T hj ih =>
    rw [biUnion_insert, sum_insert hj]
    exact hA.cst_union _ _ _ _ (h j (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

/-- `b(U(a)) ≤ |T(a)| S`. -/
lemma Good.cst_U {S : ℝ} (hA : A.Good S) (a : Asg Ω) : A.Cst (U A.Dw a) (sz a * S) := by
  have := hA.cst_biUnion univ (fun j => (a j).elim ∅ (A.Dw j))
    (fun j => if (a j).isSome then S else 0) (fun j _ => by
      rcases h : a j with _ | ω
      · simpa using hA.cst_empty
      · simpa using hA.cst_word j ω)
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at this
  exact this

/-! ### Harmonic sums -/

lemma sum_inv_le_log {n R : ℕ} (h : n ≤ R) :
    ∑ k ∈ Icc 1 n, ((k : ℝ))⁻¹ ≤ 1 + Real.log R := by
  have e : ∑ k ∈ Icc 1 n, ((k : ℝ))⁻¹ = (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [e]
  refine (harmonic_le_one_add_log n).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.log_zero, add_zero, le_add_iff_nonneg_right]
    exact Real.log_natCast_nonneg R
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) ≤ R := by exact_mod_cast h
    linarith [Real.log_le_log (by assumption) this]

lemma sum_bk_le {α K β : ℝ} (hα : 0 < α) (_hK : 0 ≤ K) {R n : ℕ} (hn : n ≤ R)
    (hαβ : α * √K * (1 + Real.log R) ≤ β) :
    0 ≤ ∑ k ∈ Icc 1 n, α * √K / k ∧ ∑ k ∈ Icc 1 n, α * √K / k ≤ β := by
  have e : ∑ k ∈ Icc 1 n, α * √K / k = α * √K * ∑ k ∈ Icc 1 n, ((k : ℝ))⁻¹ := by
    rw [mul_sum]; rfl
  have h0 : 0 ≤ α * √K := mul_nonneg hα.le (Real.sqrt_nonneg _)
  refine ⟨sum_nonneg fun k _ => div_nonneg h0 (Nat.cast_nonneg _), ?_⟩
  rw [e]
  exact (mul_le_mul_of_nonneg_left (sum_inv_le_log hn) h0).trans hαβ

/-! ### S6.12 Step 1: (eq:diag) from the induction hypothesis gives (eq:trial) -/

/-- (eq:diag) at `a` for the family `Y^D_p` from `Ind(k, st, D ∪ U(a))`. -/
lemma diag_from_ind {S α : ℝ} (hA : A.Good S) {st : St} {D : Finset V} (a : Asg Ω) (k : ℕ)
    {B : ℝ} (hind : A.indSum α k st (D ∪ U A.Dw a) ≤ B) :
    cK α k ^ 2 * ∑ p ∈ A.tree st, A.P st p *
        ∑ a' ∈ (sups a).filter (fun a' => sz a' = sz a + k),
          wt A.ρ a' * ‖mdiff (A.Y st p D) a a'‖ ^ 2 ≤ B * wt A.ρ a := by
  calc cK α k ^ 2 * ∑ p ∈ A.tree st, A.P st p *
        ∑ a' ∈ (sups a).filter (fun a' => sz a' = sz a + k),
          wt A.ρ a' * ‖mdiff (A.Y st p D) a a'‖ ^ 2
      ≤ cK α k ^ 2 * ∑ p ∈ A.tree st, A.P st p * (wt A.ρ a *
          ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k),
            wt A.ρ e * ‖mdiff (A.Y st p (D ∪ U A.Dw a)) emp e‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (sum_sups_priorFn_le A.ρ hA.ρ_pos A.Dw _ D a k) (hA.P_nonneg st p hp)
    _ = A.indSum α k st (D ∪ U A.Dw a) * wt A.ρ a := by
        rw [indSum, mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun p _ => ?_
        ring
    _ ≤ B * wt A.ρ a := mul_le_mul_of_nonneg_right hind (wt_pos hA.ρ_pos a).le

/-- **S6.12, Step 1**: (eq:induction) below `q` gives `Trial(q − 1, V_q, β)`. -/
theorem trial_of_ind {S α β K : ℝ} (hA : A.Good S) (hα : 0 < α) (hK : 0 ≤ K) {R q : ℕ}
    (hqR : q ≤ R) (hαβ : α * √K * (1 + Real.log R) ≤ β)
    (ih : ∀ k, 1 ≤ k → k < q → ∀ st D, A.Adm st D → A.Cst D (Vq R S k) →
      A.indSum α k st D ≤ α ^ 2 * K / k ^ 2) :
    A.Trial α S (q - 1) (Vq R S q) β := by
  intro σ st D hD hc u
  have hb : ∀ k : ℕ, 0 ≤ α * √K / (k : ℝ) := fun k =>
    div_nonneg (mul_nonneg hα.le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have H : DiagH A.ρ α (q - 1) (A.tree st) (A.P st) (fun p => A.Y st p D)
      (fun k => α * √K / k) := by
    intro a ha k hk1 hks
    have hcost : A.Cst (D ∪ U A.Dw a) (Vq R S k) := by
      refine hA.cst_mono _ _ _ (hA.cst_union _ _ _ _ hc (hA.cst_U a)) ?_
      unfold Vq
      have hS := hA.S_nonneg
      have h1 : ((sz a : ℕ) : ℝ) + k + 1 ≤ q := by exact_mod_cast (by omega : sz a + k + 1 ≤ q)
      nlinarith
    have := diag_from_ind hA a k (ih k hk1 (by omega) st _ (hA.adm_mono _ _ _ hD subset_union_left)
      hcost)
    refine this.trans (le_of_eq ?_)
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [div_pow, mul_pow, Real.sq_sqrt hK]
  have h := diag_perturb hA.ρ_pos hα (A.tree st) (A.P st) (hA.P_nonneg st)
    (fun p => A.Y st p D) _ hb H σ u
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (nrm2_nonneg hA.ρ_pos _ u))
  obtain ⟨h0, h1⟩ := sum_bk_le hα hK (n := q - 1) (by omega) hαβ
  exact pow_le_pow_left₀ h0 h1 2

/-! ### S6.12 Steps 2–3: reading off the one-word bound -/

/-- `‖e_∅‖² = 1`. -/
lemma nrm2_eEmp (ρ : ∀ j, Ω j → ℝ) (s : ℕ) : nrm2 ρ s (eEmp : Asg Ω → ℂ) = 1 := by
  rw [nrm2, sum_eq_single emp]
  · simp [eEmp]
  · intro b _ hb; simp [eEmp, hb]
  · intro h; exact absurd (mem_As.mpr (by simp)) h

/-- **S6.12 Step 3**: `q c_{q−1}² Σ_p P(p) Σ_{|b| = q} π(b) |∂_b Y^D_p(∅)|² ≤ (left side of (eq:one))`
for `σ = +`, `u = e_∅`, `s = q − 1`. -/
theorem read_off {S α : ℝ} (hA : A.Good S) (q : ℕ) (hq : 1 ≤ q) (st : St) (D : Finset V) :
    (q : ℝ) * cK α (q - 1) ^ 2 * ∑ p ∈ A.tree st, A.P st p *
        ∑ b ∈ univ.filter (fun b : Asg Ω => sz b = q), wt A.ρ b * ‖mdiff (A.Y st p D) emp b‖ ^ 2
      ≤ A.oneWord α (q - 1) .plus st D eEmp := by
  rw [oneWord, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hP := hA.P_nonneg st p hp
  have e : ∑ b ∈ univ.filter (fun b : Asg Ω => sz b = q),
      wt A.ρ b * (cK α (q - 1) ^ 2 * ‖mdiff (A.Y st p D) emp b‖ ^ 2)
      = cK α (q - 1) ^ 2 * ∑ b ∈ univ.filter (fun b : Asg Ω => sz b = q),
        wt A.ρ b * ‖mdiff (A.Y st p D) emp b‖ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  rw [show (q : ℝ) * cK α (q - 1) ^ 2 * (A.P st p * ∑ b ∈ univ.filter (fun b : Asg Ω => sz b = q),
      wt A.ρ b * ‖mdiff (A.Y st p D) emp b‖ ^ 2) = A.P st p * ((q : ℝ) *
      ∑ b ∈ univ.filter (fun b : Asg Ω => sz b = q),
        wt A.ρ b * (cK α (q - 1) ^ 2 * ‖mdiff (A.Y st p D) emp b‖ ^ 2)) by rw [e]; ring]
  refine mul_le_mul_of_nonneg_left ?_ hP
  rw [← sum_add_word A.ρ q (fun b => cK α (q - 1) ^ 2 * ‖mdiff (A.Y st p D) emp b‖ ^ 2)]
  refine sum_le_sum fun j _ => sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left ?_ (hA.ρ_pos j ω).le
  -- the components `a` with `|a| = q − 1`, `j ∉ T(a)`
  rw [nrm2]
  have hsub : univ.filter (fun a : Asg Ω => sz a + 1 = q ∧ a j = none) ⊆ As (q - 1) := by
    intro a ha; simp only [mem_filter, mem_univ, true_and] at ha; rw [mem_As]; omega
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
    mul_nonneg (wt_pos hA.ρ_pos a).le (sq_nonneg _))
  refine sum_congr rfl fun a ha => ?_
  simp only [mem_filter, mem_univ, true_and] at ha
  congr 1
  simp only [lift]
  rw [liftP_eEmp, liftP_eEmp, ← mul_sub]
  have e := mdiff_priorFn_update A.Dw (fun E => (A.Ang st p E : ℂ)) D ha.2 ω
  simp only [Y] at e ⊢
  rw [← e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    show sz a = q - 1 by omega]

/-! ### S6.12: the induction -/

/-- **S6.12 (eq:induction)** from the one-word bound at the consumed instances. -/
theorem ind_of_oneWord {S α β K : ℝ} (hA : A.Good S) (hα : 0 < α) (hK : 0 ≤ K) {R : ℕ}
    (hαβ : α * √K * (1 + Real.log R) ≤ β)
    (H61 : ∀ q, 1 ≤ q → q ≤ R → A.Trial α S (q - 1) (Vq R S q) β →
      ∀ st D, A.Adm st D → A.Cst D (Vq R S q) → A.oneWord α (q - 1) .plus st D eEmp ≤ K) :
    ∀ q, 1 ≤ q → q ≤ R → ∀ st D, A.Adm st D → A.Cst D (Vq R S q) →
      A.indSum α q st D ≤ α ^ 2 * K / q ^ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq1 hqR st D hD hc
  have htrial := trial_of_ind hA hα hK hqR hαβ fun k hk1 hkq => ih k hkq hk1 (by omega)
  have h1 := H61 q hq1 hqR htrial st D hD hc
  have h2 := (read_off (α := α) hA q hq1 st D).trans h1
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hc2 : cK α q ^ 2 = cK α (q - 1) ^ 2 * α ^ 2 / q := by
    have := cK_sq_succ α (q - 1)
    rw [show q - 1 + 1 = q by omega] at this
    rw [this]; push_cast [show (1 : ℕ) ≤ q from hq1]; ring
  rw [indSum, hc2]
  set X := ∑ p ∈ A.tree st, A.P st p *
    ∑ a ∈ univ.filter (fun a : Asg Ω => sz a = q), wt A.ρ a * ‖mdiff (A.Y st p D) emp a‖ ^ 2
  have hX : (q : ℝ) * cK α (q - 1) ^ 2 * X ≤ K := h2
  calc cK α (q - 1) ^ 2 * α ^ 2 / q * X = α ^ 2 / q ^ 2 * ((q : ℝ) * cK α (q - 1) ^ 2 * X) := by
        field_simp
    _ ≤ α ^ 2 / q ^ 2 * K := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = α ^ 2 * K / q ^ 2 := by ring

/-- **S6.12 from Proposition 6.1** (the consumed instances: `σ = +`, `u = e_∅`, `s = q − 1`,
`V = V_q`). -/
theorem ind_of_prop61 {S L α β : ℝ} {R C₁ Cβ Cα : ℕ} (hA : A.Good S)
    (h61 : A.Prop61At S R L C₁ Cβ Cα) (hL : 0 < L) (hβ : 0 < β) (hβL : β ≤ (L ^ Cβ)⁻¹)
    (hα : 0 < α) (hαβ' : α ≤ (β / L) ^ Cα) (hαβ : α * √(L ^ C₁) * (1 + Real.log R) ≤ β) :
    ∀ q, 1 ≤ q → q ≤ R → ∀ st D, A.Adm st D → A.Cst D (Vq R S q) →
      A.indSum α q st D ≤ α ^ 2 * L ^ C₁ / q ^ 2 := by
  refine ind_of_oneWord hA hα (pow_nonneg hL.le _) hαβ fun q hq1 hqR htr st D hD hc => ?_
  have hS := hA.S_nonneg
  have hqR' : (q : ℝ) ≤ R := by exact_mod_cast hqR
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have := h61 (q - 1) (by omega) (Vq R S q) (by unfold Vq; nlinarith)
    (by unfold Vq; nlinarith) β hβ hβL α hα hαβ' htr st D hD hc .plus eEmp
  rwa [nrm2_eEmp, mul_one] at this

/-! ### S6.13: the root perturbation at order `R` -/

/-- **S6.13**: for every admissible prior of cost `≤ 2000 S`, both signs:
`‖(Ỹ^{D,σ}_∅ − Y^D_∅) u‖² ≤ β² ‖u‖²` on `ℋ_R` (root prefix). -/
theorem root_perturb {S α β K : ℝ} (hA : A.Good S) (hα : 0 < α) (hK : 0 ≤ K) {R : ℕ}
    (hαβ : α * √K * (1 + Real.log R) ≤ β)
    (hind : ∀ q, 1 ≤ q → q ≤ R → ∀ st D, A.Adm st D → A.Cst D (Vq R S q) →
      A.indSum α q st D ≤ α ^ 2 * K / q ^ 2)
    {st : St} {D : Finset V} (hD : A.Adm st D) (hc : A.Cst D (2000 * S)) (σ : Sgn)
    (u : Asg Ω → ℂ) :
    nrm2 A.ρ R (fun a => lift A.ρ α R σ (A.Y st (A.root st) D) u a
        - mulF (A.Y st (A.root st) D) u a) ≤ β ^ 2 * nrm2 A.ρ R u := by
  have hb : ∀ k : ℕ, 0 ≤ α * √K / (k : ℝ) := fun k =>
    div_nonneg (mul_nonneg hα.le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have H : DiagH A.ρ α R {A.root st} (fun _ => (1 : ℝ)) (fun p => A.Y st p D)
      (fun k => α * √K / k) := by
    intro a ha k hk1 hks
    have hcost : A.Cst (D ∪ U A.Dw a) (Vq R S k) := by
      refine hA.cst_mono _ _ _ (hA.cst_union _ _ _ _ hc (hA.cst_U a)) ?_
      unfold Vq
      have hS := hA.S_nonneg
      have h1 : ((sz a : ℕ) : ℝ) + k ≤ R := by exact_mod_cast hks
      nlinarith
    have hi := hind k hk1 (by omega) st _ (hA.adm_mono _ _ _ hD subset_union_left) hcost
    -- the root term is one of the nonnegative terms of the tree sum
    have hroot : cK α k ^ 2 * (A.P st (A.root st) *
        ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k),
          wt A.ρ e * ‖mdiff (A.Y st (A.root st) (D ∪ U A.Dw a)) emp e‖ ^ 2)
        ≤ A.indSum α k st (D ∪ U A.Dw a) := by
      rw [indSum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact single_le_sum (f := fun p => A.P st p * ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k),
          wt A.ρ e * ‖mdiff (A.Y st p (D ∪ U A.Dw a)) emp e‖ ^ 2)
        (fun p hp => mul_nonneg (hA.P_nonneg st p hp) (sum_nonneg fun e _ =>
          mul_nonneg (wt_pos hA.ρ_pos e).le (sq_nonneg _))) (hA.root_mem st)
    rw [hA.P_root, one_mul] at hroot
    rw [sum_singleton, one_mul]
    calc cK α k ^ 2 * ∑ a' ∈ (sups a).filter (fun a' => sz a' = sz a + k),
          wt A.ρ a' * ‖mdiff (A.Y st (A.root st) D) a a'‖ ^ 2
        ≤ cK α k ^ 2 * (wt A.ρ a * ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k),
          wt A.ρ e * ‖mdiff (A.Y st (A.root st) (D ∪ U A.Dw a)) emp e‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_sups_priorFn_le A.ρ hA.ρ_pos A.Dw _ D a k)
            (sq_nonneg _)
      _ = (cK α k ^ 2 * ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k),
          wt A.ρ e * ‖mdiff (A.Y st (A.root st) (D ∪ U A.Dw a)) emp e‖ ^ 2) * wt A.ρ a := by ring
      _ ≤ α ^ 2 * K / k ^ 2 * wt A.ρ a :=
          mul_le_mul_of_nonneg_right (hroot.trans hi) (wt_pos hA.ρ_pos a).le
      _ = (α * √K / k) ^ 2 * wt A.ρ a := by rw [div_pow, mul_pow, Real.sq_sqrt hK]
  have h := diag_perturb hA.ρ_pos hα {A.root st} (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun p => A.Y st p D) _ hb H σ u
  rw [sum_singleton, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (nrm2_nonneg hA.ρ_pos _ u))
  obtain ⟨h0, h1⟩ := sum_bk_le hα hK (n := R) le_rfl hαβ
  exact pow_le_pow_left₀ h0 h1 2

end Sys

end CriticalCounting.Walks.Prop31.Lift
