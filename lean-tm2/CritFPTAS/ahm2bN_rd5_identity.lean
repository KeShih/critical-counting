import CritFPTAS.CoefficientRules
import CritFPTAS.ahm2bDefs
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# ahm2b node `rd5_identity` (RD5): the identity (R24) at the retained degrees

Frozen statement: `AHRDNodes.lean:362` (`CritFPTAS.AH.rd5_identity`, v1: extra parameter `ε` in
`RDHyps`; `AHRDNodes.lean` sha256 `34b0fb25…4a77`, as in `frozen/ahm2b/SHA256SUMS`); design report
`formalization/reports/AHM2-design.md` §10–§11 (hint RD5), prover log §11.8 (entry `rd5_identity`).

`may_assume`: **`rd5_mean`** (RD5-MEAN, `AHRDNodes.lean:334`, the trial means of `S·D`).
* `N.rd5_identity` — the plan form (`scratch/ahm2b/PlanConvTest.lean` (3)): `H_rd5_mean` specialised
  to the node's own `d, hd, V, …, B`, placed after those binders; discharged in `ahm2bFinal.lean` by
  `fun 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hκ hc w ρ η h => rd5_mean hd 𝓜 …`.
* `N.rd5_identity_proof` — the workflow-task form: the frozen `rd5_mean` verbatim as the first
  hypothesis, then the frozen `rd5_identity` verbatim; its type is alpha-equivalent to
  `rd5_mean → rd5_identity` (checked by `Expr.eqv` in `scratch/ahm2b-rd5_identity/Rd5IdCheck.lean`).

Source (`readout.md:109–114`, (R24)): "At each of the retained degrees the value of (B25), including
its hidden integration, is exactly the corresponding coefficient in `M_T c_* U E[QDS]`. … The reverse
estimates have exactly the means given by the scalar sums … On expanding this product, (R16) removes
precisely the probabilities of the chosen disjoint intervals. Use (R15) on the resulting selected
terms. This is valid coefficientwise since the padded length of every selected sublist of retained
total cost is `O(H)`."

## Proof (per live `w`, priorities `ρ`, Φ's hidden data `η`, retained `z`-degree `k ≤ H`)

Write `E := ∑_h hLaw(h) · Q_iss(W_h, ξ_h) · S(sched_h, ξ_h)` (`rd5i_E`, before truncation), with
`S(s, ξ') = ∏_{a retained}(1 + p_m^{-1} ∑_{n attached} xImp n (1 + ξ'_n))` (`rd5i_Sf`).
1. **Right side** (`step`, `hrhs` in `rd5i_main`): `coefRet` is `ℂ`-linear (`rd5i_coefRetL`); the
   request average is `truncE cap Q_iss` (`reqexp`), the hit average of `S_b·D_b` is `S` (`hmean` =
   RD5-MEAN); `truncE` is linear and commutes with multiplication by the `e`-free `S`
   (`rd5i_truncE_mul`, `aux` clause 2).  So the right side is `coefRet (truncE cap E)`.
2. **Cap lemma** (`rd5i_cap`, binding change (d)): modulo `z`-degree `> H` (the monomial ideal
   `rd5i_I H`), the schedule average of `S` is the padded-disjoint implicit sum (`rd5i_sched_mod_I`:
   `AHSchedule.schedule_identity` + the transversal expansion `rd5i_transversal`, using `names`;
   names without a scheduled interval have padded length `> H`, hence `z`-degree `> H` by `aux`);
   the `W`-average keeps the support-disjoint issued families (`AHPacket.W_disjoint_families`,
   `rd5i_Wavg`); after the name-phase average (`AHPacket.name_phase_identity`) a correction
   `−ξ̄_a e^{|pad a|}` survives only together with the implicit summand of `a`, whose `z`-degree is
   `≥ |pad a|` (`aux` clause 2), and records have `e`-degree `≤ C_aux · z`-degree (`aux` clause 1);
   so every monomial of `E` of `z`-degree `≤ H` has `e`-degree `≤ (C_aux+1)·z`-degree `≤ cap`
   (`hcap`), and `coefRet (truncE cap E) = coefRet E` (`rd5i_coefRet_truncE`).
3. **Lemma PD at the retained degrees** (`rd5i_pd`): `AHPacket.PlacementSystem.packet_decomposition`
   (reused) in the quotient algebra `RPol ⧸ rd5i_I H`, for the placement data `rd5i_pdQ` (Φ's term
   set at `e = 1`, `Q = setE1 Q_iss`, `S = setE1 S`) with the laws `rd5i_pdQ_laws`: (L1)–(L4), (L6)
   from RD4 (b) (`rd4`); (L5) from `reqexp` (issued ⊆ candidates) and CERT (`cert`: a candidate with a
   nonzero weight is issued; the others contribute the factor `1`); (L7) from `rd5i_sched_mod_I`.
   After reindexing `hLaw` into the `(W, ξ, schedule)` product law (`rd5i_E_reindex`; `oth` sums to
   one), this gives `setE1 E ≡ setE1 (∑ valid wPl)` modulo `z`-degree `> H`, hence
   `coefRet E = coefRet (∑ valid wPl)` (`rd5i_coefRet_congr_setE1`, `k ≤ H`).

Hypotheses used: `RDHyps` fields `rd4`, `names`, `aux`, `reqexp`, `cert`, `oth`; `hξ`, `hcap`;
`hκ, hc` only to instantiate RD5-MEAN.  No other input.

## Reused
`AHPacket`: `PlacementData`, `PlacementLaws`, `PlacementSystem.packet_decomposition`,
`W_disjoint_families`, `name_phase_identity`, `unitRoot`; `AHSchedule`: `schedule_identity`,
`retained`, `drawLaw`, `pm`, `AdmissibleDisjoint`, `SchedInterval.len_pos/fits/times`; `AHRDModel`:
`toPD`, `Qiss`, `Xa`, `namesOf`, `hLaw`, `Wof`, `ξof`, `clSupp`, `coefRet`, `setE1`, `truncE`,
`retExp`, `PlacementLawsCore`; Mathlib `MvPolynomial.mem_ideal_span_monomial_image`, `support_mul`,
`support_add`, `support_sum`, `support_smul`, `coeff_mul`, `X_pow_eq_monomial`, `support_monomial`,
`smul_eq_C_mul`, `algebraMap_eq`, `lcoeff`, `aeval_X`, `Ideal.Quotient.mkₐ`, `Ideal.Quotient.eq`,
`Ideal.Quotient.mkₐ_eq_mk`, `Finset.prod_sum`, `Finset.sum_bij`, `Finset.sum_fiberwise_of_maps_to`,
`Finset.prod_image`, `Finset.prod_biUnion`, `Finset.prod_subset`, `Finset.mul_prod_erase`,
`Finset.sum_mul_sum`, `Fintype.sum_prod_type`, `Finset.sum_le_sum_of_subset_of_nonneg`.

All helper names carry the prefix `rd5i_` (unique among the `ahm2bN_*` files).
-/

namespace CritFPTAS.AH.N

open Finset MeasureTheory

/-! ## 0. Polynomial helpers: the ideal of `z`-degree `> H`, `setE1`, `coefRet`, `truncE` -/

/-- The monomial ideal of the polynomials all of whose monomials have `z`-degree `> H`. -/
noncomputable def rd5i_I (H : ℕ) : Ideal RPol :=
  Ideal.span ((fun s => MvPolynomial.monomial s (1 : ℂ)) '' {Finsupp.single (3 : Fin 6) (H + 1)})

theorem rd5i_mem_I {H : ℕ} {p : RPol} : p ∈ rd5i_I H ↔ ∀ μ ∈ p.support, H + 1 ≤ μ 3 := by
  unfold rd5i_I
  rw [MvPolynomial.mem_ideal_span_monomial_image]
  refine forall₂_congr fun μ _ => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, Finsupp.single_le_iff]

theorem rd5i_coeff_of_mem_I {H : ℕ} {p : RPol} (hp : p ∈ rd5i_I H) {μ : Fin 6 →₀ ℕ}
    (hμ : μ 3 ≤ H) : AddMonoidAlgebra.coeff p μ = 0 := by
  by_contra h
  have := (rd5i_mem_I.1 hp) μ (MvPolynomial.mem_support_iff.2 h)
  omega

theorem rd5i_setE1_X (i : Fin 6) : setE1 (MvPolynomial.X i) = if i = 5 then 1 else MvPolynomial.X i := by
  simp [setE1, MvPolynomial.aeval_X]

theorem rd5i_setE1_C (a : ℂ) : setE1 (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [setE1]

theorem rd5i_setE1_mem_I {H : ℕ} {p : RPol} (hp : p ∈ rd5i_I H) : setE1 p ∈ rd5i_I H := by
  have hle : rd5i_I H ≤ (rd5i_I H).comap (setE1 : RPol →ₐ[ℂ] RPol) := by
    unfold rd5i_I
    rw [Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    change setE1 (MvPolynomial.X 3) ^ (H + 1) ∈ _
    rw [rd5i_setE1_X, if_neg (by decide),
      MvPolynomial.X_pow_eq_monomial]
    exact Ideal.subset_span ⟨_, rfl, rfl⟩
  exact hle hp

theorem rd5i_retExp_three (α : ℕ × ℕ × ℕ) (k β : ℕ) : retExp α k β 3 = k := by
  simp [retExp]

/-- `coefRet` as a `ℂ`-linear map. -/
noncomputable def rd5i_coefRetL (α : ℕ × ℕ × ℕ) (k β : ℕ) : RPol →ₗ[ℂ] ℂ :=
  (MvPolynomial.lcoeff ℂ (retExp α k β)).comp (setE1 : RPol →ₐ[ℂ] RPol).toLinearMap

theorem rd5i_coefRet_eq (α : ℕ × ℕ × ℕ) (k β : ℕ) (p : RPol) :
    coefRet α k β p = rd5i_coefRetL α k β p := rfl

theorem rd5i_coefRet_of_mem_I {H : ℕ} {p : RPol} (hp : p ∈ rd5i_I H) (α : ℕ × ℕ × ℕ) {k : ℕ}
    (hk : k ≤ H) (β : ℕ) : coefRet α k β p = 0 :=
  rd5i_coeff_of_mem_I (rd5i_setE1_mem_I hp) (by rw [rd5i_retExp_three]; exact hk)

theorem rd5i_coefRet_congr_I {H : ℕ} {p q : RPol} (hpq : p - q ∈ rd5i_I H) (α : ℕ × ℕ × ℕ)
    {k : ℕ} (hk : k ≤ H) (β : ℕ) : coefRet α k β p = coefRet α k β q := by
  have := rd5i_coefRet_of_mem_I hpq α hk β
  rw [rd5i_coefRet_eq, map_sub, sub_eq_zero] at this
  exact this

theorem rd5i_coeff_truncE (cap : ℕ) (p : RPol) (ν : Fin 6 →₀ ℕ) :
    AddMonoidAlgebra.coeff (truncE cap p) ν = if ν 5 ≤ cap then AddMonoidAlgebra.coeff p ν else 0 := by
  classical
  unfold truncE
  rw [MvPolynomial.coeff_sum]
  simp only [CritFPTAS.CoefficientRules.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hν : ν ∈ p.support
  · simp [Finset.mem_filter, hν]
  · rw [MvPolynomial.notMem_support_iff] at hν
    simp [hν]

theorem rd5i_truncE_sum_smul {ι : Type*} (cap : ℕ) (s : Finset ι) (c : ι → ℂ) (p : ι → RPol) :
    truncE cap (∑ i ∈ s, c i • p i) = ∑ i ∈ s, c i • truncE cap (p i) := by
  ext ν
  simp only [rd5i_coeff_truncE, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  split_ifs <;> simp

theorem rd5i_truncE_mul (cap : ℕ) (p q : RPol) (hq : ∀ μ ∈ q.support, μ 5 = 0) :
    truncE cap p * q = truncE cap (p * q) := by
  classical
  ext ν
  rw [rd5i_coeff_truncE, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have key : ∀ x ∈ Finset.antidiagonal ν, AddMonoidAlgebra.coeff q x.2 ≠ 0 → x.1 5 = ν 5 := by
    intro x hx hq2
    have h5 := hq x.2 (MvPolynomial.mem_support_iff.2 hq2)
    have hx' := Finset.mem_antidiagonal.1 hx
    rw [← hx']
    simp [h5]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [rd5i_coeff_truncE]
    by_cases hq2 : AddMonoidAlgebra.coeff q x.2 = 0
    · simp [hq2]
    · rw [if_pos (by rw [key x hx hq2]; exact h)]
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [rd5i_coeff_truncE]
    by_cases hq2 : AddMonoidAlgebra.coeff q x.2 = 0
    · simp [hq2]
    · rw [if_neg (by rw [key x hx hq2]; exact h), zero_mul]

theorem rd5i_coefRet_truncE {H cap : ℕ} (E : RPol)
    (hE : ∀ μ ∈ E.support, μ 3 ≤ H → μ 5 ≤ cap) (α : ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≤ H) (β : ℕ) :
    coefRet α k β (truncE cap E) = coefRet α k β E := by
  refine (rd5i_coefRet_congr_I (H := H) ?_ α hk β).symm
  rw [rd5i_mem_I]
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, rd5i_coeff_truncE] at hμ
  by_contra h3
  split_ifs at hμ with h5
  · exact hμ (sub_self _)
  · have hne : AddMonoidAlgebra.coeff E μ ≠ 0 := by simpa using hμ
    exact h5 (hE μ (MvPolynomial.mem_support_iff.2 hne) (by omega))

theorem rd5i_real_smul (r : ℝ) (p : RPol) : r • p = MvPolynomial.C (r : ℂ) * p := by
  ext μ
  simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, Complex.real_smul]

/-! ## 1. Degree bookkeeping: the weight `ω = (C+1)·(z-degree) − (aux degree)` and `e`-freeness -/

section Weight

open scoped Pointwise

/-- The weight `ω(μ) = (C+1) μ₃ − μ₅` of a monomial. -/
def rd5i_ω (C : ℕ) (μ : Fin 6 →₀ ℕ) : ℤ := ((C : ℤ) + 1) * (μ 3 : ℤ) - (μ 5 : ℤ)

/-- Every monomial of `p` has weight `≥ b`. -/
def rd5i_LB (C : ℕ) (b : ℤ) (p : RPol) : Prop := ∀ μ ∈ p.support, b ≤ rd5i_ω C μ

theorem rd5i_ω_add (C : ℕ) (μ ν : Fin 6 →₀ ℕ) : rd5i_ω C (μ + ν) = rd5i_ω C μ + rd5i_ω C ν := by
  simp only [rd5i_ω, Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
  ring

theorem rd5i_LB_zero (C : ℕ) (b : ℤ) : rd5i_LB C b 0 := by
  intro μ hμ
  simp at hμ

theorem rd5i_LB_add {C : ℕ} {b : ℤ} {p q : RPol} (hp : rd5i_LB C b p) (hq : rd5i_LB C b q) :
    rd5i_LB C b (p + q) := by
  classical
  intro μ hμ
  rcases Finset.mem_union.1 (MvPolynomial.support_add hμ) with h | h
  exacts [hp μ h, hq μ h]

theorem rd5i_LB_sum {ι : Type*} {C : ℕ} {b : ℤ} (s : Finset ι) (f : ι → RPol)
    (h : ∀ i ∈ s, rd5i_LB C b (f i)) : rd5i_LB C b (∑ i ∈ s, f i) := by
  classical
  intro μ hμ
  obtain ⟨i, hi, hμi⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hμ)
  exact h i hi μ hμi

theorem rd5i_LB_smul {C : ℕ} {b : ℤ} {p : RPol} (a : ℂ) (hp : rd5i_LB C b p) :
    rd5i_LB C b (a • p) :=
  fun μ hμ => hp μ (MvPolynomial.support_smul hμ)

theorem rd5i_LB_mono {C : ℕ} {b b' : ℤ} {p : RPol} (h : b' ≤ b) (hp : rd5i_LB C b p) :
    rd5i_LB C b' p :=
  fun μ hμ => h.trans (hp μ hμ)

theorem rd5i_LB_mul {C : ℕ} {b₁ b₂ : ℤ} {p q : RPol} (hp : rd5i_LB C b₁ p) (hq : rd5i_LB C b₂ q) :
    rd5i_LB C (b₁ + b₂) (p * q) := by
  classical
  intro μ hμ
  obtain ⟨μ₁, h₁, μ₂, h₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hμ)
  rw [rd5i_ω_add]
  exact add_le_add (hp μ₁ h₁) (hq μ₂ h₂)

theorem rd5i_LB_C (C : ℕ) (a : ℂ) : rd5i_LB C 0 (MvPolynomial.C a) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, CritFPTAS.CoefficientRules.coeff_C] at hμ
  split_ifs at hμ with h
  · subst h
    simp [rd5i_ω]
  · exact absurd rfl hμ

theorem rd5i_LB_one (C : ℕ) : rd5i_LB C 0 1 := by
  simpa using rd5i_LB_C C 1

theorem rd5i_LB_prod {ι : Type*} {C : ℕ} (s : Finset ι) (f : ι → RPol) (b : ι → ℤ)
    (h : ∀ i ∈ s, rd5i_LB C (b i) (f i)) : rd5i_LB C (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rd5i_LB_one C
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact rd5i_LB_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem rd5i_LB_X5pow (C k : ℕ) : rd5i_LB C (-(k : ℤ)) (MvPolynomial.X 5 ^ k) := by
  intro μ hμ
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial, if_neg one_ne_zero,
    Finset.mem_singleton] at hμ
  subst hμ
  simp [rd5i_ω]

/-- Every monomial of `p` has auxiliary degree `0`. -/
def rd5i_E0 (p : RPol) : Prop := ∀ μ ∈ p.support, μ 5 = 0

theorem rd5i_E0_add {p q : RPol} (hp : rd5i_E0 p) (hq : rd5i_E0 q) : rd5i_E0 (p + q) := by
  classical
  intro μ hμ
  rcases Finset.mem_union.1 (MvPolynomial.support_add hμ) with h | h
  exacts [hp μ h, hq μ h]

theorem rd5i_E0_sum {ι : Type*} (s : Finset ι) (f : ι → RPol) (h : ∀ i ∈ s, rd5i_E0 (f i)) :
    rd5i_E0 (∑ i ∈ s, f i) := by
  classical
  intro μ hμ
  obtain ⟨i, hi, hμi⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hμ)
  exact h i hi μ hμi

theorem rd5i_E0_mul {p q : RPol} (hp : rd5i_E0 p) (hq : rd5i_E0 q) : rd5i_E0 (p * q) := by
  classical
  intro μ hμ
  obtain ⟨μ₁, h₁, μ₂, h₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hμ)
  simp [hp μ₁ h₁, hq μ₂ h₂]

theorem rd5i_E0_C (a : ℂ) : rd5i_E0 (MvPolynomial.C a) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, CritFPTAS.CoefficientRules.coeff_C] at hμ
  split_ifs at hμ with h
  · subst h
    simp
  · exact absurd rfl hμ

theorem rd5i_E0_one : rd5i_E0 1 := by
  simpa using rd5i_E0_C 1

theorem rd5i_E0_prod {ι : Type*} (s : Finset ι) (f : ι → RPol) (h : ∀ i ∈ s, rd5i_E0 (f i)) :
    rd5i_E0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rd5i_E0_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact rd5i_E0_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

end Weight

/-! ## 2. The transversal expansion (the combinatorics of (L7)) -/

open Classical in
/-- **Transversals.** If every name attached to a scheduled interval `a` has the times of `a` as its
padded support, and attached intervals are admissible, then the sum over admissible disjoint lists
`F` of `∏_{a ∈ F} ∑_{n attached to a} g n` is the sum over the padded-disjoint sets of attached names
of `∏ g`. -/
theorem rd5i_transversal {t H : ℕ} {Nm : Type} [Fintype Nm] [DecidableEq Nm]
    (nIv : Nm → Option (SchedInterval (t + 1) H)) (pad : Nm → Finset (Fin (t + 1)))
    (hpad : ∀ n a, nIv n = some a →
      pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times))
    (hadm : ∀ n a, nIv n = some a → (a.cls = true ∨ a.off + 1 = a.len))
    {A : Type*} [CommRing A] (g : Nm → A) :
    ∑ F ∈ (univ : Finset (Finset (SchedInterval (t + 1) H))).filter AdmissibleDisjoint,
        ∏ a ∈ F, ∑ n ∈ univ.filter (fun n => nIv n = some a), g n =
      ∑ D ∈ (univ : Finset (Finset Nm)).filter (fun D : Finset Nm =>
          (D : Set Nm).Pairwise (fun a b => Disjoint (pad a) (pad b)) ∧ ∀ n ∈ D, nIv n ≠ none),
        ∏ n ∈ D, g n := by
  set S := (univ : Finset (Finset Nm)).filter (fun D : Finset Nm =>
    (D : Set Nm).Pairwise (fun a b => Disjoint (pad a) (pad b)) ∧ ∀ n ∈ D, nIv n ≠ none) with hS
  set φ : Finset Nm → Finset (SchedInterval (t + 1) H) :=
    fun D => univ.filter (fun a => ∃ n ∈ D, nIv n = some a) with hφ
  -- the padded support of an attached name is nonempty
  have hpadne : ∀ n a, nIv n = some a → (pad n).Nonempty := by
    intro n a hna
    rw [hpad n a hna]
    refine ⟨⟨(a.start : ℕ), a.start.2⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp only [SchedInterval.times, Finset.mem_Ico]
    have := a.len_pos
    omega
  -- two members of a padded-disjoint set attached to the same interval coincide
  have huniq : ∀ D ∈ S, ∀ n ∈ D, ∀ n' ∈ D, ∀ a, nIv n = some a → nIv n' = some a → n = n' := by
    intro D hD n hn n' hn' a ha ha'
    by_contra hne
    have hdisj := (Finset.mem_filter.1 hD).2.1 hn hn' hne
    simp only at hdisj
    rw [hpad n a ha, hpad n' a ha'] at hdisj
    obtain ⟨τ, hτ⟩ := (hpad n a ha) ▸ hpadne n a ha
    exact Finset.disjoint_left.1 hdisj hτ hτ
  -- disjoint padded supports ↔ disjoint times
  have htimes : ∀ a b : SchedInterval (t + 1) H,
      Disjoint (univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times))
        (univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ b.times)) ↔ Disjoint a.times b.times := by
    intro a b
    constructor
    · intro h
      rw [Finset.disjoint_left] at h ⊢
      intro τ hτa hτb
      have hlt : τ < t + 1 := by
        simp only [SchedInterval.times, Finset.mem_Ico] at hτa
        have := a.fits
        omega
      exact h (a := ⟨τ, hlt⟩) (by simpa using hτa) (by simpa using hτb)
    · intro h
      rw [Finset.disjoint_left] at h ⊢
      intro τ hτa hτb
      exact h (Finset.mem_filter.1 hτa).2 (Finset.mem_filter.1 hτb).2
  -- the intervals of a padded-disjoint set of attached names form an admissible disjoint list
  have hmaps : ∀ D ∈ S, φ D ∈ (univ : Finset (Finset (SchedInterval (t + 1) H))).filter
      AdmissibleDisjoint := by
    intro D hD
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro a ha
      obtain ⟨n, -, hna⟩ := (Finset.mem_filter.1 ha).2
      exact hadm n a hna
    · intro a ha b hb hab
      obtain ⟨n, hn, hna⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      obtain ⟨n', hn', hnb⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
      have hne : n ≠ n' := by
        rintro rfl
        rw [hna] at hnb
        exact hab (Option.some_injective _ hnb)
      have hdisj := (Finset.mem_filter.1 hD).2.1 hn hn' hne
      simp only at hdisj
      rw [hpad n a hna, hpad n' b hnb] at hdisj
      exact (htimes a b).1 hdisj
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFadm := (Finset.mem_filter.1 hF).2
  rw [Finset.prod_sum]
  -- membership in the `pi`
  have hpi : ∀ p ∈ F.pi (fun a => univ.filter (fun n => nIv n = some a)), ∀ a (ha : a ∈ F),
      nIv (p a ha) = some a := by
    intro p hp a ha
    exact (Finset.mem_filter.1 (Finset.mem_pi.1 hp a ha)).2
  have hinj : ∀ p ∈ F.pi (fun a => univ.filter (fun n => nIv n = some a)),
      Set.InjOn (fun x : {x // x ∈ F} => p x.1 x.2) (F.attach : Set {x // x ∈ F}) := by
    intro p hp x _ y _ hxy
    have h1 := hpi p hp x.1 x.2
    have h2 := hpi p hp y.1 y.2
    simp only at hxy
    rw [hxy, h2] at h1
    exact Subtype.ext (Option.some_injective _ h1).symm
  refine Finset.sum_bij (fun p _ => F.attach.image (fun x => p x.1 x.2)) ?_ ?_ ?_ ?_
  · -- maps into the fibre
    intro p hp
    rw [Finset.mem_filter, hS, Finset.mem_filter]
    refine ⟨⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · intro n hn n' hn' hne
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn')
      have hxy : x.1 ≠ y.1 := by
        intro h
        apply hne
        have : x = y := Subtype.ext h
        rw [this]
      show Disjoint (pad _) (pad _)
      rw [hpad _ x.1 (hpi p hp x.1 x.2), hpad _ y.1 (hpi p hp y.1 y.2)]
      exact (htimes x.1 y.1).2 (hFadm.2 x.2 y.2 hxy)
    · intro n hn
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hn
      rw [hpi p hp x.1 x.2]
      exact Option.some_ne_none _
    · ext a
      rw [hφ, Finset.mem_filter]
      simp only [mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
      constructor
      · rintro ⟨n, ⟨x, rfl⟩, hn⟩
        rw [hpi p hp x.1 x.2] at hn
        rw [← Option.some_injective _ hn]
        exact x.2
      · intro ha
        exact ⟨p a ha, ⟨⟨a, ha⟩, rfl⟩, hpi p hp a ha⟩
  · -- injective
    intro p₁ hp₁ p₂ hp₂ heq
    funext a ha
    have hmem : p₁ a ha ∈ F.attach.image (fun x => p₂ x.1 x.2) := by
      rw [← heq]
      exact Finset.mem_image.2 ⟨⟨a, ha⟩, mem_attach _ _, rfl⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hmem
    have h1 := hpi p₂ hp₂ x.1 x.2
    rw [hx, hpi p₁ hp₁ a ha] at h1
    obtain ⟨x, hxF⟩ := x
    simp only at h1 hx
    have : x = a := (Option.some_injective _ h1).symm
    subst this
    exact hx.symm
  · -- surjective
    intro D hD
    obtain ⟨hDS, hφD⟩ := Finset.mem_filter.1 hD
    have hex : ∀ a ∈ F, ∃ n ∈ D, nIv n = some a := by
      intro a ha
      rw [← hφD] at ha
      exact (Finset.mem_filter.1 ha).2
    refine ⟨fun a ha => (hex a ha).choose, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro a ha
      exact Finset.mem_filter.2 ⟨mem_univ _, (hex a ha).choose_spec.2⟩
    · ext n
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, -, rfl⟩
        exact (hex x.1 x.2).choose_spec.1
      · intro hn
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ((Finset.mem_filter.1 hDS).2.2 n hn)
        have haF : a ∈ F := by
          rw [← hφD]
          exact Finset.mem_filter.2 ⟨mem_univ _, n, hn, ha⟩
        refine ⟨⟨a, haF⟩, mem_attach _ _, ?_⟩
        exact huniq D hDS _ (hex a haF).choose_spec.1 n hn a (hex a haF).choose_spec.2 ha
  · -- values
    intro p hp
    rw [Finset.prod_image (fun x hx y hy hxy => hinj p hp hx hy hxy)]

/-! ## 3. The schedule average modulo `z`-degree `> H` ((L7) at the retained degrees) -/

open Classical in
/-- **(L7) modulo `z`-degree `> H`.** The schedule identity (R16) (`AHSchedule.schedule_identity`)
followed by the transversal expansion: averaging over the schedule the product over the retained
intervals of `1 + p_m^{-1} ∑_{n attached} g n` gives the padded-disjoint sum `∑_D ∏_{n ∈ D} g n`,
up to terms containing a name without a scheduled interval, which lie in the ideal when `g` does
there. -/
theorem rd5i_sched_mod_I {t H : ℕ} {Nm : Type} [Fintype Nm] [DecidableEq Nm]
    (nIv : Nm → Option (SchedInterval (t + 1) H)) (pad : Nm → Finset (Fin (t + 1)))
    (hpad : ∀ n a, nIv n = some a →
      pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times))
    (hadm : ∀ n a, nIv n = some a → (a.cls = true ∨ a.off + 1 = a.len))
    {ξ : ℝ} (hξ : 0 < ξ ∧ ξ < 1) (g : Nm → RPol) (hg : ∀ n, nIv n = none → g n ∈ rd5i_I H) :
    (∑ s : Fin (t + 1) → Draw H, ((∏ τ, drawLaw ξ H (s τ) : ℝ) : ℂ) •
        ∏ a ∈ retained s, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
          ∑ n ∈ univ.filter (fun n => nIv n = some a), g n)) -
      ∑ D ∈ (univ : Finset (Finset Nm)).filter (fun D : Finset Nm =>
          (D : Set Nm).Pairwise (fun a b => Disjoint (pad a) (pad b))), ∏ n ∈ D, g n ∈ rd5i_I H := by
  have hsched := schedule_identity (A := RPol) hξ (t + 1) H
    (fun a => ∑ n ∈ univ.filter (fun n => nIv n = some a), g n)
  have hL : ∑ s : Fin (t + 1) → Draw H, ((∏ τ, drawLaw ξ H (s τ) : ℝ) : ℂ) •
      ∏ a ∈ retained s, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
        ∑ n ∈ univ.filter (fun n => nIv n = some a), g n) =
      ∑ s : Fin (t + 1) → Draw H, (∏ i, drawLaw ξ H (s i)) •
        ∏ a ∈ retained s, (1 + (pm ξ a.len)⁻¹ •
          ∑ n ∈ univ.filter (fun n => nIv n = some a), g n) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [rd5i_real_smul, MvPolynomial.smul_eq_C_mul]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [rd5i_real_smul, Complex.ofReal_inv]
  rw [hL, hsched, rd5i_transversal nIv pad hpad hadm g]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((univ : Finset (Finset Nm)).filter (fun D : Finset Nm =>
      (D : Set Nm).Pairwise (fun a b => Disjoint (pad a) (pad b))))
    (fun D => ∀ n ∈ D, nIv n ≠ none), Finset.filter_filter]
  rw [sub_add_cancel_left]
  refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun D hD => ?_)
  obtain ⟨n, hn, hnone⟩ : ∃ n ∈ D, nIv n = none := by
    have := (Finset.mem_filter.1 hD).2
    simp only [not_forall, ne_eq, not_not, exists_prop] at this
    exact this
  rw [← Finset.mul_prod_erase D g hn]
  exact Ideal.mul_mem_right _ _ (hg n hnone)

/-! ## 4. The objects of the proof at a fixed path -/

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)

/-- The schedule product at a schedule `s` and general name phases `ξ'`:
`∏_{a retained}(1 + p_m^{-1} ∑_{n attached to a} xImp n (1 + ξ'_n))` (`readout.md:15, 114`). -/
noncomputable def rd5i_Sf (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (s : Fin (t + 1) → Draw H) (ξ' : 𝓜.Name → ℂ) : RPol :=
  ∏ a ∈ retained s, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
    ∑ n ∈ 𝓜.namesOf a, 𝓜.xImp w ρ η n * (1 + MvPolynomial.C (ξ' n)))

/-- The hidden-data average `E_h[Q_iss(W_h, ξ_h) · S(sched_h, ξ_h)]` (before truncation). -/
noncomputable def rd5i_E (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) : RPol :=
  ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) •
    (𝓜.Qiss w ρ η (𝓜.Wof h) (𝓜.ξof h) * rd5i_Sf 𝓜 ξ w ρ η h.1 (𝓜.ξof h))

/-- The cluster weight with phases `ξ'` (zero off the issued clusters). -/
noncomputable def rd5i_wt (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (ξ' : 𝓜.Name → ℂ)
    (cl : Finset 𝓜.Piece × Finset 𝓜.Name) : RPol :=
  if cl ∈ 𝓜.issued w ρ η then 𝓜.wrec w ρ η cl.1 *
    ∏ a ∈ cl.2, (-(MvPolynomial.C ((starRingEnd ℂ) (ξ' a))) * MvPolynomial.X 5 ^ (𝓜.pad a).card)
  else 0

theorem rd5i_setE1_Sf (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (s : Fin (t + 1) → Draw H) (ξ' : 𝓜.Name → ℂ) :
    setE1 (rd5i_Sf 𝓜 ξ w ρ η s ξ') = ∏ a ∈ retained s, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
      ∑ n ∈ 𝓜.namesOf a, setE1 (𝓜.xImp w ρ η n) * (1 + MvPolynomial.C (ξ' n))) := by
  simp only [rd5i_Sf, map_prod, map_add, map_one, map_mul, map_sum, rd5i_setE1_C]

theorem rd5i_setE1_Qiss (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (W : Fin (t + 1) → ℂ)
    (ξ' : 𝓜.Name → ℂ) :
    setE1 (𝓜.Qiss w ρ η W ξ') = ∏ cl ∈ 𝓜.issued w ρ η, (1 + setE1 (𝓜.wrec w ρ η cl.1) *
      (∏ a ∈ cl.2, (-(MvPolynomial.C ((starRingEnd ℂ) (ξ' a))))) *
      ∏ s ∈ 𝓜.clSupp cl, MvPolynomial.C (W s)) := by
  simp only [RDModel.Qiss, map_prod, map_add, map_one, map_mul, map_neg, map_pow, rd5i_setE1_C,
    rd5i_setE1_X, if_pos, one_pow, mul_one]

theorem rd5i_E0_Sf (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (hx : ∀ n μ, μ ∈ (𝓜.xImp w ρ η n).support → μ 5 = 0)
    (s : Fin (t + 1) → Draw H) (ξ' : 𝓜.Name → ℂ) : rd5i_E0 (rd5i_Sf 𝓜 ξ w ρ η s ξ') := by
  unfold rd5i_Sf
  refine rd5i_E0_prod _ _ fun a _ => rd5i_E0_add rd5i_E0_one (rd5i_E0_mul (rd5i_E0_C _)
    (rd5i_E0_sum _ _ fun n _ => rd5i_E0_mul (fun μ hμ => hx n μ hμ)
      (rd5i_E0_add rd5i_E0_one (rd5i_E0_C _))))

/-- **Reindexing the hidden-data average** into the `(W, ξ, schedule)` form of Lemma PD; the other
readout hidden data sum out (`oth`). -/
theorem rd5i_E_reindex (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (hoth : ∑ o, 𝓜.othLaw o = 1) :
    rd5i_E 𝓜 ξ w ρ η = ∑ κ' : Fin (t + 1) → Fin 𝓜.WK, ∑ k : 𝓜.Name → Fin 𝓜.mξ,
      ∑ s : Fin (t + 1) → Draw H,
      ((∏ y, (𝓜.Wp (κ' y) : ℂ)) * ((𝓜.mξ : ℂ)⁻¹ ^ Fintype.card 𝓜.Name) *
          ((∏ τ, drawLaw ξ H (s τ) : ℝ) : ℂ)) •
        (𝓜.Qiss w ρ η (fun y => 𝓜.Wv (κ' y)) (fun a => unitRoot 𝓜.mξ (k a)) *
          rd5i_Sf 𝓜 ξ w ρ η s (fun a => unitRoot 𝓜.mξ (k a))) := by
  unfold rd5i_E
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have hW : ∀ o : 𝓜.Oth, 𝓜.Wof (s, κ', k, o) = fun y => 𝓜.Wv (κ' y) := fun o => rfl
  have hX : ∀ o : 𝓜.Oth, 𝓜.ξof (s, κ', k, o) = fun a => unitRoot 𝓜.mξ (k a) := fun o => rfl
  simp only [hW, hX]
  rw [← Finset.sum_smul]
  congr 1
  simp only [RDModel.hLaw]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, hoth, mul_one]
  push_cast
  ring

end Model

/-! ## 5. The cap lemma: after the `W`- and name-phase averages, `e`-degree `≤ (C_aux+1)·(z-degree)` -/

section Cap

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)

/-- The issued product as a product over all clusters (weight zero off the issued ones). -/
theorem rd5i_Qiss_prod (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (W : Fin (t + 1) → ℂ)
    (ξ' : 𝓜.Name → ℂ) :
    𝓜.Qiss w ρ η W ξ' = ∏ cl, (1 + rd5i_wt 𝓜 w ρ η ξ' cl *
      ∏ x ∈ 𝓜.clSupp cl, algebraMap ℂ RPol (W x)) := by
  classical
  unfold RDModel.Qiss
  rw [← Finset.prod_subset (Finset.subset_univ (𝓜.issued w ρ η))
    (fun cl _ hcl => by rw [rd5i_wt, if_neg hcl, zero_mul, add_zero])]
  refine Finset.prod_congr rfl fun cl hcl => ?_
  rw [rd5i_wt, if_pos hcl, MvPolynomial.algebraMap_eq]

open Classical in
/-- **The `W`-average of the issued product** (`AHPacket.W_disjoint_families`, reused): only the
families of pairwise support-disjoint issued clusters survive. -/
theorem rd5i_Wavg (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (hWsum : ∑ k, 𝓜.Wp k = 1) (hW1 : ∑ k, (𝓜.Wp k : ℂ) * 𝓜.Wv k = 1)
    (hWb : ∀ b, 2 ≤ b → b ≤ Fintype.card (Finset 𝓜.Piece × Finset 𝓜.Name) →
      ∑ k, (𝓜.Wp k : ℂ) * 𝓜.Wv k ^ b = 0) (ξ' : 𝓜.Name → ℂ) :
    ∑ κ' : Fin (t + 1) → Fin 𝓜.WK, (∏ y, (𝓜.Wp (κ' y) : ℂ)) •
        𝓜.Qiss w ρ η (fun y => 𝓜.Wv (κ' y)) ξ' =
      ∑ 𝔉 ∈ (univ : Finset (Finset (Finset 𝓜.Piece × Finset 𝓜.Name))).filter
          (fun 𝔉 : Finset (Finset 𝓜.Piece × Finset 𝓜.Name) =>
            (↑𝔉 : Set (Finset 𝓜.Piece × Finset 𝓜.Name)).Pairwise
            fun c c' => Disjoint (𝓜.clSupp c) (𝓜.clSupp c')),
        ∏ c ∈ 𝔉, rd5i_wt 𝓜 w ρ η ξ' c := by
  have hWD := W_disjoint_families (A := RPol) 𝓜.clSupp (rd5i_wt 𝓜 w ρ η ξ') 𝓜.Wp 𝓜.Wv hWsum hW1 ?_
  · refine Eq.trans ?_ hWD
    refine Finset.sum_congr rfl fun κ' _ => ?_
    rw [rd5i_Qiss_prod]
  · exact hWb

/-- **One (family, implicit list) term after the name-phase average** has weight `≥ 0`: by the
name-phase identity (R15) (`AHPacket.name_phase_identity`, reused) a correction survives only paired
with an implicit summand of the same name, whose `z`-degree is at least the padded length that the
correction carries as auxiliary degree (`aux`, clause 2). -/
theorem rd5i_term_LB {C : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (hcs : ∀ a, (𝓜.csupp a).Nonempty) (hm : 2 ≤ 𝓜.mξ)
    (haux1 : ∀ R μ, μ ∈ (𝓜.wrec w ρ η R).support → μ 5 ≤ C * μ 3)
    (haux2 : ∀ n μ, μ ∈ (𝓜.xImp w ρ η n).support → μ 5 = 0 ∧ (𝓜.pad n).card ≤ μ 3)
    (𝔉 : Finset (Finset 𝓜.Piece × Finset 𝓜.Name))
    (h𝔉 : (↑𝔉 : Set (Finset 𝓜.Piece × Finset 𝓜.Name)).Pairwise
      fun c c' => Disjoint (𝓜.clSupp c) (𝓜.clSupp c')) (D : Finset 𝓜.Name) :
    rd5i_LB C 0 (∑ k : 𝓜.Name → Fin 𝓜.mξ, ((𝓜.mξ : ℂ)⁻¹ ^ Fintype.card 𝓜.Name) •
      ((∏ c ∈ 𝔉, rd5i_wt 𝓜 w ρ η (fun a => unitRoot 𝓜.mξ (k a)) c) *
        ∏ n ∈ D, (𝓜.xImp w ρ η n * (1 + MvPolynomial.C (unitRoot 𝓜.mξ (k n)))))) := by
  classical
  by_cases hiss : 𝔉 ⊆ 𝓜.issued w ρ η
  · set F := 𝔉.biUnion Prod.snd with hF
    have hpd : (↑𝔉 : Set (Finset 𝓜.Piece × Finset 𝓜.Name)).PairwiseDisjoint Prod.snd := by
      intro c hc c' hc' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨x, hx⟩ := hcs a
      have h1 : x ∈ 𝓜.clSupp c :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)
      have h2 : x ∈ 𝓜.clSupp c' :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha', hx⟩)
      exact Finset.disjoint_left.1 (h𝔉 hc hc' hne) h1 h2
    have hk : ∀ k : 𝓜.Name → Fin 𝓜.mξ, ((𝓜.mξ : ℂ)⁻¹ ^ Fintype.card 𝓜.Name) •
        ((∏ c ∈ 𝔉, rd5i_wt 𝓜 w ρ η (fun a => unitRoot 𝓜.mξ (k a)) c) *
          ∏ n ∈ D, (𝓜.xImp w ρ η n * (1 + MvPolynomial.C (unitRoot 𝓜.mξ (k n))))) =
        ((∏ c ∈ 𝔉, 𝓜.wrec w ρ η c.1) * (∏ a ∈ F, MvPolynomial.X 5 ^ (𝓜.pad a).card) *
          ∏ n ∈ D, 𝓜.xImp w ρ η n) *
        MvPolynomial.C (((𝓜.mξ : ℂ)⁻¹ ^ Fintype.card 𝓜.Name) *
          ((∏ a ∈ D, (1 + unitRoot 𝓜.mξ (k a))) *
            ∏ a ∈ F, (-(starRingEnd ℂ) (unitRoot 𝓜.mξ (k a))))) := by
      intro k
      have hw : ∏ c ∈ 𝔉, rd5i_wt 𝓜 w ρ η (fun a => unitRoot 𝓜.mξ (k a)) c =
          ∏ c ∈ 𝔉, (𝓜.wrec w ρ η c.1 * ∏ a ∈ c.2, (-(MvPolynomial.C ((starRingEnd ℂ)
            (unitRoot 𝓜.mξ (k a)))) * MvPolynomial.X 5 ^ (𝓜.pad a).card)) :=
        Finset.prod_congr rfl (fun c hc => by rw [rd5i_wt, if_pos (hiss hc)])
      rw [hw, Finset.prod_mul_distrib]
      simp only [map_mul, map_prod, map_neg, map_add, map_one, MvPolynomial.smul_eq_C_mul,
        Finset.prod_mul_distrib, hF, Finset.prod_biUnion hpd]
      ring
    rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum, ← map_sum, ← Finset.mul_sum,
      name_phase_identity 𝓜.mξ hm D F]
    split_ifs with hFD
    · have h1 : rd5i_LB C 0 (∏ c ∈ 𝔉, 𝓜.wrec w ρ η c.1) := by
        have := rd5i_LB_prod (C := C) 𝔉 (fun c => 𝓜.wrec w ρ η c.1) (fun _ => 0)
          (fun c _ μ hμ => by
            have h := haux1 c.1 μ hμ
            have h' : (μ 5 : ℤ) ≤ (C : ℤ) * (μ 3 : ℤ) := by exact_mod_cast h
            simp only [rd5i_ω]
            nlinarith [(Nat.cast_nonneg (μ 3) : (0 : ℤ) ≤ μ 3)])
        simpa using this
      have h2 := rd5i_LB_prod (C := C) F (fun a => MvPolynomial.X 5 ^ (𝓜.pad a).card)
        (fun a => -((𝓜.pad a).card : ℤ)) (fun a _ => rd5i_LB_X5pow C _)
      have h3 := rd5i_LB_prod (C := C) D (fun n => 𝓜.xImp w ρ η n)
        (fun n => ((𝓜.pad n).card : ℤ)) (fun n _ μ hμ => by
          obtain ⟨h5, h3⟩ := haux2 n μ hμ
          have h3' : ((𝓜.pad n).card : ℤ) ≤ (μ 3 : ℤ) := by exact_mod_cast h3
          simp only [rd5i_ω, h5, Nat.cast_zero, sub_zero]
          nlinarith [(Nat.cast_nonneg C : (0 : ℤ) ≤ C), (Nat.cast_nonneg (μ 3) : (0 : ℤ) ≤ μ 3)])
      have h4 := rd5i_LB_C C ((-1 : ℂ) ^ F.card)
      refine rd5i_LB_mono ?_ (rd5i_LB_mul (rd5i_LB_mul (rd5i_LB_mul h1 h2) h3) h4)
      have hsub : ∑ a ∈ F, ((𝓜.pad a).card : ℤ) ≤ ∑ n ∈ D, ((𝓜.pad n).card : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hFD (fun _ _ _ => by positivity)
      simp only [Finset.sum_neg_distrib]
      linarith
    · rw [map_zero, mul_zero]
      exact rd5i_LB_zero _ _
  · obtain ⟨c, hc, hcn⟩ := Finset.not_subset.1 hiss
    have hz : ∀ k : 𝓜.Name → Fin 𝓜.mξ, ((𝓜.mξ : ℂ)⁻¹ ^ Fintype.card 𝓜.Name) •
        ((∏ c ∈ 𝔉, rd5i_wt 𝓜 w ρ η (fun a => unitRoot 𝓜.mξ (k a)) c) *
          ∏ n ∈ D, (𝓜.xImp w ρ η n * (1 + MvPolynomial.C (unitRoot 𝓜.mξ (k n))))) = 0 := by
      intro k
      rw [Finset.prod_eq_zero hc (by rw [rd5i_wt, if_neg hcn]), zero_mul, smul_zero]
    rw [Finset.sum_congr rfl fun k _ => hz k, Finset.sum_const_zero]
    exact rd5i_LB_zero _ _

open Classical in
/-- **The cap lemma** (`packets.md:27–29`, V3 R5, binding change (d)): every monomial of the
hidden-data average `E` of `z`-degree `≤ H` has auxiliary degree `≤ (C+1)·(z-degree)`.  Proof: modulo
`z`-degree `> H`, the schedule average is the padded-disjoint implicit sum (§3); the `W`-average
keeps the support-disjoint issued families (`rd5i_Wavg`); after the name-phase average each
(family, implicit list) term has weight `≥ 0` (`rd5i_term_LB`). -/
theorem rd5i_cap {C : ℕ} (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (hoth : ∑ o, 𝓜.othLaw o = 1)
    (hpad : ∀ n a, 𝓜.nIv n = some a →
      𝓜.pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times))
    (hadm : ∀ n a, 𝓜.nIv n = some a → (a.cls = true ∨ a.off + 1 = a.len))
    (hxI : ∀ n, 𝓜.nIv n = none → 𝓜.xImp w ρ η n ∈ rd5i_I H)
    (hcs : ∀ a, (𝓜.csupp a).Nonempty) (hm : 2 ≤ 𝓜.mξ)
    (hWsum : ∑ k, 𝓜.Wp k = 1) (hW1 : ∑ k, (𝓜.Wp k : ℂ) * 𝓜.Wv k = 1)
    (hWb : ∀ b, 2 ≤ b → b ≤ Fintype.card (Finset 𝓜.Piece × Finset 𝓜.Name) →
      ∑ k, (𝓜.Wp k : ℂ) * 𝓜.Wv k ^ b = 0)
    (haux1 : ∀ R μ, μ ∈ (𝓜.wrec w ρ η R).support → μ 5 ≤ C * μ 3)
    (haux2 : ∀ n μ, μ ∈ (𝓜.xImp w ρ η n).support → μ 5 = 0 ∧ (𝓜.pad n).card ≤ μ 3) :
    ∀ μ ∈ (rd5i_E 𝓜 ξ w ρ η).support, μ 3 ≤ H → μ 5 ≤ (C + 1) * μ 3 := by
  set M : ℂ := (𝓜.mξ : ℂ)⁻¹ ^ Fintype.card 𝓜.Name with hM
  set QW : (𝓜.Name → ℂ) → RPol := fun ξ' => ∑ κ' : Fin (t + 1) → Fin 𝓜.WK,
    (∏ y, (𝓜.Wp (κ' y) : ℂ)) • 𝓜.Qiss w ρ η (fun y => 𝓜.Wv (κ' y)) ξ' with hQW
  set SS : (𝓜.Name → ℂ) → RPol := fun ξ' => ∑ s : Fin (t + 1) → Draw H,
    ((∏ τ, drawLaw ξ H (s τ) : ℝ) : ℂ) • rd5i_Sf 𝓜 ξ w ρ η s ξ' with hSSd
  set Impl : (𝓜.Name → ℂ) → RPol := fun ξ' =>
    ∑ D ∈ (univ : Finset (Finset 𝓜.Name)).filter (fun D : Finset 𝓜.Name =>
      (D : Set 𝓜.Name).Pairwise (fun a b => Disjoint (𝓜.pad a) (𝓜.pad b))),
      ∏ n ∈ D, (𝓜.xImp w ρ η n * (1 + MvPolynomial.C (ξ' n))) with hImpl
  -- (b) the average factorizes at each name-phase draw
  have hEb : rd5i_E 𝓜 ξ w ρ η = ∑ k : 𝓜.Name → Fin 𝓜.mξ,
      M • (QW (fun a => unitRoot 𝓜.mξ (k a)) * SS (fun a => unitRoot 𝓜.mξ (k a))) := by
    rw [rd5i_E_reindex 𝓜 ξ w ρ η hoth, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hQW, hSSd, Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ' _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, map_mul]
    ring
  -- (c) the schedule average modulo `z`-degree `> H`
  have hSS : ∀ ξ', SS ξ' - Impl ξ' ∈ rd5i_I H := by
    intro ξ'
    exact rd5i_sched_mod_I 𝓜.nIv 𝓜.pad hpad hadm hξ
      (fun n => 𝓜.xImp w ρ η n * (1 + MvPolynomial.C (ξ' n)))
      (fun n hn => Ideal.mul_mem_right _ _ (hxI n hn))
  -- (d) `E ≡ E'`
  set E' : RPol := ∑ k : 𝓜.Name → Fin 𝓜.mξ,
    M • (QW (fun a => unitRoot 𝓜.mξ (k a)) * Impl (fun a => unitRoot 𝓜.mξ (k a))) with hE'
  have hEE' : rd5i_E 𝓜 ξ w ρ η - E' ∈ rd5i_I H := by
    rw [hEb, hE', ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [← smul_sub, ← mul_sub, MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hSS _))
  -- (e)–(g) `E'` has weight `≥ 0`
  have hLB : rd5i_LB C 0 E' := by
    have hQW : ∀ ξ', QW ξ' = ∑ 𝔉 ∈ (univ : Finset (Finset (Finset 𝓜.Piece × Finset 𝓜.Name))).filter
          (fun 𝔉 : Finset (Finset 𝓜.Piece × Finset 𝓜.Name) =>
            (↑𝔉 : Set (Finset 𝓜.Piece × Finset 𝓜.Name)).Pairwise
            fun c c' => Disjoint (𝓜.clSupp c) (𝓜.clSupp c')),
        ∏ c ∈ 𝔉, rd5i_wt 𝓜 w ρ η ξ' c := fun ξ' => rd5i_Wavg 𝓜 w ρ η hWsum hW1 hWb ξ'
    rw [hE']
    simp only [hQW, hImpl, Finset.sum_mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine rd5i_LB_sum _ _ fun 𝔉 h𝔉 => ?_
    rw [Finset.sum_comm]
    refine rd5i_LB_sum _ _ fun D _ => ?_
    exact rd5i_term_LB 𝓜 w ρ η hcs hm haux1 haux2 𝔉 (Finset.mem_filter.1 h𝔉).2 D
  -- (h) conclusion
  intro μ hμ h3
  have hcoeff : AddMonoidAlgebra.coeff (rd5i_E 𝓜 ξ w ρ η) μ = AddMonoidAlgebra.coeff E' μ := by
    have := rd5i_coeff_of_mem_I hEE' h3
    rwa [MvPolynomial.coeff_sub, sub_eq_zero] at this
  have hμ' : μ ∈ E'.support := by
    rw [MvPolynomial.mem_support_iff, ← hcoeff]
    exact MvPolynomial.mem_support_iff.1 hμ
  have h0 := hLB μ hμ'
  simp only [rd5i_ω] at h0
  have : ((μ 5 : ℕ) : ℤ) ≤ (((C + 1) * μ 3 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast this

end Cap

/-! ## 6. Lemma PD in the quotient by `z`-degree `> H` -/

section PD

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)

theorem rd5i_mk_C {H : ℕ} (a : ℂ) :
    Ideal.Quotient.mkₐ ℂ (rd5i_I H) (MvPolynomial.C a) = algebraMap ℂ (RPol ⧸ rd5i_I H) a := by
  rw [← MvPolynomial.algebraMap_eq]
  exact AlgHom.commutes _ a

/-- **The placement data of Lemma PD at `e = 1`, in the quotient by `z`-degree `> H`**: Φ's term set
of `toPD`, the issued product `Q`, and the schedule product `S` (whose (L7) holds only at the retained
degrees, since names without a scheduled interval have padded length `> H`). -/
noncomputable def rd5i_pdQ (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) :
    PlacementData (RPol ⧸ rd5i_I H) where
  Piece := 𝓜.Piece
  Name := 𝓜.Name
  Site := Fin (t + 1)
  supp := 𝓜.supp
  pad := 𝓜.pad
  csupp := 𝓜.csupp
  valid := 𝓜.valid w ρ η
  wrec := fun R => Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wrec w ρ η R))
  xImp := fun a => Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.xImp w ρ η a))
  forbids := 𝓜.forbids w ρ η
  permForb := 𝓜.permForb w ρ η
  Pl := 𝓜.Pl
  split := 𝓜.split
  wPl := fun 𝔭 => Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wPl w ρ η 𝔭))
  PValid := 𝓜.PValid w ρ η
  m := 𝓜.mξ
  WK := 𝓜.WK
  Wp := 𝓜.Wp
  Wv := 𝓜.Wv
  Q := fun W ξ' => Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.Qiss w ρ η W ξ'))
  Sched := Fin (t + 1) → Draw H
  schedLaw := fun s => ∏ τ, drawLaw ξ H (s τ)
  S := fun s ξ' => Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (rd5i_Sf 𝓜 ξ w ρ η s ξ'))

open Classical in
/-- **The placement laws (L1)–(L7)** for `rd5i_pdQ`: (L1)–(L4), (L6) from RD4 (b) (`rd4`); (L5)
from the request expansion (issued ⊆ candidates, `reqexp`) and CERT (`cert`: a candidate with a
nonzero weight is issued); (L7) from the schedule identity (`rd5i_sched_mod_I`, `names`). -/
theorem rd5i_pdQ_laws (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.ΦHid) (L0 : PlacementLawsCore (𝓜.toPD ξ w ρ η))
    (hiss : 𝓜.issued w ρ η ⊆ (𝓜.toPD ξ w ρ η).candidates)
    (hcert : ∀ cl ∈ (𝓜.toPD ξ w ρ η).candidates, setE1 (𝓜.wrec w ρ η cl.1) ≠ 0 →
      cl ∈ 𝓜.issued w ρ η)
    (hpad : ∀ n a, 𝓜.nIv n = some a →
      𝓜.pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times))
    (hadm : ∀ n a, 𝓜.nIv n = some a → (a.cls = true ∨ a.off + 1 = a.len))
    (hxI : ∀ n, 𝓜.nIv n = none → 𝓜.xImp w ρ η n ∈ rd5i_I H) :
    PlacementLaws (rd5i_pdQ 𝓜 ξ w ρ η) where
  supp_nonempty := L0.supp_nonempty
  csupp_nonempty := L0.csupp_nonempty
  wrec_empty := by
    show Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wrec w ρ η ∅)) = 1
    rw [show setE1 (𝓜.wrec w ρ η ∅) = 1 from L0.wrec_empty, map_one]
  wrec_union := fun R₁ R₂ h => by
    show Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wrec w ρ η (R₁ ∪ R₂))) =
      Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wrec w ρ η R₁)) *
        Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wrec w ρ η R₂))
    rw [show setE1 (𝓜.wrec w ρ η (R₁ ∪ R₂)) = setE1 (𝓜.wrec w ρ η R₁) * setE1 (𝓜.wrec w ρ η R₂)
      from L0.wrec_union R₁ R₂ h, map_mul]
  wPl_split := fun 𝔭 => by
    show Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wPl w ρ η 𝔭)) =
      Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wrec w ρ η (𝓜.split 𝔭).1)) *
        ∏ a ∈ (𝓜.split 𝔭).2, Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.xImp w ρ η a))
    rw [show setE1 (𝓜.wPl w ρ η 𝔭) = setE1 (𝓜.wrec w ρ η (𝓜.split 𝔭).1) *
      ∏ a ∈ (𝓜.split 𝔭).2, setE1 (𝓜.xImp w ρ η a) from L0.wPl_split 𝔭, map_mul, map_prod]
  valid_empty := L0.valid_empty
  valid_union := L0.valid_union
  pvalid_iff := L0.pvalid_iff
  split_bijective := L0.split_bijective
  forbids_meets := L0.forbids_meets
  Q_eq := fun (W : Fin (t + 1) → ℂ) (ξ' : 𝓜.Name → ℂ) => by
    have hcand : (rd5i_pdQ 𝓜 ξ w ρ η).candidates = (𝓜.toPD ξ w ρ η).candidates := rfl
    show Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.Qiss w ρ η W ξ')) =
      ∏ c ∈ (rd5i_pdQ 𝓜 ξ w ρ η).candidates, (1 + (rd5i_pdQ 𝓜 ξ w ρ η).clusterWeight c ξ' *
        ∏ s ∈ (rd5i_pdQ 𝓜 ξ w ρ η).clusterSupp c, algebraMap ℂ (RPol ⧸ rd5i_I H) (W s))
    rw [hcand, rd5i_setE1_Qiss, map_prod]
    have hf : ∀ cl ∈ 𝓜.issued w ρ η, Ideal.Quotient.mkₐ ℂ (rd5i_I H)
        (1 + setE1 (𝓜.wrec w ρ η cl.1) * (∏ a ∈ cl.2, (-(MvPolynomial.C ((starRingEnd ℂ) (ξ' a))))) *
          ∏ s ∈ 𝓜.clSupp cl, MvPolynomial.C (W s)) =
        1 + (rd5i_pdQ 𝓜 ξ w ρ η).clusterWeight cl ξ' *
          ∏ s ∈ (rd5i_pdQ 𝓜 ξ w ρ η).clusterSupp cl, algebraMap ℂ (RPol ⧸ rd5i_I H) (W s) := by
      intro cl _
      simp only [map_add, map_one, map_mul, map_prod, map_neg, rd5i_mk_C,
        PlacementData.clusterWeight]
      rfl
    rw [Finset.prod_congr rfl hf]
    refine Finset.prod_subset hiss fun cl hcl hn => ?_
    have h0 : setE1 (𝓜.wrec w ρ η cl.1) = 0 := by
      by_contra h
      exact hn (hcert cl hcl h)
    show 1 + Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (𝓜.wrec w ρ η cl.1)) *
      (∏ a ∈ cl.2, (-(algebraMap ℂ (RPol ⧸ rd5i_I H) ((starRingEnd ℂ) (ξ' a))))) *
        ∏ s ∈ (rd5i_pdQ 𝓜 ξ w ρ η).clusterSupp cl, algebraMap ℂ (RPol ⧸ rd5i_I H) (W s) = 1
    rw [h0, map_zero, zero_mul, zero_mul, add_zero]
  m_ge := L0.m_ge
  Wp_sum := L0.Wp_sum
  W_mean := L0.W_mean
  W_mom := L0.W_mom
  S_avg := fun (ξ' : 𝓜.Name → ℂ) => by
    have h := rd5i_sched_mod_I 𝓜.nIv 𝓜.pad hpad hadm hξ
      (fun n => setE1 (𝓜.xImp w ρ η n) * (1 + MvPolynomial.C (ξ' n)))
      (fun n hn => Ideal.mul_mem_right _ _ (rd5i_setE1_mem_I (hxI n hn)))
    have h2 := (Ideal.Quotient.eq (I := rd5i_I H)).2 h
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ] at h2
    simp only [map_sum, map_smul, map_prod, map_mul, map_add, map_one, rd5i_mk_C] at h2
    show ∑ s : Fin (t + 1) → Draw H, ((∏ τ, drawLaw ξ H (s τ) : ℝ) : ℂ) •
        Ideal.Quotient.mkₐ ℂ (rd5i_I H) (setE1 (rd5i_Sf 𝓜 ξ w ρ η s ξ')) = _
    simp only [rd5i_setE1_Sf, map_prod, map_add, map_one, map_mul, map_sum, rd5i_mk_C]
    exact h2

open Classical in
/-- **Lemma PD at the retained degrees** (`AHPacket.PlacementSystem.packet_decomposition`,
reused, in the quotient by `z`-degree `> H`): `E` at `e = 1` is the valid-placement sum at `e = 1`
modulo `z`-degree `> H`. -/
theorem rd5i_pd (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (hoth : ∑ o, 𝓜.othLaw o = 1) (L : PlacementLaws (rd5i_pdQ 𝓜 ξ w ρ η)) :
    setE1 (rd5i_E 𝓜 ξ w ρ η) - setE1 (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) ∈
      rd5i_I H := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk ℂ]
  have hPD := PlacementSystem.packet_decomposition ⟨rd5i_pdQ 𝓜 ξ w ρ η, L⟩
  rw [rd5i_E_reindex 𝓜 ξ w ρ η hoth]
  simp only [map_sum, map_smul, map_mul]
  exact hPD

end PD

/-! ## 7. The identity (R24) at the retained degrees -/

theorem rd5i_coefRet_congr_setE1 {H : ℕ} {p q : RPol} (h : setE1 p - setE1 q ∈ rd5i_I H)
    (α : ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≤ H) (β : ℕ) : coefRet α k β p = coefRet α k β q := by
  have := rd5i_coeff_of_mem_I h (μ := retExp α k β) (by rw [rd5i_retExp_three]; exact hk)
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at this
  exact this

open Classical in
/-- **RD5 at one path** (the core of `rd5_identity`): from the named inputs, the trial means of
`S·D` (`hmean`, the frozen sub-node RD5-MEAN at this instance) and `k ≤ H`, the retained coefficient
of the valid-placement sum is the retained coefficient of the expectation of `Q·S·D`. -/
theorem rd5i_main {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hcap : (K.Caux + 1) * H ≤ cutL Ccap n s)
    (w : Word d t) (hw : P.live w) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid)
    (hmean : ∀ h : 𝓜.Hd, ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
            (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
        ∏ a ∈ retained h.1, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a))
    (α : ℕ × ℕ × ℕ) (k β : ℕ) (hk : k ≤ H) :
    coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
      ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
        ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
          ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
            coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) := by
  -- the named inputs used
  have L0 := hH.rd4 w ρ η
  have hoth : ∑ o, 𝓜.othLaw o = 1 := hH.oth.2
  have hpad : ∀ n a, 𝓜.nIv n = some a →
      𝓜.pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times) :=
    fun n a h => ((hH.names n).1 a h).1
  have hadm : ∀ n a, 𝓜.nIv n = some a → (a.cls = true ∨ a.off + 1 = a.len) := by
    intro n a h
    have h2 := ((hH.names n).1 a h).2.1
    cases hc : a.cls
    · exact Or.inr (h2 hc)
    · exact Or.inl rfl
  have hxI : ∀ n, 𝓜.nIv n = none → 𝓜.xImp w ρ η n ∈ rd5i_I H := by
    intro n hn
    rw [rd5i_mem_I]
    intro μ hμ
    have h1 := (hH.names n).2 hn
    have h2 := ((hH.aux w ρ η).2 n μ hμ).2
    omega
  -- the readout hidden data are inhabited (probability laws)
  have hWne : (univ : Finset (Fin 𝓜.WK)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := L0.Wp_sum
    change ∑ k, 𝓜.Wp k = 1 at this
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hOne : (univ : Finset 𝓜.Oth).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hoth
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨k₀, -⟩ := hWne
  obtain ⟨o₀, -⟩ := hOne
  have hm2 : 2 ≤ 𝓜.mξ := L0.m_ge
  let h₀ : 𝓜.Hd := (fun _ => Draw.none, fun _ => k₀, fun _ => ⟨0, by omega⟩, o₀)
  have hiss : 𝓜.issued w ρ η ⊆ (𝓜.toPD ξ w ρ η).candidates := (hH.reqexp w hw ρ η h₀).2
  -- Lemma PD at the retained degrees
  have L := rd5i_pdQ_laws 𝓜 ξ hξ w ρ η L0 hiss (hH.cert w ρ η) hpad hadm hxI
  have hPD := rd5i_pd 𝓜 ξ w ρ η hoth L
  -- the cap lemma
  have hcapE : ∀ μ ∈ (rd5i_E 𝓜 ξ w ρ η).support, μ 3 ≤ H → μ 5 ≤ cutL Ccap n s := by
    intro μ hμ h3
    have := rd5i_cap 𝓜 (C := K.Caux) ξ hξ w ρ η hoth hpad hadm hxI L0.csupp_nonempty hm2
      L0.Wp_sum L0.W_mean L0.W_mom (hH.aux w ρ η).1 (hH.aux w ρ η).2 μ hμ h3
    calc μ 5 ≤ (K.Caux + 1) * μ 3 := this
      _ ≤ (K.Caux + 1) * H := Nat.mul_le_mul_left _ h3
      _ ≤ cutL Ccap n s := hcap
  -- the right side: request expansion, trial means, `truncE` and linearity
  have hE0 : ∀ h : 𝓜.Hd, rd5i_E0 (rd5i_Sf 𝓜 ξ w ρ η h.1 (𝓜.ξof h)) := fun h =>
    rd5i_E0_Sf 𝓜 ξ w ρ η (fun n μ hμ => ((hH.aux w ρ η).2 n μ hμ).1) _ _
  have step : ∀ h : 𝓜.Hd, ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
        ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
          ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
            coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
      coefRet α k β (truncE (cutL Ccap n s) (𝓜.Qiss w ρ η (𝓜.Wof h) (𝓜.ξof h)) *
        rd5i_Sf 𝓜 ξ w ρ η h.1 (𝓜.ξof h)) := by
    intro h
    have e1 : ∀ hits : Fin (t + 1) → Fin (H + 1), ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
        ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
          coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
        coefRet α k β (truncE (cutL Ccap n s) (𝓜.Qiss w ρ η (𝓜.Wof h) (𝓜.ξof h)) *
          (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits)) := by
      intro hits
      rw [← (hH.reqexp w hw ρ η h).1, Finset.sum_mul]
      simp only [rd5i_coefRet_eq, map_sum, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    simp only [e1]
    have e2 : rd5i_Sf 𝓜 ξ w ρ η h.1 (𝓜.ξof h) = ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
          (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) := (hmean h).symm
    rw [e2, Finset.mul_sum]
    simp only [rd5i_coefRet_eq, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  have hrhs : ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
        ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
          ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
            coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
      coefRet α k β (truncE (cutL Ccap n s) (rd5i_E 𝓜 ξ w ρ η)) := by
    simp only [step]
    rw [rd5i_E, rd5i_truncE_sum_smul]
    simp only [rd5i_coefRet_eq, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [rd5i_truncE_mul _ _ _ (hE0 h)]
  rw [hrhs, rd5i_coefRet_truncE (H := H) _ hcapE α hk β]
  exact (rd5i_coefRet_congr_setE1 hPD α hk β).symm

/-! ## 8. The node theorem -/

open Classical in
/-- **RD5** (`readout.md:109–114`, (R24)), node form of the round-1 plan (`scratch/ahm2b/
PlanConvTest.lean` (3)): the frozen statement `rd5_identity` (`AHRDNodes.lean:362`) with the
may-assume sub-node RD5-MEAN `rd5_mean` (`AHRDNodes.lean:334`) as the explicit hypothesis
`H_rd5_mean`, specialised to the node's own `d, hd, V, …, B` (placed after those binders). -/
theorem rd5_identity {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (H_rd5_mean : ∀ (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ), RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      (0 < κ ∧ κ < 1) → (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) →
      ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd),
      ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
            (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
        ∏ a ∈ retained h.1, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a))
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hcap : (K.Caux + 1) * H ≤ cutL Ccap n s) :
    ∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (α : ℕ × ℕ × ℕ) (k β : ℕ),
      k ≤ H →
      coefRet α k β (∑ 𝔭 ∈ Finset.univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
        ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) := by
  intro w hw ρ η α k β hk
  exact rd5i_main hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hξ hcap w hw ρ η
    (H_rd5_mean 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hκ hc w ρ η) α k β hk

open Classical in
/-- **RD5**, the form requested by the round-1 workflow task: the implication
`rd5_mean → rd5_identity`, with the frozen statement of RD5-MEAN (`AHRDNodes.lean:334`) verbatim as
the first hypothesis (binders unused in its type renamed with `_`, alpha-equivalent) and then the
frozen statement of RD5 (`AHRDNodes.lean:362`) verbatim. -/
theorem rd5_identity_proof
    (H_rd5_mean : ∀ {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (_hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
      (_hκ : 0 < κ ∧ κ < 1) (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
      (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd),
      ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
            (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
        ∏ a ∈ retained h.1, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a))
    {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hξ : 0 < ξ ∧ ξ < 1) (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hcap : (K.Caux + 1) * H ≤ cutL Ccap n s) :
    ∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (α : ℕ × ℕ × ℕ) (k β : ℕ),
      k ≤ H →
      coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) =
        ∑ h : 𝓜.Hd, ((𝓜.hLaw ξ h : ℝ) : ℂ) * ∑ hits : Fin (t + 1) → Fin (H + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜.Qb w ρ η h x * 𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) :=
  rd5_identity hd (fun 𝓜' K' ε' ξ' Ccap' Dp' rb' bexp' n' s' T' R' hH' hκ' hc' =>
    H_rd5_mean hd 𝓜' K' ε' ξ' Ccap' Dp' rb' bexp' n' s' T' R' hH' hκ' hc')
    𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hξ hκ hc hcap

end CritFPTAS.AH.N
