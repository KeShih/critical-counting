import CriticalCounting.Walks.Prop31.Top.ScaleTail
import CriticalCounting.Walks.Prop31.Top.Tab
import CriticalCounting.Walks.Prop31.Top.Error
import CriticalCounting.Walks.Prop31.Top.Comp

/-!
# Walks/Prop31/Top/Assemble: the approximant for one instance

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
paragraph "The projections" (`paper/critical-counting-walks.tex`, l. 379):

> What remains is determined by the endpoints and the midpoints of the active intervals. For an
> active set `A` the projection has sup norm at most `2^{|A|}` as an operator, by expanding the
> factors `1 − E_I`. Hence it suffices to bound by `e^{−5L}` the squared mass with more than `P`
> active intervals at any one scale. The intersection then loses at most `O(L)e^{−5L}` in squared
> norm and keeps `O(LP)` positions. Tabulating each projection on these positions and summing over
> at most `(2n+4)^{O(1+LP)}` possible active sets gives the coefficient bound. This is a
> complex-linear projection preserving real functions.

## Formalization

`approx_instance`: for one directed query and depth `t`, if at every scale the tail mass of the
readout beyond `Pa` active intervals is at most `ε`, the cylinder combination
  `α = ∑_{A ∈ adm t Pa} tabC (keep t A) (g_A)`
(the components with at most `Pa` active intervals per scale, each tabulated on the endpoints `0`,
`t` and the midpoints of its active intervals) has
* order `≤ 2 + nsc t · Pa`,
* coefficient sum `≤ (|ivs t| + 1)^{nsc t·Pa} (1 + (t+1)|V|(d+1))^{2 + nsc t·Pa} 2^{nsc t·Pa}`,
* squared `µ_t`-error `≤ nsc t · ε`.

The paper's remark that the projection is complex-linear and preserves real functions is not
needed: `Prop31At` asks for complex coefficients and real parts are taken in
`Prop31At.real_approx`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset CriticalCounting CriticalCounting.Walks.HardCore
open scoped IsMulCommutative

/-- `B_h(m) ≤ (m + 1)^h`: the number of subsets of size `≤ h` of an `m`-set. -/
lemma Bker_le_pow (h m : ℕ) : Bker h m ≤ (m + 1) ^ h := by
  rw [Bker_eq, add_pow]
  apply sum_le_sum
  intro j hj
  have hjh : j ≤ h := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [one_pow, mul_one]
  calc m.choose j ≤ m ^ j := Nat.choose_le_pow m j
    _ ≤ m ^ j * h.choose j := Nat.le_mul_of_pos_right _ (Nat.choose_pos hjh)

/-- The positions kept by the component with active set `A`: `0`, `t` and the midpoints. -/
def keep (t : ℕ) (A : Finset (ℕ × ℕ)) : Finset ℕ :=
  (insert 0 (insert t (A.image mid))).filter (· ≤ t)

lemma keep_le (t : ℕ) (A : Finset (ℕ × ℕ)) : ∀ j ∈ keep t A, j ≤ t := fun _ hj =>
  (mem_filter.1 hj).2

lemma card_keep_le (t : ℕ) (A : Finset (ℕ × ℕ)) : #(keep t A) ≤ 2 + #A := by
  unfold keep
  refine (card_filter_le _ _).trans ?_
  refine (card_insert_le _ _).trans ?_
  have := (card_insert_le t (A.image mid)).trans (Nat.succ_le_succ (card_image_le (s := A)
    (f := mid)))
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

/-- A component of the readout depends only on the darts at `keep t A`. -/
theorem dep_component (hP : PortInj P) {t : ℕ} (f : (Fin d → ℂ) → ℂ) {A : Finset (ℕ × ℕ)}
    (hA : A ⊆ ivs t) :
    (nomChain P st t).DepOn ↑(keep t A)
      ((famT P st t).act ((famT P st t).comp (ivs t) A) (rd P st t f)) := by
  have h := (nomChain P st t).dep_comp (lo_le_hi t) (lam t) hA (R₀ := Set.Iic t)
    (fun i _ => ⟨lo_le t i, hi_le t i⟩) (rd_dep P st hP f)
  refine h.mono ?_
  rintro j ⟨hjt, hno⟩
  have hjt : j ≤ t := hjt
  rw [mem_coe]
  unfold keep
  rw [mem_filter]
  refine ⟨?_, hjt⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact mem_insert_self _ _
  rcases eq_or_lt_of_le hjt with rfl | hjt'
  · exact mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨i, hi, h1, h2, h3⟩ := exists_mid hj0 hjt'
  have hiA : i ∈ A := by
    by_contra hiA
    exact hno i (mem_sdiff.2 ⟨hi, hiA⟩) ⟨h1, h2⟩
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨i, hiA, h3⟩))

lemma mem_adm {t Pa : ℕ} {A : Finset (ℕ × ℕ)} (hA : A ∈ adm t Pa) :
    A ⊆ ivs t ∧ #A ≤ nsc t * Pa := by
  rw [adm, mem_filter, mem_powerset] at hA
  exact ⟨hA.1, card_le_of_scale hA.1 hA.2⟩

lemma card_adm_le (t Pa : ℕ) : #(adm t Pa) ≤ (#(ivs t) + 1) ^ (nsc t * Pa) := by
  calc #(adm t Pa) ≤ #((ivs t).powerset.filter fun A => #A ≤ nsc t * Pa) := by
        apply card_le_card
        intro A hA
        rw [mem_filter]
        exact ⟨adm_subset t Pa hA, (mem_adm hA).2⟩
    _ = Bker (nsc t * Pa) #(ivs t) := card_powerset_filter_le _ _
    _ ≤ _ := Bker_le_pow _ _

/-- **The approximant for one instance.** -/
theorem approx_instance (hd : 2 ≤ d) (hP : PortInj P) (hs : P.Good st)
    {U : Set (Fin d → ℂ)} (hU : ∀ y ∈ realBox d, ofRealVec y ∈ U) {f : (Fin d → ℂ) → ℂ}
    (hf1 : ∀ z ∈ U, ‖f z‖ ≤ 1) (t Pa : ℕ) {ε : ℝ}
    (htail : ∀ m ∈ Icc 1 (nsc t), tailMass P st t m Pa (rd P st t f) ≤ ε) :
    ∃ α : Pat V d t → ℂ, (∀ c, 2 + nsc t * Pa < order c → α c = 0) ∧
      ∑ c, ‖α c‖ ≤ ((#(ivs t) : ℝ) + 1) ^ (nsc t * Pa) *
        (1 + (t + 1) * (Fintype.card V * (d + 1)) : ℝ) ^ (2 + nsc t * Pa) * 2 ^ (nsc t * Pa) ∧
      l2 (Hist.mu P st t)
        (fun w => ‖linCylC P st α w - f (ofRealVec (childAngles P st t w))‖) ^ 2
        ≤ nsc t * ε := by
  set F := famT P st t with hF
  set g := rd P st t f with hg
  set gA : Finset (ℕ × ℕ) → Word d t → ℂ := fun A => F.act (F.comp (ivs t) A) g with hgA
  set α : Pat V d t → ℂ := fun c => ∑ A ∈ adm t Pa, tabC P st (keep t A) (gA A) c with hα
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdt : (0 : ℝ) < (d : ℝ) ^ t := pow_pos hd0 t
  have hg1 : ∀ w, ‖g w‖ ≤ 1 := norm_rd_le P st hd hs hU hf1
  have hgA1 : ∀ A w, ‖gA A w‖ ≤ 2 ^ #A := fun A w => by
    have := CommFam.norm_act_comp_le (F := F) (ivs t) A zero_le_one hg1 w
    rwa [mul_one] at this
  refine ⟨α, ?_, ?_, ?_⟩
  · -- order
    intro c hc
    apply sum_eq_zero
    intro A hA
    by_contra hne
    have h1 := tabC_order P st hne
    have h2 := card_keep_le t A
    have h3 := (mem_adm hA).2
    omega
  · -- coefficient sum
    set N : ℝ := (1 + (t + 1) * (Fintype.card V * (d + 1)) : ℝ) ^ (2 + nsc t * Pa) with hN
    have hcount : ∀ A ∈ adm t Pa,
        (#(univ.filter fun c : Pat V d t => order c ≤ #(keep t A)) : ℝ) ≤ N := by
      intro A hA
      have h1 : #(univ.filter fun c : Pat V d t => order c ≤ #(keep t A))
          ≤ #(univ.filter fun c : Pat V d t => order c ≤ 2 + nsc t * Pa) := by
        apply card_le_card
        intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        have := card_keep_le t A
        have := (mem_adm hA).2
        omega
      have h2 := card_pat_le (V := V) (d := d) t (2 + nsc t * Pa)
      rw [hN]
      exact_mod_cast h1.trans h2
    calc ∑ c, ‖α c‖ ≤ ∑ c, ∑ A ∈ adm t Pa, ‖tabC P st (keep t A) (gA A) c‖ :=
          sum_le_sum fun c _ => norm_sum_le _ _
      _ = ∑ A ∈ adm t Pa, ∑ c, ‖tabC P st (keep t A) (gA A) c‖ := sum_comm
      _ ≤ ∑ A ∈ adm t Pa,
            (#(univ.filter fun c : Pat V d t => order c ≤ #(keep t A)) : ℝ) * 2 ^ #A :=
          sum_le_sum fun A _ => sum_norm_tabC_le P st (by positivity) (hgA1 A)
      _ ≤ ∑ _A ∈ adm t Pa, N * 2 ^ (nsc t * Pa) := by
          apply sum_le_sum
          intro A hA
          apply mul_le_mul (hcount A hA) _ (by positivity) (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (mem_adm hA).2
      _ = #(adm t Pa) * (N * 2 ^ (nsc t * Pa)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((#(ivs t) : ℝ) + 1) ^ (nsc t * Pa) * (N * 2 ^ (nsc t * Pa)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_adm_le t Pa
      _ = _ := by ring
  · -- error
    set v : Word d t → ℂ := ∑ A ∈ adm t Pa, gA A with hv
    have hlive : ∀ w, (P.runF st t w).isSome → linCylC P st α w = v w := by
      intro w hw
      rw [hα, linCylC_sum, hv, Finset.sum_apply]
      exact sum_congr rfl fun A hA =>
        linCylC_tabC P st (keep_le t A) (dep_component P st hP f (mem_adm hA).1) hw
    have herr := CommFam.nsq_err_le F t Pa g
    have hscale : ∀ m ∈ Icc 1 (nsc t),
        ∑ B ∈ (scale t m).powerset.filter (fun B => Pa < #B),
          nsq (F.act (F.comp (scale t m) B) g) ≤ ε * (d : ℝ) ^ t := by
      intro m hm
      have := htail m hm
      unfold tailMass at this
      rwa [div_le_iff₀ hdt] at this
    have hsum : nsq (g - v) ≤ nsc t * ε * (d : ℝ) ^ t := by
      refine herr.trans ((sum_le_sum hscale).trans (le_of_eq ?_))
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    have hl2 : l2 (Hist.mu P st t)
        (fun w => ‖linCylC P st α w - f (ofRealVec (childAngles P st t w))‖) ^ 2
        ≤ nsq (g - v) / (d : ℝ) ^ t := by
      rw [l2_sq (Hist.mu_nonneg P st t), nsq, sum_div]
      apply sum_le_sum
      intro w _
      by_cases hw : (P.runF st t w).isSome
      · rw [hlive w hw, ← rd_of_live P st f hw, ← hg]
        have hmu : Hist.mu P st t w = ((d : ℝ)⁻¹) ^ t := by simp [Hist.mu, hw]
        rw [hmu, Pi.sub_apply, norm_sub_rev, inv_pow, div_eq_inv_mul]
      · have hmu : Hist.mu P st t w = 0 := by simp [Hist.mu, hw]
        rw [hmu, zero_mul]
        positivity
    calc _ ≤ nsq (g - v) / (d : ℝ) ^ t := hl2
      _ ≤ nsc t * ε * (d : ℝ) ^ t / (d : ℝ) ^ t := div_le_div_of_nonneg_right hsum hdt.le
      _ = nsc t * ε := by field_simp

end CriticalCounting.Walks.Prop31.Top
