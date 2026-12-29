import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace CritFPTAS.Azuma

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {k : ℕ}

/-- `X` depends only on the coordinates `≤ j`. -/
def Local (j : Fin k) (X : (Fin k → α) → ℝ) : Prop :=
  ∀ ω ω' : Fin k → α, (∀ i, i ≤ j → ω i = ω' i) → X ω = X ω'

/-- The average of `X` over the coordinate `j`. -/
noncomputable def avg (j : Fin k) (X : (Fin k → α) → ℝ) (ω : Fin k → α) : ℝ :=
  (∑ a : α, X (Function.update ω j a)) / Fintype.card α

/-- Pointwise Hoeffding bound by convexity of `exp`. -/
private lemma exp_mul_le (l x : ℝ) (hx : |x| ≤ 1) :
    Real.exp (l * x) ≤ (1 + x) / 2 * Real.exp l + (1 - x) / 2 * Real.exp (-l) := by
  have h := abs_le.mp hx
  have hc := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ (-l))
    (show (0 : ℝ) ≤ (1 + x) / 2 by linarith) (show (0 : ℝ) ≤ (1 - x) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at hc
  have e : l * x = (1 + x) / 2 * l + (1 - x) / 2 * -l := by ring
  rw [e]
  exact hc

omit [DecidableEq α] in
/-- Hoeffding's lemma for a centered function on a finite set, uniform weights. -/
private lemma hoeffding (l : ℝ) (x : α → ℝ) (hsum : ∑ a, x a = 0) (hx : ∀ a, |x a| ≤ 1) :
    ∑ a, Real.exp (l * x a) ≤ Fintype.card α * Real.exp (l ^ 2 / 2) := by
  calc ∑ a, Real.exp (l * x a)
      ≤ ∑ a, ((1 + x a) / 2 * Real.exp l + (1 - x a) / 2 * Real.exp (-l)) :=
        sum_le_sum fun a _ => exp_mul_le l (x a) (hx a)
    _ = Fintype.card α * Real.cosh l := by
        have : ∀ a, (1 + x a) / 2 * Real.exp l + (1 - x a) / 2 * Real.exp (-l)
            = (Real.exp l + Real.exp (-l)) / 2 + x a * ((Real.exp l - Real.exp (-l)) / 2) := by
          intro a; ring
        simp_rw [this, sum_add_distrib, ← sum_mul, hsum, Real.cosh_eq]
        simp
    _ ≤ Fintype.card α * Real.exp (l ^ 2 / 2) := by
        gcongr; exact Real.cosh_le_exp_half_sq l

omit [DecidableEq α] [Nonempty α] in
/-- Regrouping a sum by resampling coordinate `j`. -/
private lemma sum_update (j : Fin k) (g : (Fin k → α) → ℝ) :
    ∑ ω, ∑ a, g (Function.update ω j a) = Fintype.card α * ∑ ω, g ω := by
  let e : (Fin k → α) × α ≃ (Fin k → α) × α :=
    { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  rw [← Fintype.sum_prod_type',
    Fintype.sum_equiv e (fun p => g (Function.update p.1 j p.2)) (fun q => g q.1) (fun p => rfl),
    Fintype.sum_prod_type]
  simp [mul_sum]

/-- **Azuma–Hoeffding**, counting form. -/
theorem azuma (X : Fin k → (Fin k → α) → ℝ) (hloc : ∀ j, Local j (X j))
    (hmean : ∀ j ω, avg j (X j) ω = 0) (hbd : ∀ j ω, |X j ω| ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter (fun ω => t ≤ ∑ j, X j ω)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ k * Real.exp (-t ^ 2 / (2 * k)) := by
  have hcard : ((univ.filter (fun ω => t ≤ ∑ j, X j ω)).card : ℝ) ≤ (Fintype.card α : ℝ) ^ k := by
    have := card_filter_le (univ : Finset (Fin k → α)) (fun ω => t ≤ ∑ j, X j ω)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simpa using hcard
  rcases ht.eq_or_lt with ht0 | ht0
  · subst ht0; simpa using hcard
  have hcpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  set l : ℝ := t / k with hl_def
  have hl : 0 ≤ l := by positivity
  set S : ℕ → (Fin k → α) → ℝ := fun m ω => ∑ j : Fin k, if (j : ℕ) < m then X j ω else 0 with hS_def
  have hind : ∀ m, m ≤ k → ∑ ω, Real.exp (l * S m ω) ≤
      (Fintype.card α : ℝ) ^ k * Real.exp (m * (l ^ 2 / 2)) := by
    intro m
    induction m with
    | zero => intro _; simp [S]
    | succ m ih =>
      intro hm
      obtain ⟨j, hj⟩ : ∃ j : Fin k, (j : ℕ) = m := ⟨⟨m, hm⟩, rfl⟩
      have hS : ∀ ω, S (m + 1) ω = S m ω + X j ω := by
        intro ω
        have : ∀ i : Fin k, (if (i : ℕ) < m + 1 then X i ω else 0) =
            (if (i : ℕ) < m then X i ω else 0) + (if i = j then X i ω else 0) := by
          intro i
          have hij : i = j ↔ (i : ℕ) = m := by rw [Fin.ext_iff, hj]
          rw [if_congr hij rfl rfl]
          split_ifs <;> first | omega | simp
        simp only [S, this, sum_add_distrib, sum_ite_eq']
        simp
      have hloc' : ∀ ω a, S m (Function.update ω j a) = S m ω := by
        intro ω a
        simp only [S]
        refine sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · apply hloc i
          intro i' hi'
          have hne : i' ≠ j := by
            intro h
            rw [h, Fin.le_iff_val_le_val] at hi'
            omega
          exact Function.update_of_ne hne a ω
        · rfl
      have key : (Fintype.card α : ℝ) * ∑ ω, Real.exp (l * S (m + 1) ω) ≤
          (Fintype.card α : ℝ) * (Real.exp (l ^ 2 / 2) * ∑ ω, Real.exp (l * S m ω)) := by
        rw [← sum_update j]
        calc ∑ ω, ∑ a, Real.exp (l * S (m + 1) (Function.update ω j a))
            = ∑ ω, Real.exp (l * S m ω) * ∑ a, Real.exp (l * X j (Function.update ω j a)) := by
              refine sum_congr rfl fun ω _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun a _ => ?_
              rw [hS, hloc', mul_add, Real.exp_add]
          _ ≤ ∑ ω, Real.exp (l * S m ω) * (Fintype.card α * Real.exp (l ^ 2 / 2)) := by
              gcongr with ω
              apply hoeffding
              · have := hmean j ω
                unfold avg at this
                rwa [div_eq_zero_iff, or_iff_left hcpos.ne'] at this
              · intro a; exact hbd _ _
          _ = _ := by rw [← sum_mul]; ring
      have h1 := le_of_mul_le_mul_left key hcpos
      calc _ ≤ _ := h1
        _ ≤ Real.exp (l ^ 2 / 2) * ((Fintype.card α : ℝ) ^ k * Real.exp (m * (l ^ 2 / 2))) := by
            gcongr; exact ih (Nat.le_of_succ_le hm)
        _ = _ := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            push_cast; ring
  have hSk : ∀ ω, S k ω = ∑ j, X j ω := by
    intro ω; simp [S]
  have hmarkov : ((univ.filter (fun ω => t ≤ ∑ j, X j ω)).card : ℝ) * Real.exp (l * t) ≤
      ∑ ω, Real.exp (l * S k ω) := by
    calc _ = ∑ ω ∈ univ.filter (fun ω => t ≤ ∑ j, X j ω), Real.exp (l * t) := by simp
      _ ≤ ∑ ω ∈ univ.filter (fun ω => t ≤ ∑ j, X j ω), Real.exp (l * S k ω) := by
        apply sum_le_sum
        intro ω hω
        rw [mem_filter] at hω
        rw [hSk]
        gcongr
        exact hω.2
      _ ≤ ∑ ω, Real.exp (l * S k ω) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
  have hk' := hind k le_rfl
  have hexp : Real.exp (k * (l ^ 2 / 2)) = Real.exp (-t ^ 2 / (2 * k)) * Real.exp (l * t) := by
    rw [← Real.exp_add]
    congr 1
    rw [hl_def]
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hexp, ← mul_assoc] at hk'
  exact le_of_mul_le_mul_right (hmarkov.trans hk') (Real.exp_pos _)

omit [DecidableEq α] [Nonempty α] in
private lemma avg_local {j : Fin k} {g : (Fin k → α) → ℝ} (hg : Local j g) :
    Local j (avg j g) := by
  intro ω ω' h
  unfold avg
  congr 1
  refine sum_congr rfl fun a _ => hg _ _ fun i hi => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij, h i hi]

omit [DecidableEq α] in
private lemma avg_avg (j : Fin k) (g : (Fin k → α) → ℝ) (ω : Fin k → α) :
    avg j (avg j g) ω = avg j g ω := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [avg, Function.update_idem, sum_const, card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq α] [Nonempty α] in
private lemma avg_sub (j : Fin k) (g h : (Fin k → α) → ℝ) (ω : Fin k → α) :
    avg j (fun ω => g ω - h ω) ω = avg j g ω - avg j h ω := by
  simp only [avg, sum_sub_distrib, sub_div]

omit [DecidableEq α] in
private lemma avg_bounds {j : Fin k} {g : (Fin k → α) → ℝ} (h0 : ∀ ω, 0 ≤ g ω)
    (h1 : ∀ ω, g ω ≤ 1) (ω : Fin k → α) : 0 ≤ avg j g ω ∧ avg j g ω ≤ 1 := by
  unfold avg
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  constructor
  · exact div_nonneg (sum_nonneg fun a _ => h0 _) hc.le
  · rw [div_le_one hc]
    calc ∑ a, g (Function.update ω j a) ≤ ∑ _a : α, (1 : ℝ) := sum_le_sum fun a _ => h1 _
      _ = Fintype.card α := by simp

/-- Lower-tail form for adapted `[0, 1]`-valued increments: the sum rarely falls `t` below the sum
of its one-step conditional means. -/
theorem azuma_lower (f : Fin k → (Fin k → α) → ℝ) (hloc : ∀ j, Local j (f j))
    (hbd : ∀ j ω, 0 ≤ f j ω ∧ f j ω ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ((univ.filter (fun ω => ∑ j, f j ω + t ≤ ∑ j, avg j (f j) ω)).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ k * Real.exp (-t ^ 2 / (2 * k)) := by
  have hloc' : ∀ j, Local j (fun ω => avg j (f j) ω - f j ω) := fun j ω ω' h => by
    simp only
    rw [avg_local (hloc j) ω ω' h, hloc j ω ω' h]
  have hmean' : ∀ j ω, avg j (fun ω => avg j (f j) ω - f j ω) ω = 0 := fun j ω => by
    rw [avg_sub, avg_avg, sub_self]
  have hbd' : ∀ j ω, |avg j (f j) ω - f j ω| ≤ 1 := fun j ω => by
    have h1 := avg_bounds (j := j) (fun ω => (hbd j ω).1) (fun ω => (hbd j ω).2) ω
    have h2 := hbd j ω
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h := azuma _ hloc' hmean' hbd' t ht
  have hfilt : univ.filter (fun ω => ∑ j, f j ω + t ≤ ∑ j, avg j (f j) ω) =
      univ.filter (fun ω => t ≤ ∑ j, (avg j (f j) ω - f j ω)) :=
    filter_congr fun ω _ => by
      rw [sum_sub_distrib]; constructor <;> intro h <;> linarith
  rw [hfilt]
  exact h

end CritFPTAS.Azuma
