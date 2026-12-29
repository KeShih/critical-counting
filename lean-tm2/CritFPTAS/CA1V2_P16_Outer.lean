import CritFPTAS.CA1V2_P16_Joint

/-!
# P16. Cover and joint labelling in required coefficients

A row table depends on the order of the unresolved side labels. Keep
the indicator for the entire list, even if two sides use one pivot.
Summing over distinct resolved lists then costs a single average.
The grid weight is computed separately from the actual lists of
declared sets, with each repeated demand counted at its own occurrence.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Outer
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SCAn.A20
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {d m : ℕ}
section General
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
local notation "K₀" => (D6.Grid L p x)
local notation "B₀" => (D3.Beta d x.t)

def volume (I : Part d x.t) := ((tags L x w I).map fun e => e.2.card).sum

def demands (I : Part d x.t) := ((tags L x w I).map fun e => e.1.card).sum

lemma service (I : Part d x.t) : demands L x w I =
    match D4.terminal I.hist with
    | .ob .. => 0
    | .wd _ => (I.recd.base.rows.filterMap (D4.tagOf x)).toFinset.card := by
  unfold demands tags D4.tagSets D4.declarations
  dsimp only
  cases D4.terminal I.hist <;> cases I.recd.base.strPiv <;>
    simp [List.map_map,Function.comp_def,D4.Declaration.tags]

lemma demand_bound (I : Part d x.t) : demands L x w I ≤ I.recd.base.rows.length := by
  rw [service]
  split
  · exact Nat.zero_le _
  · exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

lemma cover (he : 0 < (K₀).ε0) (η : Ω L p x) (I : Part d x.t) :
    ‖D8.coverFactor L p x w η I‖ ≤
      (a20C (K₀).ε0) ^ demands L x w I * Real.exp ((K₀).ε0 * volume L x w I) := by
  have hp := zero_le_one.trans (one_le_a20C he)
  have hx (a) : ‖D8.tagValue L p x η true a‖ ≤ (a20C (K₀).ε0) := by
    unfold D8.tagValue
    split
    · exact (a20X_mem hp _ _).le
    · rwa [norm_zero]
  have hy (a) : ‖D8.tagValue L p x η false a‖ ≤ Real.exp (K₀).ε0 := by
    unfold D8.tagValue
    split
    · exact (a20Y_mem _ _ _).le
    · rw [norm_zero]; positivity
  unfold D8.coverFactor demands volume
  generalize tags L x w I = es
  induction es with
  | nil => simp
  | cons e es ih =>
    have hx' : ‖∏ a ∈ e.1, D8.tagValue L p x η true a‖ ≤ (a20C (K₀).ε0) ^ e.1.card := by
      rw [norm_prod,← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => hx a)
    have hy' : ‖∏ a ∈ e.2, D8.tagValue L p x η false a‖ ≤
        Real.exp ((K₀).ε0 * e.2.card) := by
      rw [norm_prod,mul_comm,Real.exp_nat_mul,← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => hy a)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,norm_mul,Nat.cast_add,pow_add,
      mul_add,Real.exp_add]
    rw [mul_mul_mul_comm ((a20C (K₀).ε0) ^ e.1.card)]
    exact mul_le_mul (mul_le_mul hx' hy' (norm_nonneg _) (pow_nonneg hp _)) ih
      (norm_nonneg _) (mul_nonneg (pow_nonneg hp _) (Real.exp_pos _).le)

def slots (r : Replay d x.t) (β : B₀) :=
  (D8.sides r).map (D8.imageSlot x w r.src β)

def table (σ : Finset x.V) (r : Replay d x.t) (β : B₀) : ℝ :=
  match D9.layer L p r with
  | none => 0
  | some l => D9.evaluate r l (D3.physical x w r.src β σ)

def weight (σ : Finset x.V) (r : Replay d x.t) (a : List (Option ℕ)) : ℝ :=
  (∑ β : B₀, if slots x w r β = a then |table L p x w σ r β| else 0) / Fintype.card B₀

lemma nonneg (σ : Finset x.V) (r : Replay d x.t) (a : List (Option ℕ)) :
    0 ≤ weight L p x w σ r a := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg (fun _ _ => by split <;> simp)

lemma replay (η : Ω L p x) (I : Part d x.t) :
    ‖D9.replay L p x w η false I‖ ≤
      weight L p x w η.1.1 I.hist ((D8.resolved I).map some) := by
  have hs : ‖PhiIn.sgnC I.recd.base.sgn‖ = 1 := by
    unfold PhiIn.sgnC
    split <;> norm_num
  unfold D9.replay
  cases hl : D9.layer L p I.hist with
  | none => rw [norm_zero]; exact nonneg L p x w _ _ _
  | some l =>
    simp only [Bool.false_eq_true,if_false,norm_mul,hs,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun β _ => ?_)
    simp only [slots,table,hl]
    split <;> simp

/-- A single permutation is used for the full list of resolved slots. -/
lemma total (σ : Finset x.V) (r : Replay d x.t) (A : Finset (List (Option ℕ))) :
    ∑ a ∈ A, weight L p x w σ r a ≤
      (∑ β : B₀, |table L p x w σ r β|) / Fintype.card B₀ := by
  unfold weight
  rw [← Finset.sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun β _ => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact abs_nonneg _

def price (σ : Finset x.V) (I : Part d x.t) :=
  weight L p x w σ I.hist ((D8.resolved I).map some) *
    ((a20C (K₀).ε0) ^ demands L x w I * Real.exp ((K₀).ε0 * volume L x w I))

lemma bound (he : 0 < (K₀).ε0) (η : Ω L p x) (c : List (Part d x.t)) :
    ‖(c.map fun I => D9.replay L p x w η false I * D8.coverFactor L p x w η I).prod‖ ≤
      (c.map (price L p x w η.1.1)).prod := by
  induction c with
  | nil => simp
  | cons I c ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,norm_mul,norm_mul]
    have hr := replay L p x w η I
    exact mul_le_mul (mul_le_mul hr (cover L p x w he η I) (norm_nonneg _) (nonneg ..))
      ih (norm_nonneg _) (mul_nonneg (nonneg ..) (mul_nonneg
        (pow_nonneg (zero_le_one.trans (one_le_a20C he)) _) (Real.exp_pos _).le))

end General

section Implicit
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

lemma eps_pos : 0 < (K₀).ε0 := by
  exact div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd _))

lemma static (hr : 1 ≤ p.R) (I : Part d x.t) (hi : I ∈ parts L₀ p x)
    (hs : I.recd.base.implicitShape = true) (σ : Finset x.V) :
    price L₀ p x w σ I ≤ weight L₀ p x w σ I.hist ((D8.resolved I).map some) *
      Real.exp (D0.small hd ε / 2 * (I.recd.base.pad (L₀).block.toV1).card) := by
  have he : demands L₀ x w I = 0 := by
    rw [service]
    split
    · rfl
    rw [Finset.card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨r,hr',he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hq)
    simp only [IRec.implicitShape,Bool.and_eq_true] at hs
    have hh := List.all_eq_true.mp hs.1.1.2 r hr'
    simp only [RowD.isStatic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
    rcases hh.2 with h1|h1 <;> simp [D4.tagOf,h1] at he
  rw [price,he,pow_zero,one_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (nonneg ..)
  have hv := P6.tag_bound hd Q ε h p x hr w I hi hs
  rw [volume,Nat.cast_list_sum,List.map_map]
  refine le_trans (mul_le_mul_of_nonneg_left hv (eps_pos hd Q ε h p x).le) ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change D0.small hd ε / (2 * D0.tagPrice d (D0.small hd ε)) *
    D0.tagPrice d (D0.small hd ε) ≤ D0.small hd ε / 2
  have := D0.tagPrice_pos hd (D0.small hd ε)
  exact le_of_eq (by field_simp)

end Implicit

end CritFPTAS.CA1V2J.P16.Outer
end
