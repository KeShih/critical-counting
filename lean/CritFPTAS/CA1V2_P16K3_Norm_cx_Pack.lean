import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Budget
import CritFPTAS.CA1V2_P16K3_Norm_cx_Dual
import CritFPTAS.CA1V2_P16K_P3a_cx_Packing

/-!
# The two site packing problems

Optional components have a binary choice. For required components the unmarked
row ranges over individual components, while each marked row ranges over
ordered pairs. A pair charges each copy of every repeated site.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Dual
open Finset SCProb
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

section Pack
variable {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype C] (F : C → Finset I) (M : C → ℝ) (hM : ∀ c, 0 ≤ M c)

def count (c : C) (i : I) : ℝ := if i ∈ F c then 1 else 0

def discount (X : I → ℝ) (c : C) := M c * Real.exp (-(∑ i ∈ F c, X i))

omit [Fintype C] in
lemma count_sum (X : I → ℝ) (c : C) :
    ∑ i, count F c i * X i = ∑ i ∈ F c, X i := by
  simp only [count, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]

def single : Gas I C Bool where
  mult c a := if a then count F c else fun _ => 0
  wt c a := if a then M c else 1
  rate _ := 1
  cap := 1
  wt_nn c _a := ite_nonneg (hM c) zero_le_one
  rate_nn _ := zero_le_one
  cap_pos := zero_lt_one
  empty _ := ⟨false,rfl,fun _ => rfl⟩

lemma single_price (X : I → ℝ) :
    (single F M hM).price X = (∑ i, X i) + ∑ c, Real.log (1 + discount F M X c) := by
  simp only [Gas.price, Gas.Z, Gas.field, Fintype.sum_bool, single, discount,
    ↓reduceIte, Bool.false_eq_true, zero_mul, sum_const_zero, neg_zero, Real.exp_zero,
    one_mul, count_sum]
  exact congrArg _ (sum_congr rfl fun c _ => congrArg Real.log (add_comm _ _))

variable (free : C → Prop) (b : C → I) (marks : C → Finset J)

def u (i : I) (c : C) : ℝ := if free c ∧ b c = i then M c else 0
def v (j : J) (c : C) : ℝ := if j ∈ marks c then 2 ^ ((marks c).card - 1) * M c else 0

abbrev Choice (C : Type) := Option (C ⊕ C × C)

def pair : Gas I (I ⊕ J) (Choice C) where
  mult _ a := match a with
    | none => fun _ => 0
    | some (.inl c) => count F c
    | some (.inr (c,d)) => fun i => count F c i + count F d i
  wt j a := match a with
    | none => 1
    | some (.inl c) => Sum.elim (fun i => u M free b i c) (fun _ => 0) j
    | some (.inr (c,d)) => Sum.elim (fun _ => 0) (fun k => v M marks k c * v M marks k d) j
  rate := Sum.elim (fun _ => 4) (fun _ => 1)
  cap := 2
  wt_nn := by
    have hv (j : J) (c : C) : 0 ≤ v M marks j c :=
      ite_nonneg (mul_nonneg (by positivity) (hM c)) le_rfl
    rintro j (_ | (c | ⟨c,d⟩))
    · exact zero_le_one
    · cases j
      · exact ite_nonneg (hM c) le_rfl
      · exact le_rfl
    cases j with
    | inl i => exact le_rfl
    | inr k => exact mul_nonneg (hv k c) (hv k d)
  rate_nn j := by cases j <;> norm_num
  cap_pos := by norm_num
  empty _ := ⟨none,rfl,fun _ => rfl⟩

local notation "G" => (pair F M hM free b marks)

omit [Fintype J] in
lemma pair_left (X : I → ℝ) (i : I) :
    (G).Z X (.inl i) = 1 + ∑ c, u (discount F M X) free b i c := by
  simp only [Gas.Z, Gas.field, pair, Choice, Fintype.sum_option, Fintype.sum_sum_type,
    Sum.elim_inl, zero_mul, sum_const_zero, neg_zero, Real.exp_zero, one_mul, add_zero,
    count_sum, discount, u, ite_mul]

omit [Fintype J] in
lemma pair_right (X : I → ℝ) (j : J) :
    (G).Z X (.inr j) = 1 + (∑ c, v (discount F M X) marks j c) ^ 2 := by
  simp only [Gas.Z, Gas.field, pair, Choice, Fintype.sum_option, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inr, zero_mul, sum_const_zero, neg_zero, Real.exp_zero,
    one_mul, zero_add, add_mul, sum_add_distrib, count_sum, neg_add, Real.exp_add]
  rw [sq, sum_mul_sum]
  refine congrArg (1 + ·) (sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_)
  unfold v discount
  split_ifs <;> ring

lemma pair_price (X : I → ℝ) :
    (G).price X = 2 * ((∑ i, X i) + 2 * ∑ i, Real.log (1 + ∑ c, u (discount F M X) free b i c)) +
      ∑ j, Real.log (1 + (∑ c, v (discount F M X) marks j c) ^ 2) := by
  rw [Gas.price, Fintype.sum_sum_type]
  simp only [pair_left, pair_right, show (G).rate = Sum.elim (fun _ => 4) (fun _ => 1) from rfl,
    show (G).cap = 2 from rfl, Sum.elim_inl, Sum.elim_inr, one_mul, ← mul_sum]
  ring

variable (δ : ℝ) (U S : Finset C) (H : I → ℝ)
local notation "K" => (Sum.elim (fun c : ↥U => Subtype.val c) (fun c : ↥S => Subtype.val c))
local notation "W" => (Split.discounted F M δ)

def two : Gas I (↥U ⊕ ↥S) Bool :=
  single (fun c => F (K c)) (fun c => W H (K c))
    (fun c => Split.discounted_nn F M _ hM H (K c))

omit [Fintype C] in
lemma two_price (X : I → ℝ) :
    (two F M hM δ U S H).price X =
      (∑ i, X i) + ((∑ c ∈ U, Real.log (1 + W (H + X) c)) +
        ∑ c ∈ S, Real.log (1 + W (H + X) c)) := by
  have he (c : C) : W H c * Real.exp (-(∑ i ∈ F c, X i)) = W (H + X) c := by
    simp only [Split.discounted, Pi.add_apply, sum_add_distrib, neg_add, Real.exp_add]
    ring
  rw [two, single_price, Fintype.sum_sum_type]
  simp only [discount, he]
  exact congrArg _ (congrArg₂ (· + ·)
    (sum_attach U (fun c => Real.log (1 + W (H + X) c)))
    (sum_attach S (fun c => Real.log (1 + W (H + X) c))))

end Pack

section Concrete
open AH SCB25 ReadoutAsm CA2 SC.Phi Predict P16 P16K P16K2 P16K2S
open altAgy altAgy.W2 P16K.P3acx

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "Γ" => (Comp hd Q ε h p x w)
local notation "T" => (Fin (x.t+1))
local notation "U" => (u4EOptComps hd Q ε h p x w)
local notation "S" => (shortOrMultiOptComps hd Q ε h p x w)
local notation "F" => (V2CX.sites hd Q ε h p x w)
local notation "R" => (atRadius hd Q ε h p x w η a)
local notation "M" => (Split.discounted F R (δK hd ε h))
def optional (H : Site' x → ℝ) : Gas (Site' x) (↥U ⊕ ↥S) Bool :=
  two F R (atRadius_nn hd Q ε h p x w η a) (δK hd ε h) U S H

lemma optional_price (H X : Site' x → ℝ) :
    (optional hd Q ε h p x w η a H).price X =
      (∑ i, X i) + ((∑ c ∈ U, Real.log (1 + M (H + X) c)) +
        ∑ c ∈ S, Real.log (1 + M (H + X) c)) :=
  two_price F R (atRadius_nn hd Q ε h p x w η a) (δK hd ε h) U S H X

variable (z : ℂ) (D : Fin (x.t+1) → ℝ) (b : Comp hd Q ε h p x w → Fin (x.t+1))
local notation "A" => (mass hd Q ε h p x z w η a)
local notation "L" => (fun c : Γ => fp hd Q ε h p x w (Subtype.val c))
local notation "m₀" => (marksC hd Q ε h p x w)
local notation "W" => (Budget.unpaid hd Q ε h p x w)

def required : Gas T (T ⊕ Fin x.t) (Choice Γ) :=
  pair L (A D) (mass_nn hd Q ε h p x z w η a D) W b m₀

lemma required_price (X : T → ℝ) :
    (required hd Q ε h p x w η a z D b).price X =
      2 * ((∑ i, X i) + 2 * ∑ i, extra hd Q ε h p x z w η a (D + X) b i) +
        ∑ j, Real.log (1 + markedAt hd Q ε h p x z w η a (D + X) j ^ 2) := by
  have he : discount L (A D) X = A (D + X) := by
    funext c
    simp only [discount, mass, Pi.add_apply, sum_add_distrib, neg_add, Real.exp_add]
    ring
  rw [required, pair_price, he]
  simp_rw [extra,Budget.unmarked_eq]
  rfl

end Concrete
end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Dual
end
