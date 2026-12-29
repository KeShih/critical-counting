import CritFPTAS.CA1V2_P16_Price

/-!
# P16. Tying free priorities

For nonzero inner products a common set of occupied sites must exist.
It contains the singleton sites of both copies and lies in both
supports. Repetitions in the initial list are allowed. After the
signed sum in each key, take two copies of each allowed support.

A sufficient one-copy estimate takes out the component incident
to a prescribed site, including any other marked sites it carries.
Cauchy–Schwarz charges its total weight squared. This works even
when weights of prescribed sets do not factor over their sites.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Copies
open Finset AH SCB25 ReadoutAsm CA2
open scoped ComplexConjugate
set_option maxHeartbeats 450000
variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

section Tie
variable (P : DirectedProblem V d) (w : Word d t) (K : Finset (Key d t)) (b : Key d t → ℂ)

def Allows (k : Key d t) (J : Finset (Fin t)) : Prop :=
  J ⊆ support k ∧ ∀ j, (Fin.rev j).val ∉ permBare P w → ∀ v, k j = [v] → j ∈ J

lemma allows_inter {k l : Key d t} (h : Hits P w k l) :
    Allows P w k (support k ∩ support l) := by
  refine ⟨inter_subset_left,fun j hj v hv => mem_inter.mpr ⟨?_,?_⟩⟩
  · simp [support,hv]
  · exact mem_filter.mpr ⟨mem_univ _,h j hj v hv⟩

lemma allows_simple {k : Key d t} (h : Simple P w k) (J : Finset (Fin t)) :
    Allows P w k J ↔ J = support k := by
  constructor
  · intro a
    refine Subset.antisymm a.1 fun j hj => ?_
    obtain ⟨hj',v,hv⟩ := h j hj
    exact a.2 j hj' v hv
  · rintro rfl
    exact ⟨Subset.rfl, fun j _ v hv => by simp [support,hv]⟩

open Classical in
def contribution (J : Finset (Fin t)) (k : Key d t) :=
  if Allows P w k J then ‖b k‖ else 0

local notation "c₀" => (contribution P w b)

def mass (J : Finset (Fin t)) := ∑ k ∈ K, c₀ J k

lemma c_nonneg (J : Finset (Fin t)) (k : Key d t) : 0 ≤ c₀ J k := by
  unfold contribution
  split <;> simp

lemma tied_sum (k : Key d t) :
    ‖b k‖ * ∑ l ∈ neighbours P w K k, ‖b l‖ ≤
      ∑ l ∈ K, ∑ J ∈ (univ : Finset (Fin t)).powerset, c₀ J k * c₀ J l := by
  classical
  have hn (J : Finset (Fin t)) (l : Key d t) := mul_nonneg (c_nonneg P w b J k)
    (c_nonneg P w b J l)
  rw [neighbours,Finset.mul_sum,sum_filter]
  refine sum_le_sum fun l _ => ?_
  split
  · rename_i ht
    let J := support k ∩ support l
    have h1 : Allows P w k J := allows_inter P w ht.1
    have h2 : Allows P w l J := by
      rw [show J = support l ∩ support k from inter_comm ..]
      exact allows_inter P w ht.2
    refine le_trans ?_ (single_le_sum (f := fun I => c₀ I k * c₀ I l)
      (fun I _ => hn I l) (mem_powerset.mpr (subset_univ J)))
    simp [contribution,h1,h2]
  · exact sum_nonneg fun I _ => hn I l

theorem square_mass (Q : Quadrature d m) (hd : 2 ≤ d) :
    paired P Q w K b ≤ ∑ J ∈ (univ : Finset (Fin t)).powerset, mass P w K b J ^ 2 := by
  refine (paired_le P Q w hd K b).trans ((sum_le_sum fun k _ => tied_sum P w K b k).trans ?_)
  simp_rw [sum_comm (s := K) (t := (univ : Finset (Fin t)).powerset)]
  refine sum_le_sum fun J _ => ?_
  rw [mass,sq,Finset.sum_mul]
  exact le_of_eq (sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm)

end Tie

section Components
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable (f : Finset ι → ℝ) (q : ι → Finset ι → ℝ)

/-- The connected charge incident to j, with the sites other than j
indexed by A. -/
def weight (j : ι) := ∑ A, q j A

def Peel : Prop :=
  ∀ (j : ι) (T : Finset ι), j ∉ T →
    f (insert j T) ≤ ∑ A ∈ T.powerset, q j A * f (T \ A)

def totalSq (U : Finset ι) := ∑ T ∈ U.powerset, f T ^ 2

lemma erase_sum (U A : Finset ι) :
    ∑ T ∈ U.powerset with A ⊆ T, f (T \ A) ^ 2 ≤ totalSq f U := by
  let S := U.powerset.filter fun T => A ⊆ T
  have hi : Set.InjOn (fun T => T \ A) (S : Set (Finset ι)) := by
    intro T hT T' hT' he
    exact (sdiff_union_of_subset (mem_filter.mp hT).2).symm.trans
      ((congrArg (· ∪ A) he).trans (sdiff_union_of_subset (mem_filter.mp hT').2))
  rw [← sum_image (f := fun T => f T ^ 2) hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro T hT
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hT
  exact mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hB).1))

lemma peel_sq (hf : ∀ T, 0 ≤ f T) (hq : ∀ j A, 0 ≤ q j A)
    (hp : Peel f q) (j : ι) (T : Finset ι) (hj : j ∉ T) :
    f (insert j T) ^ 2 ≤ weight q j * ∑ A ∈ T.powerset, q j A * f (T \ A) ^ 2 := by
  refine (pow_le_pow_left₀ (hf _) (hp j T hj) 2).trans ?_
  have hn (A : Finset ι) := mul_nonneg (hq j A) (sq_nonneg (f (T \ A)))
  refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul T.powerset
    (fun A _ => hq j A) (fun A _ => hn A) (fun A _ => by ring_nf; exact le_rfl)) ?_
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun A _ _ => hq j A))
    (sum_nonneg fun A _ => hn A)

lemma one_step (hf : ∀ T, 0 ≤ f T) (hq : ∀ j A, 0 ≤ q j A)
    (hp : Peel f q) (j : ι) (U : Finset ι) (hj : j ∉ U) :
    ∑ T ∈ U.powerset, f (insert j T) ^ 2 ≤ weight q j ^ 2 * totalSq f U := by
  refine (sum_le_sum fun T hT => peel_sq f q hf hq hp j T
    (notMem_mono (mem_powerset.mp hT) hj)).trans ?_
  rw [← Finset.mul_sum,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun A _ => hq j A)
  have he (T : Finset ι) : (∑ A ∈ T.powerset, q j A * f (T \ A)^2) =
      ∑ A, if A ⊆ T then q j A * f (T \ A)^2 else 0 := by
    rw [← sum_filter]
    congr 1
    ext A
    simp
  simp_rw [he]
  rw [sum_comm,weight,Finset.sum_mul]
  refine sum_le_sum fun A _ => ?_
  rw [← sum_filter,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (erase_sum f U A) (hq j A)

lemma total_step (hf : ∀ T, 0 ≤ f T) (hq : ∀ j A, 0 ≤ q j A)
    (hp : Peel f q) (j : ι) (U : Finset ι) (hj : j ∉ U) :
    totalSq f (insert j U) ≤ (1 + weight q j ^ 2) * totalSq f U := by
  have ha : Disjoint U.powerset (U.powerset.image (insert j)) := by
    refine disjoint_left.mpr fun T hT h' => ?_
    obtain ⟨B,_,rfl⟩ := mem_image.mp h'
    exact hj (mem_powerset.mp hT (mem_insert_self _ _))
  have hi : Set.InjOn (insert j) (U.powerset : Set (Finset ι)) := by
    intro T hT T' hT'
    exact insert_erase_invOn.2.injOn (notMem_mono (mem_powerset.mp hT) hj)
      (notMem_mono (mem_powerset.mp hT') hj)
  rw [totalSq,powerset_insert,sum_union ha,sum_image hi,add_mul,one_mul]
  exact add_le_add le_rfl (one_step f q hf hq hp j U hj)

theorem total_bound (hf : ∀ T, 0 ≤ f T) (hq : ∀ j A, 0 ≤ q j A)
    (hp : Peel f q) (U : Finset ι) :
    totalSq f U ≤ f ∅ ^ 2 * Real.exp (∑ j ∈ U, weight q j ^ 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.prod_one_add_le_exp_sum U (fun j => sq_nonneg (weight q j))) (sq_nonneg _))
  induction U using Finset.induction_on with
  | empty => simp [totalSq]
  | @insert j U hj ih =>
    rw [prod_insert hj,mul_left_comm]
    exact (total_step f q hf hq hp j U hj).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

end Components

theorem paired_bound (P : DirectedProblem V d) (Q : Quadrature d m) (hd : 2 ≤ d)
    (w : Word d t) (K : Finset (Key d t)) (b : Key d t → ℂ)
    (f : Finset (Fin t) → ℝ) (q : Fin t → Finset (Fin t) → ℝ)
    (h : ∀ J, mass P w K b J ≤ f J) (hq : ∀ j A, 0 ≤ q j A) (hp : Peel f q) :
    paired P Q w K b ≤ f ∅ ^ 2 * Real.exp (∑ j, weight q j ^ 2) := by
  have hm (J) : 0 ≤ mass P w K b J := sum_nonneg fun k _ => c_nonneg P w b J k
  exact (square_mass P w K b Q hd).trans
    ((sum_le_sum fun J _ => pow_le_pow_left₀ (hm J) (h J) 2).trans
      (total_bound f q (fun J => (hm J).trans (h J)) hq hp univ))

end CritFPTAS.CA1V2J.P16.Copies
end
