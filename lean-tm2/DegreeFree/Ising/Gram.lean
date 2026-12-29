import DegreeFree.Ising.Avoid
import DegreeFree.Ising.Integrated

/-!
Each pair of prefix tests costs two avoidance calls. Their difference
selects the desired first answer under the raw law. The finite expansion
uses the list identities of Walks.Ising.Gram.
-/
namespace CriticalCounting.Threshold.Spin
open Finset Slot CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

variable {D V : Type} [DecidableEq V] [DecidableEq D]

def dotTerm (N : TurnNet V D ℚ) (f : Finset V → ℚ) (l r : D × Bool × Finset V) : ℚ :=
  if l.1 = r.1 then
    sgnK l.2.1 * sgnK r.2.1 * (f (l.2.2 ∪ r.2.2) - f (insert (N.head l.1) (l.2.2 ∪ r.2.2)))
  else 0

def dotLists (N : TurnNet V D ℚ) (f : Finset V → ℚ) : Gram D :=
  fun L R => ((terms N ∅ L).map fun l => ((terms N ∅ R).map fun r => dotTerm N f l r).sum).sum

variable [Fintype D] [Fintype V]

theorem dot_correct (N : TurnNet V D ℚ) (μ : Finset V → ℝ) (f : Finset V → ℚ)
    (hf : ∀ H, (f H : ℝ) = ∑ S, if Disjoint S H then μ S else 0) :
    Represents N μ (dotLists N f) := by
  have hit (y : V) (H : Finset V) :
      ∑ S, μ S * (if y ∈ S ∧ Disjoint S H then 1 else 0) =
        (f H : ℝ) - (f (insert y H) : ℝ) := by
    rw [hf,hf,← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    simp only [Finset.disjoint_insert_right]
    by_cases h1 : y ∈ S <;> by_cases h2 : Disjoint S H <;> simp [h1,h2]
  intro L R
  have hpt : ∀ S, ∑ e, ans N L S e * ans N R S e =
      ((terms N ∅ L).map fun l => ((terms N ∅ R).map fun r =>
        if l.1 = r.1 ∧ (N.head l.1 ∈ S ∧ Disjoint S (l.2.2 ∪ r.2.2)) then
          sgn l.2.1 * sgn r.2.1 else 0).sum).sum := by
    intro S
    let N' := N.map ((↑) : ℚ → ℝ)
    have e1 : ∀ X, ans N X S = ((terms N ∅ X).map fun t => phi N' S t).sum := by
      intro X
      simpa only [N',ans_map,terms_map,phi] using ans_eq_terms N' X S
    simp only [e1,list_sum_apply]
    simp_rw [list_sum_mul_list_sum]
    rw [fsum_list_sum]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [fsum_list_sum]
    congr 1
    exact List.map_congr_left fun r _ => sum_phi_mul_phi N' S l r
  simp_rw [hpt,← List.sum_map_mul_left]
  rw [fsum_list_sum]
  simp only [dotLists,Rat.cast_list_sum,List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  rw [fsum_list_sum]
  simp only [Function.comp_apply,Rat.cast_list_sum,List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply,dotTerm]
  split_ifs with he
  · rw [Rat.cast_mul,Rat.cast_sub,← hit,mul_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [he,true_and,Rat.cast_mul,cast_sgnK,sgnK_real]
    split_ifs <;> ring
  · simp [he]

variable {E : Type} [DecidableEq E] [Fintype E] {d : ℕ} [NeZero d]

def Layout.oracle (L : Layout E d) (a : Slot E) (S : Finset E) : Oracle E d :=
  fun h k => dotLists (network E) (L.avoid a S k h)

theorem Program.exact_oracle (P : Program E d) (a : Slot E) (S : Finset E) :
    P.Accurate (P.layout.oracle a S) a S :=
  fun h k => dot_correct _ _ _ (P.layout.avoid_sum a S k h)

#print axioms Program.exact_oracle
end CriticalCounting.Threshold.Spin
