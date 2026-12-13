import CriticalCounting.Ising.SpineRoute

/-!
# Charge exterior hops on the actual postorder job list

One advance per address step, plus optionally one initial column.
The bound counts requests with multiplicity; the same obstacle set
at different entries need not be identified. It never counts only
the distinct shapes. The per-job factor C is a separate input.

Integration notes (review 2026-12-13). `bill` is noncomputable over an abstract request count Q supplied by the caller, and no theorem ties `jobs`/`bill` to what `solve` actually executes (see SpineMaterialize); 'actual postorder job list' means Route.jobs. A counting bound, not a cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-route-bill (sha256 ac282a33...); rechecked here.
-/
open Finset
namespace CriticalCounting.Ising.Spine.Route
open Retain Bundle Post Device

noncomputable def bill (p : ℕ) (Q : Address → PlaneShape → ℕ) (τ : Address)
    (s : PlaneShape) : ℕ :=
  ((jobs τ s).map (fun j => Q j.1 j.2 * (j.1.length+p))).sum

private theorem flatten_bill {α : Type} (f : α → ℕ) (L : List (List α)) :
    (L.flatten.map f).sum = (L.map fun l => (l.map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatten_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem bill_split (p : ℕ) (Q : Address → PlaneShape → ℕ) (τ : Address)
    (s : PlaneShape) :
    bill p Q τ s =
      (∑ j : Fin (arity s), bill p Q (next τ s j) (topAt s j.val)) +
        Q τ s * (τ.length+p) := by
  unfold bill
  rw [jobs,List.map_append,List.sum_append,flatten_bill,List.map_ofFn,Fin.sum_ofFn]
  simp only [Function.comp_apply,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

private theorem combine (s : PlaneShape) (h : ℕ) :
    let n := fun j : Fin (arity s) => (topAt s j.val).nodes
    (∑ j, ((2 * n j + 1) * (h+1) + (n j)^2)) + (arity s + 1)*h ≤
      (2 * s.nodes + 1)*h + s.nodes^2 := by
  intro n
  have ha : (∑ j, (n j + 1)) = s.nodes := children_sum s
  have ht : ∀ j, n j + 1 ≤ s.nodes := fun j => top_lt s j
  have hs : (∑ j, (((2 * n j + 1) * (h+1) + (n j)^2) + h)) ≤
      ∑ j, (n j + 1) * (2*h + s.nodes) := by
    refine sum_le_sum fun j _ => ?_
    calc
      _ = (n j + 1) * (2*h + (n j + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (ht j) _)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← sum_mul,ha] at hs
  rw [add_mul,one_mul,← add_assoc]
  exact (Nat.add_le_add_right hs h).trans_eq (by ring)

theorem bill_bound {k : ℕ} (p C : ℕ) (Q : Address → PlaneShape → ℕ)
    (hQ : ∀ (τ : Address) (s : PlaneShape), s.nodes ≤ k → Q τ s ≤ C * (arity s + 1)) (τ : Address) (s : PlaneShape)
    (hs : s.nodes ≤ k) :
    bill p Q τ s ≤ C * ((2 * s.nodes + 1) * (τ.length+p) + s.nodes^2) := by
  let h := τ.length+p
  let n := fun j : Fin (arity s) => (topAt s j.val).nodes
  rw [bill_split]
  calc
    _ ≤ (∑ j, C * ((2 * n j + 1)*(h+1)+(n j)^2)) + C * ((arity s+1)*h) := by
      refine Nat.add_le_add (sum_le_sum fun j _ => ?_) ?_
      · have hl : (next τ s j).length + p = h + 1 := by
          simp only [next,List.length_cons,h]; omega
        have hk := bill_bound p C Q hQ (next τ s j) (topAt s j.val) ((top_lt s j).le.trans hs)
        rw [hl] at hk
        exact hk
      · rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (hQ τ s hs)
    _ ≤ _ := by
      rw [← mul_sum,← mul_add]
      exact Nat.mul_le_mul_left C (combine s h)
termination_by s.nodes
decreasing_by exact top_lt s _

theorem total_calls {k : ℕ} (C : ℕ) (Q : Address → PlaneShape → ℕ)
    (hQ : ∀ (τ : Address) (s : PlaneShape), s.nodes ≤ k → Q τ s ≤ C * (arity s + 1)) (s : PlaneShape) (hs : s.nodes ≤ k) :
    bill 0 Q [] s ≤ C * s.nodes^2 ∧ bill 1 Q [] s ≤ C * (s.nodes+1)^2 := by
  constructor
  · simpa only [List.length_nil,add_zero,mul_zero,zero_add] using bill_bound 0 C Q hQ [] s hs
  · exact (bill_bound 1 C Q hQ [] s hs).trans_eq (by rw [List.length_nil]; ring)

/-- p=0 counts only transfers. p=1 also counts the seed per request.
The support bound is required only up to the actual layer order. -/
theorem layer_bill (p k C : ℕ) (Q : PlaneShape → Address → PlaneShape → ℕ)
    (hQ : ∀ (r : PlaneShape) (τ : Address) (s : PlaneShape), s.nodes ≤ k → Q r τ s ≤ C * (arity s + 1)) :
    (∑ r ∈ PlaneShape.layer k, bill p (Q r) [] r) ≤
      4^k * (C * ((2*k+1)*p + k^2)) := by
  refine le_trans (b := ∑ _r ∈ PlaneShape.layer k, C * ((2*k+1)*p + k^2)) ?_ ?_
  · refine sum_le_sum fun r hr => ?_
    have hk := PlaneShape.mem_layer.mp hr
    exact (bill_bound p C (Q r) (hQ r) [] r hk.le).trans_eq
      (by rw [List.length_nil,zero_add,hk])
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (PlaneShape.card_layer_le k)

end CriticalCounting.Ising.Spine.Route
