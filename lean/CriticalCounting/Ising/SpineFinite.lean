import CriticalCounting.Ising.SpineCount
import CriticalCounting.Ising.SpineArrays

/-!
# Critical Ising counting directly from endpoint and weight arrays

The evaluator takes positive integer parameters as ordinary natural
numbers and ε as a rational. All graph assumptions and certificates
of the edge representation occur only in the correctness theorem.
The guards supply total behavior (zero on a failed guard), not a
test of every mathematical hypothesis.

Integration notes (review 2026-12-13, adversarial referee: accept with caveats). `onArray_correct` has no oracle, accuracy, sampling or Prop-valued instance premise; all hypotheses hold for a triangle with t = 1/2, Δ = 3, tol = 1/2 (checked in Lean by the referee). Z is the normalized Ising partition function of Defs.lean. The guarantee is a natural-log error ≤ tol (relative error ε follows from tol = ε/2). `onArray` is computable, but an #eval on a 2-vertex graph exceeded 10 GB; no running-time statement.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-finite (sha256 309ea4da...); rechecked here.
-/

namespace CriticalCounting.Ising.Spine.Plan.ArrayInput
open WeightedMultigraph

variable {v b : ℕ} (l r : Fin b → Fin v) (q : Fin b → ℚ) (Δ : ℕ) (ε : ℚ)

def evaluate : ℚ :=
  if h3 : 3 ≤ Δ then
    if hp : 0 < ε then
      if ok : fits l r Δ then
        count l r q (left l r ok) (right l r ok)
          (injective l r q ok) h3 ε hp
      else 0
    else 0
  else 0

/-- A failed degree or numerical guard returns the sentinel zero.
This guard deliberately does not test simplicity or the weight promise. -/
theorem rejected (bad : ¬(3 ≤ Δ ∧ 0 < ε ∧ fits l r Δ)) :
    evaluate l r q Δ ε = 0 := by
  unfold evaluate
  split
  next h3 =>
    split
    next hp => exact dif_neg (fun ok => bad ⟨h3,hp,ok⟩)
    next => rfl
  next => rfl

/-- A single finite input array. End positions and weights are read
in bounds. No claim on validation or total machine time follows just
from these accesses. -/
def onArray {n : ℕ} (rows : Array (Fin n × Fin n × ℚ)) (bound : ℕ) (tol : ℚ) : ℚ :=
  evaluate (b := rows.size) (fun i => rows[i].1)
    (fun i => rows[i].2.1) (fun i => rows[i].2.2) bound tol

theorem onArray_eq {n : ℕ} (rows : Array (Fin n × Fin n × ℚ)) (bound : ℕ) (tol : ℚ) :
    onArray rows bound tol = evaluate (b := rows.size) (fun i => rows[i].1)
      (fun i => rows[i].2.1) (fun i => rows[i].2.2) bound tol := rfl

variable {G : SimpleGraph (Fin v)} [DecidableRel G.Adj] {t : Sym2 (Fin v) → ℝ}

theorem evaluate_correct (h3 : 3 ≤ Δ) (hε : 0 < ε) (hsmall : ε ≤ 1)
    (e : Fin b ≃ G.edgeSet)
    (ends : ∀ i, s(l i, r i) = (e i).val)
    (weights : ∀ i, (q i:ℝ) = t (e i).val)
    (degree : ∀ x, G.degree x ≤ Δ)
    (ht : ∀ f ∈ G.edgeSet, |t f| ≤ 1 / ((Δ:ℝ)-1)) :
    0 < evaluate l r q Δ ε ∧
    |Real.log (evaluate l r q Δ ε : ℝ) - Real.log (ZSimple G t)| ≤ (ε:ℝ) := by
  have ok := fit_of_degree l r e ends degree
  obtain ⟨P,rep⟩ := assignment l r q ok e ends weights
  rw [evaluate,dif_pos h3,dif_pos hε,dif_pos ok]
  exact count_correct l r q (left l r ok) (right l r ok)
    (injective l r q ok) h3 ε hε rep ht hsmall

/-- The theorem for indexed input alone. Simplicity means no loops and
no duplicate *unordered* pairs. The order of edges is arbitrary. -/
theorem evaluate_indexed (h3 : 3 ≤ Δ) (hε : 0 < ε) (hsmall : ε ≤ 1)
    (hne : ∀ i, l i ≠ r i)
    (hu : Function.Injective (fun i => s(l i,r i)))
    (degree : ∀ x, (incident l r x).card ≤ Δ)
    (hweight : ∀ i, |q i| ≤ 1 / ((Δ:ℚ)-1)) :
    0 < evaluate l r q Δ ε ∧
    |Real.log (evaluate l r q Δ ε : ℝ) -
      Real.log (PortEvents.RationalPort.FiniteGraph.graph l r q).Z| ≤ (ε:ℝ) := by
  classical
  let f := fun i => s(l i,r i)
  let A := SimpleGraph.fromEdgeSet (Set.range f)
  have ha : A.edgeSet = Set.range f := by
    rw [show A = SimpleGraph.fromEdgeSet (Set.range f) from rfl, SimpleGraph.edgeSet_fromEdgeSet]
    ext g
    constructor
    · exact fun h => h.1
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i,rfl⟩,fun hd => hne i (Sym2.mk_isDiag_iff.mp hd)⟩
  have hh (i : Fin b) : f i ∈ A.edgeSet := by rw [ha]; exact ⟨i,rfl⟩
  let a : Fin b → A.edgeSet := fun i => ⟨f i,hh i⟩
  have bij : Function.Bijective a := by
    constructor
    · exact fun _ _ h => hu (congrArg Subtype.val h)
    · intro g
      have hg : g.val ∈ Set.range f := (Set.ext_iff.mp ha g.val).mp g.property
      obtain ⟨i,hi⟩ := hg
      exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective a bij
  let w := fun y : Sym2 (Fin v) => if h : y ∈ A.edgeSet then (q (e.symm ⟨y,h⟩) : ℝ) else 0
  have he (i : Fin b) : s(l i,r i) = (e i).val := rfl
  have hw (i : Fin b) : (q i:ℝ) = w (e i).val := by
    dsimp only [w]
    rw [dif_pos (e i).property]
    change _ = (q (e.symm (e i)) : ℝ)
    rw [Equiv.symm_apply_apply]
  have ht : ∀ g ∈ A.edgeSet, |w g| ≤ 1 / ((Δ:ℝ)-1) := by
    intro g hg
    dsimp only [w]
    rw [dif_pos hg]
    have h := (Rat.cast_le (K := ℝ)).mpr (hweight (e.symm ⟨g,hg⟩))
    rwa [Rat.cast_abs,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast] at h
  have ok : fits l r Δ := fun i => (slot_lt_degree l r i).trans_le (degree _)
  obtain ⟨P,hP⟩ := assignment l r q ok e he hw
  have hd : ∀ x, A.degree x ≤ Δ := by
    intro x
    simpa only [A.card_incidenceSet_eq_degree,Fintype.card_fin] using
      Fintype.card_le_of_injective (P x) (P x).injective
  have hv := hP.value
  rw [Z_expand] at hv
  rw [hv]
  exact evaluate_correct l r q Δ ε h3 hε hsmall e he hw hd ht

/-- Array-only statement. Neither the result nor the hypotheses quantify
over a separate graph, a port assignment or a coefficient routine. -/
theorem onArray_correct {n : ℕ} (rows : Array (Fin n × Fin n × ℚ))
    (bound : ℕ) (tol : ℚ) (h3 : 3 ≤ bound) (hpos : 0 < tol) (hsmall : tol ≤ 1)
    (hne : ∀ i : Fin rows.size, rows[i].1 ≠ rows[i].2.1)
    (hu : Function.Injective (fun i : Fin rows.size => s(rows[i].1,rows[i].2.1)))
    (degree : ∀ x, (incident (b := rows.size)
      (fun i => rows[i].1) (fun i => rows[i].2.1) x).card ≤ bound)
    (hweight : ∀ i : Fin rows.size, |rows[i].2.2| ≤ 1 / ((bound:ℚ)-1)) :
    0 < onArray rows bound tol ∧
    |Real.log (onArray rows bound tol : ℝ) -
      Real.log (PortEvents.RationalPort.FiniteGraph.graph (b := rows.size)
        (fun i => rows[i].1) (fun i => rows[i].2.1) (fun i => rows[i].2.2)).Z| ≤ (tol:ℝ) :=
  evaluate_indexed (b := rows.size) (fun i => rows[i].1) (fun i => rows[i].2.1)
    (fun i => rows[i].2.2) bound tol h3 hpos hsmall hne hu degree hweight

end CriticalCounting.Ising.Spine.Plan.ArrayInput
