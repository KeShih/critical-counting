import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D11

/-!
# CA-1 v2, P20. Sparse product and auxiliary degree

D11 specializes coordinate 5 at each local step. The spelling grade and
both register states travel on the tape until the terminal projection.
The degree invariant holds separately for every occurrence in the fold.
-/

namespace CritFPTAS.CA1V2J
open AH AH.N ReadoutAsm CA2

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => plan hd Q ε h

/-- Restoring the unit in D11 gives exactly the empty-tape sum of
`CA2.Product` (CA1V2JA.lean:872–877), before any averaging over labels. -/
theorem product_proof : OK (L₀).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ ρ η (X : Labels d x.t (cutL p.CQ x.n x.s)),
      let advance := fun (states : List (Tape × RPol)) (j : Fin x.t) =>
        states.flatMap fun s =>
          (updates Q L₀ p x w ρ η j (X j) s.1).map fun b => (b.1,s.2*b.2)
      let out := (List.finRange x.t).reverse.foldl advance [([],1)]
      1 + delta Q L₀ p x w ρ η X = ((out.filter fun b => b.1.isEmpty).map Prod.snd).sum := by
  intro _ w _ ρ η X
  exact add_sub_cancel 1 _

private lemma emptySum_E0 (out : List (Tape × RPol)) (hout : ∀ b ∈ out, rd5i_E0 b.2) :
    rd5i_E0 (((out.filter fun b => b.1.isEmpty).map Prod.snd).sum - 1) := by
  rw [sub_eq_add_neg]
  refine rd5i_E0_add ?_ (by simpa using rd5i_E0_C (-1))
  refine List.sum_induction rd5i_E0 (fun _ _ => rd5i_E0_add)
    (by simpa using rd5i_E0_C 0) ?_
  intro f hf
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
  exact hout b (List.mem_filter.mp hb).1

/-- `Engine.E0` (CA1V2JA.lean:315) covers all words and label tuples. -/
theorem degree_proof : OK (L₀).K ε p x →
    ∀ w ρ η X, rd5i_E0 (delta Q L₀ p x w ρ η X) := by
  intro _ w ρ η X
  unfold delta
  apply emptySum_E0
  apply List.foldlRecOn (motive := fun states : List (Tape × RPol) =>
    ∀ b ∈ states, rd5i_E0 b.2)
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact rd5i_E0_one
  · intro states hs j _ b hb
    obtain ⟨s,hmem,ht⟩ := List.mem_flatMap.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact rd5i_E0_mul (hs s hmem) (D11.updates_E0 Q L₀ p x w ρ η j (X j) s.1 hr)

end CritFPTAS.CA1V2J
