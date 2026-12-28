import CritFPTAS.CA1V2_P7K_S6_g_I
import CritFPTAS.CA1V2_P7_alt_agy_Geom

/-!
# CA-1 v2, P7K, Step 6, piece 6g5 (part a): vanishing tools

* `choiceSumP_eq_of_vanish`: if every admissible choice excluded by `P` or `R` has value zero, the
  restricted expansion is the full one.
* `z4V_zero`: a side row of channel `phys`, `aux` or `mat` has `z4V = 0` when its matrix/physical
  output vanishes at every node of its slot tree whose arm is the row's leg (in particular when no
  node has that arm).
* `armOf_last`: the arm of a position ends at its label.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Abstract
variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Q]
  (n : ι → ℕ) (isMat : ∀ k, Fin (n k) → Bool) (out inp : ∀ k, Fin (n k) → Q)
  (f : ∀ k, Fin (n k) → ℂ)

omit [DecidableEq Q] in
open Classical in
theorem choiceSumP_eq_of_vanish (P : (∀ k, Fin (n k)) → Prop) (R : ι → ι → Prop)
    (hv : ∀ (J : Finset ι) (π : Equiv.Perm J) (c : ∀ k, Fin (n k)), Adm n isMat out inp J π c →
      ¬ (P c ∧ ∀ k (hk : k ∈ J), ¬ R k (π ⟨k, hk⟩).1) → ∏ k, f k (c k) = 0) :
    choiceSumP n isMat out inp f P R = choiceSum n isMat out inp f := by
  unfold choiceSum choiceSumP
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun π _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hA : Adm n isMat out inp J π c
  · by_cases hP : P c ∧ ∀ k (hk : k ∈ J), ¬ R k (π ⟨k, hk⟩).1
    · rw [if_pos ⟨hA, hP⟩, if_pos ⟨hA, trivial, fun _ _ h => h⟩]
    · rw [if_neg (fun h => hP h.2), if_pos ⟨hA, trivial, fun _ _ h => h⟩, hv J π c hA hP]
  · rw [if_neg (fun h => hA h.1), if_neg (fun h => hA h.1)]

end Abstract

section Rows
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem endpoint_zero (r : RowD) (K : Option ℕ → ℂ) (hK : ∀ g, K g = 0) :
    D8.endpoint x w r K = 0 := by
  unfold D8.endpoint
  split
  · exact hK none
  · split
    · split <;> simp [hK]
    · rfl

/-- `D8.atDepth` of a row of channel `phys`, `aux` or `mat` vanishes when its output vanishes at
every node whose arm is its leg. -/
theorem atDepth_zero (η : Ω L p x) (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) (n : ℕ)
    (s : D8.Deform d) (hch : r.ch ≠ .fore ∧ r.ch ≠ .stop)
    (hz : ∀ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) s),
      D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) →
      ∀ pm R, D8.output L p x η r (D8.slot x w i n)
        (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s) z pm R = 0) :
    D8.atDepth L p x w η I r i n s = 0 := by
  cases hc : r.ch with
  | fore => exact absurd hc hch.1
  | stop => exact absurd hc hch.2
  | phys | aux | mat =>
    simp only [D8.atDepth, hc]
    refine Finset.sum_eq_zero fun z hz' => ?_
    split_ifs with harm
    · exact endpoint_zero x w _ _ fun g => hz z hz' harm _ _
    · rfl

theorem lawProbe_zero (η : Ω L p x) (a : D8.Request x) (D : D8.Labels x) (v : ℂ)
    (h : ∀ s, D8.atDepth L p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho s = 0) :
    P7.lawProbe L p x η a D v = 0 := by
  unfold P7.lawProbe
  exact Finset.sum_eq_zero fun B _ => by rw [h, mul_zero]

theorem collapsedV_zero (D : D8.Labels x) (gap : Option ℕ) (η : Ω L p x) (I : IRec2 d)
    (q : D4.Inc d) (hnb : ¬ b22Row q)
    (h : ∀ i, D6.index x I q = some i →
      P7.lawProbe L p x η ⟨w, I, changeInc L p x w η i q, i⟩ D 1 = 0) :
    collapsedV L p x w D gap η (I, q) = 0 := by
  unfold collapsedV
  split
  · rfl
  · rename_i i hi
    split_ifs with hrec
    · rw [h i hi, mul_zero]
    · rfl

theorem z4V_of_collapsed (D : D8.Labels x) (gap : Option ℕ) (η : Ω L p x) (I : IRec2 d)
    (q : D4.Inc d) (hch : q.1.ch ≠ .fore ∧ q.1.ch ≠ .stop) :
    z4V L p x w D gap η (I, q) = collapsedV L p x w D gap η (I, q) := by
  unfold z4V
  split
  · rename_i hi
    unfold collapsedV
    rw [hi]
  · split
    · rfl
    · split
      · rfl
      · rw [if_neg (fun hc => by rcases hc.2.2.1 with h1 | h1 <;> [exact hch.1 h1; exact hch.2 h1])]

/-- A side row of channel `phys`, `aux` or `mat` vanishes when its output vanishes at every node
whose arm is its leg. -/
theorem z4V_zero (D : D8.Labels x) (gap : Option ℕ) (η : Ω L p x) (I : IRec2 d) (q : D4.Inc d)
    (hch : q.1.ch ≠ .fore ∧ q.1.ch ≠ .stop) (hnb : ¬ b22Row q)
    (h : ∀ i, D6.index x I q = some i → ∀ sdef : D8.Deform d,
      ∀ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i (capAt L p x w η i)) sdef),
        D8.arm x (D8.slot x w i (capAt L p x w η i)) z = some (D4.mainLeg q.1) →
        ∀ pm R, D8.output L p x η (changeInc L p x w η i q).1 (D8.slot x w i (capAt L p x w η i))
          (D8.terminals x (D6.Grid L p x) (D8.slot x w i (capAt L p x w η i)) sdef) z pm R = 0) :
    z4V L p x w D gap η (I, q) = 0 := by
  rw [z4V_of_collapsed L p x w D gap η I q hch]
  refine collapsedV_zero L p x w D gap η I q hnb fun i hi => ?_
  refine lawProbe_zero L p x η _ D 1 fun s => ?_
  exact atDepth_zero L p x w η I _ i _ s hch (fun z hz harm pm R => h i hi s z hz harm pm R)

end Rows

end CritFPTAS.CA1V2J.P7K.S6.G
end
