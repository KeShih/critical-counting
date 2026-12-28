import CritFPTAS.CA1V2_P7K_S1_I

/-!
# CA-1 v2, P7K, Step 1, piece 1a. The filter reads row labels only

`D4.filterPair L x w I J` (CA1V2_D4.lean:768) reads the rows of `I` through their arrow fields,
issuing positions, legs and outputs, the rows of `J` through their ids, positions and legs,
and the free terminal faces of `J` (`D4.terminalFaces`, which read positions, channels, legs,
outputs and ids). None of these is a term, a (B22) face, a cap, a query, a read request or the
auxiliary grade, so `filterPair` is unchanged by `S1.erRec` (`filterPair_erRec`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open S1

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

section
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

theorem scalarTest_erRec (I J : IRec2 d) (q : D4.Inc d) :
    D4.scalarTest L x w (erRec I) (erRec J) (er q.1, erx q.2) ↔ D4.scalarTest L x w I J q := by
  unfold D4.scalarTest
  rw [terminalFaces_erRec]
  rfl

theorem filterPair_erRec (I J : IRec2 d) :
    D4.filterPair L x w (erRec I) (erRec J) ↔ D4.filterPair L x w I J := by
  unfold D4.filterPair
  rw [rows_erRec, rows_erRec]
  have hbody : ∀ q : D4.Inc d,
      (if (er q.1).ch = .mat then
          ∃ y ∈ (D4.rows J).map (fun p => (er p.1, erx p.2)), (erx q.2).rcv = some y.2.rid ∧
            D4.unshifted L.block x w (er q.1).pos y.1.pos (D4.testLeg (er q.1)) (D4.mainLeg y.1)
        else D4.scalarTest L x w (erRec I) (erRec J) (er q.1, erx q.2)) ↔
      (if q.1.ch = .mat then
          ∃ y ∈ D4.rows J, q.2.rcv = some y.2.rid ∧
            D4.unshifted L.block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1)
        else D4.scalarTest L x w I J q) := by
    intro q
    have hch : (er q.1).ch = q.1.ch := rfl
    by_cases hm : q.1.ch = .mat
    · rw [if_pos (hch.trans hm), if_pos hm]
      constructor
      · rintro ⟨y', hy', h⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
        exact ⟨y, hy, h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨(er y.1, erx y.2), List.mem_map.mpr ⟨y, hy, rfl⟩, h⟩
    · rw [if_neg (by rw [hch]; exact hm), if_neg hm]
      exact scalarTest_erRec L x w I J q
  constructor
  · intro h q hq htg
    exact (hbody q).mp (h (er q.1, erx q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩) htg)
  · intro h q' hq' htg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    exact (hbody q).mpr (h q hq htg)

end

/-- **Piece 1a holds.** -/
theorem piece1a_proof : Piece1a d := by
  intro L x w I I' J J' hI hJ
  rw [← filterPair_erRec L x w I J, hI, hJ, filterPair_erRec]

end CritFPTAS.CA1V2J.P7K
end
