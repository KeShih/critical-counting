import CritFPTAS.CA1V2_P15_Labels

noncomputable section
namespace CritFPTAS.CA1V2J.P15.Labels
open Finset ConcreteD SCLevels SCLevelsN1518 SC.Phi ReadoutAsm CA2 AH ConcreteD4
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (L : Plan d)
    (s : D6.Status x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (n o l : ℕ)

local notation "rp" => D6.auxiliary x w L s
local notation "P₀" => D0.geometry hd
local notation "bb" => bbOf x.P w

include ht hw in
private theorem local_test (hl : D0.firstTest hd ≤ l) (z : Active x w L s n o l)
    (hz : ¬ small hd x w l z.1.1.1) (a : ℝ) (σ : x.V → Bool) :
    let M := levels hd x w L s n o l
    let G := D6.graphLabels x s P₀ l
    isRetained (M.prox x.P.GS (P₀).K0 l) (M.mR (P₀).c0 l) a (M.S x.P.GS)
      (assign hd x w L s ht hw n o l z) σ ↔
    isRetained (G.prox x.P.GS (P₀).K0 l) (G.mR (P₀).c0 l) a (G.S x.P.GS)
      ⟨_,potential hd x w L s ht hw n o l z hz⟩ σ := by
  intro M G
  let b := regKey hd x w L s ht hw n o l z hz
  rw [assign,dif_neg hz]
  have lift : ∀ y, G.slab y = G.slab b.1 →
      x.P.GS.edist (G.ctr b.1) (G.ctr y) ≤
        (((G.mR (P₀).c0 l b.1 - 1) * ((P₀).K0 * l) : ℕ) : ℕ∞) → y ∈ region hd x w l := by
    intro y hR he
    have hs : (P₀).cstar ≤ 1 := by
      change (D0.labBase hd).choose.cstar ≤ 1
      rw [(D0.labBase hd).choose_spec.2.2.2.2.1]
      norm_num
    have hl' : 0 < l := lt_of_lt_of_le (by unfold D0.firstTest; omega) hl
    apply near hd x w L s ht hw n o l z y hR
    exact he.trans (Nat.cast_le.mpr
      (Local.radius P₀ l (D0.geometry_ok hd) hs hl' (D6.slab x (site hd x w z.1.1.1))))

  have hc := Local.regular x.P.GS P₀ l (pathList hd x w L s n o l) G (region hd x w l) a
    (fun _ => rfl) b lift σ
  dsimp only at hc
  exact hc

include ht hw in
theorem test (hok : Sound hd x w L s) (hl : D0.firstTest hd ≤ l)
    (i : {i // i ∈ winLongRows (rp) n o}) (hi : l < (rp).F.R i.1) (σ : x.V → Bool) :
    let M := levels hd x w L s n o l
    D6.testAt x w hd (D6.book x w) s i.1 σ l ↔
      ∃ k : Fin 3, isRetained (M.prox x.P.GS (P₀).K0 l) (M.mR (P₀).c0 l)
        (Real.exp (-D0.markLoss hd * l)) (M.S x.P.GS)
        (assign hd x w L s ht hw n o l ⟨(i,k),hi⟩) σ := by
  intro M
  have ha := (facts hd x w L s ht hw i.1 (mem_filter.mp i.2).1).1
  unfold D6.testAt
  simp only [ha,D6.vertex_eq x w hw]
  split
  · rename_i h
    have hsm : small hd x w l i.1 := h
    apply exists_congr
    intro k
    let z : Active x w L s n o l := ⟨(i,k),hi⟩
    let a := Real.exp (-D0.markLoss hd * l)
    refine Iff.trans ?_ (restrict hd x w L s n o l hok hl
      (assign hd x w L s ht hw n o l z) a σ).symm
    rw [assign,dif_pos (show small hd x w l z.1.1.1 from hsm),rowS_eq]
    have hh := Local.short x.P.GS P₀ l (pathList hd x w L s n o l) (D6.graphLabels x s P₀ l)
      (region hd x w l) a (restrictS4 x.P.S σ) ⟨z,hsm⟩
    dsimp only at hh
    exact hh.symm
  · rename_i h
    have hsm : ¬ small hd x w l i.1 := h
    apply exists_congr
    intro k
    let z : Active x w L s n o l := ⟨(i,k),hi⟩
    let a := Real.exp (-D0.markLoss hd * l)
    refine Iff.trans ?_ (restrict hd x w L s n o l hok hl
      (assign hd x w L s ht hw n o l z) a σ).symm
    refine Iff.trans ?_ (local_test hd x w L s ht hw n o l hl z hsm a (restrictS4 x.P.S σ)).symm
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨potential hd x w L s ht hw n o l z hsm,h⟩⟩

/- The two geometric inputs concern only the candidate lists and the
regular pairs. All first-level and component clauses use D6's own test. -/
include ht hw in
theorem labels_at (hok : Sound hd x w L s) (hst : Stable hd x w L s) :
    LabelsAt hd x w L s := by
  intro n o J
  refine ⟨Space hd x w L s n o,fun _ => inferInstance,fun _ => inferInstance,
    levels hd x w L s n o,assign hd x w L s ht hw n o,hok n o,?_,?_,?_⟩
  · exact fun l hl y hy σ => changes hd x w L s ht hw n o l hst hl ⟨y,hy⟩ σ
  · exact fun l hl => test hd x w L s ht hw n o l hok hl
  · exact fun l _ => multiplicity hd x w L s ht hw n o l

end CritFPTAS.CA1V2J.P15.Labels
end
