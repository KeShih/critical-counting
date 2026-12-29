import CritFPTAS.CA1V2_P7K_S4_shape
import CritFPTAS.CA1V2_P7_alt_agy_Disint

/-!
# CA-1 v2, P7K, Step 4 (piece 4a). Support of an uncovered physical demand

The value of a physical row is a sum, over the nodes whose arm is the row's main leg, of
`D8.output .phys = SCCube.k8Rt Qz …` with `Qz = SC.Cover.incTags x.P.GS y` (CA1V2_D8.lean:211).
By `altAgy.k8Rt_mem_actGS` (CA1V2_P7_alt_agy_Disint.lean:123) it vanishes unless the site `y`
is active **for the darts of `G[S]`** (`altAgy.actGS`). Every term, change, B22 face and
level split of the row is a linear combination of such sums (`D8.atDepth`).

* `physSupportGS` (proved): an uncovered physical demand at `y` vanishes off `actGS`.
* `uncoveredPhysSupport_of_closed` (proved): if `S` is closed under `G`-adjacency, `actGS`
  and `Hid2.act` agree at the sites of `S`, so `UncoveredPhysSupport` holds.

Without closedness `UncoveredPhysSupport` is expected to be false: `Hid2.act`
(SCPhi2Hid.lean:71) also tests the darts `(y,v)`, `(v,y)` with `v ∉ S`, which no factor of
`k8Rt` reads (reports/P7K-S4-plan.md §3).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## Clamping and the GS active set -/

theorem hStep_clamp (v : ℝ) : SC.Phi.N2.hStep (max 0 (min 1 v)) = SC.Phi.N2.hStep v := by
  unfold SC.Phi.N2.hStep
  rcases le_total v 0 with hv | hv
  · rw [show max 0 (min 1 v) = 0 by
      rw [min_eq_right (hv.trans zero_le_one)]; exact max_eq_left hv]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
  rcases le_total v 1 with hv1 | hv1
  · rw [min_eq_right hv1, max_eq_right hv]
  · rw [min_eq_left hv1, max_eq_right zero_le_one,
      Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by linarith)]

/-- `S` is closed under adjacency of `G`: no edge leaves `S`. -/
def SClosed (x : Instc d) : Prop := ∀ u v, x.P.G.Adj u v → u ∈ x.P.S → v ∈ x.P.S

/-! ## Arms end in `S` -/

theorem routes_last (x : Instc d) : ∀ (n : ℕ) (pre : List x.V) (z : x.V), z ∈ x.P.S →
    ∀ path ∈ D4.routes x false n pre z, path ≠ [] ∧ path.getLast?.getD x.P.root ∈ x.P.S
  | 0, pre, z, hz, path, hp => by
    simp only [D4.routes, List.mem_singleton] at hp
    subst hp
    simp [hz]
  | n + 1, pre, z, hz, path, hp => by
    simp only [D4.routes, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [hz]
    · obtain ⟨y, hy, hp⟩ := List.mem_flatMap.mp hp
      split at hp
      · simp at hp
      · have hyS : y ∈ x.P.S :=
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_toList.mp hy)).2.2
        exact routes_last x n _ y hyS path hp

theorem arms_last (x : Instc d) (w : Word d x.t) {i : ℕ} {s : Fin d} {path : List x.V}
    (hp : path ∈ D4.arms x w i s false) : path ≠ [] ∧ path.getLast?.getD x.P.root ∈ x.P.S := by
  unfold D4.arms at hp
  split at hp
  · simp at hp
  · rename_i y hy
    have hyS : y ∈ x.P.S := by
      unfold D4.slotRoot at hy
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
      obtain ⟨y', -, hy'⟩ := hy
      split at hy'
      · cases hy'
        assumption
      · cases hy'
    exact routes_last x _ _ y hyS path hp

/-! ## The arm of a node is its route of labels -/

theorem mapM_some {α : Type} : ∀ {l : List (Option α)} {vs : List α}, l.mapM id = some vs →
    l = vs.map some
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, vs, h => by
    simp only [List.mapM_cons, id, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, rfl, bs, hbs, rfl⟩ := h
    simp [mapM_some hbs]

theorem vEnc_inj (x : Instc d) : Function.Injective (vEnc : x.V → ℕ) := fun a b h => by
  rw [← ConcreteC.vDec_vEnc x.P a, ← ConcreteC.vDec_vEnc x.P b, h]

/-- A node whose arm is the main leg `path` is labelled by the last vertex of `path`. -/
theorem zVD_of_arm (x : Instc d) {D : D8.SlotD x.V d} {z : SC.Proj.Pos (d - 1)}
    {path : List x.V} (hne : path ≠ []) (h : D8.arm x D z = some (path.map vEnc)) :
    D8.zVD D z = path.getLast?.getD x.P.root := by
  unfold D8.arm SCShort.armOf at h
  generalize hpref : (List.range (z.length + 1)).map
    (fun k => CompT11.layLab D.c (z.take k)) = pref at h
  dsimp only at h
  rcases hm : pref.mapM id with _ | vs
  · rw [hm] at h
    simp at h
  rw [hm] at h
  simp only [Option.map_some, Option.some.injEq] at h
  have hpv := mapM_some hm
  have hlast : pref.getLast? = some (CompT11.layLab D.c z) := by
    rw [← hpref, List.getLast?_map, List.getLast?_range]
    simp
  rw [hpv, List.getLast?_map] at hlast
  have hvs : vs ≠ [] := by
    rintro rfl
    simp at hlast
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hvs)
  rw [hv, Option.map_some, Option.some.injEq] at hlast
  have hA : D.u :: vs = path := List.map_injective_iff.mpr (vEnc_inj x) h
  have hpl : path.getLast? = some v := by
    rw [← hA, List.getLast?_cons, hv]
    rfl
  unfold D8.zVD
  rw [← hlast, hpl]
  rfl

/-! ## A physical row vanishes off the active set -/

section Rows
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
  (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

theorem output_phys_zero (η : Ω L₀ p x) {r : RowD} (hr : r.ch = .phys) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ)
    (hy : D8.zVD D z ∉ P7.altAgy.actGS x (D6.Grid L₀ p x) (D8.cube L₀ p x η)) :
    D8.output L₀ p x η r D pins z pm R = 0 := by
  unfold D8.output
  simp only [hr]
  by_contra hne
  exact hy (P7.altAgy.k8Rt_mem_actGS x _ rfl _ _ _ _ hne)

theorem atDepth_phys_zero (η : Ω L₀ p x) {r : RowD} (hr : r.ch = .phys) {path : List x.V}
    (hne : path ≠ []) (hl : r.legs = [path.map vEnc])
    (hy : path.getLast?.getD x.P.root ∉ P7.altAgy.actGS x (D6.Grid L₀ p x) (D8.cube L₀ p x η))
    (I : IRec2 d) (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d) :
    D8.atDepth L₀ p x w η I r i n s = 0 := by
  unfold D8.atDepth
  simp only [hr]
  apply Finset.sum_eq_zero
  intro z _
  split_ifs with harm
  · have hmain : D4.mainLeg r = path.map vEnc := by simp [D4.mainLeg, hl]
    rw [hmain] at harm
    have hz := zVD_of_arm x hne harm
    have hout : ∀ g, D8.output L₀ p x η r (D8.slot x w i n) (D8.terminals x (D6.Grid L₀ p x)
        (D8.slot x w i n) s) z (D8.status L₀ p x w η i)
          (D8.heat x (D6.Grid L₀ p x) (D8.slot x w i n) s (D8.terminals x (D6.Grid L₀ p x)
            (D8.slot x w i n) s) (D6.observed x L₀ p η.1).spin g z) = 0 :=
      fun g => output_phys_zero hd Q ε h p x η hr _ _ _ _ _ (by rw [hz]; exact hy)
    unfold D8.endpoint
    split
    · exact hout none
    · dsimp only
      split_ifs <;> simp [hout]
  · rfl

theorem termVal_u2_zero (A : ℕ → ℂ) (hA : ∀ n, A n = 0) (ρ S ℓ N R : ℕ) (c : CTerm) :
    (SC.KID.RowSplitKind.u2 A ρ S ℓ N R).termVal 0 c = 0 := by
  cases c <;> simp [SC.KID.RowSplitKind.termVal, hA]

theorem rowValue_phys_zero (η : Ω L₀ p x) (e : List (Part d x.t)) (I : IRec2 d) {q : D4.Inc d}
    (hr : q.1.ch = .phys) {path : List x.V} (hne : path ≠ []) (hl : q.1.legs = [path.map vEnc])
    (hy : path.getLast?.getD x.P.root ∉ P7.altAgy.actGS x (D6.Grid L₀ p x) (D8.cube L₀ p x η)) :
    rowValue L₀ p x w e (I, q) η = 0 := by
  have hA := atDepth_phys_zero hd Q ε h p x w η hr hne hl hy
  unfold rowValue P7.averagedRow
  split
  · rfl
  · rename_i i _
    simp only
    rw [mul_eq_zero]
    right
    unfold P7.lawRow
    split_ifs
    · unfold P7.meanChange
      split_ifs
      · apply Finset.sum_eq_zero
        intro B _
        unfold D8.change
        simp only [hA, sub_self, mul_zero]
      · rfl
    · rfl
    · unfold D8.before
      simp only [hr]
      split_ifs
      · simp only [hA]
      · rfl
      · split
        · split_ifs
          · exact termVal_u2_zero _ (fun n => hA _ _ _ _) _ _ _ _ _ _
          · rfl
        · exact termVal_u2_zero _ (fun n => hA _ _ _ _) _ _ _ _ _ _

/-- Clamping does not change the GS active set of the selected grid. -/
theorem actGS_clamp (η : Ω L₀ p x) :
    P7.altAgy.actGS x (D6.Grid L₀ p x) (D8.cube L₀ p x η) =
      P7.altAgy.actGS x (D6.Grid L₀ p x)
        (Hid2.cube (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1) := by
  have hK : (D6.Grid L₀ p x).hProm = SC.Phi.N2.hStep := rfl
  unfold P7.altAgy.actGS D8.cube
  simp only [hK, hStep_clamp]

end Rows

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **4a, GS form (proved).** An uncovered physical demand at `y` vanishes unless `y` is
active for the darts of `G[S]`. -/
theorem physSupportGS (w : Word d x.t) {e : List (Part d x.t)} (he : PreOf hd Q ε h p x w e)
    {I : Part d x.t} {q : D4.Inc d} {y : x.V} (hU : Uncov L₀ x w e I q (D4.physical y))
    (η : Ω L₀ p x)
    (hy : y ∉ P7.altAgy.actGS x (D6.Grid L₀ p x)
      (Hid2.cube (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1)) :
    rowValue L₀ p x w e (I.recd, q) η = 0 := by
  obtain ⟨hI, hq, hdem, htag, -⟩ := hU
  obtain ⟨r, -, bs, -, hpre⟩ := he
  obtain ⟨i, s, path, hpath, hsite, hlegs, -⟩ := pre_shape _ p x w hpre hI hq hdem
  obtain ⟨hne, -⟩ := arms_last x w hpath
  have hch : q.1.ch = .phys := by
    unfold D4.tagOf at htag
    split at htag
    · assumption
    · obtain ⟨n, -, hn⟩ := Option.map_eq_some_iff.mp htag
      simp [D4.phase, D4.physical] at hn
    · cases htag
  have hyl : path.getLast?.getD x.P.root = y := by
    unfold D4.tagOf at htag
    rw [hch, hsite] at htag
    simp only [Option.map_some, Option.some.injEq, D4.physical, Prod.mk.injEq] at htag
    rw [← htag.1, ConcreteC.vDec_vEnc]
  refine rowValue_phys_zero hd Q ε h p x w η e I.recd hch hne hlegs ?_
  rw [hyl, actGS_clamp]
  exact hy

/-- **4a under closedness (proved).** At Revision 6 (`D7.PS x`) the closedness hypothesis is no
longer needed: see `uncoveredPhysSupport_proof` (CA1V2_P7K_S4_a2.lean). -/
theorem uncoveredPhysSupport_of_closed (_hS : SClosed x) :
    UncoveredPhysSupport hd Q ε h p x := by
  intro _ w _ e he I q y hU η hy
  refine physSupportGS hd Q ε h p x w he hU η fun hGS => hy ?_
  exact mem_filter.mpr ⟨mem_univ _, fun v hv => (mem_filter.mp hGS).2 v hv⟩

end Piece

end CritFPTAS.CA1V2J.P7K.S4
end
