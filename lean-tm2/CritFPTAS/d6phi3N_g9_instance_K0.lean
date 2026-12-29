import CritFPTAS.d6phi3Defs

/-!
# Node proof `g9_instance_K0` (d6phi3; frozen statement in `d6phi3Nodes`, sha256 in the design log)

Proves the frozen node **G9-K0** (d6phi2 statement review NIT (7): "a tiny (G9) instance at `K0` with
`FFacts`") verbatim in namespace `CritFPTAS.SC.Phi.N3`.  Imports only the sorry-free `d6phi3Defs`.

The witness (`D_c = 13`, `G₀ = 14`, `β = 15`, the d6phi2 constants `N2.K0`): a backbone `0 − 1 − ⋯ − 60`
on `ℕ` with one off-path vertex `1000` adjacent to `20` and `40`; the obstacles are the two ends
`{0, 60}`; two `O` words at the single positions `20` and `40` (gaps `15 ≥ G₀ + 1` to each other and
to the ends); the row at `20` has the main leg `[20, 1000]` (first step off the backbone, last vertex
off its pivot), the row at `40` has no leg.  The (G9) record is the arrival `[20, 1000]` at the
receiving prefix `[40]` (depth `0`) through the connector `[1000, 40]`; (I4) at depth `0` is
`−C_Z ≤ |κ| − 1`, true since `C_Z > 0`.

Reused (exact names): `SC.Phi.N2.K0` (root `d6phi2N_ok_satisfiable`), `Filter.FGeom`,
`FGeom.FFacts`, `FGeom.IsG9W`, `FGeom.I4At`, `Filter.IsWalk`, `PhiConst2.CZ`, `ProbeG9.CZ`; the
pattern of the d6phi2 consumer-check record `XG` (`scratch/d6phi2/Comp2Final.lean`);
Mathlib `SimpleGraph.fromRel_adj`.
-/

namespace CritFPTAS.SC.Phi.N3

open Finset

namespace G9K0

/-- A path `0 … 60` with an off-path vertex `1000` joined to `20` and `40`. -/
def GK : SimpleGraph ℕ := SimpleGraph.fromRel fun a b =>
  b = a + 1 ∨ (a = 20 ∧ b = 1000) ∨ (a = 1000 ∧ b = 40)

/-- The filter record. -/
def XK : Filter.FGeom ℕ where
  G := GK
  N := 60
  v := id
  Own := Bool
  kind := fun _ => OKind.O
  α := fun b => if b then 20 else 40
  ω := fun b => if b then 20 else 40
  μ := fun b => if b then 20 else 40
  Obs := {0, 60}
  Row := Bool
  owner := id
  pos := fun b => if b then 20 else 40
  isD := fun _ => False
  stop := fun _ => 0
  legs := fun b => if b then {[20, 1000]} else ∅
  main := fun b => if b then {[20, 1000]} else ∅
  succSlot := fun _ => ∅
  isFore := fun _ => False
  strMem := fun _ => ∅
  i₁ := fun _ => 1000

theorem GK_adj_succ (k : ℕ) : GK.Adj k (k + 1) := by
  simp [GK, SimpleGraph.fromRel_adj]

theorem GK_adj_20 : GK.Adj 20 1000 := by
  simp [GK, SimpleGraph.fromRel_adj]

theorem GK_adj_40 : GK.Adj 1000 40 := by
  simp [GK, SimpleGraph.fromRel_adj]

theorem K0_Dc : N2.K0.Dc = 13 := rfl

theorem legs_true {A : List ℕ} (h : A ∈ XK.legs true) : A = [20, 1000] := by
  simpa [XK] using h

theorem legs_false {A : List ℕ} (h : A ∈ XK.legs false) : False := by
  simp [XK] at h

theorem main_true {A : List ℕ} (h : A ∈ XK.main true) : A = [20, 1000] := by
  simpa [XK] using h

theorem main_false {A : List ℕ} (h : A ∈ XK.main false) : False := by
  simp [XK] at h

theorem XK_facts : XK.FFacts N2.K0.Dc 14 15 where
  path_adj := fun k _ => GK_adj_succ k
  path_inj := fun k k' _ _ h => h
  obs_le := by
    intro k hk
    simp only [XK, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    show k ≤ 60
    omega
  obs_end := by simp [XK]
  span_le := by
    intro W
    cases W <;> simp [XK]
  leg_head := by
    rintro (_ | _) A hA
    · exact (legs_false hA).elim
    · rw [legs_true hA]; rfl
  main_sub := by
    rintro (_ | _) A hA
    · exact (main_false hA).elim
    · rw [main_true hA]; simp [XK]
  succ_sub := by
    intro r A hA
    simp [XK] at hA
  succ_D := by
    intro r A hA
    simp [XK] at hA
  i1a := by
    rintro (_ | _) A hA _
    · exact (legs_false hA).elim
    · rw [legs_true hA]; simp [XK]
  i1b := by
    rintro (_ | _) A hA
    · exact (main_false hA).elim
    · rw [main_true hA]; simp [XK]
  i1c := by
    rintro (_ | _) A hA
    · exact (legs_false hA).elim
    · rw [legs_true hA]
      refine ⟨by simp, by simp, ?_⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact GK_adj_20
  i2 := by
    intro r A hA
    simp [XK] at hA
  i3 := by
    rintro (_ | _) A hA _
    · exact (legs_false hA).elim
    · rw [legs_true hA]; simp [XK]
  d1 := by
    rintro (_ | _) (_ | _) h <;> simp_all [XK]
  d1_wall := by
    intro W k hW
    simp [XK] at hW
  d2 := by
    rintro (_ | _) (_ | _) h _ <;> simp_all [XK]
  d2_obs := by
    rintro (_ | _) k _ hk <;>
    · simp only [XK, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl <;> simp [XK]
  d3 := by
    rintro (_ | _) <;> simp [XK]
  d3_free := by
    intro r
    simp [Filter.FGeom.isFree, XK]
  d3_D := by
    intro r h
    exact h.elim
  d3_str := by
    intro Ω W r h
    exact (show False from h).elim
  d4_issue := by
    intro r r' h
    exact h.elim
  d4_star := by
    intro r Ω h
    exact h.elim
  d4_str := by
    intro r Ω h
    exact h.elim
  d4_obs := by
    intro r k h
    exact h.elim
  d5_mark := by
    rintro (_ | _) <;> simp [XK]
  d5_issue := by
    rintro (_ | _) <;> simp [XK]
  d5_run := by
    rintro (_ | _) W h <;> simp [XK] at h
  c_Dc := by rw [K0_Dc]; omega
  c_G0 := by rw [K0_Dc]
  c_β := by rw [K0_Dc]

theorem XK_g9w : XK.IsG9W N2.K0.Dc true [20, 1000] false [40] := by
  refine ⟨by simp [XK], by simp [XK], by simp [XK], Or.inl (by simp [XK]), [1000, 40], ?_, rfl, rfl,
    by rw [K0_Dc]; simp⟩
  refine ⟨by simp, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact GK_adj_40

theorem K0_CZ_pos : 0 < N2.K0.CZ := by
  unfold PhiConst2.CZ ProbeG9.CZ PhiConst2.h0
  norm_num [N2.K0]

end G9K0

open G9K0 in
/-- **Node G9-K0** (proved; frozen statement in `d6phi3Nodes`). -/
theorem g9_instance_K0 : ∃ (X : Filter.FGeom ℕ) (G0 β : ℕ), X.FFacts N2.K0.Dc G0 β ∧
    ∃ (ra rr : X.Row) (A L : List ℕ), X.IsG9W N2.K0.Dc ra A rr L ∧
      ∀ w, L.getLast? = some w →
        X.I4At N2.K0.deltaZ1 N2.K0.CZ (X.pos ra) w (L.length - 1) := by
  refine ⟨XK, 14, 15, XK_facts, true, false, [20, 1000], [40], XK_g9w, ?_⟩
  intro w _ κ _ _ _
  have h0 : (0 : ℝ) ≤ ((κ.length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := K0_CZ_pos
  simp only [List.length_singleton, Nat.sub_self, Nat.cast_zero, mul_zero, zero_sub]
  linarith

end CritFPTAS.SC.Phi.N3
