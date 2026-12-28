import CritFPTAS.CA1V2_P7_alt_agy_Filters
import CritFPTAS.CA1V2_P7_alt_agy_Eval
import CritFPTAS.CA1V2_P6
import CritFPTAS.CA1V2_P7_Rows

/-!
# CA-1 v2, P7 (altAgy). Active-row geometry and `(G9)` slope bound

Proves:
1. `plan_filter_consts`: plan constants for `L₀ = plan hd Q ε h`.
2. `walk_of_edist_le`, `declBalls_edist_le`, `slotRoot_adj`: graph distance and slot helpers.
3. `k4a_mem_nodes_shortAt`: every reached regular shell `a` is an interior node of `shortAt b0 T0 sp`.
4. `ActiveRowGeom` and `activeRow_of_atGap_ne_zero`: extracts full tree/arm/`(K4)` geometry from
   any nonzero `P7.atGap` (for `.phys`, `.aux`, or `.mat`, including remote matrix pins).
5. `g9_of_stoppedProb`: `(G9)` slope bound `FG9s S9 K9 m t` via `SCShort.g9_slope` for both
   `D8.possible = true` and `D8.possible = false`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut IsBal)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1. Plan constants and basic graph/slot helpers -/

section PlanConsts

variable {d m : ℕ}

/-- Plan filter constants for `L₀ = plan hd Q ε h` and `K = D6.Grid L₀ p x`. -/
theorem plan_filter_consts (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) :
    let L₀ := plan hd Q ε h
    let K := D6.Grid L₀ p x
    K.Ok ∧ 1 ≤ L₀.block.Lblk ∧ 2 ≤ L₀.block.bblk ∧ 1 ≤ L₀.block.Dc ∧
    L₀.block.Dc + 1 ≤ L₀.block.g ∧ 2 ≤ L₀.block.g ∧
    L₀.block.Blast + L₀.block.Dc + 3 ≤ 4 * L₀.block.Bbuf + 4 ∧
    0 ≤ L₀.block.omegaK4 := by
  intro L₀ K
  have hK : K.Ok := (P6.grid hd Q ε h p x).2.1
  have hL : 1 ≤ L₀.block.Lblk := hK.2.1
  have hb : 2 ≤ L₀.block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  have hDc : L₀.block.Dc = L₀.block.Blast + 1 := rfl
  have hBbuf : L₀.block.Bbuf = L₀.block.Blast + L₀.block.Dc := rfl
  have hg_ge : 4 * L₀.block.Bbuf + 5 ≤ L₀.block.g := le_max_right _ _
  have hg2 : 2 ≤ L₀.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hω : 0 ≤ L₀.block.omegaK4 := by
    change 0 ≤ K.omegaK4; linarith [hK.param.pos, hK.param.two_le]
  refine ⟨hK, hL, hb, by omega, by omega, hg2, by omega, hω⟩

/-- Any pair at `edist ≤ r` is joined by a walk of length `≤ r + 1`. -/
theorem walk_of_edist_le (x : Instc d) {a b : x.V} {r : ℕ}
    (h : x.P.GS.edist a b ≤ (r : ℕ∞)) :
    ∃ κ : List x.V, SC.Phi.Filter.IsWalk x.P.GS κ ∧
      κ.head? = some a ∧ κ.getLast? = some b ∧ κ.length ≤ r + 1 := by
  obtain ⟨m, hm, hed⟩ := SCArms.N.geo_cnt_edist_nat h
  have hne : x.P.GS.edist a b ≠ ⊤ := by rw [hed]; exact ENat.natCast_ne_top m
  obtain ⟨pw, hpw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hch : ∀ {u v : x.V} (q : x.P.GS.Walk u v), q.support.IsChain x.P.GS.Adj := by
    intro u v q; induction q with
    | nil => simp
    | @cons u' v' w' hadj q' ih =>
      cases q' with
      | nil => simp [hadj]
      | cons _ _ => exact List.isChain_cons_cons.mpr ⟨hadj, ih⟩
  have hlen : pw.length = m := by
    have : (pw.length : ℕ∞) = (m : ℕ∞) := hpw.trans hed
    exact_mod_cast this
  refine ⟨pw.support, ⟨pw.support_ne_nil, hch pw⟩, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head pw.support_ne_nil, pw.head_support]
  · rw [List.getLast?_eq_some_getLast pw.support_ne_nil, pw.getLast_support]
  · rw [SimpleGraph.Walk.length_support, hlen]; omega

/-- Membership in `SC.Cover.declBalls x.P.GS r [z]` gives `edist z y ≤ r`. -/
theorem declBalls_edist_le (x : Instc d) {r : ℕ} {z y : x.V}
    (hy : y ∈ SC.Cover.declBalls x.P.GS r [z]) :
    x.P.GS.edist z y ≤ (r : ℕ∞) := by
  unfold SC.Cover.declBalls at hy
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, singleton_biUnion] at hy
  exact SCArms.N.geo_cnt_mem_ball.mp hy

/-- On a live path `w`, `D4.slotRoot x w j s₀ = some u₀` implies `x.P.GS.Adj (v j) u₀`. -/
theorem slotRoot_adj_bare (x : Instc d) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    {j : ℕ} (hj : j ≤ x.t) {s₀ : Fin d} {u₀ : x.V}
    (hroot : D4.slotRoot x w j s₀ = some u₀) :
    x.P.GS.Adj (D6.vertex x w j) u₀ := by
  have hbare := hw
  have hvS : D6.vertex x w j ∈ x.P.S := (SCB25.bare_path_props x.P w hbare).1 j hj
  unfold D4.slotRoot at hroot
  obtain ⟨y, hy, hif⟩ := Option.bind_eq_some_iff.mp hroot
  split_ifs at hif with hyS
  cases hif
  exact ⟨(x.P.slot_adj _ _ _ _ hy).1, hvS, hyS⟩

theorem slotRoot_adj (x : Instc d) (w : Word d x.t) (hw : x.P.live w)
    {j : ℕ} (hj : j ≤ x.t) {s₀ : Fin d} {u₀ : x.V}
    (hroot : D4.slotRoot x w j s₀ = some u₀) :
    x.P.GS.Adj (D6.vertex x w j) u₀ := by
  exact slotRoot_adj_bare x w ((SC.KID.bare_path_simple x.P w).1 hw) hj hroot

/-- `promAt t (fun _ => false) = t`. -/
theorem promAt_false {n : ℕ} (t : PTree n) : SC.Proj.promAt t (fun _ => false) = t := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp only [SC.Proj.promAt, Bool.false_eq_true, and_false, exists_false, ↓reduceIte]
    congr 1; funext k; exact ih k

/-- Helper: every position in `layoutAux L0 b0 f t` has length divisible by `L0`. -/
private theorem mem_pathsLen_len' {n : ℕ} :
    ∀ (k : ℕ) (p : SC.Proj.Pos n), p ∈ SC.Phi.Layout2.pathsLen k → p.length = k
  | 0, p, hp => by simp only [SC.Phi.Layout2.pathsLen, List.mem_singleton] at hp; subst hp; rfl
  | k + 1, p, hp => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨i, _, q, hq, rfl⟩
      simp [mem_pathsLen_len' k q hq]

private theorem layoutAux_dvd_len' {n : ℕ} (L0 b0 : ℕ) :
    ∀ (f : ℕ) (t : PTree n) (r : SC.Proj.Pos n) (k : PieceKind),
      (r, k) ∈ SC.Phi.Layout2.layoutAux L0 b0 f t → L0 ∣ r.length
  | 0, _, r, _, hr => by
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hr
      rw [hr.1]; simp
  | f + 1, t, r, k, hr => by
      unfold SC.Phi.Layout2.layoutAux at hr
      split_ifs at hr with hreg
      · simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hr
        rcases hr with ⟨rfl, _⟩ | ⟨p, hp, hsub⟩
        · simp
        · cases ht : t.sub p with
          | none => simp [ht] at hsub
          | some s =>
              simp only [ht, List.mem_map, Prod.mk.injEq] at hsub
              rcases hsub with ⟨⟨q, kq⟩, hq, rfl, _⟩
              rw [List.length_append, mem_pathsLen_len' L0 p hp]
              exact dvd_add dvd_rfl (layoutAux_dvd_len' L0 b0 f s q kq hq)
      · simp only [List.mem_singleton, Prod.mk.injEq] at hr
        rw [hr.1]; simp

/-- If `isRegOf L0 b0 T0 sp q = true`, then `sp q = false` and no strict prefix `u` of `q`
in `layoutT0 L0 b0 T0` has `sp u = true`. -/
theorem isRegOf_not_stopped {L0 b0 : ℕ} {T0 : PTree (d - 1)} {sp : SC.Proj.Pos (d - 1) → Bool}
    {q : SC.Proj.Pos (d - 1)} (h : SC.Proj.isRegOf L0 b0 T0 sp q = true) :
    sp q = false ∧
    ∀ u knd, (u, knd) ∈ Layout2.layoutT0 L0 b0 T0 → u <+: q → u ≠ q → sp u = false := by
  have hinh : (q, PieceKind.regular) ∈ Layout2.inheritLayout (Layout2.layoutT0 L0 b0 T0) sp :=
    of_decide_eq_true h
  unfold Layout2.inheritLayout at hinh
  obtain ⟨⟨q0, knd0⟩, hq0_f, hmap0⟩ := List.mem_map.mp hinh
  have hfilt := (List.mem_filter.mp hq0_f).2
  by_cases hsp : sp q0 = true
  · rw [if_pos hsp] at hmap0; cases (Prod.mk.inj hmap0).2
  · rw [if_neg hsp] at hmap0
    obtain ⟨hqeq, rfl⟩ := Prod.mk.inj hmap0
    subst hqeq
    refine ⟨by cases h1 : sp q0 <;> simp_all, fun p0 knd hp0 hpref hne => ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false] at hfilt
    have hbad := hfilt (p0, knd) hp0
    cases hsu : sp p0 with
    | false => rfl
    | true =>
      exfalso
      simp [hpref, hne, hsu] at hbad

/-- Any reached regular shell `a` (`Reach L0 (isRegOf L0 b0 T0 sp) a`) lies in
`nodes (shortAt b0 T0 sp)` whenever `StopRootsOK L0 b0 T0 sp`. -/
theorem k4a_mem_nodes_shortAt {L0 b0 : ℕ} (hL : 1 ≤ L0) (hb : 1 ≤ b0)
    {T0 : PTree (d - 1)} {sp : SC.Proj.Pos (d - 1) → Bool}
    (hstop : SCShort.StopRootsOK L0 b0 T0 sp)
    {a : SC.Proj.Pos (d - 1)}
    (hreach : SC.Proj.Reach L0 (SC.Proj.isRegOf L0 b0 T0 sp) a) :
    a ∈ SC.Proj.nodes (SC.Proj.shortAt b0 T0 sp) := by
  obtain ⟨m, hm1, halen, hreg⟩ := hreach
  have hr_reg : SC.Proj.isRegOf L0 b0 T0 sp (a.take ((m - 1) * L0)) = true :=
    hreg (m - 1) (by omega)
  have hlay := isRegOf_mem_layoutT0 hr_reg
  obtain ⟨sr, hsr, hmn⟩ := layoutAux_regular_sub hlay
  have hlen_d : (a.drop ((m - 1) * L0)).length = L0 := by
    rw [List.length_drop, halen]; cases m with | zero => omega | succ m' => simp [Nat.add_mul]
  have ha_nd_T0 : a ∈ SC.Proj.nodes T0 := by
    rw [← List.take_append_drop ((m - 1) * L0) a]
    exact node_of_sub_mn hsr (by omega)
  have hno_strict : ∀ u, u <+: a → u ≠ a → sp u = false := by
    intro u hu hne
    by_contra hT
    have hsp_u : sp u = true := by cases h1 : sp u <;> simp_all
    have hmem_u := hstop u hsp_u
    obtain ⟨r, hr⟩ := layoutAux_dvd_len' L0 b0 T0.mx T0 u PieceKind.regular hmem_u
    have hult : u.length < a.length :=
      lt_of_le_of_ne hu.length_le (fun heq => hne (hu.eq_of_length heq))
    have hrm : r < m := by rw [hr, halen] at hult; nlinarith
    have hu_eq : u = a.take (r * L0) := by
      obtain ⟨t, ht⟩ := hu
      rw [← ht, List.take_left' (by rw [hr]; ring)]
    have hreg_r := hreg r hrm
    rw [← hu_eq] at hreg_r
    have hsp_f := (isRegOf_not_stopped hreg_r).1
    rw [hsp_u] at hsp_f; cases hsp_f
  have haux : ∀ (p : SC.Proj.Pos (d - 1)) (t : PTree (d - 1)) (s : SC.Proj.Pos (d - 1) → Bool),
      p ∈ SC.Proj.nodes t → (∀ u, u <+: p → u ≠ p → s u = false) →
      p ∈ SC.Proj.nodes (SC.Proj.shortAt b0 t s) := by
    intro p; induction p with
    | nil =>
      intro t s hp _
      cases t with
      | leaf => simp [SC.Proj.nodes] at hp
      | node c =>
        unfold SC.Proj.shortAt; split_ifs
        · simp [PTree.cap, SC.Proj.nodes]
        · exact CompT11.nil_mem_nodes_node_t11 _
    | cons k p' ih =>
      intro t s hp hns
      cases t with
      | leaf => simp [SC.Proj.nodes] at hp
      | node c =>
        have hs0 : s [] = false := hns [] List.nil_prefix (List.cons_ne_nil k p').symm
        unfold SC.Proj.shortAt; rw [if_neg (by simp [hs0])]
        refine (CompT11.mem_nodes_cons_t11 k p').mpr (ih (c k) (fun δ => s (k :: δ))
          ((CompT11.mem_nodes_cons_t11 k p').mp hp) fun u hu hne => ?_)
        exact hns (k :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩) (fun h => hne (List.cons.inj h).2)
  exact haux a T0 sp ha_nd_T0 hno_strict

/-- If `z ∈ nodes (layout x K D e)`, then `D = D8.slot x w i n` is non-degenerate:
`physical = some (j, s₀)`, `slotRoot = some u₀`, `weight ≠ 1`, and `1 ≤ n`. -/
theorem slot_nondeg_of_node (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t)
    (K : PhiConst2) (i : D6.Index d x.t) (n : ℕ) (e : D8.Deform d)
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (D8.layout x K (D8.slot x w i n) e)) :
    ∃ (j : ℕ) (s₀ : Fin d) (u₀ : x.V),
      D6.physical x w i = some (j, s₀) ∧
      D4.slotRoot x w j s₀ = some u₀ ∧
      D6.weight x w i (some (j, s₀)) ≠ 1 ∧
      1 ≤ n := by
  have hz_T0 : z ∈ SC.Proj.nodes (T0D (D8.slot x w i n)) := by
    cases e with
    | none => exact hz
    | some sv => exact (allPos_shortAt_sub K.bblk sv.1 (T0D (D8.slot x w i n))).1 hz
  have hS_ne : (D8.slot x w i n).c.S ≠ ∅ := by
    intro hS0
    have hleaf : T0D (D8.slot x w i n) = leaf := by
      unfold T0D CompT11.layT; simp [CompT11.treeOf, hS0]
    rw [hleaf] at hz_T0; simp [SC.Proj.nodes] at hz_T0
  have hT_ne : (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n).S ≠ ∅ := by
    intro h0; exact hS_ne (cutC_S_empty x hd h0)
  have hn1 : 1 ≤ n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    subst hn0; exact hT_ne (by simp [SCLevels.truncCut])
  cases hphys : D6.physical x w i with
  | none =>
    exfalso; apply hT_ne
    simp [hphys, D6.cut, D6.pin, SCLevels.truncCut]
  | some js =>
    obtain ⟨j, s₀⟩ := js
    by_cases hw1 : D6.weight x w i (some (j, s₀)) = 1
    · exfalso; apply hT_ne
      simp [hphys, D6.cut, hw1, D6.pin, SCLevels.truncCut]
    · cases hroot : D4.slotRoot x w j s₀ with
      | none =>
        exfalso; apply hw1; simp [D6.weight, hroot]
      | some u₀ =>
        exact ⟨j, s₀, u₀, rfl, hroot, hw1, hn1⟩

end PlanConsts

/-! ## Section 2. `ActiveRowGeom` from nonzero `P7.atGap` -/

section ActiveGeom

variable {d m : ℕ}

/-- Full geometric invariants extracted from a nonzero short row `r` (channel `.phys`, `.aux`,
or `.mat`) at fixed cap `n`, deformation `e` (at `v = 1`), and gap `g_row`, witnessed at `(j, s₀, u₀, z)`. -/
structure ActiveRowGeomAt (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (r : RowD) (i : D6.Index d x.t) (n : ℕ) (e : D8.Deform d) (g_row : Option ℕ)
    (j : ℕ) (s₀ : Fin d) (u₀ : x.V) (z : SC.Proj.Pos (d - 1)) : Prop where
  hphys : D6.physical x w i = some (j, s₀)
  hroot : D4.slotRoot x w j s₀ = some u₀
  hwt : D6.weight x w i (some (j, s₀)) ≠ 1
  hn : 1 ≤ n
  hz_nd : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) e)
  harm_z : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)
  hlegs_len : r.legs.length = 1 ∨ (r.ch = .mat ∧ r.legs.length = 2)
  hk4_ne_a : ∀ g0, g_row = some g0 →
    SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
      (T0D (D8.slot x w i n)) (D8.slot x w i n).J (fun q => deformStops e q = true) ≠ .a
  hk4_not_z : ∀ g0, g_row = some g0 →
    SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
      (T0D (D8.slot x w i n)) (D8.slot x w i n).J (fun q => deformStops e q = true) = .c →
    ¬ (SC.Proj.k4a L.block.Lblk L.block.Bbuf L.block.omegaK4 g0 (D8.slot x w i n).J <+: z)
  hremote : r.ch = .mat → r.legs.length = 2 →
    ∃ (γ : SC.Proj.Pos (d - 1)) (y : x.V),
      γ ∈ D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ∧
      CompT11.layLab (D8.slot x w i n).c γ = some y ∧
      D8.arm x (D8.slot x w i n) γ = some (D4.testLeg r) ∧
      (∀ g0, g_row = some g0 →
        SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
          (T0D (D8.slot x w i n)) (D8.slot x w i n).J (fun q => deformStops e q = true) = .c →
        ¬ (SC.Proj.k4a L.block.Lblk L.block.Bbuf L.block.omegaK4 g0 (D8.slot x w i n).J <+: γ))

def ActiveRowGeom (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (r : RowD) (i : D6.Index d x.t) (n : ℕ) (e : D8.Deform d) (g_row : Option ℕ) : Prop :=
  ∃ j s₀ u₀ z, ActiveRowGeomAt L p x w r i n e g_row j s₀ u₀ z

private theorem heat_ne_zero_k4 {L : Plan d} {p : Par} {x : Instc d}
    (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    {D : D8.SlotD x.V d} {e : D8.Deform d}
    (he : ∀ sp v, e = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D D) sp)
    {σ : Finset x.V} {g_row : Option ℕ} {z : SC.Proj.Pos (d - 1)} {pm : D8.Dart x → Bool}
    (hheat : D8.heat x (D6.Grid L p x) D e (D8.terminals x (D6.Grid L p x) D e) σ g_row z pm ≠ 0) :
    (∀ g0, g_row = some g0 →
      SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
        (T0D D) D.J (fun q => deformStops e q = true) ≠ .a) ∧
    (∀ g0, g_row = some g0 →
      SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
        (T0D D) D.J (fun q => deformStops e q = true) = .c →
      ¬ (SC.Proj.k4a L.block.Lblk L.block.Bbuf L.block.omegaK4 g0 D.J <+: z)) := by
  let K := D6.Grid L p x
  let st := D8.marks x D (D8.terminals x K D e ∪ D8.terminals x K D none)
    (fun q => if q.2 = D8.zVD D z then false else pm q)
  rw [heat_eval_at_one L p x hd hK hb e he σ g_row z pm] at hheat
  have hgc : gapCoeff x K D (deformStops e)
      (SC.Proj.actT K.bblk (T0D D) (deformStops e) st) σ g_row z ≠ 0 := by
    intro h0; apply hheat
    change ((gapCoeff x K D (deformStops e) (SC.Proj.actT K.bblk (T0D D) (deformStops e) st) σ g_row z *
      SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℝ) : ℂ) = 0
    rw [h0, zero_mul, Complex.ofReal_zero]
  constructor
  · intro g0 hg0 ha
    subst hg0
    simp only [gapCoeff, SC.Proj.k4C] at hgc
    change SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
      (fun q => deformStops e q = true) = .a at ha
    rw [ha] at hgc; exact hgc rfl
  · intro g0 hg0 hc hpref
    subst hg0
    simp only [gapCoeff, SC.Proj.k4C] at hgc
    change SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
      (fun q => deformStops e q = true) = .c at hc
    rw [hc] at hgc
    have hreach := SC.Proj.k4c_reach (hK.2.1 : 1 ≤ K.Lblk) hc
    exact hgc (expC_eq_zero_of_ov_prefix hK.2.1 hreach hpref _ _)

/-- Helper: when `heat (update pm e₀ true) ≠ heat (update pm e₀ false)` at a remote pin `γ ∈ pins`
with `occEdgeD D γ = e₀`, we get `k4case2 ≠ .a`, `¬ (k4a <+: z)`, AND `¬ (k4a <+: γ)`! -/
private theorem heat_diff_ne_zero_k4 {L : Plan d} {p : Par} {x : Instc d}
    (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    {D : D8.SlotD x.V d} {u₀ : x.V}
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some D.u) D.c)
    {e : D8.Deform d}
    (he : ∀ sp v, e = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D D) sp)
    {σ : Finset x.V} {g_row : Option ℕ} {z : SC.Proj.Pos (d - 1)} {pm : D8.Dart x → Bool}
    {e₀ : D8.Dart x} {γ : SC.Proj.Pos (d - 1)}
    (hγ : γ ∈ D8.terminals x (D6.Grid L p x) D e) (hocc : D8.occEdgeD D γ = e₀)
    (hdiff : D8.heat x (D6.Grid L p x) D e (D8.terminals x (D6.Grid L p x) D e) σ g_row z
        (Function.update pm e₀ true) -
      D8.heat x (D6.Grid L p x) D e (D8.terminals x (D6.Grid L p x) D e) σ g_row z
        (Function.update pm e₀ false) ≠ 0) :
    (∀ g0, g_row = some g0 →
      SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
        (T0D D) D.J (fun q => deformStops e q = true) ≠ .a) ∧
    (∀ g0, g_row = some g0 →
      SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
        (T0D D) D.J (fun q => deformStops e q = true) = .c →
      ¬ (SC.Proj.k4a L.block.Lblk L.block.Bbuf L.block.omegaK4 g0 D.J <+: z) ∧
      ¬ (SC.Proj.k4a L.block.Lblk L.block.Bbuf L.block.omegaK4 g0 D.J <+: γ)) := by
  let K := D6.Grid L p x
  have hstop : SCShort.StopRootsOK K.Lblk K.bblk (T0D D) (deformStops e) := by
    cases e with
    | none => intro r hr; cases hr
    | some sv => exact (he sv.1 sv.2 rfl).2
  have hne : D8.heat x K D e (D8.terminals x K D e) σ g_row z
      (Function.update pm e₀ true) ≠
      D8.heat x K D e (D8.terminals x K D e) σ g_row z
        (Function.update pm e₀ false) := sub_ne_zero.mp hdiff
  have hor : D8.heat x K D e (D8.terminals x K D e) σ g_row z
      (Function.update pm e₀ true) ≠ 0 ∨
      D8.heat x K D e (D8.terminals x K D e) σ g_row z
        (Function.update pm e₀ false) ≠ 0 := by
    by_contra hboth; push Not at hboth; exact hne (hboth.1.trans hboth.2.symm)
  have hbase := hor.elim (heat_ne_zero_k4 hd hK hb he) (heat_ne_zero_k4 hd hK hb he)
  refine ⟨hbase.1, fun g0 hg0 hc => ⟨hbase.2 g0 hg0 hc, fun hpref_γ => ?_⟩⟩
  subst hg0
  have hreach := SC.Proj.k4c_reach (hK.2.1 : 1 ≤ K.Lblk) hc
  have hlay_eq : SC.Proj.shortAt K.bblk (T0D D) (deformStops e) = D8.layout x K D e := by
    cases e <;> simp [deformStops, D8.layout, CompT11.shortAt_false_t11]
  have hb1 : 1 ≤ K.bblk := le_trans (by decide : 1 ≤ 2) hb
  have ha_nd : SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J ∈
      SC.Proj.nodes (SC.Proj.shortAt K.bblk (T0D D) (deformStops e)) :=
    k4a_mem_nodes_shortAt hK.2.1 hb1 hstop hreach
  have hγ_lf : γ ∈ SC.Proj.leaves (SC.Proj.shortAt K.bblk (T0D D) (deformStops e)) := by
    rw [hlay_eq]; exact (mem_filter.mp hγ).1
  have hγ_ne : SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J ≠ γ := fun heq =>
    disjoint_left.mp (nodes_leaves_disjoint _) (heq ▸ ha_nd) hγ_lf
  let pins := D8.terminals x K D e
  let sp := deformStops e
  let st_raw : Bool → D8.Stops d := fun b =>
    D8.marks x D (pins ∪ D8.terminals x K D none)
      (fun q => if q.2 = D8.zVD D z then false else Function.update pm e₀ b q)
  let st_res : Bool → D8.Stops d := fun b q =>
    if q ∈ SC.Proj.leaves (SC.Proj.shortAt K.bblk (T0D D) sp) then st_raw b q else false
  have hact_eq : ∀ b, SC.Proj.actT K.bblk (T0D D) sp (st_raw b) =
      SC.Proj.actT K.bblk (T0D D) sp (st_res b) := fun b =>
    promAt_congr _ _ _ fun q hq => by simp [st_res, hq]
  have hst_agree : ∀ q, ¬ (SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J <+: q ∧
      SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J ≠ q) → st_res true q = st_res false q := by
    intro q hnq
    have hq_ne_γ : q ≠ γ := fun heq => hnq ⟨heq ▸ hpref_γ, heq ▸ hγ_ne⟩
    unfold st_res
    split_ifs with hqlf
    · by_cases hlab : (CompT11.layLab D.c q).isSome
      · have hq_pin : q ∈ pins := mem_filter.mpr ⟨hlay_eq ▸ hqlf, hlab⟩
        have hinj := (occEdgeD_props (x := x) (K := K) hcut e).1
        have hocc_ne : D8.occEdgeD D q ≠ e₀ := fun heq =>
          hq_ne_γ (hinj (mem_union_left _ hq_pin) (mem_union_left _ hγ) (heq.trans hocc.symm))
        simp [st_raw, D8.marks, Function.update_of_ne hocc_ne]
      · have hq1 : q ∉ pins := fun h => hlab (mem_filter.mp h).2
        have hq2 : q ∉ D8.terminals x K D none := fun h => hlab (mem_filter.mp h).2
        simp [st_raw, D8.marks, hq1, hq2]
    · rfl
  have hk3_eq : SC.Proj.k3C K.Lblk (SC.Proj.actT K.bblk (T0D D) sp (st_res true))
      (SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp)
      (some (SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J, SC.Proj.pN (d - 1)))
      (decide (D.u ∈ σ)) (D8.sigTD D σ) z =
      SC.Proj.k3C K.Lblk (SC.Proj.actT K.bblk (T0D D) sp (st_res false))
        (SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp)
        (some (SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J, SC.Proj.pN (d - 1)))
        (decide (D.u ∈ σ)) (D8.sigTD D σ) z :=
    k3C_ov_indep_below (pa := SC.Proj.pN (d - 1)) hK.2.1 hreach hst_agree
      (decide (D.u ∈ σ)) (D8.sigTD D σ) z
  rw [← hact_eq true, ← hact_eq false] at hk3_eq
  apply hne
  rw [heat_eval_at_one L p x hd hK hb e he σ (some g0) z (Function.update pm e₀ true),
      heat_eval_at_one L p x hd hK hb e he σ (some g0) z (Function.update pm e₀ false)]
  simp only [gapCoeff, SC.Proj.k4C]
  change SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
    (fun q => deformStops e q = true) = .c at hc
  rw [hc]
  exact congrArg (fun r : ℝ => ((r * SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z : ℝ) : ℂ)) hk3_eq

/-- Main active-row extraction: if `P7.atGap` on `r` at depth `n` (with `e` at `v = 1` and
`StopRootsOK`) is nonzero, then `ActiveRowGeom` holds! -/
theorem activeRow_of_atGap_ne_zero {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    (hw : x.P.live w)
    (η : Ω L p x) (i : D6.Index d x.t) (n : ℕ) (e : D8.Deform d) (g_row : Option ℕ)
    (r : RowD) (hlegs : r.legs.length = 1 ∨ (r.ch = .mat ∧ r.legs.length = 2))
    (hmat_site : r.ch = .mat → r.site = (D4.mainLeg r).getLast? ∧
      ∃ a b, r.matIO = some (a, b) ∧
        (D4.undart x b ∈ SC.Cover.incTags x.P.GS (ConcreteC.vDec x.P (r.site.getD 0)) ↔
          r.legs.length = 1))
    (hpos_le : ∀ j s₀, D6.physical x w i = some (j, s₀) → j ≤ x.t)
    (he : ∀ sp v, e = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk
        (T0D (D8.slot x w i n)) sp)
    (hne : (∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) e),
      if D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) then
        D8.output L p x η r (D8.slot x w i n)
          (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e) z
          (D8.status L p x w η i)
          (D8.heat x (D6.Grid L p x) (D8.slot x w i n) e
            (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e)
            (D6.observed x L p η.1).spin g_row z)
      else 0) ≠ 0) :
    ActiveRowGeom L p x w r i n e g_row := by
  obtain ⟨z, hz_nd, hz_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases harm_z : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)
  swap
  · rw [if_neg harm_z] at hz_ne; exact absurd rfl hz_ne
  rw [if_pos harm_z] at hz_ne
  obtain ⟨j, s₀, u₀, hphys, hroot, hwt, hn⟩ :=
    slot_nondeg_of_node hd x w (D6.Grid L p x) i n e hz_nd
  have hj : j ≤ x.t := hpos_le j s₀ hphys
  have hadj : x.P.GS.Adj (D6.vertex x w j) u₀ := slotRoot_adj x w hw hj hroot
  obtain ⟨hDu, hcut, _, _, hreal⟩ := slot_geom x w hd i hphys hroot hadj hwt hn
  set D := D8.slot x w i n
  set K := D6.Grid L p x
  set pins := D8.terminals x K D e
  set pm := D8.status L p x w η i
  set σ := (D6.observed x L p η.1).spin
  set T_pins := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  -- Extract `k4` properties from `D8.output ... ≠ 0`
  have houtput_props :
      (∀ g0, g_row = some g0 →
        SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
          (T0D D) D.J (fun q => deformStops e q = true) ≠ .a) ∧
      (∀ g0, g_row = some g0 →
        SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
          (T0D D) D.J (fun q => deformStops e q = true) = .c →
        ¬ (SC.Proj.k4a L.block.Lblk L.block.Bbuf L.block.omegaK4 g0 D.J <+: z)) ∧
      (r.ch = .mat → r.legs.length = 2 →
        ∃ (γ : SC.Proj.Pos (d - 1)) (y : x.V),
          γ ∈ pins ∧ CompT11.layLab D.c γ = some y ∧
          D8.arm x D γ = some (D4.testLeg r) ∧
          (∀ g0, g_row = some g0 →
            SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
              (T0D D) D.J (fun q => deformStops e q = true) = .c →
            ¬ (SC.Proj.k4a L.block.Lblk L.block.Bbuf L.block.omegaK4 g0 D.J <+: γ))) := by
    unfold D8.output at hz_ne
    cases hch : r.ch with
    | fore | stop => simp [hch] at hz_ne
    | phys =>
      simp only [hch] at hz_ne
      have hheat : D8.heat x K D e pins σ g_row z pm ≠ 0 := by
        intro h0; exact hz_ne (by simp [SCCube.k8Rt, h0])
      have hk := heat_ne_zero_k4 hd hK hb he hheat
      exact ⟨hk.1, hk.2, fun h => by simp [hch] at h⟩
    | aux =>
      simp only [hch] at hz_ne
      have hheat : D8.heat x K D e pins σ g_row z pm ≠ 0 := by
        intro h0; apply hz_ne
        have hfl0 : (fun (_ : Unit) (q : D8.Dart x) (u : D8.Dart x → ℝ) =>
            @SCCube.k8Field (D8.Dart x) _ D8.ordVV (SC.Cover.incTags x.P.GS (D8.zVD D z))
              (fun _ => (0 : ℂ)) (D8.WqT K (D8.zVD D z) T_pins) (D8.fqT (D8.zVD D z)) q u) =
            fun _ _ _ => 0 := by
          funext _ q u; unfold SCCube.k8Field; split_ifs <;> simp
        change (D8.phase L p x η _ - 1) * SCCube.Bmat (fun (_ : Unit) =>
            @SCCube.k8Field (D8.Dart x) _ D8.ordVV (SC.Cover.incTags x.P.GS (D8.zVD D z))
              (fun _ => D8.heat x K D e pins σ g_row z pm)
              (D8.WqT K (D8.zVD D z) T_pins) (D8.fqT (D8.zVD D z))) () _ _ _ = 0
        rw [h0, hfl0]
        simp [SCCube.Bmat, SCCube.pderiv]
      have hk := heat_ne_zero_k4 hd hK hb he hheat
      exact ⟨hk.1, hk.2, fun h => by simp [hch] at h⟩
    | mat =>
      simp only [hch] at hz_ne
      set ab := r.matIO.getD (0, 0)
      set q0 := D4.undart x ab.1
      set e0 := D4.undart x ab.2
      have hentry : (if e0 ∈ SC.Cover.incTags x.P.GS (D8.zVD D z) then
            SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV
              (SC.Cover.incTags x.P.GS (D8.zVD D z))
              (fun _ => D8.heat x K D e pins σ g_row z pm)
              (D8.WqT K (D8.zVD D z) T_pins) (D8.fqT (D8.zVD D z))) () q0 e0 (D8.cube L p x η)
          else if ∃ γ ∈ pins, D8.occEdgeD D γ = e0 ∧ D8.arm x D γ = r.legs[1]? then
            (-((deriv K.hProm (D8.cube L p x η e0) : ℝ) : ℂ)) *
              @SCCube.k8Field (D8.Dart x) _ D8.ordVV (SC.Cover.incTags x.P.GS (D8.zVD D z))
                (fun _ => D8.heat x K D e pins σ g_row z (Function.update pm e0 true) -
                  D8.heat x K D e pins σ g_row z (Function.update pm e0 false))
                (D8.WqT K (D8.zVD D z) T_pins) (D8.fqT (D8.zVD D z)) q0 (D8.cube L p x η)
          else 0) ≠ 0 := by
        intro h0; apply hz_ne
        change D8.phase L p x η q0 * D8.matrixW L p x η q0 * _ = 0
        rw [h0, mul_zero]
      by_cases heQ : e0 ∈ SC.Cover.incTags x.P.GS (D8.zVD D z)
      · rw [if_pos heQ] at hentry
        have hheat : D8.heat x K D e pins σ g_row z pm ≠ 0 := by
          intro h0; apply hentry
          have hfl0 : (fun (_ : Unit) (q : D8.Dart x) (u : D8.Dart x → ℝ) =>
              @SCCube.k8Field (D8.Dart x) _ D8.ordVV (SC.Cover.incTags x.P.GS (D8.zVD D z))
                (fun _ => (0 : ℂ)) (D8.WqT K (D8.zVD D z) T_pins) (D8.fqT (D8.zVD D z)) q u) =
              fun _ _ _ => 0 := by
            funext _ q u; unfold SCCube.k8Field; split_ifs <;> simp
          rw [h0, hfl0]; simp [SCCube.Bmat, SCCube.pderiv]
        have hk := heat_ne_zero_k4 hd hK hb he hheat
        refine ⟨hk.1, hk.2, fun _ hlen2 => ?_⟩
        exfalso
        obtain ⟨hsite_eq, a0, b0, hmat_eq, hiff1⟩ := hmat_site hch
        have hz_T0 : z ∈ SC.Proj.nodes (T0D D) := by
          cases e with
          | none => exact hz_nd
          | some sv => exact (allPos_shortAt_sub K.bblk sv.1 (T0D D)).1 hz_nd
        obtain ⟨A, hA_eq, _, _, _, _, _, hA_last, _, _, _⟩ :=
          arm_props_node x w hw hj hroot (hDu ▸ hcut) (hDu ▸ hreal) hz_T0
        obtain ⟨y_z, hy_z⟩ := Option.isSome_iff_exists.mp (hreal.1 z hz_T0)
        have hleg_eq : D4.mainLeg r = A.map ConcreteC.vEnc := by
          unfold D8.arm at harm_z; rw [hDu, hA_eq] at harm_z; exact (Option.some.inj harm_z).symm
        have hsite_v : r.site = some (ConcreteC.vEnc y_z) := by
          rw [hsite_eq, hleg_eq, List.getLast?_map, hA_last, hy_z]; rfl
        have hzvd : D8.zVD D z = y_z := by simp [D8.zVD, hy_z]
        have he0_eq : e0 = D4.undart x b0 := by simp [e0, ab, hmat_eq]
        have hvdec_site : ConcreteC.vDec x.P (r.site.getD 0) = y_z := by
          rw [hsite_v]; exact ConcreteC.vDec_vEnc x.P y_z
        rw [he0_eq, hzvd, ← hvdec_site] at heQ
        have hlen1 := hiff1.mp heQ
        omega
      · rw [if_neg heQ] at hentry
        by_cases hex : ∃ γ ∈ pins, D8.occEdgeD D γ = e0 ∧ D8.arm x D γ = r.legs[1]?
        swap
        · rw [if_neg hex] at hentry; exact absurd rfl hentry
        rw [if_pos hex] at hentry
        obtain ⟨γ, hγ_pin, hocc_γ, harm_γ⟩ := hex
        have hdiff : D8.heat x K D e pins σ g_row z (Function.update pm e0 true) -
            D8.heat x K D e pins σ g_row z (Function.update pm e0 false) ≠ 0 := by
          intro h0; apply hentry
          have hfl0 : @SCCube.k8Field (D8.Dart x) _ D8.ordVV (SC.Cover.incTags x.P.GS (D8.zVD D z))
              (fun _ => (0 : ℂ)) (D8.WqT K (D8.zVD D z) T_pins) (D8.fqT (D8.zVD D z)) q0 (D8.cube L p x η) = 0 := by
            unfold SCCube.k8Field; split_ifs <;> simp
          rw [h0, hfl0, mul_zero]
        have hkd := heat_diff_ne_zero_k4 hd hK hb hcut he hγ_pin hocc_γ hdiff
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hγ_pin).2
        refine ⟨hkd.1, fun g0 hg0 hc => (hkd.2 g0 hg0 hc).1, fun _ hlen2 => ?_⟩
        have htest_eq : r.legs[1]? = some (D4.testLeg r) := by
          unfold D4.testLeg
          cases h1 : r.legs[1]? with
          | none => exfalso; have := List.getElem?_eq_none_iff.mp h1; omega
          | some l1 => simp
        exact ⟨γ, y, hγ_pin, hy, harm_γ.trans htest_eq, fun g0 hg0 hc => (hkd.2 g0 hg0 hc).2⟩
  exact ⟨j, s₀, u₀, z, ⟨hphys, hroot, hwt, hn, hz_nd, harm_z, hlegs,
    houtput_props.1, houtput_props.2.1, houtput_props.2.2⟩⟩

end ActiveGeom

/-! ## Section 3. `(G9)` slope bound from `stoppedProb ≠ 0` -/

section G9Bound

variable {d m : ℕ}

/-- Monotonicity of `SCShort.z1W` in the witness predicate when comparing `{o}` (mult 1) to `{0}` (mult 1). -/
private theorem z1W_le_single {T0 : PTree (d - 1)} {Blast o : ℕ} {lam : ℝ}
    {P₁ P₂ : SC.Proj.Pos (d - 1) → ℕ → Prop} {p0 : SC.Proj.Pos (d - 1)}
    (himp : ∀ y ∈ SCShort.subPos T0 p0, P₁ y o → P₂ y 0) :
    SCShort.z1W d Blast lam T0 {o} (fun _ => 1) P₁ p0 ≤
    SCShort.z1W d Blast lam T0 {0} (fun _ => 1) P₂ p0 := by
  classical
  unfold SCShort.z1W
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by positivity)
  simp only [Finset.sum_singleton, Nat.cast_one, one_mul]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (himp y hy h1) h2
  · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
  · exact le_rfl

/-- `SCShort.z1W` is always nonnegative. -/
private theorem z1W_nonneg {T0 : PTree (d - 1)} {Blast : ℕ} {lam : ℝ}
    {Ostar : Finset ℕ} {mult : ℕ → ℕ} {P : SC.Proj.Pos (d - 1) → ℕ → Prop}
    (p0 : SC.Proj.Pos (d - 1)) :
    0 ≤ SCShort.z1W d Blast lam T0 Ostar mult P p0 := by
  classical
  unfold SCShort.z1W
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun o _ => ?_)
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · exact le_rfl

/-- Along a prefix `y <+: s` of a realized tree position `s ∈ allPos T0` with `R.lab s = some ws`
and `R.lab y = some wy`, `G.edist wy ws ≤ s.length - y.length`. -/
private theorem tree_prefix_edist_le {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {T0 : PTree (d - 1)} (R : SC.Proj.Realize G u T0)
    {s y : SC.Proj.Pos (d - 1)} {ws wy : V}
    (hs : s ∈ SCShort.allPos T0) (hpref : y <+: s)
    (hws : R.lab s = some ws) (hwy : R.lab y = some wy) :
    G.edist wy ws ≤ ((s.length - y.length : ℕ) : ℕ∞) := by
  obtain ⟨δ, rfl⟩ := hpref
  rw [List.length_append, Nat.add_sub_cancel_left]
  induction δ using List.reverseRecOn generalizing ws with
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.cast_zero] at hws ⊢
    rw [Option.some.inj (hwy.symm.trans hws), SimpleGraph.edist_self]
  | append_singleton δ' a ih =>
    have hpar_nd : y ++ δ' ∈ SC.Proj.nodes T0 := by
      have hmem : (y ++ δ') ++ [a] ∈ SCShort.allPos T0 := by simpa [List.append_assoc] using hs
      rcases mem_union.mp hmem with hnd | hlf
      · exact nodes_of_prefix (List.prefix_append _ _) hnd
      · exact leaf_parent_mem_nodes hlf
    obtain ⟨wp, hwp⟩ := Option.isSome_iff_exists.mp (R.node_some _ hpar_nd)
    have hstep : G.Adj wp ws := R.adj (y ++ δ') hpar_nd a wp ws hwp (by simpa [List.append_assoc] using hws)
    have h1 := ih (mem_union_left _ hpar_nd) hwp
    have h2 : G.edist wp ws ≤ 1 := by
      have := SimpleGraph.edist_le (SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil)
      simpa using this
    calc G.edist wy ws ≤ G.edist wy wp + G.edist wp ws := SimpleGraph.edist_triangle
      _ ≤ (δ'.length : ℕ∞) + 1 := add_le_add h1 h2
      _ = (((δ' ++ [a]).length : ℕ) : ℕ∞) := by simp

/-- If `isRegOf L0 b0 T0 (stoppedFn L0 b0 T0 W θ) v' = true`, then `W v' < θ v'`. -/
private theorem weight_lt_th_of_isRegOf {L0 b0 : ℕ} {T0 : PTree (d - 1)}
    {W θ : SC.Proj.Pos (d - 1) → ℝ} {v' : SC.Proj.Pos (d - 1)}
    (hreg : SC.Proj.isRegOf L0 b0 T0 (SCShort.stoppedFn L0 b0 T0 W θ) v' = true) :
    W v' < θ v' := by
  classical
  let sp := SCShort.stoppedFn L0 b0 T0 W θ
  have hnot_sp : ∀ q0 ∈ SCShort.regRootsT0 L0 b0 T0, q0 <+: v' → sp q0 = false := by
    intro q0 hq0 hpref
    by_cases heq : q0 = v'
    · subst heq; exact (isRegOf_not_stopped hreg).1
    · unfold SCShort.regRootsT0 at hq0
      obtain ⟨⟨q1, knd⟩, hq1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq0)
      have hqlay := (List.mem_filter.mp hq1).1
      exact (isRegOf_not_stopped hreg).2 q1 knd hqlay hpref heq
  have hv'_mem : v' ∈ SCShort.regRootsT0 L0 b0 T0 := by
    have hlay := isRegOf_mem_layoutT0 hreg
    unfold SCShort.regRootsT0
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v', PieceKind.regular),
      List.mem_filter.mpr ⟨hlay, by simp⟩, rfl⟩)
  have hlt_all : ∀ k (q0 : SC.Proj.Pos (d - 1)), q0.length = k →
      q0 ∈ SCShort.regRootsT0 L0 b0 T0 → q0 <+: v' → W q0 < θ q0 := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro q0 hq0k hq0 hpref
      by_contra hge; push Not at hge
      have hreach : SCShort.isReached L0 b0 T0 W θ q0 := by
        refine ⟨hq0, fun q' hq' hpre' hne' => ?_⟩
        have hlen_lt : q'.length < k := by
          rw [← hq0k]
          exact lt_of_le_of_ne hpre'.length_le (fun heq => hne' (hpre'.eq_of_length heq))
        exact ih q'.length hlen_lt q' rfl hq' (hpre'.trans hpref)
      have hin : q0 ∈ SCShort.stopSet L0 b0 T0 W θ :=
        mem_filter.mpr ⟨hq0, hreach, hge⟩
      have hspT : sp q0 = true := stoppedFn_eq_true_iff.mpr hin
      have hspF := hnot_sp q0 hq0 hpref
      rw [hspT] at hspF; cases hspF
  exact hlt_all v'.length v' rfl hv'_mem List.prefix_rfl

open scoped Classical in
/-- `(G9)` slope bound `FG9s S9 K9 m t` for both `D8.possible = true` and `D8.possible = false`,
discharged directly via `SCShort.g9_slope` (for any abstract `L : Plan d` with `K.Ok` and
`0 < decay L < 1`, keeping elaboration instant). -/
theorem g9_of_stoppedProb (hd : 2 ≤ d)
    (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hK : (D6.Grid L p x).Ok) (hdec : 0 < D8.decay L ∧ D8.decay L < 1)
    (hw : x.P.live w)
    (req : D8.Request x) (hpath : req.path = w)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V}
    (hjlt : j < x.t) (hpos : req.inc.1.pos = j)
    (hphys : D6.physical x w req.idx = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hwt : D6.weight x w req.idx (some (j, s₀)) ≠ 1)
    (hrho : 1 ≤ req.inc.1.rho)
    {D_em : D8.Labels x} {B : D8.Mask d}
    (hB : B ⊆ D8.roots L x req)
    (hprob : D8.stoppedProb L x req D_em B ≠ 0)
    {o : ℕ} (ho : o ≤ x.t) (ho_ne : o ≠ j)
    (hreach_o : D8.possible L x req →
      ∃ b : Fin 2, (D6.vertex x w o, b) ∈ D_em ∧
        Nat.pair (ConcreteC.vEnc (D6.vertex x w o)) b.val ∉ D8.exempt x req)
    {s : SC.Proj.Pos (d - 1)} {ws : x.V}
    (hs_all : s ∈ SCShort.allPos (D8.layout x (D6.Grid L p x) (D8.tree x req)
      (if D8.possible L x req then
        some (D8.stopped L x req B, 1) else none)))
    (hslab : CompT11.layLab (D8.tree x req).c s = some ws)
    (g0 : ℕ) (hg0 : j + g0 ≤ x.t)
    (hdir : (s₀ ≠ AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩)) ∨
      (let sp := if D8.possible L x req then D8.stopped L x req B else fun _ => false
       let J := fun k => D8.nextIdx (D8.tree x req).c (D6.vertex x w (j + 2 + k))
         (D8.chain (D8.tree x req).c (D6.vertex x w) j k)
       (j < o → g0 ≤ o - j) ∧
       SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
         (T0D (D8.tree x req)) J (fun q => sp q = true) ≠ .a ∧
       (SC.Phi.K4.k4case2 L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g0
         (T0D (D8.tree x req)) J (fun q => sp q = true) = .c →
         ¬ (SC.Proj.k4a L.block.Lblk L.block.Bbuf L.block.omegaK4 g0 J <+: s))))
    {m_arm : ℕ}
    (hdist : ∃ ds : ℕ, x.P.GS.edist ws (D6.vertex x w o) = (ds : ℕ∞) ∧
      ds ≤ m_arm + L.block.Dc) :
    SC.Phi.Filter.FGeom.FG9s L.block.S9 L.block.K9 m_arm (s.length + 1) := by
  classical
  let K := D6.Grid L p x
  have hL : 1 ≤ K.Lblk := hK.2.1
  have hω : 0 ≤ K.omegaK4 := by linarith [hK.param.pos, hK.param.two_le]
  have hj : j ≤ x.t := le_of_lt hjlt
  have hadj : x.P.GS.Adj (D6.vertex x w j) u₀ := slotRoot_adj x w hw hj hroot
  have htree_eq : D8.tree x req = D8.slot x w req.idx req.inc.1.rho := by
    unfold D8.tree; rw [hpath]
  obtain ⟨hDu, hcut, hbalC, hbal, hreal⟩ :=
    htree_eq ▸ slot_geom x w hd req.idx hphys hroot hadj hwt hrho
  let T0 := T0D (D8.tree x req)
  let R := CompT11.mkRealize (hDu ▸ hreal)
  let sp : SC.Proj.Pos (d - 1) → Bool :=
    if D8.possible L x req then D8.stopped L x req B else fun _ => false
  have hstop_ok : SCShort.StopRootsOK K.Lblk K.bblk T0 sp := by
    unfold sp; split_ifs
    · exact stopRootsOK_stopped L x req B
    · intro r hr; cases hr
  have hlay_eq : D8.layout x K (D8.tree x req)
      (if D8.possible L x req then some (D8.stopped L x req B, 1) else none) =
      SC.Proj.shortAt K.bblk T0 sp := by
    by_cases hp : D8.possible L x req <;>
      simp [T0, sp, hp, D8.layout, CompT11.shortAt_false_t11]
  have hs_short : s ∈ SCShort.allPos (SC.Proj.shortAt K.bblk T0 sp) := hlay_eq ▸ hs_all
  have hs_T0 : s ∈ SCShort.allPos T0 := by
    have hsub := allPos_shortAt_sub K.bblk sp T0
    rcases mem_union.mp hs_short with hn | hl
    · exact mem_union_left _ (hsub.1 hn)
    · exact hsub.2 hl
  let θ : SC.Proj.Pos (d - 1) → ℝ :=
    if D8.possible L x req then (fun z => if z ∈ B then 1 / 2 else 1) else fun _ => 1
  have hTh : SCShort.ThOK θ := by
    unfold θ; split_ifs
    · exact (exists_thOK_of_stoppedProb_ne_zero L p x hK req D_em hB hprob).1
    · intro _; constructor <;> norm_num
  have hW_lt : ∀ v', SC.Proj.isRegOf K.Lblk K.bblk T0 sp v' = true →
      SCShort.z1W d K.Blast (D8.decay L) T0 {o} (fun _ => 1)
        (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' < θ v' := by
    intro v' hv'
    by_cases hposs : D8.possible L x req
    · have hth_spec := exists_thOK_of_stoppedProb_ne_zero L p x hK req D_em hB hprob
      let W_D : SC.Proj.Pos (d - 1) → ℝ := fun z => ∑ a ∈ D_em, D8.massAt L x req z a
      have hsp_eq : sp = SCShort.stoppedFn K.Lblk K.bblk T0 W_D θ := by
        simp only [sp, θ, if_pos hposs]
        exact hth_spec.2.2.symm
      rw [hsp_eq] at hv'
      have hWD_lt : W_D v' < θ v' := weight_lt_th_of_isRegOf hv'
      obtain ⟨b, hb_mem, hb_nexp⟩ := hreach_o hposs
      have hmass_le : D8.massAt L x req v' (D6.vertex x w o, b) ≤ W_D v' := by
        refine Finset.single_le_sum (fun a _ => ?_) hb_mem
        unfold D8.massAt; split_ifs
        · exact le_rfl
        · exact z1W_nonneg v'
      have hmass_eq : D8.massAt L x req v' (D6.vertex x w o, b) =
          SCShort.z1W d K.Blast (D8.decay L) T0 {0} (fun _ => 1)
            (fun y _ => D8.witness L x req y (D6.vertex x w o)) v' := by
        unfold D8.massAt; rw [if_neg hb_nexp]; rfl
      have hwit_le : SCShort.z1W d K.Blast (D8.decay L) T0 {o} (fun _ => 1)
          (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' ≤
          SCShort.z1W d K.Blast (D8.decay L) T0 {0} (fun _ => 1)
            (fun y _ => D8.witness L x req y (D6.vertex x w o)) v' :=
        z1W_le_single fun y _ hwit =>
          witness_of_isWitness L x w hw hpath hj ho hpos hDu R rfl hwit
      linarith
    · have hzero : SCShort.z1W d K.Blast (D8.decay L) T0 {o} (fun _ => 1)
          (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' = 0 := by
        unfold SCShort.z1W
        have hsum0 : ∑ y ∈ SCShort.subPos T0 v', ∑ o' ∈ ({o} : Finset ℕ),
            (if SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R y o' then
              ((1 : ℕ) : ℝ) * (d : ℝ) ^ (-(1 - D8.decay L) * ((y.length - v'.length : ℕ) : ℝ))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          simp only [Finset.sum_singleton]
          rw [if_neg]; intro hwit
          have hw' := witness_of_isWitness L x w hw hpath hj ho hpos hDu R rfl hwit
          exact hposs ⟨y, hwit.1, o, mem_range.mpr (Nat.lt_succ_of_le ho),
            by rw [hpath]; exact hw'⟩
        rw [hsum0, mul_zero]
      simp only [θ, if_neg hposs]
      linarith
  have hex_k : ∃ m : ℕ, s.length < (m + 1) * K.Lblk ∨
      SC.Proj.isRegOf K.Lblk K.bblk T0 sp (s.take (m * K.Lblk)) = false :=
    ⟨s.length, Or.inl (by nlinarith)⟩
  set k := Nat.find hex_k with hk_def
  have hk_spec : s.length < (k + 1) * K.Lblk ∨
      SC.Proj.isRegOf K.Lblk K.bblk T0 sp (s.take (k * K.Lblk)) = false := Nat.find_spec hex_k
  have hk_min : ∀ m < k, (m + 1) * K.Lblk ≤ s.length ∧
      SC.Proj.isRegOf K.Lblk K.bblk T0 sp (s.take (m * K.Lblk)) = true := by
    intro m hm
    have hnot := Nat.find_min hex_k hm
    push Not at hnot
    exact ⟨hnot.1, by cases h1 : SC.Proj.isRegOf K.Lblk K.bblk T0 sp (s.take (m * K.Lblk)) <;> simp_all⟩
  have hk_mul_le : k * K.Lblk ≤ s.length := by
    cases hk_eq : k with
    | zero => simp
    | succ k' => exact (hk_min k' (by omega)).1
  set y := s.take (k * K.Lblk) with hy_def
  have hy_pref : y <+: s := List.take_prefix _ s
  have hy_len : y.length = k * K.Lblk := List.length_take_of_le hk_mul_le
  have hy_reg_anc : ∀ m < k, SC.Proj.isRegOf K.Lblk K.bblk T0 sp (y.take (m * K.Lblk)) = true := by
    intro m hm
    have htk : y.take (m * K.Lblk) = s.take (m * K.Lblk) := by
      rw [hy_def, List.take_take, Nat.min_eq_left (by nlinarith)]
    rw [htk]; exact (hk_min m hm).2
  have hdiff_le : s.length - y.length ≤ K.Blast + 1 := by
    have hBlast_ge : Probe2Layout.Blast K.Lblk K.bblk ≤ K.Blast := hK.2.2.1
    rcases hk_spec with hlt | hnr
    · have hL_le : K.Lblk ≤ Probe2Layout.Blast K.Lblk K.bblk := by
        unfold Probe2Layout.Blast; omega
      have hmul : (k + 1) * K.Lblk = k * K.Lblk + K.Lblk := by ring
      rw [hy_len]; omega
    · have hs_act : s ∈ SCShort.allPos (SC.Proj.actT K.bblk T0 sp (fun _ => false)) := by
        simpa [SC.Proj.actT, promAt_false] using hs_short
      have hsplit : y ++ s.drop (k * K.Lblk) = s := List.take_append_drop _ s
      obtain ⟨sub, hsub, hdrop_le⟩ := allPos_sub_mx (hsplit.symm ▸ hs_act)
      have hmx := nonreg_subtree_mx_le hL hbal hstop_ok ⟨k, hy_len, hy_reg_anc⟩ hnr hsub
      have hdl : (s.drop (k * K.Lblk)).length = s.length - y.length := by
        rw [List.length_drop, hy_len]
      omega
  have hy_nd : y ∈ SC.Proj.nodes T0 := by
    cases hk_eq : k with
    | zero =>
      rw [hy_def, hk_eq, Nat.zero_mul, List.take_zero]
      unfold T0 T0D CompT11.layT
      have hrt : ([] : List (Fin (d - 1 + 1 + 1))) ∈ (D8.tree x req).c.S := hcut.root_mem
      simp only [CompT11.treeOf, hrt, ↓reduceIte]
      exact CompT11.nil_mem_nodes_node_t11 _
    | succ k' =>
      have hreg_prev := hy_reg_anc k' (by omega)
      obtain ⟨sprev, hsprev, hmn⟩ := layoutAux_regular_sub (isRegOf_mem_layoutT0 hreg_prev)
      have htk_drop : y = y.take (k' * K.Lblk) ++ y.drop (k' * K.Lblk) := (List.take_append_drop _ _).symm
      rw [htk_drop]
      refine node_of_sub_mn hsprev ?_
      rw [List.length_drop, hy_len, hk_eq]
      have hsub_eq : (k' + 1) * K.Lblk - k' * K.Lblk = K.Lblk := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      omega
  obtain ⟨wy, hwy⟩ := Option.isSome_iff_exists.mp (R.node_some y hy_nd)
  obtain ⟨ds, hds_eq, hds_le⟩ := hdist
  have hreach_ws : x.P.GS.Reachable ws (D6.vertex x w o) :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hds_eq]; exact ENat.natCast_ne_top ds)
  have hed_yw : x.P.GS.edist wy ws ≤ ((s.length - y.length : ℕ) : ℕ∞) :=
    tree_prefix_edist_le R hs_T0 hy_pref hslab hwy
  have hreach_yw : x.P.GS.Reachable wy ws :=
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed_yw)
  have hreach_wy : x.P.GS.Reachable wy (D6.vertex x w o) := hreach_yw.trans hreach_ws
  have hed_tri : x.P.GS.edist wy (D6.vertex x w o) ≤
      x.P.GS.edist ws (D6.vertex x w o) + ((s.length - y.length : ℕ) : ℕ∞) := by
    calc x.P.GS.edist wy (D6.vertex x w o)
        ≤ x.P.GS.edist wy ws + x.P.GS.edist ws (D6.vertex x w o) := SimpleGraph.edist_triangle
      _ ≤ ((s.length - y.length : ℕ) : ℕ∞) + x.P.GS.edist ws (D6.vertex x w o) := add_le_add hed_yw le_rfl
      _ = x.P.GS.edist ws (D6.vertex x w o) + ((s.length - y.length : ℕ) : ℕ∞) := add_comm _ _
  let offB : Prop := s₀ ≠ AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩)
  have hgen : SCShort.GenuineSiteGeom x.P.GS (D6.vertex x w) (D8.geodesic x)
      K.Lblk K.bblk K.Blast K.Bbuf K.deltaZ1 K.omegaK4 j o T0 R {o} (fun _ => 1)
      θ (D8.decay L) s ws g0 offB := by
    refine ⟨⟨y, wy, hy_pref, hdiff_le, hslab, hwy, hreach_ws, hreach_wy, hed_tri, ?_⟩⟩
    by_cases hy0 : y = []
    · exact Or.inl hy0
    · right
      have hk_pos : 1 ≤ k := by
        cases hk_eq : k with
        | zero => exfalso; apply hy0; rw [hy_def, hk_eq, Nat.zero_mul, List.take_zero]
        | succ _ => omega
      let v' := y.take ((k - 1) * K.Lblk)
      have hv'_reg : SC.Proj.isRegOf K.Lblk K.bblk T0 sp v' = true :=
        hy_reg_anc (k - 1) (by omega)
      have hv'_mem : v' ∈ SCShort.regRootsT0 K.Lblk K.bblk T0 := by
        unfold SCShort.regRootsT0
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v', PieceKind.regular),
          List.mem_filter.mpr ⟨isRegOf_mem_layoutT0 hv'_reg, by simp⟩, rfl⟩)
      have hv'_len : v'.length = (k - 1) * K.Lblk :=
        List.length_take_of_le (by rw [hy_len]; exact Nat.mul_le_mul_right _ (by omega))
      have hv'_diff : y.length - v'.length = K.Lblk := by
        rw [hy_len, hv'_len]
        cases hk_eq : k with
        | zero => omega
        | succ k' => simp [Nat.add_mul]
      obtain ⟨arm, harm_eq, hwalk, hnd, hhd, halen, h1eq, hlast, _, hne_prev, hne_next⟩ :=
        arm_props_node x w hw hj hroot (hDu ▸ hcut) (hDu ▸ hreal) hy_nd
      have hW_lt' : SCShort.z1W (d - 1 + 1) K.Blast (D8.decay L) T0 {o} (fun _ => 1)
          (SCShort.IsWitness x.P.GS (D6.vertex x w) (D8.geodesic x) K.deltaZ1 j R) v' < θ v' := by
        rw [show d - 1 + 1 = d by omega]; exact hW_lt v' hv'_reg
      refine ⟨mem_singleton_self o, ho_ne, mem_union_left _ hy_nd, hy0,
        ⟨v', hv'_mem, List.take_prefix _ y, hv'_diff, hW_lt'⟩,
        ⟨arm, harm_eq, hwalk, hnd, hhd, halen, hne_prev, hlast.trans hwy, hreach_wy,
          fun hoff => ⟨hne_next hjlt hoff, hne_prev⟩, ?_, ?_⟩⟩
      · intro hnot_off hjo
        rcases hdir with hoff | hdir_on
        · exact absurd hoff hnot_off
        · exact hdir_on.1 hjo
      · intro hnot_off
        rcases hdir with hoff | hdir_on
        · exact absurd hoff hnot_off
        · have hs0_eq : s₀ = AH.N.RD8S.slotL (letterAt w ⟨j, hjlt⟩) := by
            by_contra hne; exact hnot_off hne
          have hu0_eq : u₀ = D6.vertex x w (j + 1) := by
            unfold D4.slotRoot at hroot
            obtain ⟨y0, hy0_sl, hif0⟩ := Option.bind_eq_some_iff.mp hroot
            split_ifs at hif0; cases hif0
            rw [hs0_eq, bareVtx_succ_slot_eq_pub x w hw hjlt] at hy0_sl
            exact (Option.some.inj hy0_sl).symm
          have hcut_v1 : IsCut x.P.GS (d - 1 + 1) (D6.vertex x w (j + 1)) (some (D6.vertex x w j)) (D8.tree x req).c :=
            hu0_eq ▸ (hDu ▸ hcut)
          have hnot_below_y : SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0
              (CompT11.layT (D8.tree x req).c)
              (fun m => D8.nextIdx (D8.tree x req).c (D6.vertex x w (j + 2 + m))
                (D8.chain (D8.tree x req).c (D6.vertex x w) j m))
              (fun q => sp q = true) = .c →
              ¬ (SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0
                (fun m => D8.nextIdx (D8.tree x req).c (D6.vertex x w (j + 2 + m))
                  (D8.chain (D8.tree x req).c (D6.vertex x w) j m)) <+: y) := fun hc hy_p =>
            hdir_on.2.2 hc (hy_p.trans hy_pref)
          exact k4_pieceRoot_initNatRun_bound x w hL hω hj hg0 hw hcut_v1 hy_len hy_reg_anc
            harm_eq hhd hdir_on.2.1 hnot_below_y
  have hg9 := SCShort.g9_slope (d - 1) K hK (by omega) (D8.decay L) hdec.1 hdec.2
    x.P.GS (D6.vertex x w) (D8.geodesic x) (geodesic_isGeoMap x) j o T0 R {o} (fun _ => 1)
    θ hTh (fun _ _ => ⟨le_rfl, Nat.le_succ 1⟩) s ws g0 m_arm offB hgen ⟨ds, hds_eq, hds_le⟩
  exact hg9.2.1

end G9Bound

end CritFPTAS.CA1V2J.P7.altAgy
