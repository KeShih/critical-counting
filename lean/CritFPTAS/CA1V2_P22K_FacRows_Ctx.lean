import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P22_alt_agy
import CritFPTAS.CA1V2_P7_Ordinary
import CritFPTAS.CA1V2_P23_Window

/-!
# CA-1 v2, P22K-A1_2, `FacRows`. One pair of twin rows

Status report: `scratch/p7k-status/P22-FacRows.md`.

`Ctx` packages one row `q` of a part `I` of a record of `a` and its twin row `r` of the jet
twin `J` of a record of `b` (the hypotheses of `FacRows`, CA1V2_P22K_A1_2_Factors.lean:72).
Proved here: the field equalities of the twin rows, the verdict of the source record
(`Dictionary.Same.resolve`), and the raw agreement at offset `k` on the region read by the
row factor (`wide`): the window of `I` (`window_raw`), the band of radius `D11.reach` around
the row (`D11.rowBand`) and the B22 support window (`IRec.wins` in the margin).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.FR
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux
open D10 (Trial Code)
open private P7.named_position P7.success_trace from CritFPTAS.CA1V2_P7_Window
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- One pair of twin rows of twin parts of two matched records. -/
structure Ctx (L : Plan d) (p : Par) (x : Instc d) (a b : Word d x.t)
    (I J : CA2.Part d x.t) (k : ℕ) (q r : D4.Inc d) where
  hr : 1 ≤ p.R
  hg : 2 ≤ L.block.g
  ha : x.P.live a
  hb : x.P.live b
  ctx : D11.Context x
  code : Code d
  A : D11.Record L p x
  B : D11.Record L p x
  hA : A ∈ D11.matching L p x a ctx code
  hB : B ∈ D11.matching L p x b ctx code
  hI : I ∈ A.parts
  hJ : J ∈ B.parts
  hk : Anchored x a b I k
  tw : JetTwin k I J
  hq : q ∈ D4.rows I.recd
  hrr : r ∈ D4.rows J.recd
  e1 : rowCore r.1 = rowCore (rowShift k q.1)
  e2 : rxCore r.2 = rxCore (rxShift k q.2)

namespace Ctx
variable {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t} {I J : CA2.Part d x.t}
  {k : ℕ} {q r : D4.Inc d} (C : Ctx L p x a b I J k q r)
include C

theorem g1 : 1 ≤ L.block.g := le_trans (by decide : 1 ≤ 2) C.hg
theorem recA : C.A ∈ D11.records L p x a := records_of_matching L p x C.hA
theorem recB : C.B ∈ D11.records L p x b := records_of_matching L p x C.hB
theorem placedA : C.A.parts ∈ D8.placements L p x a := placement_of_records L p x C.recA
theorem placedB : C.B.parts ∈ D8.placements L p x b := placement_of_records L p x C.recB

theorem agree : Dictionary.Agrees x b a (D11.required L p x a C.A.parts C.A.neg) :=
  agrees_pair L p x C.ha C.hA C.hB

/-- Every record of the fibre of `a` has verdict one in `b` (and conversely). -/
theorem verdict_one : Dictionary.verdict L p x b a C.A = 1 :=
  Dictionary.Same.resolve L p x b a
    (Dictionary.same_of_matching L p x b a C.hb C.ha _ _ _ _ C.hB C.hA)

theorem verdict : Dictionary.verdict L p x b a C.A ≠ 0 := by
  rw [C.verdict_one]; exact one_ne_zero

theorem loc : CoverLocal L x I := coverLocal_of_placement L p x a C.hr C.hg C.placedA C.hI
theorem locB : CoverLocal L x J := coverLocal_of_placement L p x b C.hr C.hg C.placedB C.hJ

theorem wf : WF4 L.block x.t I.recd := wf4_of_records L p x C.g1 C.recA C.hI

theorem fl : I.recd.base.first ≤ I.recd.base.last := C.wf.2.2.1

theorem pos_le : q.1.pos ≤ x.t :=
  (P7.placement_info L p x a C.hr C.hg C.placedA C.hI C.hq).2.1

theorem named (hn : q.2.nm.isSome) :
    I.recd.base.term.s ≤ q.1.pos ∧ q.1.pos ≤ I.recd.base.term.e ∧ q.1.pos < x.t :=
  P7.named_position L p x C.hr C.hg a C.placedA C.hI C.hq hn

/-! ## Field equalities of the twin rows -/

theorem pos : r.1.pos = q.1.pos + k := (congrArg RowD.pos C.e1 :)
theorem slot : r.1.slot = q.1.slot := (congrArg RowD.slot C.e1 :)
theorem ch : r.1.ch = q.1.ch := (congrArg RowD.ch C.e1 :)
theorem alt : r.1.alt = q.1.alt := (congrArg RowD.alt C.e1 :)
theorem term : r.1.term = q.1.term := (congrArg RowD.term C.e1 :)
theorem rho : r.1.rho = q.1.rho := (congrArg RowD.rho C.e1 :)
theorem traj : r.1.traj = q.1.traj := (congrArg RowD.traj C.e1 :)
theorem qry : r.1.qry = q.1.qry := (congrArg RowD.qry C.e1 :)
theorem legs : r.1.legs = q.1.legs := (congrArg RowD.legs C.e1 :)
theorem phase : r.1.phase = q.1.phase := (congrArg RowD.phase C.e1 :)
theorem matIO : r.1.matIO = q.1.matIO := (congrArg RowD.matIO C.e1 :)
theorem site : r.1.site = q.1.site := (congrArg RowD.site C.e1 :)
theorem tag : r.1.tag = q.1.tag := (congrArg RowD.tag C.e1 :)
theorem nm : r.2.nm = q.2.nm.map (nameShift k) := (congrArg RowX.nm C.e2 :)

theorem nm_isSome : r.2.nm.isSome = q.2.nm.isSome := by rw [C.nm, Option.isSome_map]

theorem role : (r.2.nm.map fun n => D4.roleNo n.role) = q.2.nm.map fun n => D4.roleNo n.role := by
  rw [C.nm, Option.map_map]; rfl

theorem baseEq : J.recd.base.term = shR k I.recd.base.term ∧
    J.recd.base.str = I.recd.base.str.map (shR k) ∧
    J.recd.base.strPiv = I.recd.base.strPiv.map (· + k) ∧
    J.recd.base.tmark = I.recd.base.tmark + k ∧ J.recd.base.tkind = I.recd.base.tkind := by
  have h := congrArg IRec2.base C.tw.recd
  exact ⟨(congrArg IRec.term h :), (congrArg IRec.str h :), (congrArg IRec.strPiv h :),
    (congrArg IRec.tmark h :), (congrArg IRec.tkind h :)⟩

theorem start : J.recd.base.term.s = I.recd.base.term.s + k := by rw [C.baseEq.1]; rfl
theorem finish : J.recd.base.term.e = I.recd.base.term.e + k := by rw [C.baseEq.1]; rfl
theorem span : J.recd.base.term.span = I.recd.base.term.span := by
  rw [Rec.span, Rec.span, C.start, C.finish]; omega

/-- The reach of the twin row is that of the source row. -/
theorem reach : D11.reach L J.recd r.1 = D11.reach L I.recd q.1 := by
  have hs : D4.short r.1 = D4.short q.1 := by simp only [D4.short, C.ch]
  have hl : D4.lowRange L r.1 = D4.lowRange L q.1 := by simp only [D4.lowRange, C.traj, C.alt]
  have ht : (D4.testAt r.1).map Prod.snd = (D4.testAt q.1).map Prod.snd := by
    unfold D4.testAt
    rw [C.term]
    cases q.1.term <;> simp [C.rho, C.qry]
  unfold D11.reach
  rw [hs, hl, C.term, C.span, C.rho, ht]

/-! ## The region of agreement -/

/-- The length of the B22 alternative of the row. -/
def altLen (q : D4.Inc d) : ℕ := (q.1.alt.map Prod.fst).getD 0

theorem altLen_eq : altLen r = altLen q := by simp only [altLen, C.alt]

/-- The lower end of the region read by the row factor. -/
def LO (L : Plan d) (I : CA2.Part d x.t) (q : D4.Inc d) : ℕ :=
  min (I.recd.base.first - 2) (q.1.pos - D11.reach L I.recd q.1)

/-- The upper end of the region read by the row factor. -/
def HI (L : Plan d) (I : CA2.Part d x.t) (q : D4.Inc d) : ℕ :=
  max (I.recd.base.last + L.block.g)
    (max (q.1.pos + altLen q + 1) (q.1.pos + D11.reach L I.recd q.1))

omit C in
private theorem win_mem {ls : List RowD} {u : RowD} (hu : u ∈ ls) :
    u.suppWin ⊆ (ls.map RowD.suppWin).foldr (· ∪ ·) ∅ := by
  induction ls with
  | nil => cases hu
  | cons y ys ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

/-- The region is required. -/
theorem cover {n : ℕ} (ht : n ≤ x.t) (hl : LO L I q ≤ n) (hu : n ≤ HI L I q) :
    D6.vertex x a n ∈ D11.required L p x a C.A.parts C.A.neg := by
  have hp := C.loc.rows q C.hq
  have hp1 := hp.1
  have hp2 := hp.2
  have hg := C.hg
  unfold LO at hl
  unfold HI at hu
  rw [min_le_iff] at hl
  rw [le_max_iff, le_max_iff] at hu
  by_cases hs : I.recd.base.first - 2 ≤ n ∧ n ≤ I.recd.base.last + L.block.g
  · exact required_window L p x C.g1 C.recA C.hI (by omega) (le_min ht (by omega))
  by_cases hb : q.1.pos - D11.reach L I.recd q.1 ≤ n ∧ n ≤ q.1.pos + D11.reach L I.recd q.1
  · refine mem_union_left _ (mem_image_of_mem _ (mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I, C.hI, List.mem_flatMap.mpr
        ⟨q.1, (List.of_mem_zip C.hq).1, mem_toList.mpr ?_⟩⟩))))
    simp only [D11.rowBand, D11.band, mem_Icc]
    omega
  have hlo : q.1.pos + 2 ≤ n := by omega
  have hhi : n ≤ q.1.pos + altLen q + 1 := by omega
  have hw : n - 1 ∈ q.1.suppWin := by
    unfold RowD.suppWin
    unfold altLen at hhi
    cases h : q.1.alt with
    | none => simp only [h, Option.map_none, Option.getD_none] at hhi; omega
    | some y =>
      simp only [h, Option.map_some, Option.getD_some] at hhi
      apply mem_Icc.mpr
      omega
  have hc : n - 1 ∈ D11.core L p x a C.A.parts C.A.neg := by
    refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨I, C.hI, mem_toList.mpr (mem_union_right _ (mem_inter.mpr
        ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ ?_)),
          mem_range.mpr (by omega)⟩))⟩))
    exact win_mem (List.of_mem_zip C.hq).1 hw
  refine mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨n - 1, hc, ?_⟩))))
  simp only [D11.band, mem_Icc]
  omega

/-- The anchor of the row: its own position. -/
theorem center : q.1.pos + k ≤ x.t ∧ Reports.raw x a q.1.pos = Reports.raw x b (q.1.pos + k) := by
  have hp := C.loc.rows q C.hq
  have hwf := C.fl
  have hlast := C.loc.last
  exact window_raw L p x C.g1 C.ha C.hb C.hA C.hB C.hI C.hk (by unfold lo; omega)
    (le_min C.pos_le (by omega))

/-- **Raw agreement on the region**, at offset `k`. -/
theorem wide {n : ℕ} (ht : n ≤ x.t) (hl : LO L I q ≤ n) (hu : n ≤ HI L I q) :
    n + k ≤ x.t ∧ Reports.raw x a n = Reports.raw x b (n + k) := by
  have hp := C.pos_le
  obtain ⟨hp', hc⟩ := C.center
  have hpl : LO L I q ≤ q.1.pos := by unfold LO; omega
  have hph : q.1.pos ≤ HI L I q := by unfold HI; omega
  by_cases h : n ≤ q.1.pos
  · have e := raw_bwd x C.ha C.hb C.agree hp hp' hc (q.1.pos - n)
      (fun m hm ht' => C.cover (by omega) (by omega) (by omega)) (q.1.pos - n) le_rfl (by omega)
    rw [show q.1.pos - (q.1.pos - n) = n by omega,
      show q.1.pos + k - (q.1.pos - n) = n + k by omega] at e
    exact ⟨by omega, e.2⟩
  · have e := raw_fwd x C.ha C.hb C.agree hp' hc (n - q.1.pos)
      (fun m hm ht' => C.cover ht' (by omega) (by omega)) (n - q.1.pos) le_rfl (by omega)
    rwa [show q.1.pos + (n - q.1.pos) = n by omega,
      show q.1.pos + k + (n - q.1.pos) = n + k by omega] at e

/-- Vertices on the region (also beyond the end of the walk). -/
theorem vtx {n : ℕ} (hl : LO L I q ≤ n) (hu : n ≤ HI L I q) :
    D6.vertex x b (n + k) = D6.vertex x a n := by
  by_cases ht : n ≤ x.t
  · exact (congrArg Prod.fst (C.wide ht hl hu).2).symm
  · simp only [D6.vertex, SCB25.bareVtx, dif_neg ht, dif_neg (show ¬ n + k ≤ x.t by omega)]

theorem prev {n : ℕ} (hl : LO L I q ≤ n) (hu : n ≤ HI L I q) (ht : n ≤ x.t) :
    D6.previous x b (n + k) = D6.previous x a n :=
  (congrArg (fun z => z.2.1) (C.wide ht hl hu).2).symm

/-- At a time `0` of the region the offset vanishes. -/
theorem zero_of {n : ℕ} (hl : LO L I q ≤ n) (hu : n ≤ HI L I q) (h0 : n = 0) : k = 0 := by
  subst h0
  have h := (C.wide (Nat.zero_le _) hl hu).2
  have := (Dictionary.left_edge x b a h).mp rfl
  omega

theorem chron {n : ℕ} (hl : LO L I q ≤ n) (hu : n ≤ HI L I q) (ht : n ≤ x.t) :
    slotChron b (n + k) = slotChron a n := by
  have e := (C.wide ht hl hu).2
  have h := congrArg (fun y => y.2.2) e
  have he := Dictionary.right_edge x b a e
  by_cases hq : n < x.t
  · simp only [Reports.raw, dif_pos hq, dif_pos (he.mp hq), Option.some.injEq] at h
    simp only [slotChron, letterAt, dif_pos hq, dif_pos (he.mp hq), h]
  · simp only [slotChron, dif_neg hq, dif_neg (mt he.mpr hq)]

theorem bareA : (x.P.bareRun a).isSome := (SC.KID.bare_path_simple x.P a).1 C.ha
theorem bareB : (x.P.bareRun b).isSome := (SC.KID.bare_path_simple x.P b).1 C.hb

/-- Neighbours at offset `k` inside the region (one step of room on the right). -/
theorem nbr {n : ℕ} (hl : LO L I q ≤ n) (hu : n + 1 ≤ HI L I q) (ht : n ≤ x.t) :
    P7.Neighbors x a b n (n + k) := by
  obtain ⟨ht', hr⟩ := C.wide ht hl (by omega)
  refine ⟨congrArg (fun y => y.2.1) hr, congrArg Prod.fst hr, ?_⟩
  have h := Dictionary.right_edge x b a hr
  by_cases hn : n < x.t
  · have e1 := P7.success_trace x a C.bareA (n + 1) hn
    have e2 := P7.success_trace x b C.bareB (n + k + 1) (h.mp hn)
    rw [e1, e2, show n + k + 1 = n + 1 + k by omega, C.vtx (by omega) hu]
  · simp [trace, show ¬ n + 1 ≤ x.t by omega, show ¬ n + k + 1 ≤ x.t by omega]

theorem root {n : ℕ} (hl : LO L I q ≤ n) (hu : n ≤ HI L I q) (ht : n ≤ x.t) (s : Fin d) :
    D4.slotRoot x b (n + k) s = D4.slotRoot x a n s := by
  have hv := C.vtx hl hu
  have hp := C.prev hl hu ht
  unfold D6.previous D6.vertex at hp
  unfold D6.vertex at hv
  simp only [D4.slotRoot, hv, hp]

/-! ## Bounds of the region -/

theorem lo_le_first : LO L I q ≤ I.recd.base.first - 2 := by unfold LO; omega
theorem last_le_hi : I.recd.base.last + L.block.g ≤ HI L I q := by unfold HI; omega
theorem reach_le_hi : q.1.pos + D11.reach L I.recd q.1 ≤ HI L I q := by unfold HI; omega
theorem lo_le_reach : LO L I q ≤ q.1.pos - D11.reach L I.recd q.1 := by unfold LO; omega
theorem alt_le_hi : q.1.pos + altLen q + 1 ≤ HI L I q := by unfold HI; omega

theorem pos_in : LO L I q ≤ q.1.pos ∧ q.1.pos + 1 ≤ HI L I q := by
  have hp := C.loc.rows q C.hq
  have := C.lo_le_first
  have := C.last_le_hi
  have := C.g1
  constructor <;> omega

end Ctx

end CritFPTAS.CA1V2J.P22.K.A1.P2.FR
end
