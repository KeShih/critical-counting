import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCGenAPI
import CritFPTAS.snangFinal
import CritFPTAS.SCForestForeDefs
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_a7_unus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue

/-!
# SPARSE-CORE sub-node [PE-SINGLE] `pe_single`

Proves `PESingleStmt d` (`SCSparseDefsPlan.lean:115`, `SCSparseSubNodes.lean:33`; `proof/sparse.md` §§4–5)
from `S7Stmt d` (`SCSparseDefs.lean:432`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms

/-! ## Part 1: Real lifts, reference activity/occupancy bounds, and algebra -/

section part1

/-- Real conversion factor `κ_R(u) = −1/(1−u) − 1/(d−1+u)` (`SCSparseDefs.lean:94`). -/
private def pes_kappaR (d : ℕ) (r : ℝ) : ℝ := -(1 / (1 - r)) - 1 / (((d : ℝ) - 1) + r)

private lemma pes_kappaC_ofReal (d : ℕ) (r : ℝ) :
    kappaC d (r : ℂ) = (pes_kappaR d r : ℂ) := by
  unfold kappaC pes_kappaR
  push_cast
  rfl

private lemma pes_rootActC_ofReal (d : ℕ) (r : ℝ) :
    rootActC d (r : ℂ) = (rootAct d r : ℂ) := by
  unfold rootActC rootAct
  push_cast
  rfl

private lemma pes_actLab_cl_eq {V : Type*} [DecidableEq V] {X Y' : Finset V} (hY'X : Y' ⊆ X)
    (d : ℕ) (u : V → ℝ) :
    actLab X d u Y' (cl u) = fun v => (extAct d X u v : ℂ) := by
  funext v
  unfold actLab cl extAct
  by_cases hv : v ∈ Y'
  · rw [if_pos hv, if_pos (hY'X hv), pes_rootActC_ofReal]
  · rw [if_neg hv]

private lemma pes_Zf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) :
    SCGen.Zf H (fun v => (b v : ℂ)) T = ((SCGen.Zf H b T : ℝ) : ℂ) := by
  unfold SCGen.Zf
  push_cast
  rfl

private lemma pes_occf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) (j : V) :
    SCGen.occf H (fun v => (b v : ℂ)) T j = ((SCGen.occf H b T j : ℝ) : ℂ) := by
  unfold SCGen.occf
  rw [pes_Zf_ofReal]
  push_cast
  rfl

private lemma pes_varf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) (i : V) :
    SCGen.varf H (fun v => (b v : ℂ)) T i = ((SCGen.varf H b T i : ℝ) : ℂ) := by
  unfold SCGen.varf
  rw [pes_occf_ofReal]
  push_cast
  rfl

private lemma pes_opathW_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (Γ : List (Finset V × V)) :
    SCGen.opathW H (fun v => (b v : ℂ)) Γ = ((SCGen.opathW H b Γ : ℝ) : ℂ) := by
  unfold SCGen.opathW
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, pes_occf_ofReal]
    push_cast
    rfl

/-- Real single-crossing covariance sum (`SCSparseDefsPlan.lean:88`). -/
private def pes_covSingleR {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (b : V → ℝ) (ord : Finset V → V → List V) (J : Finset V) (u : V → ℝ) (i j : V) : ℝ :=
  pes_kappaR d (u i) * pes_kappaR d (u j) * SCGen.varf H b J i *
    (((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)).map
      (SCGen.opathW H b)).sum

private lemma pes_covSingle_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (b : V → ℝ) (ord : Finset V → V → List V) (J : Finset V) (u : V → ℝ) (i j : V) :
    covSingle H X d par (fun v => (b v : ℂ)) ord J (cl u) i j =
      (pes_covSingleR H X d par b ord J u i j : ℂ) := by
  unfold covSingle pes_covSingleR cl
  rw [pes_kappaC_ofReal, pes_kappaC_ofReal, pes_varf_ofReal]
  have hsum : (((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)).map
        (SCGen.opathW H (fun v => (b v : ℂ)))).sum =
      ((((SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)).map
        (SCGen.opathW H b)).sum : ℂ) := by
    induction (SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1) with
    | nil => simp
    | cons Γ L ih =>
      simp only [List.map_cons, List.sum_cons, pes_opathW_ofReal, ih]
      push_cast
      rfl
  rw [hsum]
  push_cast
  rfl

/-- Minimum nonzero exterior activity for `a' ∈ (0, 1]`. -/
private def pes_actMin (d : ℕ) (a' : ℝ) : ℝ :=
  lamc d * a' / (1 + 1 / ((d : ℝ) - 1))

private lemma pes_actMin_pos {d : ℕ} (hd : 2 ≤ d) {a' : ℝ} (ha' : 0 < a') :
    0 < pes_actMin d a' := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlam := lamc_pos hd
  unfold pes_actMin
  positivity

private lemma pes_rootAct_bounds {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ rootAct d r ∧ rootAct d r ≤ lamc d := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlam := lamc_pos hd
  have hden : 1 ≤ 1 + r / ((d : ℝ) - 1) := by
    have : 0 ≤ r / ((d : ℝ) - 1) := div_nonneg hr0 hd1.le
    linarith
  unfold rootAct
  constructor
  · exact div_nonneg (mul_nonneg hlam.le (by linarith)) (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

private lemma pes_rootAct_ge_actMin {d : ℕ} (hd : 2 ≤ d) {a' r : ℝ} (ha' : 0 < a') (_ha'1 : a' ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 - a') :
    pes_actMin d a' ≤ rootAct d r := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlam := lamc_pos hd
  have hr_le1 : r ≤ 1 := by linarith
  have hden1 : 0 < 1 + r / ((d : ℝ) - 1) := by
    have : 0 ≤ r / ((d : ℝ) - 1) := div_nonneg hr0 hd1.le
    linarith
  have hden_le : 1 + r / ((d : ℝ) - 1) ≤ 1 + 1 / ((d : ℝ) - 1) := by
    gcongr
  unfold pes_actMin rootAct
  exact div_le_div₀ (mul_nonneg hlam.le (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hlam.le) hden1 hden_le

private lemma pes_extAct_bounds {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {X Y' Y : Finset V} (_hY'Y : Y' ⊆ Y) (_hYX : Y ⊆ X)
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) (v : V) :
    0 ≤ extAct d X u v ∧ extAct d X u v ≤ lamc d := by
  unfold extAct
  by_cases hvX : v ∈ X
  · rw [if_pos hvX]
    by_cases hvY' : v ∈ Y'
    · obtain ⟨h0, h1⟩ := hu.1 v hvY'
      exact pes_rootAct_bounds hd h0 (by linarith)
    · by_cases hvY : v ∈ Y
      · have h1 := hu.2.1 v (mem_sdiff.2 ⟨hvY, hvY'⟩)
        rw [h1]
        exact pes_rootAct_bounds hd zero_le_one le_rfl
      · rcases hu.2.2 v (mem_sdiff.2 ⟨hvX, hvY⟩) with ⟨h0, h1⟩ | h1
        · exact pes_rootAct_bounds hd h0 (by linarith)
        · rw [h1]; exact pes_rootAct_bounds hd zero_le_one le_rfl
  · rw [if_neg hvX]
    exact ⟨(lamc_pos hd).le, le_rfl⟩

private lemma pes_extAct_ge_actMin {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {X Y' Y : Finset V} (_hY'Y : Y' ⊆ Y) (_hYX : Y ⊆ X)
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) {v : V} (hne : extAct d X u v ≠ 0) :
    pes_actMin d (min a 1) ≤ extAct d X u v := by
  set a' := min a 1
  have ha' : 0 < a' := lt_min ha one_pos
  have ha'1 : a' ≤ 1 := min_le_right _ _
  have ha'a : a' ≤ a := min_le_left _ _
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlam := lamc_pos hd
  unfold extAct at hne ⊢
  by_cases hvX : v ∈ X
  · rw [if_pos hvX] at hne ⊢
    by_cases hvY' : v ∈ Y'
    · obtain ⟨h0, h1⟩ := hu.1 v hvY'
      exact pes_rootAct_ge_actMin hd ha' ha'1 h0 (by linarith)
    · by_cases hvY : v ∈ Y
      · have h1 := hu.2.1 v (mem_sdiff.2 ⟨hvY, hvY'⟩)
        rw [h1] at hne
        simp [rootAct] at hne
      · rcases hu.2.2 v (mem_sdiff.2 ⟨hvX, hvY⟩) with ⟨h0, h1⟩ | h1
        · exact pes_rootAct_ge_actMin hd ha' ha'1 h0 (by linarith)
        · rw [h1] at hne; simp [rootAct] at hne
  · rw [if_neg hvX]
    unfold pes_actMin
    have hden : 1 ≤ 1 + 1 / ((d : ℝ) - 1) := by
      have : 0 ≤ 1 / ((d : ℝ) - 1) := by positivity
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith

private lemma pes_mem_jSet_of_Y' {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {X Y' Y D ω : Finset V} (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X)
    (hfar : FarFromD H D Y') {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {i : V} (hi : i ∈ Y') :
    i ∈ jSet H (extAct d X u) D ω := by
  classical
  simp only [jSet, mem_filter, mem_univ, true_and]
  refine ⟨fun hiD => (hfar i hi i hiD).1 rfl, ?_, fun z hz _ hadj => (hfar i hi z hz).2 hadj⟩
  exact SCArms.N.a7_unus_act_ne_zero hd ha (hYX (hY'Y hi)) (hu.1 i hi).1 (hu.1 i hi).2

/-- `occf + vacf = 1` for `v ∈ R` with positive partition function. -/
private lemma pes_occf_add_vacf {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {R : Finset V} {v : V} (hv : v ∈ R) :
    SCGen.occf H b R v + SCGen.vacf H b R v = 1 := by
  have hZ : 0 < SCGen.Zf H b R := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)
  rw [SCGen.occf_self b hv, SCGen.vacf, ← add_div, add_comm, ← SCGen.Zf_delete b hv,
    div_self hZ.ne']

/-- Minimum occupancy on any `R ⊆ J` at a vertex of activity `≥ pes_actMin`. -/
private def pes_pMin (d : ℕ) (a' : ℝ) : ℝ :=
  pes_actMin d a' * (1 / (1 + lamc d)) ^ (d + 1) / (1 + lamc d)

/-- Maximum occupancy at activities `≤ lamc d`. -/
private def pes_pMax (d : ℕ) : ℝ := lamc d / (1 + lamc d)

private lemma pes_pMin_pos {d : ℕ} (hd : 2 ≤ d) {a' : ℝ} (ha' : 0 < a') :
    0 < pes_pMin d a' := by
  have hlam := lamc_pos hd
  have ha := pes_actMin_pos hd ha'
  unfold pes_pMin
  positivity

private lemma pes_pMax_lt_one {d : ℕ} (hd : 2 ≤ d) : pes_pMax d < 1 := by
  have hlam := lamc_pos hd
  unfold pes_pMax
  rw [div_lt_one (by linarith)]
  linarith

private lemma pes_pMax_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ pes_pMax d := by
  have hlam := lamc_pos hd
  unfold pes_pMax
  positivity

private lemma pes_occf_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v)
    (hb1 : ∀ v, b v ≤ lamc d) {R : Finset V} {v : V} (hv : v ∈ R)
    {bmin : ℝ} (_hbmin0 : 0 ≤ bmin) (hbv : bmin ≤ b v) :
    bmin * (1 / (1 + lamc d)) ^ (d + 1) / (1 + lamc d) ≤ SCGen.occf H b R v ∧
      SCGen.occf H b R v ≤ pes_pMax d := by
  have hlam := lamc_pos hd
  have hvac := SCGen.vacf_bounds (G := H) hb0 hb1 R v
  have hsum := pes_occf_add_vacf H hb0 hv
  have hup : SCGen.occf H b R v ≤ pes_pMax d := by
    unfold pes_pMax
    have : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by field_simp; ring
    linarith [hvac.1]
  refine ⟨?_, hup⟩
  -- Lower bound via `SCGen.op_rec` with the canonical neighbour list.
  set l := ((R.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H (fun T u => ((T.erase u).filter (H.Adj u)).toList) :=
    SCGen.isSlotOrder_canon
  have hl : (R.erase v) \ l.toFinset = delN H R v := SCGen.sdiff_ord_eq_delN hord R v
  have hZ : ∀ S ⊆ R, SCGen.Zf H b S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 S)).ne'
  have hrec := SCGen.op_rec (G := H) b hv l hl hZ
  have hlen : l.length ≤ d + 1 := by
    have hsub : (R.erase v).filter (H.Adj v) ⊆ H.neighborFinset v := fun u hu =>
      (H.mem_neighborFinset v u).2 (mem_filter.1 hu).2
    calc l.length = ((R.erase v).filter (H.Adj v)).card := Finset.length_toList _
      _ ≤ (H.neighborFinset v).card := card_le_card hsub
      _ = H.degree v := H.card_neighborFinset_eq_degree v
      _ ≤ d + 1 := hdeg v
  have hprod_ge : (1 / (1 + lamc d)) ^ (d + 1) ≤
      ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).prod := by
    have hge_len : (1 / (1 + lamc d)) ^ l.length ≤
        ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).prod := by
      have h1 : ∀ x ∈ (SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2),
          1 / (1 + lamc d) ≤ x := by
        intro x hx
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact (SCGen.vacf_bounds (G := H) hb0 hb1 p.1 p.2).1
      have hlen' : ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).length =
          l.length := by simp [SCGen.length_kids]
      have hpow : ∀ (L : List ℝ), (∀ x ∈ L, 1 / (1 + lamc d) ≤ x) →
          (1 / (1 + lamc d)) ^ L.length ≤ L.prod := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons x L ih =>
          intro hL
          simp only [List.length_cons, pow_succ', List.prod_cons]
          exact mul_le_mul (hL x List.mem_cons_self)
            (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))
            (by positivity) (le_trans (by positivity) (hL x List.mem_cons_self))
      rw [← hlen']
      exact hpow _ h1
    have hle1 : (1 / (1 + lamc d)) ^ (d + 1) ≤ (1 / (1 + lamc d)) ^ l.length :=
      pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; linarith) hlen
    exact le_trans hle1 hge_len
  have hvac_pos : 0 < SCGen.vacf H b R v := lt_of_lt_of_le (by positivity) hvac.1
  have hocc_eq : SCGen.occf H b R v =
      (b v * ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).prod) *
        SCGen.vacf H b R v := by
    have h1 : 1 / SCGen.vacf H b R v - 1 =
        b v * ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).prod := by
      linarith
    rw [← h1]
    have h2 : SCGen.occf H b R v = 1 - SCGen.vacf H b R v := by linarith
    rw [h2]
    field_simp
  rw [hocc_eq]
  have hmul : bmin * (1 / (1 + lamc d)) ^ (d + 1) ≤
      b v * ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).prod :=
    mul_le_mul hbv hprod_ge (by positivity) (hb0 v)
  calc bmin * (1 / (1 + lamc d)) ^ (d + 1) / (1 + lamc d)
      = (bmin * (1 / (1 + lamc d)) ^ (d + 1)) * (1 / (1 + lamc d)) := by ring
    _ ≤ (b v * ((SCGen.kids (R.erase v) l).map (fun p => SCGen.vacf H b p.1 p.2)).prod) *
          SCGen.vacf H b R v :=
        mul_le_mul hmul hvac.1 (by positivity)
          (mul_nonneg (hb0 v) (le_trans (by positivity) hprod_ge))

/-- Predecessor removal on `J`: for adjacent `u, v ∈ J`, `p_v / (1 - p_u) = P_{J-u}(v)` (`proof/sparse.md:149`). -/
private lemma pes_occf_erase_adj {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {J : Finset V} {u v : V} (hu : u ∈ J) (hadj : H.Adj u v) :
    SCGen.occf H b J v / (1 - SCGen.occf H b J u) = SCGen.occf H b (J.erase u) v := by
  have hZJ : 0 < SCGen.Zf H b J := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb J)
  have hZu : 0 < SCGen.Zf H b (J.erase u) := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb (J.erase u))
  have h1u : 1 - SCGen.occf H b J u = SCGen.Zf H b (J.erase u) / SCGen.Zf H b J := by
    have := pes_occf_add_vacf H hb hu
    unfold SCGen.vacf at this
    linarith
  have hfilt : (indepSets H J).filter (fun I => v ∈ I) =
      (indepSets H (J.erase u)).filter (fun I => v ∈ I) := by
    ext I
    simp only [mem_filter, SCGen.op_mem_indepSets]
    constructor
    · rintro ⟨⟨hIJ, hI⟩, hvI⟩
      refine ⟨⟨fun w hw => mem_erase.2 ⟨fun hwu => ?_, hIJ hw⟩, hI⟩, hvI⟩
      subst hwu
      exact hI w hw v hvI hadj
    · rintro ⟨⟨hIu, hI⟩, hvI⟩
      exact ⟨⟨hIu.trans (erase_subset u J), hI⟩, hvI⟩
  rw [h1u]
  unfold SCGen.occf
  rw [hfilt]
  field_simp

/-- Elementary inequality `|exp s - 1| ≤ exp |s| - 1` for all `s : ℝ`. -/
private lemma pes_abs_exp_sub_one_le (s : ℝ) :
    |Real.exp s - 1| ≤ Real.exp |s| - 1 := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, abs_of_nonneg (by linarith [Real.one_le_exp hs])]
  · rw [abs_of_nonpos hs, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hs])]
    have h1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.2 hs
    have h2 : 0 ≤ Real.exp (-s) - 1 := by linarith [Real.one_le_exp (neg_nonneg.2 hs)]
    have h3 : -(Real.exp s - 1) = Real.exp s * (Real.exp (-s) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring
    rw [h3]
    nlinarith

/-- Rescaled two-square inequality `|x y - 1| ≤ |x² - 1| + |y² - 1|` for `x, y ≥ 0`. -/
private lemma pes_two_sq_unit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x * y - 1| ≤ |x ^ 2 - 1| + |y ^ 2 - 1| := by
  rcases le_total 1 (x * y) with hxy | hxy
  · rw [abs_of_nonneg (by linarith)]
    have ham : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
    have h1 : (x ^ 2 - 1) ≤ |x ^ 2 - 1| := le_abs_self _
    have h2 : (y ^ 2 - 1) ≤ |y ^ 2 - 1| := le_abs_self _
    linarith [abs_nonneg (x ^ 2 - 1), abs_nonneg (y ^ 2 - 1)]
  · rw [abs_of_nonpos (by linarith)]
    rcases le_total x 1 with hx1 | hx1
    · rcases le_total y 1 with hy1 | hy1
      · have h1 : 1 - x ^ 2 = |x ^ 2 - 1| := by
          rw [abs_of_nonpos (by nlinarith)]; ring
        have h2 : 1 - y ^ 2 = |y ^ 2 - 1| := by
          rw [abs_of_nonpos (by nlinarith)]; ring
        nlinarith [mul_nonneg (sub_nonneg.2 hx1) hx, mul_nonneg (sub_nonneg.2 hy1) hy,
          mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)]
      · have h1 : 1 - x ^ 2 = |x ^ 2 - 1| := by
          rw [abs_of_nonpos (by nlinarith)]; ring
        nlinarith [mul_nonneg hx (sub_nonneg.2 (le_trans hx1 hy1)), abs_nonneg (y ^ 2 - 1)]
    · have hy1 : y ≤ 1 := by nlinarith
      have h2 : 1 - y ^ 2 = |y ^ 2 - 1| := by
        rw [abs_of_nonpos (by nlinarith)]; ring
      nlinarith [mul_nonneg hy (sub_nonneg.2 (le_trans hy1 hx1)), abs_nonneg (x ^ 2 - 1)]

/-- Two-square inequality `|u v - a b| ≤ (b/a)|u² - a²| + (a/b)|v² - b²|` (`proof/sparse.md:190`). -/
private lemma pes_two_sq {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) :
    |u * v - a * b| ≤ (b / a) * |u ^ 2 - a ^ 2| + (a / b) * |v ^ 2 - b ^ 2| := by
  have h1 := pes_two_sq_unit (div_nonneg hu ha.le) (div_nonneg hv hb.le)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos ha hb).le
  have hL : (a * b) * |(u / a) * (v / b) - 1| = |u * v - a * b| := by
    conv_lhs => rw [← abs_of_pos (mul_pos ha hb)]
    rw [← abs_mul]
    congr 1; field_simp
  have hRa : (a * b) * |(u / a) ^ 2 - 1| = (b / a) * |u ^ 2 - a ^ 2| := by
    conv_lhs => rw [← abs_of_pos (mul_pos ha hb)]
    conv_rhs => rw [← abs_of_pos (div_pos hb ha)]
    rw [← abs_mul, ← abs_mul]
    congr 1; field_simp
  have hRb : (a * b) * |(v / b) ^ 2 - 1| = (a / b) * |v ^ 2 - b ^ 2| := by
    conv_lhs => rw [← abs_of_pos (mul_pos ha hb)]
    conv_rhs => rw [← abs_of_pos (div_pos ha hb)]
    rw [← abs_mul, ← abs_mul]
    congr 1; field_simp
  rw [hL, mul_add, hRa, hRb] at h2
  exact h2

/-- Endpoint identity `κ_R(u) V(b⁰(u)) = −1/d` (`proof/sparse.md:196`). -/
private lemma pes_kappa_varB_bRef {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    pes_kappaR d r * varB (bRef d r) = -((d : ℝ)⁻¹) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have h1 : 1 - r ≠ 0 := by linarith
  have h2 : (d : ℝ) - 1 + r ≠ 0 := by linarith
  unfold pes_kappaR varB bRef
  field_simp
  ring

/-- (S10) squared identity (`SCSparseN_s10_id.lean:24`). -/
private lemma pes_s10_sq (m : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ m, 0 < p k ∧ p k < 1) :
    ∀ n ≤ m, varB (p n) * ∏ h ∈ range n, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) =
      varB (p 0) * ∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2 := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    obtain ⟨h0, h1⟩ := hp n (by omega)
    obtain ⟨h0', h1'⟩ := hp (n + 1) hn
    have hne : (1 : ℝ) - p n ≠ 0 := by linarith
    have hne' : (1 : ℝ) - p (n + 1) ≠ 0 := by linarith
    rw [prod_range_succ, prod_range_succ]
    have hstep : varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))) =
        varB (p n) * (p (n + 1) / (1 - p n)) ^ 2 := by
      unfold varB; field_simp
    calc varB (p (n + 1)) * ((∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) *
          (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))))
        = (varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1))))) *
            (∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by ring
      _ = (p (n + 1) / (1 - p n)) ^ 2 *
            (varB (p n) * ∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by
          rw [hstep]; ring
      _ = varB (p 0) * ((∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2) *
            (p (n + 1) / (1 - p n)) ^ 2) := by rw [ih]; ring

/-- (S10) product identity (`proof/sparse.md:150`). -/
private lemma pes_s10_id (m : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ m, 0 < p k ∧ p k < 1) :
    varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) =
      Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1)) := by
  have hpos : ∀ k ≤ m, 0 < p k ∧ 0 < 1 - p k := fun k hk => ⟨(hp k hk).1, by linarith [(hp k hk).2]⟩
  have hV : ∀ k ≤ m, 0 < varB (p k) := fun k hk => mul_pos (hpos k hk).1 (hpos k hk).2
  have hL : 0 ≤ varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) :=
    mul_nonneg (hV 0 (Nat.zero_le _)).le (prod_nonneg fun h hh =>
      div_nonneg (hpos (h + 1) (by have := mem_range.1 hh; omega)).1.le
        (hpos h (by have := mem_range.1 hh; omega)).2.le)
  have hR : 0 ≤ Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hq : ∀ h ∈ range m, 0 ≤ p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1))) := fun h hh => by
    have hh' := mem_range.1 hh
    exact div_nonneg (mul_nonneg (hpos h (by omega)).1.le (hpos (h + 1) (by omega)).1.le)
      (mul_nonneg (hpos h (by omega)).2.le (hpos (h + 1) (by omega)).2.le)
  have hsqR : (Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1))) ^ 2 =
      varB (p 0) * (varB (p m) *
        ∏ h ∈ range m, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1))))) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hV 0 (Nat.zero_le _)).le (hV m le_rfl).le), ← prod_pow]
    rw [show ∏ h ∈ range m, kFac (p h) (p (h + 1)) ^ 2 =
        ∏ h ∈ range m, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) from
      prod_congr rfl fun h hh => by rw [kFac, Real.sq_sqrt (hq h hh)]]
    ring
  have hsqL : (varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h))) ^ 2 =
      varB (p 0) * (varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) ^ 2) := by
    rw [mul_pow, prod_pow]; ring
  exact (sq_eq_sq₀ hL hR).1 (by rw [hsqL, hsqR, pes_s10_sq m p hp m le_rfl])

/-- `|√A - √B| ≤ |A - B| / (2 √m)` for `A, B ≥ m > 0`. -/
private lemma pes_abs_sqrt_sub_le {A B m : ℝ} (hm : 0 < m) (hA : m ≤ A) (hB : m ≤ B) :
    |Real.sqrt A - Real.sqrt B| ≤ |A - B| / (2 * Real.sqrt m) := by
  have hsA : Real.sqrt m ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
  have hsB : Real.sqrt m ≤ Real.sqrt B := Real.sqrt_le_sqrt hB
  have hsum_pos : 0 < Real.sqrt A + Real.sqrt B := by linarith [Real.sqrt_pos.2 hm]
  have hden : 2 * Real.sqrt m ≤ Real.sqrt A + Real.sqrt B := by linarith
  have hid : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = A - B := by
    have : Real.sqrt A ^ 2 - Real.sqrt B ^ 2 = A - B := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    linarith
  have habs : |Real.sqrt A - Real.sqrt B| = |A - B| / (Real.sqrt A + Real.sqrt B) := by
    rw [eq_div_iff hsum_pos.ne', ← abs_of_pos hsum_pos, ← abs_mul, hid]
  rw [habs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

/-- Lipschitz bound for `Φ(p₁, p₂, q₁, q₂) = √(V(p₁)V(p₂)) k(q₁, q₂)` on `[plo, phi] ⊂ (0,1)`. -/
private lemma pes_Phi_lip {plo phi : ℝ} (hlo : 0 < plo) (hlohi : plo ≤ phi) (hhi : phi < 1) :
    ∃ LΦ : ℝ, 0 ≤ LΦ ∧
      ∀ p₁ p₂ q₁ q₂ p₁' p₂' q₁' q₂' : ℝ,
        plo ≤ p₁ → p₁ ≤ phi → plo ≤ p₂ → p₂ ≤ phi →
        plo ≤ q₁ → q₁ ≤ phi → plo ≤ q₂ → q₂ ≤ phi →
        plo ≤ p₁' → p₁' ≤ phi → plo ≤ p₂' → p₂' ≤ phi →
        plo ≤ q₁' → q₁' ≤ phi → plo ≤ q₂' → q₂' ≤ phi →
        |Real.sqrt (varB p₁ * varB p₂) * kFac q₁ q₂ -
          Real.sqrt (varB p₁' * varB p₂') * kFac q₁' q₂'| ≤
          LΦ * (|p₁ - p₁'| + |p₂ - p₂'| + |q₁ - q₁'| + |q₂ - q₂'|) := by
  set vm := plo * (1 - phi)
  have hvm : 0 < vm := mul_pos hlo (by linarith)
  set rm := plo / (1 - plo)
  have hrm : 0 < rm := div_pos hlo (by linarith)
  set rM := phi / (1 - phi)
  have hrM : 0 ≤ rM := div_nonneg (by linarith) (by linarith)
  set Lv := 1 / (2 * Real.sqrt vm)
  set Lr := 1 / ((1 - phi) ^ 2 * (2 * Real.sqrt rm))
  set Mr := Real.sqrt rM
  set Mv := (1 : ℝ)
  have hLv : 0 ≤ Lv := by positivity
  have hLr : 0 ≤ Lr := by positivity
  have hMr : 0 ≤ Mr := Real.sqrt_nonneg _
  refine ⟨max (Lv * Mr ^ 2) (Lr * Mr), by positivity, ?_⟩
  intro p₁ p₂ q₁ q₂ p₁' p₂' q₁' q₂'
    hp1l hp1h hp2l hp2h hq1l hq1h hq2l hq2h
    hp1l' hp1h' hp2l' hp2h' hq1l' hq1h' hq2l' hq2h'
  have hvb : ∀ x, plo ≤ x → x ≤ phi → vm ≤ varB x ∧ varB x ≤ 1 := fun x hxl hxh => by
    unfold varB
    refine ⟨mul_le_mul hxl (by linarith) (by linarith) (by linarith), by nlinarith⟩
  have hsv : ∀ x, plo ≤ x → x ≤ phi → 0 ≤ Real.sqrt (varB x) ∧ Real.sqrt (varB x) ≤ 1 :=
    fun x hxl hxh => ⟨Real.sqrt_nonneg _, by
      calc Real.sqrt (varB x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hvb x hxl hxh).2
        _ = 1 := Real.sqrt_one⟩
  have hsv_lip : ∀ x y, plo ≤ x → x ≤ phi → plo ≤ y → y ≤ phi →
      |Real.sqrt (varB x) - Real.sqrt (varB y)| ≤ Lv * |x - y| := by
    intro x y hxl hxh hyl hyh
    have h1 := pes_abs_sqrt_sub_le hvm (hvb x hxl hxh).1 (hvb y hyl hyh).1
    have h2 : |varB x - varB y| ≤ |x - y| := by
      have hid : varB x - varB y = (x - y) * (1 - x - y) := by unfold varB; ring
      rw [hid, abs_mul]
      have h3 : |1 - x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (x - y)]
    calc |Real.sqrt (varB x) - Real.sqrt (varB y)|
        ≤ |varB x - varB y| / (2 * Real.sqrt vm) := h1
      _ ≤ |x - y| / (2 * Real.sqrt vm) := div_le_div_of_nonneg_right h2 (by positivity)
      _ = Lv * |x - y| := by unfold Lv; ring
  have hrb : ∀ x, plo ≤ x → x ≤ phi → rm ≤ x / (1 - x) ∧ x / (1 - x) ≤ rM := fun x hxl hxh => by
    refine ⟨div_le_div₀ (by linarith) hxl (by linarith) (by linarith),
      div_le_div₀ (by linarith) hxh (by linarith) (by linarith)⟩
  have hsr : ∀ x, plo ≤ x → x ≤ phi → 0 ≤ Real.sqrt (x / (1 - x)) ∧ Real.sqrt (x / (1 - x)) ≤ Mr :=
    fun x hxl hxh => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hrb x hxl hxh).2⟩
  have hsr_lip : ∀ x y, plo ≤ x → x ≤ phi → plo ≤ y → y ≤ phi →
      |Real.sqrt (x / (1 - x)) - Real.sqrt (y / (1 - y))| ≤ Lr * |x - y| := by
    intro x y hxl hxh hyl hyh
    have h1 := pes_abs_sqrt_sub_le hrm (hrb x hxl hxh).1 (hrb y hyl hyh).1
    have h2 : |x / (1 - x) - y / (1 - y)| ≤ |x - y| / (1 - phi) ^ 2 := by
      have hx1 : 0 < 1 - x := by linarith
      have hy1 : 0 < 1 - y := by linarith
      have hid : x / (1 - x) - y / (1 - y) = (x - y) / ((1 - x) * (1 - y)) := by
        field_simp; ring
      rw [hid, abs_div, abs_of_pos (mul_pos hx1 hy1)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (by nlinarith)
    calc |Real.sqrt (x / (1 - x)) - Real.sqrt (y / (1 - y))|
        ≤ |x / (1 - x) - y / (1 - y)| / (2 * Real.sqrt rm) := h1
      _ ≤ (|x - y| / (1 - phi) ^ 2) / (2 * Real.sqrt rm) :=
          div_le_div_of_nonneg_right h2 (by positivity)
      _ = Lr * |x - y| := by
          unfold Lr
          have h1p : (1 - phi) ^ 2 ≠ 0 := by positivity
          have hrm2 : 2 * Real.sqrt rm ≠ 0 := by positivity
          field_simp
  have hfac : ∀ a₁ a₂ b₁ b₂, plo ≤ a₁ → a₁ ≤ phi → plo ≤ a₂ → a₂ ≤ phi →
      plo ≤ b₁ → b₁ ≤ phi → plo ≤ b₂ → b₂ ≤ phi →
      Real.sqrt (varB a₁ * varB a₂) * kFac b₁ b₂ =
        Real.sqrt (varB a₁) * Real.sqrt (varB a₂) *
          Real.sqrt (b₁ / (1 - b₁)) * Real.sqrt (b₂ / (1 - b₂)) := by
    intro a₁ a₂ b₁ b₂ ha1l ha1h ha2l ha2h hb1l hb1h hb2l hb2h
    rw [Real.sqrt_mul (le_trans hvm.le (hvb a₁ ha1l ha1h).1)]
    unfold kFac
    have hqeq : b₁ * b₂ / ((1 - b₁) * (1 - b₂)) = (b₁ / (1 - b₁)) * (b₂ / (1 - b₂)) :=
      (div_mul_div_comm b₁ (1 - b₁) b₂ (1 - b₂)).symm
    rw [hqeq, Real.sqrt_mul (le_trans hrm.le (hrb b₁ hb1l hb1h).1)]
    ring
  rw [hfac p₁ p₂ q₁ q₂ hp1l hp1h hp2l hp2h hq1l hq1h hq2l hq2h,
    hfac p₁' p₂' q₁' q₂' hp1l' hp1h' hp2l' hp2h' hq1l' hq1h' hq2l' hq2h']
  -- 4-factor telescoping
  set A₁ := Real.sqrt (varB p₁); set A₂ := Real.sqrt (varB p₂)
  set B₁ := Real.sqrt (q₁ / (1 - q₁)); set B₂ := Real.sqrt (q₂ / (1 - q₂))
  set A₁' := Real.sqrt (varB p₁'); set A₂' := Real.sqrt (varB p₂')
  set B₁' := Real.sqrt (q₁' / (1 - q₁')); set B₂' := Real.sqrt (q₂' / (1 - q₂'))
  have htele : A₁ * A₂ * B₁ * B₂ - A₁' * A₂' * B₁' * B₂' =
      (A₁ - A₁') * (A₂ * B₁ * B₂) + (A₂ - A₂') * (A₁' * B₁ * B₂) +
      (B₁ - B₁') * (A₁' * A₂' * B₂) + (B₂ - B₂') * (A₁' * A₂' * B₁') := by ring
  rw [htele]
  have hA1 := hsv p₁ hp1l hp1h; have hA2 := hsv p₂ hp2l hp2h
  have hB1 := hsr q₁ hq1l hq1h; have hB2 := hsr q₂ hq2l hq2h
  have hA1' := hsv p₁' hp1l' hp1h'; have hA2' := hsv p₂' hp2l' hp2h'
  have hB1' := hsr q₁' hq1l' hq1h'; have hB2' := hsr q₂' hq2l' hq2h'
  have ht1 : |(A₁ - A₁') * (A₂ * B₁ * B₂)| ≤ (Lv * Mr ^ 2) * |p₁ - p₁'| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A₂ * B₁ * B₂)]
    have hbd : A₂ * B₁ * B₂ ≤ Mr ^ 2 := by
      have : A₂ * B₁ ≤ 1 * Mr := mul_le_mul hA2.2 hB1.2 hB1.1 zero_le_one
      have : A₂ * B₁ * B₂ ≤ Mr * Mr := mul_le_mul (by linarith) hB2.2 hB2.1 hMr
      linarith [sq Mr]
    calc |A₁ - A₁'| * (A₂ * B₁ * B₂)
        ≤ (Lv * |p₁ - p₁'|) * Mr ^ 2 :=
          mul_le_mul (hsv_lip p₁ p₁' hp1l hp1h hp1l' hp1h') hbd (by positivity) (by positivity)
      _ = (Lv * Mr ^ 2) * |p₁ - p₁'| := by ring
  have ht2 : |(A₂ - A₂') * (A₁' * B₁ * B₂)| ≤ (Lv * Mr ^ 2) * |p₂ - p₂'| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A₁' * B₁ * B₂)]
    have hbd : A₁' * B₁ * B₂ ≤ Mr ^ 2 := by
      have : A₁' * B₁ ≤ 1 * Mr := mul_le_mul hA1'.2 hB1.2 hB1.1 zero_le_one
      have : A₁' * B₁ * B₂ ≤ Mr * Mr := mul_le_mul (by linarith) hB2.2 hB2.1 hMr
      linarith [sq Mr]
    calc |A₂ - A₂'| * (A₁' * B₁ * B₂)
        ≤ (Lv * |p₂ - p₂'|) * Mr ^ 2 :=
          mul_le_mul (hsv_lip p₂ p₂' hp2l hp2h hp2l' hp2h') hbd (by positivity) (by positivity)
      _ = (Lv * Mr ^ 2) * |p₂ - p₂'| := by ring
  have ht3 : |(B₁ - B₁') * (A₁' * A₂' * B₂)| ≤ (Lr * Mr) * |q₁ - q₁'| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A₁' * A₂' * B₂)]
    have hbd : A₁' * A₂' * B₂ ≤ Mr := by
      have : A₁' * A₂' ≤ 1 * 1 := mul_le_mul hA1'.2 hA2'.2 hA2'.1 zero_le_one
      have : A₁' * A₂' * B₂ ≤ 1 * Mr := mul_le_mul (by linarith) hB2.2 hB2.1 zero_le_one
      linarith
    calc |B₁ - B₁'| * (A₁' * A₂' * B₂)
        ≤ (Lr * |q₁ - q₁'|) * Mr :=
          mul_le_mul (hsr_lip q₁ q₁' hq1l hq1h hq1l' hq1h') hbd (by positivity) (by positivity)
      _ = (Lr * Mr) * |q₁ - q₁'| := by ring
  have ht4 : |(B₂ - B₂') * (A₁' * A₂' * B₁')| ≤ (Lr * Mr) * |q₂ - q₂'| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A₁' * A₂' * B₁')]
    have hbd : A₁' * A₂' * B₁' ≤ Mr := by
      have : A₁' * A₂' ≤ 1 * 1 := mul_le_mul hA1'.2 hA2'.2 hA2'.1 zero_le_one
      have : A₁' * A₂' * B₁' ≤ 1 * Mr := mul_le_mul (by linarith) hB1'.2 hB1'.1 zero_le_one
      linarith
    calc |B₂ - B₂'| * (A₁' * A₂' * B₁')
        ≤ (Lr * |q₂ - q₂'|) * Mr :=
          mul_le_mul (hsr_lip q₂ q₂' hq2l hq2h hq2l' hq2h') hbd (by positivity) (by positivity)
      _ = (Lr * Mr) * |q₂ - q₂'| := by ring
  set LΦ := max (Lv * Mr ^ 2) (Lr * Mr)
  have h1 : Lv * Mr ^ 2 ≤ LΦ := le_max_left _ _
  have h2 : Lr * Mr ≤ LΦ := le_max_right _ _
  calc |(A₁ - A₁') * (A₂ * B₁ * B₂) + (A₂ - A₂') * (A₁' * B₁ * B₂) +
          (B₁ - B₁') * (A₁' * A₂' * B₂) + (B₂ - B₂') * (A₁' * A₂' * B₁')|
      ≤ |(A₁ - A₁') * (A₂ * B₁ * B₂)| + |(A₂ - A₂') * (A₁' * B₁ * B₂)| +
        |(B₁ - B₁') * (A₁' * A₂' * B₂)| + |(B₂ - B₂') * (A₁' * A₂' * B₁')| := by
        linarith [abs_add_le ((A₁ - A₁') * (A₂ * B₁ * B₂) + (A₂ - A₂') * (A₁' * B₁ * B₂) +
            (B₁ - B₁') * (A₁' * A₂' * B₂)) ((B₂ - B₂') * (A₁' * A₂' * B₁')),
          abs_add_le ((A₁ - A₁') * (A₂ * B₁ * B₂) + (A₂ - A₂') * (A₁' * B₁ * B₂))
            ((B₁ - B₁') * (A₁' * A₂' * B₂)),
          abs_add_le ((A₁ - A₁') * (A₂ * B₁ * B₂)) ((A₂ - A₂') * (A₁' * B₁ * B₂))]
    _ ≤ LΦ * |p₁ - p₁'| + LΦ * |p₂ - p₂'| + LΦ * |q₁ - q₁'| + LΦ * |q₂ - q₂'| := by
        nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (p₁ - p₁')),
          mul_le_mul_of_nonneg_right h1 (abs_nonneg (p₂ - p₂')),
          mul_le_mul_of_nonneg_right h2 (abs_nonneg (q₁ - q₁')),
          mul_le_mul_of_nonneg_right h2 (abs_nonneg (q₂ - q₂'))]
    _ = LΦ * (|p₁ - p₁'| + |p₂ - p₂'| + |q₁ - q₁'| + |q₂ - q₂'|) := by ring

private lemma pes_s9Term_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (u p : V → ℝ) (Wset : Finset V) {A : ℝ} (hA : 0 ≤ A) (δ : ℝ) (xy : V × V) :
    0 ≤ s9Term H X d par u p Wset A δ xy := by
  unfold s9Term
  have h1 : 0 ≤ A * alphaArm H X par δ Wset xy.1 xy.2 :=
    mul_nonneg hA (alphaArm_nonneg H X par δ Wset xy.1 xy.2)
  have h2 : 0 ≤ Real.exp (A * alphaArm H X par δ Wset xy.1 xy.2) - 1 := by
    linarith [Real.add_one_le_exp (A * alphaArm H X par δ Wset xy.1 xy.2)]
  have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by positivity
  have h4 : 0 ≤ |p xy.1 - pZero d| + |p (treeRoot H X par xy.1) - bRef d (u (treeRoot H X par xy.1))| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h5 : 0 ≤ gArm H X par p xy.1 ^ 2 * (Real.exp (A * alphaArm H X par δ Wset xy.1 xy.2) - 1) :=
    mul_nonneg (sq_nonneg _) h2
  linarith [abs_nonneg (gArm H X par p xy.1 ^ 2 -
    cRef d (u (treeRoot H X par xy.1)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)),
    mul_nonneg h3 h4]

private lemma pes_s9Lhs_le_peBudget {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (u : V → ℝ) (Y' Y D : Finset V) {A : ℝ} (hA : 0 ≤ A) (δ κ : ℝ) (ω : Finset V) :
    0 ≤ s9Lhs H X d par u Y' Y D A δ ω ∧
      s9Lhs H X d par u Y' Y D A δ ω ≤ peBudget H X d par u Y' Y D A δ κ ω := by
  have hs9 : 0 ≤ s9Lhs H X d par u Y' Y D A δ ω := by
    unfold s9Lhs
    exact add_nonneg (sum_nonneg fun xy _ => pes_s9Term_nonneg H X d par u _ _ hA δ xy)
      (sum_nonneg fun xy _ => by positivity)
  have hcw : ∀ t : ℕ, 0 ≤ crowdW H X d par t := fun t => by
    unfold crowdW
    exact sum_nonneg fun e _ => by split_ifs <;> positivity
  have hsum : 0 ≤ ∑ t ∈ Icc 1 (Fintype.card V), Real.exp (-(κ * t)) * crowdW H X d par t :=
    sum_nonneg fun t _ => mul_nonneg (Real.exp_pos _).le (hcw t)
  exact ⟨hs9, by unfold peBudget; linarith⟩

end part1

/-! ## Part 2: Ordered paths, augmented forest acyclicity, and single-crossing paths -/

section part2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every element `(R', w)` of `kids R l` deletes only elements of `l` strictly before `w`. -/
private lemma pes_kids_spec : ∀ (l : List V) (R : Finset V) (p : Finset V × V),
    l.Nodup → (∀ x ∈ l, x ∈ R) → p ∈ SCGen.kids R l →
      p.2 ∈ p.1 ∧ p.1 ⊆ R ∧ p.2 ∈ l ∧
        ∀ z ∈ R \ p.1, z ∈ l ∧ z ≠ p.2 ∧ z ∉ p.1
  | [], _, _, _, _, hp => by simp [SCGen.kids] at hp
  | u :: l, R, p, hnd, hR, hp => by
    simp only [SCGen.kids, List.mem_cons] at hp
    obtain ⟨hu_nl, hnd'⟩ := List.nodup_cons.1 hnd
    rcases hp with rfl | hp
    · refine ⟨hR u List.mem_cons_self, subset_rfl, List.mem_cons_self, ?_⟩
      intro z hz; simp at hz
    · have hR' : ∀ x ∈ l, x ∈ R.erase u := fun x hx =>
        mem_erase.2 ⟨fun h => hu_nl (h ▸ hx), hR x (List.mem_cons_of_mem u hx)⟩
      obtain ⟨h1, h2, h3, h4⟩ := pes_kids_spec l (R.erase u) p hnd' hR' hp
      refine ⟨h1, h2.trans (erase_subset u R), List.mem_cons_of_mem u h3, ?_⟩
      intro z hz
      obtain ⟨hzR, hzp⟩ := mem_sdiff.1 hz
      by_cases hzu : z = u
      · subst hzu
        exact ⟨List.mem_cons_self, fun h => hu_nl (h ▸ h3), hzp⟩
      · obtain ⟨hl, hne, hnp⟩ := h4 z (mem_sdiff.2 ⟨mem_erase.2 ⟨hzu, hzR⟩, hzp⟩)
        exact ⟨List.mem_cons_of_mem u hl, hne, hnp⟩

/-- `kids` preserves `map Prod.snd = l`. -/
private lemma pes_kids_map_snd : ∀ (l : List V) (R : Finset V),
    (SCGen.kids R l).map Prod.snd = l
  | [], _ => rfl
  | u :: l, R => by simp [SCGen.kids, pes_kids_map_snd l (R.erase u)]

/-- Uniqueness of vertex lists in `opathsN` (`SCGenOrdPath.lean:94`). -/
private lemma pes_opathsN_nodup_verts {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V),
      ((SCGen.opathsN ord n T i j).map (fun Γ => Γ.map Prod.snd)).Nodup
  | 0, _, _, _ => by simp [SCGen.opathsN]
  | n + 1, T, i, j => by
    unfold SCGen.opathsN
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij]
      -- Each child `p` produces paths starting with `p.2`, and `p.2` are distinct across children.
      have hnd_kids : ((SCGen.kids (T.erase i) (ord T i)).map Prod.snd).Nodup := by
        rw [pes_kids_map_snd]; exact (hord T i).1
      have hnd_flat : ∀ L : List (Finset V × V), (L.map Prod.snd).Nodup →
          (((L.flatMap (fun p => (SCGen.opathsN ord n p.1 p.2 j).map (fun γ => p :: γ))).map
            (fun Γ => Γ.map Prod.snd))).Nodup := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons p L ih =>
          intro hL
          simp only [List.map_cons, List.nodup_cons] at hL
          simp only [List.flatMap_cons, List.map_append, List.nodup_append]
          refine ⟨?_, ih hL.2, ?_⟩
          · rw [List.map_map]
            have hcomp : ((fun Γ : List (Finset V × V) => Γ.map Prod.snd) ∘ (fun γ => p :: γ)) =
                (fun v => p.2 :: v) ∘ (fun γ : List (Finset V × V) => γ.map Prod.snd) := by
              funext γ; simp
            rw [hcomp, ← List.map_map]
            exact (pes_opathsN_nodup_verts hord n p.1 p.2 j).map (List.cons_injective)
          · intro a ha b hb hab
            subst hab
            obtain ⟨Γ₁, hΓ₁, h1⟩ := List.mem_map.1 ha
            obtain ⟨Γ₂, hΓ₂, h2⟩ := List.mem_map.1 hb
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hΓ₁
            obtain ⟨q, hqL, hqmem⟩ := List.mem_flatMap.1 hΓ₂
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hqmem
            simp only [List.map_cons] at h1 h2
            have heq : p.2 = q.2 := (List.cons.inj (h1.trans h2.symm)).1
            exact hL.1 (heq ▸ List.mem_map_of_mem hqL)
      exact hnd_flat _ hnd_kids

private lemma pes_opaths_nodup {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) (T : Finset V) (i j : V) :
    (SCGen.opaths ord T i j).Nodup :=
  List.Nodup.of_map _ (pes_opathsN_nodup_verts hord (T.card + 1) T i j)

private lemma pes_opaths_eq_of_verts {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {T : Finset V} {i j : V}
    {Γ₁ Γ₂ : List (Finset V × V)} (h₁ : Γ₁ ∈ SCGen.opaths ord T i j)
    (h₂ : Γ₂ ∈ SCGen.opaths ord T i j) (hv : Γ₁.map Prod.snd = Γ₂.map Prod.snd) : Γ₁ = Γ₂ := by
  have hnd := pes_opathsN_nodup_verts hord (T.card + 1) T i j
  obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem h₂
  have hinj := List.nodup_iff_injective_getElem.1 hnd
  have heq : ((SCGen.opaths ord T i j).map (fun Γ => Γ.map Prod.snd))[k₁]'(by simp; exact hk₁) =
      ((SCGen.opaths ord T i j).map (fun Γ => Γ.map Prod.snd))[k₂]'(by simp; exact hk₂) := by
    simpa using hv
  have hk : k₁ = k₂ := congrArg Fin.val
    (hinj (a₁ := ⟨k₁, by simp; exact hk₁⟩) (a₂ := ⟨k₂, by simp; exact hk₂⟩) heq)
  subst hk; rfl

/-- Full structural invariants of `Γ ∈ opathsN ord n T i j`:
`opVerts i Γ` is a `Nodup` `H`-chain from `i` to `j` inside `T`, each node is alive in a shrinking set,
and every deleted vertex `z ∈ T \ T_h` is either a preceding path vertex or an earlier sibling
(adjacent to some preceding path vertex and not on `Γ`). -/
private lemma pes_opathsN_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (i j : V), i ∈ T →
      ∀ Γ ∈ SCGen.opathsN ord n T i j,
        (opVerts i Γ).Nodup ∧
        (opVerts i Γ).IsChain H.Adj ∧
        (opVerts i Γ).getLast? = some j ∧
        (∀ v ∈ opVerts i Γ, v ∈ T) ∧
        (∀ p ∈ Γ, p.2 ∈ p.1 ∧ p.1 ⊆ T.erase i) ∧
        (∀ (h : ℕ) (hh : h < Γ.length),
          let prev := if _h0 : h = 0 then (T, i) else Γ[h - 1]'(by omega)
          let cur := Γ[h]'hh
          cur ∈ SCGen.kids (prev.1.erase prev.2) (ord prev.1 prev.2) ∧
          cur.1 ⊆ prev.1.erase prev.2 ∧
          (∀ z ∈ T \ cur.1,
            (∃ a, ∃ ha : a ≤ h, z = (opVerts i Γ)[a]'(by simp [opVerts]; omega)) ∨
            (∃ a, ∃ ha : a ≤ h, H.Adj ((opVerts i Γ)[a]'(by simp [opVerts]; omega)) z ∧
              z ∉ opVerts i Γ)))
  | 0, _, _, _, _, _, hΓ => by simp [SCGen.opathsN] at hΓ
  | n + 1, T, i, j, hi, Γ, hΓ => by
    unfold SCGen.opathsN at hΓ
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, List.mem_singleton] at hΓ
      subst hΓ
      refine ⟨List.nodup_singleton _, List.isChain_singleton _, rfl, ?_, ?_, ?_⟩
      · intro v hv; simp [opVerts] at hv; exact hv ▸ hi
      · intro p hp; simp at hp
      · intro h hh; simp at hh
    · rw [if_neg hij] at hΓ
      obtain ⟨p, hp_kids, hΓ'⟩ := List.mem_flatMap.1 hΓ
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hΓ'
      have hord_sub : ∀ x ∈ ord T i, x ∈ T.erase i := fun x hx => by
        have := ((hord T i).2 x).1 hx
        exact mem_erase.2 ⟨this.2.1, this.1⟩
      obtain ⟨hp21, hp1T, hp2_ord, hp_del⟩ := pes_kids_spec (ord T i) (T.erase i) p
        (hord T i).1 hord_sub hp_kids
      have hadj_ip : H.Adj i p.2 := (((hord T i).2 p.2).1 hp2_ord).2.2
      obtain ⟨hnd, hch, hlast, hmem, hnodes, hsteps⟩ :=
        pes_opathsN_spec hord n p.1 p.2 j hp21 γ hγ
      have hi_not_p1 : i ∉ p.1 := fun h => (mem_erase.1 (hp1T h)).1 rfl
      have hverts_eq : opVerts i (p :: γ) = i :: opVerts p.2 γ := rfl
      have hnd' : (opVerts i (p :: γ)).Nodup := by
        rw [hverts_eq, List.nodup_cons]
        exact ⟨fun h => hi_not_p1 (hmem i h), hnd⟩
      have hch' : (opVerts i (p :: γ)).IsChain H.Adj := by
        rw [hverts_eq]
        exact List.isChain_cons_cons.2 ⟨hadj_ip, hch⟩
      have hlast' : (opVerts i (p :: γ)).getLast? = some j := by
        rw [hverts_eq]
        simpa [opVerts] using hlast
      have hmem' : ∀ v ∈ opVerts i (p :: γ), v ∈ T := by
        intro v hv
        rw [hverts_eq, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hi
        · exact (mem_erase.1 (hp1T (hmem v hv))).2
      have hnodes' : ∀ q ∈ p :: γ, q.2 ∈ q.1 ∧ q.1 ⊆ T.erase i := by
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hp21, hp1T⟩
        · obtain ⟨hq1, hq2⟩ := hnodes q hq
          exact ⟨hq1, hq2.trans ((erase_subset _ _).trans hp1T)⟩
      refine ⟨hnd', hch', hlast', hmem', hnodes', ?_⟩
      intro h hh
      cases h with
      | zero =>
        refine ⟨hp_kids, hp1T, ?_⟩
        intro z hz
        obtain ⟨hzT, hzp1⟩ := mem_sdiff.1 hz
        by_cases hzi : z = i
        · left; exact ⟨0, le_rfl, by simp [opVerts, hzi]⟩
        · right
          obtain ⟨hz_ord, -, hzn_p1⟩ := hp_del z (mem_sdiff.2 ⟨mem_erase.2 ⟨hzi, hzT⟩, hzp1⟩)
          refine ⟨0, le_rfl, (((hord T i).2 z).1 hz_ord).2.2, ?_⟩
          intro hzv
          rw [hverts_eq, List.mem_cons] at hzv
          rcases hzv with rfl | hzv
          · exact hzi rfl
          · exact hzn_p1 (hmem z hzv)
      | succ h =>
        have hh' : h < γ.length := by simp at hh; omega
        obtain ⟨hkids, hsub, hdel⟩ := hsteps h hh'
        have hprev_eq : (if h0 : h + 1 = 0 then (T, i) else (p :: γ)[h + 1 - 1]'(by omega)) =
            (if h0 : h = 0 then (p.1, p.2) else γ[h - 1]'(by omega)) := by
          cases h <;> rfl
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, List.getElem_cons_succ]
        refine ⟨by cases h <;> exact hkids, by cases h <;> exact hsub, ?_⟩
        intro z hz
        obtain ⟨hzT, hzn⟩ := mem_sdiff.1 hz
        by_cases hzp1 : z ∈ p.1
        · rcases hdel z (mem_sdiff.2 ⟨hzp1, hzn⟩) with ⟨a, ha, rfl⟩ | ⟨a, ha, hadj, hznv⟩
          · left
            exact ⟨a + 1, by omega, by simp [opVerts]⟩
          · right
            refine ⟨a + 1, by omega, by simpa [opVerts] using hadj, ?_⟩
            intro hzv
            rw [hverts_eq, List.mem_cons] at hzv
            rcases hzv with rfl | hzv
            · exact hi_not_p1 hzp1
            · exact hznv hzv
        · by_cases hzi : z = i
          · left; exact ⟨0, Nat.zero_le _, by simp [opVerts, hzi]⟩
          · right
            obtain ⟨hz_ord, -, hzn_p1⟩ := hp_del z (mem_sdiff.2 ⟨mem_erase.2 ⟨hzi, hzT⟩, hzp1⟩)
            refine ⟨0, Nat.zero_le _, (((hord T i).2 z).1 hz_ord).2.2, ?_⟩
            intro hzv
            rw [hverts_eq, List.mem_cons] at hzv
            rcases hzv with rfl | hzv
            · exact hzi rfl
            · exact hzn_p1 (hmem z hzv)

/-! ### Augmented forest `F⁺ = par ∪ {s(x, y)}` and acyclicity -/

/-- The augmented forest graph `par ∪ {s(x, y)}`. -/
private def pes_FPlus (par : V → Option V) (x y : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (IsForestEdge par s(a, b) ∨ s(a, b) = s(x, y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma pes_forest_edge_iff {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (_hpar : IsBFSForest H X par) {a b : V} :
    IsForestEdge par s(a, b) ↔ par a = some b ∨ par b = some a := by
  constructor
  · rintro ⟨u, v, huv, hpu⟩
    rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hpu
    · exact Or.inr hpu
  · rintro (h | h)
    · exact ⟨a, b, rfl, h⟩
    · exact ⟨b, a, Sym2.eq_swap, h⟩

private lemma pes_par_spec {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {a b : V} (hp : par a = some b) :
    Rooted H X a ∧ a ∉ X ∧ H.Adj a b ∧ depth H X b + 1 = depth H X a ∧
      treeRoot H X par a = treeRoot H X par b := by
  have ha : Rooted H X a ∧ a ∉ X := by
    by_contra hc
    have hor : a ∈ X ∨ ¬ Rooted H X a := by tauto
    rw [(hpar a).2 hor] at hp
    exact absurd hp (by simp)
  obtain ⟨y, hy, hadj, hdep⟩ := (hpar a).1 ha
  rw [hp] at hy
  have hyb : y = b := Option.some.inj hy.symm
  subst hyb
  exact ⟨ha.1, ha.2, hadj, hdep, SCForest.N.fd_treeRoot_step hp hdep⟩

private lemma pes_forest_treeRoot_eq {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {a b : V} (hf : IsForestEdge par s(a, b)) :
    treeRoot H X par a = treeRoot H X par b := by
  rcases (pes_forest_edge_iff hpar).1 hf with h | h
  · exact (pes_par_spec hpar h).2.2.2.2
  · exact (pes_par_spec hpar h).2.2.2.2.symm

private lemma pes_chain_forest_treeRoot {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) :
    ∀ (L : List V), L.IsChain (fun a b => IsForestEdge par s(a, b)) →
      ∀ (a b : V), L.head? = some a → L.getLast? = some b →
        treeRoot H X par a = treeRoot H X par b
  | [], _, _, _, h1, _ => by simp at h1
  | [u], _, a, b, h1, h2 => by
    simp at h1 h2; subst h1; subst h2; rfl
  | u :: v :: L, hch, a, b, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hch' := List.isChain_cons_cons.1 hch
    have hlast : (v :: L).getLast? = some b := by simpa using h2
    exact (pes_forest_treeRoot_eq hpar hch'.1).trans
      (pes_chain_forest_treeRoot hpar (v :: L) hch'.2 v b rfl hlast)

/-- In a pure forest (`IsForestEdge par`), there is no closed `Nodup` cycle of length `≥ 3`. -/
private lemma pes_forest_no_cycle {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) (L : List V) (h3 : 3 ≤ L.length) (hnd : L.Nodup)
    (hch : L.IsChain (fun a b => IsForestEdge par s(a, b)))
    (hclose : IsForestEdge par s(L[L.length - 1]'(by omega), L[0]'(by omega))) : False := by
  -- Pick `k < L.length` maximizing `depth H X (L[k])`.
  have hne : (range L.length).Nonempty := ⟨0, mem_range.2 (by omega)⟩
  obtain ⟨k, hk_mem, hk_max⟩ := exists_max_image (range L.length)
    (fun i => if hi : i < L.length then depth H X (L[i]'hi) else 0) hne
  have hk : k < L.length := mem_range.1 hk_mem
  have hdep_max : ∀ i (hi : i < L.length), depth H X (L[i]'hi) ≤ depth H X (L[k]'hk) := by
    intro i hi
    have := hk_max i (mem_range.2 hi)
    simp only [dif_pos hi, dif_pos hk] at this
    exact this
  -- The two cyclic neighbours of `k` in `L`.
  set kp : ℕ := if k = 0 then L.length - 1 else k - 1
  set kn : ℕ := if k + 1 = L.length then 0 else k + 1
  have hkp : kp < L.length := by dsimp [kp]; split_ifs <;> omega
  have hkn : kn < L.length := by dsimp [kn]; split_ifs <;> omega
  have hkp_ne_kn : kp ≠ kn := by dsimp [kp, kn]; split_ifs <;> omega
  have hne_verts : L[kp]'hkp ≠ L[kn]'hkn := fun h =>
    hkp_ne_kn (congrArg Fin.val
      ((List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨kp, hkp⟩) (a₂ := ⟨kn, hkn⟩) h))
  have hch_get : ∀ i (hi : i + 1 < L.length), IsForestEdge par s(L[i]'(by omega), L[i + 1]'hi) :=
    List.isChain_iff_getElem.1 hch
  have hed_p : IsForestEdge par s(L[k]'hk, L[kp]'hkp) := by
    dsimp only [kp]
    split_ifs with h0
    · subst h0; rwa [Sym2.eq_swap]
    · have := hch_get (k - 1) (by omega)
      have heq : k - 1 + 1 = k := by omega
      simp only [heq] at this
      rwa [Sym2.eq_swap]
  have hed_n : IsForestEdge par s(L[k]'hk, L[kn]'hkn) := by
    dsimp only [kn]
    split_ifs with hlast
    · have heq : k = L.length - 1 := by omega
      subst heq; exact hclose
    · exact hch_get k (by omega)
  have hpar_eq : ∀ u (hu : u < L.length), IsForestEdge par s(L[k]'hk, L[u]'hu) →
      par (L[k]'hk) = some (L[u]'hu) := by
    intro u hu hf
    rcases (pes_forest_edge_iff hpar).1 hf with h | h
    · exact h
    · exfalso
      have hd1 := (pes_par_spec hpar h).2.2.2.1
      have hd2 := hdep_max u hu
      omega
  have hp1 := hpar_eq kp hkp hed_p
  have hp2 := hpar_eq kn hkn hed_n
  rw [hp1] at hp2
  exact hne_verts (Option.some.inj hp2)

/-- In the augmented forest `F⁺ = par ∪ {s(x, y)}` (with `treeRoot x ≠ treeRoot y`),
there is no closed `Nodup` cycle of length `≥ 3`. -/
private lemma pes_fplus_no_cycle {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {x y : V} (htr : treeRoot H X par x ≠ treeRoot H X par y)
    (L : List V) (h3 : 3 ≤ L.length) (hnd : L.Nodup)
    (hch : L.IsChain (pes_FPlus par x y).Adj)
    (hclose : (pes_FPlus par x y).Adj (L[L.length - 1]'(by omega)) (L[0]'(by omega))) : False := by
  have hch_get : ∀ i (hi : i + 1 < L.length),
      (pes_FPlus par x y).Adj (L[i]'(by omega)) (L[i + 1]'hi) :=
    List.isChain_iff_getElem.1 hch
  by_cases huse : (∀ i (hi : i + 1 < L.length), IsForestEdge par s(L[i]'(by omega), L[i + 1]'hi)) ∧
      IsForestEdge par s(L[L.length - 1]'(by omega), L[0]'(by omega))
  · exact pes_forest_no_cycle hpar L h3 hnd (List.isChain_iff_getElem.2 huse.1) huse.2
  · -- Rotate `L` so that the `s(x, y)` edge becomes the closing edge `(last, first)`.
    have hex : ∃ r, ∃ hr : r < L.length,
        s(L[r]'hr, L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega))) = s(x, y) := by
      by_contra hall
      push Not at hall
      apply huse
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases (hch_get i hi).2 with hf | hxy
        · exact hf
        · exfalso
          have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hi
          exact hall i (by omega) (by simpa [hmod] using hxy)
      · rcases hclose.2 with hf | hxy
        · exact hf
        · exfalso
          have hmod : (L.length - 1 + 1) % L.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          exact hall (L.length - 1) (by omega) (by simpa [hmod] using hxy)
    obtain ⟨r, hr, hrxy⟩ := hex
    set R := L.rotate ((r + 1) % L.length)
    have hRlen : R.length = L.length := by simp [R]
    have hRnd : R.Nodup := List.nodup_rotate.2 hnd
    have hRget : ∀ j (hj : j < R.length),
        R[j]'hj = L[(j + (r + 1) % L.length) % L.length]'(Nat.mod_lt _ (by omega)) := fun j hj => by
      simp [R, List.getElem_rotate]
    have hR0 : R[0]'(by omega) = L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
      rw [hRget 0 (by omega)]
      simp
    have hRlast : R[R.length - 1]'(by omega) = L[r]'hr := by
      rw [hRget (R.length - 1) (by omega)]
      congr 1
      have h1 : (R.length - 1 + (r + 1) % L.length) % L.length =
          (L.length - 1 + (r + 1)) % L.length := by
        rw [hRlen, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show L.length - 1 + (r + 1) = L.length + r by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hr]
    -- Every internal edge of `R` is in `F⁺` and cannot be `s(x, y)` (by `Nodup` and `length ≥ 3`).
    have hRforest : R.IsChain (fun a b => IsForestEdge par s(a, b)) := by
      rw [List.isChain_iff_getElem]
      intro j hj
      have hjL : j + 1 < L.length := by omega
      set idx := (j + (r + 1) % L.length) % L.length
      have hidx : idx < L.length := Nat.mod_lt _ (by omega)
      have hidx_next : (j + 1 + (r + 1) % L.length) % L.length = (idx + 1) % L.length := by
        dsimp only [idx]
        rw [show j + 1 + (r + 1) % L.length = (j + (r + 1) % L.length) + 1 by omega,
          Nat.mod_add_mod]
      have hadj : (pes_FPlus par x y).Adj (R[j]'(by omega)) (R[j + 1]'hj) := by
        rw [hRget j (by omega), hRget (j + 1) hj]
        simp only [hidx_next]
        by_cases hlast : idx + 1 = L.length
        · have heq : idx = L.length - 1 := by omega
          have hmod0 : (idx + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
          simp only [hmod0]
          change (pes_FPlus par x y).Adj (L[idx]'hidx) (L[0]'(by omega))
          simp only [heq]
          exact hclose
        · have hlt : idx + 1 < L.length := by omega
          have hmod : (idx + 1) % L.length = idx + 1 := Nat.mod_eq_of_lt hlt
          simp only [hmod]
          exact hch_get idx hlt
      rcases hadj.2 with hf | hxy
      · exact hf
      · exfalso
        have hpair : s(R[j]'(by omega), R[j + 1]'hj) =
            s(R[R.length - 1]'(by omega), R[0]'(by omega)) := by
          rw [hxy, hRlast, hR0, hrxy]
        have hinj := List.nodup_iff_injective_getElem.1 hRnd
        rcases Sym2.eq_iff.1 hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 : j = R.length - 1 :=
            congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨R.length - 1, by omega⟩) ha)
          omega
        · have h1 : j = 0 :=
            congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨0, by omega⟩) ha)
          have h2 : j + 1 = R.length - 1 :=
            congrArg Fin.val (hinj (a₁ := ⟨j + 1, hj⟩) (a₂ := ⟨R.length - 1, by omega⟩) hb)
          omega
    -- Therefore `treeRoot R[0] = treeRoot R[last]`, contradicting `treeRoot x ≠ treeRoot y`.
    have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
    have hhead : R.head? = some (R[0]'(by omega)) := List.head?_eq_getElem? ▸ List.getElem?_eq_getElem (by omega)
    have hlast : R.getLast? = some (R[R.length - 1]'(by omega)) :=
      List.getLast?_eq_getElem? ▸ List.getElem?_eq_getElem (by omega)
    have hteq := pes_chain_forest_treeRoot hpar R hRforest _ _ hhead hlast
    rw [hR0, hRlast] at hteq
    rcases Sym2.eq_iff.1 hrxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hteq; exact htr hteq.symm
    · rw [h1, h2] at hteq; exact htr hteq

/-- Unique simple paths in `F⁺`: two `Nodup` `F⁺`-chains with the same start and end coincide. -/
private lemma pes_fplus_path_unique {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {x y : V} (htr : treeRoot H X par x ≠ treeRoot H X par y) :
    ∀ (P Q : List V), P.Nodup → Q.Nodup →
      P.IsChain (pes_FPlus par x y).Adj → Q.IsChain (pes_FPlus par x y).Adj →
      ∀ (u w : V), P.head? = some u → Q.head? = some u →
        P.getLast? = some w → Q.getLast? = some w → P = Q := by
  intro P
  induction P with
  | nil => intro _ _ _ _ _ _ _ h; simp at h
  | cons a P ih =>
    intro Q hPnd hQnd hPch hQch u w hPh hQh hPl hQl
    cases Q with
    | nil => simp at hQh
    | cons a' Q =>
      simp only [List.head?_cons, Option.some.injEq] at hPh hQh
      subst hPh; subst hQh
      cases P with
      | nil =>
        cases Q with
        | nil => rfl
        | cons b Q =>
          exfalso
          simp only [List.getLast?_singleton, Option.some.injEq] at hPl
          subst hPl
          have hmem : a' ∈ b :: Q := List.mem_of_getLast? (by simpa using hQl)
          exact (List.nodup_cons.1 hQnd).1 hmem
      | cons p P =>
        cases Q with
        | nil =>
          exfalso
          simp only [List.getLast?_singleton, Option.some.injEq] at hQl
          subst hQl
          have hmem : a' ∈ p :: P := List.mem_of_getLast? (by simpa using hPl)
          exact (List.nodup_cons.1 hPnd).1 hmem
        | cons q Q =>
          by_cases hpq : p = q
          · subst hpq
            congr 1
            exact ih (p :: Q) (List.nodup_cons.1 hPnd).2 (List.nodup_cons.1 hQnd).2
              (List.isChain_cons_cons.1 hPch).2 (List.isChain_cons_cons.1 hQch).2
              p w rfl rfl (by simpa using hPl) (by simpa using hQl)
          · -- First divergence at `a'`: find the first index `k` in `p :: P` whose vertex lies in `q :: Q`.
            exfalso
            have hwP : w ∈ p :: P := List.mem_of_getLast? (by simpa using hPl)
            have hwQ : w ∈ q :: Q := List.mem_of_getLast? (by simpa using hQl)
            have hex : ∃ k, ∃ hk : k < (p :: P).length, (p :: P)[k]'hk ∈ q :: Q := by
              obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hwP
              exact ⟨k, hk, hkw ▸ hwQ⟩
            classical
            let k := Nat.find hex
            have hk_spec : ∃ hk : k < (p :: P).length, (p :: P)[k]'hk ∈ q :: Q :=
              Nat.find_spec hex
            obtain ⟨hk_lt, hk_mem⟩ := hk_spec
            have hk_min : ∀ i (hi : i < k), (p :: P)[i]'(by omega) ∉ q :: Q := fun i hi => by
              have := Nat.find_min hex hi
              push Not at this
              exact this (by omega)
            obtain ⟨m, hm, hkm⟩ := List.getElem_of_mem hk_mem
            -- Build the cycle `C = a' :: (p :: P).take (k + 1) ++ ((q :: Q).take m).reverse`.
            set Pseg := (p :: P).take (k + 1)
            set Qseg := ((q :: Q).take m).reverse
            set C := a' :: (Pseg ++ Qseg)
            have hPseg_len : Pseg.length = k + 1 := List.length_take_of_le (by omega)
            have hQseg_len : Qseg.length = m := by
              rw [List.length_reverse, List.length_take_of_le (by omega)]
            have hClen : C.length = 1 + (k + 1) + m := by
              simp [C, hPseg_len, hQseg_len]; omega
            have hC3 : 3 ≤ C.length := by
              have hnot0 : ¬ (k = 0 ∧ m = 0) := by
                rintro ⟨hk0, hm0⟩
                simp [hk0, hm0] at hkm
                exact hpq hkm.symm
              omega
            -- `C` is `Nodup`.
            have hPseg_nd : Pseg.Nodup := (List.nodup_cons.1 hPnd).2.take
            have hQseg_nd : Qseg.Nodup := List.nodup_reverse.2 (List.nodup_cons.1 hQnd).2.take
            have hdisj : ∀ z ∈ Pseg, z ∉ Qseg := by
              intro z hzP hzQ
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzP
              have hik : i < k + 1 := by omega
              have hzi : Pseg[i]'hi = (p :: P)[i]'(by omega) := List.getElem_take
              rw [hzi] at hzQ
              rw [List.mem_reverse] at hzQ
              have hzQ' : (p :: P)[i]'(by omega) ∈ q :: Q := List.mem_of_mem_take hzQ
              by_cases hik' : i < k
              · exact hk_min i hik' hzQ'
              · have hik_eq : i = k := by omega
                subst hik_eq
                obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hzQ
                have hjlt : j < m := by
                  have := List.length_take_of_le (l := q :: Q) (i := m) (by omega)
                  omega
                have hjq : ((q :: Q).take m)[j]'hj = (q :: Q)[j]'(by omega) := List.getElem_take
                rw [hjq, ← hkm] at hjeq
                have hinj := List.nodup_iff_injective_getElem.1 (List.nodup_cons.1 hQnd).2
                have hjm : j = m := congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨m, hm⟩) hjeq)
                omega
            have ha_notP : a' ∉ Pseg := fun h => (List.nodup_cons.1 hPnd).1 (List.mem_of_mem_take h)
            have ha_notQ : a' ∉ Qseg := fun h =>
              (List.nodup_cons.1 hQnd).1 (List.mem_of_mem_take (List.mem_reverse.1 h))
            have hCnd : C.Nodup := by
              rw [List.nodup_cons]
              refine ⟨fun h => ?_, List.nodup_append.2 ⟨hPseg_nd, hQseg_nd, fun z hz1 w hz2 hw =>
                hdisj z hz1 (hw ▸ hz2)⟩⟩
              rcases List.mem_append.1 h with h | h
              · exact ha_notP h
              · exact ha_notQ h
            -- `C` is a chain in `F⁺` and closes back to `a'`.
            have hPch_sub : (a' :: Pseg).IsChain (pes_FPlus par x y).Adj := by
              have heq : a' :: Pseg = (a' :: p :: P).take (k + 2) := rfl
              rw [heq]
              exact hPch.take (k + 2)
            have hQch_sub : (a' :: (q :: Q).take (m + 1)).IsChain (pes_FPlus par x y).Adj := by
              have heq : a' :: (q :: Q).take (m + 1) = (a' :: q :: Q).take (m + 2) := rfl
              rw [heq]
              exact hQch.take (m + 2)
            have hQch_rev : ((q :: Q).take (m + 1)).reverse.IsChain (pes_FPlus par x y).Adj := by
              have h1 : ((q :: Q).take (m + 1)).IsChain (pes_FPlus par x y).Adj :=
                (List.isChain_cons.1 hQch_sub).2
              exact List.isChain_reverse.2 (h1.imp fun _ _ h => h.symm)
            have hQrev_eq : ((q :: Q).take (m + 1)).reverse = (q :: Q)[m]'hm :: Qseg := by
              rw [List.take_succ_eq_append_getElem hm, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
            rw [hQrev_eq] at hQch_rev
            have hPseg_last : Pseg.getLast? = some ((q :: Q)[m]'hm) := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
              congr 1
              simp only [hPseg_len, Nat.add_sub_cancel, Pseg, List.getElem_take, hkm]
            have hCch : C.IsChain (pes_FPlus par x y).Adj := by
              have hCe : C = (a' :: Pseg) ++ Qseg := rfl
              rw [hCe, List.isChain_append]
              refine ⟨hPch_sub, (List.isChain_cons.1 hQch_rev).2, ?_⟩
              intro b₁ hb₁ b₂ hb₂
              have hb1_eq : b₁ = (q :: Q)[m]'hm := by
                have : (a' :: Pseg).getLast? = Pseg.getLast? := by
                  cases hps : Pseg with
                  | nil => rw [hps] at hPseg_len; simp at hPseg_len
                  | cons _ _ => rfl
                rw [this, hPseg_last] at hb₁
                exact Option.some.inj hb₁.symm
              subst hb1_eq
              exact (List.isChain_cons.1 hQch_rev).1 b₂ hb₂
            have hCclose : (pes_FPlus par x y).Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
              have hC0 : C[0]'(by omega) = a' := rfl
              rw [hC0]
              cases m with
              | zero =>
                have hCl : C[C.length - 1]'(by omega) = q := by
                  have hQe : Qseg = [] := by simp [Qseg]
                  have hlastC : C.getLast? = some q := by
                    have : C = a' :: Pseg := by simp [C, hQe]
                    rw [this]
                    have hps : Pseg ≠ [] := by intro h; rw [h] at hPseg_len; simp at hPseg_len
                    rw [List.getLast?_cons_of_ne_nil hps, hPseg_last]
                    rfl
                  have h2 := List.getLast?_eq_getElem? (l := C)
                  rw [hlastC, List.getElem?_eq_getElem (by omega)] at h2
                  exact Option.some.inj h2.symm
                rw [hCl]
                exact (List.isChain_cons_cons.1 hQch).1.symm
              | succ m' =>
                have hCl : C[C.length - 1]'(by omega) = q := by
                  have hQlast : Qseg.getLast? = some q := by
                    have h1 : (q :: Q).take (m' + 1) = q :: Q.take m' := rfl
                    simp [Qseg, h1]
                  have hlastC : C.getLast? = some q := by
                    have hQne : Qseg ≠ [] := by intro h; rw [h] at hQseg_len; simp at hQseg_len
                    have : C = (a' :: Pseg) ++ Qseg := rfl
                    rw [this, List.getLast?_append_of_ne_nil _ hQne, hQlast]
                  have h2 := List.getLast?_eq_getElem? (l := C)
                  rw [hlastC, List.getElem?_eq_getElem (by omega)] at h2
                  exact Option.some.inj h2.symm
                rw [hCl]
                exact (List.isChain_cons_cons.1 hQch).1.symm
            exact pes_fplus_no_cycle hpar htr C hC3 hCnd hCch hCclose

/-! ### Candidate single-crossing paths and characterization -/

/-- The candidate vertex path `(fdArm x).reverse ++ fdArm y` of a directed chord `(x, y)`. -/
private def pes_candVerts (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x y : V) :
    List V :=
  (SCForest.N.fdArm par (depth H X x) x).reverse ++ SCForest.N.fdArm par (depth H X y) y

private lemma pes_fdArm_toFinset_eq_armSet {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (x : V) :
    (SCForest.N.fdArm par (depth H X x) x).toFinset = armSet H X par x := by
  ext v
  simp only [List.mem_toFinset, armSet, mem_image, mem_range]
  constructor
  · intro hv
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
    have hlen := SCForest.N.fd_arm_length par (depth H X x) x
    have ht' : t ≤ depth H X x := by omega
    have hget := SCForest.N.fd_arm_getElem? par (depth H X x) x t
    rw [List.getElem?_eq_getElem ht, if_pos ht'] at hget
    refine ⟨t, by omega, ?_⟩
    unfold armAt
    rw [Nat.min_eq_left ht']
    exact Option.some.inj hget.symm
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ≤ depth H X x := by omega
    have hget := SCForest.N.fd_arm_getElem? par (depth H X x) x t
    rw [if_pos ht'] at hget
    have heq : armAt H X par x t = (fun z => (par z).getD z)^[t] x := by
      unfold armAt; rw [Nat.min_eq_left ht']
    rw [heq]
    exact List.mem_of_getElem? hget

private lemma pes_fdArm_isChain_forest {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) :
    ∀ (k : ℕ) (x : V), Rooted H X x → depth H X x = k →
      (SCForest.N.fdArm par k x).IsChain (fun a b => IsForestEdge par s(a, b))
  | 0, x, _, _ => List.isChain_singleton _
  | k + 1, x, hx, hk => by
    have hxX : x ∉ X := fun h => by rw [SCForest.N.fd_depth_mem h] at hk; omega
    obtain ⟨p, hp, hadj, hdep⟩ := (hpar x).1 ⟨hx, hxX⟩
    have hpr : Rooted H X p := SCForest.N.fd_rooted_of_adj hx hadj.symm
    have hpk : depth H X p = k := by omega
    have harm : SCForest.N.fdArm par (k + 1) x = x :: SCForest.N.fdArm par k p := by
      simp [SCForest.N.fdArm, hp]
    obtain ⟨rest, hrest⟩ := SCForest.N.fd_arm_cons par k p
    rw [harm, hrest]
    refine List.isChain_cons_cons.2 ⟨⟨x, p, rfl, hp⟩, ?_⟩
    rw [← hrest]
    exact pes_fdArm_isChain_forest hpar k p hpr hpk

/-- Structural properties of `pes_candVerts H X par x y` for a chord `(x, y)` between distinct trees. -/
private lemma pes_candVerts_spec {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {x y : V} (hxy : (x, y) ∈ chordPairs H X par)
    (htr : treeRoot H X par x ≠ treeRoot H X par y) :
    let P := pes_candVerts H X par x y
    P.length = depth H X x + depth H X y + 2 ∧
    P.Nodup ∧
    P.IsChain H.Adj ∧
    P.IsChain (pes_FPlus par x y).Adj ∧
    P.head? = some (treeRoot H X par x) ∧
    P.getLast? = some (treeRoot H X par y) ∧
    P.toFinset = armSet H X par x ∪ armSet H X par y ∧
    Disjoint (armSet H X par x) (armSet H X par y) ∧
    ((P.zip P.tail).countP (fun e => decide (s(e.1, e.2) ∈ chords H X par))) = 1 := by
  classical
  obtain ⟨hadj, hxr, hyr⟩ := SCArms.N.a7_unus_chordPair hxy
  have hchord : s(x, y) ∈ chords H X par := (mem_filter.1 hxy).2
  obtain ⟨hlen_x, hch_x, hnd_x, hlast_x, -, hmem_x⟩ :=
    SCForest.N.fd_arm_spec hpar (depth H X x) x hxr rfl
  obtain ⟨hlen_y, hch_y, hnd_y, hlast_y, -, hmem_y⟩ :=
    SCForest.N.fd_arm_spec hpar (depth H X y) y hyr rfl
  set Ax := SCForest.N.fdArm par (depth H X x) x
  set Ay := SCForest.N.fdArm par (depth H X y) y
  have hAx_cons := SCForest.N.fd_arm_cons par (depth H X x) x
  have hAy_cons := SCForest.N.fd_arm_cons par (depth H X y) y
  have hAx_ne : Ax ≠ [] := by obtain ⟨r, hr⟩ := hAx_cons; dsimp only [Ax]; rw [hr]; simp
  have hAy_ne : Ay ≠ [] := by obtain ⟨r, hr⟩ := hAy_cons; dsimp only [Ay]; rw [hr]; simp
  have hdisj_list : ∀ v ∈ Ax.reverse, ∀ w ∈ Ay, v ≠ w := by
    intro v hv w hw hvw
    subst hvw
    exact htr ((hmem_x v (List.mem_reverse.1 hv)).2.1.symm.trans (hmem_y v hw).2.1)
  have hdisj_set : Disjoint (armSet H X par x) (armSet H X par y) := by
    rw [← pes_fdArm_toFinset_eq_armSet, ← pes_fdArm_toFinset_eq_armSet, Finset.disjoint_left]
    intro v hv1 hv2
    exact hdisj_list v (List.mem_reverse.2 (List.mem_toFinset.1 hv1)) v (List.mem_toFinset.1 hv2) rfl
  have hlen : (Ax.reverse ++ Ay).length = depth H X x + depth H X y + 2 := by
    simp [hlen_x, hlen_y]; omega
  have hnd : (Ax.reverse ++ Ay).Nodup :=
    List.nodup_append.2 ⟨List.nodup_reverse.2 hnd_x, hnd_y, hdisj_list⟩
  have hAx_rev_last : Ax.reverse.getLast? = some x := by
    obtain ⟨r, hr⟩ := hAx_cons; dsimp only [Ax]; rw [hr]; simp
  have hAy_head : Ay.head? = some y := by
    obtain ⟨r, hr⟩ := hAy_cons; dsimp only [Ay]; rw [hr]; simp
  have hchH : (Ax.reverse ++ Ay).IsChain H.Adj := by
    rw [List.isChain_append]
    refine ⟨List.isChain_reverse.2 (hch_x.imp fun _ _ h => h.symm), hch_y, ?_⟩
    intro a ha b hb
    rw [hAx_rev_last] at ha; rw [hAy_head] at hb
    rw [← Option.some.inj ha, ← Option.some.inj hb]
    exact hadj
  have hf_x := pes_fdArm_isChain_forest hpar (depth H X x) x hxr rfl
  have hf_y := pes_fdArm_isChain_forest hpar (depth H X y) y hyr rfl
  have hf_to_fp : ∀ {a b : V}, IsForestEdge par s(a, b) → (pes_FPlus par x y).Adj a b := by
    intro a b hf
    refine ⟨fun hab => ?_, Or.inl hf⟩
    subst hab
    rcases (pes_forest_edge_iff hpar).1 hf with h | h <;> exact (pes_par_spec hpar h).2.2.1.ne rfl
  have hchF : (Ax.reverse ++ Ay).IsChain (pes_FPlus par x y).Adj := by
    rw [List.isChain_append]
    refine ⟨List.isChain_reverse.2 ((hf_x.imp fun _ _ h => hf_to_fp h).imp fun _ _ h => h.symm),
      hf_y.imp fun _ _ h => hf_to_fp h, ?_⟩
    intro a ha b hb
    rw [hAx_rev_last] at ha; rw [hAy_head] at hb
    rw [← Option.some.inj ha, ← Option.some.inj hb]
    exact ⟨hadj.ne, Or.inr rfl⟩
  have hhead : (Ax.reverse ++ Ay).head? = some (treeRoot H X par x) := by
    rw [List.head?_append_of_ne_nil _ (List.reverse_ne_nil_iff.2 hAx_ne), List.head?_reverse, hlast_x]
  have hlast : (Ax.reverse ++ Ay).getLast? = some (treeRoot H X par y) := by
    rw [List.getLast?_append_of_ne_nil _ hAy_ne, hlast_y]
  have htoFin : (Ax.reverse ++ Ay).toFinset = armSet H X par x ∪ armSet H X par y := by
    rw [List.toFinset_append, List.toFinset_reverse, pes_fdArm_toFinset_eq_armSet,
      pes_fdArm_toFinset_eq_armSet]
  -- Count chords in `(P.zip P.tail)`: 0 inside `Ax.reverse`, 1 at `(x, y)`, 0 inside `Ay`.
  have hcount : (((Ax.reverse ++ Ay).zip (Ax.reverse ++ Ay).tail).countP
      (fun e => decide (s(e.1, e.2) ∈ chords H X par))) = 1 := by
    have hnot_chord : ∀ {a b : V}, IsForestEdge par s(a, b) → s(a, b) ∉ chords H X par := by
      intro a b hf hc
      exact (mem_filter.1 hc).2.2.2 hf
    -- General helper: countP on zip with tail for an append `A ++ B` (`A, B ≠ []`).
    have hzip_zero : ∀ L : List V, L.IsChain (fun a b => IsForestEdge par s(a, b)) →
        (L.zip L.tail).countP (fun e => decide (s(e.1, e.2) ∈ chords H X par)) = 0 := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a L ih =>
        cases L with
        | nil => intro _; simp
        | cons b L =>
          intro hL
          have h1 := List.isChain_cons_cons.1 hL
          simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons, decide_eq_true_eq]
          rw [if_neg (hnot_chord h1.1)]
          simpa using ih h1.2
    have hzip_app : ∀ (A B : List V) (a b : V), A.getLast? = some a → B.head? = some b →
        (A ++ B).zip (A ++ B).tail = A.zip A.tail ++ [(a, b)] ++ B.zip B.tail := by
      intro A
      induction A with
      | nil => intro _ _ _ ha; simp at ha
      | cons u A ih =>
        cases A with
        | nil =>
          intro B a b ha hb
          simp only [List.getLast?_singleton, Option.some.injEq] at ha
          subst ha
          cases B with
          | nil => simp at hb
          | cons v B =>
            simp only [List.head?_cons, Option.some.injEq] at hb
            subst hb
            simp
        | cons v A =>
          intro B a b ha hb
          have ha' : (v :: A).getLast? = some a := by simpa using ha
          have ih' := ih B a b ha' hb
          simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at ih' ⊢
          rw [ih']
    rw [hzip_app Ax.reverse Ay x y hAx_rev_last hAy_head, List.countP_append, List.countP_append,
      hzip_zero Ax.reverse (List.isChain_reverse.2 (hf_x.imp fun _ _ h => by rwa [Sym2.eq_swap])),
      hzip_zero Ay hf_y]
    simp [hchord]
  exact ⟨hlen, hnd, hchH, hchF, hhead, hlast, htoFin, hdisj_set, hcount⟩

/-- Any chain of forest edges starting at a root `v₀ ∈ X` that is `Nodup` must go downward
(`par v_{h+1} = some v_h`), so it is a reversed forest arm. -/
private lemma pes_forest_down_from_root {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) :
    ∀ (L : List V), L.Nodup → L.IsChain (fun a b => IsForestEdge par s(a, b)) →
      ∀ (i x : V), i ∈ X → L.head? = some i → L.getLast? = some x →
        Rooted H X x ∧ L = (SCForest.N.fdArm par (depth H X x) x).reverse := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ _ _ _ _ h1; simp at h1
  | append_singleton L x ih =>
    intro hnd hch i x' hi hhead hlast
    simp only [List.getLast?_concat, Option.some.injEq] at hlast
    subst hlast
    cases L with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      obtain rfl : x = i := hhead
      have hdep : depth H X x = 0 := SCForest.N.fd_depth_mem hi
      exact ⟨⟨x, hi, SimpleGraph.Reachable.refl x⟩, by simp [hdep, SCForest.N.fdArm]⟩
    | cons u L' =>
      have hLne : (u :: L') ≠ [] := List.cons_ne_nil _ _
      have hhead' : (u :: L').head? = some i := by
        rwa [List.cons_append, List.head?_cons] at hhead
      obtain ⟨y, hy⟩ : ∃ y, (u :: L').getLast? = some y :=
        Option.isSome_iff_exists.1 (by simp)
      have hnd' : (u :: L').Nodup := (List.nodup_append.1 hnd).1
      have hch_app := List.isChain_append.1 hch
      have hfx : IsForestEdge par s(y, x) := hch_app.2.2 y hy x rfl
      obtain ⟨hyr, hLeq⟩ := ih hnd' hch_app.1 i y hi hhead' hy
      -- Cannot have `par y = some x`: if `par y = some x`, then either `y = i` (impossible since `par i = none`)
      -- or `x` already appeared as the parent of `y` in `u :: L'`, contradicting `Nodup`.
      have hpar_x : par x = some y := by
        rcases (pes_forest_edge_iff hpar).1 hfx with h | h
        · exfalso
          have hdep_y := (pes_par_spec hpar h).2.2.2.1
          have hyX := (pes_par_spec hpar h).2.1
          have hdy_pos : 1 ≤ depth H X y := by omega
          have hx_in_arm : x ∈ SCForest.N.fdArm par (depth H X y) y := by
            have hd1 : depth H X y = depth H X x + 1 := hdep_y.symm
            rw [hd1, SCForest.N.fdArm, h]
            simp only [Option.getD_some, List.mem_cons]
            right
            obtain ⟨r, hr⟩ := SCForest.N.fd_arm_cons par (depth H X x) x
            rw [hr]; exact List.mem_cons_self
          have hx_in_L : x ∈ u :: L' := by
            rw [hLeq, List.mem_reverse]; exact hx_in_arm
          exact (List.nodup_append.1 hnd).2.2 x hx_in_L x List.mem_cons_self rfl
        · exact h
      obtain ⟨hxr, -, -, hdepx, -⟩ := pes_par_spec hpar hpar_x
      refine ⟨hxr, ?_⟩
      rw [← hdepx, SCForest.N.fdArm, hpar_x]
      simp only [Option.getD_some, List.reverse_cons]
      rw [← hLeq]

/-- Symmetrically, any `Nodup` chain of forest edges ending at a root `j ∈ X` is `fdArm`. -/
private lemma pes_forest_up_to_root {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) (L : List V) (hnd : L.Nodup)
    (hch : L.IsChain (fun a b => IsForestEdge par s(a, b)))
    {y j : V} (hj : j ∈ X) (hhead : L.head? = some y) (hlast : L.getLast? = some j) :
    Rooted H X y ∧ L = SCForest.N.fdArm par (depth H X y) y := by
  have h1 := pes_forest_down_from_root hpar L.reverse (List.nodup_reverse.2 hnd)
    (List.isChain_reverse.2 (hch.imp fun _ _ h => by rwa [Sym2.eq_swap])) j y hj
    (by rwa [List.head?_reverse]) (by rwa [List.getLast?_reverse])
  exact ⟨h1.1, by rw [← List.reverse_reverse L, h1.2, List.reverse_reverse]⟩

/-- Splitting a `Nodup` `H`-chain with exactly one chord into forest prefix + chord + forest suffix. -/
private lemma pes_single_crossing_eq_cand {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y' : Finset V} (hY'X : Y' ⊆ X) {par : V → Option V} (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {i j : V} (hiY' : i ∈ Y') (hjY' : j ∈ Y') (hij : i ≠ j) (hiJ : i ∈ J)
    {Γ : List (Finset V × V)} (hΓ : Γ ∈ SCGen.opaths ord J i j)
    (h1 : nChords H X par i Γ = 1) :
    ∃ xy ∈ chordPairs H X par,
      treeRoot H X par xy.1 = i ∧ treeRoot H X par xy.2 = j ∧
      opVerts i Γ = pes_candVerts H X par xy.1 xy.2 ∧
      Usable H X par J Y' xy ∧ Usable H X par J Y' (xy.2, xy.1) := by
  classical
  obtain ⟨hnd, hch, hlast, hmem, -, -⟩ := pes_opathsN_spec hord (J.card + 1) J i j hiJ Γ hΓ
  set P := opVerts i Γ
  have hPhead : P.head? = some i := rfl
  have hPlast : P.getLast? = some j := hlast
  have hPtail : P.tail = Γ.map Prod.snd := rfl
  have hcount : (P.zip P.tail).countP (fun e => decide (s(e.1, e.2) ∈ chords H X par)) = 1 := h1
  -- Every vertex of `P` is reachable from `i ∈ X`, hence rooted.
  have hProoted : ∀ v ∈ P, Rooted H X v := by
    have hwalk : ∀ (L : List V), L.IsChain H.Adj → ∀ a, L.head? = some a → Rooted H X a →
        ∀ v ∈ L, Rooted H X v := by
      intro L
      induction L with
      | nil => intro _ _ h; simp at h
      | cons a L ih =>
        intro hL a' ha' har v hv
        simp only [List.head?_cons, Option.some.injEq] at ha'
        subst ha'
        rcases List.mem_cons.1 hv with rfl | hv
        · exact har
        · cases L with
          | nil => simp at hv
          | cons b L =>
            have h1 := List.isChain_cons_cons.1 hL
            exact ih h1.2 b rfl (SCForest.N.fd_rooted_of_adj har h1.1.symm) v hv
    exact hwalk P hch i hPhead ⟨i, hY'X hiY', SimpleGraph.Reachable.refl i⟩
  -- Find the unique chord edge index `k` in `P.zip P.tail`.
  have hzip_len : (P.zip P.tail).length = P.length - 1 := by
    rw [List.length_zip, List.length_tail]; omega
  have hPlen2 : 2 ≤ P.length := by
    cases Γ with
    | nil => simp [P, opVerts] at hPlast; exact absurd hPlast hij
    | cons _ _ => simp [P, opVerts]
  have hex_k : ∃ k, ∃ hk : k < P.length - 1,
      s(P[k]'(by omega), P[k + 1]'(by omega)) ∈ chords H X par := by
    have hpos : 0 < (P.zip P.tail).countP (fun e => decide (s(e.1, e.2) ∈ chords H X par)) := by omega
    obtain ⟨e, he_mem, he_pred⟩ := List.countP_pos_iff.1 hpos
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he_mem
    have hk' : k < P.length - 1 := by omega
    refine ⟨k, hk', ?_⟩
    simp only [decide_eq_true_eq] at he_pred
    have hget : (P.zip P.tail)[k]'hk = (P[k]'(by omega), P[k + 1]'(by omega)) := by
      rw [List.getElem_zip]
      simp [List.getElem_tail]
    rwa [hget] at he_pred
  obtain ⟨k, hk, hk_chord⟩ := hex_k
  -- Every other index `m ≠ k` is NOT a chord, hence is a forest edge.
  have hother_not_chord : ∀ m (hm : m < P.length - 1), m ≠ k →
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ chords H X par := by
    intro m hm hmk hm_chord
    have hcnt2 : 2 ≤ (P.zip P.tail).countP (fun e => decide (s(e.1, e.2) ∈ chords H X par)) := by
      have hge : ∀ (L : List (V × V)) (p : V × V → Bool) (a b : ℕ)
          (ha : a < L.length) (hb : b < L.length), a ≠ b → p (L[a]'ha) = true →
          p (L[b]'hb) = true → 2 ≤ L.countP p := by
        intro L p
        induction L with
        | nil => intro _ _ ha; simp at ha
        | cons u L ih =>
          intro a b ha hb hab hpa hpb
          cases a with
          | zero =>
            cases b with
            | zero => exact absurd rfl hab
            | succ b =>
              have hpu : p u = true := hpa
              rw [List.countP_cons, if_pos hpu]
              have hpos : 0 < L.countP p := List.countP_pos_iff.2 ⟨L[b]'(by simp at hb; omega),
                List.getElem_mem _, by simpa using hpb⟩
              omega
          | succ a =>
            cases b with
            | zero =>
              have hpu : p u = true := hpb
              rw [List.countP_cons, if_pos hpu]
              have hpos : 0 < L.countP p := List.countP_pos_iff.2 ⟨L[a]'(by simp at ha; omega),
                List.getElem_mem _, by simpa using hpa⟩
              omega
            | succ b =>
              rw [List.countP_cons]
              have := ih a b (by simp at ha; omega) (by simp at hb; omega) (by omega)
                (by simpa using hpa) (by simpa using hpb)
              split_ifs <;> omega
      refine hge (P.zip P.tail) (fun e => decide (s(e.1, e.2) ∈ chords H X par))
        m k (by omega) (by omega) hmk ?_ ?_
      · simp only [List.getElem_zip, List.getElem_tail, decide_eq_true_eq]; exact hm_chord
      · simp only [List.getElem_zip, List.getElem_tail, decide_eq_true_eq]; exact hk_chord
    omega
  have hother_forest : ∀ m (hm : m < P.length - 1), m ≠ k →
      IsForestEdge par s(P[m]'(by omega), P[m + 1]'(by omega)) := by
    intro m hm hmk
    have hadj := (List.isChain_iff_getElem.1 hch) m (by omega)
    have hnc := hother_not_chord m hm hmk
    by_contra hnf
    apply hnc
    simp only [chords, IsChord, mem_filter, mem_univ, true_and]
    refine ⟨(SimpleGraph.mem_edgeSet H).2 hadj, ?_, hnf⟩
    intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hProoted _ (List.getElem_mem _)
    · exact hProoted _ (List.getElem_mem _)
  -- Split `P = P₁ ++ P₂` at `k + 1`.
  set P₁ := P.take (k + 1)
  set P₂ := P.drop (k + 1)
  set x := P[k]'(by omega)
  set y := P[k + 1]'(by omega)
  have hP1len : P₁.length = k + 1 := List.length_take_of_le (by omega)
  have hP2len : P₂.length = P.length - (k + 1) := List.length_drop
  have hPsplit : P = P₁ ++ P₂ := (List.take_append_drop (k + 1) P).symm
  have hP1_ch : P₁.IsChain (fun a b => IsForestEdge par s(a, b)) := by
    rw [List.isChain_iff_getElem]
    intro m hm
    have hm1 : m + 1 < k + 1 := by omega
    simp only [P₁, List.getElem_take]
    exact hother_forest m (by omega) (by omega)
  have hP2_ch : P₂.IsChain (fun a b => IsForestEdge par s(a, b)) := by
    rw [List.isChain_iff_getElem]
    intro m hm
    have hm1 : k + 1 + m + 1 < P.length := by omega
    simp only [P₂, List.getElem_drop]
    have heq : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
    simp only [heq]
    exact hother_forest (k + 1 + m) (by omega) (by omega)
  have hP1_head : P₁.head? = some i := by
    cases hP : P with
    | nil => simp [hP] at hPlen2
    | cons a l =>
      rw [hP] at hPhead; simp only [List.head?_cons, Option.some.injEq] at hPhead
      simp [P₁, hP, hPhead]
  have hP1_last : P₁.getLast? = some x := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    simp [P₁, x, hP1len]
  have hP2_head : P₂.head? = some y := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    simp [P₂, y]
  have hP2_last : P₂.getLast? = some j := by
    have hP2ne : P₂ ≠ [] := by intro h; rw [h] at hP2len; simp at hP2len; omega
    rw [hPsplit, List.getLast?_append_of_ne_nil _ hP2ne] at hPlast
    exact hPlast
  obtain ⟨hxr, hP1_eq⟩ := pes_forest_down_from_root hpar P₁ hnd.take hP1_ch i x (hY'X hiY') hP1_head hP1_last
  obtain ⟨hyr, hP2_eq⟩ := pes_forest_up_to_root hpar P₂ hnd.drop hP2_ch (hY'X hjY') hP2_head hP2_last
  have htrx : treeRoot H X par x = i := by
    have h1 := (SCForest.N.fd_arm_spec hpar (depth H X x) x hxr rfl).2.2.2.1
    rw [← List.head?_reverse, ← hP1_eq, hP1_head] at h1
    exact (Option.some.inj h1).symm
  have htry : treeRoot H X par y = j := by
    have h1 := (SCForest.N.fd_arm_spec hpar (depth H X y) y hyr rfl).2.2.2.1
    rw [← hP2_eq, hP2_last] at h1
    exact (Option.some.inj h1).symm
  have hP_cand : P = pes_candVerts H X par x y := by
    rw [hPsplit, hP1_eq, hP2_eq]; rfl
  have hxy_cp : (x, y) ∈ chordPairs H X par := mem_filter.2 ⟨mem_univ _, hk_chord⟩
  have harmx_sub : armSet H X par x ⊆ J := by
    rw [← pes_fdArm_toFinset_eq_armSet]
    intro v hv
    apply hmem v
    rw [hPsplit, List.mem_append]; left; rw [hP1_eq, List.mem_reverse]
    exact List.mem_toFinset.1 hv
  have harmy_sub : armSet H X par y ⊆ J := by
    rw [← pes_fdArm_toFinset_eq_armSet]
    intro v hv
    apply hmem v
    rw [hPsplit, List.mem_append]; right; rw [hP2_eq]
    exact List.mem_toFinset.1 hv
  have hxJ : x ∈ J := harmx_sub (SCArms.N.a7_unus_mem_armSet_self x)
  have hyJ : y ∈ J := harmy_sub (SCArms.N.a7_unus_mem_armSet_self y)
  refine ⟨(x, y), hxy_cp, htrx, htry, hP_cand,
    ⟨hxJ, hyJ, harmx_sub, htrx ▸ hiY'⟩, ⟨hyJ, hxJ, harmy_sub, htry ▸ hjY'⟩⟩

/-- If a vertex `w ∈ armSet x ∪ armSet y` lies in `wStar H X par J \ {x, y}`, then `α_x + α_y ≥ 1`. -/
private lemma pes_alpha_ge_one_of_mem_wStar {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} {J : Finset V} {δ : ℝ} {x y w : V}
    (hw_arm : w ∈ armSet H X par x ∪ armSet H X par y)
    (hw_W : w ∈ wStar H X par J \ {x, y}) :
    1 ≤ alphaArm H X par δ (wStar H X par J) x y + alphaArm H X par δ (wStar H X par J) y x := by
  have h0 : setEDist H w (wStar H X par J \ {x, y}) = 0 := by
    apply le_antisymm _ zero_le
    calc setEDist H w (wStar H X par J \ {x, y}) ≤ H.edist w w :=
          SCArms.N.a7_unus_setEDist_le hw_W
      _ = 0 := SimpleGraph.edist_self
  have hwt1 : expDistWt H δ w (wStar H X par J \ {x, y}) = 1 := by
    unfold expDistWt
    rw [h0]
    simp
  have hpair : ({y, x} : Finset V) = {x, y} := Finset.pair_comm y x
  rcases mem_union.1 hw_arm with hwx | hwy
  · have h1 : 1 ≤ alphaArm H X par δ (wStar H X par J) x y := by
      unfold alphaArm
      rw [← hwt1]
      exact single_le_sum (f := fun v => expDistWt H δ v (wStar H X par J \ {x, y}))
        (fun v _ => expDistWt_nonneg H δ v _) hwx
    linarith [alphaArm_nonneg H X par δ (wStar H X par J) y x]
  · have h2 : 1 ≤ alphaArm H X par δ (wStar H X par J) y x := by
      unfold alphaArm
      rw [hpair, ← hwt1]
      exact single_le_sum (f := fun v => expDistWt H δ v (wStar H X par J \ {x, y}))
        (fun v _ => expDistWt_nonneg H δ v _) hwy
    linarith [alphaArm_nonneg H X par δ (wStar H X par J) x y]

/-- Trying to trace a `Nodup` `H`-chain `L` inside `opathsN` starting from `(T, L[0])`:
either it produces an ordered path `Γ ∈ opathsN ord n T i j` with `opVerts i Γ = L`,
or there is a shortcut edge `H.Adj L[a] L[b]` with `a + 2 ≤ b`. -/
private lemma pes_trace_or_shortcut {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) :
    ∀ (n : ℕ) (T : Finset V) (L : List V),
      L.Nodup → L.IsChain H.Adj → (∀ v ∈ L, v ∈ T) → T.card < n →
      ∀ (i j : V), L.head? = some i → L.getLast? = some j →
        (∃ Γ ∈ SCGen.opathsN ord n T i j, opVerts i Γ = L) ∨
        (∃ a b : ℕ, ∃ (ha : a < L.length) (hb : b < L.length),
          a + 2 ≤ b ∧ H.Adj (L[a]'ha) (L[b]'hb))
  | 0, _, _, _, _, _, hcard, _, _, _, _ => by omega
  | n + 1, T, L, hnd, hch, hmem, hcard, i, j, hhead, hlast => by
    cases L with
    | nil => simp at hhead
    | cons a L =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      obtain rfl : a = i := hhead
      cases L with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        left
        refine ⟨[], ?_, rfl⟩
        simp [SCGen.opathsN]
      | cons b L =>
        have hiT : a ∈ T := hmem a List.mem_cons_self
        have hij : a ≠ j := by
          intro h; subst h
          have : a ∈ b :: L := List.mem_of_getLast? (by simpa using hlast)
          exact (List.nodup_cons.1 hnd).1 this
        have hib : a ≠ b := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
        have hadj_ib : H.Adj a b := (List.isChain_cons_cons.1 hch).1
        have hb_ord : b ∈ ord T a := ((hord T a).2 b).2 ⟨hmem b (List.mem_cons_of_mem _ List.mem_cons_self), hib.symm, hadj_ib⟩
        -- Find the unique child `p ∈ kids (T.erase a) (ord T a)` with `p.2 = b`.
        have hp_ex : ∃ p ∈ SCGen.kids (T.erase a) (ord T a), p.2 = b := by
          have : b ∈ (SCGen.kids (T.erase a) (ord T a)).map Prod.snd := by
            rw [pes_kids_map_snd]; exact hb_ord
          obtain ⟨p, hp1, hp2⟩ := List.mem_map.1 this
          exact ⟨p, hp1, hp2⟩
        obtain ⟨p, hp_kids, hp2⟩ := hp_ex
        have hord_sub : ∀ x ∈ ord T a, x ∈ T.erase a := fun x hx => by
          have := ((hord T a).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩
        obtain ⟨hp21, hp1T, -, hp_del⟩ := pes_kids_spec (ord T a) (T.erase a) p
          (hord T a).1 hord_sub hp_kids
        by_cases hall : ∀ v ∈ b :: L, v ∈ p.1
        · have hp_card : p.1.card < n := by
            have := card_le_card hp1T
            rw [card_erase_of_mem hiT] at this
            have hTpos := card_pos.2 ⟨a, hiT⟩
            omega
          rcases pes_trace_or_shortcut hord n p.1 (b :: L) (List.nodup_cons.1 hnd).2
              (List.isChain_cons_cons.1 hch).2 hall hp_card b j rfl (by simpa using hlast) with
            ⟨γ, hγ, hγv⟩ | ⟨c₁, c₂, hc₁, hc₂, hcc, hadj⟩
          · left
            refine ⟨p :: γ, ?_, ?_⟩
            · unfold SCGen.opathsN
              rw [if_neg hij]
              refine List.mem_flatMap.2 ⟨p, hp_kids, List.mem_map.2 ⟨γ, ?_, rfl⟩⟩
              rwa [hp2]
            · simp [opVerts, hp2]
              simpa [opVerts] using hγv
          · right
            exact ⟨c₁ + 1, c₂ + 1, by simp only [List.length_cons] at hc₁ ⊢; omega,
              by simp only [List.length_cons] at hc₂ ⊢; omega, by omega, by simpa using hadj⟩
        · push Not at hall
          obtain ⟨v, hv_mem, hv_notp⟩ := hall
          obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv_mem
          have hvi : (b :: L)[c]'hc ≠ a := fun h =>
            (List.nodup_cons.1 hnd).1 (h ▸ List.getElem_mem hc)
          obtain ⟨hv_ord, hvb, -⟩ := hp_del _ (mem_sdiff.2
            ⟨mem_erase.2 ⟨hvi, hmem _ (List.mem_cons_of_mem _ (List.getElem_mem hc))⟩, hv_notp⟩)
          have hc_pos : 1 ≤ c := by
            cases c with
            | zero => exfalso; exact hvb (by simp [hp2])
            | succ _ => omega
          right
          refine ⟨0, c + 1, by simp, by simp only [List.length_cons] at hc ⊢; omega, by omega, ?_⟩
          simpa using (((hord T a).2 _).1 hv_ord).2.2

/-- If a usable-both-sides candidate chord `(x, y)` is killed (no surviving single-crossing path
in `opaths`), then `α_x + α_y ≥ 1` (`proof/sparse.md:184`). -/
private lemma pes_killed_alpha_ge_one {H : SimpleGraph V} [DecidableRel H.Adj]
    {X Y' : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {δ : ℝ} {x y : V} (hxy : (x, y) ∈ chordPairs H X par)
    (htr : treeRoot H X par x ≠ treeRoot H X par y)
    (hux : Usable H X par J Y' (x, y)) (huy : Usable H X par J Y' (y, x))
    (hkilled : ¬ ∃ Γ ∈ (SCGen.opaths ord J (treeRoot H X par x) (treeRoot H X par y)).filter
        (fun Γ => nChords H X par (treeRoot H X par x) Γ = 1),
      opVerts (treeRoot H X par x) Γ = pes_candVerts H X par x y) :
    1 ≤ alphaArm H X par δ (wStar H X par J) x y + alphaArm H X par δ (wStar H X par J) y x := by
  classical
  set i := treeRoot H X par x
  set j := treeRoot H X par y
  set P := pes_candVerts H X par x y
  obtain ⟨-, hPnd, hPchH, hPchF, hPhead, hPlast, hPfin, -, hPcount⟩ :=
    pes_candVerts_spec hpar hxy htr
  have hPmemJ : ∀ v ∈ P, v ∈ J := by
    intro v hv
    have hv' : v ∈ armSet H X par x ∪ armSet H X par y := by
      rw [← hPfin]; exact List.mem_toFinset.2 hv
    rcases mem_union.1 hv' with h | h
    · exact hux.2.2.1 h
    · exact huy.2.2.1 h
  rcases pes_trace_or_shortcut hord (J.card + 1) J P hPnd hPchH hPmemJ (Nat.lt_succ_self _)
      i j hPhead hPlast with ⟨Γ, hΓ, hΓv⟩ | ⟨a, b, ha, hb, hab, hadj⟩
  · exfalso
    apply hkilled
    refine ⟨Γ, List.mem_filter.2 ⟨hΓ, ?_⟩, hΓv⟩
    simp only [decide_eq_true_eq]
    unfold nChords
    rw [hΓv]
    have : Γ.map Prod.snd = P.tail := by
      rw [← hΓv]; rfl
    rw [this]
    exact hPcount
  · -- Shortcut edge `s(P[a], P[b])` with `a + 2 ≤ b` cannot lie in `F⁺` (would form a cycle in `F⁺`).
    set u := P[a]'ha
    set w := P[b]'hb
    have hnot_fp : ¬ (pes_FPlus par x y).Adj u w := by
      intro hfp
      set C := (P.drop a).take (b - a + 1)
      have hClen : C.length = b - a + 1 := by
        rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
      have hC3 : 3 ≤ C.length := by omega
      have hCnd : C.Nodup := hPnd.drop.take
      have hCch : C.IsChain (pes_FPlus par x y).Adj := (hPchF.drop a).take (b - a + 1)
      have hC0 : C[0]'(by omega) = u := by simp [C, u]
      have hClast : C[C.length - 1]'(by omega) = w := by
        simp [C, w, hClen, show a + (b - a) = b by omega]
      exact pes_fplus_no_cycle hpar htr C hC3 hCnd hCch (by rw [hC0, hClast]; exact hfp.symm)
    -- Therefore `s(u, w)` is a chord in `chords H X par` distinct from `s(x, y)`, with both endpoints in `J`.
    have hu_arm : u ∈ armSet H X par x ∪ armSet H X par y := by
      rw [← hPfin]; exact List.mem_toFinset.2 (List.getElem_mem ha)
    have hw_arm : w ∈ armSet H X par x ∪ armSet H X par y := by
      rw [← hPfin]; exact List.mem_toFinset.2 (List.getElem_mem hb)
    have hu_root : Rooted H X u := by
      obtain ⟨-, hxr, hyr⟩ := SCArms.N.a7_unus_chordPair hxy
      rcases mem_union.1 hu_arm with h | h
      · rw [← pes_fdArm_toFinset_eq_armSet] at h
        exact ((SCForest.N.fd_arm_spec hpar (depth H X x) x hxr rfl).2.2.2.2.2 u
          (List.mem_toFinset.1 h)).1
      · rw [← pes_fdArm_toFinset_eq_armSet] at h
        exact ((SCForest.N.fd_arm_spec hpar (depth H X y) y hyr rfl).2.2.2.2.2 u
          (List.mem_toFinset.1 h)).1
    have hw_root : Rooted H X w := SCForest.N.fd_rooted_of_adj hu_root hadj.symm
    have hnot_fe : ¬ IsForestEdge par s(u, w) := fun hf => hnot_fp ⟨hadj.ne, Or.inl hf⟩
    have hne_xy : s(u, w) ≠ s(x, y) := fun h => hnot_fp ⟨hadj.ne, Or.inr h⟩
    have hch_uw : s(u, w) ∈ chords H X par := by
      simp only [chords, IsChord, mem_filter, mem_univ, true_and]
      refine ⟨(SimpleGraph.mem_edgeSet H).2 hadj, ?_, hnot_fe⟩
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hu_root
      · exact hw_root
    have hW_mem : ∀ z ∈ s(u, w), z ∈ wStar H X par J := by
      intro z hz
      simp only [wStar, mem_filter, mem_univ, true_and]
      refine ⟨s(u, w), hch_uw, ?_, hz⟩
      intro q hq
      rcases Sym2.mem_iff.1 hq with rfl | rfl
      · exact hPmemJ u (List.getElem_mem ha)
      · exact hPmemJ w (List.getElem_mem hb)
    -- At least one of `u, w` lies outside `{x, y}`.
    by_cases hu_xy : u ∈ ({x, y} : Finset V)
    · have hw_nxy : w ∉ ({x, y} : Finset V) := by
        intro hw_xy
        apply hne_xy
        simp only [mem_insert, mem_singleton] at hu_xy hw_xy
        rcases hu_xy with hux | huy <;> rcases hw_xy with hwx | hwy
        · exact absurd (hux.trans hwx.symm) hadj.ne
        · rw [hux, hwy]
        · rw [huy, hwx, Sym2.eq_swap]
        · exact absurd (huy.trans hwy.symm) hadj.ne
      exact pes_alpha_ge_one_of_mem_wStar hw_arm
        (mem_sdiff.2 ⟨hW_mem w (Sym2.mem_mk_right u w), hw_nxy⟩)
    · exact pes_alpha_ge_one_of_mem_wStar hu_arm
        (mem_sdiff.2 ⟨hW_mem u (Sym2.mem_mk_left u w), hu_xy⟩)

/-- **Piece 2 (graph-theoretic necessity for (S11)):** On a surviving single-crossing path `Γ`
for chord `e = s(x, y)`, every `Nodup` `H`-chain `c` in `J.erase v_{h-1}` from `v_h` to `z ∈ D_h`
must contain a vertex of `wStar H X par J \ {x, y}` (`proof/sparse.md:169`). -/
private lemma pes_deletion_path_touches_wStar {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {x y : V} (hxy : (x, y) ∈ chordPairs H X par)
    (htr : treeRoot H X par x ≠ treeRoot H X par y)
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord J (treeRoot H X par x) (treeRoot H X par y))
    (hΓv : opVerts (treeRoot H X par x) Γ = pes_candVerts H X par x y)
    (hiJ : treeRoot H X par x ∈ J)
    {h : ℕ} (hh : h < Γ.length) {c : List V} (hcnd : c.Nodup) (hcch : c.IsChain H.Adj)
    (hcmem : ∀ w ∈ c, w ∈ J)
    (hchead : c.head? = some ((opVerts (treeRoot H X par x) Γ)[h + 1]'(by simp [opVerts]; omega)))
    (hc_avoid : ((opVerts (treeRoot H X par x) Γ)[h]'(by simp [opVerts]; omega)) ∉ c)
    {z : V} (hclast : c.getLast? = some z) (hzD : z ∈ J \ (Γ[h]'hh).1) :
    ∃ w ∈ c, w ∈ wStar H X par J \ {x, y} := by
  classical
  set i := treeRoot H X par x
  set P := opVerts i Γ
  obtain ⟨-, -, -, -, -, hsteps⟩ := pes_opathsN_spec hord (J.card + 1) J i _ hiJ Γ hΓ
  obtain ⟨-, hPnd, -, hPchF, -, -, hPfin, -, -⟩ := pes_candVerts_spec hpar hxy htr
  rw [← hΓv] at hPnd hPchF hPfin
  have hProoted : ∀ w ∈ c, Rooted H X w := by
    have hv_root : Rooted H X (P[h + 1]'(by simp [P, opVerts]; omega)) := by
      have hv_arm : P[h + 1]'(by simp [P, opVerts]; omega) ∈ armSet H X par x ∪ armSet H X par y := by
        rw [← hPfin]; exact List.mem_toFinset.2 (List.getElem_mem _)
      obtain ⟨-, hxr, hyr⟩ := SCArms.N.a7_unus_chordPair hxy
      rcases mem_union.1 hv_arm with hm | hm
      · rw [← pes_fdArm_toFinset_eq_armSet] at hm
        exact ((SCForest.N.fd_arm_spec hpar (depth H X x) x hxr rfl).2.2.2.2.2 _
          (List.mem_toFinset.1 hm)).1
      · rw [← pes_fdArm_toFinset_eq_armSet] at hm
        exact ((SCForest.N.fd_arm_spec hpar (depth H X y) y hyr rfl).2.2.2.2.2 _
          (List.mem_toFinset.1 hm)).1
    have hwalk : ∀ (L : List V), L.IsChain H.Adj → ∀ a, L.head? = some a → Rooted H X a →
        ∀ v ∈ L, Rooted H X v := by
      intro L
      induction L with
      | nil => intro _ _ h; simp at h
      | cons a L ih =>
        intro hL a' ha' har v hv
        simp only [List.head?_cons, Option.some.injEq] at ha'
        subst ha'
        rcases List.mem_cons.1 hv with rfl | hv
        · exact har
        · cases L with
          | nil => simp at hv
          | cons b L =>
            have h1 := List.isChain_cons_cons.1 hL
            exact ih h1.2 b rfl (SCForest.N.fd_rooted_of_adj har h1.1.symm) v hv
    exact hwalk c hcch _ hchead hv_root
  -- Helper: any edge `H.Adj a b` with `a, b ∈ J` rooted and `¬ (pes_FPlus par x y).Adj a b`
  -- puts at least one of `a, b` into `wStar \ {x, y}` (and specifically `b` if `b ∉ {x, y}`).
  have hedge_wStar : ∀ {a b : V}, a ∈ J → b ∈ J → Rooted H X a → Rooted H X b →
      H.Adj a b → ¬ (pes_FPlus par x y).Adj a b →
      (a ∈ wStar H X par J \ {x, y} ∨ b ∈ wStar H X par J \ {x, y}) ∧
        (b ∉ ({x, y} : Finset V) → b ∈ wStar H X par J \ {x, y}) := by
    intro a b haJ hbJ har hbr hadj hnf
    have hnot_fe : ¬ IsForestEdge par s(a, b) := fun hf => hnf ⟨hadj.ne, Or.inl hf⟩
    have hne_xy : s(a, b) ≠ s(x, y) := fun h => hnf ⟨hadj.ne, Or.inr h⟩
    have hch_ab : s(a, b) ∈ chords H X par := by
      simp only [chords, IsChord, mem_filter, mem_univ, true_and]
      refine ⟨(SimpleGraph.mem_edgeSet H).2 hadj, ?_, hnot_fe⟩
      intro q hq; rcases Sym2.mem_iff.1 hq with rfl | rfl <;> assumption
    have haW : a ∈ wStar H X par J := by
      simp only [wStar, mem_filter, mem_univ, true_and]
      exact ⟨s(a, b), hch_ab, fun q hq => by rcases Sym2.mem_iff.1 hq with rfl | rfl <;> assumption,
        Sym2.mem_mk_left a b⟩
    have hbW : b ∈ wStar H X par J := by
      simp only [wStar, mem_filter, mem_univ, true_and]
      exact ⟨s(a, b), hch_ab, fun q hq => by rcases Sym2.mem_iff.1 hq with rfl | rfl <;> assumption,
        Sym2.mem_mk_right a b⟩
    refine ⟨?_, fun hb_nxy => mem_sdiff.2 ⟨hbW, hb_nxy⟩⟩
    by_cases ha_xy : a ∈ ({x, y} : Finset V)
    · right
      refine mem_sdiff.2 ⟨hbW, fun hb_xy => hne_xy ?_⟩
      simp only [mem_insert, mem_singleton] at ha_xy hb_xy
      rcases ha_xy with hax | hay <;> rcases hb_xy with hbx | hby
      · exact absurd (hax.trans hbx.symm) hadj.ne
      · rw [hax, hby]
      · rw [hay, hbx, Sym2.eq_swap]
      · exact absurd (hay.trans hby.symm) hadj.ne
    · left; exact mem_sdiff.2 ⟨haW, ha_xy⟩
  -- Case 1: `c` traverses some edge outside `F⁺`.
  by_cases hcF : c.IsChain (pes_FPlus par x y).Adj
  · -- Case 2: every edge of `c` lies in `F⁺`. Use deletion characterization for `z ∈ J \ T_h`.
    obtain ⟨-, -, hdel⟩ := hsteps h hh
    rcases hdel z hzD with ⟨a, ha, rfl⟩ | ⟨a, ha, hadj_az, hz_notP⟩
    · -- `z = P[a]` with `a ≤ h`. Build the `F⁺`-path `Q = ((P.drop a).take (h + 2 - a)).reverse`
      -- from `P[h+1]` to `P[a]`, which contains `P[h]`.
      have hQ_len : ((P.drop a).take (h + 2 - a)).length = h + 2 - a :=
        List.length_take_of_le (by rw [List.length_drop]; simp [P, opVerts]; omega)
      set Q := ((P.drop a).take (h + 2 - a)).reverse
      have hQnd : Q.Nodup := List.nodup_reverse.2 hPnd.drop.take
      have hQch : Q.IsChain (pes_FPlus par x y).Adj :=
        List.isChain_reverse.2 (((hPchF.drop a).take _).imp fun _ _ h => h.symm)
      have hQhead : Q.head? = some (P[h + 1]'(by simp [P, opVerts]; omega)) := by
        rw [List.head?_reverse, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 1
        simp [hQ_len, show a + (h + 2 - a - 1) = h + 1 by omega]
      have hQlast : Q.getLast? = some (P[a]'(by simp [P, opVerts]; omega)) := by
        rw [List.getLast?_reverse, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 1; simp
      have hcQ : c = Q := pes_fplus_path_unique hpar htr c Q hcnd hQnd hcF hQch _ _
        hchead hQhead hclast hQlast
      have hPh_in_Q : P[h]'(by simp [P, opVerts]; omega) ∈ Q := by
        rw [List.mem_reverse]
        have hidx : h - a < ((P.drop a).take (h + 2 - a)).length := by omega
        have hget : ((P.drop a).take (h + 2 - a))[h - a]'hidx =
            P[h]'(by simp [P, opVerts]; omega) := by
          simp [show a + (h - a) = h by omega]
        rw [← hget]
        exact List.getElem_mem hidx
      exact absurd (hcQ ▸ hPh_in_Q) hc_avoid
    · -- `z ∉ P` and `H.Adj P[a] z` with `a ≤ h`.
      have hz_in_c : z ∈ c := List.mem_of_getLast? hclast
      have hz_not_xy : z ∉ ({x, y} : Finset V) := by
        intro hzxy
        apply hz_notP
        have h1 : z ∈ armSet H X par x ∪ armSet H X par y := by
          simp only [mem_insert, mem_singleton] at hzxy
          rcases hzxy with hzx | hzy
          · rw [hzx]; exact mem_union_left _ (SCArms.N.a7_unus_mem_armSet_self x)
          · rw [hzy]; exact mem_union_right _ (SCArms.N.a7_unus_mem_armSet_self y)
        rw [← hPfin] at h1
        exact List.mem_toFinset.1 h1
      by_cases haz_fp : (pes_FPlus par x y).Adj (P[a]'(by simp [P, opVerts]; omega)) z
      · -- `s(P[a], z) ∈ F⁺`, so `Q = ((P.drop a).take (h + 2 - a)).reverse ++ [z]` is a `Nodup` `F⁺`-path
        -- from `P[h+1]` to `z` containing `P[h]`, contradicting `c = Q` and `P[h] ∉ c`.
        exfalso
        have hQ0_len : ((P.drop a).take (h + 2 - a)).length = h + 2 - a :=
          List.length_take_of_le (by rw [List.length_drop]; simp [P, opVerts]; omega)
        set Q0 := ((P.drop a).take (h + 2 - a)).reverse
        set Q := Q0 ++ [z]
        have hz_notQ0 : z ∉ Q0 := fun hz0 =>
          hz_notP (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.1 hz0)))
        have hQnd : Q.Nodup :=
          List.nodup_append.2 ⟨List.nodup_reverse.2 hPnd.drop.take, List.nodup_singleton z,
            fun w hw1 u hu2 heq => by
              subst heq
              rw [List.mem_singleton.1 hu2] at hw1
              exact hz_notQ0 hw1⟩
        have hQ0_last : Q0.getLast? = some (P[a]'(by simp [P, opVerts]; omega)) := by
          rw [List.getLast?_reverse, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          congr 1; simp
        have hQch : Q.IsChain (pes_FPlus par x y).Adj := by
          rw [List.isChain_append]
          refine ⟨List.isChain_reverse.2 (((hPchF.drop a).take _).imp fun _ _ h => h.symm),
            List.isChain_singleton _, ?_⟩
          intro b₁ hb₁ b₂ hb₂
          rw [hQ0_last] at hb₁
          have hb1_eq : b₁ = P[a]'(by simp [P, opVerts]; omega) :=
            (Option.mem_some_iff.1 hb₁).symm
          have hb2_eq : b₂ = z := (Option.mem_some_iff.1 (by simpa using hb₂)).symm
          rw [hb1_eq, hb2_eq]
          exact haz_fp
        have hQ0_ne : Q0 ≠ [] := by intro he; rw [he] at hQ0_last; simp at hQ0_last
        have hQhead : Q.head? = some (P[h + 1]'(by simp [P, opVerts]; omega)) := by
          rw [List.head?_append_of_ne_nil _ hQ0_ne, List.head?_reverse, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega)]
          congr 1
          simp [hQ0_len, show a + (h + 2 - a - 1) = h + 1 by omega]
        have hQlast : Q.getLast? = some z := List.getLast?_concat
        have hcQ : c = Q := pes_fplus_path_unique hpar htr c Q hcnd hQnd hcF hQch _ _
          hchead hQhead hclast hQlast
        have hPh_in_Q : P[h]'(by simp [P, opVerts]; omega) ∈ Q := by
          apply List.mem_append_left
          rw [List.mem_reverse]
          have hidx : h - a < ((P.drop a).take (h + 2 - a)).length := by omega
          have hget : ((P.drop a).take (h + 2 - a))[h - a]'hidx =
              P[h]'(by simp [P, opVerts]; omega) := by
            simp [show a + (h - a) = h by omega]
          rw [← hget]
          exact List.getElem_mem hidx
        exact hc_avoid (hcQ ▸ hPh_in_Q)
      · -- `s(P[a], z) ∉ F⁺`, so `z ∈ wStar \ {x, y}` directly!
        have hPaJ : P[a]'(by simp [P, opVerts]; omega) ∈ J := by
          obtain ⟨-, -, -, hmemP, -, -⟩ := pes_opathsN_spec hord (J.card + 1) J i _ hiJ Γ hΓ
          exact hmemP _ (List.getElem_mem _)
        have hPar : Rooted H X (P[a]'(by simp [P, opVerts]; omega)) :=
          SCForest.N.fd_rooted_of_adj (hProoted z hz_in_c) hadj_az
        exact ⟨z, hz_in_c, (hedge_wStar hPaJ (hcmem z hz_in_c) hPar (hProoted z hz_in_c)
          hadj_az haz_fp).2 hz_not_xy⟩
  · -- `¬ c.IsChain (pes_FPlus par x y).Adj`: find an edge of `c` outside `F⁺`.
    rw [List.isChain_iff_getElem] at hcF hcch
    push Not at hcF
    obtain ⟨m, hm, hnf⟩ := hcF
    have hadj := hcch m hm
    have hm1 : m < c.length := by omega
    have h1 := (hedge_wStar (hcmem _ (List.getElem_mem hm1)) (hcmem _ (List.getElem_mem hm))
      (hProoted _ (List.getElem_mem hm1)) (hProoted _ (List.getElem_mem hm)) hadj hnf).1
    rcases h1 with h | h
    · exact ⟨c[m]'hm1, List.getElem_mem hm1, h⟩
    · exact ⟨c[m + 1]'hm, List.getElem_mem hm, h⟩

end part2

/-! ## Part 3: (S12) Powered angle deletion bound -/

section part3

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pes_sdiff_erase_comm (R D : Finset V) (u : V) :
    (R \ D).erase u = (R.erase u) \ D := by
  ext x
  simp only [mem_erase, mem_sdiff]
  tauto

private lemma pes_kids_sdiff (D : Finset V) :
    ∀ (l : List V) (R : Finset V),
      SCGen.kids (R \ D) l = (SCGen.kids R l).map (fun p => (p.1 \ D, p.2))
  | [], _ => rfl
  | u :: l, R => by
    simp only [SCGen.kids, List.map_cons, pes_sdiff_erase_comm, pes_kids_sdiff D l (R.erase u)]

private lemma pes_opState_card_add_len {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (γ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p γ = some q → q.1.card + γ.length ≤ p.1.card
  | [], p, q, _, h => by
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h; simp
  | k :: γ, p, q, hp, h => by
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hord_sub : ∀ x ∈ ord p.1 p.2, x ∈ p.1.erase p.2 := fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx
        exact mem_erase.2 ⟨this.2.1, this.1⟩
      obtain ⟨hp'2, hp'1, -, -⟩ := pes_kids_spec (ord p.1 p.2) (p.1.erase p.2) p'
        (hord p.1 p.2).1 hord_sub hmem
      have ih := pes_opState_card_add_len hord γ p' q hp'2 h
      have hc : p'.1.card + 1 ≤ p.1.card := by
        have h1 := card_le_card hp'1
        rw [card_erase_of_mem hp] at h1
        have hpos := card_pos.2 ⟨p.2, hp⟩
        omega
      simp only [List.length_cons]
      omega

private lemma pes_opState_prefix_some {ord : Finset V → V → List V} {d : ℕ} :
    ∀ {τ σ : List (Fin d)}, τ <+: σ → ∀ (p q : Finset V × V),
      SCGen.opState ord p σ = some q → ∃ r, SCGen.opState ord p τ = some r
  | [], _, _, p, _, _ => ⟨p, rfl⟩
  | k :: τ, [], hpre, _, _, _ => by simp at hpre
  | k :: τ, k' :: σ, hpre, p, q, h => by
    obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.1 hpre
    simp only [SCGen.opState] at h ⊢
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      exact pes_opState_prefix_some hpre' p' q h

/-- Interpolated angle recursion with fuel `n` (`proof/sparse.md:158`). -/
private def pes_yRec (H : SimpleGraph V) [DecidableRel H.Adj] (act : V → ℝ)
    (ord : Finset V → V → List V) {d : ℕ} (R₁ D : Finset V) (v : V) :
    ℕ → List (Fin d) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, γ, t =>
    match SCGen.opState ord (R₁, v) γ with
    | none => 0
    | some (S, u) =>
      if u ∈ D then t * am_ang (SCGen.vacf H act S u)
      else CriticalCounting.angF (act u) (fun k => pes_yRec H act ord R₁ D v n (γ ++ [k]) t)

/-- Time-derivative of `pes_yRec`. -/
private def pes_dyRec (H : SimpleGraph V) [DecidableRel H.Adj] (act : V → ℝ)
    (ord : Finset V → V → List V) {d : ℕ} (R₁ D : Finset V) (v : V) :
    ℕ → List (Fin d) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, γ, t =>
    match SCGen.opState ord (R₁, v) γ with
    | none => 0
    | some (S, u) =>
      if u ∈ D then am_ang (SCGen.vacf H act S u)
      else
        let z : Fin d → ℝ := fun k => pes_yRec H act ord R₁ D v n (γ ++ [k]) t
        let dz : Fin d → ℝ := fun k => pes_dyRec H act ord R₁ D v n (γ ++ [k]) t
        let P := Real.sqrt (act u) * ∏ k, (Real.cosh (z k))⁻¹
        (Real.sqrt (1 + P ^ 2))⁻¹ * (P * (-∑ k, Real.tanh (z k) * dz k))

private lemma pes_yRec_one {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hdeg : ∀ u, H.degree u ≤ d + 1) {act : V → ℝ} (hact0 : ∀ u, 0 ≤ act u)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {R₁ D : Finset V} {v : V} (hv : v ∈ R₁) (hroot : (ord R₁ v).length ≤ d) :
    ∀ (n : ℕ) (γ : List (Fin d)),
      (∀ p, SCGen.opState ord (R₁, v) γ = some p → p.1.card < n) →
      pes_yRec H act ord R₁ D v n γ 1 =
        match SCGen.opState ord (R₁, v) γ with
        | none => 0
        | some (S, u) => am_ang (SCGen.vacf H act S u)
  | 0, γ, hlt => by
    cases hst : SCGen.opState ord (R₁, v) γ with
    | none => rfl
    | some p => exact absurd (hlt p hst) (Nat.not_lt_zero _)
  | n + 1, γ, hlt => by
    unfold pes_yRec
    cases hst : SCGen.opState ord (R₁, v) γ with
    | none => rfl
    | some p =>
      rcases p with ⟨S, u⟩
      simp only
      by_cases huD : u ∈ D
      · simp [huD]
      · rw [if_neg huD]
        obtain ⟨huS, -⟩ := SCGen.opState_inv hord γ (R₁, v) (S, u) hv hst
        have hchild_lt : ∀ (k : Fin d) (q : Finset V × V),
            SCGen.opState ord (R₁, v) (γ ++ [k]) = some q → q.1.card < n := by
          intro k q hq
          rw [SCGen.opState_append, hst, Option.bind_some] at hq
          have hmem : q ∈ SCGen.kids (S.erase u) (ord S u) := List.mem_of_getElem? hq
          have hsub : q.1 ⊆ S.erase u := (SCGen.mem_kids hmem).1
          have hc1 := card_le_card hsub
          rw [card_erase_of_mem huS] at hc1
          have hpos := card_pos.2 ⟨u, huS⟩
          have hSn := hlt (S, u) hst
          omega
        have hchild_eq : ∀ k : Fin d,
            pes_yRec H act ord R₁ D v n (γ ++ [k]) 1 =
              am_ang (SCGen.opZ H act ord R₁ v (γ ++ [k])) := by
          intro k
          rw [pes_yRec_one hdeg hact0 hord hv hroot n (γ ++ [k]) (hchild_lt k)]
          unfold SCGen.opZ
          cases SCGen.opState ord (R₁, v) (γ ++ [k]) with
          | none => exact am_ang_one.symm
          | some q => rfl
        simp_rw [hchild_eq]
        have hrec := SCGen.opZ_recur act hact0 hord R₁ hv γ
          (SCGen.opState_len_le hord hdeg R₁ v hroot γ)
        have hact_eq : SCGen.opAct act ord R₁ v γ = act u := by
          unfold SCGen.opAct; rw [hst]
        have hz_eq : SCGen.opZ H act ord R₁ v γ = SCGen.vacf H act S u := by
          unfold SCGen.opZ; rw [hst]
        rw [hact_eq, hz_eq] at hrec
        have hzb : ∀ k : Fin d, 0 < SCGen.opZ H act ord R₁ v (γ ++ [k]) ∧
            SCGen.opZ H act ord R₁ v (γ ++ [k]) ≤ 1 := by
          intro k
          unfold SCGen.opZ
          cases SCGen.opState ord (R₁, v) (γ ++ [k]) with
          | none => exact ⟨one_pos, le_rfl⟩
          | some q =>
            have hZ1 : 0 < SCGen.Zf H act q.1 := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 q.1)
            have hZ2 : 0 < SCGen.Zf H act (q.1.erase q.2) :=
              lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 (q.1.erase q.2))
            refine ⟨div_pos hZ2 hZ1, ?_⟩
            unfold SCGen.vacf
            rw [div_le_one hZ1]
            unfold SCGen.Zf
            refine sum_le_sum_of_subset_of_nonneg (fun I hI => ?_)
              (fun I _ _ => prod_nonneg fun w _ => hact0 w)
            rw [SCGen.op_mem_indepSets] at hI ⊢
            exact ⟨hI.1.trans (erase_subset _ _), hI.2⟩
        exact SCAng.angF_ang (hact0 u) (fun k => SCGen.opZ H act ord R₁ v (γ ++ [k]))
          (fun k => (hzb k).1) (fun k => (hzb k).2) hrec

private lemma pes_yRec_zero {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hdeg : ∀ u, H.degree u ≤ d + 1) {act : V → ℝ} (hact0 : ∀ u, 0 ≤ act u)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {R₁ D : Finset V} {v : V} (hv : v ∈ R₁) (hroot : (ord R₁ v).length ≤ d) :
    ∀ (n : ℕ) (γ : List (Fin d)),
      (∀ p, SCGen.opState ord (R₁, v) γ = some p → p.1.card < n) →
      pes_yRec H act ord R₁ D v n γ 0 =
        match SCGen.opState ord (R₁, v) γ with
        | none => 0
        | some (S, u) => am_ang (SCGen.vacf H act (S \ D) u)
  | 0, γ, hlt => by
    cases hst : SCGen.opState ord (R₁, v) γ with
    | none => rfl
    | some p => exact absurd (hlt p hst) (Nat.not_lt_zero _)
  | n + 1, γ, hlt => by
    unfold pes_yRec
    cases hst : SCGen.opState ord (R₁, v) γ with
    | none => rfl
    | some p =>
      rcases p with ⟨S, u⟩
      simp only
      by_cases huD : u ∈ D
      · rw [if_pos huD, zero_mul]
        have hu_not : u ∉ S \ D := fun h => (mem_sdiff.1 h).2 huD
        have hZ : 0 < SCGen.Zf H act (S \ D) :=
          lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 (S \ D))
        unfold SCGen.vacf
        rw [erase_eq_of_notMem hu_not, div_self hZ.ne', am_ang_one]
      · rw [if_neg huD]
        obtain ⟨huS, -⟩ := SCGen.opState_inv hord γ (R₁, v) (S, u) hv hst
        have huSD : u ∈ S \ D := mem_sdiff.2 ⟨huS, huD⟩
        have hchild_lt : ∀ (k : Fin d) (q : Finset V × V),
            SCGen.opState ord (R₁, v) (γ ++ [k]) = some q → q.1.card < n := by
          intro k q hq
          rw [SCGen.opState_append, hst, Option.bind_some] at hq
          have hmem : q ∈ SCGen.kids (S.erase u) (ord S u) := List.mem_of_getElem? hq
          have hc1 := card_le_card (SCGen.mem_kids hmem).1
          rw [card_erase_of_mem huS] at hc1
          have hpos := card_pos.2 ⟨u, huS⟩
          have hSn := hlt (S, u) hst
          omega
        set zc : Fin d → ℝ := fun k =>
          match SCGen.opState ord (R₁, v) (γ ++ [k]) with
          | none => 1
          | some q => SCGen.vacf H act (q.1 \ D) q.2
        have hchild_eq : ∀ k : Fin d,
            pes_yRec H act ord R₁ D v n (γ ++ [k]) 0 = am_ang (zc k) := by
          intro k
          rw [pes_yRec_zero hdeg hact0 hord hv hroot n (γ ++ [k]) (hchild_lt k)]
          dsimp only [zc]
          cases SCGen.opState ord (R₁, v) (γ ++ [k]) with
          | none => exact am_ang_one.symm
          | some q => rfl
        simp_rw [hchild_eq]
        -- Show `1 / vacf (S \ D) u = 1 + act u * ∏ k, zc k`.
        have hdel_eq : ((S \ D).erase u) \ (ord S u).toFinset = delN H (S \ D) u := by
          ext w
          have h := (hord S u).2 w
          simp only [mem_sdiff, mem_erase, List.mem_toFinset, h, delN, mem_filter]
          tauto
        have hZ : ∀ R ⊆ S \ D, SCGen.Zf H act R ≠ 0 := fun R _ =>
          (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 R)).ne'
        have hrec := SCGen.op_rec (G := H) act huSD (ord S u) hdel_eq hZ
        have hlen_le : (ord S u).length ≤ d := SCGen.opState_len_le hord hdeg R₁ v hroot γ (S, u) hst
        have hprod_eq : ∏ k : Fin d, zc k =
            ((SCGen.kids ((S \ D).erase u) (ord S u)).map (fun q => SCGen.vacf H act q.1 q.2)).prod := by
          rw [pes_sdiff_erase_comm, pes_kids_sdiff, List.map_map]
          have hzc_eq : ∀ k : Fin d, zc k =
              (((SCGen.kids (S.erase u) (ord S u))[(k : ℕ)]?).map
                (fun q : Finset V × V => SCGen.vacf H act (q.1 \ D) q.2)).getD 1 := by
            intro k
            dsimp only [zc]
            rw [SCGen.opState_append, hst, Option.bind_some]
            cases (SCGen.kids (S.erase u) (ord S u))[(k : ℕ)]? <;> rfl
          simp_rw [hzc_eq]
          exact SCGen.prod_fin_pad (g := fun q : Finset V × V => SCGen.vacf H act (q.1 \ D) q.2)
            (L := SCGen.kids (S.erase u) (ord S u)) (by rw [SCGen.length_kids]; exact hlen_le)
        rw [← hprod_eq] at hrec
        have hzb : ∀ k : Fin d, 0 < zc k ∧ zc k ≤ 1 := by
          intro k
          dsimp only [zc]
          cases SCGen.opState ord (R₁, v) (γ ++ [k]) with
          | none => exact ⟨one_pos, le_rfl⟩
          | some q =>
            have hZ1 : 0 < SCGen.Zf H act (q.1 \ D) :=
              lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 (q.1 \ D))
            have hZ2 : 0 < SCGen.Zf H act ((q.1 \ D).erase q.2) :=
              lt_of_lt_of_le one_pos (SCGen.one_le_Zf hact0 ((q.1 \ D).erase q.2))
            refine ⟨div_pos hZ2 hZ1, ?_⟩
            unfold SCGen.vacf
            rw [div_le_one hZ1]
            unfold SCGen.Zf
            refine sum_le_sum_of_subset_of_nonneg (fun I hI => ?_)
              (fun I _ _ => prod_nonneg fun w _ => hact0 w)
            rw [SCGen.op_mem_indepSets] at hI ⊢
            exact ⟨hI.1.trans (erase_subset _ _), hI.2⟩
        exact SCAng.angF_ang (hact0 u) zc (fun k => (hzb k).1) (fun k => (hzb k).2) hrec

private lemma pes_yRec_bounds {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    {act : V → ℝ} (hact0 : ∀ u, 0 ≤ act u) (hact1 : ∀ u, act u ≤ lamc d)
    (ord : Finset V → V → List V) (R₁ D : Finset V) (v : V)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ (n : ℕ) (γ : List (Fin d)),
      0 ≤ pes_yRec H act ord R₁ D v n γ t ∧ pes_yRec H act ord R₁ D v n γ t ≤ am_A0 d
  | 0, _ => ⟨le_rfl, (cs_A0_pos hd).le⟩
  | n + 1, γ => by
    unfold pes_yRec
    cases SCGen.opState ord (R₁, v) γ with
    | none => exact ⟨le_rfl, (cs_A0_pos hd).le⟩
    | some p =>
      rcases p with ⟨S, u⟩
      simp only
      by_cases huD : u ∈ D
      · rw [if_pos huD]
        have hv1 := (SCGen.vacf_bounds (G := H) hact0 hact1 S u).1
        have ha0 : 0 ≤ am_ang (SCGen.vacf H act S u) := am_ang_nonneg _
        have haA : am_ang (SCGen.vacf H act S u) ≤ am_A0 d := am_ang_le hd hv1
        exact ⟨mul_nonneg ht0 ha0, by nlinarith⟩
      · rw [if_neg huD]
        exact ⟨CriticalCounting.angF_nonneg _ _,
          SCAng.angF_le_A0 (hact0 u) (hact1 u) _⟩

/-- Generalized 1D chain rule for `t ↦ CriticalCounting.angF lam (fun k => f k t)`. -/
private lemma pes_hasDerivAt_angF_comp {k : ℕ} (lam : ℝ) (f f' : Fin k → ℝ → ℝ) (t : ℝ)
    (hf : ∀ i, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun r => CriticalCounting.angF lam (fun i => f i r))
      ((Real.sqrt (1 + (Real.sqrt lam * ∏ i, (Real.cosh (f i t))⁻¹) ^ 2))⁻¹ *
        ((Real.sqrt lam * ∏ i, (Real.cosh (f i t))⁻¹) *
          (-∑ i, Real.tanh (f i t) * f' i t))) t := by
  have hlog : ∀ i ∈ (univ : Finset (Fin k)),
      HasDerivAt (fun r => Real.log (Real.cosh (f i r)))
        (Real.sinh (f i t) * f' i t / Real.cosh (f i t)) t := fun i _ =>
    ((hf i).cosh).log (Real.cosh_pos _).ne'
  have hneg : HasDerivAt (fun r => -∑ i, Real.log (Real.cosh (f i r)))
      (-∑ i, Real.sinh (f i t) * f' i t / Real.cosh (f i t)) t :=
    (HasDerivAt.fun_sum hlog).neg
  have hS : HasDerivAt (fun r => ∏ i, (Real.cosh (f i r))⁻¹)
      ((∏ i, (Real.cosh (f i t))⁻¹) * (-∑ i, Real.tanh (f i t) * f' i t)) t := by
    have e1 : (fun r => ∏ i, (Real.cosh (f i r))⁻¹) =
        fun r => Real.exp (-∑ i, Real.log (Real.cosh (f i r))) := by
      funext r; exact CriticalCounting.prod_sech_eq_exp (fun i => f i r)
    rw [e1]
    convert hneg.exp using 1
    rw [CriticalCounting.prod_sech_eq_exp (fun i => f i t)]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [Real.tanh_eq_sinh_div_cosh]; ring
  have h := (hS.const_mul (Real.sqrt lam)).arsinh
  unfold CriticalCounting.angF
  convert h using 1
  rw [smul_eq_mul]
  ring

private lemma pes_hasDerivAt_yRec (H : SimpleGraph V) [DecidableRel H.Adj] (act : V → ℝ)
    (ord : Finset V → V → List V) {d : ℕ} (R₁ D : Finset V) (v : V) :
    ∀ (n : ℕ) (γ : List (Fin d)) (t : ℝ),
      HasDerivAt (fun r => pes_yRec H act ord R₁ D v n γ r)
        (pes_dyRec H act ord R₁ D v n γ t) t
  | 0, _, t => hasDerivAt_const t 0
  | n + 1, γ, t => by
    unfold pes_yRec pes_dyRec
    cases hst : SCGen.opState ord (R₁, v) γ with
    | none => exact hasDerivAt_const t 0
    | some p =>
      rcases p with ⟨S, u⟩
      simp only
      by_cases huD : u ∈ D
      · simp only [if_pos huD]
        simpa using (hasDerivAt_id t).mul_const (am_ang (SCGen.vacf H act S u))
      · simp only [if_neg huD]
        exact pes_hasDerivAt_angF_comp (act u)
          (fun k r => pes_yRec H act ord R₁ D v n (γ ++ [k]) r)
          (fun k r => pes_dyRec H act ord R₁ D v n (γ ++ [k]) r)
          t (fun k => pes_hasDerivAt_yRec H act ord R₁ D v n (γ ++ [k]) t)

private lemma pes_tanh_sq_le_pMax {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (hy0 : 0 ≤ y) (hyA : y ≤ am_A0 d) :
    Real.tanh y ^ 2 ≤ pes_pMax d := by
  have hlam := lamc_pos hd
  have hmono : Monotone Real.tanh := monotone_of_deriv_nonneg
    (fun x => (am_hasDerivAt_tanh x).differentiableAt)
    (fun x => by rw [(am_hasDerivAt_tanh x).deriv]; positivity)
  have hty0 : 0 ≤ Real.tanh y := cs_tanh_nonneg hy0
  have htyA : Real.tanh y ≤ Real.tanh (am_A0 d) := hmono hyA
  have hA0 : Real.tanh (am_A0 d) ^ 2 = pes_pMax d := by
    unfold am_A0 pes_pMax
    rw [Real.tanh_arsinh, div_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt (by positivity)]
  rw [← hA0]
  exact pow_le_pow_left₀ hty0 htyA 2

private lemma pes_sqrt_parentOcc_eq {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {z : Fin d → ℝ}
    (_hz : ∀ k, 0 ≤ z k) :
    let P := Real.sqrt lam * ∏ k, (Real.cosh (z k))⁻¹
    (Real.sqrt (1 + P ^ 2))⁻¹ * P = Real.sqrt (parentOcc lam (fun k => Real.tanh (z k) ^ 2)) := by
  intro P
  have hP0 : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _)
    (prod_nonneg fun k _ => (inv_pos.2 (Real.cosh_pos _)).le)
  have hLHS0 : 0 ≤ (Real.sqrt (1 + P ^ 2))⁻¹ * P := by positivity
  have hU : ∏ k, (1 - Real.tanh (z k) ^ 2)⁻¹ = ((∏ k, (Real.cosh (z k))⁻¹) ^ 2)⁻¹ := by
    rw [← prod_pow, ← prod_inv_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [CriticalCounting.one_sub_tanh_sq]
  have hP2 : P ^ 2 = lam * (∏ k, (1 - Real.tanh (z k) ^ 2)⁻¹)⁻¹ := by
    dsimp only [P]
    rw [mul_pow, Real.sq_sqrt hlam, hU, inv_inv]
  have hUpos : 0 < ∏ k, (1 - Real.tanh (z k) ^ 2)⁻¹ :=
    prod_pos fun k _ => inv_pos.2 (by rw [CriticalCounting.one_sub_tanh_sq]; positivity)
  have hpar0 : 0 ≤ parentOcc lam (fun k => Real.tanh (z k) ^ 2) := by
    unfold parentOcc; positivity
  rw [← Real.sqrt_sq hLHS0]
  congr 1
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hP2]
  unfold parentOcc
  have hden : 0 < ∏ k, (1 - Real.tanh (z k) ^ 2)⁻¹ + lam := by linarith
  set U := ∏ k, (1 - Real.tanh (z k) ^ 2)⁻¹
  have h1 : 1 + lam * U⁻¹ = (U + lam) * U⁻¹ := by field_simp [hUpos.ne']
  rw [h1, mul_inv, inv_inv]
  field_simp [hUpos.ne', hden.ne']

/-- The finite prefix-free set of first hits of `D` in `opState ord (R₁, v)`. -/
private def pes_S_hit (ord : Finset V → V → List V) (d : ℕ) (R₁ D : Finset V) (v : V) :
    Finset (List (Fin d)) :=
  haveI := Classical.decPred (fun σ : List (Fin d) =>
    (∃ S u, SCGen.opState ord (R₁, v) σ = some (S, u) ∧ u ∈ D) ∧
    ∀ τ : List (Fin d), τ <+: σ → τ ≠ σ →
      ∀ S' u', SCGen.opState ord (R₁, v) τ = some (S', u') → u' ∉ D)
  ((range (R₁.card + 1)).biUnion (fun k => (univ : Finset (Fin k → Fin d)).image List.ofFn)).filter
    (fun σ =>
      (∃ S u, SCGen.opState ord (R₁, v) σ = some (S, u) ∧ u ∈ D) ∧
      ∀ τ : List (Fin d), τ <+: σ → τ ≠ σ →
        ∀ S' u', SCGen.opState ord (R₁, v) τ = some (S', u') → u' ∉ D)

private lemma pes_mem_S_hit {ord : Finset V → V → List V} {d : ℕ} {R₁ D : Finset V} {v : V}
    {σ : List (Fin d)} :
    σ ∈ pes_S_hit ord d R₁ D v ↔
      σ.length ≤ R₁.card ∧
      (∃ S u, SCGen.opState ord (R₁, v) σ = some (S, u) ∧ u ∈ D) ∧
      (∀ τ : List (Fin d), τ <+: σ → τ ≠ σ →
        ∀ S' u', SCGen.opState ord (R₁, v) τ = some (S', u') → u' ∉ D) := by
  unfold pes_S_hit
  simp only [mem_filter, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, hk, f, rfl⟩, h1, h2⟩
    exact ⟨by simp; omega, h1, h2⟩
  · rintro ⟨hlen, h1, h2⟩
    refine ⟨⟨σ.length, by omega, fun i => σ[i.val]'i.isLt, List.ofFn_getElem⟩, h1, h2⟩

private lemma pes_S_hit_prefixFree (ord : Finset V → V → List V) (d : ℕ) (R₁ D : Finset V) (v : V) :
    SCAng.PrefixFree (pes_S_hit ord d R₁ D v) := by
  intro a ha b hb hab
  by_contra hne
  obtain ⟨-, ⟨S, u, hst, huD⟩, -⟩ := pes_mem_S_hit.1 ha
  obtain ⟨-, -, hmin⟩ := pes_mem_S_hit.1 hb
  exact hmin a hab hne S u hst huD

/-- **(S12), angle form** (`proof/sparse.md:158`): deleting `D` from `R₁` changes `am_ang (vacf R₁ v)`
by at most `am_A0 d * (∑_{σ ∈ S_hit} d^{-|σ|})^{1 - 1/(2 + 2s)}`. -/
private lemma pes_s12_ang {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ u, H.degree u ≤ d + 1) {act : V → ℝ} (hact0 : ∀ u, 0 ≤ act u)
    (hact1 : ∀ u, act u ≤ lamc d) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {R₁ D : Finset V} {v : V} (hv : v ∈ R₁) (hroot : (ord R₁ v).length ≤ d)
    {s : ℝ} (_hs : 0 < s)
    (hpsh : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pes_pMax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - (2 + 2 * s)⁻¹)) :
    |am_ang (SCGen.vacf H act R₁ v) - am_ang (SCGen.vacf H act (R₁ \ D) v)| ≤
      am_A0 d * (∑ σ ∈ pes_S_hit ord d R₁ D v, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹) := by
  set N := R₁.card + 1
  set M := am_A0 d * (∑ σ ∈ pes_S_hit ord d R₁ D v, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹)
  have h1 : pes_yRec H act ord R₁ D v N ([] : List (Fin d)) 1 = am_ang (SCGen.vacf H act R₁ v) := by
    have := pes_yRec_one hdeg hact0 hord (D := D) hv hroot N ([] : List (Fin d)) (fun p hp => by
      simp only [SCGen.opState, Option.some.injEq] at hp; subst hp; dsimp [N]; omega)
    simpa [SCGen.opState] using this
  have h0 : pes_yRec H act ord R₁ D v N ([] : List (Fin d)) 0 = am_ang (SCGen.vacf H act (R₁ \ D) v) := by
    have := pes_yRec_zero hdeg hact0 hord (D := D) hv hroot N ([] : List (Fin d)) (fun p hp => by
      simp only [SCGen.opState, Option.some.injEq] at hp; subst hp; dsimp [N]; omega)
    simpa [SCGen.opState] using this
  rw [← h1, ← h0]
  have hφ : ∀ r, HasDerivAt (fun r => pes_yRec H act ord R₁ D v N ([] : List (Fin d)) r)
      (pes_dyRec H act ord R₁ D v N ([] : List (Fin d)) r) r :=
    fun r => pes_hasDerivAt_yRec H act ord R₁ D v N ([] : List (Fin d)) r
  have hG : ∀ r, HasDerivAt (fun r => r * M) M r :=
    fun r => by simpa using (hasDerivAt_id r).mul_const M
  have hderiv : ∀ t, 0 ≤ t → t ≤ 1 →
      |pes_dyRec H act ord R₁ D v N ([] : List (Fin d)) t| ≤ M := by
    intro t ht0 ht1
    -- Bound `|pes_dyRec ... N [] t| ≤ M` for `t ∈ [0, 1]` via `superMean_le` + `hpsh`.
    set lamTree : List (Fin d) → ℝ := fun γ =>
      match SCGen.opState ord (R₁, v) γ with | some (_, u) => act u | none => 0
    set occTree : List (Fin d) → ℝ := fun γ =>
      Real.tanh (pes_yRec H act ord R₁ D v (N - γ.length) γ t) ^ 2
    set fTree : List (Fin d) → ℝ := fun γ =>
      |pes_dyRec H act ord R₁ D v (N - γ.length) γ t|
    set νTree : List (Fin d) → Fin d → ℝ := fun γ k =>
      (d : ℝ)⁻¹ * SCAng.rowW d lamTree (fun _ => 0) occTree γ k
    have hrows : SCAng.IsHCRows d (pes_pMax d) lamTree (fun _ => 0) occTree := by
      refine ⟨fun γ => ?_, fun γ => ?_, fun _ => le_rfl, fun _ _ => sq_nonneg _, fun γ k => ?_⟩
      · dsimp only [lamTree]; cases SCGen.opState ord (R₁, v) γ <;> [exact le_rfl; exact hact0 _]
      · dsimp only [lamTree]; cases SCGen.opState ord (R₁, v) γ <;> [exact (lamc_pos hd).le; exact hact1 _]
      · have hb := pes_yRec_bounds (H := H) hd hact0 hact1 ord R₁ D v ht0 ht1
          (N - (γ ++ [k]).length) (γ ++ [k])
        exact pes_tanh_sq_le_pMax hd hb.1 hb.2
    have hν0 : ∀ γ k, 0 ≤ νTree γ k := fun γ k =>
      mul_nonneg (by positivity) (SCAng.rowW_nonneg _ _ _ _ _ _)
    have hSR : ∀ σ ∈ pes_S_hit ord d R₁ D v, σ.length ≤ N := fun σ hσ =>
      le_trans (pes_mem_S_hit.1 hσ).1 (Nat.le_succ _)
    have hrow : ∀ γ : List (Fin d), γ.length < N → (∀ σ ∈ pes_S_hit ord d R₁ D v, ¬ σ <+: γ) →
        fTree γ ≤ ∑ k, νTree γ k * fTree (γ ++ [k]) := by
      intro γ hγ hno
      have hsub : N - γ.length = (N - (γ.length + 1)) + 1 := by omega
      change |pes_dyRec H act ord R₁ D v (N - γ.length) γ t| ≤ ∑ k, νTree γ k * fTree (γ ++ [k])
      rw [hsub]
      unfold pes_dyRec
      cases hst : SCGen.opState ord (R₁, v) γ with
      | none =>
        rw [abs_zero]
        exact sum_nonneg fun k _ => mul_nonneg (hν0 γ k) (abs_nonneg _)
      | some p =>
        rcases p with ⟨S, u⟩
        simp only
        have hu_nD : u ∉ D := by
          intro huD
          have hex : ∃ m, ∃ hm : m ≤ γ.length,
              ∃ S' u', SCGen.opState ord (R₁, v) (γ.take m) = some (S', u') ∧ u' ∈ D :=
            ⟨γ.length, le_rfl, S, u, by simpa using hst, huD⟩
          classical
          let m := Nat.find hex
          have hm_spec := Nat.find_spec hex
          obtain ⟨hm_le, S', u', hm_st, hm_uD⟩ := hm_spec
          set σ := γ.take m
          have hσ_len : σ.length = m := List.length_take_of_le hm_le
          have hσ_mem : σ ∈ pes_S_hit ord d R₁ D v := by
            rw [pes_mem_S_hit]
            have hcard := pes_opState_card_add_len hord σ (R₁, v) (S', u') hv hm_st
            have hS'pos : 1 ≤ S'.card := card_pos.2 ⟨u', (SCGen.opState_inv hord σ (R₁, v) (S', u') hv hm_st).1⟩
            refine ⟨by omega, ⟨S', u', hm_st, hm_uD⟩, ?_⟩
            intro τ hτpre hτne S'' u'' hτst hu''D
            have hτlen : τ.length < m := by
              have h1 := List.IsPrefix.length_le hτpre
              have h2 : τ.length ≠ σ.length := fun heq => hτne (List.IsPrefix.eq_of_length hτpre heq)
              omega
            have hτeq : τ = γ.take τ.length := by
              have h1 : τ <+: γ := hτpre.trans (List.take_prefix m γ)
              rw [List.prefix_iff_eq_take] at h1; exact h1
            have hmin := Nat.find_min hex hτlen
            push Not at hmin
            exact hmin (by omega) S'' u'' (hτeq ▸ hτst) hu''D
          exact hno σ hσ_mem (List.take_prefix m γ)
        rw [if_neg hu_nD]
        set z : Fin d → ℝ := fun k => pes_yRec H act ord R₁ D v (N - (γ.length + 1)) (γ ++ [k]) t
        set dz : Fin d → ℝ := fun k => pes_dyRec H act ord R₁ D v (N - (γ.length + 1)) (γ ++ [k]) t
        set P := Real.sqrt (act u) * ∏ k, (Real.cosh (z k))⁻¹
        have hz0 : ∀ k, 0 ≤ z k := fun k =>
          (pes_yRec_bounds hd hact0 hact1 ord R₁ D v ht0 ht1 (N - (γ.length + 1)) (γ ++ [k])).1
        have hPar := pes_sqrt_parentOcc_eq (hact0 u) hz0
        have hPar_eq : (Real.sqrt (1 + P ^ 2))⁻¹ * P =
            Real.sqrt (parentOcc (act u) (fun k => Real.tanh (z k) ^ 2)) := hPar
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have hν_eq : ∀ k : Fin d, νTree γ k =
            Real.sqrt (parentOcc (act u) (fun j => Real.tanh (z j) ^ 2)) * Real.tanh (z k) := by
          intro k
          dsimp only [νTree, SCAng.rowW, SCAng.infW, SCAng.angW, lamTree, occTree]
          rw [hst]
          simp only [mul_zero, Real.exp_zero, neg_zero, mul_one, one_mul, List.length_append,
            List.length_singleton]
          rw [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul,
            Real.sqrt_mul (SCAng.parentOcc_nonneg (hact0 u) (fun j => by
              have := pes_tanh_sq_le_pMax hd (hz0 j)
                (pes_yRec_bounds hd hact0 hact1 ord R₁ D v ht0 ht1 _ _).2
              linarith [pes_pMax_lt_one hd])),
            Real.sqrt_sq (cs_tanh_nonneg (hz0 k))]
        have hlen_app : ∀ k : Fin d, (γ ++ [k]).length = γ.length + 1 := fun k => by simp
        calc |(Real.sqrt (1 + P ^ 2))⁻¹ * (P * (-∑ k, Real.tanh (z k) * dz k))|
            = |(Real.sqrt (1 + P ^ 2))⁻¹ * P| * |∑ k, Real.tanh (z k) * dz k| := by
              rw [← mul_assoc, abs_mul, abs_neg]
          _ = Real.sqrt (parentOcc (act u) (fun k => Real.tanh (z k) ^ 2)) *
                |∑ k, Real.tanh (z k) * dz k| := by
              rw [hPar_eq, abs_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ Real.sqrt (parentOcc (act u) (fun k => Real.tanh (z k) ^ 2)) *
                ∑ k, Real.tanh (z k) * |dz k| := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
              rw [abs_mul, abs_of_nonneg (cs_tanh_nonneg (hz0 k))]
          _ = ∑ k, νTree γ k * |dz k| := by
              rw [mul_sum]
              refine sum_congr rfl fun k _ => ?_
              rw [hν_eq k, mul_assoc]
          _ = ∑ k, νTree γ k * fTree (γ ++ [k]) := by
              refine sum_congr rfl fun k _ => ?_
              simp only [fTree, dz, hlen_app]
    have hleaf : ∀ γ : List (Fin d), γ.length = N → (∀ σ ∈ pes_S_hit ord d R₁ D v, ¬ σ <+: γ) →
        fTree γ ≤ 0 := fun γ hγ _ => by simp [fTree, hγ, pes_dyRec]
    have hsup := SCAng.superMean_le N νTree fTree (pes_S_hit ord d R₁ D v) hν0
      (pes_S_hit_prefixFree ord d R₁ D v) hSR hrow hleaf
    have hstop : ∀ σ ∈ pes_S_hit ord d R₁ D v, fTree σ ≤ am_A0 d := by
      intro σ hσ
      obtain ⟨hσlen, ⟨S, u, hst, huD⟩, -⟩ := pes_mem_S_hit.1 hσ
      have hsub : N - σ.length = (N - σ.length - 1) + 1 := by omega
      dsimp only [fTree]
      rw [hsub]
      unfold pes_dyRec
      rw [hst]
      simp only [if_pos huD]
      rw [abs_of_nonneg (am_ang_nonneg _)]
      exact am_ang_le hd (SCGen.vacf_bounds (G := H) hact0 hact1 S u).1
    have hpsh' := hpsh lamTree (fun _ => 0) occTree hrows (pes_S_hit ord d R₁ D v)
      (pes_S_hit_prefixFree ord d R₁ D v)
    have hfin : fTree ([] : List (Fin d)) ≤ M := by
      calc fTree ([] : List (Fin d))
          ≤ ∑ σ ∈ pes_S_hit ord d R₁ D v, SCAng.pathW νTree σ * fTree σ := hsup
        _ ≤ ∑ σ ∈ pes_S_hit ord d R₁ D v, SCAng.pathW νTree σ * am_A0 d :=
            sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hstop σ hσ) (SCAng.pathW_nonneg hν0 σ)
        _ = am_A0 d * ∑ σ ∈ pes_S_hit ord d R₁ D v, SCAng.pathW νTree σ := by rw [← sum_mul, mul_comm]
        _ ≤ M := mul_le_mul_of_nonneg_left hpsh' (cs_A0_pos hd).le
    simpa [fTree] using hfin
  simpa using cs_compare hφ hG hderiv

/-- Elementary `|log(y/x)| ≤ |y - x| / m` for `0 < m ≤ x, y`. -/
private lemma pes_abs_log_div_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log (y / x)| ≤ |y - x| / m := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : Real.log (x / y) = -Real.log (y / x) := by
      rw [Real.log_div hx0.ne' hy0.ne', Real.log_div hy0.ne' hx0.ne']; ring
    rw [h2] at h1
    have h3 : x / y - 1 = (x - y) / y := by field_simp
    rw [h3] at h1
    have h4 : (x - y) / y ≤ |y - x| / m := by
      calc (x - y) / y ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy0.le
        _ = |y - x| / y := by rw [abs_sub_comm]
        _ ≤ |y - x| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hy
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have h3 : y / x - 1 = (y - x) / x := by field_simp
    rw [h3] at h1
    calc Real.log (y / x) ≤ (y - x) / x := h1
      _ ≤ |y - x| / x := div_le_div_of_nonneg_right (le_abs_self _) hx0.le
      _ ≤ |y - x| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hx

/-- **(S12), log-occupancy form** (`proof/sparse.md:158`): converting angle change to log-occupancy change. -/
private lemma pes_s12_log {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ u, H.degree u ≤ d + 1) {act : V → ℝ} (hact0 : ∀ u, 0 ≤ act u)
    (hact1 : ∀ u, act u ≤ lamc d) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {R₁ D : Finset V} {v : V} (hv : v ∈ R₁) (hvD : v ∉ D) (hroot : (ord R₁ v).length ≤ d)
    {pmin : ℝ} (hpmin : 0 < pmin)
    (hp1 : pmin ≤ SCGen.occf H act R₁ v) (hp2 : pmin ≤ SCGen.occf H act (R₁ \ D) v)
    {s : ℝ} (hs : 0 < s)
    (hpsh : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pes_pMax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - (2 + 2 * s)⁻¹)) :
    |Real.log (SCGen.occf H act (R₁ \ D) v / SCGen.occf H act R₁ v)| ≤
      (2 * am_A0 d / pmin) *
        (∑ σ ∈ pes_S_hit ord d R₁ D v, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹) := by
  have hlam := lamc_pos hd
  have hvSD : v ∈ R₁ \ D := mem_sdiff.2 ⟨hv, hvD⟩
  have h1 := pes_occf_add_vacf H hact0 hv
  have h2 := pes_occf_add_vacf H hact0 hvSD
  have hvb1 := SCGen.vacf_bounds (G := H) hact0 hact1 R₁ v
  have hvb2 := SCGen.vacf_bounds (G := H) hact0 hact1 (R₁ \ D) v
  have hv1pos : 0 < SCGen.vacf H act R₁ v := lt_of_lt_of_le (by positivity) hvb1.1
  have hv2pos : 0 < SCGen.vacf H act (R₁ \ D) v := lt_of_lt_of_le (by positivity) hvb2.1
  have he1 := cs_v_eq hv1pos hvb1.2
  have he2 := cs_v_eq hv2pos hvb2.2
  have hpdiff : |SCGen.occf H act (R₁ \ D) v - SCGen.occf H act R₁ v| ≤
      2 * |am_ang (SCGen.vacf H act R₁ v) - am_ang (SCGen.vacf H act (R₁ \ D) v)| := by
    have heq : SCGen.occf H act (R₁ \ D) v - SCGen.occf H act R₁ v =
        Real.tanh (am_ang (SCGen.vacf H act (R₁ \ D) v)) ^ 2 -
        Real.tanh (am_ang (SCGen.vacf H act R₁ v)) ^ 2 := by linarith
    rw [heq, abs_sub_comm (am_ang (SCGen.vacf H act R₁ v))]
    exact cs_tanh_sq_lip _ _
  have hang := pes_s12_ang hd hdeg hact0 hact1 hord (D := D) hv hroot hs hpsh
  calc |Real.log (SCGen.occf H act (R₁ \ D) v / SCGen.occf H act R₁ v)|
      ≤ |SCGen.occf H act (R₁ \ D) v - SCGen.occf H act R₁ v| / pmin :=
        pes_abs_log_div_le hpmin hp1 hp2
    _ ≤ (2 * |am_ang (SCGen.vacf H act R₁ v) - am_ang (SCGen.vacf H act (R₁ \ D) v)|) / pmin :=
        div_le_div_of_nonneg_right hpdiff hpmin.le
    _ ≤ (2 * (am_A0 d * (∑ σ ∈ pes_S_hit ord d R₁ D v, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹))) /
          pmin := by
        gcongr
    _ = (2 * am_A0 d / pmin) *
          (∑ σ ∈ pes_S_hit ord d R₁ D v, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - (2 + 2 * s)⁻¹) := by ring

end part3

/-! ## Part 4: (S11) NB walk injection, (S7) Minkowski, Hölder, and single-crossing log-ratio sum -/

section part4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex trace of a slot address `σ` starting from `p = (R, v)`. -/
private def pes_opTrace (ord : Finset V → V → List V) {d : ℕ} :
    Finset V × V → List (Fin d) → List V
  | p, [] => [p.2]
  | p, k :: γ =>
    match (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | some p' => p.2 :: pes_opTrace ord p' γ
    | none => [p.2]

private lemma pes_opTrace_head (ord : Finset V → V → List V) {d : ℕ} (p : Finset V × V)
    (σ : List (Fin d)) : (pes_opTrace ord p σ).head? = some p.2 := by
  cases σ with
  | nil => rfl
  | cons k γ =>
    unfold pes_opTrace
    cases (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? <;> rfl

private lemma pes_opTrace_spec {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (σ : List (Fin d)) (p q : Finset V × V), p.2 ∈ p.1 →
      SCGen.opState ord p σ = some q →
      (pes_opTrace ord p σ).length = σ.length + 1 ∧
      (pes_opTrace ord p σ).head? = some p.2 ∧
      (pes_opTrace ord p σ).getLast? = some q.2 ∧
      (pes_opTrace ord p σ).Nodup ∧
      (pes_opTrace ord p σ).IsChain H.Adj ∧
      (∀ w ∈ pes_opTrace ord p σ, w ∈ p.1)
  | [], p, q, hp, h => by
    simp only [SCGen.opState, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, List.nodup_singleton _, List.isChain_singleton _, fun w hw => ?_⟩
    simp only [pes_opTrace, List.mem_singleton] at hw
    exact hw ▸ hp
  | k :: γ, p, q, hp, h => by
    simp only [SCGen.opState] at h
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h; simp at h
    | some p' =>
      rw [hk] at h
      have hmem : p' ∈ SCGen.kids (p.1.erase p.2) (ord p.1 p.2) := List.mem_of_getElem? hk
      have hord_sub : ∀ x ∈ ord p.1 p.2, x ∈ p.1.erase p.2 := fun x hx => by
        have := ((hord p.1 p.2).2 x).1 hx
        exact mem_erase.2 ⟨this.2.1, this.1⟩
      obtain ⟨hp'2, hp'1, hp'ord, -⟩ := pes_kids_spec (ord p.1 p.2) (p.1.erase p.2) p'
        (hord p.1 p.2).1 hord_sub hmem
      have hadj : H.Adj p.2 p'.2 := (((hord p.1 p.2).2 p'.2).1 hp'ord).2.2
      obtain ⟨hlen, hhead, hlast, hnd, hch, hsub⟩ := pes_opTrace_spec hord γ p' q hp'2 h
      have htr : pes_opTrace ord p (k :: γ) = p.2 :: pes_opTrace ord p' γ := by
        simp [pes_opTrace, hk]
      rw [htr]
      have hne : pes_opTrace ord p' γ ≠ [] := by intro he; rw [he] at hhead; simp at hhead
      refine ⟨by simp [hlen], rfl, by rw [List.getLast?_cons_of_ne_nil hne, hlast], ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨fun hm => (mem_erase.1 (hp'1 (hsub p.2 hm))).1 rfl, hnd⟩
      · cases ht : pes_opTrace ord p' γ with
        | nil => exact absurd ht hne
        | cons b L =>
          rw [ht] at hhead hch
          simp only [List.head?_cons, Option.some.injEq] at hhead
          exact List.isChain_cons_cons.2 ⟨hhead ▸ hadj, hch⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hp
        · exact (mem_erase.1 (hp'1 (hsub w hw))).2

/-- Injectivity of `pes_opTrace ord p` on live slot addresses. -/
private lemma pes_opTrace_inj {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {d : ℕ} :
    ∀ (σ₁ σ₂ : List (Fin d)) (p q₁ q₂ : Finset V × V),
      SCGen.opState ord p σ₁ = some q₁ → SCGen.opState ord p σ₂ = some q₂ →
      pes_opTrace ord p σ₁ = pes_opTrace ord p σ₂ → σ₁ = σ₂
  | [], [], _, _, _, _, _, _ => rfl
  | [], k :: γ, p, _, q₂, _, h₂, heq => by
    exfalso
    simp only [SCGen.opState] at h₂
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h₂; simp at h₂
    | some p' =>
      have h1 : pes_opTrace ord p (k :: γ) = p.2 :: pes_opTrace ord p' γ := by
        simp [pes_opTrace, hk]
      rw [h1] at heq
      have hne : pes_opTrace ord p' γ ≠ [] := by
        intro h; have := pes_opTrace_head ord p' γ; rw [h] at this; simp at this
      have := congrArg List.length heq
      simp only [pes_opTrace, List.length_cons, List.length_nil] at this
      have : 0 < (pes_opTrace ord p' γ).length := List.length_pos_of_ne_nil hne
      omega
  | k :: γ, [], p, q₁, _, h₁, _, heq => by
    exfalso
    simp only [SCGen.opState] at h₁
    cases hk : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => rw [hk] at h₁; simp at h₁
    | some p' =>
      have h1 : pes_opTrace ord p (k :: γ) = p.2 :: pes_opTrace ord p' γ := by
        simp [pes_opTrace, hk]
      rw [h1] at heq
      have hne : pes_opTrace ord p' γ ≠ [] := by
        intro h; have := pes_opTrace_head ord p' γ; rw [h] at this; simp at this
      have := congrArg List.length heq
      simp only [pes_opTrace, List.length_cons, List.length_nil] at this
      have : 0 < (pes_opTrace ord p' γ).length := List.length_pos_of_ne_nil hne
      omega
  | k₁ :: γ₁, k₂ :: γ₂, p, q₁, q₂, h₁, h₂, heq => by
    simp only [SCGen.opState] at h₁ h₂
    cases hk₁ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₁ : ℕ)]? with
    | none => rw [hk₁] at h₁; simp at h₁
    | some p₁ =>
      cases hk₂ : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k₂ : ℕ)]? with
      | none => rw [hk₂] at h₂; simp at h₂
      | some p₂ =>
        rw [hk₁] at h₁; rw [hk₂] at h₂
        have ht₁ : pes_opTrace ord p (k₁ :: γ₁) = p.2 :: pes_opTrace ord p₁ γ₁ := by
          simp [pes_opTrace, hk₁]
        have ht₂ : pes_opTrace ord p (k₂ :: γ₂) = p.2 :: pes_opTrace ord p₂ γ₂ := by
          simp [pes_opTrace, hk₂]
        rw [ht₁, ht₂] at heq
        have htail : pes_opTrace ord p₁ γ₁ = pes_opTrace ord p₂ γ₂ := (List.cons.inj heq).2
        have hhead : p₁.2 = p₂.2 := by
          have := congrArg List.head? htail
          rw [pes_opTrace_head, pes_opTrace_head] at this
          exact Option.some.inj this
        -- `k₁ = k₂` from `(ord p.1 p.2).Nodup`.
        set L := SCGen.kids (p.1.erase p.2) (ord p.1 p.2)
        have hnd : (L.map Prod.snd).Nodup := by
          dsimp only [L]; rw [pes_kids_map_snd]; exact (hord p.1 p.2).1
        have hlt₁ : (k₁ : ℕ) < L.length := (List.getElem?_eq_some_iff.1 hk₁).1
        have hlt₂ : (k₂ : ℕ) < L.length := (List.getElem?_eq_some_iff.1 hk₂).1
        have hv₁ : L[(k₁ : ℕ)]'hlt₁ = p₁ := (List.getElem?_eq_some_iff.1 hk₁).2
        have hv₂ : L[(k₂ : ℕ)]'hlt₂ = p₂ := (List.getElem?_eq_some_iff.1 hk₂).2
        have hget : (L.map Prod.snd)[(k₁ : ℕ)]'(by simp; exact hlt₁) =
            (L.map Prod.snd)[(k₂ : ℕ)]'(by simp; exact hlt₂) := by
          simp [hv₁, hv₂, hhead]
        have hk_val : (k₁ : ℕ) = (k₂ : ℕ) := Fin.mk.inj
          ((List.nodup_iff_injective_getElem.1 hnd)
            (a₁ := ⟨k₁, by simp; exact hlt₁⟩) (a₂ := ⟨k₂, by simp; exact hlt₂⟩) hget)
        have hk_eq : k₁ = k₂ := Fin.ext hk_val
        subst hk_eq
        rw [hk₁] at hk₂
        have hp_eq : p₁ = p₂ := Option.some.inj hk₂
        subst hp_eq
        congr 1
        exact pes_opTrace_inj hord γ₁ γ₂ p₁ q₁ q₂ h₁ h₂ htail

/-- Every nonempty `Nodup` `G`-chain is a nonbacktracking walk `IsNBW G`. -/
private lemma pes_isNBW_of_nodup_chain {G : SimpleGraph V} :
    ∀ (c : List V), c ≠ [] → c.Nodup → c.IsChain G.Adj → IntersectionBound.IsNBW G c
  | [], hne, _, _ => absurd rfl hne
  | [_], _, _, _ => trivial
  | [a, b], _, _, hch => (List.isChain_cons_cons.1 hch).1
  | a :: b :: c :: l, _, hnd, hch => by
    have h1 := List.isChain_cons_cons.1 hch
    have hnd1 := List.nodup_cons.1 hnd
    have hac : a ≠ c := fun h => hnd1.1 (by simp [h])
    exact ⟨h1.1, hac, pes_isNBW_of_nodup_chain (b :: c :: l) (List.cons_ne_nil _ _) hnd1.2 h1.2⟩

private lemma pes_mem_nbw {G : SimpleGraph V} [DecidableRel G.Adj] {l : ℕ} {c : List V}
    (hlen : c.length = l + 1) (hnd : c.Nodup) (hch : c.IsChain G.Adj) :
    c ∈ SCGen.nbw G l := by
  classical
  unfold SCGen.nbw
  rw [mem_filter, mem_image]
  refine ⟨⟨fun i => c[i.val]'(by omega), mem_univ _, ?_⟩,
    pes_isNBW_of_nodup_chain c (by intro h; rw [h] at hlen; simp at hlen) hnd hch⟩
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by rw [List.getElem_ofFn]

/-- Convert a nonempty `H`-chain into an `H.Walk` of length `L.length - 1`. -/
private lemma pes_chain_to_walk {H : SimpleGraph V} :
    ∀ (L : List V), L.IsChain H.Adj → ∀ (a b : V), L.head? = some a → L.getLast? = some b →
      ∃ p : H.Walk a b, p.length = L.length - 1
  | [], _, _, _, h1, _ => by simp at h1
  | [u], _, a, b, h1, h2 => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨Walk.nil, rfl⟩
  | u :: v :: L, hch, a, b, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hch1 := List.isChain_cons_cons.1 hch
    obtain ⟨p, hp⟩ := pes_chain_to_walk (v :: L) hch1.2 v b rfl (by simpa using h2)
    refine ⟨Walk.cons hch1.1 p, ?_⟩
    simp [hp]

/-- Distance splitting along an `H`-chain touching `B`: `dist(v, B) + dist(z, B) ≤ c.length - 1`. -/
private lemma pes_dist_split_le {H : SimpleGraph V} {c : List V} (hch : c.IsChain H.Adj)
    {v z w : V} (hhead : c.head? = some v) (hlast : c.getLast? = some z)
    {B : Finset V} (hwc : w ∈ c) (hwB : w ∈ B) :
    setEDist H v B ≠ ⊤ ∧ setEDist H z B ≠ ⊤ ∧
      (setEDist H v B).toNat + (setEDist H z B).toNat ≤ c.length - 1 := by
  obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hwc
  have h1len : (c.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have h2len : (c.drop k).length = c.length - k := List.length_drop
  have h1head : (c.take (k + 1)).head? = some v := by
    cases hc : c with
    | nil => simp [hc] at hk
    | cons a l =>
      rw [hc] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [hhead]
  have h1last : (c.take (k + 1)).getLast? = some w := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1; simp [h1len, hkw]
  have h2head : (c.drop k).head? = some w := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1; simp [hkw]
  have h2last : (c.drop k).getLast? = some z := by
    have hne : c.drop k ≠ [] := by intro h; rw [h] at h2len; simp at h2len; omega
    have hsp : c = c.take k ++ c.drop k := (List.take_append_drop k c).symm
    rw [hsp, List.getLast?_append_of_ne_nil _ hne] at hlast
    exact hlast
  obtain ⟨p1, hp1⟩ := pes_chain_to_walk (c.take (k + 1)) (hch.take _) v w h1head h1last
  obtain ⟨p2, hp2⟩ := pes_chain_to_walk (c.drop k) (hch.drop _) w z h2head h2last
  have hd1 : setEDist H v B ≤ (k : ℕ∞) := by
    calc setEDist H v B ≤ H.edist v w := SCArms.N.a7_unus_setEDist_le hwB
      _ ≤ (p1.length : ℕ∞) := SimpleGraph.edist_le p1
      _ = (k : ℕ∞) := by rw [hp1, h1len]; simp
  have hd2 : setEDist H z B ≤ ((c.length - 1 - k : ℕ) : ℕ∞) := by
    calc setEDist H z B ≤ H.edist z w := SCArms.N.a7_unus_setEDist_le hwB
      _ ≤ (p2.reverse.length : ℕ∞) := SimpleGraph.edist_le p2.reverse
      _ = ((c.length - 1 - k : ℕ) : ℕ∞) := by
          rw [Walk.length_reverse, hp2, h2len]; congr 1; omega
  have hne1 : setEDist H v B ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hd1
  have hne2 : setEDist H z B ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd2
  have hn1 : (setEDist H v B).toNat ≤ k := ENat.toNat_le_of_le_natCast hd1
  have hn2 : (setEDist H z B).toNat ≤ c.length - 1 - k := ENat.toNat_le_of_le_natCast hd2
  exact ⟨hne1, hne2, by omega⟩

private lemma pes_expDistWt_mul_ge {H : SimpleGraph V} {κ : ℝ} (hκ : 0 ≤ κ) {v z : V}
    {B : Finset V} {l : ℕ} (hne1 : setEDist H v B ≠ ⊤) (hne2 : setEDist H z B ≠ ⊤)
    (hle : (setEDist H v B).toNat + (setEDist H z B).toNat ≤ l) :
    1 ≤ Real.exp (κ * l) * expDistWt H κ v B * expDistWt H κ z B := by
  unfold expDistWt
  rw [if_neg hne1, if_neg hne2, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hleR : ((setEDist H v B).toNat : ℝ) + ((setEDist H z B).toNat : ℝ) ≤ (l : ℝ) := by
    exact_mod_cast hle
  have hexp : 0 ≤ κ * l + (-κ * ((setEDist H v B).toNat : ℝ) + -κ * ((setEDist H z B).toNat : ℝ)) := by
    nlinarith
  exact Real.one_le_exp hexp

/-- Finite `L²` Minkowski inequality on `V → ℝ` (`Finset.induction_on` + Cauchy–Schwarz). -/
private lemma pes_l2_minkowski {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (h : ι → V → ℝ) (hh : ∀ l ∈ S, ∀ x, 0 ≤ h l x) :
    Real.sqrt (∑ x : V, (∑ l ∈ S, h l x) ^ 2) ≤ ∑ l ∈ S, Real.sqrt (∑ x : V, h l x ^ 2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ih' := ih (fun l hl => hh l (mem_insert_of_mem hl))
    have ha0 : ∀ x, 0 ≤ h a x := hh a (mem_insert_self a S)
    have hS0 : ∀ x, 0 ≤ ∑ l ∈ S, h l x := fun x => sum_nonneg fun l hl => hh l (mem_insert_of_mem hl) x
    set f : V → ℝ := fun x => h a x
    set g : V → ℝ := fun x => ∑ l ∈ S, h l x
    have hcs : ∑ x : V, f x * g x ≤ Real.sqrt (∑ x : V, f x ^ 2) * Real.sqrt (∑ x : V, g x ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) f g
      have hnn : 0 ≤ ∑ x : V, f x * g x := sum_nonneg fun x _ => mul_nonneg (ha0 x) (hS0 x)
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt h1
    have hsq : ∑ x : V, (f x + g x) ^ 2 ≤
        (Real.sqrt (∑ x : V, f x ^ 2) + Real.sqrt (∑ x : V, g x ^ 2)) ^ 2 := by
      have hexp : ∑ x : V, (f x + g x) ^ 2 =
          (∑ x : V, f x ^ 2) + 2 * (∑ x : V, f x * g x) + (∑ x : V, g x ^ 2) := by
        simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
      have hrhs : (Real.sqrt (∑ x : V, f x ^ 2) + Real.sqrt (∑ x : V, g x ^ 2)) ^ 2 =
          (∑ x : V, f x ^ 2) + 2 * (Real.sqrt (∑ x : V, f x ^ 2) * Real.sqrt (∑ x : V, g x ^ 2)) +
          (∑ x : V, g x ^ 2) := by
        rw [add_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        ring
      rw [hexp, hrhs]
      linarith
    have hstep : Real.sqrt (∑ x : V, (f x + g x) ^ 2) ≤
        Real.sqrt (∑ x : V, f x ^ 2) + Real.sqrt (∑ x : V, g x ^ 2) := by
      calc Real.sqrt (∑ x : V, (f x + g x) ^ 2)
          ≤ Real.sqrt ((Real.sqrt (∑ x : V, f x ^ 2) + Real.sqrt (∑ x : V, g x ^ 2)) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ x : V, f x ^ 2) + Real.sqrt (∑ x : V, g x ^ 2) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sum_insert ha]
    have hsum_eq : ∑ x : V, (∑ l ∈ insert a S, h l x) ^ 2 = ∑ x : V, (f x + g x) ^ 2 :=
      sum_congr rfl fun x _ => by rw [sum_insert ha]
    rw [hsum_eq]
    linarith

private lemma pes_nbP_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] (d l : ℕ) (x y : V) :
    0 ≤ nbP G d l x y := by
  unfold nbP; positivity

/-- Inflated NB kernel `P' f x = ∑_{l ≤ |V|} e^{κ l} (P_l f)(x)` has bounded `L²` norm from `S7Stmt` at `q = 2`. -/
private lemma pes_P'_l2_le {d : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (T : Finset V)
    (hs7 : ∀ (l : ℕ) (f : V → ℝ), (∀ v, 0 ≤ f v) →
      ∑ x, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ (2 : ℝ) ≤
        (C * Real.exp (-(c * l))) ^ (2 : ℝ) * ∑ y, f y ^ (2 : ℝ))
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ x : V, (∑ l ∈ range (Fintype.card V + 1),
        Real.exp ((c / 2) * l) * ∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ 2 ≤
      (C / (1 - Real.exp (-(c / 2)))) ^ 2 * ∑ y : V, f y ^ 2 := by
  set κ := c / 2
  have hκ : 0 < κ := by positivity
  set r := Real.exp (-κ)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set h : ℕ → V → ℝ := fun l x =>
    Real.exp (κ * l) * ∑ y, nbP (SCClkRows.restr H T) d l x y * f y
  have hh0 : ∀ l ∈ range (Fintype.card V + 1), ∀ x, 0 ≤ h l x := fun l _ x =>
    mul_nonneg (Real.exp_pos _).le (sum_nonneg fun y _ => mul_nonneg (pes_nbP_nonneg d l x y) (hf y))
  have hmink := pes_l2_minkowski (range (Fintype.card V + 1)) h hh0
  have hterm : ∀ l : ℕ, Real.sqrt (∑ x : V, h l x ^ 2) ≤
      (C * r ^ l) * Real.sqrt (∑ y : V, f y ^ 2) := by
    intro l
    have hsq := hs7 l f hf
    simp only [Real.rpow_two] at hsq
    have h1 : ∑ x : V, h l x ^ 2 =
        Real.exp (κ * l) ^ 2 * ∑ x : V, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => by dsimp only [h]; ring
    have h2 : Real.sqrt (∑ x : V, h l x ^ 2) ≤
        Real.exp (κ * l) * (C * Real.exp (-(c * l))) * Real.sqrt (∑ y : V, f y ^ 2) := by
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
      have h3 : Real.sqrt (∑ x : V, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ 2) ≤
          (C * Real.exp (-(c * l))) * Real.sqrt (∑ y : V, f y ^ 2) := by
        calc Real.sqrt (∑ x : V, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ 2)
            ≤ Real.sqrt ((C * Real.exp (-(c * l))) ^ 2 * ∑ y : V, f y ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt ((C * Real.exp (-(c * l))) ^ 2) * Real.sqrt (∑ y : V, f y ^ 2) :=
              Real.sqrt_mul (sq_nonneg _) _
          _ = (C * Real.exp (-(c * l))) * Real.sqrt (∑ y : V, f y ^ 2) := by
              rw [Real.sqrt_sq (mul_nonneg hC (Real.exp_pos _).le)]
      calc Real.exp (κ * l) * Real.sqrt (∑ x : V, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ 2)
          ≤ Real.exp (κ * l) * ((C * Real.exp (-(c * l))) * Real.sqrt (∑ y : V, f y ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = _ := by ring
    have hexp_eq : Real.exp (κ * l) * (C * Real.exp (-(c * l))) = C * r ^ l := by
      dsimp only [r, κ]
      rw [← Real.exp_nat_mul]
      calc Real.exp (c / 2 * l) * (C * Real.exp (-(c * l)))
          = C * (Real.exp (c / 2 * l) * Real.exp (-(c * l))) := by ring
        _ = C * Real.exp (c / 2 * l + -(c * l)) := by rw [← Real.exp_add]
        _ = C * Real.exp ((l : ℝ) * -(c / 2)) := by congr 2; ring
    rwa [hexp_eq] at h2
  have hgeom : ∑ l ∈ range (Fintype.card V + 1), r ^ l ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, ← neg_sub 1 (r ^ (Fintype.card V + 1)), ← neg_sub 1 r, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le (Fintype.card V + 1)])
      (by linarith)
  have hrt : Real.sqrt (∑ x : V, (∑ l ∈ range (Fintype.card V + 1), h l x) ^ 2) ≤
      (C / (1 - r)) * Real.sqrt (∑ y : V, f y ^ 2) := by
    calc Real.sqrt (∑ x : V, (∑ l ∈ range (Fintype.card V + 1), h l x) ^ 2)
        ≤ ∑ l ∈ range (Fintype.card V + 1), Real.sqrt (∑ x : V, h l x ^ 2) := hmink
      _ ≤ ∑ l ∈ range (Fintype.card V + 1), (C * r ^ l) * Real.sqrt (∑ y : V, f y ^ 2) :=
          sum_le_sum fun l _ => hterm l
      _ = C * (∑ l ∈ range (Fintype.card V + 1), r ^ l) * Real.sqrt (∑ y : V, f y ^ 2) := by
          rw [← sum_mul, ← mul_sum]
      _ ≤ C * (1 / (1 - r)) * Real.sqrt (∑ y : V, f y ^ 2) := by
          gcongr
      _ = (C / (1 - r)) * Real.sqrt (∑ y : V, f y ^ 2) := by ring
  have hsq_both := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hsq_both
  exact hsq_both

/-- Shifting `expDistWt` across one edge: `H.Adj v y → a(y) ≤ e^κ a(v)`. -/
private lemma pes_expDistWt_adj_le {H : SimpleGraph V} {κ : ℝ} (hκ : 0 ≤ κ) {B : Finset V}
    {v y : V} (hvy : H.Adj v y) :
    expDistWt H κ y B ≤ Real.exp κ * expDistWt H κ v B := by
  unfold expDistWt
  by_cases hy : setEDist H y B = ⊤
  · rw [if_pos hy]
    exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> positivity)
  · rw [if_neg hy]
    have hBne : B.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h; simp [setEDist] at hy
    obtain ⟨w, hwB, hweq⟩ := Finset.exists_mem_eq_inf B hBne (fun z => H.edist y z)
    have hdw : H.edist y w = setEDist H y B := hweq.symm
    have hdv : setEDist H v B ≤ setEDist H y B + 1 := by
      calc setEDist H v B ≤ H.edist v w := SCArms.N.a7_unus_setEDist_le hwB
        _ ≤ H.edist v y + H.edist y w := SimpleGraph.edist_triangle
        _ = 1 + setEDist H y B := by rw [edist_eq_one_iff_adj.2 hvy, hdw]
        _ = setEDist H y B + 1 := add_comm _ _
    have hv_ne : setEDist H v B ≠ ⊤ := by
      intro hv_top
      rw [hv_top] at hdv
      have hnt : setEDist H y B + 1 ≠ ⊤ := by
        cases h : setEDist H y B with
        | top => exact absurd h hy
        | coe n => exact ENat.natCast_ne_top (n + 1)
      exact hnt (top_unique hdv)
    rw [if_neg hv_ne, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hnat : (setEDist H v B).toNat ≤ (setEDist H y B).toNat + 1 := by
      have he1 : ((setEDist H y B).toNat + 1 : ℕ∞) = setEDist H y B + 1 := by
        rw [ENat.natCast_toNat hy]
      have h2 : setEDist H v B ≤ (((setEDist H y B).toNat + 1 : ℕ) : ℕ∞) := by
        simpa [Nat.cast_add, Nat.cast_one] using he1 ▸ hdv
      exact ENat.toNat_le_of_le_natCast h2
    have hreal : ((setEDist H v B).toNat : ℝ) ≤ ((setEDist H y B).toNat : ℝ) + 1 := by
      exact_mod_cast hnat
    nlinarith

/-- Bounding `∑_{y ∈ N_H[S]} a(y)² ≤ (d + 2) e^{2κ} ∑_{v ∈ S} a(v)²`. -/
private lemma pes_neigh_a_sq_le {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d + 1) {κ : ℝ} (hκ : 0 ≤ κ) (B S Y : Finset V)
    (hY : ∀ y ∈ Y, y ∈ S ∨ ∃ v ∈ S, H.Adj v y) :
    ∑ y ∈ Y, expDistWt H κ y B ^ 2 ≤
      ((d : ℝ) + 2) * Real.exp (2 * κ) * ∑ v ∈ S, expDistWt H κ v B ^ 2 := by
  have hsub : Y ⊆ S.biUnion (fun v => insert v (H.neighborFinset v)) := by
    intro y hy
    rw [mem_biUnion]
    rcases hY y hy with h | ⟨v, hvS, hadj⟩
    · exact ⟨y, h, mem_insert_self y _⟩
    · exact ⟨v, hvS, mem_insert_of_mem ((H.mem_neighborFinset v y).2 hadj)⟩
  have hbi : ∀ S' : Finset V,
      ∑ y ∈ S'.biUnion (fun v => insert v (H.neighborFinset v)), expDistWt H κ y B ^ 2 ≤
        ∑ v ∈ S', ∑ y ∈ insert v (H.neighborFinset v), expDistWt H κ y B ^ 2 := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [biUnion_insert, sum_insert ha]
      have hun : ∑ y ∈ insert a (H.neighborFinset a) ∪ s.biUnion (fun v => insert v (H.neighborFinset v)),
            expDistWt H κ y B ^ 2 ≤
          (∑ y ∈ insert a (H.neighborFinset a), expDistWt H κ y B ^ 2) +
            ∑ y ∈ s.biUnion (fun v => insert v (H.neighborFinset v)), expDistWt H κ y B ^ 2 := by
        rw [← sum_union_inter]
        linarith [sum_nonneg (s := insert a (H.neighborFinset a) ∩
          s.biUnion (fun v => insert v (H.neighborFinset v))) (fun y _ => sq_nonneg (expDistWt H κ y B))]
      linarith
  calc ∑ y ∈ Y, expDistWt H κ y B ^ 2
      ≤ ∑ y ∈ S.biUnion (fun v => insert v (H.neighborFinset v)), expDistWt H κ y B ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ ∑ v ∈ S, ∑ y ∈ insert v (H.neighborFinset v), expDistWt H κ y B ^ 2 := hbi S
    _ ≤ ∑ v ∈ S, ((d : ℝ) + 2) * Real.exp (2 * κ) * expDistWt H κ v B ^ 2 := by
        refine sum_le_sum fun v _ => ?_
        have hpt : ∀ y ∈ insert v (H.neighborFinset v),
            expDistWt H κ y B ^ 2 ≤ Real.exp (2 * κ) * expDistWt H κ v B ^ 2 := by
          intro y hy
          have h1 : expDistWt H κ y B ≤ Real.exp κ * expDistWt H κ v B := by
            rcases mem_insert.1 hy with rfl | hy'
            · calc expDistWt H κ y B = 1 * expDistWt H κ y B := (one_mul _).symm
                _ ≤ Real.exp κ * expDistWt H κ y B :=
                  mul_le_mul_of_nonneg_right (Real.one_le_exp hκ) (expDistWt_nonneg H κ y B)
            · exact pes_expDistWt_adj_le hκ ((H.mem_neighborFinset v y).1 hy')
          have hsq := pow_le_pow_left₀ (expDistWt_nonneg H κ y B) h1 2
          rw [mul_pow, ← Real.exp_nat_mul] at hsq
          simpa using hsq
        have hcard : ((insert v (H.neighborFinset v)).card : ℝ) ≤ (d : ℝ) + 2 := by
          have h1 : (insert v (H.neighborFinset v)).card ≤ (H.neighborFinset v).card + 1 :=
            card_insert_le _ _
          rw [H.card_neighborFinset_eq_degree] at h1
          have h2 : (insert v (H.neighborFinset v)).card ≤ d + 2 := le_trans h1 (by have := hdeg v; omega)
          exact_mod_cast h2
        calc ∑ y ∈ insert v (H.neighborFinset v), expDistWt H κ y B ^ 2
            ≤ ∑ _y ∈ insert v (H.neighborFinset v), Real.exp (2 * κ) * expDistWt H κ v B ^ 2 :=
              sum_le_sum hpt
          _ = ((insert v (H.neighborFinset v)).card : ℝ) *
                (Real.exp (2 * κ) * expDistWt H κ v B ^ 2) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((d : ℝ) + 2) * (Real.exp (2 * κ) * expDistWt H κ v B ^ 2) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ((d : ℝ) + 2) * Real.exp (2 * κ) * expDistWt H κ v B ^ 2 := by ring
    _ = ((d : ℝ) + 2) * Real.exp (2 * κ) * ∑ v ∈ S, expDistWt H κ v B ^ 2 := by rw [← mul_sum]

/-- **(S11) at one crossing** (`proof/sparse.md:152-177`): along a surviving single-crossing ordered
path `Γ` for chord `e = s(x, y)`, `∑_{h < |Γ|} |log(p_h^{ord} / p_h^*)| ≤ C_S11 (α_x + α_y)`. -/
private lemma pes_s11_one_crossing {d : ℕ} (hd : 2 ≤ d)
    {s : ℝ} (hs : 0 < s)
    (hpsh : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pes_pMax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - (2 + 2 * s)⁻¹))
    {c_s7 C_s7 : ℝ} (hc_s7 : 0 < c_s7) (hC_s7 : 0 ≤ C_s7)
    {pmin : ℝ} (hpmin : 0 < pmin)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {J T : Finset V}
    (hT_mem : ∀ v ∈ J, Rooted H X v → v ∈ T)
    (hs7 : ∀ (l : ℕ) (f : V → ℝ), (∀ v, 0 ≤ f v) →
      ∑ x, (∑ y, nbP (SCClkRows.restr H T) d l x y * f y) ^ (2 : ℝ) ≤
        (C_s7 * Real.exp (-(c_s7 * l))) ^ (2 : ℝ) * ∑ y, f y ^ (2 : ℝ))
    {act : V → ℝ} (hact0 : ∀ v, 0 ≤ act v) (hact1 : ∀ v, act v ≤ lamc d)
    (hocc_min : ∀ R ⊆ J, ∀ v ∈ R, pmin ≤ SCGen.occf H act R v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {x y : V} (hxy : (x, y) ∈ chordPairs H X par)
    (htr : treeRoot H X par x ≠ treeRoot H X par y)
    (hiJ : treeRoot H X par x ∈ J)
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord J (treeRoot H X par x) (treeRoot H X par y))
    (hΓv : opVerts (treeRoot H X par x) Γ = pes_candVerts H X par x y)
    {δ : ℝ} (_hδ0 : 0 < δ)
    (hδle : δ ≤ (c_s7 / 2) * (2 / (2 * ((2 + 2 * s) / (2 + 2 * s - 1)) - 1))) :
    let pstar : ℝ := 2 + 2 * s
    let b : ℝ := pstar / (pstar - 1)
    let MP : ℝ := C_s7 / (1 - Real.exp (-(c_s7 / 2)))
    let CS11 : ℝ := (2 * am_A0 d / pmin) *
      (MP ^ 2 * ((d : ℝ) + 2) * Real.exp (2 * (c_s7 / 2))) ^ ((2 * b)⁻¹)
    ∑ h : Fin Γ.length,
        |Real.log (SCGen.occf H act (Γ[h.1]'h.2).1 (Γ[h.1]'h.2).2 /
          SCGen.occf H act (J.erase ((opVerts (treeRoot H X par x) Γ)[h.1]'(by simp only [opVerts, List.length_cons, List.length_map]; omega)))
            (Γ[h.1]'h.2).2)| ≤
      CS11 * (alphaArm H X par δ (wStar H X par J) x y +
        alphaArm H X par δ (wStar H X par J) y x) := by
  classical
  set pstar : ℝ := 2 + 2 * s
  have hpstar2 : 2 < pstar := by dsimp [pstar]; linarith
  set b : ℝ := pstar / (pstar - 1)
  have hb1 : 1 < b := by
    dsimp [b]; rw [one_lt_div (by linarith)]; linarith
  have hb2 : b < 2 := by
    dsimp [b]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hbinv : 1 - pstar⁻¹ = b⁻¹ := by
    dsimp [b]; field_simp
  set κ := c_s7 / 2
  have hκ : 0 < κ := by positivity
  set MP : ℝ := C_s7 / (1 - Real.exp (-κ))
  have hMP0 : 0 ≤ MP := by
    have : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_nonneg hC_s7 (by linarith)
  set i := treeRoot H X par x
  set P := opVerts i Γ
  set B := wStar H X par J \ {x, y}
  set a : V → ℝ := fun v => expDistWt H κ v B
  have ha0 : ∀ v, 0 ≤ a v := fun v => expDistWt_nonneg H κ v B
  have ha1 : ∀ v, a v ≤ 1 := fun v => by
    dsimp only [a, expDistWt]
    split_ifs
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (by
        have : (0 : ℝ) ≤ ((setEDist H v B).toNat : ℝ) := Nat.cast_nonneg _
        nlinarith)
  set YΓ : Finset V := J.filter (fun z => z ∈ P ∨ ∃ w ∈ P, H.Adj w z)
  set f : V → ℝ := fun z => if z ∈ YΓ then a z else 0
  have hf0 : ∀ z, 0 ≤ f z := fun z => by dsimp only [f]; split_ifs <;> [exact ha0 z; exact le_rfl]
  set P'f : V → ℝ := fun v =>
    ∑ l ∈ range (Fintype.card V + 1),
      Real.exp (κ * l) * ∑ z, nbP (SCClkRows.restr H T) d l v z * f z
  have hP'f0 : ∀ v, 0 ≤ P'f v := fun v =>
    sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le
      (sum_nonneg fun z _ => mul_nonneg (pes_nbP_nonneg d l v z) (hf0 z))
  -- Structural facts on `Γ`.
  obtain ⟨hPnd, hPch, -, hPmemJ, hnodes, hsteps⟩ :=
    pes_opathsN_spec hord (J.card + 1) J i _ hiJ Γ hΓ
  obtain ⟨-, -, -, -, -, -, hPfin, hdisj_arms, -⟩ := pes_candVerts_spec hpar hxy htr
  rw [← hΓv] at hPfin
  -- Every vertex of `P` is rooted.
  have hProoted : ∀ w ∈ P, Rooted H X w := by
    obtain ⟨-, hxr, hyr⟩ := SCArms.N.a7_unus_chordPair hxy
    intro w hw
    have hw' : w ∈ armSet H X par x ∪ armSet H X par y := by
      rw [← hPfin]; exact List.mem_toFinset.2 hw
    rcases mem_union.1 hw' with hm | hm
    · rw [← pes_fdArm_toFinset_eq_armSet] at hm
      exact ((SCForest.N.fd_arm_spec hpar (depth H X x) x hxr rfl).2.2.2.2.2 _
        (List.mem_toFinset.1 hm)).1
    · rw [← pes_fdArm_toFinset_eq_armSet] at hm
      exact ((SCForest.N.fd_arm_spec hpar (depth H X y) y hyr rfl).2.2.2.2.2 _
        (List.mem_toFinset.1 hm)).1
  -- Step 1: Bound each step `h : Fin Γ.length` by `(2 * am_A0 d / pmin) * a(v_{h+1})^{1/b} * (P'f v_{h+1})^{1/b}`.
  set ord' : Finset V → V → List V := fun R u => ((R.erase u).filter (H.Adj u)).toList
  have hord' : SCGen.IsSlotOrder H ord' := SCGen.isSlotOrder_canon
  have hstep_bd : ∀ h : Fin Γ.length,
      |Real.log (SCGen.occf H act (Γ[h.1]'h.2).1 (Γ[h.1]'h.2).2 /
        SCGen.occf H act (J.erase (P[h.1]'(by simp only [P, opVerts, List.length_cons, List.length_map]; omega))) (Γ[h.1]'h.2).2)| ≤
        (2 * am_A0 d / pmin) *
          (a (Γ[h.1]'h.2).2 ^ b⁻¹ * (P'f (Γ[h.1]'h.2).2) ^ b⁻¹) := by
    intro h
    set vh := (Γ[h.1]'h.2).2
    set vprev := P[h.1]'(by simp only [P, opVerts, List.length_cons, List.length_map]; omega)
    set Th := (Γ[h.1]'h.2).1
    set R₁ := J.erase vprev
    set Dh := R₁ \ Th
    have hvh_eq : vh = P[h.1 + 1]'(by simp only [P, opVerts, List.length_cons, List.length_map]; omega) := by
      simp [P, opVerts, vh]
    have hTh_sub_R₁ : Th ⊆ R₁ := by
      have hTh_sub_J : Th ⊆ J := (hnodes _ (List.getElem_mem h.2)).2.trans (erase_subset _ _)
      have hvprev_not_Th : vprev ∉ Th := by
        cases hh0 : h.1 with
        | zero =>
          have hv0 : vprev = i := by simp [vprev, P, opVerts, hh0]
          rw [hv0]
          exact fun hm => (mem_erase.1 ((hnodes _ (List.getElem_mem h.2)).2 hm)).1 rfl
        | succ k =>
          have hst := (hsteps h.1 h.2).2.1
          simp only [hh0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel] at hst
          have hvp : vprev = (Γ[k]'(by omega)).2 := by simp [vprev, P, opVerts, hh0]
          have hTh_eq : Th = (Γ[k + 1]'(by omega)).1 := by simp [Th, hh0]
          rw [hvp, hTh_eq]
          exact fun hm => (mem_erase.1 (hst hm)).1 rfl
      intro w hw
      exact mem_erase.2 ⟨fun heq => hvprev_not_Th (heq ▸ hw), hTh_sub_J hw⟩
    have hR₁_sdiff : R₁ \ Dh = Th := Finset.sdiff_sdiff_eq_self hTh_sub_R₁
    have hvh_Th : vh ∈ Th := (hnodes _ (List.getElem_mem h.2)).1
    have hvh_R₁ : vh ∈ R₁ := hTh_sub_R₁ hvh_Th
    have hvh_nDh : vh ∉ Dh := fun hm => (mem_sdiff.1 hm).2 hvh_Th
    have hadj_prev : H.Adj vprev vh := by
      rw [hvh_eq]
      exact (List.isChain_iff_getElem.1 hPch) h.1
        (by simp only [opVerts, List.length_cons, List.length_map]; omega)
    have hroot_le : (ord' R₁ vh).length ≤ d := by
      dsimp only [ord']
      rw [Finset.length_toList]
      have hsub : (R₁.erase vh).filter (H.Adj vh) ⊆ (H.neighborFinset vh).erase vprev := by
        intro u hu
        rw [mem_filter, mem_erase] at hu
        exact mem_erase.2 ⟨fun heq => (mem_erase.1 hu.1.2).1 heq, (H.mem_neighborFinset vh u).2 hu.2⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem ((H.mem_neighborFinset vh vprev).2 hadj_prev.symm),
        H.card_neighborFinset_eq_degree] at hc
      have := hdeg vh
      omega
    have hs12 := pes_s12_log hd hdeg hact0 hact1 hord' hvh_R₁ hvh_nDh hroot_le hpmin
      (hocc_min R₁ (erase_subset _ _) vh hvh_R₁)
      (hocc_min (R₁ \ Dh) (sdiff_subset.trans (erase_subset _ _)) vh (mem_sdiff.2 ⟨hvh_R₁, hvh_nDh⟩))
      hs hpsh
    rw [hR₁_sdiff, hbinv] at hs12
    -- Bound `∑ σ ∈ pes_S_hit ord' d R₁ Dh vh, d^{-|σ|} ≤ a vh * P'f vh`.
    set Shit := pes_S_hit ord' d R₁ Dh vh
    have hhit_le : ∑ σ ∈ Shit, ((d : ℝ)⁻¹) ^ σ.length ≤ a vh * P'f vh := by
      -- For each `σ ∈ Shit`, extract its trace `c = pes_opTrace ord' (R₁, vh) σ`.
      have hσ_props : ∀ σ ∈ Shit,
          ∃ z ∈ YΓ,
            σ.length ≤ Fintype.card V ∧
            pes_opTrace ord' (R₁, vh) σ ∈ (SCGen.nbw (SCClkRows.restr H T) σ.length).filter
              (fun c => c.head? = some vh ∧ c.getLast? = some z) ∧
            1 ≤ Real.exp (κ * σ.length) * a vh * a z := by
        intro σ hσ
        obtain ⟨hσlen, ⟨S_end, z, hst, hzDh⟩, -⟩ := pes_mem_S_hit.1 hσ
        obtain ⟨hclen, hchead, hclast, hcnd, hcch, hcmem⟩ :=
          pes_opTrace_spec hord' σ (R₁, vh) (S_end, z) hvh_R₁ hst
        set c := pes_opTrace ord' (R₁, vh) σ
        have hcmemJ : ∀ w ∈ c, w ∈ J := fun w hw => (mem_erase.1 (hcmem w hw)).2
        have hcavoid : vprev ∉ c := fun hm => (mem_erase.1 (hcmem vprev hm)).1 rfl
        have hz_in_J_sdiff : z ∈ J \ Th :=
          mem_sdiff.2 ⟨(mem_erase.1 (mem_sdiff.1 hzDh).1).2, (mem_sdiff.1 hzDh).2⟩
        -- `z ∈ YΓ`: from `pes_opathsN_spec` deletion characterization.
        have hzYΓ : z ∈ YΓ := by
          simp only [YΓ, mem_filter]
          refine ⟨(mem_sdiff.1 hz_in_J_sdiff).1, ?_⟩
          rcases (hsteps h.1 h.2).2.2 z hz_in_J_sdiff with ⟨idx, hidx, rfl⟩ | ⟨idx, hidx, hadj_iz, -⟩
          · left; exact List.getElem_mem _
          · right; exact ⟨P[idx]'(by simp [P, opVerts]; omega), List.getElem_mem _, hadj_iz⟩
        -- `c` touches `B = wStar \ {x, y}` by Piece 2!
        obtain ⟨w, hwc, hwB⟩ := pes_deletion_path_touches_wStar hpar hord hxy htr hΓ hΓv hiJ h.2
          hcnd hcch hcmemJ (by rwa [← hvh_eq]) hcavoid hclast hz_in_J_sdiff
        -- Every vertex of `c` is rooted (reachable from `vh ∈ P`), so `c` is a chain in `restr H T`.
        have hcroo : ∀ u ∈ c, Rooted H X u := by
          have hwalk : ∀ (L : List V), L.IsChain H.Adj → ∀ u₀, L.head? = some u₀ →
              Rooted H X u₀ → ∀ u ∈ L, Rooted H X u := by
            intro L
            induction L with
            | nil => intro _ _ hh; simp at hh
            | cons u₀ L ih =>
              intro hL u₀' hu₀' hr u hu
              simp only [List.head?_cons, Option.some.injEq] at hu₀'
              subst hu₀'
              rcases List.mem_cons.1 hu with rfl | hu
              · exact hr
              · cases L with
                | nil => simp at hu
                | cons u₁ L =>
                  have h1 := List.isChain_cons_cons.1 hL
                  exact ih h1.2 u₁ rfl (SCForest.N.fd_rooted_of_adj hr h1.1.symm) u hu
          exact hwalk c hcch vh hchead (hProoted vh (hvh_eq ▸ List.getElem_mem _))
        have hcchT : c.IsChain (SCClkRows.restr H T).Adj := by
          rw [List.isChain_iff_getElem] at hcch ⊢
          intro m hm
          exact ⟨hcch m hm, hT_mem _ (hcmemJ _ (List.getElem_mem _)) (hcroo _ (List.getElem_mem _)),
            hT_mem _ (hcmemJ _ (List.getElem_mem _)) (hcroo _ (List.getElem_mem _))⟩
        obtain ⟨hne1, hne2, hdist⟩ := pes_dist_split_le hcch hchead hclast hwc hwB
        have hmul := pes_expDistWt_mul_ge hκ.le hne1 hne2 (by omega : _ ≤ σ.length)
        refine ⟨z, hzYΓ, hσlen.trans (card_le_univ R₁),
          mem_filter.2 ⟨pes_mem_nbw hclen hcnd hcchT, hchead, hclast⟩, hmul⟩
      -- Partition `Shit` by `(σ.length, endVertex σ)`.
      set endV : List (Fin d) → V := fun σ => (pes_opTrace ord' (R₁, vh) σ).getLast?.getD vh
      have hmaps : ∀ σ ∈ Shit, (σ.length, endV σ) ∈ range (Fintype.card V + 1) ×ˢ YΓ := by
        intro σ hσ
        obtain ⟨z, hzYΓ, hlen, hnbw, -⟩ := hσ_props σ hσ
        have hlast := (mem_filter.1 hnbw).2.2
        have hend : endV σ = z := by dsimp [endV]; rw [hlast]; rfl
        exact mem_product.2 ⟨mem_range.2 (by omega), hend ▸ hzYΓ⟩
      rw [← sum_fiberwise_of_maps_to (g := fun σ => (σ.length, endV σ)) hmaps]
      rw [sum_product]
      have hfib : ∀ l ∈ range (Fintype.card V + 1), ∀ z ∈ YΓ,
          ∑ σ ∈ Shit.filter (fun σ => (σ.length, endV σ) = (l, z)), ((d : ℝ)⁻¹) ^ σ.length ≤
            a vh * (Real.exp (κ * l) * (nbP (SCClkRows.restr H T) d l vh z * a z)) := by
        intro l _ z _
        set F := Shit.filter (fun σ => (σ.length, endV σ) = (l, z))
        by_cases hFe : F = ∅
        · rw [hFe, sum_empty]
          exact mul_nonneg (ha0 vh) (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (pes_nbP_nonneg d l vh z) (ha0 z)))
        obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.2 hFe
        obtain ⟨hσ₀_mem, hσ₀_eq⟩ := mem_filter.1 hσ₀
        have hl₀ : σ₀.length = l := (Prod.mk.inj hσ₀_eq).1
        have hz₀ : endV σ₀ = z := (Prod.mk.inj hσ₀_eq).2
        obtain ⟨z', -, -, hnbw₀, hmul₀⟩ := hσ_props σ₀ hσ₀_mem
        have hz'eq : z' = z := by
          have := (mem_filter.1 hnbw₀).2.2
          dsimp [endV] at hz₀; rw [this] at hz₀; exact hz₀
        rw [hz'eq, hl₀] at hmul₀
        have hcard_le : (F.card : ℝ) ≤
            (((SCGen.nbw (SCClkRows.restr H T) l).filter
              (fun c => c.head? = some vh ∧ c.getLast? = some z)).card : ℝ) := by
          refine Nat.cast_le.2 (card_le_card_of_injOn (pes_opTrace ord' (R₁, vh)) ?_ ?_)
          · intro σ hσ
            obtain ⟨hσm, hσeq⟩ := mem_filter.1 (mem_coe.1 hσ)
            have hlσ : σ.length = l := (Prod.mk.inj hσeq).1
            have hzσ : endV σ = z := (Prod.mk.inj hσeq).2
            obtain ⟨z'', -, -, hnbwσ, -⟩ := hσ_props σ hσm
            have hz''eq : z'' = z := by
              have := (mem_filter.1 hnbwσ).2.2
              dsimp [endV] at hzσ; rw [this] at hzσ; exact hzσ
            rw [hlσ, hz''eq] at hnbwσ
            exact mem_coe.2 hnbwσ
          · intro σ₁ hσ₁ σ₂ hσ₂ htr_eq
            obtain ⟨S₁, u₁, hst₁, -⟩ := (pes_mem_S_hit.1 (mem_filter.1 (mem_coe.1 hσ₁)).1).2.1
            obtain ⟨S₂, u₂, hst₂, -⟩ := (pes_mem_S_hit.1 (mem_filter.1 (mem_coe.1 hσ₂)).1).2.1
            exact pes_opTrace_inj hord' σ₁ σ₂ (R₁, vh) (S₁, u₁) (S₂, u₂) hst₁ hst₂ htr_eq
        have hsum_F : ∑ σ ∈ F, ((d : ℝ)⁻¹) ^ σ.length = (F.card : ℝ) * ((d : ℝ)⁻¹) ^ l := by
          rw [sum_congr rfl fun σ hσ => by rw [(Prod.mk.inj (mem_filter.1 hσ).2).1],
            sum_const, nsmul_eq_mul]
        have hnbP_ge : (F.card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ nbP (SCClkRows.restr H T) d l vh z := by
          unfold nbP
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
        rw [hsum_F]
        calc (F.card : ℝ) * ((d : ℝ)⁻¹) ^ l
            ≤ nbP (SCClkRows.restr H T) d l vh z * 1 := by linarith
          _ ≤ nbP (SCClkRows.restr H T) d l vh z * (Real.exp (κ * l) * a vh * a z) :=
              mul_le_mul_of_nonneg_left hmul₀ (pes_nbP_nonneg d l vh z)
          _ = a vh * (Real.exp (κ * l) * (nbP (SCClkRows.restr H T) d l vh z * a z)) := by ring
      calc ∑ l ∈ range (Fintype.card V + 1), ∑ z ∈ YΓ,
            ∑ σ ∈ Shit.filter (fun σ => (σ.length, endV σ) = (l, z)), ((d : ℝ)⁻¹) ^ σ.length
          ≤ ∑ l ∈ range (Fintype.card V + 1), ∑ z ∈ YΓ,
              a vh * (Real.exp (κ * l) * (nbP (SCClkRows.restr H T) d l vh z * a z)) :=
            sum_le_sum fun l hl => sum_le_sum fun z hz => hfib l hl z hz
        _ = a vh * ∑ l ∈ range (Fintype.card V + 1), Real.exp (κ * l) *
              ∑ z ∈ YΓ, nbP (SCClkRows.restr H T) d l vh z * a z := by
            simp_rw [← mul_sum]
        _ = a vh * P'f vh := by
            congr 1
            refine sum_congr rfl fun l _ => ?_
            congr 1
            dsimp only [f]
            rw [← sum_filter_add_sum_filter_not (univ : Finset V) (fun z => z ∈ YΓ)]
            have h0 : ∑ z ∈ (univ : Finset V).filter (fun z => z ∉ YΓ),
                nbP (SCClkRows.restr H T) d l vh z * (if z ∈ YΓ then a z else 0) = 0 :=
              sum_eq_zero fun z hz => by rw [if_neg (mem_filter.1 hz).2, mul_zero]
            rw [h0, add_zero]
            have hfilt : (univ : Finset V).filter (fun z => z ∈ YΓ) = YΓ := by ext z; simp
            rw [hfilt]
            exact sum_congr rfl fun z hz => by rw [if_pos hz]
    have hrpow : (∑ σ ∈ Shit, ((d : ℝ)⁻¹) ^ σ.length) ^ b⁻¹ ≤ a vh ^ b⁻¹ * (P'f vh) ^ b⁻¹ := by
      calc (∑ σ ∈ Shit, ((d : ℝ)⁻¹) ^ σ.length) ^ b⁻¹
          ≤ (a vh * P'f vh) ^ b⁻¹ :=
            Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hhit_le (by positivity)
        _ = a vh ^ b⁻¹ * (P'f vh) ^ b⁻¹ := Real.mul_rpow (ha0 vh) (hP'f0 vh)
    exact hs12.trans (mul_le_mul_of_nonneg_left hrpow (by have := cs_A0_pos hd; positivity))
  -- Step 2: Sum over `h : Fin Γ.length` → subset of `P.toFinset`.
  have hsum_to_P : ∑ h : Fin Γ.length, (a (Γ[h.1]'h.2).2 ^ b⁻¹ * (P'f (Γ[h.1]'h.2).2) ^ b⁻¹) ≤
      ∑ v ∈ P.toFinset, (a v ^ b⁻¹ * (P'f v) ^ b⁻¹) := by
    have hinj : Set.InjOn (fun h : Fin Γ.length => (Γ[h.1]'h.2).2) ((univ : Finset (Fin Γ.length)) : Set (Fin Γ.length)) := by
      intro h₁ _ h₂ _ heq
      have hnd_tail : (Γ.map Prod.snd).Nodup := (List.nodup_cons.1 hPnd).2
      have h1 : (Γ.map Prod.snd)[h₁.1]'(by simp) =
          (Γ.map Prod.snd)[h₂.1]'(by simp) := by simpa using heq
      exact Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hnd_tail)
        (a₁ := ⟨h₁.1, by simp⟩) (a₂ := ⟨h₂.1, by simp⟩) h1))
    rw [← sum_image (f := fun v => a v ^ b⁻¹ * (P'f v) ^ b⁻¹) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun _ _ _ =>
      mul_nonneg (Real.rpow_nonneg (ha0 _) _) (Real.rpow_nonneg (hP'f0 _) _))
    obtain ⟨h, -, rfl⟩ := mem_image.1 hv
    exact List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem h.2)))
  -- Step 3: Apply Hölder with `r' = 2b / (2b - 1)` and `r = 2b`.
  set r : ℝ := 2 * b
  set r' : ℝ := 2 * b / (2 * b - 1)
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hconj : r'.HolderConjugate r := by
    have h1 := (Real.holderConjugate_iff_eq_conjExponent hr1).2 rfl
    exact h1.symm
  have hholder := Real.inner_le_Lp_mul_Lq P.toFinset
    (fun v => a v ^ b⁻¹) (fun v => (P'f v) ^ b⁻¹) hconj
  have hL_pow : ∀ v, |a v ^ b⁻¹| ^ r' = a v ^ (2 / (2 * b - 1)) := fun v => by
    rw [abs_of_nonneg (Real.rpow_nonneg (ha0 v) _), ← Real.rpow_mul (ha0 v)]
    congr 1; dsimp [r']; field_simp
  have hR_pow : ∀ v, |(P'f v) ^ b⁻¹| ^ r = P'f v ^ 2 := fun v => by
    rw [abs_of_nonneg (Real.rpow_nonneg (hP'f0 v) _), ← Real.rpow_mul (hP'f0 v)]
    have heq : b⁻¹ * r = (2 : ℝ) := by dsimp [r]; field_simp
    rw [heq, Real.rpow_two]
  simp_rw [hL_pow, hR_pow] at hholder
  -- Step 4: Bound `∑ v ∈ P.toFinset, P'f v ^ 2` via `pes_P'_l2_le` and `pes_neigh_a_sq_le`.
  have hP'_bd : ∑ v ∈ P.toFinset, P'f v ^ 2 ≤
      (MP ^ 2 * ((d : ℝ) + 2) * Real.exp (2 * κ)) * ∑ v ∈ P.toFinset, a v ^ (2 / (2 * b - 1)) := by
    have h1 : ∑ v ∈ P.toFinset, P'f v ^ 2 ≤ ∑ x : V, P'f x ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have h2 : ∑ x : V, P'f x ^ 2 ≤ MP ^ 2 * ∑ z : V, f z ^ 2 :=
      pes_P'_l2_le hc_s7 hC_s7 H T hs7 f hf0
    have h3 : ∑ z : V, f z ^ 2 = ∑ z ∈ YΓ, a z ^ 2 := by
      dsimp only [f]
      rw [← sum_filter_add_sum_filter_not (univ : Finset V) (fun z => z ∈ YΓ)]
      have hz0 : ∑ z ∈ (univ : Finset V).filter (fun z => z ∉ YΓ), (if z ∈ YΓ then a z else 0) ^ 2 = 0 :=
        sum_eq_zero fun z hz => by rw [if_neg (mem_filter.1 hz).2]; simp
      rw [hz0, add_zero]
      have hfilt : (univ : Finset V).filter (fun z => z ∈ YΓ) = YΓ := by ext z; simp
      rw [hfilt]
      exact sum_congr rfl fun z hz => by rw [if_pos hz]
    have h4 : ∑ z ∈ YΓ, a z ^ 2 ≤ ((d : ℝ) + 2) * Real.exp (2 * κ) * ∑ v ∈ P.toFinset, a v ^ 2 :=
      pes_neigh_a_sq_le hdeg hκ.le B P.toFinset YΓ fun z hz => by
        rcases (mem_filter.1 hz).2 with hm | ⟨w, hwP, hadj⟩
        · left; exact List.mem_toFinset.2 hm
        · right; exact ⟨w, List.mem_toFinset.2 hwP, hadj⟩
    have h5 : ∑ v ∈ P.toFinset, a v ^ 2 ≤ ∑ v ∈ P.toFinset, a v ^ (2 / (2 * b - 1)) := by
      refine sum_le_sum fun v _ => ?_
      rw [← Real.rpow_two]
      by_cases hav : a v = 0
      · rw [hav, Real.zero_rpow (by norm_num), Real.zero_rpow (by
          have : 0 < 2 * b - 1 := by linarith
          positivity)]
      · have hav_pos : 0 < a v := lt_of_le_of_ne (ha0 v) (Ne.symm hav)
        exact Real.rpow_le_rpow_of_exponent_ge hav_pos (ha1 v)
          (by rw [div_le_iff₀ (by linarith)]; linarith)
    calc ∑ v ∈ P.toFinset, P'f v ^ 2
        ≤ MP ^ 2 * ∑ z ∈ YΓ, a z ^ 2 := by rw [← h3]; exact h1.trans h2
      _ ≤ MP ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * κ) * ∑ v ∈ P.toFinset, a v ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ ≤ MP ^ 2 * (((d : ℝ) + 2) * Real.exp (2 * κ) * ∑ v ∈ P.toFinset, a v ^ (2 / (2 * b - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) (sq_nonneg _)
      _ = (MP ^ 2 * ((d : ℝ) + 2) * Real.exp (2 * κ)) * ∑ v ∈ P.toFinset, a v ^ (2 / (2 * b - 1)) := by
          ring
  -- Step 5: Combine Hölder factors and compare `a v ^ (2 / (2b - 1)) ≤ expDistWt H δ v B`.
  set Sa := ∑ v ∈ P.toFinset, a v ^ (2 / (2 * b - 1))
  have hSa0 : 0 ≤ Sa := sum_nonneg fun v _ => Real.rpow_nonneg (ha0 v) _
  set Kfac := MP ^ 2 * ((d : ℝ) + 2) * Real.exp (2 * κ)
  have hKfac0 : 0 ≤ Kfac := by positivity
  have hholder2 : ∑ v ∈ P.toFinset, a v ^ b⁻¹ * (P'f v) ^ b⁻¹ ≤ Kfac ^ r⁻¹ * Sa := by
    have hR : (∑ v ∈ P.toFinset, P'f v ^ 2) ^ (1 / r) ≤ Kfac ^ (1 / r) * Sa ^ (1 / r) := by
      calc (∑ v ∈ P.toFinset, P'f v ^ 2) ^ (1 / r)
          ≤ (Kfac * Sa) ^ (1 / r) :=
            Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hP'_bd (by positivity)
        _ = Kfac ^ (1 / r) * Sa ^ (1 / r) := Real.mul_rpow hKfac0 hSa0
    have hprod_Sa : Sa ^ (1 / r') * Sa ^ (1 / r) = Sa := by
      by_cases hSa_zero : Sa = 0
      · rw [hSa_zero, Real.zero_rpow (by
          have : 0 < r' := hconj.pos; positivity), zero_mul]
      · have hSa_pos : 0 < Sa := lt_of_le_of_ne hSa0 (Ne.symm hSa_zero)
        rw [← Real.rpow_add hSa_pos]
        have hsum1 : 1 / r' + 1 / r = 1 := by
          simpa [one_div] using hconj.inv_add_inv_eq_one
        rw [hsum1, Real.rpow_one]
    calc ∑ v ∈ P.toFinset, a v ^ b⁻¹ * (P'f v) ^ b⁻¹
        ≤ Sa ^ (1 / r') * (∑ v ∈ P.toFinset, P'f v ^ 2) ^ (1 / r) := hholder
      _ ≤ Sa ^ (1 / r') * (Kfac ^ (1 / r) * Sa ^ (1 / r)) :=
          mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hSa0 _)
      _ = Kfac ^ (1 / r) * (Sa ^ (1 / r') * Sa ^ (1 / r)) := by ring
      _ = Kfac ^ r⁻¹ * Sa := by rw [hprod_Sa, one_div]
  have hSa_le : Sa ≤ alphaArm H X par δ (wStar H X par J) x y +
      alphaArm H X par δ (wStar H X par J) y x := by
    have hpt : ∀ v, a v ^ (2 / (2 * b - 1)) ≤ expDistWt H δ v B := by
      intro v
      dsimp only [a, expDistWt]
      split_ifs with htop
      · rw [Real.zero_rpow (ne_of_gt (div_pos two_pos (by linarith)))]
      · rw [← Real.exp_mul]
        apply Real.exp_le_exp.2
        have hdist0 : (0 : ℝ) ≤ ((setEDist H v B).toNat : ℝ) := Nat.cast_nonneg _
        have hmul : -κ * ((setEDist H v B).toNat : ℝ) * (2 / (2 * b - 1)) =
            -(κ * (2 / (2 * b - 1))) * ((setEDist H v B).toNat : ℝ) := by ring
        rw [hmul]
        nlinarith [hδle]
    have hpair : ({y, x} : Finset V) = {x, y} := Finset.pair_comm y x
    calc Sa ≤ ∑ v ∈ P.toFinset, expDistWt H δ v B := sum_le_sum fun v _ => hpt v
      _ = ∑ v ∈ armSet H X par x ∪ armSet H X par y, expDistWt H δ v B := by rw [hPfin]
      _ = (∑ v ∈ armSet H X par x, expDistWt H δ v B) +
            (∑ v ∈ armSet H X par y, expDistWt H δ v B) := sum_union hdisj_arms
      _ = alphaArm H X par δ (wStar H X par J) x y +
            alphaArm H X par δ (wStar H X par J) y x := by
          unfold alphaArm; simp only [B, hpair]
  -- Step 6: Finish.
  calc ∑ h : Fin Γ.length,
        |Real.log (SCGen.occf H act (Γ[h.1]'h.2).1 (Γ[h.1]'h.2).2 /
          SCGen.occf H act (J.erase (P[h.1]'(by simp only [P, opVerts, List.length_cons, List.length_map]; omega))) (Γ[h.1]'h.2).2)|
      ≤ ∑ h : Fin Γ.length, (2 * am_A0 d / pmin) *
          (a (Γ[h.1]'h.2).2 ^ b⁻¹ * (P'f (Γ[h.1]'h.2).2) ^ b⁻¹) :=
        sum_le_sum fun h _ => hstep_bd h
    _ = (2 * am_A0 d / pmin) *
          ∑ h : Fin Γ.length, (a (Γ[h.1]'h.2).2 ^ b⁻¹ * (P'f (Γ[h.1]'h.2).2) ^ b⁻¹) := by
        rw [← mul_sum]
    _ ≤ (2 * am_A0 d / pmin) * ∑ v ∈ P.toFinset, (a v ^ b⁻¹ * (P'f v) ^ b⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_to_P (by have := cs_A0_pos hd; positivity)
    _ ≤ (2 * am_A0 d / pmin) * (Kfac ^ r⁻¹ * Sa) :=
        mul_le_mul_of_nonneg_left hholder2 (by have := cs_A0_pos hd; positivity)
    _ = ((2 * am_A0 d / pmin) * Kfac ^ r⁻¹) * Sa := by ring
    _ ≤ ((2 * am_A0 d / pmin) * Kfac ^ r⁻¹) *
          (alphaArm H X par δ (wStar H X par J) x y +
            alphaArm H X par δ (wStar H X par J) y x) :=
        mul_le_mul_of_nonneg_left hSa_le (by have := cs_A0_pos hd; positivity)

end part4

/-! ## Part 5: Chord factorization, pointwise comparisons, and `pe_single_proof` -/

section part5

private lemma pes_kFac_comm (a b : ℝ) : kFac a b = kFac b a := by
  unfold kFac; congr 1; ring

private lemma pes_kFac_pZero {d : ℕ} (hd : 2 ≤ d) :
    kFac (pZero d) (pZero d) = (d : ℝ)⁻¹ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
  unfold kFac pZero
  have heq : (1 / ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1))) /
      ((1 - 1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1))) = ((d : ℝ)⁻¹) ^ 2 := by
    have hsub : 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) := by field_simp; ring
    rw [hsub, inv_pow]
    field_simp
  rw [heq, Real.sqrt_sq (by positivity)]

private lemma pes_getD_eq_getElem {α : Type*} (L : List α) (d : α) {k : ℕ} (hk : k < L.length) :
    L.getD k d = L[k]'hk := by
  simp [List.getD, hk]

/-- Product of `kFac` along the candidate path equals `g_x · k(x, y) · g_y` (`proof/sparse.md:150`). -/
private lemma pes_prod_kFac_cand {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    {x y : V} (p : V → ℝ) :
    let P := pes_candVerts H X par x y
    let pv : ℕ → V := fun k => P.getD k x
    ∏ h ∈ range (depth H X x + depth H X y + 1), kFac (p (pv h)) (p (pv (h + 1))) =
      gArm H X par p x * kEdge p x y * gArm H X par p y := by
  intro P pv
  set rx := depth H X x
  set ry := depth H X y
  set Ax := SCForest.N.fdArm par rx x
  set Ay := SCForest.N.fdArm par ry y
  have hAx_len : Ax.length = rx + 1 := SCForest.N.fd_arm_length par rx x
  have hAy_len : Ay.length = ry + 1 := SCForest.N.fd_arm_length par ry y
  have hP_eq : P = Ax.reverse ++ Ay := rfl
  have hP_len : P.length = rx + ry + 2 := by simp [hP_eq, hAx_len, hAy_len]; omega
  have hpv_left : ∀ k ≤ rx, pv k = armAt H X par x (rx - k) := by
    intro k hk
    have hkP : k < P.length := by omega
    have hkA : k < Ax.reverse.length := by simp [hAx_len]; omega
    have h1 : pv k = P[k]'hkP := pes_getD_eq_getElem P x hkP
    rw [h1]
    have h2 : P[k]'hkP = Ax.reverse[k]'hkA := by
      simp only [hP_eq]; exact List.getElem_append_left hkA
    rw [h2, List.getElem_reverse]
    have hidx : Ax.length - 1 - k = rx - k := by omega
    have hget := SCForest.N.fd_arm_getElem? par rx x (rx - k)
    rw [List.getElem?_eq_getElem (by omega : rx - k < Ax.length), if_pos (Nat.sub_le rx k)] at hget
    have hval : Ax[rx - k]'(by omega) = (fun z => (par z).getD z)^[rx - k] x :=
      Option.some.inj hget
    have harm : armAt H X par x (rx - k) = (fun z => (par z).getD z)^[rx - k] x := by
      unfold armAt; rw [Nat.min_eq_left (Nat.sub_le rx k)]
    rw [harm, ← hval]
    congr 1
  have hpv_right : ∀ k ≤ ry, pv (rx + 1 + k) = armAt H X par y k := by
    intro k hk
    have hkP : rx + 1 + k < P.length := by omega
    have hge : Ax.reverse.length ≤ rx + 1 + k := by simp [hAx_len]
    have h1 : pv (rx + 1 + k) = P[rx + 1 + k]'hkP := pes_getD_eq_getElem P x hkP
    rw [h1]
    have h2 : P[rx + 1 + k]'hkP = Ay[rx + 1 + k - Ax.reverse.length]'(by simp [hAx_len, hAy_len]; omega) := by
      simp only [hP_eq]; exact List.getElem_append_right hge
    rw [h2]
    have hidx : rx + 1 + k - Ax.reverse.length = k := by simp [hAx_len]
    have hget := SCForest.N.fd_arm_getElem? par ry y k
    rw [List.getElem?_eq_getElem (by omega : k < Ay.length), if_pos hk] at hget
    have hval : Ay[k]'(by omega) = (fun z => (par z).getD z)^[k] y := Option.some.inj hget
    have harm : armAt H X par y k = (fun z => (par z).getD z)^[k] y := by
      unfold armAt; rw [Nat.min_eq_left hk]
    rw [harm, ← hval]
    congr 1
  have hsplit : rx + ry + 1 = rx + 1 + ry := by omega
  rw [hsplit, prod_range_add, prod_range_succ]
  have hL : ∏ h ∈ range rx, kFac (p (pv h)) (p (pv (h + 1))) = gArm H X par p x := by
    unfold gArm
    rw [← Finset.prod_range_reflect]
    refine prod_congr rfl fun h hh => ?_
    have hh' : h < rx := mem_range.1 hh
    rw [hpv_left (rx - 1 - h) (by omega), hpv_left (rx - 1 - h + 1) (by omega), pes_kFac_comm]
    have h1 : rx - (rx - 1 - h + 1) = h := by omega
    have h2 : rx - (rx - 1 - h) = h + 1 := by omega
    rw [h1, h2]
    rfl
  have hM : kFac (p (pv rx)) (p (pv (rx + 1))) = kEdge p x y := by
    rw [hpv_left rx le_rfl, Nat.sub_self]
    have hrx1 : pv (rx + 1) = armAt H X par y 0 := by simpa using hpv_right 0 (Nat.zero_le _)
    rw [hrx1]
    simp [armAt, kFac, kEdge]
  have hR : ∏ k ∈ range ry, kFac (p (pv (rx + 1 + k))) (p (pv (rx + 1 + k + 1))) =
      gArm H X par p y := by
    unfold gArm
    refine prod_congr rfl fun k hk => ?_
    have hk' : k < ry := mem_range.1 hk
    rw [hpv_right k (by omega)]
    have h1 : rx + 1 + k + 1 = rx + 1 + (k + 1) := by omega
    rw [h1, hpv_right (k + 1) (by omega)]
    rfl
  rw [hL, hM, hR]

/-- Express `SCGen.opathW H act Γ` as `(-1)^|Γ| ∏_{h < |Γ|} occf(Γ[h])`. -/
private lemma pes_opathW_eq_prod {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (act : V → ℝ) :
    ∀ Γ : List (Finset V × V),
      SCGen.opathW H act Γ =
        (-1 : ℝ) ^ Γ.length * ∏ h : Fin Γ.length, SCGen.occf H act (Γ[h.1]'h.2).1 (Γ[h.1]'h.2).2
  | [] => by simp [SCGen.opathW]
  | p :: Γ => by
    have ih := pes_opathW_eq_prod H act Γ
    unfold SCGen.opathW at ih ⊢
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, Fin.prod_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih]
    ring

/-- Ratio product identity `∏ a_h = (∏ b_h) exp(∑ log(a_h / b_h))` for positive `a, b`. -/
private lemma pes_prod_div_eq_exp_sum_log {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ h, 0 < a h) (hb : ∀ h, 0 < b h) :
    ∏ h : Fin m, a h = (∏ h : Fin m, b h) * Real.exp (∑ h : Fin m, Real.log (a h / b h)) := by
  rw [Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun h _ => ?_
  rw [Real.exp_log (div_pos (ha h) (hb h)), mul_div_cancel₀ _ (hb h).ne']

/-- Exact algebraic match of the nominal single-crossing factor to `NMat` (`proof/sparse.md:196`). -/
private lemma pes_termNom_eq {d : ℕ} (hd : 2 ≤ d) {ui uj : ℝ}
    (hui0 : 0 ≤ ui) (hui1 : ui < 1) (huj0 : 0 ≤ uj) (huj1 : uj < 1) (rx ry : ℕ) :
    (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
        (-(d : ℝ)⁻¹) ^ (rx + ry + 1) =
      pes_kappaR d ui * pes_kappaR d uj * (-1 : ℝ) ^ (rx + ry + 1) *
        (Real.sqrt (varB (bRef d ui) * varB (bRef d uj)) * kFac (pZero d) (pZero d)) *
        ((cRef d ui * ((d : ℝ)⁻¹) ^ rx) * (cRef d uj * ((d : ℝ)⁻¹) ^ ry)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hbi_pos : 0 < bRef d ui := div_pos (by linarith) (by linarith)
  have hbi_lt1 : bRef d ui < 1 := by unfold bRef; rw [div_lt_one (by linarith)]; linarith
  have hbj_pos : 0 < bRef d uj := div_pos (by linarith) (by linarith)
  have hbj_lt1 : bRef d uj < 1 := by unfold bRef; rw [div_lt_one (by linarith)]; linarith
  have hvi : 0 < varB (bRef d ui) := mul_pos hbi_pos (by linarith)
  have hvj : 0 < varB (bRef d uj) := mul_pos hbj_pos (by linarith)
  have hp0_pos : 0 < pZero d := by unfold pZero; positivity
  have hp0_lt1 : pZero d < 1 := by unfold pZero; rw [div_lt_one (by linarith)]; linarith
  have hv0 : 0 < varB (pZero d) := mul_pos hp0_pos (by linarith)
  have hsqrt_prod : Real.sqrt (varB (bRef d ui) * varB (bRef d uj)) *
      (cRef d ui * cRef d uj) = varB (bRef d ui) * varB (bRef d uj) / varB (pZero d) := by
    rw [Real.sqrt_mul hvi.le]
    unfold cRef
    rw [Real.sqrt_div hvi.le, Real.sqrt_div hvj.le]
    have hsi : Real.sqrt (varB (bRef d ui)) * Real.sqrt (varB (bRef d ui)) = varB (bRef d ui) :=
      Real.mul_self_sqrt hvi.le
    have hsj : Real.sqrt (varB (bRef d uj)) * Real.sqrt (varB (bRef d uj)) = varB (bRef d uj) :=
      Real.mul_self_sqrt hvj.le
    have hs0 : Real.sqrt (varB (pZero d)) * Real.sqrt (varB (pZero d)) = varB (pZero d) :=
      Real.mul_self_sqrt hv0.le
    have hs0_ne : Real.sqrt (varB (pZero d)) ≠ 0 := (Real.sqrt_pos.2 hv0).ne'
    calc Real.sqrt (varB (bRef d ui)) * Real.sqrt (varB (bRef d uj)) *
          (Real.sqrt (varB (bRef d ui)) / Real.sqrt (varB (pZero d)) *
            (Real.sqrt (varB (bRef d uj)) / Real.sqrt (varB (pZero d))))
        = (Real.sqrt (varB (bRef d ui)) * Real.sqrt (varB (bRef d ui))) *
          (Real.sqrt (varB (bRef d uj)) * Real.sqrt (varB (bRef d uj))) /
          (Real.sqrt (varB (pZero d)) * Real.sqrt (varB (pZero d))) := by ring
      _ = varB (bRef d ui) * varB (bRef d uj) / varB (pZero d) := by rw [hsi, hsj, hs0]
  have hki := pes_kappa_varB_bRef hd hui0 hui1
  have hkj := pes_kappa_varB_bRef hd huj0 huj1
  have hpow : (-(d : ℝ)⁻¹) ^ (rx + ry + 1) =
      (-1 : ℝ) ^ (rx + ry + 1) * (((d : ℝ)⁻¹) ^ rx * ((d : ℝ)⁻¹) ^ ry * (d : ℝ)⁻¹) := by
    rw [neg_eq_neg_one_mul, mul_pow]; congr 1; rw [pow_add, pow_add, pow_one]
  have hc0 : (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) =
      (((d : ℝ) ^ 2 * varB (pZero d))⁻¹) := by
    unfold varB pZero; ring_nf
  rw [hc0, hpow, pes_kFac_pZero hd]
  have hrearr : pes_kappaR d ui * pes_kappaR d uj * (-1 : ℝ) ^ (rx + ry + 1) *
      (Real.sqrt (varB (bRef d ui) * varB (bRef d uj)) * (d : ℝ)⁻¹) *
      ((cRef d ui * ((d : ℝ)⁻¹) ^ rx) * (cRef d uj * ((d : ℝ)⁻¹) ^ ry)) =
      (pes_kappaR d ui * pes_kappaR d uj *
        (Real.sqrt (varB (bRef d ui) * varB (bRef d uj)) * (cRef d ui * cRef d uj))) *
      ((-1 : ℝ) ^ (rx + ry + 1) * (((d : ℝ)⁻¹) ^ rx * ((d : ℝ)⁻¹) ^ ry * (d : ℝ)⁻¹)) := by ring
  rw [hrearr, hsqrt_prod]
  congr 1
  have hkv : pes_kappaR d ui * pes_kappaR d uj *
      (varB (bRef d ui) * varB (bRef d uj) / varB (pZero d)) =
      (pes_kappaR d ui * varB (bRef d ui)) * (pes_kappaR d uj * varB (bRef d uj)) /
        varB (pZero d) := by ring
  rw [hkv, hki, hkj]
  have hv0_ne : varB (pZero d) ≠ 0 := hv0.ne'
  field_simp

/-- Bounds on `bRef`, `cRef`, and `|pes_kappaR|` for `0 ≤ r ≤ 1 - a'` (`0 < a' ≤ 1`). -/
private lemma pes_ref_param_bounds {d : ℕ} (hd : 2 ≤ d) {a' r : ℝ}
    (ha' : 0 < a') (_ha'1 : a' ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 - a') :
    a' / (d : ℝ) ≤ bRef d r ∧ bRef d r ≤ 1 / (d : ℝ) ∧
    Real.sqrt ((a' / (2 * (d : ℝ))) / varB (pZero d)) ≤ cRef d r ∧
    cRef d r ≤ Real.sqrt (1 / varB (pZero d)) ∧
    |pes_kappaR d r| ≤ 1 / a' + 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hp0_pos : 0 < pZero d := by unfold pZero; positivity
  have hp0_lt1 : pZero d < 1 := by unfold pZero; rw [div_lt_one (by linarith)]; linarith
  have hv0 : 0 < varB (pZero d) := mul_pos hp0_pos (by linarith)
  have hblo : a' / (d : ℝ) ≤ bRef d r := by
    unfold bRef; exact div_le_div_of_nonneg_right (by linarith) hdpos.le
  have hbhi : bRef d r ≤ 1 / (d : ℝ) := by
    unfold bRef; exact div_le_div_of_nonneg_right (by linarith) hdpos.le
  have hb1 : 1 / 2 ≤ 1 - bRef d r := by
    have : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos hd'
    linarith
  have hvlo : a' / (2 * (d : ℝ)) ≤ varB (bRef d r) := by
    unfold varB
    calc a' / (2 * (d : ℝ)) = (a' / (d : ℝ)) * (1 / 2) := by ring
      _ ≤ bRef d r * (1 - bRef d r) := mul_le_mul hblo hb1 (by positivity) (le_trans (by positivity) hblo)
  have hvhi : varB (bRef d r) ≤ 1 := by
    unfold varB
    have h1 : 0 ≤ bRef d r := le_trans (by positivity) hblo
    have h2 : bRef d r ≤ 1 := le_trans hbhi (div_le_one_of_le₀ (by linarith) hdpos.le)
    nlinarith
  refine ⟨hblo, hbhi, ?_, ?_, ?_⟩
  · unfold cRef; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvlo hv0.le)
  · unfold cRef; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvhi hv0.le)
  · unfold pes_kappaR
    have h1 : 0 < 1 - r := by linarith
    have h2 : 0 < (d : ℝ) - 1 + r := by linarith
    have hneg : -(1 / (1 - r)) - 1 / (((d : ℝ) - 1) + r) ≤ 0 := by
      have : 0 < 1 / (1 - r) := div_pos one_pos h1
      have : 0 < 1 / (((d : ℝ) - 1) + r) := div_pos one_pos h2
      linarith
    rw [abs_of_nonpos hneg]
    have ha1 : 1 / (1 - r) ≤ 1 / a' := div_le_div_of_nonneg_left zero_le_one ha' (by linarith)
    have ha2 : 1 / (((d : ℝ) - 1) + r) ≤ 1 := div_le_one_of_le₀ (by linarith) h2.le
    linarith

/-- Candidate-surviving paths for a directed chord `xy`. -/
private def pes_survList {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (par : V → Option V)
    (ord : Finset V → V → List V) (J : Finset V) (xy : V × V) : List (List (Finset V × V)) :=
  (SCGen.opaths ord J (treeRoot H X par xy.1) (treeRoot H X par xy.2)).filter
    (fun Γ => nChords H X par (treeRoot H X par xy.1) Γ = 1)

open Classical in
/-- Ordered-path contribution of a single directed chord `xy` (0 if killed or unusable). -/
private def pes_termOrd {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (par : V → Option V)
    (act : V → ℝ) (ord : Finset V → V → List V) (J : Finset V) (u : V → ℝ) (xy : V × V) : ℝ :=
  if h : ∃ Γ ∈ pes_survList H X par ord J xy,
      opVerts (treeRoot H X par xy.1) Γ = pes_candVerts H X par xy.1 xy.2 then
    pes_kappaR d (u (treeRoot H X par xy.1)) * pes_kappaR d (u (treeRoot H X par xy.2)) *
      SCGen.varf H act J (treeRoot H X par xy.1) * SCGen.opathW H act (Classical.choose h)
  else 0

/-- Nominal `NMat` summand of a single directed chord `xy`. -/
private def pes_termNom {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (d : ℕ) (xy : V × V) : ℝ :=
  (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
    (-(d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1)

/-- Pure real-algebra telescopic bound for surviving single-crossing chords (`proof/sparse.md:187-196`). -/
private lemma pes_surviving_alg {Φcur Φnom gx gy ax ay Slog CS11 A αx αy MΦ Kr LΦ cMax Sx Sy
    dx dy ex ey : ℝ}
    (hΦcur0 : 0 ≤ Φcur) (hΦcur_le : Φcur ≤ MΦ) (hMΦ0 : 0 ≤ MΦ)
    (hΦ_diff : |Φcur - Φnom| ≤ LΦ * (ex + ey)) (hLΦ0 : 0 ≤ LΦ)
    (hgx0 : 0 ≤ gx) (hgy0 : 0 ≤ gy) (hax0 : 0 < ax) (hay0 : 0 < ay)
    (hay_div_ax : ay / ax ≤ Kr) (hax_div_ay : ax / ay ≤ Kr) (hKr0 : 0 ≤ Kr)
    (_hcMax0 : 0 ≤ cMax) (hdx0 : 0 ≤ dx) (hdy0 : 0 ≤ dy) (hex0 : 0 ≤ ex) (hey0 : 0 ≤ ey)
    (hax_sq_le : ax ^ 2 ≤ cMax ^ 2 * dx) (hay_sq_le : ay ^ 2 ≤ cMax ^ 2 * dy)
    (hCS11_0 : 0 ≤ CS11) (hA_CS11 : 2 * CS11 ≤ A) (hαx0 : 0 ≤ αx) (hαy0 : 0 ≤ αy)
    (hSlog : |Slog| ≤ CS11 * (αx + αy))
    (hSx : |gx ^ 2 - ax ^ 2| + gx ^ 2 * (Real.exp (A * αx) - 1) + dx * ex = Sx)
    (hSy : |gy ^ 2 - ay ^ 2| + gy ^ 2 * (Real.exp (A * αy) - 1) + dy * ey = Sy) :
    |Φcur * (gx * gy) * Real.exp Slog - Φnom * (ax * ay)| ≤
      (3 * MΦ * Kr + LΦ * Kr * cMax ^ 2) * (Sx + Sy) := by
  have hA0 : 0 ≤ A := le_trans (mul_nonneg zero_le_two hCS11_0) hA_CS11
  have hexp_x0 : 0 ≤ gx ^ 2 * (Real.exp (A * αx) - 1) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαx0)))
  have hexp_y0 : 0 ≤ gy ^ 2 * (Real.exp (A * αy) - 1) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hA0 hαy0)))
  have hpx_0 : 0 ≤ dx * ex := mul_nonneg hdx0 hex0
  have hpy_0 : 0 ≤ dy * ey := mul_nonneg hdy0 hey0
  have hpiece2_core : |gx * gy - ax * ay| ≤ Kr * (|gx ^ 2 - ax ^ 2| + |gy ^ 2 - ay ^ 2|) := by
    have hts := pes_two_sq hgx0 hgy0 hax0 hay0
    calc |gx * gy - ax * ay|
        ≤ (ay / ax) * |gx ^ 2 - ax ^ 2| + (ax / ay) * |gy ^ 2 - ay ^ 2| := hts
      _ ≤ Kr * |gx ^ 2 - ax ^ 2| + Kr * |gy ^ 2 - ay ^ 2| :=
          add_le_add (mul_le_mul_of_nonneg_right hay_div_ax (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hax_div_ay (abs_nonneg _))
      _ = Kr * (|gx ^ 2 - ax ^ 2| + |gy ^ 2 - ay ^ 2|) := by ring
  have hpiece1_core : gx * gy * |Real.exp Slog - 1| ≤ 2 * Kr * (Sx + Sy) := by
    have hexp_le : |Real.exp Slog - 1| ≤ Real.exp (CS11 * (αx + αy)) - 1 :=
      (pes_abs_exp_sub_one_le Slog).trans (sub_le_sub_right (Real.exp_le_exp.2 hSlog) 1)
    set ux := gx * Real.exp (CS11 * αx)
    set vy := gy * Real.exp (CS11 * αy)
    have hux0 : 0 ≤ ux := mul_nonneg hgx0 (Real.exp_pos _).le
    have hvy0 : 0 ≤ vy := mul_nonneg hgy0 (Real.exp_pos _).le
    have huv_eq : gx * gy * (Real.exp (CS11 * (αx + αy)) - 1) = ux * vy - gx * gy := by
      dsimp only [ux, vy]; rw [mul_add, Real.exp_add]; ring
    have hts_uv : |ux * vy - ax * ay| ≤ Kr * (|ux ^ 2 - ax ^ 2| + |vy ^ 2 - ay ^ 2|) := by
      have hts := pes_two_sq hux0 hvy0 hax0 hay0
      calc |ux * vy - ax * ay|
          ≤ (ay / ax) * |ux ^ 2 - ax ^ 2| + (ax / ay) * |vy ^ 2 - ay ^ 2| := hts
        _ ≤ Kr * |ux ^ 2 - ax ^ 2| + Kr * |vy ^ 2 - ay ^ 2| :=
            add_le_add (mul_le_mul_of_nonneg_right hay_div_ax (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hax_div_ay (abs_nonneg _))
        _ = Kr * (|ux ^ 2 - ax ^ 2| + |vy ^ 2 - ay ^ 2|) := by ring
    have h2CS : 0 ≤ 2 * CS11 := mul_nonneg zero_le_two hCS11_0
    have hux_sq : |ux ^ 2 - ax ^ 2| ≤ gx ^ 2 * (Real.exp (A * αx) - 1) + |gx ^ 2 - ax ^ 2| := by
      have hsq : ux ^ 2 = gx ^ 2 * Real.exp (2 * CS11 * αx) := by
        dsimp only [ux]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have h1 : ux ^ 2 - ax ^ 2 = gx ^ 2 * (Real.exp (2 * CS11 * αx) - 1) + (gx ^ 2 - ax ^ 2) := by
        rw [hsq]; ring
      have h2 : 0 ≤ gx ^ 2 * (Real.exp (2 * CS11 * αx) - 1) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg h2CS hαx0)))
      calc |ux ^ 2 - ax ^ 2|
          ≤ |gx ^ 2 * (Real.exp (2 * CS11 * αx) - 1)| + |gx ^ 2 - ax ^ 2| := by
            rw [h1]; exact abs_add_le _ _
        _ = gx ^ 2 * (Real.exp (2 * CS11 * αx) - 1) + |gx ^ 2 - ax ^ 2| := by
            rw [abs_of_nonneg h2]
        _ ≤ gx ^ 2 * (Real.exp (A * αx) - 1) + |gx ^ 2 - ax ^ 2| := by gcongr
    have hvy_sq : |vy ^ 2 - ay ^ 2| ≤ gy ^ 2 * (Real.exp (A * αy) - 1) + |gy ^ 2 - ay ^ 2| := by
      have hsq : vy ^ 2 = gy ^ 2 * Real.exp (2 * CS11 * αy) := by
        dsimp only [vy]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have h1 : vy ^ 2 - ay ^ 2 = gy ^ 2 * (Real.exp (2 * CS11 * αy) - 1) + (gy ^ 2 - ay ^ 2) := by
        rw [hsq]; ring
      have h2 : 0 ≤ gy ^ 2 * (Real.exp (2 * CS11 * αy) - 1) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.one_le_exp (mul_nonneg h2CS hαy0)))
      calc |vy ^ 2 - ay ^ 2|
          ≤ |gy ^ 2 * (Real.exp (2 * CS11 * αy) - 1)| + |gy ^ 2 - ay ^ 2| := by
            rw [h1]; exact abs_add_le _ _
        _ = gy ^ 2 * (Real.exp (2 * CS11 * αy) - 1) + |gy ^ 2 - ay ^ 2| := by
            rw [abs_of_nonneg h2]
        _ ≤ gy ^ 2 * (Real.exp (A * αy) - 1) + |gy ^ 2 - ay ^ 2| := by gcongr
    calc gx * gy * |Real.exp Slog - 1|
        ≤ gx * gy * (Real.exp (CS11 * (αx + αy)) - 1) :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hgx0 hgy0)
      _ = ux * vy - gx * gy := huv_eq
      _ = (ux * vy - ax * ay) - (gx * gy - ax * ay) := by ring
      _ ≤ |ux * vy - ax * ay| + |gx * gy - ax * ay| := by
          linarith only [le_abs_self (ux * vy - ax * ay), neg_le_abs (gx * gy - ax * ay)]
      _ ≤ Kr * (|ux ^ 2 - ax ^ 2| + |vy ^ 2 - ay ^ 2|) +
          Kr * (|gx ^ 2 - ax ^ 2| + |gy ^ 2 - ay ^ 2|) := add_le_add hts_uv hpiece2_core
      _ ≤ Kr * ((gx ^ 2 * (Real.exp (A * αx) - 1) + |gx ^ 2 - ax ^ 2|) +
            (gy ^ 2 * (Real.exp (A * αy) - 1) + |gy ^ 2 - ay ^ 2|)) +
          Kr * (|gx ^ 2 - ax ^ 2| + |gy ^ 2 - ay ^ 2|) := by
          gcongr
      _ = Kr * (((gx ^ 2 * (Real.exp (A * αx) - 1) + |gx ^ 2 - ax ^ 2|) +
            (gy ^ 2 * (Real.exp (A * αy) - 1) + |gy ^ 2 - ay ^ 2|)) +
            (|gx ^ 2 - ax ^ 2| + |gy ^ 2 - ay ^ 2|)) := by ring
      _ ≤ Kr * (2 * (Sx + Sy)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKr0
          linarith only [hSx, hSy, hexp_x0, hexp_y0, hpx_0, hpy_0]
      _ = 2 * Kr * (Sx + Sy) := by ring
  have hpiece3 : |Φcur - Φnom| * (ax * ay) ≤ LΦ * Kr * cMax ^ 2 * (Sx + Sy) := by
    have hax_ay_x : ax * ay ≤ Kr * cMax ^ 2 * dx := by
      have h1 : ax * ay ≤ Kr * ax ^ 2 := by
        have := mul_le_mul_of_nonneg_left hay_div_ax (sq_nonneg ax)
        have heq : ax ^ 2 * (ay / ax) = ax * ay := by field_simp
        rw [heq, mul_comm (ax ^ 2) Kr] at this
        exact this
      calc ax * ay ≤ Kr * ax ^ 2 := h1
        _ ≤ Kr * (cMax ^ 2 * dx) := mul_le_mul_of_nonneg_left hax_sq_le hKr0
        _ = Kr * cMax ^ 2 * dx := by ring
    have hax_ay_y : ax * ay ≤ Kr * cMax ^ 2 * dy := by
      have h1 : ax * ay ≤ Kr * ay ^ 2 := by
        have := mul_le_mul_of_nonneg_left hax_div_ay (sq_nonneg ay)
        have heq : ay ^ 2 * (ax / ay) = ax * ay := by field_simp
        rw [heq, mul_comm (ay ^ 2) Kr] at this
        exact this
      calc ax * ay ≤ Kr * ay ^ 2 := h1
        _ ≤ Kr * (cMax ^ 2 * dy) := mul_le_mul_of_nonneg_left hay_sq_le hKr0
        _ = Kr * cMax ^ 2 * dy := by ring
    calc |Φcur - Φnom| * (ax * ay)
        ≤ (LΦ * (ex + ey)) * (ax * ay) :=
          mul_le_mul_of_nonneg_right hΦ_diff (mul_pos hax0 hay0).le
      _ = LΦ * (ex * (ax * ay) + ey * (ax * ay)) := by ring
      _ ≤ LΦ * (ex * (Kr * cMax ^ 2 * dx) + ey * (Kr * cMax ^ 2 * dy)) := by gcongr
      _ = LΦ * Kr * cMax ^ 2 * (dx * ex + dy * ey) := by ring
      _ ≤ LΦ * Kr * cMax ^ 2 * (Sx + Sy) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [hSx, hSy, abs_nonneg (gx ^ 2 - ax ^ 2),
            abs_nonneg (gy ^ 2 - ay ^ 2), hexp_x0, hexp_y0]
  have htele : Φcur * (gx * gy) * Real.exp Slog - Φnom * (ax * ay) =
      Φcur * (gx * gy * (Real.exp Slog - 1)) + Φcur * (gx * gy - ax * ay) +
        (Φcur - Φnom) * (ax * ay) := by ring
  rw [htele]
  have htri : |Φcur * (gx * gy * (Real.exp Slog - 1)) + Φcur * (gx * gy - ax * ay) +
        (Φcur - Φnom) * (ax * ay)| ≤
      |Φcur * (gx * gy * (Real.exp Slog - 1))| + |Φcur * (gx * gy - ax * ay)| +
        |(Φcur - Φnom) * (ax * ay)| := by
    linarith only [abs_add_le (Φcur * (gx * gy * (Real.exp Slog - 1)) + Φcur * (gx * gy - ax * ay))
        ((Φcur - Φnom) * (ax * ay)),
      abs_add_le (Φcur * (gx * gy * (Real.exp Slog - 1))) (Φcur * (gx * gy - ax * ay))]
  have hp1 : |Φcur * (gx * gy * (Real.exp Slog - 1))| ≤ 2 * MΦ * Kr * (Sx + Sy) := by
    rw [abs_mul, abs_of_nonneg hΦcur0, abs_mul, abs_of_nonneg (mul_nonneg hgx0 hgy0)]
    calc Φcur * (gx * gy * |Real.exp Slog - 1|)
        ≤ MΦ * (2 * Kr * (Sx + Sy)) :=
          mul_le_mul hΦcur_le hpiece1_core (by positivity) hMΦ0
      _ = 2 * MΦ * Kr * (Sx + Sy) := by ring
  have hp2 : |Φcur * (gx * gy - ax * ay)| ≤ MΦ * Kr * (Sx + Sy) := by
    rw [abs_mul, abs_of_nonneg hΦcur0]
    have hle : |gx * gy - ax * ay| ≤ Kr * (Sx + Sy) := by
      calc |gx * gy - ax * ay|
          ≤ Kr * (|gx ^ 2 - ax ^ 2| + |gy ^ 2 - ay ^ 2|) := hpiece2_core
        _ ≤ Kr * (Sx + Sy) := by
            refine mul_le_mul_of_nonneg_left ?_ hKr0
            linarith only [hSx, hSy, hexp_x0, hexp_y0, hpx_0, hpy_0]
    calc Φcur * |gx * gy - ax * ay|
        ≤ MΦ * (Kr * (Sx + Sy)) := mul_le_mul hΦcur_le hle (abs_nonneg _) hMΦ0
      _ = MΦ * Kr * (Sx + Sy) := by ring
  have hp3 : |(Φcur - Φnom) * (ax * ay)| ≤ LΦ * Kr * cMax ^ 2 * (Sx + Sy) := by
    rw [abs_mul, abs_of_nonneg (mul_pos hax0 hay0).le]
    exact hpiece3
  linarith only [htri, hp1, hp2, hp3]

/-- Pointwise bound for a surviving usable-both-sides chord (`proof/sparse.md:187-196`). -/
private lemma pes_pointwise_surviving {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y' : Finset V} {d : ℕ} (hd : 2 ≤ d)
    {a' CS11 A δ LΦ : ℝ} (ha' : 0 < a') (ha'1 : a' ≤ 1)
    (hCS11_0 : 0 ≤ CS11) (hA_CS11 : 2 * CS11 ≤ A)
    {par : V → Option V} (hpar : IsBFSForest H X par)
    {J : Finset V} {act u : V → ℝ}
    (hact0 : ∀ v, 0 ≤ act v)
    (hocc_bounds : ∀ R ⊆ J, ∀ v ∈ R, pes_pMin d a' ≤ SCGen.occf H act R v ∧
      SCGen.occf H act R v ≤ pes_pMax d)
    (hPhi_lip : ∀ p₁ p₂ q₁ q₂ p₁' p₂' q₁' q₂' : ℝ,
      let plo := min (pes_pMin d a') (min (a' / (d : ℝ)) (pZero d))
      let phi := max (pes_pMax d) (1 / (d : ℝ))
      plo ≤ p₁ → p₁ ≤ phi → plo ≤ p₂ → p₂ ≤ phi →
      plo ≤ q₁ → q₁ ≤ phi → plo ≤ q₂ → q₂ ≤ phi →
      plo ≤ p₁' → p₁' ≤ phi → plo ≤ p₂' → p₂' ≤ phi →
      plo ≤ q₁' → q₁' ≤ phi → plo ≤ q₂' → q₂' ≤ phi →
      |Real.sqrt (varB p₁ * varB p₂) * kFac q₁ q₂ -
        Real.sqrt (varB p₁' * varB p₂') * kFac q₁' q₂'| ≤
        LΦ * (|p₁ - p₁'| + |p₂ - p₂'| + |q₁ - q₁'| + |q₂ - q₂'|))
    (hLΦ0 : 0 ≤ LΦ)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {x y : V} (hxy : (x, y) ∈ chordPairs H X par)
    (htr : treeRoot H X par x ≠ treeRoot H X par y)
    (hui : 0 ≤ u (treeRoot H X par x) ∧ u (treeRoot H X par x) ≤ 1 - a')
    (huj : 0 ≤ u (treeRoot H X par y) ∧ u (treeRoot H X par y) ≤ 1 - a')
    (hux : Usable H X par J Y' (x, y)) (huy : Usable H X par J Y' (y, x))
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord J (treeRoot H X par x) (treeRoot H X par y))
    (hΓv : opVerts (treeRoot H X par x) Γ = pes_candVerts H X par x y)
    (hS11 : ∑ h : Fin Γ.length,
        |Real.log (SCGen.occf H act (Γ[h.1]'h.2).1 (Γ[h.1]'h.2).2 /
          SCGen.occf H act (J.erase ((opVerts (treeRoot H X par x) Γ)[h.1]'(by
            simp only [opVerts, List.length_cons, List.length_map]; omega)))
            (Γ[h.1]'h.2).2)| ≤
      CS11 * (alphaArm H X par δ (wStar H X par J) x y +
        alphaArm H X par δ (wStar H X par J) y x)) :
    let phi := max (pes_pMax d) (1 / (d : ℝ))
    let MΦ := phi / (1 - phi)
    let cMin := Real.sqrt ((a' / (2 * (d : ℝ))) / varB (pZero d))
    let cMax := Real.sqrt (1 / varB (pZero d))
    let Kr := (d : ℝ) * cMax / cMin
    let Kkap := 1 / a' + 1
    let Csurv := Kkap ^ 2 * (3 * MΦ * Kr + LΦ * Kr * cMax ^ 2)
    |pes_kappaR d (u (treeRoot H X par x)) * pes_kappaR d (u (treeRoot H X par y)) *
        SCGen.varf H act J (treeRoot H X par x) * SCGen.opathW H act Γ -
      pes_termNom H X d (x, y)| ≤
      Csurv * (s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ (x, y) +
        s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ (y, x)) := by
  intro phi MΦ cMin cMax Kr Kkap Csurv
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hp0_pos : 0 < pZero d := by unfold pZero; positivity
  have hp0_lt1 : pZero d < 1 := by unfold pZero; rw [div_lt_one (by linarith)]; linarith
  have hv0 : 0 < varB (pZero d) := mul_pos hp0_pos (by linarith)
  have hphi_lt1 : phi < 1 := max_lt (pes_pMax_lt_one hd) (by rw [div_lt_one hdpos]; linarith)
  have hphi_nn : 0 ≤ phi := le_trans (pes_pMax_nonneg hd) (le_max_left _ _)
  have hMΦ_nn : 0 ≤ MΦ := div_nonneg hphi_nn (by linarith)
  have hcMin_pos : 0 < cMin := Real.sqrt_pos.2 (by positivity)
  have hcMax_pos : 0 < cMax := Real.sqrt_pos.2 (by positivity)
  have hKr_nn : 0 ≤ Kr := by positivity
  set plo := min (pes_pMin d a') (min (a' / (d : ℝ)) (pZero d))
  set i := treeRoot H X par x
  set j := treeRoot H X par y
  set rx := depth H X x
  set ry := depth H X y
  set m := rx + ry + 1
  set P := pes_candVerts H X par x y
  set pv : ℕ → V := fun k => P.getD k x
  set p := hcOcc H act J
  have hp_eq : ∀ v, SCGen.occf H act J v = p v := fun v => SCGen.occf_eq_hcOcc act J v
  obtain ⟨hPlen, -, hPch, -, hPhead, hPlast, hPfin, -, -⟩ := pes_candVerts_spec hpar hxy htr
  have hPlen' : P.length = m + 1 := by dsimp only [P, m, rx, ry]; exact hPlen
  have hΓlen : Γ.length = m := by
    have h1 := congrArg List.length hΓv
    simp only [opVerts, List.length_cons, List.length_map] at h1
    omega
  have hPmemJ : ∀ v ∈ P, v ∈ J := by
    intro v hv
    have hv' : v ∈ armSet H X par x ∪ armSet H X par y := by
      rw [← hPfin]; exact List.mem_toFinset.2 hv
    rcases mem_union.1 hv' with h | h
    · exact hux.2.2.1 h
    · exact huy.2.2.1 h
  have hiJ : i ∈ J := hPmemJ i (List.mem_of_head? hPhead)
  have hjJ : j ∈ J := hPmemJ j (List.mem_of_getLast? hPlast)
  have hxJ : x ∈ J := hux.1
  have hyJ : y ∈ J := huy.1
  obtain ⟨-, -, -, -, hnodes, -⟩ := pes_opathsN_spec hord (J.card + 1) J i j hiJ Γ hΓ
  have hpv_get : ∀ k, (hk : k < P.length) → pv k = P[k]'hk :=
    fun k hk => pes_getD_eq_getElem P x hk
  have hpv_memJ : ∀ k ≤ m, pv k ∈ J := fun k hk => by
    rw [hpv_get k (by omega)]; exact hPmemJ _ (List.getElem_mem _)
  have hpv_0 : pv 0 = i := by
    rw [hpv_get 0 (by omega)]
    have := List.head?_eq_some_iff.1 hPhead
    rcases this with ⟨t, ht⟩
    dsimp only [P]
    simp [ht]
    rfl
  have hpv_m : pv m = j := by
    rw [hpv_get m (by omega)]
    have hne : P ≠ [] := by intro h; rw [h] at hPlen'; simp at hPlen'
    have hlast_eq : P[P.length - 1]'(by omega) = j := by
      have := List.getLast?_eq_getElem? (l := P)
      rw [hPlast, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hm_eq : m = P.length - 1 := by omega
    simpa [hm_eq] using hlast_eq
  have hpv_occ : ∀ k ≤ m, 0 < p (pv k) ∧ p (pv k) < 1 := fun k hk => by
    have hb := hocc_bounds J subset_rfl (pv k) (hpv_memJ k hk)
    rw [hp_eq] at hb
    exact ⟨lt_of_lt_of_le (pes_pMin_pos hd ha') hb.1, lt_of_le_of_lt hb.2 (pes_pMax_lt_one hd)⟩
  -- Step 1: Identify `SCGen.varf H act J i * SCGen.opathW H act Γ` via (S10) and `pes_prod_kFac_cand`.
  set Slog : ℝ := ∑ h : Fin Γ.length,
    Real.log (SCGen.occf H act (Γ[h.1]'h.2).1 (Γ[h.1]'h.2).2 /
      SCGen.occf H act (J.erase ((opVerts i Γ)[h.1]'(by
        simp only [opVerts, List.length_cons, List.length_map]; omega)))
        (Γ[h.1]'h.2).2)
  have hcur_pos : ∀ h : Fin Γ.length, 0 < SCGen.occf H act (Γ[h.1]'h.2).1 (Γ[h.1]'h.2).2 := by
    intro h
    have hn := hnodes _ (List.getElem_mem h.2)
    have hsub : (Γ[h.1]'h.2).1 ⊆ J := hn.2.trans (erase_subset _ _)
    exact lt_of_lt_of_le (pes_pMin_pos hd ha') (hocc_bounds _ hsub _ hn.1).1
  have href_eq : ∀ h : Fin Γ.length,
      SCGen.occf H act (J.erase ((opVerts i Γ)[h.1]'(by
        simp only [opVerts, List.length_cons, List.length_map]; omega)))
        (Γ[h.1]'h.2).2 = p (pv (h.1 + 1)) / (1 - p (pv h.1)) := by
    intro h
    have hu_eq : (opVerts i Γ)[h.1]'(by simp only [opVerts, List.length_cons, List.length_map]; omega) =
        pv h.1 := by
      rw [hpv_get h.1 (by omega)]
      simp only [hΓv]
    have hv_eq : (Γ[h.1]'h.2).2 = pv (h.1 + 1) := by
      rw [hpv_get (h.1 + 1) (by omega)]
      have h1 : (opVerts i Γ)[h.1 + 1]'(by simp only [opVerts, List.length_cons, List.length_map]; omega) =
          (Γ[h.1]'h.2).2 := by simp [opVerts]
      rw [← h1]
      simp only [hΓv]
    rw [hu_eq, hv_eq]
    have hadj : H.Adj (pv h.1) (pv (h.1 + 1)) := by
      rw [hpv_get h.1 (by omega), hpv_get (h.1 + 1) (by omega)]
      exact (List.isChain_iff_getElem.1 hPch) h.1 (by omega)
    rw [← pes_occf_erase_adj H hact0 (hpv_memJ h.1 (by omega)) hadj, hp_eq, hp_eq]
  have href_pos : ∀ h : Fin Γ.length,
      0 < SCGen.occf H act (J.erase ((opVerts i Γ)[h.1]'(by
        simp only [opVerts, List.length_cons, List.length_map]; omega)))
        (Γ[h.1]'h.2).2 := by
    intro h
    rw [href_eq h]
    exact div_pos (hpv_occ (h.1 + 1) (by omega)).1 (by linarith [(hpv_occ h.1 (by omega)).2])
  have hprod_ref :
      (∏ h : Fin Γ.length, SCGen.occf H act (J.erase ((opVerts i Γ)[h.1]'(by
        simp only [opVerts, List.length_cons, List.length_map]; omega)))
        (Γ[h.1]'h.2).2) =
      ∏ h ∈ range m, (p (pv (h + 1)) / (1 - p (pv h))) := by
    simp_rw [href_eq]
    rw [Fin.prod_univ_eq_prod_range (fun k => p (pv (k + 1)) / (1 - p (pv k))), hΓlen]
  set Φcur := Real.sqrt (varB (p i) * varB (p j)) * kFac (p x) (p y)
  set Φnom := Real.sqrt (varB (bRef d (u i)) * varB (bRef d (u j))) * kFac (pZero d) (pZero d)
  set gx := gArm H X par p x
  set gy := gArm H X par p y
  set ax := cRef d (u i) * ((d : ℝ)⁻¹) ^ rx
  set ay := cRef d (u j) * ((d : ℝ)⁻¹) ^ ry
  have hvar_eq : SCGen.varf H act J i = varB (p (pv 0)) := by
    unfold SCGen.varf varB; rw [hp_eq, hpv_0]
  have hprod_ord : SCGen.varf H act J i * SCGen.opathW H act Γ =
      (-1 : ℝ) ^ m * (Φcur * (gx * gy) * Real.exp Slog) := by
    have hpow_neg : (-1 : ℝ) ^ Γ.length = (-1 : ℝ) ^ m := by rw [hΓlen]
    rw [pes_opathW_eq_prod H act Γ, pes_prod_div_eq_exp_sum_log hcur_pos href_pos,
      hprod_ref, hpow_neg, hvar_eq]
    have hs10 := pes_s10_id m (fun k => p (pv k)) hpv_occ
    have hkprod := pes_prod_kFac_cand (H := H) (X := X) (par := par) (x := x) (y := y) p
    dsimp only at hkprod
    rw [hpv_0, hpv_m] at hs10
    have hke : kEdge p x y = kFac (p x) (p y) := rfl
    calc varB (p (pv 0)) * ((-1 : ℝ) ^ m * ((∏ h ∈ range m, p (pv (h + 1)) / (1 - p (pv h))) *
            Real.exp Slog))
        = (-1 : ℝ) ^ m * ((varB (p (pv 0)) * ∏ h ∈ range m, p (pv (h + 1)) / (1 - p (pv h))) *
            Real.exp Slog) := by ring
      _ = (-1 : ℝ) ^ m * ((Real.sqrt (varB (p i) * varB (p j)) *
            ∏ h ∈ range m, kFac (p (pv h)) (p (pv (h + 1)))) * Real.exp Slog) := by
          rw [hpv_0, hs10]
      _ = (-1 : ℝ) ^ m * ((Real.sqrt (varB (p i) * varB (p j)) * (gx * kEdge p x y * gy)) *
            Real.exp Slog) := by rw [hkprod]
      _ = (-1 : ℝ) ^ m * (Φcur * (gx * gy) * Real.exp Slog) := by rw [hke]; dsimp only [Φcur]; ring
  -- Step 2: Express the difference and factor out `κ_R(u_i) κ_R(u_j) (-1)^m`.
  obtain ⟨hbi_lo, hbi_hi, hci_lo, hci_hi, hki_le⟩ :=
    pes_ref_param_bounds hd ha' ha'1 hui.1 hui.2
  obtain ⟨hbj_lo, hbj_hi, hcj_lo, hcj_hi, hkj_le⟩ :=
    pes_ref_param_bounds hd ha' ha'1 huj.1 huj.2
  have hnom_eq := pes_termNom_eq hd hui.1 (by linarith) huj.1 (by linarith) rx ry
  have hdiff_eq : pes_kappaR d (u i) * pes_kappaR d (u j) *
        SCGen.varf H act J i * SCGen.opathW H act Γ - pes_termNom H X d (x, y) =
      pes_kappaR d (u i) * pes_kappaR d (u j) * (-1 : ℝ) ^ m *
        (Φcur * (gx * gy) * Real.exp Slog - Φnom * (ax * ay)) := by
    unfold pes_termNom
    rw [mul_assoc (pes_kappaR d (u i) * pes_kappaR d (u j)), hprod_ord, hnom_eq]
    dsimp only [Φnom, ax, ay, m, rx, ry, i, j]
    ring
  have hdiff_abs : |pes_kappaR d (u i) * pes_kappaR d (u j) *
        SCGen.varf H act J i * SCGen.opathW H act Γ - pes_termNom H X d (x, y)| ≤
      Kkap ^ 2 * |Φcur * (gx * gy) * Real.exp Slog - Φnom * (ax * ay)| := by
    rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hkk : |pes_kappaR d (u i)| * |pes_kappaR d (u j)| ≤ Kkap ^ 2 := by
      rw [sq]; exact mul_le_mul hki_le hkj_le (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right hkk (abs_nonneg _)
  -- Step 3: Bound `Φcur`, `|Φcur - Φnom|`, ratios `ay/ax, ax/ay`, and the 3 telescopic pieces.
  have hp_in : ∀ v ∈ J, plo ≤ p v ∧ p v ≤ phi := fun v hv => by
    have hb := hocc_bounds J subset_rfl v hv
    rw [hp_eq] at hb
    exact ⟨le_trans (min_le_left _ _) hb.1, le_trans hb.2 (le_max_left _ _)⟩
  have hp0_in : plo ≤ pZero d ∧ pZero d ≤ phi := by
    refine ⟨le_trans (min_le_right _ _) (min_le_right _ _), ?_⟩
    refine le_trans ?_ (le_max_right _ _)
    unfold pZero
    exact div_le_div_of_nonneg_left zero_le_one hdpos (by linarith)
  have hbi_in : plo ≤ bRef d (u i) ∧ bRef d (u i) ≤ phi :=
    ⟨le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hbi_lo),
      le_trans hbi_hi (le_max_right _ _)⟩
  have hbj_in : plo ≤ bRef d (u j) ∧ bRef d (u j) ≤ phi :=
    ⟨le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hbj_lo),
      le_trans hbj_hi (le_max_right _ _)⟩
  have hplo_nn : 0 ≤ plo := le_min (pes_pMin_pos hd ha').le (le_min (by positivity) hp0_pos.le)
  have hΦcur_nn : 0 ≤ Φcur := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hΦcur_le : Φcur ≤ MΦ := by
    have hvb : ∀ v ∈ J, varB (p v) ≤ 1 := fun v hv => by
      have h1 := hp_in v hv
      have h0 : 0 ≤ p v := le_trans hplo_nn h1.1
      have h2 : p v ≤ 1 := le_trans h1.2 hphi_lt1.le
      unfold varB; nlinarith
    have hsv : Real.sqrt (varB (p i) * varB (p j)) ≤ 1 := by
      calc Real.sqrt (varB (p i) * varB (p j))
          ≤ Real.sqrt (1 * 1) := Real.sqrt_le_sqrt (mul_le_mul (hvb i hiJ) (hvb j hjJ)
            (mul_nonneg (le_trans (pes_pMin_pos hd ha').le (by rw [← hp_eq]; exact (hocc_bounds J subset_rfl j hjJ).1))
              (by linarith [(hp_in j hjJ).2, hphi_lt1])) zero_le_one)
        _ = 1 := by simp
    have hkx : kFac (p x) (p y) ≤ MΦ := by
      have hx_in := hp_in x hxJ
      have hy_in := hp_in y hyJ
      have hx0 : 0 ≤ p x := le_trans hplo_nn hx_in.1
      have hy0 : 0 ≤ p y := le_trans hplo_nn hy_in.1
      have hq : p x * p y / ((1 - p x) * (1 - p y)) ≤ MΦ ^ 2 := by
        dsimp only [MΦ]
        rw [div_pow, sq, sq]
        exact div_le_div₀ (by positivity) (mul_le_mul hx_in.2 hy_in.2 hy0 hphi_nn)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul (by linarith [hx_in.2]) (by linarith [hy_in.2]) (by linarith) (by linarith [hx_in.2]))
      calc kFac (p x) (p y) ≤ Real.sqrt (MΦ ^ 2) := Real.sqrt_le_sqrt hq
        _ = MΦ := Real.sqrt_sq hMΦ_nn
    calc Φcur = Real.sqrt (varB (p i) * varB (p j)) * kFac (p x) (p y) := rfl
      _ ≤ 1 * MΦ := mul_le_mul hsv hkx (Real.sqrt_nonneg _) zero_le_one
      _ = MΦ := one_mul _
  have hΦ_diff : |Φcur - Φnom| ≤
      LΦ * (|p i - bRef d (u i)| + |p j - bRef d (u j)| + |p x - pZero d| + |p y - pZero d|) :=
    hPhi_lip (p i) (p j) (p x) (p y) (bRef d (u i)) (bRef d (u j)) (pZero d) (pZero d)
      (hp_in i hiJ).1 (hp_in i hiJ).2 (hp_in j hjJ).1 (hp_in j hjJ).2
      (hp_in x hxJ).1 (hp_in x hxJ).2 (hp_in y hyJ).1 (hp_in y hyJ).2
      hbi_in.1 hbi_in.2 hbj_in.1 hbj_in.2 hp0_in.1 hp0_in.2 hp0_in.1 hp0_in.2
  -- Ratio bounds `ay / ax ≤ Kr`, `ax / ay ≤ Kr`.
  obtain ⟨hadj_xy, hxr, hyr⟩ := SCArms.N.a7_unus_chordPair hxy
  have hrx_le : rx ≤ ry + 1 := SCForest.N.fd_depth_adj_le hyr hadj_xy
  have hry_le : ry ≤ rx + 1 := SCForest.N.fd_depth_adj_le hxr hadj_xy.symm
  have hd_inv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hax_pos : 0 < ax := mul_pos (lt_of_lt_of_le hcMin_pos hci_lo) (by positivity)
  have hay_pos : 0 < ay := mul_pos (lt_of_lt_of_le hcMin_pos hcj_lo) (by positivity)
  have hay_div_ax : ay / ax ≤ Kr := by
    have hpow_le : ((d : ℝ)⁻¹) ^ ry ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ rx := by
      have h1 : ((d : ℝ)⁻¹) ^ (ry + 1) ≤ ((d : ℝ)⁻¹) ^ rx :=
        pow_le_pow_of_le_one (by positivity) hd_inv_le1 hrx_le
      calc ((d : ℝ)⁻¹) ^ ry = (d : ℝ) * ((d : ℝ)⁻¹) ^ (ry + 1) := by
            rw [pow_succ]; field_simp
        _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ rx := mul_le_mul_of_nonneg_left h1 hdpos.le
    rw [div_le_iff₀ hax_pos]
    calc ay = cRef d (u j) * ((d : ℝ)⁻¹) ^ ry := rfl
      _ ≤ cMax * ((d : ℝ) * ((d : ℝ)⁻¹) ^ rx) :=
          mul_le_mul hcj_hi hpow_le (by positivity) hcMax_pos.le
      _ = Kr * (cMin * ((d : ℝ)⁻¹) ^ rx) := by dsimp only [Kr]; field_simp
      _ ≤ Kr * (cRef d (u i) * ((d : ℝ)⁻¹) ^ rx) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hci_lo (by positivity)) hKr_nn
  have hax_div_ay : ax / ay ≤ Kr := by
    have hpow_le : ((d : ℝ)⁻¹) ^ rx ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ ry := by
      have h1 : ((d : ℝ)⁻¹) ^ (rx + 1) ≤ ((d : ℝ)⁻¹) ^ ry :=
        pow_le_pow_of_le_one (by positivity) hd_inv_le1 hry_le
      calc ((d : ℝ)⁻¹) ^ rx = (d : ℝ) * ((d : ℝ)⁻¹) ^ (rx + 1) := by
            rw [pow_succ]; field_simp
        _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ ry := mul_le_mul_of_nonneg_left h1 hdpos.le
    rw [div_le_iff₀ hay_pos]
    calc ax = cRef d (u i) * ((d : ℝ)⁻¹) ^ rx := rfl
      _ ≤ cMax * ((d : ℝ) * ((d : ℝ)⁻¹) ^ ry) :=
          mul_le_mul hci_hi hpow_le (by positivity) hcMax_pos.le
      _ = Kr * (cMin * ((d : ℝ)⁻¹) ^ ry) := by dsimp only [Kr]; field_simp
      _ ≤ Kr * (cRef d (u j) * ((d : ℝ)⁻¹) ^ ry) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcj_lo (by positivity)) hKr_nn
  have hgx0 : 0 ≤ gx := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hgy0 : 0 ≤ gy := prod_nonneg fun _ _ => Real.sqrt_nonneg _
  set αx := alphaArm H X par δ (wStar H X par J) x y
  set αy := alphaArm H X par δ (wStar H X par J) y x
  have hαx0 : 0 ≤ αx := alphaArm_nonneg H X par δ (wStar H X par J) x y
  have hαy0 : 0 ≤ αy := alphaArm_nonneg H X par δ (wStar H X par J) y x
  set Sx := s9Term H X d par u p (wStar H X par J) A δ (x, y)
  set Sy := s9Term H X d par u p (wStar H X par J) A δ (y, x)
  have hax_sq : ax ^ 2 = cRef d (u i) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * rx) := by
    dsimp only [ax]; rw [mul_pow, ← pow_mul, mul_comm rx 2]
  have hay_sq : ay ^ 2 = cRef d (u j) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * ry) := by
    dsimp only [ay]; rw [mul_pow, ← pow_mul, mul_comm ry 2]
  have hSx_parts : |gx ^ 2 - ax ^ 2| + gx ^ 2 * (Real.exp (A * αx) - 1) +
      ((d : ℝ)⁻¹) ^ (2 * rx) * (|p x - pZero d| + |p i - bRef d (u i)|) = Sx := by
    dsimp only [Sx, s9Term, gx, αx, rx, i]; rw [hax_sq]
  have hSy_parts : |gy ^ 2 - ay ^ 2| + gy ^ 2 * (Real.exp (A * αy) - 1) +
      ((d : ℝ)⁻¹) ^ (2 * ry) * (|p y - pZero d| + |p j - bRef d (u j)|) = Sy := by
    dsimp only [Sy, s9Term, gy, αy, ry, j]; rw [hay_sq]
  have hax_sq_le : ax ^ 2 ≤ cMax ^ 2 * ((d : ℝ)⁻¹) ^ (2 * rx) := by
    rw [hax_sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_trans hcMin_pos.le hci_lo) hci_hi 2) (by positivity)
  have hay_sq_le : ay ^ 2 ≤ cMax ^ 2 * ((d : ℝ)⁻¹) ^ (2 * ry) := by
    rw [hay_sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_trans hcMin_pos.le hcj_lo) hcj_hi 2) (by positivity)
  have hΦ_diff' : |Φcur - Φnom| ≤
      LΦ * ((|p x - pZero d| + |p i - bRef d (u i)|) +
        (|p y - pZero d| + |p j - bRef d (u j)|)) := by
    have hrew : |p i - bRef d (u i)| + |p j - bRef d (u j)| + |p x - pZero d| + |p y - pZero d| =
        (|p x - pZero d| + |p i - bRef d (u i)|) + (|p y - pZero d| + |p j - bRef d (u j)|) := by
      ring
    rwa [hrew] at hΦ_diff
  have hSlog_abs : |Slog| ≤ CS11 * (αx + αy) :=
    (abs_sum_le_sum_abs _ _).trans hS11
  have hinner : |Φcur * (gx * gy) * Real.exp Slog - Φnom * (ax * ay)| ≤
      (3 * MΦ * Kr + LΦ * Kr * cMax ^ 2) * (Sx + Sy) :=
    pes_surviving_alg hΦcur_nn hΦcur_le hMΦ_nn hΦ_diff' hLΦ0 hgx0 hgy0 hax_pos hay_pos
      hay_div_ax hax_div_ay hKr_nn hcMax_pos.le (by positivity) (by positivity)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      hax_sq_le hay_sq_le hCS11_0 hA_CS11 hαx0 hαy0 hSlog_abs hSx_parts hSy_parts
  calc |pes_kappaR d (u i) * pes_kappaR d (u j) *
          SCGen.varf H act J i * SCGen.opathW H act Γ - pes_termNom H X d (x, y)|
      ≤ Kkap ^ 2 * |Φcur * (gx * gy) * Real.exp Slog - Φnom * (ax * ay)| := hdiff_abs
    _ ≤ Kkap ^ 2 * ((3 * MΦ * Kr + LΦ * Kr * cMax ^ 2) * (Sx + Sy)) :=
        mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
    _ = Csurv * (Sx + Sy) := by dsimp only [Csurv]; ring

/-- Pointwise bound for a killed usable-both-sides chord (`α_x + α_y ≥ 1`, `proof/sparse.md:184`). -/
private lemma pes_pointwise_killed {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {X : Finset V} {d : ℕ} (hd : 2 ≤ d)
    {a' A₀ A δ : ℝ} (ha' : 0 < a') (ha'1 : a' ≤ 1) (hA₀ : 1 ≤ A₀) (hAA₀ : A₀ ≤ A)
    {par : V → Option V} {u p : V → ℝ} {Wset : Finset V}
    {x y : V} (hxy : (x, y) ∈ chordPairs H X par)
    (hui : 0 ≤ u (treeRoot H X par x) ∧ u (treeRoot H X par x) ≤ 1 - a')
    (huj : 0 ≤ u (treeRoot H X par y) ∧ u (treeRoot H X par y) ≤ 1 - a')
    (hα : 1 ≤ alphaArm H X par δ Wset x y + alphaArm H X par δ Wset y x) :
    let c₀ := (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹)
    let cMin := Real.sqrt ((a' / (2 * (d : ℝ))) / varB (pZero d))
    let Ckill := (c₀ / cMin ^ 2) * max 1 ((Real.exp (A₀ / 2) - 1)⁻¹)
    |0 - pes_termNom H X d (x, y)| ≤
      Ckill * (s9Term H X d par u p Wset A δ (x, y) +
        s9Term H X d par u p Wset A δ (y, x)) := by
  intro c₀ cMin Ckill
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0_pos : 0 < pZero d := by unfold pZero; positivity
  have hp0_lt1 : pZero d < 1 := by unfold pZero; rw [div_lt_one (by linarith)]; linarith
  have hv0 : 0 < varB (pZero d) := mul_pos hp0_pos (by linarith)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    have h1 : (0 : ℝ) < 1 - 1 / ((d : ℝ) + 1) := by
      have : 1 / ((d : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    positivity
  have hcMin_pos : 0 < cMin := Real.sqrt_pos.2 (by positivity)
  have he₀_pos : 0 < Real.exp (A₀ / 2) - 1 := by
    have : (1 : ℝ) < Real.exp (A₀ / 2) := Real.one_lt_exp_iff.2 (by linarith)
    linarith
  obtain ⟨hadj, hxr, hyr⟩ := SCArms.N.a7_unus_chordPair hxy
  have hrx_le : depth H X x ≤ depth H X y + 1 := SCForest.N.fd_depth_adj_le hyr hadj
  have hry_le : depth H X y ≤ depth H X x + 1 := SCForest.N.fd_depth_adj_le hxr hadj.symm
  have hd_inv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hnom_abs : |0 - pes_termNom H X d (x, y)| =
      c₀ * ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) := by
    unfold pes_termNom
    rw [zero_sub, abs_neg, abs_mul, abs_of_pos hc₀_pos, abs_pow, abs_neg,
      abs_of_nonneg (by positivity)]
  have hA0 : 0 ≤ A := by linarith
  have hSx_nn := pes_s9Term_nonneg H X d par u p Wset hA0 δ (x, y)
  have hSy_nn := pes_s9Term_nonneg H X d par u p Wset hA0 δ (y, x)
  have hside : ∀ (z w : V), 2 * depth H X z ≤ depth H X x + depth H X y + 1 →
      0 ≤ u (treeRoot H X par z) → u (treeRoot H X par z) ≤ 1 - a' →
      1 / 2 ≤ alphaArm H X par δ Wset z w →
      |0 - pes_termNom H X d (x, y)| ≤ Ckill * s9Term H X d par u p Wset A δ (z, w) := by
    intro z w h2z huz0 huz1 hαz
    have hcz : cMin ≤ cRef d (u (treeRoot H X par z)) :=
      (pes_ref_param_bounds hd ha' ha'1 huz0 huz1).2.2.1
    set az2 := cRef d (u (treeRoot H X par z)) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X z)
    set gz2 := gArm H X par p z ^ 2
    have hnom_le_az2 : |0 - pes_termNom H X d (x, y)| ≤ (c₀ / cMin ^ 2) * az2 := by
      rw [hnom_abs]
      have hpow : ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) ≤
          ((d : ℝ)⁻¹) ^ (2 * depth H X z) :=
        pow_le_pow_of_le_one (by positivity) hd_inv_le1 h2z
      have hcsq : cMin ^ 2 ≤ cRef d (u (treeRoot H X par z)) ^ 2 :=
        pow_le_pow_left₀ hcMin_pos.le hcz 2
      calc c₀ * ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1)
          ≤ c₀ * ((d : ℝ)⁻¹) ^ (2 * depth H X z) := mul_le_mul_of_nonneg_left hpow hc₀_pos.le
        _ = (c₀ / cMin ^ 2) * (cMin ^ 2 * ((d : ℝ)⁻¹) ^ (2 * depth H X z)) := by field_simp
        _ ≤ (c₀ / cMin ^ 2) * az2 :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcsq (by positivity)) (by positivity)
    have hexp_ge : Real.exp (A₀ / 2) - 1 ≤ Real.exp (A * alphaArm H X par δ Wset z w) - 1 := by
      gcongr; nlinarith
    have hgz_le : gz2 ≤ (Real.exp (A₀ / 2) - 1)⁻¹ *
        (gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1)) := by
      have h1 : gz2 * (Real.exp (A₀ / 2) - 1) ≤
          gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1) :=
        mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)
      calc gz2 = (Real.exp (A₀ / 2) - 1)⁻¹ * (gz2 * (Real.exp (A₀ / 2) - 1)) := by
            field_simp [he₀_pos.ne']
        _ ≤ (Real.exp (A₀ / 2) - 1)⁻¹ *
            (gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 he₀_pos.le)
    have haz2_le : az2 ≤ max 1 ((Real.exp (A₀ / 2) - 1)⁻¹) *
        s9Term H X d par u p Wset A δ (z, w) := by
      set M := max 1 ((Real.exp (A₀ / 2) - 1)⁻¹)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hMe : (Real.exp (A₀ / 2) - 1)⁻¹ ≤ M := le_max_right _ _
      have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X z) *
          (|p z - pZero d| + |p (treeRoot H X par z) - bRef d (u (treeRoot H X par z))|) :=
        mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      have h4 : 0 ≤ gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1) :=
        mul_nonneg (sq_nonneg _) (le_trans he₀_pos.le hexp_ge)
      have hdiff : az2 ≤ |gz2 - az2| + gz2 := by linarith [neg_le_abs (gz2 - az2)]
      have hsum : |gz2 - az2| + (Real.exp (A₀ / 2) - 1)⁻¹ *
            (gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1)) ≤
          M * (|gz2 - az2| + gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1)) := by
        rw [mul_add]
        exact add_le_add (by nlinarith [abs_nonneg (gz2 - az2)])
          (mul_le_mul_of_nonneg_right hMe h4)
      have hs9_ge : |gz2 - az2| + gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1) ≤
          s9Term H X d par u p Wset A δ (z, w) := by
        unfold s9Term; dsimp only [gz2, az2]; linarith
      calc az2 ≤ |gz2 - az2| + gz2 := hdiff
        _ ≤ |gz2 - az2| + (Real.exp (A₀ / 2) - 1)⁻¹ *
            (gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1)) := by linarith
        _ ≤ M * (|gz2 - az2| + gz2 * (Real.exp (A * alphaArm H X par δ Wset z w) - 1)) := hsum
        _ ≤ M * s9Term H X d par u p Wset A δ (z, w) :=
            mul_le_mul_of_nonneg_left hs9_ge (by linarith)
    calc |0 - pes_termNom H X d (x, y)|
        ≤ (c₀ / cMin ^ 2) * az2 := hnom_le_az2
      _ ≤ (c₀ / cMin ^ 2) * (max 1 ((Real.exp (A₀ / 2) - 1)⁻¹) *
            s9Term H X d par u p Wset A δ (z, w)) :=
          mul_le_mul_of_nonneg_left haz2_le (by positivity)
      _ = Ckill * s9Term H X d par u p Wset A δ (z, w) := by dsimp only [Ckill]; ring
  have hCkill_nn : 0 ≤ Ckill := by
    dsimp only [Ckill]
    exact mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  rcases le_or_gt (1 / 2 : ℝ) (alphaArm H X par δ Wset x y) with hx_ge | hx_lt
  · exact (hside x y (by omega) hui.1 hui.2 hx_ge).trans
      (mul_le_mul_of_nonneg_left (by linarith) hCkill_nn)
  · exact (hside y x (by omega) huj.1 huj.2 (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hCkill_nn)

/-- Rewriting `pes_covSingleR - NMat` as a sum over directed chords between trees `i` and `j`. -/
private lemma pes_covSingle_eq_chord_sum {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y' : Finset V} (hY'X : Y' ⊆ X)
    {d : ℕ} {par : V → Option V} (hpar : IsBFSForest H X par)
    {act u : V → ℝ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {J : Finset V} {i j : V} (hiY' : i ∈ Y') (hjY' : j ∈ Y') (hij : i ≠ j) (hiJ : i ∈ J) :
    pes_covSingleR H X d par act ord J u i j - NMat H X d par i j =
      ∑ xy ∈ (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i ∧
          treeRoot H X par xy.2 = j),
        (pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy) := by
  classical
  set Cij := (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i ∧
    treeRoot H X par xy.2 = j)
  set Lij := (SCGen.opaths ord J i j).filter (fun Γ => nChords H X par i Γ = 1)
  set coeff := pes_kappaR d (u i) * pes_kappaR d (u j) * SCGen.varf H act J i
  have hN : NMat H X d par i j = ∑ xy ∈ Cij, pes_termNom H X d xy := by
    unfold NMat pes_termNom
    rw [if_neg hij, mul_sum]
    refine sum_congr ?_ fun _ _ => rfl
    ext xy
    simp only [Cij, chordPairs, mem_filter, mem_univ, true_and]
  have hLnd : Lij.Nodup := (pes_opaths_nodup hord J i j).filter _
  have hCov_fin : pes_covSingleR H X d par act ord J u i j =
      ∑ Γ ∈ Lij.toFinset, coeff * SCGen.opathW H act Γ := by
    unfold pes_covSingleR
    dsimp only [coeff, Lij]
    rw [← List.sum_toFinset _ hLnd, mul_sum]
  set Csurv := Cij.filter (fun xy => ∃ Γ ∈ pes_survList H X par ord J xy,
    opVerts (treeRoot H X par xy.1) Γ = pes_candVerts H X par xy.1 xy.2)
  have hOrd_sub : ∑ xy ∈ Cij, pes_termOrd H X d par act ord J u xy =
      ∑ xy ∈ Csurv, pes_termOrd H X d par act ord J u xy := by
    rw [← sum_filter_add_sum_filter_not Cij (fun xy => ∃ Γ ∈ pes_survList H X par ord J xy,
      opVerts (treeRoot H X par xy.1) Γ = pes_candVerts H X par xy.1 xy.2)]
    have h0 : ∑ xy ∈ Cij.filter (fun xy => ¬ ∃ Γ ∈ pes_survList H X par ord J xy,
        opVerts (treeRoot H X par xy.1) Γ = pes_candVerts H X par xy.1 xy.2),
        pes_termOrd H X d par act ord J u xy = 0 :=
      sum_eq_zero fun xy hxy => by
        unfold pes_termOrd; rw [dif_neg (mem_filter.1 hxy).2]
    rw [h0, add_zero]
  have hbij : ∑ xy ∈ Csurv, pes_termOrd H X d par act ord J u xy =
      ∑ Γ ∈ Lij.toFinset, coeff * SCGen.opathW H act Γ := by
    refine Finset.sum_bij (fun xy hxy => Classical.choose (mem_filter.1 hxy).2) ?_ ?_ ?_ ?_
    · intro xy hxy
      have hspec := Classical.choose_spec (mem_filter.1 hxy).2
      obtain ⟨htr1, htr2⟩ := (mem_filter.1 (mem_filter.1 hxy).1).2
      rw [List.mem_toFinset]
      have hsurv : pes_survList H X par ord J xy = Lij := by
        unfold pes_survList; rw [htr1, htr2]
      rw [← hsurv]
      exact hspec.1
    · intro xy₁ h₁ xy₂ h₂ heq
      have hspec₁ := Classical.choose_spec (mem_filter.1 h₁).2
      have hspec₂ := Classical.choose_spec (mem_filter.1 h₂).2
      obtain ⟨hcp₁, htr1₁, htr2₁⟩ := mem_filter.1 (mem_filter.1 h₁).1
      obtain ⟨hcp₂, htr1₂, htr2₂⟩ := mem_filter.1 (mem_filter.1 h₂).1
      have h1' : opVerts i (Classical.choose (mem_filter.1 h₁).2) =
          pes_candVerts H X par xy₁.1 xy₁.2 := by rw [← htr1₁]; exact hspec₁.2
      have h2' : opVerts i (Classical.choose (mem_filter.1 h₂).2) =
          pes_candVerts H X par xy₂.1 xy₂.2 := by rw [← htr1₂]; exact hspec₂.2
      have hcv : pes_candVerts H X par xy₁.1 xy₁.2 = pes_candVerts H X par xy₂.1 xy₂.2 := by
        rw [← h1', ← h2', heq]
      have hear : SCForest.N.fdEar H X par xy₁.1 xy₁.2 [] =
          SCForest.N.fdEar H X par xy₂.1 xy₂.2 [] := by
        simpa [SCForest.N.fdEar, pes_candVerts] using hcv
      obtain ⟨-, hxr₁, hyr₁⟩ := SCArms.N.a7_unus_chordPair hcp₁
      obtain ⟨-, hxr₂, hyr₂⟩ := SCArms.N.a7_unus_chordPair hcp₂
      obtain ⟨e1, e2⟩ := SCForest.N.fd_ear_inj hpar hxr₁ hyr₁ hxr₂ hyr₂
        (by rw [htr1₁, htr2₁]; exact hij) (by rw [htr1₂, htr2₂]; exact hij) hear
      exact Prod.ext e1 e2
    · intro Γ hΓ
      have hΓL : Γ ∈ Lij := List.mem_toFinset.1 hΓ
      obtain ⟨hΓop, hΓ1⟩ := List.mem_filter.1 hΓL
      simp only [decide_eq_true_eq] at hΓ1
      obtain ⟨xy, hxy_cp, htr1, htr2, hv, -, -⟩ :=
        pes_single_crossing_eq_cand hY'X hpar hord hiY' hjY' hij hiJ hΓop hΓ1
      have hxy_Cij : xy ∈ Cij := mem_filter.2 ⟨hxy_cp, htr1, htr2⟩
      have hsurv : pes_survList H X par ord J xy = Lij := by
        unfold pes_survList; rw [htr1, htr2]
      have hex : ∃ Γ' ∈ pes_survList H X par ord J xy,
          opVerts (treeRoot H X par xy.1) Γ' = pes_candVerts H X par xy.1 xy.2 :=
        ⟨Γ, by rwa [hsurv], by rwa [htr1]⟩
      refine ⟨xy, mem_filter.2 ⟨hxy_Cij, hex⟩, ?_⟩
      have hspec := Classical.choose_spec hex
      have hchL : Classical.choose hex ∈ Lij := hsurv ▸ hspec.1
      have hch_op : Classical.choose hex ∈ SCGen.opaths ord J i j := (List.mem_filter.1 hchL).1
      have hv_eq : opVerts i (Classical.choose hex) = opVerts i Γ := by
        rw [hv, ← htr1, hspec.2]
      exact pes_opaths_eq_of_verts hord hch_op hΓop (List.cons.inj hv_eq).2
    · intro xy hxy
      obtain ⟨htr1, htr2⟩ := (mem_filter.1 (mem_filter.1 hxy).1).2
      unfold pes_termOrd
      rw [dif_pos (mem_filter.1 hxy).2]
      dsimp only [coeff]
      congr 1
      rw [htr1, htr2]
  rw [hCov_fin, ← hbij, ← hOrd_sub, hN, ← sum_sub_distrib]

/-- Aggregate the chordwise bounds over `i ∈ Y', j ∈ Y'.erase i` into `Cfinal * peBudget`. -/
private lemma pes_chord_sum_bound {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y' Y D ω : Finset V} {d : ℕ} (hd : 2 ≤ d)
    {a A δ Cuse c₀ : ℝ} (ha : 0 < a) (hA0 : 0 ≤ A) (hCuse0 : 0 ≤ Cuse) (hc₀_pos : 0 < c₀)
    (hc₀_eq : c₀ = (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹))
    {par : V → Option V} (hpar : IsBFSForest H X par)
    (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X) (hfar : FarFromD H D Y')
    {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (hboth_pt : ∀ xy ∈ chordPairs H X par,
        treeRoot H X par xy.1 ∈ Y' → treeRoot H X par xy.2 ∈ Y' →
        treeRoot H X par xy.1 ≠ treeRoot H X par xy.2 →
        Usable H X par (jSet H (extAct d X u) D ω) Y' xy →
        Usable H X par (jSet H (extAct d X u) D ω) Y' (xy.2, xy.1) →
      |pes_termOrd H X d par (extAct d X u) ord (jSet H (extAct d X u) D ω) u xy -
        pes_termNom H X d xy| ≤
        Cuse * (s9Term H X d par u
            (hcOcc H (extAct d X u) (jSet H (extAct d X u) D ω))
            (wStar H X par (jSet H (extAct d X u) D ω)) A δ xy +
          s9Term H X d par u
            (hcOcc H (extAct d X u) (jSet H (extAct d X u) D ω))
            (wStar H X par (jSet H (extAct d X u) D ω)) A δ (xy.2, xy.1))) :
    ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ‖covSingle H X d par (actLab X d u Y' (cl u)) ord
            (jSet H (extAct d X u) D ω) (cl u) i j -
          (NMat H X d par i j : ℂ)‖ ≤
      max (2 * Cuse) (2 * c₀) * peBudget H X d par u Y' Y D A δ 1 ω := by
  classical
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  set act := extAct d X u
  set J := jSet H act D ω
  set Cfinal := max (2 * Cuse) (2 * c₀)
  have hCfinal0 : 0 ≤ Cfinal := le_trans (by positivity) (le_max_right _ _)
  have hpair_le : ∀ i ∈ Y', ∀ j ∈ Y'.erase i,
      ‖covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j -
        (NMat H X d par i j : ℂ)‖ ≤
      ∑ xy ∈ (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i ∧
          treeRoot H X par xy.2 = j),
        |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| := by
    intro i hiY' j hj_er
    obtain ⟨hji, hjY'⟩ := mem_erase.1 hj_er
    have hij : i ≠ j := hji.symm
    have hiJ : i ∈ J := pes_mem_jSet_of_Y' H hd ha hY'Y hYX hfar hu hiY'
    rw [pes_actLab_cl_eq hY'X, pes_covSingle_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, pes_covSingle_eq_chord_sum hY'X hpar hord hiY' hjY' hij hiJ]
    exact abs_sum_le_sum_abs _ _
  set Call := (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 ∈ Y' ∧
    treeRoot H X par xy.2 ∈ Y' ∧ treeRoot H X par xy.1 ≠ treeRoot H X par xy.2)
  have hsum_eq : ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
        ∑ xy ∈ (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i ∧
            treeRoot H X par xy.2 = j),
          |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| =
      ∑ xy ∈ Call, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| := by
    have h1 : ∀ i ∈ Y',
        ∑ j ∈ Y'.erase i,
          ∑ xy ∈ (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i ∧
              treeRoot H X par xy.2 = j),
            |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| =
        ∑ xy ∈ (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i ∧
            treeRoot H X par xy.2 ∈ Y' ∧ treeRoot H X par xy.1 ≠ treeRoot H X par xy.2),
          |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| := by
      intro i _
      rw [← sum_biUnion]
      · refine sum_congr ?_ fun _ _ => rfl
        ext xy
        simp only [mem_biUnion, mem_erase, mem_filter]
        constructor
        · rintro ⟨j, ⟨hji, hjY'⟩, hcp, htr1, htr2⟩
          exact ⟨hcp, htr1, htr2 ▸ hjY', by rw [htr1, htr2]; exact hji.symm⟩
        · rintro ⟨hcp, htr1, hjY', hne⟩
          exact ⟨treeRoot H X par xy.2, ⟨by rw [← htr1]; exact hne.symm, hjY'⟩, hcp, htr1, rfl⟩
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro xy h1 h2
        exact hne ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2)
    rw [sum_congr rfl h1, ← sum_biUnion]
    · refine sum_congr ?_ fun _ _ => rfl
      ext xy
      simp only [Call, mem_biUnion, mem_filter]
      constructor
      · rintro ⟨i, hiY', hcp, htr1, hjY', hne⟩
        exact ⟨hcp, htr1 ▸ hiY', hjY', hne⟩
      · rintro ⟨hcp, hiY', hjY', hne⟩
        exact ⟨treeRoot H X par xy.1, hiY', hcp, rfl, hjY', hne⟩
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro xy h1 h2
      exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)
  set Cboth := Call.filter (fun xy => Usable H X par J Y' xy ∧ Usable H X par J Y' (xy.2, xy.1))
  set Cnot := Call.filter (fun xy => ¬ (Usable H X par J Y' xy ∧ Usable H X par J Y' (xy.2, xy.1)))
  have hsplit_sum : ∑ xy ∈ Call, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| =
      (∑ xy ∈ Cboth, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy|) +
      ∑ xy ∈ Cnot, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| :=
    (sum_filter_add_sum_filter_not Call
      (fun xy => Usable H X par J Y' xy ∧ Usable H X par J Y' (xy.2, xy.1))
      (fun xy => |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy|)).symm
  set Uuse := (chordPairs H X par).filter (Usable H X par J Y')
  have hboth_sum : ∑ xy ∈ Cboth, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| ≤
      2 * Cuse * ∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy := by
    have hpt : ∀ xy ∈ Cboth,
        |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| ≤
          Cuse * (s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy +
            s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ (xy.2, xy.1)) := by
      intro xy hxy
      obtain ⟨hCall, hux, huy⟩ := mem_filter.1 hxy
      obtain ⟨hcp, hiY', hjY', htr⟩ := mem_filter.1 hCall
      exact hboth_pt xy hcp hiY' hjY' htr hux huy
    have h1 : ∑ xy ∈ Cboth, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy ≤
        ∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy :=
      sum_le_sum_of_subset_of_nonneg
        (fun xy hxy => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hxy).1).1, (mem_filter.1 hxy).2.1⟩)
        fun xy _ _ => pes_s9Term_nonneg H X d par u (hcOcc H act J) (wStar H X par J) (A := A) hA0 δ xy
    have h2 : ∑ xy ∈ Cboth, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ (xy.2, xy.1) ≤
        ∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy := by
      have hinj : Set.InjOn Prod.swap (Cboth : Set (V × V)) :=
        fun _ _ _ _ h => Prod.swap_injective h
      have himg : Cboth.image Prod.swap ⊆ Uuse := by
        intro p hp
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hp
        obtain ⟨hCall, -, huy⟩ := mem_filter.1 hxy
        have hcp : (x, y) ∈ chordPairs H X par := (mem_filter.1 hCall).1
        have hcp' : (y, x) ∈ chordPairs H X par := by
          simp only [chordPairs, mem_filter, mem_univ, true_and] at hcp ⊢
          rwa [Sym2.eq_swap]
        exact mem_filter.2 ⟨hcp', huy⟩
      calc ∑ xy ∈ Cboth, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ (xy.2, xy.1)
          = ∑ xy ∈ Cboth.image Prod.swap,
              s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy :=
            (sum_image hinj).symm
        _ ≤ ∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy :=
            sum_le_sum_of_subset_of_nonneg himg fun xy _ _ =>
              pes_s9Term_nonneg H X d par u (hcOcc H act J) (wStar H X par J) (A := A) hA0 δ xy
    calc ∑ xy ∈ Cboth, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy|
        ≤ ∑ xy ∈ Cboth, Cuse * (s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy +
            s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ (xy.2, xy.1)) :=
          sum_le_sum hpt
      _ = Cuse * ((∑ xy ∈ Cboth, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy) +
            ∑ xy ∈ Cboth, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ (xy.2, xy.1)) := by
          rw [← mul_sum, sum_add_distrib]
      _ ≤ Cuse * ((∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy) +
            ∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCuse0
      _ = 2 * Cuse * ∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy := by
          ring
  set Unot := (chordPairs H X par).filter (fun xy => ¬ Usable H X par J Y' xy ∧
    treeRoot H X par xy.1 ∉ Y \ Y')
  have hnot_pt : ∀ xy ∈ Cnot,
      |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| ≤
        c₀ * ((if xy ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) +
          (if (xy.2, xy.1) ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2) else 0)) := by
    intro xy hxy
    rcases xy with ⟨x, y⟩
    obtain ⟨hCall, hnotu⟩ := mem_filter.1 hxy
    obtain ⟨hcp, hiY', hjY', htr⟩ := mem_filter.1 hCall
    have hno : ¬ ∃ Γ ∈ pes_survList H X par ord J (x, y),
        opVerts (treeRoot H X par x) Γ = pes_candVerts H X par x y := by
      rintro ⟨Γ, hΓ, hv⟩
      obtain ⟨hΓop, hΓ1⟩ := List.mem_filter.1 hΓ
      simp only [decide_eq_true_eq] at hΓ1
      have hiJ : treeRoot H X par x ∈ J := pes_mem_jSet_of_Y' H hd ha hY'Y hYX hfar hu hiY'
      obtain ⟨xy', hcp', htr1', htr2', hv', hux', huy'⟩ :=
        pes_single_crossing_eq_cand hY'X hpar hord hiY' hjY' htr hiJ hΓop hΓ1
      have hear : SCForest.N.fdEar H X par xy'.1 xy'.2 [] =
          SCForest.N.fdEar H X par x y [] := by
        have hcv : pes_candVerts H X par xy'.1 xy'.2 = pes_candVerts H X par x y := by
          rw [← hv', hv]
        simpa [SCForest.N.fdEar, pes_candVerts] using hcv
      obtain ⟨-, hxr', hyr'⟩ := SCArms.N.a7_unus_chordPair hcp'
      obtain ⟨-, hxr, hyr⟩ := SCArms.N.a7_unus_chordPair hcp
      obtain ⟨e1, e2⟩ := SCForest.N.fd_ear_inj hpar hxr' hyr' hxr hyr
        (by rw [htr1', htr2']; exact htr) htr hear
      have hxy'_eq : xy' = (x, y) := Prod.ext e1 e2
      subst hxy'_eq
      exact hnotu ⟨hux', huy'⟩
    have hord0 : pes_termOrd H X d par act ord J u (x, y) = 0 := by
      unfold pes_termOrd; rw [dif_neg hno]
    rw [hord0]
    obtain ⟨hadj, hxr, hyr⟩ := SCArms.N.a7_unus_chordPair hcp
    have hrx_le : depth H X x ≤ depth H X y + 1 := SCForest.N.fd_depth_adj_le hyr hadj
    have hry_le : depth H X y ≤ depth H X x + 1 := SCForest.N.fd_depth_adj_le hxr hadj.symm
    have hd_inv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hnom_abs : |0 - pes_termNom H X d (x, y)| =
        c₀ * ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) := by
      unfold pes_termNom
      rw [← hc₀_eq, zero_sub, abs_neg, abs_mul, abs_of_pos hc₀_pos, abs_pow, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [hnom_abs]
    have hcp' : (y, x) ∈ chordPairs H X par := by
      simp only [chordPairs, mem_filter, mem_univ, true_and] at hcp ⊢
      rwa [Sym2.eq_swap]
    have hi_nsdiff : treeRoot H X par x ∉ Y \ Y' := fun hm => (mem_sdiff.1 hm).2 hiY'
    have hj_nsdiff : treeRoot H X par y ∉ Y \ Y' := fun hm => (mem_sdiff.1 hm).2 hjY'
    have hnn1 : 0 ≤ if (x, y) ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X x) else 0 := by
      split_ifs <;> positivity
    have hnn2 : 0 ≤ if (y, x) ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X y) else 0 := by
      split_ifs <;> positivity
    refine mul_le_mul_of_nonneg_left ?_ hc₀_pos.le
    by_cases hux : Usable H X par J Y' (x, y)
    · have hnuy : ¬ Usable H X par J Y' (y, x) := fun huy => hnotu ⟨hux, huy⟩
      have hmem : (y, x) ∈ Unot := mem_filter.2 ⟨hcp', hnuy, hj_nsdiff⟩
      rw [if_pos hmem]
      have hpow : ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) ≤
          ((d : ℝ)⁻¹) ^ (2 * depth H X y) :=
        pow_le_pow_of_le_one (by positivity) hd_inv_le1 (by omega)
      linarith
    · have hmem : (x, y) ∈ Unot := mem_filter.2 ⟨hcp, hux, hi_nsdiff⟩
      rw [if_pos hmem]
      have hpow : ((d : ℝ)⁻¹) ^ (depth H X x + depth H X y + 1) ≤
          ((d : ℝ)⁻¹) ^ (2 * depth H X x) :=
        pow_le_pow_of_le_one (by positivity) hd_inv_le1 (by omega)
      linarith
  have hnot_sum : ∑ xy ∈ Cnot, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| ≤
      2 * c₀ * ∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by
    let g : V × V → ℝ := fun p => if p ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X p.1) else 0
    have hg_le : ∀ S : Finset (V × V), ∑ p ∈ S, g p ≤
        ∑ p ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X p.1) := by
      intro S
      have h1 : ∑ p ∈ S, g p = ∑ p ∈ S.filter (fun p => p ∈ Unot),
          ((d : ℝ)⁻¹) ^ (2 * depth H X p.1) := by
        dsimp only [g]; exact (sum_filter _ _).symm
      rw [h1]
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2)
        fun _ _ _ => by positivity
    have h1 : ∑ xy ∈ Cnot, (if xy ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) ≤
        ∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := hg_le Cnot
    have h2 : ∑ xy ∈ Cnot, (if (xy.2, xy.1) ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2) else 0) ≤
        ∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by
      have hinj : Set.InjOn Prod.swap (Cnot : Set (V × V)) :=
        fun _ _ _ _ h => Prod.swap_injective h
      have hsw : ∑ xy ∈ Cnot, g (Prod.swap xy) = ∑ p ∈ Cnot.image Prod.swap, g p :=
        (sum_image (f := g) hinj).symm
      calc ∑ xy ∈ Cnot, (if (xy.2, xy.1) ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2) else 0)
          = ∑ xy ∈ Cnot, g (Prod.swap xy) := rfl
        _ = ∑ p ∈ Cnot.image Prod.swap, g p := hsw
        _ ≤ ∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := hg_le (Cnot.image Prod.swap)
    calc ∑ xy ∈ Cnot, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy|
        ≤ ∑ xy ∈ Cnot, c₀ * ((if xy ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) +
            (if (xy.2, xy.1) ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2) else 0)) :=
          sum_le_sum hnot_pt
      _ = c₀ * ((∑ xy ∈ Cnot, (if xy ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0)) +
            ∑ xy ∈ Cnot, (if (xy.2, xy.1) ∈ Unot then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.2) else 0)) := by
          rw [← mul_sum, sum_add_distrib]
      _ ≤ c₀ * ((∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)) +
            ∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc₀_pos.le
      _ = 2 * c₀ * ∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by ring
  have hs9_eq : s9Lhs H X d par u Y' Y D A δ ω =
      (∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy) +
      ∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by
    unfold s9Lhs
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr (by ext xy; simp only [Uuse, mem_filter]; rfl) fun _ _ => rfl
    · exact sum_congr (by ext xy; simp only [Unot, mem_filter]; rfl) fun _ _ => rfl
  have hUuse0 : 0 ≤ ∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy :=
    sum_nonneg fun xy _ => pes_s9Term_nonneg H X d par u (hcOcc H act J) (wStar H X par J)
      (A := A) hA0 δ xy
  have hUnot0 : 0 ≤ ∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) :=
    sum_nonneg fun _ _ => by positivity
  have hbud := (pes_s9Lhs_le_peBudget H X d par u Y' Y D hA0 δ 1 ω).2
  calc ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ‖covSingle H X d par (actLab X d u Y' (cl u)) ord J (cl u) i j -
            (NMat H X d par i j : ℂ)‖
      ≤ ∑ i ∈ Y', ∑ j ∈ Y'.erase i,
          ∑ xy ∈ (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i ∧
              treeRoot H X par xy.2 = j),
            |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hpair_le i hi j hj
    _ = ∑ xy ∈ Call, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| := hsum_eq
    _ = (∑ xy ∈ Cboth, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy|) +
          ∑ xy ∈ Cnot, |pes_termOrd H X d par act ord J u xy - pes_termNom H X d xy| := hsplit_sum
    _ ≤ 2 * Cuse * (∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy) +
          2 * c₀ * (∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)) :=
        add_le_add hboth_sum hnot_sum
    _ ≤ Cfinal * (∑ xy ∈ Uuse, s9Term H X d par u (hcOcc H act J) (wStar H X par J) A δ xy) +
          Cfinal * (∑ xy ∈ Unot, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hUuse0)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hUnot0)
    _ = Cfinal * s9Lhs H X d par u Y' Y D A δ ω := by rw [← mul_add, ← hs9_eq]
    _ ≤ Cfinal * peBudget H X d par u Y' Y D A δ 1 ω :=
        mul_le_mul_of_nonneg_left hbud hCfinal0

end part5

/-- **Main theorem (`pe_single_proof`)**: proves `PESingleStmt d` (`SCSparseDefsPlan.lean:115`,
`SCSparseSubNodes.lean:33`) from `S7Stmt d` (`SCSparseDefs.lean:432`). -/
theorem pe_single_proof {d : ℕ} (hd : 2 ≤ d) (H_s7_nb : S7Stmt d) : PESingleStmt d := by
  intro a ha
  obtain ⟨s, hs, hpsh_all⟩ := SCAng.psh_hc hd (pes_pMax_nonneg hd) (pes_pMax_lt_one hd)
  have hpsh : ∀ lam t occ : List (Fin d) → ℝ, SCAng.IsHCRows d (pes_pMax d) lam t occ →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ γ ∈ S, SCAng.pathW (fun δ i => (d : ℝ)⁻¹ * SCAng.rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - (2 + 2 * s)⁻¹) :=
    hpsh_all (2 + 2 * s) (by linarith) le_rfl
  obtain ⟨L₀_s7, c_s7, C_s7, hc_s7, hC_s7, hs7_all⟩ := H_s7_nb 2 (by norm_num)
  set a' : ℝ := min a 1
  have ha' : 0 < a' := lt_min ha one_pos
  have ha'1 : a' ≤ 1 := min_le_right _ _
  have ha'a : a' ≤ a := min_le_left _ _
  set pmin : ℝ := pes_pMin d a'
  have hpmin : 0 < pmin := pes_pMin_pos hd ha'
  set pstar : ℝ := 2 + 2 * s
  set b : ℝ := pstar / (pstar - 1)
  have hb1 : 1 < b := by dsimp [b, pstar]; rw [one_lt_div (by linarith)]; linarith
  set MP : ℝ := C_s7 / (1 - Real.exp (-(c_s7 / 2)))
  have hMP0 : 0 ≤ MP := by
    have : Real.exp (-(c_s7 / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_nonneg hC_s7 (by linarith)
  set CS11 : ℝ := (2 * am_A0 d / pmin) *
    (MP ^ 2 * ((d : ℝ) + 2) * Real.exp (2 * (c_s7 / 2))) ^ ((2 * b)⁻¹)
  have hCS11_0 : 0 ≤ CS11 := by
    have := cs_A0_pos hd; positivity
  set A₀ : ℝ := max 1 (2 * CS11)
  set δ₀ : ℝ := (c_s7 / 2) * (2 / (2 * b - 1))
  have hA₀_ge1 : 1 ≤ A₀ := le_max_left _ _
  have hA₀_pos : 0 < A₀ := by linarith
  have hδ₀_pos : 0 < δ₀ := by
    have : 0 < 2 * b - 1 := by linarith
    positivity
  refine ⟨A₀, δ₀, hA₀_pos, hδ₀_pos, fun A δ hA hδ0 hδle => ?_⟩
  refine ⟨1, one_pos, L₀_s7, fun L hL => ?_⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hp0_pos : 0 < pZero d := by unfold pZero; positivity
  have hp0_lt1 : pZero d < 1 := by unfold pZero; rw [div_lt_one (by linarith)]; linarith
  have hv0 : 0 < varB (pZero d) := mul_pos hp0_pos (by linarith)
  set plo : ℝ := min pmin (min (a' / (d : ℝ)) (pZero d))
  set phi : ℝ := max (pes_pMax d) (1 / (d : ℝ))
  have hplo_pos : 0 < plo := lt_min hpmin (lt_min (div_pos ha' hdpos) hp0_pos)
  have hphi_lt1 : phi < 1 := max_lt (pes_pMax_lt_one hd) (by rw [div_lt_one hdpos]; linarith)
  have hplo_le_phi : plo ≤ phi := by
    calc plo ≤ pZero d := le_trans (min_le_right _ _) (min_le_right _ _)
      _ ≤ 1 / (d : ℝ) := by unfold pZero; exact div_le_div_of_nonneg_left zero_le_one hdpos (by linarith)
      _ ≤ phi := le_max_right _ _
  obtain ⟨LΦ, hLΦ0, hPhi_lip⟩ := pes_Phi_lip hplo_pos hplo_le_phi hphi_lt1
  set MΦ : ℝ := phi / (1 - phi)
  set cMin : ℝ := Real.sqrt ((a' / (2 * (d : ℝ))) / varB (pZero d))
  set cMax : ℝ := Real.sqrt (1 / varB (pZero d))
  set Kr : ℝ := (d : ℝ) * cMax / cMin
  set Kkap : ℝ := 1 / a' + 1
  set Csurv : ℝ := Kkap ^ 2 * (3 * MΦ * Kr + LΦ * Kr * cMax ^ 2)
  set c₀ : ℝ := (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹)
  set Ckill : ℝ := (c₀ / cMin ^ 2) * max 1 ((Real.exp (A₀ / 2) - 1)⁻¹)
  set Cuse : ℝ := max Csurv Ckill
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    have h1 : (0 : ℝ) < 1 - 1 / ((d : ℝ) + 1) := by
      have : 1 / ((d : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    positivity
  have hCuse0 : 0 ≤ Cuse := le_trans (by
    have hcMin_pos : 0 < cMin := Real.sqrt_pos.2 (by positivity)
    exact mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _)))
    (le_max_right Csurv Ckill)
  refine ⟨max (2 * Cuse) (2 * c₀), le_trans (by positivity) (le_max_right _ _),
    fun V _ _ H _ X par hdeg hpar Y' Y hY'Y hYX hfar u hu ω ord hord => ?_⟩
  classical
  set D := crowdSet H X par L
  set act := extAct d X u
  set J := jSet H act D ω
  set T : Finset V := J.filter (fun v => Rooted H X v)
  have hT_spec : ∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L := fun v hv => by
    obtain ⟨hvJ, hvr⟩ := mem_filter.1 hv
    exact ⟨hvr, (mem_filter.1 hvJ).2.1⟩
  have hT_mem : ∀ v ∈ J, Rooted H X v → v ∈ T := fun v hv hr => mem_filter.2 ⟨hv, hr⟩
  have hs7 := hs7_all L hL V H X par hdeg hpar T hT_spec
  have hact0 : ∀ v, 0 ≤ act v := fun v => (pes_extAct_bounds hd ha hY'Y hYX hu v).1
  have hact1 : ∀ v, act v ≤ lamc d := fun v => (pes_extAct_bounds hd ha hY'Y hYX hu v).2
  have hocc_bds : ∀ R ⊆ J, ∀ v ∈ R, pmin ≤ SCGen.occf H act R v ∧
      SCGen.occf H act R v ≤ pes_pMax d := fun R hRJ v hvR => by
    have hvJ : v ∈ J := hRJ hvR
    have hne : act v ≠ 0 := (mem_filter.1 hvJ).2.2.1
    have hge : pes_actMin d a' ≤ act v := pes_extAct_ge_actMin hd ha hY'Y hYX hu hne
    exact pes_occf_bounds H hd hdeg hact0 hact1 hvR (pes_actMin_pos hd ha').le hge
  have hocc_min : ∀ R ⊆ J, ∀ v ∈ R, pmin ≤ SCGen.occf H act R v := fun R hRJ v hvR =>
    (hocc_bds R hRJ v hvR).1
  refine pes_chord_sum_bound hd ha (by linarith) hCuse0 hc₀_pos rfl hpar hY'Y hYX hfar hu hord ?_
  intro xy hcp hiY' hjY' htr hux huy
  rcases xy with ⟨x, y⟩
  have hui : 0 ≤ u (treeRoot H X par x) ∧ u (treeRoot H X par x) ≤ 1 - a' :=
    ⟨(hu.1 _ hiY').1, by linarith [(hu.1 _ hiY').2, ha'a]⟩
  have huj : 0 ≤ u (treeRoot H X par y) ∧ u (treeRoot H X par y) ≤ 1 - a' :=
    ⟨(hu.1 _ hjY').1, by linarith [(hu.1 _ hjY').2, ha'a]⟩
  have hSx0 := pes_s9Term_nonneg H X d par u (hcOcc H act J) (wStar H X par J) (A := A) (by linarith) δ (x, y)
  have hSy0 := pes_s9Term_nonneg H X d par u (hcOcc H act J) (wStar H X par J) (A := A) (by linarith) δ (y, x)
  by_cases hex : ∃ Γ ∈ pes_survList H X par ord J (x, y),
      opVerts (treeRoot H X par x) Γ = pes_candVerts H X par x y
  · unfold pes_termOrd
    rw [dif_pos hex]
    set Γ := Classical.choose hex
    have hspec : Γ ∈ pes_survList H X par ord J (x, y) ∧
        opVerts (treeRoot H X par x) Γ = pes_candVerts H X par x y :=
      Classical.choose_spec hex
    have hΓop : Γ ∈ SCGen.opaths ord J (treeRoot H X par x) (treeRoot H X par y) :=
      (List.mem_filter.1 hspec.1).1
    have hiJ : treeRoot H X par x ∈ J := pes_mem_jSet_of_Y' H hd ha hY'Y hYX hfar hu hiY'
    have hS11 := pes_s11_one_crossing hd hs hpsh hc_s7 hC_s7 hpmin hdeg hpar hT_mem hs7
      hact0 hact1 hocc_min hord hcp htr hiJ hΓop hspec.2 hδ0 hδle
    have hsurv := pes_pointwise_surviving hd ha' ha'1 hCS11_0
      (le_trans (le_max_right 1 (2 * CS11)) hA) hpar hact0 hocc_bds hPhi_lip hLΦ0 hord
      hcp htr hui huj hux huy hΓop hspec.2 hS11
    exact hsurv.trans (mul_le_mul_of_nonneg_right (le_max_left Csurv Ckill) (add_nonneg hSx0 hSy0))
  · unfold pes_termOrd
    rw [dif_neg hex]
    have hα := pes_killed_alpha_ge_one hpar hord (δ := δ) hcp htr hux huy hex
    have hkill := pes_pointwise_killed hd ha' ha'1 hA₀_ge1 hA (p := hcOcc H act J) hcp hui huj hα
    exact hkill.trans (mul_le_mul_of_nonneg_right (le_max_right Csurv Ckill) (add_nonneg hSx0 hSy0))

namespace N

set_option linter.unusedVariables false in
/-- **[PE-SINGLE]** `N.pe_single` (`SCSparseDefsPlan.lean:115`, `PlanSigs.lean:90`). -/
theorem pe_single {d : ℕ} (hd : 2 ≤ d)
    (H_s7_nb : S7Stmt d)
    (H_root_paths : RPCStmt d) :
    PESingleStmt d :=
  pe_single_proof hd H_s7_nb

end N

end SCSparse
end CritFPTAS
