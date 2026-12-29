import CritFPTAS.SCTiesDefs
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# SC-TIES node proof: `func_comp_cycle` (`ties.md:3`, `geometry.md:60`, `cover.md:50`; Claude line cl-design-scties)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCTies.N

open Finset Function CritFPTAS.Probe2A2

section FCC

variable {Row Word SetId : Type} [Fintype Row] [DecidableEq Row] (A : ArrowData Row Word SetId)

/-- Total successor map: the arrow target, or the row itself at a sink (`cover.md:10–13`). -/
private def gS (r : Row) : Row := (arrowSucc A r).getD r

/-- An arrow ends at the successor (`cover.md:10–13`). -/
private theorem gS_of_edge {x y : Row} (h : A.edge x y) : y = gS A x := by
  rw [edge_iff_succ] at h
  simp [gS, h]

/-- In a sink-free component every row has its successor arrow (`ties.md:3`). -/
private theorem edge_gS {c : WeakComp A} (hS : compSinks A c = ∅) {x : Row}
    (hx : x ∈ compRows A c) : A.edge x (gS A x) := by
  rw [edge_iff_succ]
  cases h : arrowSucc A x with
  | none =>
    exfalso
    have hmem : x ∈ compSinks A c := by
      unfold compSinks
      rw [Finset.mem_filter]
      exact ⟨hx, h⟩
    rw [hS] at hmem
    exact Finset.notMem_empty _ hmem
  | some y => simp [gS, h]

/-- Iterates stay in the component (`ties.md:3`). -/
private theorem gS_iter_mem {c : WeakComp A} (hS : compSinks A c = ∅) {x : Row}
    (hx : x ∈ compRows A c) : ∀ n, (gS A)^[n] x ∈ compRows A c := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact compRows_closed A c ih (edge_gS A hS ih)

/-- A row reaches all its iterates (`ties.md:3`). -/
private theorem reaches_iter {c : WeakComp A} (hS : compSinks A c = ∅) {x : Row}
    (hx : x ∈ compRows A c) : ∀ n, Reaches A x ((gS A)^[n] x) := by
  intro n
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Relation.ReflTransGen.tail ih (edge_gS A hS (gS_iter_mem A hS hx n))

/-- Reachability is reachability along iterates (`ties.md:3`). -/
private theorem iter_of_reaches {x y : Row} (h : Reaches A x y) : ∃ n, (gS A)^[n] x = y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ he ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]; exact (gS_of_edge A he).symm⟩

/-- A positive-length path is a positive iterate (`ties.md:3`). -/
private theorem iter_of_transGen {x y : Row} (h : Relation.TransGen A.edge x y) :
    ∃ n, 0 < n ∧ (gS A)^[n] x = y := by
  induction h with
  | single he => exact ⟨1, Nat.one_pos, (gS_of_edge A he).symm⟩
  | tail _ he ih =>
    obtain ⟨n, hn1, hn⟩ := ih
    exact ⟨n + 1, Nat.succ_pos n,
      by rw [Function.iterate_succ_apply', hn]; exact (gS_of_edge A he).symm⟩

/-- Positive iterates inside the component are positive-length paths (`ties.md:3`). -/
private theorem transGen_iter {c : WeakComp A} (hS : compSinks A c = ∅) {x : Row}
    (hx : x ∈ compRows A c) : ∀ n, 0 < n → Relation.TransGen A.edge x ((gS A)^[n] x) := by
  intro n hn
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Relation.TransGen.single (by simpa using edge_gS A hS hx)
    · rw [Function.iterate_succ_apply']
      exact Relation.TransGen.tail (ih hpos) (edge_gS A hS (gS_iter_mem A hS hx n))

/-- Periodic rows of a sink-free component are periodic points of the successor map (`ties.md:3`). -/
private theorem isPeriodic_iff {c : WeakComp A} (hS : compSinks A c = ∅) {v : Row}
    (hv : v ∈ compRows A c) : IsPeriodic A v ↔ ∃ n, 0 < n ∧ IsPeriodicPt (gS A) n v := by
  constructor
  · intro h
    obtain ⟨n, hn, hnv⟩ := iter_of_transGen A h
    exact ⟨n, hn, hnv⟩
  · rintro ⟨n, hn, hnv⟩
    have h := transGen_iter A hS hv n hn
    rwa [hnv.eq] at h

/-- Weakly connected rows have meeting orbits (`ties.md:3`). -/
private theorem orbit_of_conn {x y : Row} (h : A.Conn x y) :
    ∃ m n, (gS A)^[m] x = (gS A)^[n] y := by
  induction h with
  | refl => exact ⟨0, 0, rfl⟩
  | fwd _ he ih =>
    obtain ⟨m, n, h⟩ := ih
    refine ⟨m + 1, n, ?_⟩
    rw [Function.iterate_succ_apply', h, ← Function.iterate_succ_apply' (gS A) n,
      Function.iterate_succ_apply, gS_of_edge A he]
  | bwd _ he ih =>
    obtain ⟨m, n, h⟩ := ih
    refine ⟨m, n + 1, ?_⟩
    rw [h, Function.iterate_succ_apply, ← gS_of_edge A he]

/-- The value of `finRotate` (`geometry.md:60`). -/
private theorem finRotate_val (p : ℕ) (hp : 0 < p) (k : Fin p) :
    (finRotate p k).val = (k.val + 1) % p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

end FCC

/-- Sink-free component structure: unique directed cycle `Fin p ↪ Row` reached by all rows (`ties.md:3`, `geometry.md:60`, `cover.md:50`). -/
theorem func_comp_cycle_proof : FuncCompCycleStmt := by
  intro Row Word SetId _ _ A c hS
  classical
  have hper_mem : ∀ v ∈ compPer A c,
      v ∈ compRows A c ∧ ∃ a, 0 < a ∧ IsPeriodicPt (gS A) a v := by
    intro v hv
    unfold compPer at hv
    rw [Finset.mem_filter] at hv
    exact ⟨hv.1, (isPeriodic_iff A hS hv.1).1 hv.2⟩
  have hper_of : ∀ v ∈ compRows A c, ∀ a, 0 < a → IsPeriodicPt (gS A) a v → v ∈ compPer A c := by
    intro v hv a ha hpa
    unfold compPer
    rw [Finset.mem_filter]
    exact ⟨hv, (isPeriodic_iff A hS hv).2 ⟨a, ha, hpa⟩⟩
  -- every row reaches a periodic row (pigeonhole on the orbit)
  have hreach : ∀ x ∈ compRows A c, ∃ v ∈ compPer A c, Reaches A x v := by
    intro x hx
    have key : ∀ i j, i < j → (gS A)^[i] x = (gS A)^[j] x → ∃ v ∈ compPer A c, Reaches A x v := by
      intro i j hlt he
      refine ⟨(gS A)^[i] x, hper_of _ (gS_iter_mem A hS hx i) (j - i) (by omega) ?_,
        reaches_iter A hS hx i⟩
      show (gS A)^[j - i] ((gS A)^[i] x) = (gS A)^[i] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact he.symm
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (gS A)^[n] x)
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h heq
    · exact key j i h heq.symm
  -- periodic rows reach each other
  have hmutual : ∀ v ∈ compPer A c, ∀ u ∈ compPer A c, Reaches A v u := by
    intro v hv u hu
    obtain ⟨hvC, -⟩ := hper_mem v hv
    obtain ⟨huC, a, ha, hua⟩ := hper_mem u hu
    obtain ⟨m, n, hmn⟩ := orbit_of_conn A (compRows_conn A c huC hvC)
    have hu' : (gS A)^[a * m] u = u := (hua.mul_const m).eq
    have hge : m ≤ a * m := Nat.le_mul_of_pos_left m ha
    have hit : (gS A)^[a * m - m + n] v = u := by
      rw [Function.iterate_add_apply, ← hmn, ← Function.iterate_add_apply, Nat.sub_add_cancel hge, hu']
    rw [← hit]
    exact reaches_iter A hS hvC _
  -- the cycle through one periodic row
  obtain ⟨x₀, hx₀⟩ := compRows_nonempty A c
  obtain ⟨v₀, hv₀, -⟩ := hreach x₀ hx₀
  obtain ⟨hv₀C, a₀, ha₀, hpa₀⟩ := hper_mem v₀ hv₀
  obtain ⟨p, hp_def⟩ : ∃ p, p = minimalPeriod (gS A) v₀ := ⟨_, rfl⟩
  have hp : 0 < p := hp_def ▸ IsPeriodicPt.minimalPeriod_pos ha₀ hpa₀
  have hper : (gS A)^[p] v₀ = v₀ := by rw [hp_def]; exact iterate_minimalPeriod
  have hmod : ∀ n, (gS A)^[n % p] v₀ = (gS A)^[n] v₀ := by
    intro n; rw [hp_def]; exact iterate_mod_minimalPeriod_eq
  have hinj : ∀ k₁ k₂ : Fin p, (gS A)^[k₁.val] v₀ = (gS A)^[k₂.val] v₀ → k₁ = k₂ := by
    intro k₁ k₂ h
    have h1 : k₁.val < minimalPeriod (gS A) v₀ := hp_def ▸ k₁.isLt
    have h2 : k₂.val < minimalPeriod (gS A) v₀ := hp_def ▸ k₂.isLt
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := gS A) (x := v₀) h1 h2 h)
  let cyc : Fin p ↪ Row := ⟨fun k => (gS A)^[k.val] v₀, fun k₁ k₂ h => hinj k₁ k₂ h⟩
  refine ⟨⟨v₀, hv₀⟩, hreach, hmutual, p, by omega, cyc, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      refine hper_of _ (gS_iter_mem A hS hv₀C k.val) p hp ?_
      show (gS A)^[p] ((gS A)^[k.val] v₀) = (gS A)^[k.val] v₀
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
    · intro hy
      obtain ⟨N, hN⟩ := iter_of_reaches A (hmutual v₀ hv₀ y hy)
      refine ⟨⟨N % p, Nat.mod_lt _ hp⟩, ?_⟩
      show (gS A)^[N % p] v₀ = y
      rw [hmod, hN]
  · intro k
    show A.edge ((gS A)^[k.val] v₀) ((gS A)^[(finRotate p k).val] v₀)
    rw [finRotate_val p hp k, hmod, Function.iterate_succ_apply']
    exact edge_gS A hS (gS_iter_mem A hS hv₀C k.val)

end CritFPTAS.SCTies.N
