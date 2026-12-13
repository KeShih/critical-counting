import CriticalCounting.HardCore.Forecast.Slot
import CriticalCounting.HardCore.Forecast.RawRowTrial
import CriticalCounting.HardCore.Walk.Basic

/-!
# Uniform raw occupation on the physical child tree

No reweighting at missing slots or short surviving histories is allowed.
At a live prefix, every continuing slot injects into one ambient simple
extension by its child vertex. The earlier physical-neighbour erasures
may kill extra slots; they cannot create an extra route. The path bound
includes the root at length zero and loses no factor for a loose start.

Integration notes (review). Scope: a comparison of the raw physical slot tree (`step P`, the same child map as AllStart, PhysicalRoots and RawRowTrial) with the ambient Green kernel. For PortInj and any f ≥ 0 on vertices, `raw_collect` gives raw (step P) (collect P f) n t ≤ Σ_y G(s.x,y)f(y) for every horizon n and every live slot t = some s. Raw weights are d^{-j} per slot word, dead slots cost 0, and nothing is renormalized at killed slots. `raw_collect_uniform` adds dead starts. The bound holds for every alive set s.S, so earlier physical-neighbour erasures and any prior folded into s.S only kill slots. This closes, for raw occupation of vertex charges, the 'transfer from the bare run to runs with prior erasures' recorded open in the G5Capture and StoppedG5 notes and in README rows C.2/D.2. That is the form the paper uses in D.2 ('sum over raw continuations by (G3)'). Instances, none of them stated in Lean: with f = 1_D and `Geometry.SmallCell.detector_le` (CrossingMass), the raw occupation of the D.2 crossing detector from any live slot state is ≤ Θ; with f = 1_S and G(x,N_I) < a, the raw pre-crossing hit mass is < a. Not covered: charges that depend on the state or history rather than the vertex; survival-normalized or conditioned laws; chart, K* or mask weighted sums; the ϑ-power ratio weighting; the stage iteration. This is not (U14) and contains no D.3 estimate. Duplication: `collect_dead` is the special case f = collect of `AllStart.none_raw`, and `mass_at_root` re-derives the head-of-path expansion of `greenJ`. The namespace ForecastSwap.LiftedPulse is historical, since nothing here is lifted. There is no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-slot-path (sha256 f14483dc...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset RawRowTrial AngularLoss
open HardCore.Walk (spaths ext_zero ext_add ext_succ ext_pairwiseDisjoint
  mem_step green greenJ greenJ_nonneg greenJ_eq_zero_of_card_le ne_nil_of_mem_ext)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

def collect (f : V → ℝ) (t : Slot P) : ℝ := (t.val.map fun st => f st.x).getD 0

theorem collect_dead (f : V → ℝ) (n : ℕ) {t : Slot P} (ht : t.val = none) :
    raw (step P) (collect P f) n t = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have h (i : Fin d) : raw (step P) (collect P f) n (step P t i) = 0 := ih (by simp [step,ht])
    rw [raw]
    simp only [h, show collect P f t = 0 by simp [collect,ht]]
    simp [slotAvg]

omit [Fintype V] [DecidableRel G.Adj] in
/-- The chosen physical slot and its available set are recoverable
whether or not the initial directed state was itself good. -/
theorem child_shape {s a : HState V d} {i : Fin d} (h : P.child s i = some a) :
    P.slotNbr s i = some a.x ∧ a.S = P.childSet s i := by
  unfold PortNumbering.child at h
  cases hu : P.slotNbr s i with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h; exact ⟨rfl,rfl⟩
    · cases h

variable (G d) in
private def mass (f : V → ℝ) (n : ℕ) (p : List V) : ℝ :=
  ∑ j ∈ range n, ∑ l ∈ HardCore.Walk.ext G j p,
    ((d:ℝ)^j)⁻¹ * (l.head?.map f).getD 0

private lemma mass_nonneg (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (p : List V) :
    0 ≤ mass G d f n p := by
  unfold mass
  refine sum_nonneg fun j _ => sum_nonneg fun l _ => mul_nonneg (by positivity) ?_
  cases l with
  | nil => exact le_rfl
  | cons x l => exact hf x

private lemma mass_succ (f : V → ℝ) (n : ℕ) (x : V) (p : List V) :
    mass G d f (n+1) (x :: p) =
      f x + (∑ l ∈ HardCore.Walk.step G (x :: p), mass G d f n l) / d := by
  unfold mass
  rw [sum_range_succ', add_comm, ext_zero, sum_singleton]
  simp only [List.head?_cons, Option.map_some, Option.getD_some, pow_zero, inv_one, one_mul]
  refine congrArg (f x + ·) ?_
  rw [sum_comm (s := HardCore.Walk.step G (x :: p)) (t := range n), sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm j 1, ext_add, sum_biUnion (ext_pairwiseDisjoint _ _)]
  simp only [ext_succ, ext_zero, singleton_biUnion]
  rw [sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_add, pow_one, mul_inv, div_eq_mul_inv]
  ring

private lemma mass_at_root (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : V) :
    mass G d f n [x] ≤ ∑ y, green G d x y * f y := by
  have head (j : ℕ) :
      ∑ y, greenJ G d j x y * f y =
        ∑ l ∈ spaths G j x, ((d:ℝ)^j)⁻¹ * (l.head?.map f).getD 0 := by
    simp only [greenJ, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨v,q,rfl⟩ := List.exists_cons_of_ne_nil
      (ne_nil_of_mem_ext (G := G) (List.cons_ne_nil x []) hl)
    simp [ite_mul]
  have h0 : mass G d f n [x] = ∑ j ∈ range n, ∑ y, greenJ G d j x y * f y := by
    simp_rw [head]
    rfl
  rw [h0]
  simp only [green, sum_mul]
  rw [sum_comm (s := univ) (t := range (Fintype.card V))]
  rcases le_total n (Fintype.card V) with hn | hn
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hn) fun j _ _ =>
      sum_nonneg fun y _ => mul_nonneg (greenJ_nonneg _ _ _) (hf y)
  · refine le_of_eq (sum_subset (range_mono hn) (f := fun j => ∑ y, greenJ G d j x y * f y) ?_).symm
    intro j _ hj
    have hh : Fintype.card V ≤ j := Nat.le_of_not_gt fun h => hj (mem_range.mpr h)
    simp [greenJ_eq_zero_of_card_le hh]

private lemma raw_le_mass (hinj : P.PortInj) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (n : ℕ) (t : Slot P) (s : HState V d) (ht : t.val = some s)
    (p : List V) (hp : ∀ y ∈ p, y ∉ s.S) :
    raw (step P) (collect P f) n t ≤ mass G d f n (s.x :: p) := by
  induction n generalizing t s p with
  | zero => simp [raw, mass]
  | succ n ih =>
    rw [raw, mass_succ]
    have hc : collect P f t = f s.x := by simp [collect, ht]
    rw [hc]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    let K := univ.filter fun i => (P.child s i).isSome
    let φ := fun i => ((P.child s i).map HState.x).getD s.x :: s.x :: p
    have child (i : Fin d) : (step P t i).val = P.child s i := by simp [step, ht]
    have live {i} (hi : i ∈ K) : ∃ a, P.child s i = some a :=
      Option.isSome_iff_exists.mp (mem_filter.mp hi).2
    have image {i} {a} (ha : P.child s i = some a) : φ i = a.x :: s.x :: p := by
      simp [φ, ha]
    have avoid {i} {a} (ha : P.child s i = some a) : ∀ y ∈ s.x :: p, y ∉ a.S := by
      intro y hy hy'
      rw [(child_shape P ha).2] at hy'
      have hm := mem_erase.mp (mem_sdiff.mp hy').1
      rcases List.mem_cons.mp hy with hy | hy
      · exact hm.1 hy
      · exact hp y hy hm.2
    have sub : K.image φ ⊆ HardCore.Walk.step G (s.x :: p) := by
      intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      obtain ⟨a,ha⟩ := live hi
      have hadj : G.Adj s.x a.x :=
        (P.adj_iff _ _).mpr ⟨s.inc.succAbove i, (child_shape P ha).1⟩
      exact mem_step.mpr ⟨s.x,p,a.x,rfl,hadj,
        fun h => avoid ha a.x h (P.child_good ha).1,image ha⟩
    have inj : Set.InjOn φ (↑K : Set (Fin d)) := by
      intro i hi j hj he
      obtain ⟨a,ha⟩ := live hi
      obtain ⟨b,hb⟩ := live hj
      rw [image ha, image hb] at he
      have hu : P.slotNbr s j = some a.x := by
        rw [(List.cons.inj he).1]
        exact (child_shape P hb).1
      exact Option.some.inj ((P.slotOf_eq hinj (child_shape P ha).1).symm.trans
        (P.slotOf_eq hinj hu))
    have hsum : (∑ i ∈ K, mass G d f n (φ i)) ≤
        ∑ q ∈ HardCore.Walk.step G (s.x :: p), mass G d f n q := by
      rw [← sum_image inj]
      exact sum_le_sum_of_subset_of_nonneg sub fun q _ _ => mass_nonneg f hf n q
    refine le_trans ?_ hsum
    rw [← sum_subset (subset_univ K)
      (f := fun i => raw (step P) (collect P f) n (step P t i)) ?_]
    · refine sum_le_sum fun i hi => ?_
      obtain ⟨a,ha⟩ := live hi
      rw [image ha]
      exact ih _ a ((child i).trans ha) _ (avoid ha)
    · intro i _ hi
      apply collect_dead
      rw [child]
      cases he : P.child s i with
      | none => rfl
      | some a => exact False.elim (hi (mem_filter.mpr ⟨mem_univ _,by simp [he]⟩))

/-- All-start, all-horizon raw occupation domination, including n=0
and horizons exceeding the finite graph size. Each live child slot
has multiplicity exactly one in the injection. -/
theorem raw_collect (hinj : P.PortInj) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (n : ℕ) (t : Slot P) {s : HState V d} (ht : t.val = some s) :
    raw (step P) (collect P f) n t ≤ ∑ y, green G d s.x y * f y :=
  (raw_le_mass P hinj f hf n t s ht [] (by simp)).trans (mass_at_root f hf n s.x)

/-- A uniform version including the dead start. -/
theorem raw_collect_uniform (hinj : P.PortInj) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, ∑ y, green G d x y * f y ≤ M)
    (n : ℕ) (t : Slot P) : raw (step P) (collect P f) n t ≤ M := by
  cases ht : t.val with
  | none => rw [collect_dead P f n ht]; exact hM
  | some s => exact (raw_collect P hinj f hf n t ht).trans (hg s.x)

end CriticalCounting.ForecastSwap.LiftedPulse
