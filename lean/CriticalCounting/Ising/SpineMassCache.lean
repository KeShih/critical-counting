import CriticalCounting.Ising.SpineStored
import CriticalCounting.Ising.SpineMaterialize

/-!
# One positive-mass pass per occurrence

Run the same strict child schedule used for the signed table, retaining
each complete positive row together with the root result. A postorder
list of jobs is the specification; it is not used to call bottom once
per job. Repeated equal shapes have the same table at every occurrence.

Integration notes (review). Scope (review 2026-12-13). This is the first concrete Route.Program: the SpineStored denominator rows. `build r` runs Route.run once over the root shape r, and each step computes its row from the materialized child rows exactly as `bottom` does (`history`). `projection`/`records` state the trace form for this program: the archive equals (Route.jobs [] r).map (s ↦ (s, bottom s)). It is keyed by shape, has r.nodes+1 entries with repeats (no deduplication of equal shapes), and every row has length dom.length (`size`). `hit`/`direct_cast` show that on every Visit-reachable shape the archive read is exactly SpineStored.masses, with no `cover` needed. So SpineCertified's guarantees for Z₀ transfer to `direct (build r)` on visited shapes. `total_eq` says that the archive-backed reader with fallback := stored equals stored as a function, which holds by construction. `route_step`/`finite_inputs` show that the fallback is not needed on visited shapes and route parents, and that tableQ and childDen agree there. This partly closes SpineStored's 'recomputes per occurrence and per site p' and SpineMaterialize's 'run not related to jobs / no instantiated Program', for this program only. Still open: no consumer is restated through the cache (stored_query, Micro.physical, SpinePlan, SpineScales use stored/masses; Plan.cached does not exist); no generic trace lemma or Nodup for jobs; the packet-cell Program is not instantiated. 'One pass per occurrence', 'Route.run once', 'the hit discards the fallback' and 'the shared row' are compiled-shape observations from the helper's generated-C audit, not theorems. Lookups are list scans with structural shape equality. The generic names (Archive, direct, total, history, size, search, hit, child, parents) may clash under `open`. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-mass-cache (sha256 645723ff...); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Physical.Rational.MassCache
open WeightedMultigraph AncestorMask PlaneShape Device Proposal PortEvents Retain Bundle

abbrev Data := List ℚ × List (PlaneShape × List ℚ)
abbrev Archive := List (PlaneShape × List ℚ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (rank : XDart V E Δ → ℕ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (B : ℕ) (ξ : ℚ)
  (e : Option (XDart V E Δ) ≃ Fin (FiniteTape.width V E Δ + 1))
  (dom : List (V × Fin Δ))

local notation "bot" => bottom G pf ps U rank hΔ hinj B ξ e dom
local notation "writeRow" => nodeWrite G pf ps U rank hΔ hinj B ξ e
local notation "slow" => stored G pf ps U rank hΔ hinj B ξ e dom

def program : Route.Program Data := fun _ s kids =>
  let history := List.ofFn (fun i => (kids i).1)
  let entries := readChildren dom s history
  let row := dom.map (writeRow s entries)
  (row,(List.ofFn (fun i => (kids i).2)).flatten ++ [(s,row)])

local notation "P" => program G pf ps U rank hΔ hinj B ξ e dom

def build (r : PlaneShape) : Archive := (Route.run ([],[]) P [] r).2

local notation "make" => build G pf ps U rank hΔ hinj B ξ e dom

theorem history (s : PlaneShape) :
    List.ofFn (fun j : Fin (arity s) => bot (topAt s j.val)) =
      (Device.tops s).attach.map (fun a => bot a.val) := by
  rw [List.attach_map_val]
  have h : List.ofFn (fun j : Fin (arity s) => topAt s j.val) = Device.tops s := by
    apply List.ext_getElem
    · rw [List.length_ofFn,Route.top_length]
    · intro i hi ht
      rw [List.getElem_ofFn, topAt, List.getElem?_eq_getElem ht]
      rfl
  have hm := congrArg (List.map (bot)) h
  rw [List.map_ofFn] at hm
  exact hm

theorem projection (τ : Route.Address) (s : PlaneShape) :
    Route.run ([],[]) P τ s =
      (bot s, (Route.jobs τ s).map (fun a => (a.2,bot a.2))) := by
  rw [Route.run_step]
  have hc :
      (fun j : Fin (arity s) =>
        Route.run ([],[]) P (Route.next τ s j) (topAt s j.val)) =
      fun j : Fin (arity s) =>
        (bot (topAt s j.val),
          (Route.jobs (Route.next τ s j) (topAt s j.val)).map
            (fun a => (a.2,bot a.2))) :=
    funext (fun j => projection (Route.next τ s j) (topAt s j.val))
  have hr : dom.map (writeRow s (readChildren dom s
      (List.ofFn (fun j : Fin (arity s) => bot (topAt s j.val))))) = bot s := by
    conv_rhs => rw [bottom]
    rw [history]
  rw [Route.jobs, hc]
  simp only [program, hr, List.map_append, List.map_singleton,
    List.map_flatten, List.map_ofFn, Function.comp_def]
termination_by s.nodes
decreasing_by exact Route.top_lt s _

theorem records (r : PlaneShape) :
    make r = (Route.jobs [] r).map (fun a => (a.2,bot a.2)) :=
  congrArg Prod.snd (projection G pf ps U rank hΔ hinj B ξ e dom [] r)

theorem size (r : PlaneShape) :
    (make r).length = r.nodes + 1 ∧
    ∀ p ∈ make r, p.2.length = dom.length := by
  rw [records,List.length_map,Route.jobs_size]
  refine ⟨rfl, ?_⟩
  intro p hp
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  exact bottom_length G pf ps U rank hΔ hinj B ξ e dom _

theorem search (jobs : List (Route.Address × PlaneShape)) (s : PlaneShape) :
    (jobs.map (fun a => (a.2,bot a.2))).lookup s =
      if s ∈ jobs.map Prod.snd then some (bot s) else none := by
  induction jobs with
  | nil => simp
  | cons a tail ih =>
    by_cases h : s = a.2
    · subst s
      simp
    · have ht : s ∈ (a :: tail).map Prod.snd ↔ s ∈ tail.map Prod.snd := by
        rw [List.map_cons, List.mem_cons]
        exact or_iff_right h
      simp only [ht]
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, ih]

theorem hit {r s : PlaneShape} {τ : Route.Address} (h : Route.Visit r τ s) :
    (make r).lookup s = some (bot s) := by
  rw [records,search, if_pos (List.mem_map.mpr ⟨(τ,s), Route.visit_mem h, rfl⟩)]

theorem parents {r t : PlaneShape} {τ : Route.Address} (h : Route.Visit r τ t)
    (i : Route.Step) (hi : i ∈ τ) : ∃ α, Route.Visit r α i.1 := by
  induction h with
  | start => simp at hi
  | @child u s h j ih =>
    rcases List.mem_cons.mp hi with h0 | h1
    · subst i
      exact ⟨u,h⟩
    · exact ih h1

theorem child {r s : PlaneShape} {τ : Route.Address} (h : Route.Visit r τ s)
    (a : PlaneShape) (ha : a ∈ Device.tops s) : ∃ α, Route.Visit r α a := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ha
  let u : Fin (arity s) := ⟨j, by rw [← Route.top_length]; exact hj⟩
  have hu : topAt s u.val = a := by
    change topAt s j = _
    rw [topAt, List.getElem?_eq_getElem hj]
    exact he
  rw [← hu]
  exact ⟨_, Route.Visit.child h u⟩

theorem route_hits {r t : PlaneShape} {τ : Route.Address} (h : Route.Visit r τ t)
    (i : Route.Step) (hi : i ∈ τ) :
    (make r).lookup i.1 = some (bot i.1) ∧
    ∀ a ∈ Device.tops i.1, (make r).lookup a = some (bot a) := by
  obtain ⟨α,ha⟩ := parents h i hi
  refine ⟨hit G pf ps U rank hΔ hinj B ξ e dom ha, ?_⟩
  intro a hmem
  obtain ⟨β,hb⟩ := child ha a hmem
  exact hit G pf ps U rank hΔ hinj B ξ e dom hb

/-- Intrinsically bounded lookup, also on a miss. -/
def direct (T : Archive) (s : PlaneShape) (x : V × Fin Δ) : ℚ :=
  getKey dom ((T.lookup s).getD []) x 0

/-- Same total function as stored for arbitrary shapes. The fallback is a
function, not a pre-evaluated expression. It is not used inside the root. -/
@[noinline] def total (T : Archive) (fallback : PlaneShape → (V × Fin Δ) → ℚ)
    (s : PlaneShape) (x : V × Fin Δ) : ℚ :=
  match T.lookup s with
  | some row => getKey dom row x 0
  | none => fallback s x

theorem direct_cast {r s : PlaneShape} {τ : Route.Address} (h : Route.Visit r τ s)
    (x : V × Fin Δ) :
    (direct dom (make r) s x : ℝ) = masses G pf ps U rank hΔ hinj B ξ e dom s x := by
  rw [direct,hit G pf ps U rank hΔ hinj B ξ e dom h]
  rfl

theorem total_eq (r : PlaneShape) :
    total dom (make r) (slow) = (slow) := by
  funext s x
  rw [total,records,search]
  by_cases h : s ∈ (Route.jobs [] r).map Prod.snd
  · rw [if_pos h, stored]
  · rw [if_neg h]

theorem route_step {r s : PlaneShape} {τ : Route.Address} (h : Route.Visit r τ s) :
    total dom (make r) (slow) s = direct dom (make r) s := by
  funext x
  rw [total,direct,hit G pf ps U rank hΔ hinj B ξ e dom h]
  rfl

theorem table_keys {W : Type} {f g : PlaneShape → W → ℚ} (s : PlaneShape)
    (h : ∀ a ∈ Device.tops s, f a = g a) : tableQ f s = tableQ g s := by
  induction s with
  | nil => rfl
  | branch a s _ ih =>
    have hs := ih (fun c hc => h c (by rw [Device.tops]; exact List.mem_cons_of_mem _ hc))
    funext x k
    cases k with
    | zero => exact congrFun (h a (by simp [Device.tops])) x
    | succ k => exact congrFun (congrFun hs x) k

/-- Ordinary parent, entire local probability array and entire product
denominator all agree with the finite-only view on reachable requests. -/
theorem finite_inputs {r t : PlaneShape} {τ : Route.Address} (h : Route.Visit r τ t)
    (i : Route.Step) (hi : i ∈ τ) :
    let b := total dom (make r) (slow)
    let c := direct dom (make r)
    b i.1 = c i.1 ∧ tableQ b i.1 = tableQ c i.1 ∧
      childDen b i.1 = childDen c i.1 := by
  obtain ⟨α,ha⟩ := parents h i hi
  have hs : ∀ a ∈ Device.tops i.1,
      total dom (make r) (slow) a = direct dom (make r) a := by
    intro a hmem
    obtain ⟨_,hb⟩ := child ha a hmem
    exact route_step G pf ps U rank hΔ hinj B ξ e dom hb
  refine ⟨route_step G pf ps U rank hΔ hinj B ξ e dom ha, table_keys i.1 hs, ?_⟩
  unfold childDen
  apply congrArg CriticalCounting.Integration.TapeInt.den
  funext u
  exact congrFun (hs _ (List.get_mem (Device.tops i.1) u.1)) u.2

end CriticalCounting.Ising.Spine.Physical.Rational.MassCache
