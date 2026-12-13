import CriticalCounting.Ising.SpinePostorder
import CriticalCounting.Ising.SpineAssemble

/-!
# Per-occurrence scheduling and transport of one unsigned exterior

An address contains only the direct-child ordinals of its ancestor
shapes, nearest parent first. It contains no incoming label or local
sample ID. A job materializes its complete family of port rows once;
sibling replacements update only the signed part of the analysis frame.

Integration notes (review). Scope (review 2026-12-13). Three abstract pieces. No graph object is instantiated. (A) Address bookkeeping. An Address is a list of (shape, direct-child ordinal), nearest parent first, with no entry labels or sample IDs. `jobs τ s` lists the children's jobs and then (τ,s). Proved: `jobs_size` (s.nodes + 1 entries), `visit_mem` (every Visit-reachable address is listed) and `visit_depth`. Not proved: that the list is in postorder order (children before parent), Nodup, or the converse of visit_mem. `id_cells` is the arithmetic consequence of jobs_size and PlaneShape.card_layer_le, with N and M free naturals. No pool, ι, Catalogue or stored structure is tied to a job. 'IDs' and 'representative cells' (N entry rows × N·M representatives, the shape of PacketQ.graph_swap's Fin NP × Fin M output) are interpretation, and so is 'no factor N^k'. `arity_le` is unused. (B) Unsigned column. `pass`/`phi` define the exact real strict-prefix avoidance column along an address for a shape-indexed Stage family. `start p` is the point frame (`value_start`: value = f p ∅). `fits_start` and `fits_push` show that successively pushed frames carry exactly this column whatever their signed outside and sibling profiles; fits_push is Post.push_avoid restated. phi is a definition, not an algorithm. It duplicates SpineKernel.Exterior.phi (Layer form) with no link. For Stack.parent each transfer sums over all lifted main words. Neither the rational iteration with rounding (SpineTransferIntegral open item (b)) nor oracle-error propagation is addressed. (C) `siblings` takes fixed child profiles f and g. Suppose that for each ordinal i and every frame u : Frame V (State V Z K) whose column equals pass p Y i there is a Pool.Hybrid of R i steps from value u (f i) to value u (g i). Then there is one of Σ_{i∈U} R i steps from full e Y f to full e Y (g on U, f off U). This repairs Post.cascade's per-frame existential replacement (satisfiable by b = f i): the endpoint is the supplied g, and child obligations are restricted to frames with the true unsigned column. That is consistent with the picker reading the exterior only through ψ (Gram U, V and pairValue do not use O.outside). The congruence lemma for Positive.realPick / PacketQ outputs is not stated. siblings is a combinator; at arity 1 it is the child hypothesis at push e Y 0 f plus push_value. Not closed. There is no instance with Y := Stack.parent. No lemma composes start/value_start with Stack.full_target and Inner.target_root into mean … s p = full (start p) (Stack.parent s) Kids. The child hypothesis is stated for one nesting level of Post.State, so a shape recursion needs it for all Z. There is no parent-row Swap step (Post.row_sum with PacketQ.graph_swap); it requires the hybrid-moment identity of SpineStack item (a), whose pointwise core is SpineInstall.point. There is no padding to uniform R, no uniform γ (stored_floor unlinked) and no bound on Σ R against devTape. The Pool.Hybrid premise of SpineLayer.canonical_query / SpineCertified.stored_query is therefore still unconstructed and satisfiable by R = 0, est = mean, and Swap/Hybrid remain numerical existentials. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-route (sha256 f10e19ee...); rechecked here.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Route
open Retain Bundle Post Device

abbrev Step := Σ s : PlaneShape, Fin (arity s)
abbrev Address := List Step

def next (τ : Address) (s : PlaneShape) (j : Fin (arity s)) : Address :=
  ⟨s,j⟩ :: τ

theorem top_length (s : PlaneShape) : (tops s).length = arity s := by
  induction s with
  | nil => rfl
  | branch a b _ ih => simp [tops,arity,ih]

theorem arity_le (s : PlaneShape) : arity s ≤ s.nodes := by
  induction s with
  | nil => exact le_rfl
  | branch a b _ ih =>
    simp only [arity, PlaneShape.nodes]
    omega

theorem top_lt (s : PlaneShape) (j : Fin (arity s)) : (topAt s j.val).nodes < s.nodes := by
  have h : j.val < (tops s).length := by rw [top_length]; exact j.isLt
  apply nodes_lt_of_mem_tops
  rw [topAt, List.getElem?_eq_getElem h]
  exact List.getElem_mem _

theorem children_sum (s : PlaneShape) :
    (∑ j : Fin (arity s), ((topAt s j.val).nodes + 1)) = s.nodes := by
  have he : List.ofFn (fun j : Fin (arity s) => topAt s j.val) = tops s := by
    apply List.ext_getElem
    · rw [List.length_ofFn, top_length]
    · intro i hi ht
      rw [List.getElem_ofFn, topAt, List.getElem?_eq_getElem ht]
      rfl
  have h := nodes_eq_tops s
  rwa [← he, List.map_ofFn, Fin.sum_ofFn] at h

/-- A concrete postorder scan, all entry rows shared within one job. -/
def jobs (τ : Address) (s : PlaneShape) : List (Address × PlaneShape) :=
  (List.ofFn (fun j : Fin (arity s) => jobs (next τ s j) (topAt s j.val))).flatten ++ [(τ,s)]
termination_by s.nodes
decreasing_by exact top_lt s _

theorem jobs_size (τ : Address) (s : PlaneShape) :
    (jobs τ s).length = s.nodes + 1 := by
  rw [jobs, List.length_append, List.length_flatten, List.map_ofFn, Fin.sum_ofFn]
  refine congrArg (· + 1) (Eq.trans ?_ (children_sum s))
  exact sum_congr rfl fun j _ => jobs_size (next τ s j) (topAt s j.val)
termination_by s.nodes
decreasing_by exact top_lt s _

inductive Visit (r : PlaneShape) : Address → PlaneShape → Prop
  | start : Visit r [] r
  | child {τ : Address} {s : PlaneShape} (h : Visit r τ s) (j : Fin (arity s)) :
      Visit r (next τ s j) (topAt s j.val)

theorem visit_depth {r s : PlaneShape} {τ : Address} (h : Visit r τ s) :
    τ.length + s.nodes ≤ r.nodes := by
  induction h with
  | start => simp
  | @child τ s _ j ih =>
    have := top_lt s j
    simp only [next,List.length_cons]
    omega

theorem visit_mem {r s : PlaneShape} {τ : Address} (h : Visit r τ s) :
    (τ,s) ∈ jobs [] r := by
  have sub : ∀ a ∈ jobs τ s, a ∈ jobs [] r := by
    induction h with
    | start => exact fun _ ha => ha
    | @child t b _ j ih =>
      intro a ha
      apply ih
      rw [jobs]
      exact List.mem_append.mpr (Or.inl
        (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,ha⟩))
  apply sub
  rw [jobs]
  exact List.mem_append.mpr (Or.inr List.mem_cons_self)

/-- This bounds *IDs* at a single order only. It does not count bits,
oracle work or the additional space of a conditional-expectation sweep. -/
theorem id_cells (k N M : ℕ) :
    (∑ r ∈ PlaneShape.layer k, (jobs [] r).length * N * (N*M)) ≤
      4^k * ((k+1)*N*(N*M)) := by
  refine le_trans (b := ∑ _r ∈ PlaneShape.layer k, (k+1)*N*(N*M)) ?_ ?_
  · exact sum_le_sum fun r hr => by rw [jobs_size, PlaneShape.mem_layer.mp hr]
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (PlaneShape.card_layer_le k)

variable {V J K Z : Type} [Fintype V] [DecidableEq V] [Fintype Z]
  [Fintype J] [DecidableEq J] [Fintype K]
  {N M L : ℕ} {ζ γ : ℝ}

abbrev Column (V : Type) := V → Finset V → ℝ

def fits (e : Frame V Z) (p : Column V) : Prop :=
  ∀ x, Positive.exactAvoid (e.row x) = p x

def pass (p : Column V) (Y : Stage V J K) (j : J) : Column V :=
  fun x D => ∑ w, p w D * transfer Y j D w x

def phi {W : PlaneShape → Type} [∀ s, Fintype (W s)]
    (Y : ∀ s, Stage V (Fin (arity s)) (W s)) (p : V) : Address → Column V
  | [] => fun x _ => if p = x then 1 else 0
  | ⟨s,j⟩ :: τ => pass (phi Y p τ) (Y s) j

def start (p : V) : Frame V Unit where
  row x :=
    { π := fun _ => if p = x then 1 else 0
      nonneg := fun _ => by split <;> simp
      mass := by by_cases h : p = x <;> simp [h]
      outside := fun _ => 1
      bounded := fun _ => by simp
      blocked := fun _ => ∅ }
  total := by simp

theorem value_start (p : V) (f : Profile V) : value (start p) f = f p ∅ := by
  simp [value,start,ite_mul]

theorem fits_start {W : PlaneShape → Type} [∀ s, Fintype (W s)]
    (Y : ∀ s, Stage V (Fin (arity s)) (W s)) (p : V) :
    fits (start p) (phi Y p []) := by
  intro x
  funext D
  simp [Positive.exactAvoid, start, avoid, phi]

theorem fits_push (e : Frame V Z) (p : Column V) (hp : fits e p)
    (Y : Stage V J K) (i : J) (g : J → Profile V) (hg : ∀ j, UnitBound (g j)) :
    fits (push e Y i g hg) (pass p Y i) := by
  intro x
  funext D
  rw [push_avoid,pass]
  exact sum_congr rfl fun w _ => by rw [hp w]

/-- Fixed outputs, rather than a new existential witness for each choice
of signs. The child assumption only applies to frames whose unsigned
columns agree with the law dictated by this specific path. -/
theorem siblings (e : Frame V Z) (p : Column V) (hp : fits e p)
    (Y : Stage V J K) (f g : J → Profile V)
    (hf : ∀ i, UnitBound (f i)) (hg : ∀ i, UnitBound (g i))
    (R : J → ℕ)
    (child : ∀ (i : J) (u : Frame V (Post.State V Z K)), fits u (pass p Y i) →
      Pool.Hybrid N M L (R i) ζ γ (value u (f i)) (value u (g i)))
    (U : Finset J) :
    Pool.Hybrid N M L (∑ i ∈ U, R i) ζ γ (full e Y f)
      (full e Y (fun i => if i ∈ U then g i else f i)) := by
  induction U using Finset.induction_on with
  | empty =>
    have hz : (fun i => if i ∈ (∅ : Finset J) then g i else f i) = f := by simp
    rw [hz]
    exact ⟨fun _ => full e Y f,rfl,rfl,by simp⟩
  | @insert i U hi ih =>
    let a := fun j => if j ∈ U then g j else f j
    let b := fun j => if j ∈ insert i U then g j else f j
    have ha (j) : UnitBound (a j) := by
      unfold a; split
      · exact hg j
      · exact hf j
    have he (j) (h : j ≠ i) : a j = b j := by simp [a,b,h]
    have hstep := child i (push e Y i a ha) (fits_push e p hp Y i a ha)
    have left : f i = a i := (if_neg hi).symm
    have right : g i = b i := (if_pos (mem_insert_self i U)).symm
    rw [left, right, push_value e Y i a ha a (fun _ _ => rfl), push_value e Y i a ha b he] at hstep
    rw [sum_insert hi, Nat.add_comm]
    exact stitch ih hstep

end CriticalCounting.Ising.Spine.Route
