import CritFPTAS.WalksDefs

/-!
# The stopped walk as sums over live prefixes (walks.md §1, green.tex §`sec:green`)

Source: `proof/walks.md` lines 3–9 and `paper/parts/green.tex` lines 17–19 (the stopped walk).

From a **vertex start** at `a` the walk chooses a first slot uniformly among `d+1` slots and
afterwards uniformly among the `d` slots other than the arrival slot. It stops at the first
missing or repeated arrival. Before that time it displays a simple path. On a simple graph each
neighbour occupies exactly one slot, so the probability that the display starts with the simple
path `x_0 = a, x_1, …, x_i` is
`π = 1` for `i = 0` and `π = (d+1)⁻¹ d^{-(i-1)}` for `i ≥ 1`
(independently of the slot labelling).

A *live prefix* is stored **newest first**: `l = [x_i, …, x_1, x_0]` with `x_0 = a`
(so the display grows by `List.cons`). Equivalently `l` is the support of a simple path from the
current vertex `x_i` back to `a`.

The visitation probability is `h_a(v) = Σ_{live l with head v} π(l)`; we prove
`h_a(v) = d G(a,v)/(d+1)` for `v ≠ a` and `h_a(a) = 1` (walks.md line 3, green.tex line 19),
whence `Σ_y G(a,y)² ≤ ((d+1)/d)² Σ_v h_a(v)²`.
-/

namespace CritFPTAS
namespace Walks

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A live prefix from `a`, newest vertex first. -/
def IsLive (a : V) (l : List V) : Prop :=
  l.getLast? = some a ∧ l.Nodup ∧ l.IsChain G.Adj

instance (a : V) : DecidablePred (IsLive G a) := fun l => by
  unfold IsLive; infer_instance

/-- All lists of length at most `card V` (a finite superset of the live prefixes). -/
noncomputable def shortLists (V : Type*) [Fintype V] [DecidableEq V] : Finset (List V) :=
  (Finset.range (Fintype.card V + 1)).biUnion
    (fun k => (Finset.univ : Finset (Fin k → V)).image List.ofFn)

lemma mem_shortLists {l : List V} (h : l.length ≤ Fintype.card V) : l ∈ shortLists V := by
  simp only [shortLists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨l.length, by omega, fun i => l.get i, List.ofFn_get l⟩

/-- The finite set of live prefixes from `a`. -/
noncomputable def liveSet (a : V) : Finset (List V) := (shortLists V).filter (IsLive G a)

lemma mem_liveSet {a : V} {l : List V} : l ∈ liveSet G a ↔ IsLive G a l := by
  constructor
  · intro h; exact (Finset.mem_filter.1 h).2
  · intro h
    exact Finset.mem_filter.2 ⟨mem_shortLists (h.2.1.length_le_card), h⟩

/-- `π(l)`: probability that the display from a vertex start begins with the live prefix `l`. -/
noncomputable def liveWt (d : ℕ) (l : List V) : ℝ :=
  if l.length ≤ 1 then 1 else ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (l.length - 2)

omit [Fintype V] [DecidableEq V] in
lemma liveWt_nonneg (d : ℕ) (l : List V) : 0 ≤ liveWt d l := by
  unfold liveWt; split_ifs <;> positivity

/-- Visitation probability `h_a(v)` of the stopped walk from a vertex start at `a`. -/
noncomputable def visit (d : ℕ) (a v : V) : ℝ :=
  ∑ l ∈ (liveSet G a).filter (fun l => l.head? = some v), liveWt d l

lemma visit_nonneg (d : ℕ) (a v : V) : 0 ≤ visit G d a v :=
  Finset.sum_nonneg fun l _ => liveWt_nonneg d l

/-! ### Bridge to the Green function -/

/-- Sums over simple paths from `v` to `a` are sums over live prefixes from `a` with head `v`. -/
lemma sum_path_eq_sum_live (f : ℕ → ℝ) (v a : V) :
    ∑ p : G.Path v a, f p.1.length =
      ∑ l ∈ (liveSet G a).filter (fun l => l.head? = some v), f (l.length - 1) := by
  refine Finset.sum_bij (fun p _ => p.1.support) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, mem_liveSet, IsLive]
    refine ⟨⟨?_, p.2.support_nodup, p.1.isChain_adj_support⟩, ?_⟩
    · rw [List.getLast?_eq_some_getLast p.1.support_ne_nil, Walk.getLast_support]
    · rw [List.head?_eq_some_head p.1.support_ne_nil, Walk.head_support]
  · intro p _ q _ h
    exact Subtype.ext (Walk.support_injective h)
  · intro l hl
    simp only [Finset.mem_filter, mem_liveSet, IsLive] at hl
    obtain ⟨⟨hlast, hnd, hch⟩, hhead⟩ := hl
    have hne : l ≠ [] := by rintro rfl; simp at hhead
    have h1 : l.head hne = v := by rw [List.head?_eq_some_head hne] at hhead; simpa using hhead
    have h2 : l.getLast hne = a := by rw [List.getLast?_eq_some_getLast hne] at hlast; simpa using hlast
    let w : G.Walk v a := (Walk.ofSupport l hne hch).copy h1 h2
    have hw : w.support = l := by simp [w, Walk.support_copy, Walk.support_ofSupport]
    refine ⟨⟨w, Walk.isPath_def _ |>.2 (hw ▸ hnd)⟩, Finset.mem_univ _, hw⟩
  · intro p _
    simp [Walk.length_support]

/-- The trivial path is the only simple path from `a` to `a`. -/
lemma greenFn_self (d : ℕ) (a : V) : greenFn G d a a = 1 := by
  unfold greenFn
  rw [Fintype.sum_eq_single Path.nil]
  · simp
  · intro p hp
    exact absurd (Path.loop_eq p) hp

/-- `π` as a function of the path length `n = l.length - 1`. -/
noncomputable def lenWt (d n : ℕ) : ℝ :=
  if n = 0 then 1 else ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (n - 1)

lemma visit_eq_sum_path (d : ℕ) (a v : V) :
    visit G d a v = ∑ p : G.Path v a, lenWt d p.1.length := by
  rw [sum_path_eq_sum_live, visit]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [Finset.mem_filter, mem_liveSet, IsLive] at hl
  have hne : l ≠ [] := by rintro rfl; simp at hl
  have hpos : 1 ≤ l.length := List.length_pos_iff.2 hne
  unfold liveWt lenWt
  by_cases h : l.length ≤ 1
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
    congr 2

/-- `h_a(a) = 1`. -/
lemma visit_self (d : ℕ) (a : V) : visit G d a a = 1 := by
  rw [visit_eq_sum_path, Fintype.sum_eq_single Path.nil]
  · simp [lenWt]
  · intro p hp
    exact absurd (Path.loop_eq p) hp

/-- `h_a(v) = d G(a,v)/(d+1)` for `v ≠ a` (walks.md line 3). -/
lemma visit_eq_green (d : ℕ) (hd : 1 ≤ d) {a v : V} (hva : v ≠ a) :
    visit G d a v = (d : ℝ) / (d + 1) * greenFn G d a v := by
  rw [visit_eq_sum_path, greenFn_symm, greenFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlen : p.1.length ≠ 0 := by
    intro h0
    exact hva (Walk.eq_of_length_eq_zero h0)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold lenWt
  rw [if_neg hlen]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hlen
  rw [hn, Nat.succ_sub_one, pow_succ]
  field_simp

/-- **Reduction of (T1) to the stopped walk**: `Σ_y G(a,y)² ≤ ((d+1)/d)² Σ_v h_a(v)²`. -/
lemma green_sq_le_visit_sq (d : ℕ) (hd : 1 ≤ d) (a : V) :
    ∑ y, greenFn G d a y ^ 2 ≤ (((d : ℝ) + 1) / d) ^ 2 * ∑ v, visit G d a v ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hya : y = a
  · subst hya
    rw [greenFn_self, visit_self]
    have : (1 : ℝ) ≤ ((d + 1) / d) ^ 2 := by
      rw [one_le_sq_iff₀ (by positivity)]
      rw [le_div_iff₀ hd0]; linarith
    simpa using this
  · rw [visit_eq_green G d hd hya, mul_pow, ← mul_assoc, ← mul_pow]
    have : ((d : ℝ) + 1) / d * (d / (d + 1)) = 1 := by field_simp
    rw [this, one_pow, one_mul]

end Walks
end CritFPTAS
