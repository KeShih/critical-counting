import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [GEO-CNT] `geo_cnt`: proof (`N.geo_cnt`, the frozen type `GeoCntStmt d`)

arms.md:20 "It is also at most `C d^{−s+3l} W_{s+l+2}` by counting at most `C d^{s+l}` choices from
each `f` and using `r(x)≥r_f+s−l`"; arms.md:148 "each such `f` supplies at most `C d^{k+l}` possible
vertices `v`, at depth at least `r_f+k−l`". Frozen statement: `GeoCntStmt` (`SCArmsDefsPlan.lean:232`,
sha256 `805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem
`geo_cnt` (`SCArmsSubNodes.lean:28`).

**Proof** (constant `C = 18`). A closed ball of radius `r` in a graph of maximum degree `d + 1`,
`d ≥ 2`, has at most `3 d^r` vertices: the sphere of radius `r + 1` is covered by the neighbours at
distance `r + 1` of the sphere of radius `r`, and for `r ≥ 1` a vertex of that sphere has a neighbour
at distance `r − 1`, so at most `d` neighbours at distance `r + 1` (`geo_cnt_ball_card`). For a chord
`f`, every counted `v` has an endpoint `z ∈ f`, the vertex `u = armAt v k` in the ball of radius `l`
about `z`, and `v` in the ball of radius `k` about `u` (the arm is a walk of length `k`), so at most
`2 · 3d^l · 3d^k` vertices `v` are charged to `f`. Each has `r(v) = r(u) + k` and
`r_f ≤ r(z) ≤ r(u) + l` (depth is `1`-Lipschitz), hence `d^{−2r(v)} ≤ d^{−2k} d^{2l} d^{−2r_f}`.
Summing over `f ∈ F` gives `18 d^{3l} d^{−k} Σ_f d^{−2r_f}`.

No `may_assume`. Imports only the sorry-free `SCArmsDefsPlan`. Helpers are prefixed `geo_cnt_`.
The depth facts are adapted (restated and re-proved, about 30 lines) from
`SCForest.N.core_of_f10_aux.depth_le_walk`, `depth_spec`, `depth_of_mem`, `edgeDepth_le`
(`SCForestCoreBase.lean`, an upstream proof module that is not imported here, §4c) and from
`SCForest.exists_parent` (`SCForestCharge.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest

/-! ## Depth and arms in a breadth-first forest -/

section geo_cnt_depth

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

lemma geo_cnt_depth_le_walk {x i : V} (hi : i ∈ X) (p : H.Walk x i) :
    depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

lemma geo_cnt_depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

lemma geo_cnt_depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.le_zero.1 (geo_cnt_depth_le_walk hx Walk.nil)

/-- Depth is `1`-Lipschitz along walks: `r(z) ≤ r(u) + |p|` for a walk `p` from `z` to a rooted `u`. -/
lemma geo_cnt_depth_le_add {z u : V} (hu : Rooted H X u) (p : H.Walk z u) :
    depth H X z ≤ depth H X u + p.length := by
  obtain ⟨i, hi, q, hq⟩ := geo_cnt_depth_spec hu
  have h := geo_cnt_depth_le_walk hi (p.append q)
  rw [Walk.length_append] at h
  omega

lemma geo_cnt_edgeDepth_le {e : Sym2 V} {x : V} (hx : x ∈ e) :
    edgeDepth H X e ≤ depth H X x := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- One parent step from a rooted non-root vertex. -/
lemma geo_cnt_step (hpar : IsBFSForest H X par) {y : V} (hy : Rooted H X y) (hyX : y ∉ X) :
    H.Adj y ((par y).getD y) ∧ depth H X ((par y).getD y) + 1 = depth H X y ∧
      Rooted H X ((par y).getD y) := by
  obtain ⟨y', hpy, hadj, hd'⟩ := (hpar y).1 ⟨hy, hyX⟩
  simp only [hpy, Option.getD_some]
  refine ⟨hadj, hd', ?_⟩
  obtain ⟨i, hi, hri⟩ := hy
  exact ⟨i, hi, hadj.symm.reachable.trans hri⟩

/-- The first `j ≤ r(v)` parent steps from a rooted `v`: they stay rooted, lower the depth by one
each, and form a walk of length `j`. -/
lemma geo_cnt_iter (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) :
    ∀ j, j ≤ depth H X v →
      Rooted H X ((fun y => (par y).getD y)^[j] v) ∧
      depth H X ((fun y => (par y).getD y)^[j] v) + j = depth H X v ∧
      ∃ p : H.Walk v ((fun y => (par y).getD y)^[j] v), p.length = j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨hv, by simp, Walk.nil, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨hr, hdep, p, hp⟩ := ih (by omega)
    have hyX : (fun y => (par y).getD y)^[j] v ∉ X := by
      intro hm
      rw [geo_cnt_depth_of_mem hm] at hdep
      omega
    obtain ⟨hadj, hd', hr'⟩ := geo_cnt_step hpar hr hyX
    rw [Function.iterate_succ_apply']
    exact ⟨hr', by omega, p.concat hadj, by rw [Walk.length_concat, hp]⟩

/-- The arm vertex at offset `k ≤ r(v)`: rooted, of depth `r(v) − k`, within distance `k` of `v`. -/
lemma geo_cnt_arm (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) {k : ℕ}
    (hk : k ≤ depth H X v) :
    Rooted H X (armAt H X par v k) ∧ depth H X (armAt H X par v k) + k = depth H X v ∧
      H.edist v (armAt H X par v k) ≤ (k : ℕ∞) := by
  have hmin : min k (depth H X v) = k := min_eq_left hk
  obtain ⟨h1, h2, p, hp⟩ := geo_cnt_iter hpar hv k hk
  rw [armAt, hmin]
  refine ⟨h1, h2, ?_⟩
  calc H.edist v _ ≤ (p.length : ℕ∞) := edist_le p
    _ = (k : ℕ∞) := by rw [hp]

end geo_cnt_depth

/-! ## Balls in a graph of maximum degree `d + 1` -/

section geo_cnt_ball

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

open Classical in
/-- The sphere of radius `r` about `z`. -/
def geo_cnt_sph (H : SimpleGraph V) (z : V) (r : ℕ) : Finset V :=
  univ.filter (fun u => H.edist z u = (r : ℕ∞))

open Classical in
/-- The closed ball of radius `r` about `z`. -/
def geo_cnt_ball (H : SimpleGraph V) (z : V) (r : ℕ) : Finset V :=
  univ.filter (fun u => H.edist z u ≤ (r : ℕ∞))

lemma geo_cnt_mem_sph {z u : V} {r : ℕ} : u ∈ geo_cnt_sph H z r ↔ H.edist z u = (r : ℕ∞) := by
  simp only [geo_cnt_sph, Finset.mem_filter, Finset.mem_univ, true_and]

lemma geo_cnt_mem_ball {z u : V} {r : ℕ} : u ∈ geo_cnt_ball H z r ↔ H.edist z u ≤ (r : ℕ∞) := by
  simp only [geo_cnt_ball, Finset.mem_filter, Finset.mem_univ, true_and]

lemma geo_cnt_edist_nat {z u : V} {n : ℕ} (h : H.edist z u ≤ (n : ℕ∞)) :
    ∃ m : ℕ, m ≤ n ∧ H.edist z u = (m : ℕ∞) := by
  have h' : H.edist z u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h'
  refine ⟨m, ?_, hm.symm⟩
  rw [← hm] at h
  exact_mod_cast h

lemma geo_cnt_walk_succ {a b : V} {n : ℕ} (p : H.Walk a b) (hp : p.length = n + 1) :
    ∃ c, H.Adj a c ∧ ∃ q : H.Walk c b, q.length = n := by
  cases p with
  | nil => simp at hp
  | cons h q => exact ⟨_, h, q, by simpa using hp⟩

/-- A vertex at distance `n + 1` from `z` has a neighbour at distance at most `n`. -/
lemma geo_cnt_closer {z u : V} {n : ℕ} (h : H.edist z u = ((n + 1 : ℕ) : ℕ∞)) :
    ∃ w, H.Adj u w ∧ H.edist z w ≤ (n : ℕ∞) := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h
  obtain ⟨w, hw, q, hq⟩ := geo_cnt_walk_succ p.reverse (by rw [Walk.length_reverse, hp])
  refine ⟨w, hw, ?_⟩
  rw [edist_comm]
  calc H.edist w z ≤ (q.length : ℕ∞) := edist_le q
    _ = (n : ℕ∞) := by rw [hq]

lemma geo_cnt_edist_adj {z u w : V} (h : H.Adj u w) : H.edist z u ≤ H.edist z w + 1 := by
  calc H.edist z u ≤ H.edist z w + H.edist w u := SimpleGraph.edist_triangle
    _ = H.edist z w + 1 := by rw [edist_eq_one_iff_adj.2 h.symm]

lemma geo_cnt_card_filter_lt {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {x : α}
    (hx : x ∈ s) (hpx : ¬ p x) : (s.filter p).card < s.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, hpx⟩)

lemma geo_cnt_sph_zero (z : V) : geo_cnt_sph H z 0 ⊆ {z} := by
  intro u hu
  rw [geo_cnt_mem_sph, Nat.cast_zero, edist_eq_zero_iff] at hu
  exact Finset.mem_singleton.2 hu.symm

variable [DecidableRel H.Adj]

lemma geo_cnt_sph_one (z : V) : geo_cnt_sph H z 1 ⊆ H.neighborFinset z := by
  intro u hu
  rw [geo_cnt_mem_sph, Nat.cast_one, edist_eq_one_iff_adj] at hu
  exact (mem_neighborFinset _ _ _).2 hu

/-- For `r ≥ 1`, a vertex of the sphere of radius `r` has at most `d` neighbours at distance
`r + 1`. -/
lemma geo_cnt_up_card {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) (z : V) {r : ℕ} (hr : 1 ≤ r)
    {w : V} (hw : H.edist z w = (r : ℕ∞)) :
    ((H.neighborFinset w).filter (fun u => H.edist z u = ((r + 1 : ℕ) : ℕ∞))).card ≤ d := by
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [hr'] at hw
  obtain ⟨w', hww', hw'z⟩ := geo_cnt_closer hw
  have hlt := geo_cnt_card_filter_lt (s := H.neighborFinset w)
    (p := fun u => H.edist z u = ((r + 1 : ℕ) : ℕ∞)) ((mem_neighborFinset _ _ _).2 hww') (by
      intro heq
      rw [heq] at hw'z
      have : r + 1 ≤ r' := by exact_mod_cast hw'z
      omega)
  have := hdeg w
  rw [card_neighborFinset_eq_degree] at hlt
  omega

lemma geo_cnt_sph_succ_card {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) (z : V) {r : ℕ}
    (hr : 1 ≤ r) : (geo_cnt_sph H z (r + 1)).card ≤ d * (geo_cnt_sph H z r).card := by
  have hsub : geo_cnt_sph H z (r + 1) ⊆ (geo_cnt_sph H z r).biUnion
      (fun w => (H.neighborFinset w).filter (fun u => H.edist z u = ((r + 1 : ℕ) : ℕ∞))) := by
    intro u hu
    have hu' := geo_cnt_mem_sph.1 hu
    obtain ⟨w, huw, hw⟩ := geo_cnt_closer hu'
    refine Finset.mem_biUnion.2 ⟨w, ?_, ?_⟩
    · rw [geo_cnt_mem_sph]
      obtain ⟨m, hm, hmw⟩ := geo_cnt_edist_nat hw
      have h2 := geo_cnt_edist_adj (z := z) huw
      rw [hu', hmw] at h2
      have h3 : r + 1 ≤ m + 1 := by exact_mod_cast h2
      rw [hmw]
      exact_mod_cast (show m = r by omega)
    · rw [Finset.mem_filter, mem_neighborFinset]
      exact ⟨huw.symm, hu'⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ w ∈ geo_cnt_sph H z r,
        ((H.neighborFinset w).filter (fun u => H.edist z u = ((r + 1 : ℕ) : ℕ∞))).card
      ≤ (geo_cnt_sph H z r).card • d :=
        Finset.sum_le_card_nsmul _ _ _ fun w hw => geo_cnt_up_card hdeg z hr (geo_cnt_mem_sph.1 hw)
    _ = d * (geo_cnt_sph H z r).card := by rw [smul_eq_mul, mul_comm]

/-- `d · #S_r ≤ (d + 1) d^r`. -/
lemma geo_cnt_sph_card {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) (z : V) :
    ∀ r, d * (geo_cnt_sph H z r).card ≤ (d + 1) * d ^ r := by
  intro r
  induction r with
  | zero =>
    have h := Finset.card_le_card (geo_cnt_sph_zero (H := H) z)
    rw [Finset.card_singleton] at h
    simp only [pow_zero, mul_one]
    nlinarith
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h1 := Finset.card_le_card (geo_cnt_sph_one (H := H) z)
      rw [card_neighborFinset_eq_degree] at h1
      have h2 := hdeg z
      simp only [zero_add, pow_one]
      nlinarith
    · have h2 := geo_cnt_sph_succ_card hdeg z hr
      calc d * (geo_cnt_sph H z (r + 1)).card ≤ d * (d * (geo_cnt_sph H z r).card) :=
            Nat.mul_le_mul_left _ h2
        _ ≤ d * ((d + 1) * d ^ r) := Nat.mul_le_mul_left _ ih
        _ = (d + 1) * d ^ (r + 1) := by ring

lemma geo_cnt_ball_zero (z : V) : geo_cnt_ball H z 0 ⊆ {z} := by
  intro u hu
  rw [geo_cnt_mem_ball, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff] at hu
  exact Finset.mem_singleton.2 hu.symm

lemma geo_cnt_ball_succ (z : V) (r : ℕ) :
    geo_cnt_ball H z (r + 1) ⊆ geo_cnt_ball H z r ∪ geo_cnt_sph H z (r + 1) := by
  intro u hu
  rw [geo_cnt_mem_ball] at hu
  obtain ⟨m, hm, hmu⟩ := geo_cnt_edist_nat hu
  rw [Finset.mem_union, geo_cnt_mem_ball, geo_cnt_mem_sph, hmu]
  rcases Nat.lt_or_ge m (r + 1) with h | h
  · left; exact_mod_cast (show m ≤ r by omega)
  · right; exact_mod_cast (show m = r + 1 by omega)

lemma geo_cnt_ball_card_aux {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (z : V) :
    ∀ r, d * ((geo_cnt_ball H z r).card + 2) ≤ 3 * d ^ (r + 1) := by
  intro r
  induction r with
  | zero =>
    have h := Finset.card_le_card (geo_cnt_ball_zero (H := H) z)
    rw [Finset.card_singleton] at h
    simp only [zero_add, pow_one]
    nlinarith
  | succ r ih =>
    have h1 := (Finset.card_le_card (geo_cnt_ball_succ (H := H) z r)).trans
      (Finset.card_union_le _ _)
    have h2 := geo_cnt_sph_card hdeg z (r + 1)
    have h3 : d * ((geo_cnt_ball H z (r + 1)).card + 2) ≤
        d * ((geo_cnt_ball H z r).card + 2) + d * (geo_cnt_sph H z (r + 1)).card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have h4 : 3 * d ^ (r + 1) + (d + 1) * d ^ (r + 1) ≤ 3 * d ^ (r + 1 + 1) := by
      rw [pow_succ d (r + 1)]
      nlinarith [Nat.mul_le_mul_right (d ^ (r + 1)) hd]
    omega

/-- **A closed ball of radius `r` has at most `3 d^r` vertices** (maximum degree `d + 1`, `d ≥ 2`). -/
lemma geo_cnt_ball_card {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (z : V) (r : ℕ) :
    (geo_cnt_ball H z r).card ≤ 3 * d ^ r := by
  have h := geo_cnt_ball_card_aux hd hdeg z r
  have hd0 : 0 < d := by omega
  have h' : d * ((geo_cnt_ball H z r).card + 2) ≤ d * (3 * d ^ r) := by
    calc _ ≤ 3 * d ^ (r + 1) := h
      _ = d * (3 * d ^ r) := by ring
  have := Nat.le_of_mul_le_mul_left h' hd0
  omega

/-- An edge has at most two endpoints. -/
lemma geo_cnt_ends_card (f : Sym2 V) (s : Finset V) (hs : ∀ z ∈ s, z ∈ f) : s.card ≤ 2 := by
  induction f using Sym2.ind with
  | _ a b =>
    calc s.card ≤ ({a, b} : Finset V).card := Finset.card_le_card (by
          intro z hz
          rcases Sym2.mem_iff.1 (hs z hz) with rfl | rfl <;> simp)
      _ ≤ 2 := Finset.card_le_two

end geo_cnt_ball

/-! ## The count -/

section geo_cnt_main

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma geo_cnt_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := g)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ => hg x
    linarith

open Classical in
/-- The vertices charged to one chord `f`: rooted `v` with `k ≤ r(v)` whose arm vertex at offset `k`
is within `l` of an endpoint of `f`. -/
def geo_cnt_T (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (k l : ℕ) (f : Sym2 V) :
    Finset V :=
  univ.filter (fun v => Rooted H X v ∧ k ≤ depth H X v ∧
    ∃ z ∈ f, H.edist (armAt H X par v k) z ≤ (l : ℕ∞))

lemma geo_cnt_mem_T {H : SimpleGraph V} {X : Finset V} {par : V → Option V} {k l : ℕ}
    {f : Sym2 V} {v : V} :
    v ∈ geo_cnt_T H X par k l f ↔ Rooted H X v ∧ k ≤ depth H X v ∧
      ∃ z ∈ f, H.edist (armAt H X par v k) z ≤ (l : ℕ∞) := by
  simp only [geo_cnt_T, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At most `18 d^{l+k}` vertices are charged to one chord. -/
lemma geo_cnt_T_card {d : ℕ} (hd : 2 ≤ d) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ d + 1) {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) (k l : ℕ) (f : Sym2 V) :
    (geo_cnt_T H X par k l f).card ≤ 18 * d ^ (l + k) := by
  classical
  let E : Finset V := univ.filter (fun z => z ∈ f)
  have hE : ∀ z ∈ E, z ∈ f := fun z hz => (Finset.mem_filter.1 hz).2
  have hsubT : geo_cnt_T H X par k l f ⊆
      E.biUnion (fun z => (geo_cnt_ball H z l).biUnion (fun u => geo_cnt_ball H u k)) := by
    intro v hv
    obtain ⟨hvr, hk, z, hz, hzl⟩ := geo_cnt_mem_T.1 hv
    obtain ⟨-, -, hvu⟩ := geo_cnt_arm hpar hvr hk
    refine Finset.mem_biUnion.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩,
      Finset.mem_biUnion.2 ⟨armAt H X par v k, ?_, ?_⟩⟩
    · rw [geo_cnt_mem_ball, edist_comm]; exact hzl
    · rw [geo_cnt_mem_ball, edist_comm]; exact hvu
  refine (Finset.card_le_card hsubT).trans (Finset.card_biUnion_le.trans ?_)
  have hz : ∀ z, ((geo_cnt_ball H z l).biUnion (fun u => geo_cnt_ball H u k)).card ≤
      9 * d ^ (l + k) := by
    intro z
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ u ∈ geo_cnt_ball H z l, (geo_cnt_ball H u k).card
        ≤ ∑ _u ∈ geo_cnt_ball H z l, 3 * d ^ k :=
          Finset.sum_le_sum fun u _ => geo_cnt_ball_card hd hdeg u k
      _ = (geo_cnt_ball H z l).card * (3 * d ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (3 * d ^ l) * (3 * d ^ k) := Nat.mul_le_mul_right _ (geo_cnt_ball_card hd hdeg z l)
      _ = 9 * d ^ (l + k) := by ring
  calc ∑ z ∈ E, ((geo_cnt_ball H z l).biUnion (fun u => geo_cnt_ball H u k)).card
      ≤ ∑ _z ∈ E, 9 * d ^ (l + k) := Finset.sum_le_sum fun z _ => hz z
    _ = E.card * (9 * d ^ (l + k)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * (9 * d ^ (l + k)) := Nat.mul_le_mul_right _ (geo_cnt_ends_card f E hE)
    _ = 18 * d ^ (l + k) := by ring

/-- The weight of a vertex charged to `f`: `d^{−2r(v)} ≤ d^{−2k} d^{2l} d^{−2r_f}`. -/
lemma geo_cnt_T_wt {d : ℕ} (hd : 2 ≤ d) {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) {k l : ℕ} {f : Sym2 V} {v : V}
    (hv : v ∈ geo_cnt_T H X par k l f) :
    ((d : ℝ)⁻¹) ^ (2 * depth H X v) ≤
      ((d : ℝ)⁻¹) ^ (2 * k) * ((d : ℝ) ^ (2 * l) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have ha1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hda : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
  obtain ⟨hvr, hk, z, hz, hzl⟩ := geo_cnt_mem_T.1 hv
  obtain ⟨hur, hdep, -⟩ := geo_cnt_arm hpar hvr hk
  rw [edist_comm] at hzl
  obtain ⟨m, hm, hmz⟩ := geo_cnt_edist_nat hzl
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hmz
  have h1 := geo_cnt_depth_le_add hur p
  have h2 : edgeDepth H X f ≤ depth H X z := geo_cnt_edgeDepth_le hz
  have hle : edgeDepth H X f ≤ depth H X (armAt H X par v k) + l := by omega
  have hdl : (d : ℝ) ^ (2 * l) * ((d : ℝ)⁻¹) ^ (2 * l) = 1 := by rw [← mul_pow, hda, one_pow]
  have hmono : ((d : ℝ)⁻¹) ^ (2 * (depth H X (armAt H X par v k) + l)) ≤
      ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f) := pow_le_pow_of_le_one ha0 ha1 (by omega)
  rw [← hdep]
  calc ((d : ℝ)⁻¹) ^ (2 * (depth H X (armAt H X par v k) + k))
      = ((d : ℝ)⁻¹) ^ (2 * k) * ((d : ℝ)⁻¹) ^ (2 * depth H X (armAt H X par v k)) *
          ((d : ℝ) ^ (2 * l) * ((d : ℝ)⁻¹) ^ (2 * l)) := by
        rw [hdl, mul_one]; ring
    _ = ((d : ℝ)⁻¹) ^ (2 * k) *
          ((d : ℝ) ^ (2 * l) * ((d : ℝ)⁻¹) ^ (2 * (depth H X (armAt H X par v k) + l))) := by
        ring
    _ ≤ ((d : ℝ)⁻¹) ^ (2 * k) * ((d : ℝ) ^ (2 * l) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity))
          (by positivity)

/-- **[GEO-CNT] proved** (the frozen type `GeoCntStmt d`, `C = 18`). -/
theorem geo_cnt_proof {d : ℕ} (hd : 2 ≤ d) : GeoCntStmt d := by
  refine ⟨18, by norm_num, fun V _ _ H _ X par hdeg hpar F _ k l => ?_⟩
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hda : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
  have hdk : (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k = 1 := by rw [← mul_pow, hda, one_pow]
  calc _ ≤ ∑ v ∈ F.biUnion (geo_cnt_T H X par k l), ((d : ℝ)⁻¹) ^ (2 * depth H X v) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨-, hvr, hk, f, hf, z, hz, hzl⟩ := hv
        exact Finset.mem_biUnion.2 ⟨f, hf, geo_cnt_mem_T.2 ⟨hvr, hk, z, hz, hzl⟩⟩
    _ ≤ ∑ f ∈ F, ∑ v ∈ geo_cnt_T H X par k l f, ((d : ℝ)⁻¹) ^ (2 * depth H X v) :=
        geo_cnt_sum_biUnion_le F _ _ (fun _ => by positivity)
    _ ≤ 18 * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k *
          ∑ f ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ => ?_
        have hcard : ((geo_cnt_T H X par k l f).card : ℝ) ≤ 18 * (d : ℝ) ^ (l + k) := by
          exact_mod_cast geo_cnt_T_card hd hdeg hpar k l f
        calc ∑ v ∈ geo_cnt_T H X par k l f, ((d : ℝ)⁻¹) ^ (2 * depth H X v)
            ≤ (geo_cnt_T H X par k l f).card • (((d : ℝ)⁻¹) ^ (2 * k) *
                ((d : ℝ) ^ (2 * l) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f))) :=
              Finset.sum_le_card_nsmul _ _ _ fun v hv => geo_cnt_T_wt hd hpar hv
          _ = ((geo_cnt_T H X par k l f).card : ℝ) * (((d : ℝ)⁻¹) ^ (2 * k) *
                ((d : ℝ) ^ (2 * l) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f))) := nsmul_eq_mul _ _
          _ ≤ (18 * (d : ℝ) ^ (l + k)) * (((d : ℝ)⁻¹) ^ (2 * k) *
                ((d : ℝ) ^ (2 * l) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 18 * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f) *
                ((d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k) := by ring
          _ = 18 * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f) := by
              rw [hdk, mul_one]

/-- **[GEO-CNT] `geo_cnt`** (plan signature; arms.md:20 "It is also at most `C d^{−s+3l} W_{s+l+2}`
by counting at most `C d^{s+l}` choices from each `f` and using `r(x)≥r_f+s−l`"; arms.md:148). -/
theorem geo_cnt {d : ℕ} (hd : 2 ≤ d) : GeoCntStmt d :=
  geo_cnt_proof hd

end geo_cnt_main

end N
end SCArms
end CritFPTAS
