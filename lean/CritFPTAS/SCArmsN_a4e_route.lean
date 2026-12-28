import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-ARMS sub-node [A4E-ROUTE] `a4e_route` (obligation `scarms`, round 1)

Frozen statement: `A4ERouteStmt` (`SCArmsDefsPlan.lean:268`, sha256 `805de1f5…49f8`); template
`SCArmsSubNodes.lean:44` (sha256 `7465764b…c1e8`). Plan signature (`scratch/scarms/plan/PlanSigs.lean`):
`theorem a4e_route {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : SCForest.EarTrajStmt d) : A4ERouteStmt d`.
The interface binder `H_ear_traj` is the frozen [EAR-TRAJ] statement `SCForest.EarTrajStmt`
(`SCForestDefsNodes.lean`, v2, sha256 `25dc9a09…69b8`).

Source (arms.md:64 with `CORRECTIONS.md` R-A4, W-J §3.2 P-J1): "use the discounted kernel … Concatenate
the pivot step, the forest path of length `r`, and the lollipop of `e(v)` in `H` … This gives a fresh
first-failure route from `v_{k(i)}`. Its repeated vertex has relative index `I ≤ r + b + 1`, and the
extra weight is `d^{−(r+b)}·poly(r) ≤ Cθ^I`. Hence `Σ_v w_v e(v) ≤ C Σ_I θ^I Σ_j P(the first repeat
after j has relative index I | F_j)`."

## Proof (constants `θ = 3/4`, `λ = 3/2`, `C = 4 K (2d² + 4d)` with `(1+r)^16 ≤ K λ^r`)

Fix a breadth-first forest `par` of `H = exH P l` from `X = exX P l` (`exists_bfsForest`) and an
assignment `asg` of roots to pivots (`exists_assignment`). A term of `e(v)` is a lollipop `(L, a)`:
`L = v :: L'` a simple `H`-path, closing step `last L → L_a`, `a < |L| − 2` (`a4e_route_lol`).

1. **Polynomial to exponential.** `(1+r)^16 ≤ K λ^r` (`a4e_route_poly`), so
   `eRepSum ≤ K T`, `T = Σ_v ω_v e(v)`, `ω_v = d^{−2r(v)} λ^{r(v)}`.
2. **Backtracks.** A lollipop of `v` is *backtracking* if `v ∉ X` and `L_1 = par v`. Those with
   `a ≥ 1` inject (`L ↦ L.tail`) into the lollipops of `p = par v` with weight `d^{−2}`; those with
   `a = 0` inject jointly over the children (`(v, L) ↦ L.tail ++ [v]`) with equal weight. As
   `ω_v = (λ/d²) ω_p`, the backtracking part is `≤ c T`, `c = λ d^{−2}((d+1)d^{−2}+1) ≤ 3/4`, hence
   `T ≤ 4 N`, `N` the non-backtracking part (`a4e_route_bt`). (Cancelling the backtracks against the
   forest path is replaced by this absorption.)
3. **Routes.** For a non-backtracking lollipop of a rooted `v` with root `i` and pivot `v_j = asg i`:
   `σ = (L'.take k').reverse ++ (arm v ++ P_j)`, `k'` the first index with `L'_{k'} ∈ arm v` (or
   `|L'|`), repeat `z = L'_{k'}` (truncated) or `z = L_a` (the closing step). `σ` is a live list of
   `G[S]` extending `P_j = barePath (wpre u j)`, `z` a non-predecessor neighbour of its head
   (`a4e_route_spec`). `|σ| − j = k' + r + 2`; `I = pivIdx σ z − j` is `≤ r` (truncated) or
   `= 1 + r + a` (closing).
4. **Fibres.** For fixed `(j, σ, z)` and `v`, the lollipops of `v` routed to `(σ, z)` either all
   share the prefix `L.take (k'+2)` (truncated: their total mass is `≤ d^{−(k'+1)}` by the Kraft
   identity for the stopped walk, `a4e_route_lam`, from `Walks.sum_disp_ext`, `Walks.disp_ge_backs`),
   or are a single lollipop (closing). Hence the fibre is `≤ d^{−(|σ|−j)} g_I(r)` with
   `g_I(r) = dλ^r d^{−r}` (`I ≤ r`), `d²λ^r d^{−I}` (`r < I`), and `v` is the entry of `σ` at depth
   `r`, so `Σ_v ≤ Σ_r g_I(r) ≤ (2d²+4d) θ^I` (`a4e_route_fibre`, `a4e_route_gsum`).
5. **Forecasts.** [EAR-TRAJ] (ii) at each departure `j ≤ t`, each lag `I ≤ |S|` and horizon `|S|+1`
   (live lists have length `≤ |S|`) bounds the routed masses (`a4e_route_perj`).

Reuse (exact names): adapted from `SCForestN_same_charged.lean` (not imported): `same_charged_*` depth,
arm, `drop_idxOf`, `wpre_wpre`, `wpre_live`, `perj`; root: `SCForest.exists_bfsForest`,
`SCForest.exists_assignment`, `SCForest.exists_parent` (via the forest), `SCGreen.barePath_wpre`,
`SCGreen.barePath_wpre_self`, `SCGreen.barePath_wpre_tail`, `SCGreen.barePath_wpre_tail_live`,
`SCGreen.bare_path_mass_spec`, `Walks.pfrom`, `Walks.mem_pfrom`, `Walks.liveSet`, `Walks.mem_liveSet`,
`Walks.IsLive`, `Walks.liveWt`, `Walks.disp`, `Walks.sum_disp_ext`, `Walks.disp_ge_backs`,
`Walks.mem_backs_iff`, `Walks.sum_le_of_inj`, `exH_degree_le` (`SCArmsAssembly`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset Walks SimpleGraph SCGreen SCForest SCObs

/-! ## Depths and parents in a breadth-first forest (adapted from `SCForestN_same_charged`) -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

lemma a4e_route_depth_mem {x : V} (hx : x ∈ X) : depth H X x = 0 := by
  have : depth H X x ≤ 0 := Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩
  omega

lemma a4e_route_mem_of_depth {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  obtain ⟨i, hi, p, hp⟩ := Nat.sInf_mem hne
  have hp0 : p.length = 0 := hp.trans h0
  rw [Walk.eq_of_length_eq_zero hp0]
  exact hi

lemma a4e_route_rooted_of_adj {x y : V} (hxy : H.Adj x y) (hy : Rooted H X y) :
    Rooted H X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, hxy.reachable.trans hr⟩

/-- The parent step. -/
def a4e_route_up (par : V → Option V) : V → V := fun y => (par y).getD y

variable {H X}

lemma a4e_route_step {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) (h0 : 0 < depth H X v) :
    par v = some (a4e_route_up par v) ∧ H.Adj v (a4e_route_up par v) ∧
      depth H X (a4e_route_up par v) + 1 = depth H X v ∧
      Rooted H X (a4e_route_up par v) := by
  have hvX : v ∉ X := fun h => by
    rw [a4e_route_depth_mem H X h] at h0; exact lt_irrefl 0 h0
  obtain ⟨p, hp, hadj, hdp⟩ := (hpar v).1 ⟨hv, hvX⟩
  have hu : a4e_route_up par v = p := by simp [a4e_route_up, hp]
  rw [hu]
  exact ⟨hp, hadj, hdp, a4e_route_rooted_of_adj H X hadj.symm hv⟩

lemma a4e_route_iter {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) : ∀ q, q ≤ depth H X v →
      Rooted H X ((a4e_route_up par)^[q] v) ∧
        depth H X ((a4e_route_up par)^[q] v) + q = depth H X v
  | 0, _ => ⟨hv, by simp⟩
  | q + 1, hq => by
    obtain ⟨h1, h2⟩ := a4e_route_iter hpar hv q (by omega)
    obtain ⟨-, -, h3, h4⟩ := a4e_route_step hpar h1 (by omega)
    rw [Function.iterate_succ_apply']
    exact ⟨h4, by omega⟩

lemma a4e_route_root_mem {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) : treeRoot H X par v ∈ X := by
  obtain ⟨h1, h2⟩ := a4e_route_iter hpar hv (depth H X v) le_rfl
  show (a4e_route_up par)^[depth H X v] v ∈ X
  exact a4e_route_mem_of_depth H X h1 (by omega)

end graph

section ext

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)

lemma a4e_route_rooted_not_mem {x : V} (hx : Rooted (exH P l) (exX P l) x) :
    x ∉ l.toFinset := by
  obtain ⟨i, hi, ⟨p⟩⟩ := hx
  cases p with
  | nil => exact (Finset.mem_filter.1 hi).2.1
  | cons h _ => exact h.2.1

lemma a4e_route_ext_adj {a b : V} (h : (exH P l).Adj a b) : P.GS.Adj a b := h.1

end ext

/-! ## Arms -/

section lists

variable {V : Type*} [DecidableEq V]

/-- The arm `[v, f v, …, f^n v]` (newest first). -/
def a4e_route_arm (f : V → V) : ℕ → V → List V
  | 0, v => [v]
  | n + 1, v => v :: a4e_route_arm f n (f v)

lemma a4e_route_arm_length (f : V → V) : ∀ n v, (a4e_route_arm f n v).length = n + 1
  | 0, _ => rfl
  | n + 1, v => by simp [a4e_route_arm, a4e_route_arm_length f n]

lemma a4e_route_arm_cons (f : V → V) : ∀ n v, ∃ rest, a4e_route_arm f n v = v :: rest
  | 0, _ => ⟨[], rfl⟩
  | _ + 1, _ => ⟨_, rfl⟩

lemma a4e_route_arm_head (f : V → V) (n : ℕ) (v : V) :
    (a4e_route_arm f n v).head? = some v := by
  obtain ⟨rest, h⟩ := a4e_route_arm_cons f n v
  rw [h]; rfl

lemma a4e_route_mem_arm (f : V → V) : ∀ n v u, u ∈ a4e_route_arm f n v → ∃ q ≤ n, f^[q] v = u
  | 0, v, u, h => ⟨0, le_rfl, by simp [a4e_route_arm] at h; simp [h]⟩
  | n + 1, v, u, h => by
    simp only [a4e_route_arm, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := a4e_route_mem_arm f n (f v) u h
      exact ⟨q + 1, by omega, by rw [Function.iterate_succ_apply]⟩

lemma a4e_route_arm_getLast (f : V → V) : ∀ n v,
    (a4e_route_arm f n v).getLast? = some (f^[n] v)
  | 0, _ => rfl
  | n + 1, v => by
    obtain ⟨rest, hr⟩ := a4e_route_arm_cons f n (f v)
    show (v :: a4e_route_arm f n (f v)).getLast? = _
    rw [hr, List.getLast?_cons_cons, ← hr, a4e_route_arm_getLast f n (f v),
      Function.iterate_succ_apply]

end lists

section arm

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}

/-- The arm of a rooted vertex `v` of depth `n`. -/
lemma a4e_route_arm_facts {par : V → Option V} (hpar : IsBFSForest H X par) : ∀ n v,
    Rooted H X v → depth H X v = n →
    (∀ u ∈ a4e_route_arm (a4e_route_up par) n v, Rooted H X u ∧ depth H X u ≤ n) ∧
    (a4e_route_arm (a4e_route_up par) n v).Nodup ∧
    (a4e_route_arm (a4e_route_up par) n v).IsChain H.Adj ∧
    (∀ u ∈ a4e_route_arm (a4e_route_up par) n v,
      (a4e_route_arm (a4e_route_up par) n v).idxOf u + depth H X u = n)
  | 0, v, hv, h0 => by
    refine ⟨fun u hu => ?_, List.nodup_singleton v, List.IsChain.singleton v, fun u hu => ?_⟩
    · simp only [a4e_route_arm, List.mem_singleton] at hu
      subst hu; exact ⟨hv, by omega⟩
    · simp only [a4e_route_arm, List.mem_singleton] at hu
      subst hu; simp [a4e_route_arm, h0]
  | n + 1, v, hv, hn => by
    obtain ⟨-, hadj, hdep, hrt⟩ := a4e_route_step hpar hv (by omega)
    obtain ⟨ih1, ih2, ih3, ih4⟩ :=
      a4e_route_arm_facts hpar n (a4e_route_up par v) hrt (by omega)
    have hnot : v ∉ a4e_route_arm (a4e_route_up par) n (a4e_route_up par v) := fun hm => by
      have := (ih1 v hm).2; omega
    refine ⟨fun u hu => ?_, List.nodup_cons.2 ⟨hnot, ih2⟩, ?_, fun u hu => ?_⟩
    · simp only [a4e_route_arm, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨hv, by omega⟩
      · exact ⟨(ih1 u hu).1, by have := (ih1 u hu).2; omega⟩
    · show (v :: a4e_route_arm (a4e_route_up par) n (a4e_route_up par v)).IsChain H.Adj
      rw [List.isChain_cons]
      refine ⟨fun b hb => ?_, ih3⟩
      rw [a4e_route_arm_head] at hb
      obtain rfl : a4e_route_up par v = b := Option.some.inj (Option.mem_def.1 hb)
      exact hadj
    · show (v :: a4e_route_arm (a4e_route_up par) n (a4e_route_up par v)).idxOf u + _ = _
      simp only [a4e_route_arm, List.mem_cons] at hu
      rcases hu with rfl | hu
      · rw [List.idxOf_cons_self]; omega
      · have hne : v ≠ u := fun h => hnot (h ▸ hu)
        rw [List.idxOf_cons_ne _ hne]
        have := ih4 u hu; omega

/-- The second entry of the arm of a vertex of positive depth is its parent. -/
lemma a4e_route_arm_succ (f : V → V) (n : ℕ) (v : V) :
    a4e_route_arm f (n + 1) v = v :: a4e_route_arm f n (f v) := rfl

end arm

/-! ## Lollipops: the terms of `e(v)` -/

section lol

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The lollipops of `v`: a simple path `L ∈ pfrom H v` and a closing index `a < |L| − 2` with
`last L ∼ L_a` (the nonzero terms of `SCObs.eRep`). -/
def a4e_route_lol (v : V) : Finset ((_ : List V) × ℕ) :=
  (pfrom H v).sigma (fun L => (range (L.length - 2)).filter
    (fun a => H.Adj (L.getLast?.getD v) (L.getD a v)))

lemma a4e_route_mem_lol {v : V} {x : (_ : List V) × ℕ} :
    x ∈ a4e_route_lol H v ↔ x.1 ∈ pfrom H v ∧ x.2 + 2 < x.1.length ∧
      H.Adj (x.1.getLast?.getD v) (x.1.getD x.2 v) := by
  unfold a4e_route_lol
  rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩

/-- `e(v)` as a sum over lollipops. -/
lemma a4e_route_eRep_eq (d : ℕ) (v : V) :
    eRep H d v = ∑ x ∈ a4e_route_lol H v, ((d : ℝ)⁻¹) ^ (x.1.length + x.2) := by
  unfold eRep a4e_route_lol
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_filter]

lemma a4e_route_lol_wt_nonneg (d : ℕ) (x : (_ : List V) × ℕ) :
    0 ≤ ((d : ℝ)⁻¹) ^ (x.1.length + x.2) := by positivity

/-- A simple path reversed is a live list. -/
lemma a4e_route_pfrom_rev {v : V} {L : List V} :
    L ∈ pfrom H v ↔ L.reverse ∈ liveSet H v := by
  rw [mem_pfrom, mem_liveSet]
  unfold IsLive
  rw [List.getLast?_reverse, List.nodup_reverse, List.isChain_reverse]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3.imp fun _ _ h => h.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3.imp fun _ _ h => h.symm⟩

/-- A list of length at least two splits off its last two entries. -/
lemma a4e_route_split2 {L : List V} (h : 2 ≤ L.length) : ∃ L₀ y z, L = L₀ ++ [y, z] := by
  have e := (List.take_append_drop (L.length - 2) L).symm
  have hlen : (L.drop (L.length - 2)).length = 2 := by rw [List.length_drop]; omega
  obtain ⟨y, z, hyz⟩ := List.length_eq_two.1 hlen
  exact ⟨_, y, z, by rw [hyz] at e; exact e⟩

/-- The closing indices of a simple path inject into the earlier neighbours (`backs`) of the head
of its reversal. -/
lemma a4e_route_card_close_le {v : V} {L : List V} (hL : L ∈ pfrom H v) :
    ((range (L.length - 2)).filter (fun a => H.Adj (L.getLast?.getD v) (L.getD a v))).card ≤
      (backs H L.reverse).card := by
  rcases Nat.lt_or_ge L.length 2 with hlt | hge
  · rw [show L.length - 2 = 0 by omega, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨L₀, y, z, rfl⟩ := a4e_route_split2 hge
  have hnd := (mem_pfrom.1 hL).2.1
  refine Finset.card_le_card_of_injOn (fun a => (L₀ ++ [y, z]).getD a v) ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    have hlen : (L₀ ++ [y, z]).length = L₀.length + 2 := by simp
    have ha' : a < L₀.length := by omega
    have hget : (L₀ ++ [y, z]).getD a v = L₀[a] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ha', List.getElem?_eq_getElem ha']
      rfl
    have hlast : (L₀ ++ [y, z]).getLast?.getD v = z := by simp
    rw [Finset.mem_coe, mem_backs_iff]
    refine ⟨z, y, L₀.reverse, by simp, ?_, ?_⟩
    · have := ha.2; rw [hlast] at this; exact this
    · show (L₀ ++ [y, z]).getD a v ∈ L₀.reverse
      rw [hget, List.mem_reverse]; exact List.getElem_mem ha'
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    have hlen : (L₀ ++ [y, z]).length = L₀.length + 2 := by simp
    have ha' : a < (L₀ ++ [y, z]).length := by rw [hlen] at ha ⊢; omega
    have hb' : b < (L₀ ++ [y, z]).length := by rw [hlen] at hb ⊢; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
      List.getElem?_eq_getElem hb', Option.getD_some] at hab
    exact (hnd.getElem_inj_iff).1 hab

/-- **First-repeat mass** (the Kraft identity of the stopped walk): the lollipops of `v` whose path
extends a simple path `p` with `|p| ≥ 2` have total mass `Σ d^{−|L|} ≤ d^{−(|p|−1)}` (first-repeat
events are disjoint). -/
theorem a4e_route_lam {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x, H.degree x ≤ d + 1) (v : V) (p : List V)
    (hp : p ∈ pfrom H v) (h2 : 2 ≤ p.length) :
    ∑ x ∈ (a4e_route_lol H v).filter (fun x => p <+: x.1), ((d : ℝ)⁻¹) ^ x.1.length ≤
      ((d : ℝ)⁻¹) ^ (p.length - 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- step 1: count the closing indices
  have e1 : ∑ x ∈ (a4e_route_lol H v).filter (fun x => p <+: x.1), ((d : ℝ)⁻¹) ^ x.1.length =
      ∑ L ∈ (pfrom H v).filter (fun L => p <+: L),
        (((range (L.length - 2)).filter
          (fun a => H.Adj (L.getLast?.getD v) (L.getD a v))).card : ℝ) * ((d : ℝ)⁻¹) ^ L.length := by
    rw [Finset.sum_filter, Finset.sum_filter]
    unfold a4e_route_lol
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun L _ => ?_
    split_ifs with h
    · simp only [Finset.sum_const, nsmul_eq_mul]
    · simp
  rw [e1]
  -- step 2: closing indices ≤ backs of the reversal; reverse the paths
  have e2 : ∑ L ∈ (pfrom H v).filter (fun L => p <+: L),
        (((range (L.length - 2)).filter
          (fun a => H.Adj (L.getLast?.getD v) (L.getD a v))).card : ℝ) * ((d : ℝ)⁻¹) ^ L.length ≤
      ∑ M ∈ (liveSet H v).filter (fun M => p.reverse <:+ M),
        ((backs H M).card : ℝ) * ((d : ℝ)⁻¹) ^ M.length := by
    refine le_of_le_of_eq (Finset.sum_le_sum (g := fun L =>
      ((backs H L.reverse).card : ℝ) * ((d : ℝ)⁻¹) ^ L.length) fun L hL =>
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast a4e_route_card_close_le H (Finset.mem_filter.1 hL).1)
          (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ L.length)) ?_
    refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_filter] at hL ⊢
      exact ⟨(a4e_route_pfrom_rev H).1 hL.1, List.reverse_suffix.2 hL.2⟩
    · intro M hM
      rw [Finset.mem_filter] at hM ⊢
      refine ⟨(a4e_route_pfrom_rev H).2 (by rw [List.reverse_reverse]; exact hM.1), ?_⟩
      rw [← List.reverse_suffix, List.reverse_reverse]; exact hM.2
    · intro L _; exact List.reverse_reverse L
    · intro M _; exact List.reverse_reverse M
    · intro L _; rw [List.length_reverse]
  refine e2.trans ?_
  -- step 3: `|backs M| d^{−|M|} ≤ (d+1) d^{−1} Pr(P = M)`, and the display law
  have hτ : IsLive H v p.reverse := (mem_liveSet H).1 ((a4e_route_pfrom_rev H).1 hp)
  have e3 : ∀ M ∈ (liveSet H v).filter (fun M => p.reverse <:+ M),
      ((backs H M).card : ℝ) * ((d : ℝ)⁻¹) ^ M.length ≤
        ((d : ℝ) + 1) * (d : ℝ)⁻¹ * disp H d M := by
    intro M hM
    rw [Finset.mem_filter, mem_liveSet] at hM
    have hlen : 2 ≤ M.length := by
      have := hM.2.length_le; rw [List.length_reverse] at this; omega
    have hb := disp_ge_backs hd hdeg hM.1
    have hw : liveWt d M = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (M.length - 2) := by
      unfold liveWt; rw [if_neg (by omega)]
    rw [hw] at hb
    have hp2 : ((d : ℝ)⁻¹) ^ M.length = ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ (M.length - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hp2]
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have key : ((backs H M).card : ℝ) * (((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ (M.length - 2)) =
        ((d : ℝ) + 1) * (d : ℝ)⁻¹ *
          (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (M.length - 2) * ((backs H M).card : ℝ) / d) := by
      field_simp
    rw [key]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  refine (Finset.sum_le_sum e3).trans ?_
  rw [← Finset.mul_sum, sum_disp_ext v p.reverse hτ]
  have hw : liveWt d p.reverse = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 2) := by
    unfold liveWt; rw [List.length_reverse, if_neg (by omega)]
  rw [hw, show p.length - 1 = (p.length - 2) + 1 by omega, pow_succ]
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  apply le_of_eq
  field_simp

end lol

/-! ## Polynomial factors -/

/-- `(1+r)^16 ≤ K (3/2)^r` for all `r` (`tendsto_pow_const_div_const_pow_of_one_lt`). -/
lemma a4e_route_poly : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, (1 + (r : ℝ)) ^ 16 ≤ K * (3 / 2 : ℝ) ^ r := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 16 (by norm_num : (1 : ℝ) < 3 / 2)
  have hev := (tendsto_order.1 ht).2 1 one_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have hall : ∀ n : ℕ, (n : ℝ) ^ 16 ≤ ((N : ℝ) ^ 16 + 1) * (3 / 2 : ℝ) ^ n := by
    intro n
    have hp : (0 : ℝ) < (3 / 2 : ℝ) ^ n := by positivity
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rcases Nat.lt_or_ge n N with hlt | hge
    · have : (n : ℝ) ^ 16 ≤ (N : ℝ) ^ 16 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlt.le) _
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 16]
    · have := hN n hge
      rw [div_lt_one hp] at this
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 16]
  refine ⟨((N : ℝ) ^ 16 + 1) * (3 / 2), by positivity, fun r => ?_⟩
  have := hall (r + 1)
  push_cast at this
  rw [pow_succ] at this
  calc (1 + (r : ℝ)) ^ 16 = ((r : ℝ) + 1) ^ 16 := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-! ## Backtracking lollipops are absorbed -/

section bt

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V}

/-- The exponential depth weight `ω_r = d^{−2r} (3/2)^r`. -/
def a4e_route_om (d r : ℕ) : ℝ := ((d : ℝ)⁻¹) ^ (2 * r) * (3 / 2 : ℝ) ^ r

lemma a4e_route_om_nonneg (d r : ℕ) : 0 ≤ a4e_route_om d r := by unfold a4e_route_om; positivity

lemma a4e_route_om_succ (d r : ℕ) :
    a4e_route_om d (r + 1) = (3 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ 2 * a4e_route_om d r := by
  unfold a4e_route_om
  rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add, pow_succ]; ring

variable (X) in
/-- A backtracking lollipop of `v`: `v` is not a root and the path steps first to the parent. -/
def a4e_route_bt (par : V → Option V) (v : V) (L : List V) : Prop :=
  v ∉ X ∧ L.getD 1 v = a4e_route_up par v

instance a4e_route_bt_dec (par : V → Option V) (v : V) : DecidablePred (a4e_route_bt X par v) :=
  fun L => inferInstanceAs (Decidable (v ∉ X ∧ L.getD 1 v = a4e_route_up par v))

lemma a4e_route_getD_irrel {L : List V} {i : ℕ} (h : i < L.length) (a b : V) :
    L.getD i a = L.getD i b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

lemma a4e_route_getLastD_irrel {L : List V} (h : L ≠ []) (a b : V) :
    L.getLast?.getD a = L.getLast?.getD b := by
  rw [List.getLast?_eq_some_getLast h]; rfl

/-- A lollipop path starts at `v`: `L = v :: L.tail`. -/
lemma a4e_route_pfrom_cons {v : V} {L : List V} (hL : L ∈ pfrom H v) : L = v :: L.tail := by
  have h := (mem_pfrom.1 hL).1
  rcases L with _ | ⟨a, L⟩
  · simp at h
  · simp at h; subst h; rfl

/-- Backtracks with `a ≥ 1` inject (`L ↦ L.tail`) into the lollipops of the parent, weight `d^{−2}`. -/
lemma a4e_route_bt1 {par : V → Option V} {d : ℕ} (v p : V) (hp : a4e_route_up par v = p) :
    ∑ x ∈ (a4e_route_lol H v).filter (fun x => a4e_route_bt X par v x.1 ∧ x.2 ≠ 0),
        ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
      ((d : ℝ)⁻¹) ^ 2 * ∑ y ∈ a4e_route_lol H p, ((d : ℝ)⁻¹) ^ (y.1.length + y.2) := by
  rw [Finset.mul_sum]
  refine Walks.sum_le_of_inj (fun x => (⟨x.1.tail, x.2 - 1⟩ : (_ : List V) × ℕ))
    (fun y _ => by positivity) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, a4e_route_mem_lol] at hx
    obtain ⟨⟨hL, hlen, hadj⟩, ⟨-, hb⟩, ha⟩ := hx
    obtain ⟨L, a⟩ := x
    simp only at hL hlen hadj hb ha
    have hc := a4e_route_pfrom_cons hL
    obtain ⟨hh, hnd, hch⟩ := mem_pfrom.1 hL
    rw [hc] at hnd hch hlen hadj hb
    set L' := L.tail with hL'
    have hL'ne : L' ≠ [] := by rintro h; rw [h] at hlen; simp at hlen
    have hlen' : L.length = L'.length + 1 := by rw [hc]; simp
    have hhead : L'.head? = some p := by
      obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hL'ne
      rw [hys] at hb ⊢
      simp at hb; rw [hb, hp]; rfl
    rw [a4e_route_mem_lol]
    simp only
    refine ⟨mem_pfrom.2 ⟨hhead, (List.nodup_cons.1 hnd).2, hch.tail⟩, by
      simp only [List.length_cons] at hlen; omega, ?_⟩
    have hlast : (v :: L').getLast?.getD v = L'.getLast?.getD p := by
      obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hL'ne
      rw [hys, List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)]
      rfl
    have hget : (v :: L').getD a v = L'.getD (a - 1) p := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [List.getD_cons_succ, show a' + 1 - 1 = a' by omega]
      exact a4e_route_getD_irrel (by simp only [List.length_cons] at hlen; omega) v p
    rw [hlast, hget] at hadj
    exact hadj
  · intro x hx y hy hxy
    rw [Finset.mem_filter, a4e_route_mem_lol] at hx hy
    obtain ⟨L, a⟩ := x
    obtain ⟨M, b⟩ := y
    simp only [Sigma.mk.injEq] at hxy hx hy
    obtain ⟨h1, h2⟩ := hxy
    have hcL := a4e_route_pfrom_cons hx.1.1
    have hcM := a4e_route_pfrom_cons hy.1.1
    have hLM : L = M := by rw [hcL, hcM, h1]
    subst hLM
    have hab : a = b := by have := eq_of_heq h2; omega
    subst hab; rfl
  · intro x hx
    rw [Finset.mem_filter, a4e_route_mem_lol] at hx
    obtain ⟨L, a⟩ := x
    simp only at hx ⊢
    obtain ⟨⟨hL, hlen, -⟩, -, ha⟩ := hx
    rw [← pow_add]
    apply le_of_eq; congr 1
    rw [List.length_tail]; omega

/-- Backtracks with `a = 0` inject jointly over the children (`(v, L) ↦ L.tail ++ [v]`) into the
lollipops of the parent, with equal weight. -/
lemma a4e_route_bt0 {par : V → Option V} (hpar : IsBFSForest H X par) {d : ℕ} (p : V)
    (S : Finset V) (hS : ∀ v ∈ S, Rooted H X v ∧ v ∉ X ∧ a4e_route_up par v = p) :
    ∑ v ∈ S, ∑ x ∈ (a4e_route_lol H v).filter (fun x => a4e_route_bt X par v x.1 ∧ x.2 = 0),
        ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
      ∑ y ∈ a4e_route_lol H p, ((d : ℝ)⁻¹) ^ (y.1.length + y.2) := by
  rw [← Finset.sum_sigma (f := fun z : (_ : V) × ((_ : List V) × ℕ) =>
    ((d : ℝ)⁻¹) ^ (z.2.1.length + z.2.2))]
  refine Walks.sum_le_of_inj (fun z => (⟨z.2.1.tail ++ [z.1], 0⟩ : (_ : List V) × ℕ))
    (fun y _ => by positivity) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_sigma, Finset.mem_filter, a4e_route_mem_lol] at hz
    obtain ⟨v, L, a⟩ := z
    simp only at hz ⊢
    obtain ⟨hvS, ⟨hL, hlen, hadj⟩, ⟨hvX, hb⟩, ha⟩ := hz
    subst ha
    obtain ⟨hvR, -, hup⟩ := hS v hvS
    have h0 : 0 < depth H X v := by
      rcases Nat.eq_zero_or_pos (depth H X v) with h | h
      · exact absurd (a4e_route_mem_of_depth H X hvR h) hvX
      · exact h
    have hvp : H.Adj v p := hup ▸ (a4e_route_step hpar hvR h0).2.1
    have hc := a4e_route_pfrom_cons hL
    obtain ⟨hh, hnd, hch⟩ := mem_pfrom.1 hL
    rw [hc] at hnd hch hlen hadj hb
    set L' := L.tail with hL'
    have hL'ne : L' ≠ [] := by rintro h; rw [h] at hlen; simp at hlen
    have hhead : L'.head? = some p := by
      obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hL'ne
      rw [hys] at hb ⊢
      simp at hb; rw [hb, hup]; rfl
    have hvL' : v ∉ L' := (List.nodup_cons.1 hnd).1
    rw [List.getLast?_cons, a4e_route_getLastD_irrel hL'ne _ v, List.getD_cons_zero] at hadj
    rw [a4e_route_mem_lol]
    simp only
    refine ⟨mem_pfrom.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hL'ne
      rw [hys] at hhead ⊢; simpa using hhead
    · rw [List.nodup_append]
      refine ⟨(List.nodup_cons.1 hnd).2, List.nodup_singleton v, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; subst hab; exact hvL' ha
    · rw [List.isChain_append]
      refine ⟨hch.tail, List.IsChain.singleton v, fun a ha b hb => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      rw [List.getLast?_eq_some_getLast hL'ne, Option.mem_def, Option.some.injEq] at ha
      subst ha
      rw [List.getLast?_eq_some_getLast hL'ne] at hadj
      exact hadj
    · simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    · rw [List.getLast?_append, List.getLast?_singleton]
      simp only [Option.some_or, Option.getD_some]
      obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hL'ne
      rw [hys] at hhead ⊢
      simp at hhead; subst hhead
      simpa using hvp
  · intro z hz z' hz' hzz
    rw [Finset.mem_sigma, Finset.mem_filter, a4e_route_mem_lol] at hz hz'
    obtain ⟨v, L, a⟩ := z
    obtain ⟨v', L₂, a'⟩ := z'
    simp only [Sigma.mk.injEq] at hzz hz hz'
    obtain ⟨h1, -⟩ := hzz
    obtain ⟨h2, h3⟩ := List.append_inj' h1 rfl
    simp only [List.cons.injEq, and_true] at h3
    subst h3
    have hcL := a4e_route_pfrom_cons hz.2.1.1
    have hcM := a4e_route_pfrom_cons hz'.2.1.1
    have hLM : L = L₂ := by rw [hcL, hcM, h2]
    subst hLM
    have ha : a = 0 := hz.2.2.2
    have ha' : a' = 0 := hz'.2.2.2
    subst ha; subst ha'; rfl
  · intro z hz
    rw [Finset.mem_sigma, Finset.mem_filter, a4e_route_mem_lol] at hz
    obtain ⟨v, L, a⟩ := z
    simp only at hz ⊢
    obtain ⟨-, ⟨hL, hlen, -⟩, -, ha⟩ := hz
    subst ha
    apply le_of_eq; congr 1
    rw [List.length_append, List.length_tail, List.length_singleton]; omega

/-- **Claim A**: over the children `S` of `p`, the backtracking lollipops weigh at most
`((d+1) d^{−2} + 1) e(p)`. -/
lemma a4e_route_btA {par : V → Option V} (hpar : IsBFSForest H X par) {d : ℕ}
    (hdeg : ∀ x, H.degree x ≤ d + 1) (p : V) (S : Finset V)
    (hS : ∀ v ∈ S, Rooted H X v ∧ v ∉ X ∧ a4e_route_up par v = p) :
    ∑ v ∈ S, ∑ x ∈ (a4e_route_lol H v).filter (fun x => a4e_route_bt X par v x.1),
        ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
      (((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2 + 1) *
        ∑ y ∈ a4e_route_lol H p, ((d : ℝ)⁻¹) ^ (y.1.length + y.2) := by
  have hsplit : ∀ v, ∑ x ∈ (a4e_route_lol H v).filter (fun x => a4e_route_bt X par v x.1),
      ((d : ℝ)⁻¹) ^ (x.1.length + x.2) =
      ∑ x ∈ (a4e_route_lol H v).filter (fun x => a4e_route_bt X par v x.1 ∧ x.2 ≠ 0),
        ((d : ℝ)⁻¹) ^ (x.1.length + x.2) +
      ∑ x ∈ (a4e_route_lol H v).filter (fun x => a4e_route_bt X par v x.1 ∧ x.2 = 0),
        ((d : ℝ)⁻¹) ^ (x.1.length + x.2) := by
    intro v
    rw [← Finset.sum_filter_add_sum_filter_not
      ((a4e_route_lol H v).filter (fun x => a4e_route_bt X par v x.1)) (fun x => x.2 ≠ 0),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext x; simp
  simp only [hsplit, Finset.sum_add_distrib]
  have hcard : (S.card : ℝ) ≤ (d : ℝ) + 1 := by
    have hsub : S ⊆ H.neighborFinset p := by
      intro v hv
      obtain ⟨hvR, hvX, hup⟩ := hS v hv
      have h0 : 0 < depth H X v := by
        rcases Nat.eq_zero_or_pos (depth H X v) with h | h
        · exact absurd (a4e_route_mem_of_depth H X hvR h) hvX
        · exact h
      rw [mem_neighborFinset]
      exact (hup ▸ (a4e_route_step hpar hvR h0).2.1).symm
    have := (Finset.card_le_card hsub).trans ((card_neighborFinset_eq_degree H p).le.trans (hdeg p))
    exact_mod_cast this
  have h1 : ∑ v ∈ S, ∑ x ∈ (a4e_route_lol H v).filter
      (fun x => a4e_route_bt X par v x.1 ∧ x.2 ≠ 0), ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
      ((d : ℝ) + 1) * (((d : ℝ)⁻¹) ^ 2 *
        ∑ y ∈ a4e_route_lol H p, ((d : ℝ)⁻¹) ^ (y.1.length + y.2)) := by
    calc _ ≤ ∑ _v ∈ S, ((d : ℝ)⁻¹) ^ 2 *
          ∑ y ∈ a4e_route_lol H p, ((d : ℝ)⁻¹) ^ (y.1.length + y.2) :=
          Finset.sum_le_sum fun v hv => a4e_route_bt1 v p (hS v hv).2.2
      _ = (S.card : ℝ) * (((d : ℝ)⁻¹) ^ 2 *
          ∑ y ∈ a4e_route_lol H p, ((d : ℝ)⁻¹) ^ (y.1.length + y.2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have h2 := a4e_route_bt0 hpar (d := d) p S hS
  nlinarith

/-- **Backtrack absorption**: `Σ_v ω_v e(v) ≤ 4 Σ_v ω_v e_nb(v)` over any parent-closed set of
rooted vertices. -/
theorem a4e_route_absorb {par : V → Option V} (hpar : IsBFSForest H X par) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ x, H.degree x ≤ d + 1) (Rt : Finset V) (hRt : ∀ v ∈ Rt, Rooted H X v)
    (hcl : ∀ v ∈ Rt, v ∉ X → a4e_route_up par v ∈ Rt) :
    ∑ v ∈ Rt, a4e_route_om d (depth H X v) *
        ∑ x ∈ a4e_route_lol H v, ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
      4 * ∑ v ∈ Rt, a4e_route_om d (depth H X v) *
        ∑ x ∈ (a4e_route_lol H v).filter (fun x => ¬ a4e_route_bt X par v x.1),
          ((d : ℝ)⁻¹) ^ (x.1.length + x.2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  set e : V → ℝ := fun v => ∑ x ∈ a4e_route_lol H v, ((d : ℝ)⁻¹) ^ (x.1.length + x.2) with he
  set enb : V → ℝ := fun v => ∑ x ∈ (a4e_route_lol H v).filter
    (fun x => ¬ a4e_route_bt X par v x.1), ((d : ℝ)⁻¹) ^ (x.1.length + x.2) with henb
  set ebt : V → ℝ := fun v => ∑ x ∈ (a4e_route_lol H v).filter
    (fun x => a4e_route_bt X par v x.1), ((d : ℝ)⁻¹) ^ (x.1.length + x.2) with hebt
  have hsplit : ∀ v, e v = ebt v + enb v := fun v =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have he0 : ∀ v, 0 ≤ e v := fun v => Finset.sum_nonneg fun x _ => by positivity
  have hT : ∑ v ∈ Rt, a4e_route_om d (depth H X v) * e v =
      ∑ v ∈ Rt, a4e_route_om d (depth H X v) * ebt v +
        ∑ v ∈ Rt, a4e_route_om d (depth H X v) * enb v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hsplit, mul_add]
  -- the backtracking part
  have hX0 : ∀ v ∈ Rt, v ∈ X → ebt v = 0 := fun v _ hv =>
    Finset.sum_eq_zero fun x hx => absurd hv (Finset.mem_filter.1 hx).2.1
  have hB1 : ∑ v ∈ Rt, a4e_route_om d (depth H X v) * ebt v =
      ∑ v ∈ Rt.filter (fun v => v ∉ X), a4e_route_om d (depth H X v) * ebt v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    by_cases h : v ∈ X
    · simp [h, hX0 v hv h]
    · simp [h]
  have hB2 : ∑ v ∈ Rt.filter (fun v => v ∉ X), a4e_route_om d (depth H X v) * ebt v =
      ∑ p ∈ Rt, ∑ v ∈ (Rt.filter (fun v => v ∉ X)).filter (fun v => a4e_route_up par v = p),
        a4e_route_om d (depth H X v) * ebt v :=
    (Finset.sum_fiberwise_of_maps_to (g := a4e_route_up par)
      (fun v hv => hcl v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2) _).symm
  have hκ : (3 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ 2 * (((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2 + 1) ≤ 3 / 4 := by
    have e1 : ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2 = (d : ℝ)⁻¹ + ((d : ℝ)⁻¹) ^ 2 := by
      field_simp
    rw [e1]
    have hx2 : ((d : ℝ)⁻¹) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg ((d : ℝ)⁻¹)]
  have hB3 : ∀ p ∈ Rt, ∑ v ∈ (Rt.filter (fun v => v ∉ X)).filter
      (fun v => a4e_route_up par v = p), a4e_route_om d (depth H X v) * ebt v ≤
      3 / 4 * (a4e_route_om d (depth H X p) * e p) := by
    intro p hp
    set S := (Rt.filter (fun v => v ∉ X)).filter (fun v => a4e_route_up par v = p) with hSdef
    have hS : ∀ v ∈ S, Rooted H X v ∧ v ∉ X ∧ a4e_route_up par v = p := by
      intro v hv
      rw [hSdef, Finset.mem_filter, Finset.mem_filter] at hv
      exact ⟨hRt v hv.1.1, hv.1.2, hv.2⟩
    have hom : ∀ v ∈ S, a4e_route_om d (depth H X v) =
        (3 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ 2 * a4e_route_om d (depth H X p) := by
      intro v hv
      obtain ⟨hvR, hvX, hup⟩ := hS v hv
      have h0 : 0 < depth H X v := by
        rcases Nat.eq_zero_or_pos (depth H X v) with h | h
        · exact absurd (a4e_route_mem_of_depth H X hvR h) hvX
        · exact h
      have := (a4e_route_step hpar hvR h0).2.2.1
      rw [hup] at this
      rw [← this, a4e_route_om_succ]
    rw [Finset.sum_congr rfl fun v hv => by rw [hom v hv], ← Finset.mul_sum]
    have hA := a4e_route_btA hpar hdeg p S hS
    have hom0 := a4e_route_om_nonneg d (depth H X p)
    have he0p := he0 p
    calc (3 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ 2 * a4e_route_om d (depth H X p) * ∑ v ∈ S, ebt v
        ≤ (3 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ 2 * a4e_route_om d (depth H X p) *
          ((((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2 + 1) * e p) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = ((3 / 2 : ℝ) * ((d : ℝ)⁻¹) ^ 2 * (((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2 + 1)) *
          (a4e_route_om d (depth H X p) * e p) := by ring
      _ ≤ 3 / 4 * (a4e_route_om d (depth H X p) * e p) :=
          mul_le_mul_of_nonneg_right hκ (mul_nonneg hom0 he0p)
  have hB : ∑ v ∈ Rt, a4e_route_om d (depth H X v) * ebt v ≤
      3 / 4 * ∑ v ∈ Rt, a4e_route_om d (depth H X v) * e v := by
    rw [hB1, hB2, Finset.mul_sum]
    exact Finset.sum_le_sum hB3
  show ∑ v ∈ Rt, a4e_route_om d (depth H X v) * e v ≤
    4 * ∑ v ∈ Rt, a4e_route_om d (depth H X v) * enb v
  linarith

end bt

/-! ## Routes: list bookkeeping -/

section rlists

variable {V : Type*} [DecidableEq V]

/-- Entries of `(L'.take k).reverse ++ B`. -/
lemma a4e_route_get_lt {L' B : List V} {k q : ℕ} (hk : k ≤ L'.length) (hq : q < k) :
    ((L'.take k).reverse ++ B)[q]? = L'[k - 1 - q]? := by
  have hlen : (L'.take k).reverse.length = k := by
    rw [List.length_reverse, List.length_take]; omega
  rw [List.getElem?_append_left (by omega), List.getElem?_reverse (by rw [List.length_take]; omega),
    List.length_take, List.getElem?_take, if_pos (by omega)]
  congr 1; omega

lemma a4e_route_get_ge {L' B : List V} {k q : ℕ} (hk : k ≤ L'.length) (hq : k ≤ q) :
    ((L'.take k).reverse ++ B)[q]? = B[q - k]? := by
  have hlen : (L'.take k).reverse.length = k := by
    rw [List.length_reverse, List.length_take]; omega
  rw [List.getElem?_append_right (by omega), hlen]

/-- For `q ≤ k`, the entry `q` of the route is the entry `k − q` of the lollipop `v :: L'`. -/
lemma a4e_route_get_le {L' B : List V} {v : V} {k q : ℕ} (hk : k ≤ L'.length) (hq : q ≤ k)
    (hB : B.head? = some v) :
    ((L'.take k).reverse ++ B)[q]? = (v :: L')[k - q]? := by
  rcases Nat.lt_or_ge q k with hlt | hge
  · rw [a4e_route_get_lt hk hlt, show k - q = (k - 1 - q) + 1 by omega, List.getElem?_cons_succ]
  · obtain rfl : q = k := le_antisymm hq hge
    rw [a4e_route_get_ge hk le_rfl, Nat.sub_self, List.getElem?_cons_zero, ← List.head?_eq_getElem?,
      hB]

lemma a4e_route_mem_X1 {L' : List V} {k : ℕ} {y : V} (h : y ∈ (L'.take k).reverse) :
    ∃ q, q < k ∧ ∃ hq : q < L'.length, L'[q] = y := by
  rw [List.mem_reverse, List.mem_iff_getElem] at h
  obtain ⟨q, hq, rfl⟩ := h
  rw [List.length_take] at hq
  exact ⟨q, by omega, by omega, by rw [List.getElem_take]⟩

lemma a4e_route_idxOf_of_get {l : List V} (hl : l.Nodup) {p : ℕ} {z : V} (h : l[p]? = some z) :
    l.idxOf z = p := by
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hl.idxOf_getElem p hp

lemma a4e_route_getD_eq {L : List V} {q : ℕ} {v y : V} (h : L[q]? = some y) : L.getD q v = y := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

lemma a4e_route_get_of_getD {L : List V} {q : ℕ} (hq : q < L.length) (v : V) :
    L[q]? = some (L.getD q v) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl

end rlists

/-! ## Live lists of `G[S]` -/

section live

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

lemma a4e_route_chain_mem_S : ∀ σ : List V, σ.IsChain P.GS.Adj → σ.getLast? = some P.root →
    ∀ x ∈ σ, x ∈ P.S
  | [], _, _, x, hx => absurd hx (List.not_mem_nil)
  | [a], _, h, x, hx => by
    simp at h hx; subst hx; subst h; exact P.root_mem
  | a :: b :: rest, hc, h, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hc.1.2.1
    · exact a4e_route_chain_mem_S (b :: rest) hc.2 (by rw [List.getLast?_cons_cons] at h; exact h) x hx

/-- Live lists of `G[S]` have length at most `|S|`. -/
lemma a4e_route_live_len {σ : List V} (h : IsLive P.GS P.root σ) : σ.length ≤ P.S.card := by
  have hsub : σ.toFinset ⊆ P.S := fun x hx =>
    a4e_route_chain_mem_S P σ h.2.2 h.1 x (List.mem_toFinset.1 hx)
  rw [← List.toFinset_card_of_nodup h.2.1]
  exact Finset.card_le_card hsub

end live

/-! ## Routes of lollipops (deterministic) -/

section route

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (lp : List V)
  (par : V → Option V) (asg : V → V)

/-- The arm `[v, par v, …, root]` in the exterior forest. -/
def a4e_route_A (v : V) : List V :=
  a4e_route_arm (a4e_route_up par) (depth (exH P lp) (exX P lp) v) v

/-- The assigned pivot of the root of `v`. -/
def a4e_route_piv (v : V) : V := asg (treeRoot (exH P lp) (exX P lp) par v)

/-- `j(v)`: the chronological index of the pivot. -/
def a4e_route_j (v : V) : ℕ := pivIdx lp (a4e_route_piv P lp par asg v)

/-- The prefix `P_j = [v_j, …, v_0]`. -/
def a4e_route_Pj (v : V) : List V := lp.drop (lp.idxOf (a4e_route_piv P lp par asg v))

/-- `k'`: the first index of `L'` in the arm of `v`, or `|L'|`. -/
def a4e_route_k (v : V) (L' : List V) : ℕ :=
  Nat.find (p := fun q => q = L'.length ∨ (q < L'.length ∧ L'.getD q v ∈ a4e_route_A P lp par v))
    ⟨L'.length, Or.inl rfl⟩

/-- **The route of a lollipop** `(L, a)` of `v`: `σ = (L'.take k').reverse ++ (arm v ++ P_j)`,
`L' = L.tail`, with repeat `z = L'_{k'}` (first arm revisit) or `z = L_a` (closing step). -/
def a4e_route_route (v : V) (x : (_ : List V) × ℕ) : List V × V :=
  ((x.1.tail.take (a4e_route_k P lp par v x.1.tail)).reverse ++
      (a4e_route_A P lp par v ++ a4e_route_Pj P lp par asg v),
    if a4e_route_k P lp par v x.1.tail < x.1.tail.length then
      x.1.tail.getD (a4e_route_k P lp par v x.1.tail) v
    else x.1.getD x.2 v)

variable {P lp par asg}

lemma a4e_route_k_facts (v : V) (L' : List V) :
    a4e_route_k P lp par v L' ≤ L'.length ∧
    (a4e_route_k P lp par v L' < L'.length →
      L'.getD (a4e_route_k P lp par v L') v ∈ a4e_route_A P lp par v) ∧
    (∀ q < a4e_route_k P lp par v L', L'.getD q v ∉ a4e_route_A P lp par v) := by
  have hex : ∃ q, q = L'.length ∨ (q < L'.length ∧ L'.getD q v ∈ a4e_route_A P lp par v) :=
    ⟨L'.length, Or.inl rfl⟩
  have hspec := Nat.find_spec hex
  refine ⟨Nat.find_min' hex (Or.inl rfl), fun h => ?_, fun q hq hm => ?_⟩
  · rcases hspec with h' | h'
    · exact absurd h' (by unfold a4e_route_k at h; omega)
    · exact h'.2
  · have hle : Nat.find hex ≤ L'.length := Nat.find_min' hex (Or.inl rfl)
    exact Nat.find_min hex hq (Or.inr ⟨by unfold a4e_route_k at hq; omega, hm⟩)

/-- Every vertex of a simple path from a rooted vertex is rooted. -/
lemma a4e_route_chain_rooted {H : SimpleGraph V} {X : Finset V} :
    ∀ L : List V, L.IsChain H.Adj → ∀ a ∈ L.head?, Rooted H X a → ∀ y ∈ L, Rooted H X y
  | [], _, _, _, _, y, hy => absurd hy List.not_mem_nil
  | [b], _, a, ha, hr, y, hy => by
    simp at ha hy; subst ha; subst hy; exact hr
  | b :: c :: rest, hc, a, ha, hr, y, hy => by
    simp at ha; subst ha
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hr
    · have hcr : Rooted H X c := by
        obtain ⟨i, hi, hreach⟩ := hr
        exact ⟨i, hi, hc.1.symm.reachable.trans hreach⟩
      exact a4e_route_chain_rooted (c :: rest) hc.2 c rfl hcr y hy

/-- **The route of a non-backtracking lollipop is a failing extension** (W-J P-J1 with the
first-repeat truncation). With `k = k'`, `r = r(v)`, `j = j(v)`: `σ` is a live list of `G[S]`
extending `P_j`; `z ∈ σ` is adjacent to the head of `σ` and is not its predecessor;
`|σ| = j + k + r + 2`; truncated (`k < |L'|`): `j + 1 ≤ pivIdx σ z ≤ j + r` and
`z = L_{k+1}`; closing (`k = |L'|`): `pivIdx σ z = j + 1 + r + a`; `σ[k] = v` and
`L.take (k+1) = v :: (σ.take k).reverse`. -/
theorem a4e_route_spec (hl : IsLive P.GS P.root lp)
    (hpar : IsBFSForest (exH P lp) (exX P lp) par)
    (hasg : IsAssignment P.GS lp.toFinset (exX P lp) asg) {v : V}
    (hv : Rooted (exH P lp) (exX P lp) v) {x : (_ : List V) × ℕ}
    (hx : x ∈ a4e_route_lol (exH P lp) v) (hnb : ¬ a4e_route_bt (exX P lp) par v x.1) :
    let σ := (a4e_route_route P lp par asg v x).1
    let z := (a4e_route_route P lp par asg v x).2
    let k := a4e_route_k P lp par v x.1.tail
    let r := depth (exH P lp) (exX P lp) v
    let j := a4e_route_j P lp par asg v
    σ ∈ liveSet P.GS P.root ∧ a4e_route_Pj P lp par asg v <:+ σ ∧ z ∈ σ ∧
      (∀ y, σ.head? = some y → P.GS.Adj y z) ∧ σ.tail.head? ≠ some z ∧
      σ.length = j + k + r + 2 ∧ k ≤ x.1.tail.length ∧
      (k < x.1.tail.length → j + 1 ≤ pivIdx σ z ∧ pivIdx σ z ≤ j + r ∧
        x.1.getD (k + 1) v = z) ∧
      (¬ k < x.1.tail.length → pivIdx σ z = j + 1 + r + x.2) ∧
      σ[k]? = some v ∧ x.1.take (k + 1) = v :: (σ.take k).reverse := by
  intro σ z k r j
  obtain ⟨L, a⟩ := x
  rw [a4e_route_mem_lol] at hx
  obtain ⟨hL, hlen, hclose⟩ := hx
  simp only at hL hlen hclose hnb σ z k j ⊢
  have hc := a4e_route_pfrom_cons hL
  obtain ⟨-, hLnd, hLch⟩ := mem_pfrom.1 hL
  set L' := L.tail with hL'def
  rw [hc] at hLnd hLch
  have hlenL : L.length = L'.length + 1 := by rw [hc]; simp
  have hvL' : v ∉ L' := (List.nodup_cons.1 hLnd).1
  have hL'nd : L'.Nodup := (List.nodup_cons.1 hLnd).2
  have hL'ch : L'.IsChain (exH P lp).Adj := hLch.tail
  -- rooted vertices of the lollipop are off the path
  have hLrt : ∀ y ∈ v :: L', Rooted (exH P lp) (exX P lp) y :=
    a4e_route_chain_rooted (v :: L') hLch v rfl hv
  have hLoff : ∀ y ∈ v :: L', y ∉ lp.toFinset := fun y hy =>
    a4e_route_rooted_not_mem P lp (hLrt y hy)
  -- the arm
  set A := a4e_route_A P lp par v with hAdef
  obtain ⟨hA_mem, hA_nd, hA_ch, hA_idx⟩ : (∀ u ∈ A, Rooted (exH P lp) (exX P lp) u ∧
      depth (exH P lp) (exX P lp) u ≤ r) ∧ A.Nodup ∧ A.IsChain (exH P lp).Adj ∧
      (∀ u ∈ A, A.idxOf u + depth (exH P lp) (exX P lp) u = r) :=
    a4e_route_arm_facts hpar r v hv rfl
  have hA_len : A.length = r + 1 := a4e_route_arm_length _ _ _
  have hA_head : A.head? = some v := a4e_route_arm_head _ _ _
  have hA_last : A.getLast? = some (treeRoot (exH P lp) (exX P lp) par v) :=
    a4e_route_arm_getLast _ _ _
  have hA_out : ∀ u ∈ A, u ∉ lp.toFinset := fun u hu =>
    a4e_route_rooted_not_mem P lp (hA_mem u hu).1
  have hroot := a4e_route_root_mem hpar hv
  -- the prefix `P_j`
  set pv := a4e_route_piv P lp par asg v with hpvdef
  have hpvl : pv ∈ lp := List.mem_toFinset.1 (hasg _ hroot).1
  have hidx := List.idxOf_lt_length_of_mem hpvl
  set Pj := a4e_route_Pj P lp par asg v with hPjdef
  have hPj_cons : Pj = pv :: lp.drop (lp.idxOf pv + 1) := by
    rw [hPjdef, a4e_route_Pj, List.drop_eq_getElem_cons hidx, List.getElem_idxOf hidx]
  have hPj_vs : ∀ u ∈ Pj, u ∈ lp.toFinset := fun u hu =>
    List.mem_toFinset.2 (List.mem_of_mem_drop hu)
  have hPj_nd : Pj.Nodup := hl.2.1.sublist (List.drop_sublist _ _)
  have hPj_ch : Pj.IsChain P.GS.Adj := hl.2.2.suffix (List.drop_suffix _ _)
  have hPj_eq : Pj = lp.drop (lp.idxOf pv) := rfl
  have hPj_last : Pj.getLast? = some P.root := by
    rw [hPj_eq, List.getLast?_drop, if_neg (by omega)]; exact hl.1
  have hPj_len : Pj.length = lp.length - lp.idxOf pv := List.length_drop
  -- the base
  set B := A ++ Pj with hBdef
  have hB_nd : B.Nodup :=
    List.nodup_append.2 ⟨hA_nd, hPj_nd, fun a ha b hb hab => hA_out a ha (hab ▸ hPj_vs b hb)⟩
  have hB_ch : B.IsChain P.GS.Adj := by
    refine List.isChain_append.2 ⟨hA_ch.imp fun a b h => a4e_route_ext_adj P lp h, hPj_ch,
      fun a ha b hb => ?_⟩
    rw [hA_last] at ha
    rw [hPj_cons] at hb
    obtain rfl := Option.some.inj (Option.mem_def.1 ha)
    obtain rfl := Option.some.inj (Option.mem_def.1 hb)
    exact (hasg _ hroot).2.symm
  have hB_head : B.head? = some v := by rw [hBdef, List.head?_append, hA_head]; rfl
  have hB_len : B.length = r + 1 + (lp.length - lp.idxOf pv) := by
    rw [hBdef, List.length_append, hA_len, hPj_len]
  -- `k`
  obtain ⟨hk_le, hk_mem, hk_min⟩ : k ≤ L'.length ∧ (k < L'.length → L'.getD k v ∈ A) ∧
      (∀ q < k, L'.getD q v ∉ A) := a4e_route_k_facts (P := P) (lp := lp) (par := par) v L'
  -- the new part
  set X1 := (L'.take k).reverse with hX1def
  have hX1_len : X1.length = k := by rw [hX1def, List.length_reverse, List.length_take]; omega
  have hX1_out : ∀ y ∈ X1, y ∉ B := by
    intro y hy hyB
    obtain ⟨q, hqk, hq, rfl⟩ := a4e_route_mem_X1 hy
    rcases List.mem_append.1 hyB with hA | hP
    · exact hk_min q hqk (by rw [a4e_route_getD_eq (List.getElem?_eq_getElem hq)]; exact hA)
    · exact hLoff _ (List.mem_cons_of_mem _ (List.getElem_mem hq)) (hPj_vs _ hP)
  have hX1_nd : X1.Nodup := List.nodup_reverse.2 (hL'nd.sublist (List.take_sublist _ _))
  have hX1_ch : X1.IsChain P.GS.Adj := by
    rw [hX1def, List.isChain_reverse]
    exact (hL'ch.take k).imp fun a b h => (a4e_route_ext_adj P lp h).symm
  have hσ : σ = X1 ++ B := rfl
  have hσ_nd : σ.Nodup :=
    List.nodup_append.2 ⟨hX1_nd, hB_nd, fun a ha b hb hab => hX1_out a ha (hab ▸ hb)⟩
  have hσ_len : σ.length = k + (r + 1 + (lp.length - lp.idxOf pv)) := by
    rw [hσ, List.length_append, hX1_len, hB_len]
  have hj : j = lp.length - 1 - lp.idxOf pv := rfl
  have hσ_get : ∀ q, q ≤ k → σ[q]? = (v :: L')[k - q]? := fun q hq =>
    a4e_route_get_le hk_le hq hB_head
  have hlive : IsLive P.GS P.root σ := by
    refine ⟨?_, hσ_nd, List.isChain_append.2 ⟨hX1_ch, hB_ch, fun a ha b hb => ?_⟩⟩
    · rw [hσ, List.getLast?_append, hBdef, List.getLast?_append, hPj_last]; rfl
    · rw [hB_head] at hb
      obtain rfl := Option.some.inj (Option.mem_def.1 hb)
      change a ∈ X1.getLast? at ha
      rw [hX1def, List.getLast?_reverse, List.head?_take] at ha
      split_ifs at ha with hk0
      · exact absurd ha (by simp)
      · have hv1 := (List.isChain_cons.1 hLch).1 a ha
        exact (a4e_route_ext_adj P lp hv1).symm
  -- the head and the predecessor of the head
  have hhead : σ.head? = (v :: L')[k]? := by
    rw [List.head?_eq_getElem?, hσ_get 0 (Nat.zero_le _), Nat.sub_zero]
  have hk_len : (v :: L').length = L'.length + 1 := by simp
  have hadjL : ∀ q (hq : q + 1 < (v :: L').length),
      P.GS.Adj ((v :: L')[q]) ((v :: L')[q + 1]) := fun q hq =>
    a4e_route_ext_adj P lp (hLch.getElem q hq)
  have hpos : ∀ q, q ≤ k → q + 1 = k + 1 - (k - q) := fun q hq => by omega
  -- facts about `z`
  have hz_def : z = if k < L'.length then L'.getD k v else L.getD a v := rfl
  -- the suffix
  have hsuf : Pj <:+ σ := by
    rw [hσ, hBdef, ← List.append_assoc]; exact List.suffix_append _ _
  -- the depth of `k`, length
  have hσ_len' : σ.length = j + k + r + 2 := by rw [hσ_len, hj]; omega
  have hk_v : σ[k]? = some v := by rw [hσ_get k le_rfl, Nat.sub_self]; rfl
  have htake : L.take (k + 1) = v :: (σ.take k).reverse := by
    rw [hσ, List.take_left' hX1_len, hX1def, List.reverse_reverse, hc, List.take_succ_cons]
  -- pivIdx from a position
  have hpiv : ∀ p, σ[p]? = some z → pivIdx σ z = σ.length - 1 - p := fun p hp => by
    unfold pivIdx; rw [a4e_route_idxOf_of_get hσ_nd hp]
  by_cases hkt : k < L'.length
  · -- truncated: `z = L'_k ∈ A`
    have hz : z = L'.getD k v := by rw [hz_def, if_pos hkt]
    have hzA : z ∈ A := hz ▸ hk_mem hkt
    have hzget : (v :: L')[k + 1]? = some z := by
      rw [List.getElem?_cons_succ, hz]; exact a4e_route_get_of_getD hkt v
    have hzv : z ≠ v := by
      intro h
      have h1 : (v :: L')[k + 1]? = (v :: L')[0]? := by rw [hzget, h]; rfl
      have := (List.getElem?_inj (by simp; omega) hLnd).1 h1
      omega
    have hzidx : A.idxOf z ≠ 0 := by
      intro h0
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hzA)
      have hA0 : A[0]? = some v := by rw [← List.head?_eq_getElem?]; exact hA_head
      have h1 : A[A.idxOf z]? = some z := by
        rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hzA), this]
      rw [h0, hA0] at h1
      exact hzv (Option.some.inj h1).symm
    have hzpos : σ[k + A.idxOf z]? = some z := by
      rw [hσ, a4e_route_get_ge hk_le (by omega), show k + A.idxOf z - k = A.idxOf z by omega,
        hBdef, List.getElem?_append_left (List.idxOf_lt_length_of_mem hzA),
        List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hzA),
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hzA)]
    have hdz := hA_idx z hzA
    refine ⟨(mem_liveSet P.GS).2 hlive, hsuf, List.mem_append_right _ (List.mem_append_left _ hzA),
      fun y hy => ?_, ?_, hσ_len', hk_le, fun _ => ⟨?_, ?_, ?_⟩, fun h => absurd hkt h, hk_v, htake⟩
    · rw [hhead] at hy
      obtain ⟨hk1, hyk⟩ := List.getElem?_eq_some_iff.1 hy
      obtain ⟨hk2, hzk⟩ := List.getElem?_eq_some_iff.1 hzget
      rw [← hyk, ← hzk]
      exact hadjL k hk2
    · rw [List.head?_tail]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · -- `k = 0`: the predecessor is the parent (`r ≥ 1`) and `z = L_1 ≠ par v`
        rw [hσ, a4e_route_get_ge hk_le (by omega), hk0, Nat.sub_zero]
        have hr : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h | h
          · exfalso
            have hA1 : A = [v] := by
              rw [hAdef, a4e_route_A]
              show a4e_route_arm (a4e_route_up par) r v = [v]
              rw [h]; rfl
            rw [hA1, List.mem_singleton] at hzA
            exact hzv hzA
          · exact h
        obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hA2 : A = v :: a4e_route_arm (a4e_route_up par) r' (a4e_route_up par v) := by
          rw [hAdef, a4e_route_A]
          show a4e_route_arm (a4e_route_up par) r v = _
          rw [hr']; rfl
        rw [hBdef, hA2, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left
          (by rw [a4e_route_arm_length]; omega), ← List.head?_eq_getElem?, a4e_route_arm_head]
        intro h
        have hzup : z = a4e_route_up par v := (Option.some.inj h).symm
        apply hnb
        refine ⟨fun hX => ?_, ?_⟩
        · have := a4e_route_depth_mem (exH P lp) (exX P lp) hX
          omega
        · rw [hc, show (1 : ℕ) = 0 + 1 from rfl, List.getD_cons_succ, ← hk0, ← hz, hzup]
      · rw [hσ_get 1 (by omega)]
        intro h
        have h1 : (v :: L')[k - 1]? = (v :: L')[k + 1]? := by rw [h, hzget]
        have := (List.getElem?_inj (by simp; omega) hLnd).1 h1
        omega
    · rw [hpiv _ hzpos, hσ_len']; omega
    · rw [hpiv _ hzpos, hσ_len']; omega
    · rw [hc, List.getD_cons_succ, ← hz]
  · -- closing step: `k = |L'|`, `z = L_a`
    have hkL : k = L'.length := by omega
    have hz : z = L.getD a v := by rw [hz_def, if_neg hkt]
    have ha_lt : a + 2 < L'.length + 1 := by rw [← hlenL]; exact hlen
    have hzget : (v :: L')[a]? = some z := by
      rw [hz, ← hc]; exact a4e_route_get_of_getD (by omega) v
    have hzpos : σ[k - a]? = some z := by
      rw [hσ_get (k - a) (by omega), show k - (k - a) = a by omega, hzget]
    refine ⟨(mem_liveSet P.GS).2 hlive, hsuf, List.mem_of_getElem? hzpos, fun y hy => ?_, ?_,
      hσ_len', hk_le, fun h => absurd h hkt, fun _ => ?_, hk_v, htake⟩
    · rw [hhead] at hy
      have hlast : L.getLast?.getD v = y := by
        rw [List.getLast?_eq_getElem?, hlenL, Nat.add_sub_cancel, ← hkL, hc]
        exact a4e_route_getD_eq hy
      rw [← hlast, hz]
      exact a4e_route_ext_adj P lp hclose
    · rw [List.head?_tail, hσ_get 1 (by omega)]
      intro h
      have h1 : (v :: L')[k - 1]? = (v :: L')[a]? := by rw [h, hzget]
      have := (List.getElem?_inj (by simp; omega) hLnd).1 h1
      omega
    · rw [hpiv _ hzpos, hσ_len']; omega

end route

/-! ## Fibres of the route map -/

/-- The fibre weight `g_I(r)`: `d λ^r d^{−r}` if `I ≤ r` (truncated), `d² λ^r d^{−I}` if `r < I`
(closing step), `λ = 3/2`. -/
def a4e_route_g (d I r : ℕ) : ℝ :=
  if I ≤ r then (d : ℝ) * (3 / 2 : ℝ) ^ r * ((d : ℝ)⁻¹) ^ r
  else (d : ℝ) ^ 2 * (3 / 2 : ℝ) ^ r * ((d : ℝ)⁻¹) ^ I

lemma a4e_route_g_nonneg (d I r : ℕ) : 0 ≤ a4e_route_g d I r := by
  unfold a4e_route_g; split_ifs <;> positivity

/-- `Σ_{r < M} g_I(r) ≤ (2d² + 4d) (3/4)^I`. -/
lemma a4e_route_gsum {d : ℕ} (hd : 2 ≤ d) (I M : ℕ) :
    ∑ r ∈ range M, a4e_route_g d I r ≤ (2 * (d : ℝ) ^ 2 + 4 * d) * (3 / 4 : ℝ) ^ I := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : (3 / 2 : ℝ) * (d : ℝ)⁻¹ ≤ 3 / 4 := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
    linarith
  have hq0 : 0 ≤ (3 / 2 : ℝ) * (d : ℝ)⁻¹ := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not (range M) (fun r => I ≤ r)]
  have h1 : ∑ r ∈ (range M).filter (fun r => I ≤ r), a4e_route_g d I r ≤ 4 * d * (3 / 4 : ℝ) ^ I := by
    calc ∑ r ∈ (range M).filter (fun r => I ≤ r), a4e_route_g d I r
        ≤ ∑ r ∈ Ico I M, (d : ℝ) * (3 / 4 : ℝ) ^ r := by
          refine (Finset.sum_le_sum fun r hr => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => by positivity)
          · rw [Finset.mem_filter] at hr
            unfold a4e_route_g
            rw [if_pos hr.2, mul_assoc, ← mul_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq r) hd0.le
          · rw [Finset.mem_filter, Finset.mem_range] at hr
            exact Finset.mem_Ico.2 ⟨hr.2, hr.1⟩
      _ = (d : ℝ) * ∑ r ∈ Ico I M, (3 / 4 : ℝ) ^ r := by rw [Finset.mul_sum]
      _ ≤ (d : ℝ) * ((3 / 4 : ℝ) ^ I / (1 - 3 / 4)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) hd0.le
      _ = 4 * d * (3 / 4 : ℝ) ^ I := by ring
  have h2 : ∑ r ∈ (range M).filter (fun r => ¬ I ≤ r), a4e_route_g d I r ≤
      2 * (d : ℝ) ^ 2 * (3 / 4 : ℝ) ^ I := by
    calc ∑ r ∈ (range M).filter (fun r => ¬ I ≤ r), a4e_route_g d I r
        ≤ ∑ r ∈ range I, (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ I * (3 / 2 : ℝ) ^ r := by
          refine (Finset.sum_le_sum fun r hr => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => by positivity)
          · rw [Finset.mem_filter] at hr
            unfold a4e_route_g
            rw [if_neg hr.2]; apply le_of_eq; ring
          · rw [Finset.mem_filter, Finset.mem_range] at hr
            exact Finset.mem_range.2 (by omega)
      _ = (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ I * (((3 / 2 : ℝ) ^ I - 1) / (3 / 2 - 1)) := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
      _ ≤ (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ I * (2 * (3 / 2 : ℝ) ^ I) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ I := by positivity
          rw [div_le_iff₀ (by norm_num)]; nlinarith
      _ = 2 * (d : ℝ) ^ 2 * ((3 / 2 : ℝ) * (d : ℝ)⁻¹) ^ I := by rw [mul_pow]; ring
      _ ≤ 2 * (d : ℝ) ^ 2 * (3 / 4 : ℝ) ^ I :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq I) (by positivity)
  nlinarith

section fibre

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {P : DirectedProblem V d} {lp : List V}
  {par : V → Option V} {asg : V → V}

/-- `a4e_route_spec` at a given value of the route. -/
lemma a4e_route_specR (hl : IsLive P.GS P.root lp)
    (hpar : IsBFSForest (exH P lp) (exX P lp) par)
    (hasg : IsAssignment P.GS lp.toFinset (exX P lp) asg) {v : V}
    (hv : Rooted (exH P lp) (exX P lp) v) {x : (_ : List V) × ℕ}
    (hx : x ∈ a4e_route_lol (exH P lp) v) (hnb : ¬ a4e_route_bt (exX P lp) par v x.1)
    (σz : List V × V) (hσz : a4e_route_route P lp par asg v x = σz) :
    σz.1 ∈ liveSet P.GS P.root ∧ a4e_route_Pj P lp par asg v <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
      (∀ y, σz.1.head? = some y → P.GS.Adj y σz.2) ∧ σz.1.tail.head? ≠ some σz.2 ∧
      σz.1.length = a4e_route_j P lp par asg v + a4e_route_k P lp par v x.1.tail +
        depth (exH P lp) (exX P lp) v + 2 ∧
      a4e_route_k P lp par v x.1.tail ≤ x.1.tail.length ∧
      (a4e_route_k P lp par v x.1.tail < x.1.tail.length →
        a4e_route_j P lp par asg v + 1 ≤ pivIdx σz.1 σz.2 ∧
        pivIdx σz.1 σz.2 ≤ a4e_route_j P lp par asg v + depth (exH P lp) (exX P lp) v ∧
        x.1.getD (a4e_route_k P lp par v x.1.tail + 1) v = σz.2) ∧
      (¬ a4e_route_k P lp par v x.1.tail < x.1.tail.length →
        pivIdx σz.1 σz.2 = a4e_route_j P lp par asg v + 1 + depth (exH P lp) (exX P lp) v + x.2) ∧
      σz.1[a4e_route_k P lp par v x.1.tail]? = some v ∧
      x.1.take (a4e_route_k P lp par v x.1.tail + 1) =
        v :: (σz.1.take (a4e_route_k P lp par v x.1.tail)).reverse := by
  subst hσz
  exact a4e_route_spec hl hpar hasg hv hx hnb

/-- A prefix of a simple path from `v` (of positive length) is a simple path from `v`. -/
lemma a4e_route_take_pfrom {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} {L : List V}
    (hL : L ∈ pfrom H v) (n : ℕ) (hn : 0 < n) : L.take n ∈ pfrom H v := by
  obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hL
  refine mem_pfrom.2 ⟨?_, h2.sublist (List.take_sublist _ _), h3.take n⟩
  rw [List.head?_take, if_neg (by omega)]; exact h1

/-- **The fibre bound.** The non-backtracking lollipops of a rooted `v` routed to `(σ, z)` weigh
at most `d^{−(|σ|−j)} g_I(r)`, `I = pivIdx σ z − j`, and only if `v` is the entry of `σ` at
position `|σ| − (j + r + 2)`. -/
theorem a4e_route_fibre (hd : 1 ≤ d) (hl : IsLive P.GS P.root lp)
    (hpar : IsBFSForest (exH P lp) (exX P lp) par)
    (hasg : IsAssignment P.GS lp.toFinset (exX P lp) asg) {v : V}
    (hv : Rooted (exH P lp) (exX P lp) v) (σz : List V × V) :
    ∑ x ∈ ((a4e_route_lol (exH P lp) v).filter
        (fun x => ¬ a4e_route_bt (exX P lp) par v x.1)).filter
        (fun x => a4e_route_route P lp par asg v x = σz),
      a4e_route_om d (depth (exH P lp) (exX P lp) v) * ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
    if a4e_route_j P lp par asg v + depth (exH P lp) (exX P lp) v + 2 ≤ σz.1.length ∧
        σz.1[σz.1.length - (a4e_route_j P lp par asg v + depth (exH P lp) (exX P lp) v + 2)]? =
          some v then
      ((d : ℝ)⁻¹) ^ (σz.1.length - a4e_route_j P lp par asg v) *
        a4e_route_g d (pivIdx σz.1 σz.2 - a4e_route_j P lp par asg v)
          (depth (exH P lp) (exX P lp) v)
    else 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set S := ((a4e_route_lol (exH P lp) v).filter
    (fun x => ¬ a4e_route_bt (exX P lp) par v x.1)).filter
    (fun x => a4e_route_route P lp par asg v x = σz) with hSdef
  set j := a4e_route_j P lp par asg v with hjdef
  set r := depth (exH P lp) (exX P lp) v with hrdef
  have hmem : ∀ x ∈ S, x ∈ a4e_route_lol (exH P lp) v ∧ ¬ a4e_route_bt (exX P lp) par v x.1 ∧
      a4e_route_route P lp par asg v x = σz := fun x hx => by
    rw [hSdef, Finset.mem_filter, Finset.mem_filter] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  rcases S.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
  · rw [hE, Finset.sum_empty]
    split_ifs
    · exact mul_nonneg (by positivity) (a4e_route_g_nonneg _ _ _)
    · exact le_rfl
  obtain ⟨hx₀l, hx₀b, hx₀r⟩ := hmem x₀ hx₀
  obtain ⟨-, -, -, -, -, hlen₀, hk₀le, htr₀, hcl₀, hkv₀, htake₀⟩ :=
    a4e_route_specR hl hpar hasg hv hx₀l hx₀b σz hx₀r
  set k₀ := a4e_route_k P lp par v x₀.1.tail with hk₀def
  have hcond : j + r + 2 ≤ σz.1.length ∧ σz.1[σz.1.length - (j + r + 2)]? = some v := by
    refine ⟨by omega, ?_⟩
    rw [show σz.1.length - (j + r + 2) = k₀ by omega]; exact hkv₀
  rw [if_pos hcond]
  -- all fibre elements share `k`
  have hkall : ∀ x ∈ S, a4e_route_k P lp par v x.1.tail = k₀ := fun x hx => by
    obtain ⟨hxl, hxb, hxr⟩ := hmem x hx
    have := (a4e_route_specR hl hpar hasg hv hxl hxb σz hxr).2.2.2.2.2.1
    omega
  have hom : a4e_route_om d r = ((d : ℝ)⁻¹) ^ (2 * r) * (3 / 2 : ℝ) ^ r := rfl
  by_cases ht : k₀ < x₀.1.tail.length
  · -- truncated: all fibre elements extend the prefix `p₀ = L₀.take (k₀ + 2)`
    obtain ⟨hI1, hI2, hz₀⟩ := htr₀ ht
    have hglue : ∀ x ∈ S, x.1.take (k₀ + 2) = v :: (σz.1.take k₀).reverse ++ [σz.2] := by
      intro x hx
      obtain ⟨hxl, hxb, hxr⟩ := hmem x hx
      obtain ⟨-, -, -, -, -, -, -, htr, hcl, -, htake⟩ :=
        a4e_route_specR hl hpar hasg hv hxl hxb σz hxr
      rw [hkall x hx] at htr hcl htake
      have hxt : k₀ < x.1.tail.length := by
        by_contra hn
        have := hcl hn
        omega
      obtain ⟨-, -, hz⟩ := htr hxt
      have hlt : k₀ + 1 < x.1.length := by rw [List.length_tail] at hxt; omega
      rw [List.take_add_one, htake, List.getElem?_eq_getElem hlt]
      simp only [Option.toList_some, List.cons_append]
      congr 2
      rw [← hz, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    set p₀ := x₀.1.take (k₀ + 2) with hp₀def
    have hp₀ : p₀ ∈ pfrom (exH P lp) v :=
      a4e_route_take_pfrom ((a4e_route_mem_lol _).1 hx₀l).1 _ (by omega)
    have hp₀len : p₀.length = k₀ + 2 := by
      rw [hp₀def, List.length_take, List.length_tail] at *; omega
    have hpre : ∀ x ∈ S, p₀ <+: x.1 := fun x hx => by
      rw [hp₀def, hglue x₀ hx₀, ← hglue x hx]; exact List.take_prefix _ _
    have hlam := a4e_route_lam (exH P lp) hd (exH_degree_le P lp) v p₀ hp₀ (by omega)
    calc ∑ x ∈ S, a4e_route_om d r * ((d : ℝ)⁻¹) ^ (x.1.length + x.2)
        ≤ ∑ x ∈ (a4e_route_lol (exH P lp) v).filter (fun x => p₀ <+: x.1),
            a4e_route_om d r * ((d : ℝ)⁻¹) ^ x.1.length := by
          refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hd))
              (Nat.le_add_right _ _)) (a4e_route_om_nonneg _ _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.2
              ⟨(hmem x hx).1, hpre x hx⟩) fun x _ _ => by
                exact mul_nonneg (a4e_route_om_nonneg _ _) (by positivity))
      _ = a4e_route_om d r * ∑ x ∈ (a4e_route_lol (exH P lp) v).filter (fun x => p₀ <+: x.1),
            ((d : ℝ)⁻¹) ^ x.1.length := by rw [Finset.mul_sum]
      _ ≤ a4e_route_om d r * ((d : ℝ)⁻¹) ^ (p₀.length - 1) :=
          mul_le_mul_of_nonneg_left hlam (a4e_route_om_nonneg _ _)
      _ = ((d : ℝ)⁻¹) ^ (σz.1.length - j) * a4e_route_g d (pivIdx σz.1 σz.2 - j) r := by
          unfold a4e_route_g
          rw [if_pos (by omega), hom, hp₀len, show σz.1.length - j = k₀ + r + 2 by omega]
          have e : ((d : ℝ)⁻¹) ^ (k₀ + r + 2) * ((d : ℝ) * (3 / 2 : ℝ) ^ r * ((d : ℝ)⁻¹) ^ r) =
              ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ)⁻¹) ^ (2 * r) * (3 / 2 : ℝ) ^ r *
                ((d : ℝ)⁻¹) ^ (k₀ + 2 - 1) := by
            rw [show k₀ + r + 2 = (k₀ + 2 - 1) + 1 + r by omega, show 2 * r = r + r by ring]
            simp only [pow_add, pow_one]; ring
          rw [e, mul_inv_cancel₀ hd0.ne', one_mul]
  · -- closing step: the fibre is the single lollipop `x₀`
    have hI := hcl₀ ht
    have hsub : S ⊆ {x₀} := by
      intro x hx
      rw [Finset.mem_singleton]
      obtain ⟨hxl, hxb, hxr⟩ := hmem x hx
      obtain ⟨-, -, -, -, -, hlenx, hkxle, htr, hcl, -, htake⟩ :=
        a4e_route_specR hl hpar hasg hv hxl hxb σz hxr
      rw [hkall x hx] at htr hcl htake hkxle hlenx
      have hxt : ¬ k₀ < x.1.tail.length := by
        intro h
        have := (htr h).2.1
        omega
      have hIx := hcl hxt
      have hL : x.1 = x₀.1 := by
        have h1 : x.1.take (k₀ + 1) = x.1 := by
          rw [List.length_tail] at hxt; exact List.take_of_length_le (by omega)
        have h2 : x₀.1.take (k₀ + 1) = x₀.1 := by
          rw [List.length_tail] at ht; exact List.take_of_length_le (by omega)
        rw [← h1, ← h2, htake, htake₀]
      have ha : x.2 = x₀.2 := by omega
      obtain ⟨L, a⟩ := x
      obtain ⟨L₀, a₀⟩ := x₀
      simp only at hL ha
      subst hL; subst ha; rfl
    have hx₀len : x₀.1.length = k₀ + 1 := by
      have h3 := ((a4e_route_mem_lol _).1 hx₀l).2.1
      have := hk₀le; rw [List.length_tail] at this ht; omega
    calc ∑ x ∈ S, a4e_route_om d r * ((d : ℝ)⁻¹) ^ (x.1.length + x.2)
        ≤ ∑ x ∈ {x₀}, a4e_route_om d r * ((d : ℝ)⁻¹) ^ (x.1.length + x.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
            mul_nonneg (a4e_route_om_nonneg _ _) (by positivity)
      _ = a4e_route_om d r * ((d : ℝ)⁻¹) ^ (x₀.1.length + x₀.2) := Finset.sum_singleton _ _
      _ = ((d : ℝ)⁻¹) ^ (σz.1.length - j) * a4e_route_g d (pivIdx σz.1 σz.2 - j) r := by
          unfold a4e_route_g
          rw [if_neg (by omega), hom, hx₀len, show σz.1.length - j = k₀ + r + 2 by omega,
            show pivIdx σz.1 σz.2 - j = 1 + r + x₀.2 by omega]
          have e : ((d : ℝ)⁻¹) ^ (k₀ + r + 2) *
              ((d : ℝ) ^ 2 * (3 / 2 : ℝ) ^ r * ((d : ℝ)⁻¹) ^ (1 + r + x₀.2)) =
              ((d : ℝ) * (d : ℝ)⁻¹) ^ 2 * (((d : ℝ)⁻¹) ^ (2 * r) * (3 / 2 : ℝ) ^ r *
                ((d : ℝ)⁻¹) ^ (k₀ + 1 + x₀.2)) := by
            rw [show 2 * r = r + r by ring]
            simp only [pow_add, mul_pow, pow_one]; ring
          rw [e, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]

end fibre

/-! ## One departure: the routed masses -/

section perj

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {P : DirectedProblem V d} {lp : List V}
  {par : V → Option V} {asg : V → V}

/-- The routes of the non-backtracking lollipops of the vertices of `Rt` with pivot index `j`. -/
def a4e_route_R (P : DirectedProblem V d) (lp : List V) (par : V → Option V) (asg : V → V)
    (Rt : Finset V) (j : ℕ) : Finset (List V × V) :=
  ((Rt.filter (fun v => a4e_route_j P lp par asg v = j)).sigma
      (fun v => (a4e_route_lol (exH P lp) v).filter
        (fun x => ¬ a4e_route_bt (exX P lp) par v x.1))).image
    (fun y => a4e_route_route P lp par asg y.1 y.2)

/-- **One departure, deterministic part**: the non-backtracking lollipops of the vertices with
pivot index `j` weigh at most `(2d² + 4d) Σ_{(σ,z)} (3/4)^{pivIdx σ z − j} d^{−(|σ|−j)}` over
their routes. -/
theorem a4e_route_perj_det (hd : 2 ≤ d) (hl : IsLive P.GS P.root lp)
    (hpar : IsBFSForest (exH P lp) (exX P lp) par)
    (hasg : IsAssignment P.GS lp.toFinset (exX P lp) asg) (Rt : Finset V)
    (hRt : ∀ v ∈ Rt, Rooted (exH P lp) (exX P lp) v) (j : ℕ) :
    ∑ v ∈ Rt.filter (fun v => a4e_route_j P lp par asg v = j),
        a4e_route_om d (depth (exH P lp) (exX P lp) v) *
          ∑ x ∈ (a4e_route_lol (exH P lp) v).filter
            (fun x => ¬ a4e_route_bt (exX P lp) par v x.1), ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
      (2 * (d : ℝ) ^ 2 + 4 * d) * ∑ σz ∈ a4e_route_R P lp par asg Rt j,
        (3 / 4 : ℝ) ^ (pivIdx σz.1 σz.2 - j) * ((d : ℝ)⁻¹) ^ (σz.1.length - j) := by
  have hd1 : 1 ≤ d := by omega
  set Rtj := Rt.filter (fun v => a4e_route_j P lp par asg v = j) with hRtj
  set Lnb := fun v => (a4e_route_lol (exH P lp) v).filter
    (fun x => ¬ a4e_route_bt (exX P lp) par v x.1) with hLnb
  set F : ((_ : V) × ((_ : List V) × ℕ)) → ℝ := fun y =>
    a4e_route_om d (depth (exH P lp) (exX P lp) y.1) * ((d : ℝ)⁻¹) ^ (y.2.1.length + y.2.2)
    with hF
  have e1 : ∑ v ∈ Rtj, a4e_route_om d (depth (exH P lp) (exX P lp) v) *
      ∑ x ∈ Lnb v, ((d : ℝ)⁻¹) ^ (x.1.length + x.2) = ∑ y ∈ Rtj.sigma Lnb, F y := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := fun y => a4e_route_route P lp par asg y.1 y.2)
    (t := a4e_route_R P lp par asg Rt j) (fun y hy => Finset.mem_image_of_mem _ hy), Finset.mul_sum]
  refine Finset.sum_le_sum fun σz _ => ?_
  -- the fibre over `(σ, z)`
  have e2 : ∑ y ∈ (Rtj.sigma Lnb).filter (fun y => a4e_route_route P lp par asg y.1 y.2 = σz), F y =
      ∑ v ∈ Rtj, ∑ x ∈ (Lnb v).filter (fun x => a4e_route_route P lp par asg v x = σz),
        a4e_route_om d (depth (exH P lp) (exX P lp) v) * ((d : ℝ)⁻¹) ^ (x.1.length + x.2) := by
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [Finset.sum_filter]
  rw [e2]
  set cond : V → Prop := fun v => j + depth (exH P lp) (exX P lp) v + 2 ≤ σz.1.length ∧
    σz.1[σz.1.length - (j + depth (exH P lp) (exX P lp) v + 2)]? = some v with hcond
  have e3 : ∀ v ∈ Rtj, ∑ x ∈ (Lnb v).filter (fun x => a4e_route_route P lp par asg v x = σz),
      a4e_route_om d (depth (exH P lp) (exX P lp) v) * ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
      if cond v then ((d : ℝ)⁻¹) ^ (σz.1.length - j) *
        a4e_route_g d (pivIdx σz.1 σz.2 - j) (depth (exH P lp) (exX P lp) v) else 0 := by
    intro v hv
    have hvj : a4e_route_j P lp par asg v = j := (Finset.mem_filter.1 hv).2
    have := a4e_route_fibre (d := d) hd1 hl hpar hasg (hRt v (Finset.mem_filter.1 hv).1) σz
    rw [hvj] at this
    exact this
  refine (Finset.sum_le_sum e3).trans ?_
  rw [← Finset.sum_filter]
  have e4 : ∑ v ∈ Rtj.filter cond, ((d : ℝ)⁻¹) ^ (σz.1.length - j) *
      a4e_route_g d (pivIdx σz.1 σz.2 - j) (depth (exH P lp) (exX P lp) v) ≤
      ∑ r ∈ range σz.1.length, ((d : ℝ)⁻¹) ^ (σz.1.length - j) *
        a4e_route_g d (pivIdx σz.1 σz.2 - j) r := by
    refine Walks.sum_le_of_inj (fun v => depth (exH P lp) (exX P lp) v)
      (fun r _ => mul_nonneg (by positivity) (a4e_route_g_nonneg _ _ _)) ?_ ?_
      (fun v _ => le_rfl)
    · intro v hv
      have := (Finset.mem_filter.1 hv).2.1
      exact Finset.mem_range.2 (by omega)
    · intro v hv w hw hvw
      have h1 := (Finset.mem_filter.1 hv).2.2
      have h2 := (Finset.mem_filter.1 hw).2.2
      rw [hvw, h2] at h1
      exact (Option.some.inj h1).symm
  refine e4.trans ?_
  rw [← Finset.mul_sum]
  calc ((d : ℝ)⁻¹) ^ (σz.1.length - j) *
        ∑ r ∈ range σz.1.length, a4e_route_g d (pivIdx σz.1 σz.2 - j) r
      ≤ ((d : ℝ)⁻¹) ^ (σz.1.length - j) *
        ((2 * (d : ℝ) ^ 2 + 4 * d) * (3 / 4 : ℝ) ^ (pivIdx σz.1 σz.2 - j)) :=
        mul_le_mul_of_nonneg_left (a4e_route_gsum hd _ _) (by positivity)
    _ = _ := by ring

end perj

/-! ## Forecasts: [EAR-TRAJ] (ii) at every lag -/

section fore

variable {d : ℕ}

/-- At a bare-live history `u` of length `j`, distinct failing extensions with lags `< n` and
lengths `≤ n` have `Σ θ^{lag} d^{−(|σ|−j)} ≤ Σ_{I<n} θ^I fcast n (lagIInd P I) j u`
([EAR-TRAJ] (ii) at every lag; adapted from `same_charged_perj`). -/
lemma a4e_route_perj (H_ear_traj : EarTrajStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) (R : Finset (List V × V))
    (hR : ∀ σz ∈ R, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
        (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2)
    (n : ℕ) (hR2 : ∀ σz ∈ R, j ≤ pivIdx σz.1 σz.2 ∧ pivIdx σz.1 σz.2 - j < n ∧ σz.1.length ≤ n)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ σz ∈ R, θ ^ (pivIdx σz.1 σz.2 - j) * ((d : ℝ)⁻¹) ^ (σz.1.length - j) ≤
      ∑ I ∈ range n, θ ^ I * fcast n (lagIInd P I) j u := by
  have E := (H_ear_traj P u hu R hR).2
  refine le_of_eq_of_le (Finset.sum_fiberwise_of_maps_to
    (g := fun σz : List V × V => pivIdx σz.1 σz.2 - j) (t := range n)
    (fun σz hσz => Finset.mem_range.2 (hR2 σz hσz).2.1)
    (fun σz => θ ^ (pivIdx σz.1 σz.2 - j) * ((d : ℝ)⁻¹) ^ (σz.1.length - j))).symm ?_
  refine Finset.sum_le_sum fun I _ => ?_
  have hfil : R.filter (fun σz => pivIdx σz.1 σz.2 - j = I) =
      R.filter (fun σz => pivIdx σz.1 σz.2 = j + I ∧ σz.1.length ≤ n) := by
    refine Finset.filter_congr fun σz hσz => ?_
    have := hR2 σz hσz
    constructor
    · intro h; exact ⟨by omega, this.2.2⟩
    · intro h; omega
  rw [hfil]
  calc ∑ σz ∈ R.filter (fun σz => pivIdx σz.1 σz.2 = j + I ∧ σz.1.length ≤ n),
        θ ^ (pivIdx σz.1 σz.2 - j) * ((d : ℝ)⁻¹) ^ (σz.1.length - j)
      = θ ^ I * ∑ σz ∈ R.filter (fun σz => pivIdx σz.1 σz.2 = j + I ∧ σz.1.length ≤ n),
          ((d : ℝ)⁻¹) ^ (σz.1.length - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σz hσz => ?_
        have := (Finset.mem_filter.1 hσz).2.1
        rw [show pivIdx σz.1 σz.2 - j = I by omega]
    _ ≤ θ ^ I * fcast n (lagIInd P I) j u :=
        mul_le_mul_of_nonneg_left (E I n) (pow_nonneg hθ _)

/-- Prefixes of bare-live words are bare-live (adapted from `same_charged_wpre_live`). -/
lemma a4e_route_wpre_live {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    ∀ (t : ℕ) (u : Word d t), (P.bareRun u).isSome = true → ∀ j (hj : j ≤ t),
      (P.bareRun (wpre u j hj)).isSome = true
  | 0, u, hu, j, hj => by
    obtain rfl : j = 0 := by omega
    rw [barePath_wpre_self u hj]; exact hu
  | t + 1, u, hu, j, hj => by
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · rw [barePath_wpre_tail u j hj (by omega)]
      exact a4e_route_wpre_live P t (Fin.tail u) (barePath_wpre_tail_live P u hu) j (by omega)
    · obtain rfl : j = t + 1 := by omega
      rw [barePath_wpre_self u hj]; exact hu

end fore

/-! ## The node -/

set_option linter.unusedVariables false in
/-- **[A4E-ROUTE] proved** (the frozen type `A4ERouteStmt d`, with the interface binder
`H_ear_traj : SCForest.EarTrajStmt d` of the plan signature). Constants `θ = 3/4` and
`C = 4 K (2d² + 4d)`, `K` from `(1+r)^16 ≤ K (3/2)^r`. -/
theorem a4e_route_proof {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : SCForest.EarTrajStmt d) :
    A4ERouteStmt d := by
  obtain ⟨K, hK0, hK⟩ := a4e_route_poly
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hC1 : (0 : ℝ) ≤ 2 * (d : ℝ) ^ 2 + 4 * d := by positivity
  refine ⟨4 * K * (2 * (d : ℝ) ^ 2 + 4 * d), 3 / 4, by positivity, by norm_num, by norm_num, ?_⟩
  intro V _ _ P t u hu lp
  have hu' : (P.bareRun u).isSome = true := hu
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu'
  obtain ⟨hl, hlen, -⟩ := bare_path_mass_spec P u bs hbs
  change IsLive P.GS P.root lp at hl
  change lp.length = t + 1 at hlen
  obtain ⟨par, hpar⟩ := exists_bfsForest (exH P lp) (exX P lp)
  obtain ⟨asg, hasg⟩ := exists_assignment P lp.toFinset
  change IsAssignment P.GS lp.toFinset (exX P lp) asg at hasg
  unfold eRepSum
  suffices key : ∀ Rt : Finset V, (∀ v ∈ Rt, Rooted (exH P lp) (exX P lp) v) →
      (∀ v, Rooted (exH P lp) (exX P lp) v → v ∈ Rt) →
      ∑ v ∈ Rt, ((d : ℝ)⁻¹) ^ (2 * depth (exH P lp) (exX P lp) v) *
        (1 + (depth (exH P lp) (exX P lp) v : ℝ)) ^ (4 * armsU) * eRep (exH P lp) d v ≤
      4 * K * (2 * (d : ℝ) ^ 2 + 4 * d) * ∑ j : Fin (t + 1), ∑ I ∈ range (P.S.card + 1),
        (3 / 4 : ℝ) ^ I * fcast (P.S.card + 1) (lagIInd P I) (↑j)
          (wpre u ↑j (Nat.lt_succ_iff.mp j.2)) by
    classical
    refine key _ (fun v hv => ?_) (fun v hv => ?_)
    · exact (Finset.mem_filter.1 hv).2
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  intro Rt hRt hRt'
  have hcl : ∀ v ∈ Rt, v ∉ exX P lp → a4e_route_up par v ∈ Rt := by
    intro v hv hvX
    have hvR := hRt v hv
    have h0 : 0 < depth (exH P lp) (exX P lp) v := by
      rcases Nat.eq_zero_or_pos (depth (exH P lp) (exX P lp) v) with h | h
      · exact absurd (a4e_route_mem_of_depth _ _ hvR h) hvX
      · exact h
    exact hRt' _ (a4e_route_step hpar hvR h0).2.2.2
  -- step 1: polynomial to exponential
  have h1 : ∑ v ∈ Rt, ((d : ℝ)⁻¹) ^ (2 * depth (exH P lp) (exX P lp) v) *
      (1 + (depth (exH P lp) (exX P lp) v : ℝ)) ^ (4 * armsU) * eRep (exH P lp) d v ≤
      K * ∑ v ∈ Rt, a4e_route_om d (depth (exH P lp) (exX P lp) v) *
        ∑ x ∈ a4e_route_lol (exH P lp) v, ((d : ℝ)⁻¹) ^ (x.1.length + x.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [a4e_route_eRep_eq, show 4 * armsU = 16 from rfl]
    have he : 0 ≤ ∑ x ∈ a4e_route_lol (exH P lp) v, ((d : ℝ)⁻¹) ^ (x.1.length + x.2) :=
      Finset.sum_nonneg fun x _ => by positivity
    have hp := hK (depth (exH P lp) (exX P lp) v)
    unfold a4e_route_om
    have hw : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth (exH P lp) (exX P lp) v) := by positivity
    calc ((d : ℝ)⁻¹) ^ (2 * depth (exH P lp) (exX P lp) v) *
          (1 + (depth (exH P lp) (exX P lp) v : ℝ)) ^ 16 *
          ∑ x ∈ a4e_route_lol (exH P lp) v, ((d : ℝ)⁻¹) ^ (x.1.length + x.2)
        ≤ ((d : ℝ)⁻¹) ^ (2 * depth (exH P lp) (exX P lp) v) *
          (K * (3 / 2 : ℝ) ^ depth (exH P lp) (exX P lp) v) *
          ∑ x ∈ a4e_route_lol (exH P lp) v, ((d : ℝ)⁻¹) ^ (x.1.length + x.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hw) he
      _ = _ := by ring
  -- step 2: backtrack absorption
  have h2 := a4e_route_absorb hpar hd (exH_degree_le P lp) Rt hRt hcl
  -- step 3: split by the departure `j`
  have hjle : ∀ v ∈ Rt, a4e_route_j P lp par asg v ∈ range (t + 1) := fun v _ => by
    refine Finset.mem_range.2 ?_
    unfold a4e_route_j pivIdx
    omega
  have h3 := (Finset.sum_fiberwise_of_maps_to hjle (fun v =>
    a4e_route_om d (depth (exH P lp) (exX P lp) v) *
      ∑ x ∈ (a4e_route_lol (exH P lp) v).filter
        (fun x => ¬ a4e_route_bt (exX P lp) par v x.1), ((d : ℝ)⁻¹) ^ (x.1.length + x.2))).symm
  -- step 4: one departure
  set F : ℕ → ℝ := fun j => if h : j ≤ t then ∑ I ∈ range (P.S.card + 1),
    (3 / 4 : ℝ) ^ I * fcast (P.S.card + 1) (lagIInd P I) j (wpre u j h) else 0 with hFdef
  have h4 : ∀ j ∈ range (t + 1), ∑ v ∈ Rt.filter (fun v => a4e_route_j P lp par asg v = j),
      a4e_route_om d (depth (exH P lp) (exX P lp) v) *
        ∑ x ∈ (a4e_route_lol (exH P lp) v).filter
          (fun x => ¬ a4e_route_bt (exX P lp) par v x.1), ((d : ℝ)⁻¹) ^ (x.1.length + x.2) ≤
      (2 * (d : ℝ) ^ 2 + 4 * d) * F j := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine (a4e_route_perj_det hd hl hpar hasg Rt hRt j).trans
      (mul_le_mul_of_nonneg_left ?_ hC1)
    rw [hFdef]; dsimp only; rw [dif_pos hjt]
    have hbp : barePath P (wpre u j hjt) = lp.drop (t - j) := barePath_wpre P u hu' j hjt
    refine a4e_route_perj H_ear_traj P (wpre u j hjt) (a4e_route_wpre_live P t u hu' j hjt) _
      (fun σz hσz => ?_) (P.S.card + 1) (fun σz hσz => ?_) (3 / 4) (by norm_num)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hσz
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hy
      obtain ⟨⟨hyR, hyj⟩, hyl, hyb⟩ := hy
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := a4e_route_specR hl hpar hasg (hRt _ hyR) hyl hyb _ rfl
      refine ⟨h1, ?_, h3, h4, h5⟩
      rw [hbp]
      have hPj : a4e_route_Pj P lp par asg y.1 = lp.drop (t - j) := by
        unfold a4e_route_Pj
        congr 1
        rw [← hyj]
        unfold a4e_route_j pivIdx
        have hroot := a4e_route_root_mem hpar (hRt _ hyR)
        have hpvl : a4e_route_piv P lp par asg y.1 ∈ lp := List.mem_toFinset.1 (hasg _ hroot).1
        have := List.idxOf_lt_length_of_mem hpvl
        unfold a4e_route_piv at this ⊢
        omega
      rw [← hPj]; exact h2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hσz
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hy
      obtain ⟨⟨hyR, hyj⟩, hyl, hyb⟩ := hy
      obtain ⟨h1, -, h3, -, -, hlen', -, htr, hcl', -⟩ :=
        a4e_route_specR hl hpar hasg (hRt _ hyR) hyl hyb _ rfl
      rw [hyj] at hlen' htr hcl'
      have hlv := a4e_route_live_len P ((mem_liveSet P.GS).1 h1)
      have hpiv : pivIdx (a4e_route_route P lp par asg y.1 y.2).1
          (a4e_route_route P lp par asg y.1 y.2).2 <
          (a4e_route_route P lp par asg y.1 y.2).1.length := by
        unfold pivIdx
        have := List.length_pos_of_mem h3
        omega
      have hjp : j ≤ pivIdx (a4e_route_route P lp par asg y.1 y.2).1
          (a4e_route_route P lp par asg y.1 y.2).2 := by
        by_cases ht : a4e_route_k P lp par y.1 y.2.1.tail < y.2.1.tail.length
        · have := (htr ht).1; omega
        · have := hcl' ht; omega
      exact ⟨hjp, by omega, by omega⟩
  -- step 5: the Fin-indexed sum
  have h5 : ∑ j ∈ range (t + 1), F j = ∑ j : Fin (t + 1), ∑ I ∈ range (P.S.card + 1),
      (3 / 4 : ℝ) ^ I * fcast (P.S.card + 1) (lagIInd P I) (↑j)
        (wpre u ↑j (Nat.lt_succ_iff.mp j.2)) := by
    rw [← Fin.sum_univ_eq_sum_range F (t + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hFdef]; dsimp only; rw [dif_pos (Nat.lt_succ_iff.mp j.2)]
  rw [← h5]
  calc ∑ v ∈ Rt, ((d : ℝ)⁻¹) ^ (2 * depth (exH P lp) (exX P lp) v) *
        (1 + (depth (exH P lp) (exX P lp) v : ℝ)) ^ (4 * armsU) * eRep (exH P lp) d v
      ≤ K * (4 * ∑ v ∈ Rt, a4e_route_om d (depth (exH P lp) (exX P lp) v) *
          ∑ x ∈ (a4e_route_lol (exH P lp) v).filter
            (fun x => ¬ a4e_route_bt (exX P lp) par v x.1), ((d : ℝ)⁻¹) ^ (x.1.length + x.2)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
    _ = 4 * K * ∑ j ∈ range (t + 1), ∑ v ∈ Rt.filter (fun v => a4e_route_j P lp par asg v = j),
          a4e_route_om d (depth (exH P lp) (exX P lp) v) *
            ∑ x ∈ (a4e_route_lol (exH P lp) v).filter
              (fun x => ¬ a4e_route_bt (exX P lp) par v x.1),
                ((d : ℝ)⁻¹) ^ (x.1.length + x.2) := by rw [h3]; ring
    _ ≤ 4 * K * ∑ j ∈ range (t + 1), (2 * (d : ℝ) ^ 2 + 4 * d) * F j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h4) (by positivity)
    _ = 4 * K * (2 * (d : ℝ) ^ 2 + 4 * d) * ∑ j ∈ range (t + 1), F j := by
        rw [← Finset.mul_sum]; ring

set_option linter.unusedVariables false in
/-- The plan signature (`scratch/scarms/plan/PlanSigs.lean`), same type as `a4e_route_proof`. -/
theorem a4e_route {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : SCForest.EarTrajStmt d) :
    A4ERouteStmt d :=
  a4e_route_proof hd H_ear_traj

end N
end SCArms
end CritFPTAS
