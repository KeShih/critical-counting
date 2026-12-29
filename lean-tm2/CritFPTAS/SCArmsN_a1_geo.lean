import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS node [A1] `a1_geo`: proof (the frozen type `A1Stmt`, from `GeoSpaceStmt`, `GeoCntStmt`)

Source (arms.md:10–20): "We have `Σ_{x∈W} d^{−2r(x)}[exp(Aα_x+κΣ_{u⪯x}t(u))−1] ≤ CZ` (A1) for small
enough `κ` and large enough `L`, depending on `A,b,δ`. Indeed for any arm interval of `s+1` vertices
the part of `Aα_x` on that interval is at most `C_ρ+ρs` for arbitrarily small fixed `ρ>0`. … The
`t`-term has the same bound for `κ≤ρ`. Expand the exponential minus one by telescoping, retaining on
each summand the exponential only on the suffix of the arm from `u` to `x`. It costs at most
`C_ρ e^{2ρs}`, with `s=r(x)−r(u)`. Either weight at `u` is bounded by `C_L e^{−cl}` if `l` is the
distance in `H` from `u` to an endpoint of the nearest chord `f≠e`. For the `t`-term when the nearest
crowded endpoint belongs to `e`, use the fact that `e` then has a second chord within `L`. For fixed
`s,l` the sum of `d^{−2r(x)}` is at most `C W_{s+l+2}`. It is also at most `C d^{−s+3l} W_{s+l+2}` by
counting at most `C d^{s+l}` choices from each `f` and using `r(x)≥r_f+s−l`. Split according as
`l≥s/6` or not and apply (S2). Both double sums converge for small `ρ`, proving (A1)."

Frozen statement: `A1Stmt` (`SCArmsDefsNodes.lean:125`, module sha256
`273df4f6…`, see `reports/SCARMS-design.md`); node theorem `a1_geo` (`SCArmsNodes.lean:27`). Plan
signature (`scratch/scarms/plan/PlanSigs.lean`):
`N.a1_geo {d} (hd : 2 ≤ d) (H_geo_space : GeoSpaceStmt) (H_geo_cnt : GeoCntStmt d)
  (H_geo_desc : GeoDescStmt d) : A1Stmt d`; `may_assume = [geo_space, geo_cnt, geo_desc]`
(frozen sub-node statements of `SCArmsDefsPlan.lean`, sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`). `H_geo_desc` is not needed.

## Proof

Fix a chord incidence `(x, y)`, `e = s(x, y)`, `r = r(x)`, `u_k = armAt x k` (`k ≤ r`), and
`φ_k = A e^{−δ dist(u_k, ncEnds∖{x,y})} + κ d^{−b dist(u_k, D)}`, `D = crowdSet L`.

1. **Arm sums by index** (`Finset.sum_image_le_of_nonneg`): the exponent of the `a1Sum` summand is at
   most `Σ_{k ≤ r} φ_k` (no injectivity of the arm is needed: only an upper bound).
2. **Telescoping** (`a1_geo_telescope`): `e^{Σ_{k<n}φ_k} − 1 = Σ_k (e^{φ_k}−1) e^{Σ_{j<k}φ_j}`.
3. **Suffix** (`H_geo_space` (ii) at `Z = ncEnds∖{x,y} ⊆ ncEnds`, and `t ≤ 1`, `κ = ρ`):
   `Σ_{j<k} φ_j ≤ C_ρ + 2ρk`.
4. **Weight at `u_k`**: with `m_k = dist_H(u_k, oth e)`, `oth e` the endpoints of the chords `f ≠ e`
   (`a1_geo_oth`): `ncEnds∖{x,y} ⊆ oth e` (`a1_geo_nc_sub`) and
   `m_k ≤ dist(u_k, D) + L + 1` (`a1_geo_oth_le_crowd`: an endpoint of a crowded chord `g ≠ e` is in
   `oth e`; if `g = e`, `e` has a second chord within `L`). Hence `φ_k = 0` if `m_k = ⊤`
   (`a1_geo_phi_top`) and `φ_k ≤ K₀ e^{−c m_k}`, `K₀ = A + κ d^{b(L+1)}`, `c = min(δ, b log d)`
   (`a1_geo_phi_fin`); `e^{φ}−1 ≤ φe^{φ}` (`a1_geo_exp_sub_one_le`).
5. **Regrouping by `(k, l)`** (`l = m_k`; finite ranges `range N`, `N` from `Finset.sup`): the incidences
   with `k ≤ r(x)`, `m_k = l` have (`a1_geo_near`) `e` crowded at scale `k+l+1` and some chord `f`
   crowded at scale `k+l+1` within `l` of `u_k`. So their `Σ d^{−2r(x)}` is
   `≤ 2 W_{k+l+1}` (`a1_geo_sum_crowd`, two incidences per chord, `d^{−2r(x)} ≤ d^{−2r_e}`) and
   `≤ (d+1)·C_G d^{3l} d^{−k} W_{k+l+1}` (`H_geo_cnt` with `F` the chords crowded at `k+l+1`, at most
   `d+1` incidences per endpoint, `a1_geo_sum_fst`).
6. **Split `k ≤ 6l` / `k > 6l`** (`a1_geo_E1`, `a1_geo_E2`): with `γ = min(c/12, (log d)/2)`,
   `ρ = γ/4`, `q = e^{−γ/2}`, every `(k, l)` term is `≤ K₁(2+(d+1)C_G)(k+1)q^k(l+1)q^l M`
   (`W_h ≤ hM`); `Σ_k (k+1)q^k ≤ (1−q)^{−2}` (`a1_geo_series`).

Constants: `ρ` (from `A, b, δ, d`), then `κ = ρ`, then `L₀` from `H_geo_space` (ii) at `(A, δ, ρ)`,
then `C = K₁(2+(d+1)C_G)(1−q)^{−4}` with `K₁ = K₀e^{K₀}e^{C_ρ}`.

Reused (copied, not imported, renamed `a1_geo_*`): `N.geo_cnt_depth_le_walk`, `geo_cnt_depth_of_mem`,
`geo_cnt_edgeDepth_le`, `geo_cnt_step`, `geo_cnt_iter`, `geo_cnt_arm` (`SCArmsN_geo_cnt.lean`), and
`N.geo_space_edist_le_one` (`SCArmsN_geo_space.lean`). Mathlib: `Finset.sum_image_le_of_nonneg`,
`Finset.sum_fiberwise_of_maps_to`, `Finset.exists_mem_eq_inf`, `Finset.inf_mono`, `Finset.inf_le`,
`SimpleGraph.edist_triangle`, `edist_le`, `exists_walk_of_edist_eq_coe`, `edist_le_one_iff_adj_or_eq`,
`Sym2.mem_and_mem_iff`, `Sym2.eq_iff`, `card_neighborFinset_eq_degree`,
`hasSum_coe_mul_geometric_of_norm_lt_one`, `hasSum_geometric_of_lt_one`, `sum_le_hasSum`,
`Real.add_one_le_exp`, `Real.exp_nat_mul`, `SCForest.crowdW` (definition).

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest

/-! ## 1. Depths and arms in a breadth-first forest (copied patterns) -/

section a1_geo_arm

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

lemma a1_geo_depth_le_walk {x i : V} (hi : i ∈ X) (p : H.Walk x i) :
    depth H X x ≤ p.length :=
  Nat.sInf_le ⟨i, hi, p, rfl⟩

lemma a1_geo_depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.le_zero.1 (a1_geo_depth_le_walk hx Walk.nil)

lemma a1_geo_edgeDepth_le {e : Sym2 V} {x : V} (hx : x ∈ e) :
    edgeDepth H X e ≤ depth H X x := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeDepth, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

lemma a1_geo_step (hpar : IsBFSForest H X par) {y : V} (hy : Rooted H X y) (hyX : y ∉ X) :
    H.Adj y ((par y).getD y) ∧ depth H X ((par y).getD y) + 1 = depth H X y ∧
      Rooted H X ((par y).getD y) := by
  obtain ⟨y', hpy, hadj, hd'⟩ := (hpar y).1 ⟨hy, hyX⟩
  simp only [hpy, Option.getD_some]
  refine ⟨hadj, hd', ?_⟩
  obtain ⟨i, hi, hri⟩ := hy
  exact ⟨i, hi, hadj.symm.reachable.trans hri⟩

lemma a1_geo_iter (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) :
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
      rw [a1_geo_depth_of_mem hm] at hdep
      omega
    obtain ⟨hadj, hd', hr'⟩ := a1_geo_step hpar hr hyX
    rw [Function.iterate_succ_apply']
    exact ⟨hr', by omega, p.concat hadj, by rw [Walk.length_concat, hp]⟩

/-- A walk of length `k` from `v` to its arm vertex at offset `k ≤ r(v)`. -/
lemma a1_geo_arm_walk (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) {k : ℕ}
    (hk : k ≤ depth H X v) : ∃ p : H.Walk v (armAt H X par v k), p.length = k := by
  have hmin : min k (depth H X v) = k := min_eq_left hk
  obtain ⟨_, _, p, hp⟩ := a1_geo_iter hpar hv k hk
  rw [armAt, hmin]
  exact ⟨p, hp⟩

/-- The endpoints of an edge are at distance `≤ 1`. -/
lemma a1_geo_edist_le_one {e : Sym2 V} (he : e ∈ H.edgeSet) {z z' : V} (hz : z ∈ e)
    (hz' : z' ∈ e) : H.edist z z' ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases hzz : z = z'
  · exact Or.inr hzz
  · left
    have := (Sym2.mem_and_mem_iff hzz).1 ⟨hz, hz'⟩
    rw [this, SimpleGraph.mem_edgeSet] at he
    exact he

lemma a1_geo_mem_chords {e : Sym2 V} : e ∈ chords H X par ↔ IsChord H X par e := by
  classical
  unfold chords
  simp

end a1_geo_arm

/-! ## 2. Distance weights -/

section a1_geo_wt

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

lemma a1_geo_setEDist_def (v : V) (B : Finset V) :
    setEDist H v B = B.inf (fun z => H.edist v z) := rfl

lemma a1_geo_ew_nonneg (κ : ℝ) (v : V) (B : Finset V) : 0 ≤ expDistWt H κ v B := by
  unfold expDistWt
  split_ifs <;> positivity

lemma a1_geo_ew_le_one {κ : ℝ} (hκ : 0 ≤ κ) (v : V) (B : Finset V) : expDistWt H κ v B ≤ 1 := by
  unfold expDistWt
  split_ifs
  · exact zero_le_one
  · rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ ((setEDist H v B).toNat : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- `e^{−κ m} ≤ e^{κ s} e^{−κ l}` when `l ≤ m + s`. -/
lemma a1_geo_ew_le {κ : ℝ} (hκ : 0 ≤ κ) {v : V} {B : Finset V} {l s : ℕ}
    (h : (l : ℕ∞) ≤ setEDist H v B + (s : ℕ∞)) :
    expDistWt H κ v B ≤ Real.exp (κ * s) * Real.exp (-κ * l) := by
  unfold expDistWt
  split_ifs with htop
  · positivity
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hm] at h ⊢
    rw [ENat.toNat_natCast]
    have hl : l ≤ m + s := by exact_mod_cast h
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (l : ℝ) ≤ (m : ℝ) + s := by exact_mod_cast hl
    nlinarith

end a1_geo_wt

/-! ## 3. The endpoints of the other chords -/

section a1_geo_oth_sec

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

open Classical in
/-- The endpoints of the chords other than `e`. -/
def a1_geo_oth (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (e : Sym2 V) : Finset V :=
  univ.filter (fun z => ∃ f ∈ chords H X par, f ≠ e ∧ z ∈ f)

lemma a1_geo_mem_oth {e : Sym2 V} {z : V} :
    z ∈ a1_geo_oth H X par e ↔ ∃ f ∈ chords H X par, f ≠ e ∧ z ∈ f := by
  classical
  unfold a1_geo_oth
  simp

/-- The non-crowded endpoints other than `x, y` are endpoints of chords `≠ s(x, y)`. -/
lemma a1_geo_nc_sub (L : ℕ) (x y : V) :
    ncEnds H X par L \ {x, y} ⊆ a1_geo_oth H X par s(x, y) := by
  classical
  intro z hz
  rw [mem_sdiff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have h1 : ∃ e ∈ chords H X par, ¬ Crowded H X par L e ∧ z ∈ e := by
    unfold ncEnds at hz1
    simpa using hz1
  obtain ⟨f, hf, -, hzf⟩ := h1
  rw [a1_geo_mem_oth]
  refine ⟨f, hf, ?_, hzf⟩
  rintro rfl
  apply hz2
  rcases Sym2.mem_iff.1 hzf with rfl | rfl <;> simp

/-- Every crowded endpoint `z` is within `dist(u, z) + L + 1` of an endpoint of a chord `≠ e`. -/
lemma a1_geo_oth_le_crowd {x y : V} (he : s(x, y) ∈ chords H X par) (L : ℕ) (u : V) :
    setEDist H u (a1_geo_oth H X par s(x, y)) ≤
      setEDist H u (crowdSet H X par L) + ((L + 1 : ℕ) : ℕ∞) := by
  classical
  by_cases hD : (crowdSet H X par L).Nonempty
  · obtain ⟨z, hz, hzeq⟩ :=
      Finset.exists_mem_eq_inf (crowdSet H X par L) hD (fun z => H.edist u z)
    rw [a1_geo_setEDist_def u (crowdSet H X par L), hzeq]
    have h1 : ∃ g ∈ chords H X par, Crowded H X par L g ∧ z ∈ g := by
      unfold crowdSet at hz
      simpa using hz
    obtain ⟨g, hg, hgc, hzg⟩ := h1
    by_cases hge : g = s(x, y)
    · subst hge
      obtain ⟨f, hf, hfe, a, ha, b', hb, p, hp⟩ := hgc
      have hb' : b' ∈ a1_geo_oth H X par s(x, y) := a1_geo_mem_oth.2 ⟨f, hf, hfe, hb⟩
      have hedge : s(x, y) ∈ H.edgeSet := (a1_geo_mem_chords.1 hg).1
      have hza : H.edist z a ≤ 1 := a1_geo_edist_le_one hedge hzg ha
      have hab : H.edist a b' ≤ (L : ℕ∞) :=
        (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)
      calc setEDist H u (a1_geo_oth H X par s(x, y)) ≤ H.edist u b' := Finset.inf_le hb'
        _ ≤ H.edist u z + H.edist z b' := SimpleGraph.edist_triangle
        _ ≤ H.edist u z + (H.edist z a + H.edist a b') := by
            gcongr; exact SimpleGraph.edist_triangle
        _ ≤ H.edist u z + (1 + (L : ℕ∞)) := by gcongr
        _ = H.edist u z + ((L + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm (1 : ℕ∞)]
    · have hz' : z ∈ a1_geo_oth H X par s(x, y) := a1_geo_mem_oth.2 ⟨g, hg, hge, hzg⟩
      calc setEDist H u (a1_geo_oth H X par s(x, y)) ≤ H.edist u z := Finset.inf_le hz'
        _ ≤ _ := le_self_add
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    rw [a1_geo_setEDist_def u (crowdSet H X par L), hD, Finset.inf_empty, top_add]
    exact le_top

/-- If no other chord is reachable from `u`, the weight `φ(u)` vanishes. -/
lemma a1_geo_phi_top {A κ δ β : ℝ} {x y : V} (he : s(x, y) ∈ chords H X par) (L : ℕ) {u : V}
    (htop : setEDist H u (a1_geo_oth H X par s(x, y)) = ⊤) :
    A * expDistWt H δ u (ncEnds H X par L \ {x, y}) +
      κ * expDistWt H β u (crowdSet H X par L) = 0 := by
  have h1 : setEDist H u (ncEnds H X par L \ {x, y}) = ⊤ := by
    apply top_le_iff.1
    rw [← htop]
    exact Finset.inf_mono (a1_geo_nc_sub L x y)
  have h2 : setEDist H u (crowdSet H X par L) = ⊤ := by
    have h3 := a1_geo_oth_le_crowd he L u
    rw [htop] at h3
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hm, top_le_iff] at h3
    exact ENat.natCast_ne_top (m + (L + 1)) (by push_cast; exact h3)
  simp [expDistWt, h1, h2]

/-- The weight at `u` when the nearest other chord endpoint is at distance `l`:
`φ(u) ≤ (A + κ e^{β(L+1)}) e^{−min(δ,β) l}`. -/
lemma a1_geo_phi_fin {A κ δ β : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    {x y : V} (he : s(x, y) ∈ chords H X par) (L : ℕ) {u : V} {l : ℕ}
    (hl : setEDist H u (a1_geo_oth H X par s(x, y)) = l) :
    A * expDistWt H δ u (ncEnds H X par L \ {x, y}) +
        κ * expDistWt H β u (crowdSet H X par L) ≤
      (A + κ * Real.exp (β * ((L : ℝ) + 1))) * Real.exp (-(min δ β) * l) := by
  have h1 : expDistWt H δ u (ncEnds H X par L \ {x, y}) ≤
      Real.exp (δ * ((0 : ℕ) : ℝ)) * Real.exp (-δ * l) := by
    apply a1_geo_ew_le hδ
    rw [← hl, Nat.cast_zero, add_zero]
    exact Finset.inf_mono (a1_geo_nc_sub L x y)
  have h2 : expDistWt H β u (crowdSet H X par L) ≤
      Real.exp (β * ((L + 1 : ℕ) : ℝ)) * Real.exp (-β * l) := by
    apply a1_geo_ew_le hβ
    rw [← hl]
    exact a1_geo_oth_le_crowd he L u
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h3 : Real.exp (-δ * l) ≤ Real.exp (-(min δ β) * l) := by
    apply Real.exp_le_exp.2
    have := min_le_left δ β
    nlinarith
  have h4 : Real.exp (-β * l) ≤ Real.exp (-(min δ β) * l) := by
    apply Real.exp_le_exp.2
    have := min_le_right δ β
    nlinarith
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at h1
  push_cast at h2
  have hE : 0 ≤ Real.exp (β * ((L : ℝ) + 1)) := (Real.exp_pos _).le
  calc A * expDistWt H δ u (ncEnds H X par L \ {x, y}) +
        κ * expDistWt H β u (crowdSet H X par L)
      ≤ A * Real.exp (-(min δ β) * l) +
          κ * (Real.exp (β * ((L : ℝ) + 1)) * Real.exp (-(min δ β) * l)) := by
        gcongr
        · exact h1.trans h3
        · exact h2.trans (mul_le_mul_of_nonneg_left h4 hE)
    _ = (A + κ * Real.exp (β * ((L : ℝ) + 1))) * Real.exp (-(min δ β) * l) := by ring

/-- **The crowding at `(k, l)`.** If `k ≤ r(x)` and the arm vertex `u_k` is at distance `l` from the
other chord endpoints, then `e = s(x, y)` is crowded at scale `k + l + 1`, and some chord crowded at
scale `k + l + 1` has an endpoint within `l` of `u_k`. -/
lemma a1_geo_near (hpar : IsBFSForest H X par) {x y : V} (he : s(x, y) ∈ chords H X par)
    {k l : ℕ} (hk : k ≤ depth H X x)
    (hl : setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) = l) :
    Crowded H X par (k + l + 1) s(x, y) ∧
      ∃ f ∈ chords H X par, Crowded H X par (k + l + 1) f ∧
        ∃ z ∈ f, H.edist (armAt H X par x k) z ≤ (l : ℕ∞) := by
  have hne : (a1_geo_oth H X par s(x, y)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [a1_geo_setEDist_def, hemp, Finset.inf_empty] at hl
    exact ENat.natCast_ne_top l hl.symm
  obtain ⟨z, hz, hzeq⟩ :=
    Finset.exists_mem_eq_inf _ hne (fun z => H.edist (armAt H X par x k) z)
  have hdz : H.edist (armAt H X par x k) z = l := by
    rw [← hzeq]
    exact hl
  obtain ⟨f, hf, hfe, hzf⟩ := a1_geo_mem_oth.1 hz
  have hxr : Rooted H X x := (a1_geo_mem_chords.1 he).2.1 x (Sym2.mem_mk_left x y)
  obtain ⟨q, hq⟩ := a1_geo_arm_walk hpar hxr hk
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hdz
  have hlen : (q.append p).length ≤ k + l + 1 := by
    rw [Walk.length_append, hq, hp]
    omega
  refine ⟨⟨f, hf, hfe, x, Sym2.mem_mk_left x y, z, hzf, q.append p, hlen⟩, f, hf,
    ⟨s(x, y), he, fun h => hfe h.symm, z, hzf, x, Sym2.mem_mk_left x y, (q.append p).reverse,
      by rw [Walk.length_reverse]; exact hlen⟩, z, hzf, le_of_eq hdz⟩

end a1_geo_oth_sec

/-! ## 4. Counting chord incidences -/

section a1_geo_count

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- A set of chords crowded at scale `h` weighs at most `W_h`. -/
lemma a1_geo_sum_F_le (d : ℕ) (h : ℕ) (F : Finset (Sym2 V))
    (hF : ∀ f ∈ F, f ∈ chords H X par ∧ Crowded H X par h f) :
    ∑ f ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f) ≤ crowdW H X d par h := by
  classical
  unfold crowdW
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := F) (fun f hf => (hF f hf).1) ?_)
  · apply Finset.sum_le_sum
    intro f hf
    rw [if_pos (hF f hf).2]
  · intro f _ _
    split_ifs <;> positivity

/-- **Bound 1**: incidences of chords crowded at scale `h` weigh at most `2 W_h`. -/
lemma a1_geo_sum_crowd {d : ℕ} (hd : 1 ≤ d) {h : ℕ} (S : Finset (V × V))
    (hS : ∀ xy ∈ S, s(xy.1, xy.2) ∈ chords H X par ∧ Crowded H X par h s(xy.1, xy.2)) :
    ∑ xy ∈ S, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤ 2 * crowdW H X d par h := by
  classical
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  set w : Sym2 V → ℝ := fun e => ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) with hw
  set F := S.image (fun xy => s(xy.1, xy.2)) with hFdef
  have hF : ∀ f ∈ F, f ∈ chords H X par ∧ Crowded H X par h f := by
    intro f hf
    obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.1 hf
    exact hS xy hxy
  calc ∑ xy ∈ S, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
      ≤ ∑ xy ∈ S, w s(xy.1, xy.2) := by
        apply Finset.sum_le_sum
        intro xy _
        apply pow_le_pow_of_le_one hd0 hd1
        have := a1_geo_edgeDepth_le (H := H) (X := X) (Sym2.mem_mk_left xy.1 xy.2)
        omega
    _ = ∑ f ∈ F, ∑ xy ∈ S with s(xy.1, xy.2) = f, w s(xy.1, xy.2) :=
        (Finset.sum_fiberwise_of_maps_to (fun xy hxy => Finset.mem_image_of_mem _ hxy) _).symm
    _ ≤ ∑ f ∈ F, 2 * w f := by
        apply Finset.sum_le_sum
        intro f _
        rw [Finset.sum_congr rfl (fun xy hxy => by rw [(Finset.mem_filter.1 hxy).2])]
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : (S.filter (fun xy => s(xy.1, xy.2) = f)).card ≤ 2 := by
          induction f using Sym2.ind with
          | _ a b =>
            have hsub : S.filter (fun xy => s(xy.1, xy.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
              intro xy hxy
              have h2 := (Finset.mem_filter.1 hxy).2
              rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [Prod.ext_iff, h1, h2]
              · simp [Prod.ext_iff, h1, h2]
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
        exact_mod_cast hcard
    _ = 2 * ∑ f ∈ F, w f := by rw [Finset.mul_sum]
    _ ≤ 2 * crowdW H X d par h := by
        gcongr
        exact a1_geo_sum_F_le d h F hF

/-- **Bound 2 (multiplicity)**: incidences `(x, y)` with `x ∈ G` weigh at most `(d+1)` times the
weight of `G` (at most `deg x ≤ d+1` incidences at `x`). -/
lemma a1_geo_sum_fst [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (S : Finset (V × V)) (G : Finset V) (hS : ∀ xy ∈ S, H.Adj xy.1 xy.2 ∧ xy.1 ∈ G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∑ xy ∈ S, w xy.1 ≤ ((d : ℝ) + 1) * ∑ v ∈ G, w v := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := G) (fun xy hxy => (hS xy hxy).2),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.sum_congr rfl (fun xy hxy => by rw [(Finset.mem_filter.1 hxy).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw v)
  have hcard : (S.filter (fun xy => xy.1 = v)).card ≤ (H.neighborFinset v).card := by
    apply Finset.card_le_card_of_injOn (fun xy => xy.2)
    · intro xy hxy
      rw [Finset.mem_coe] at hxy
      have h1 := Finset.mem_filter.1 hxy
      rw [Finset.mem_coe, mem_neighborFinset, ← h1.2]
      exact (hS xy h1.1).1
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      exact Prod.ext (ha'.trans hb'.symm) hab
  rw [card_neighborFinset_eq_degree] at hcard
  have := hcard.trans (hdeg v)
  exact_mod_cast this

end a1_geo_count

/-! ## 5. Real-analytic estimates -/

/-- Telescoping: `e^{Σ_{k<n}φ_k} − 1 = Σ_{k<n} (e^{φ_k} − 1) e^{Σ_{j<k}φ_j}`. -/
lemma a1_geo_telescope (φ : ℕ → ℝ) (n : ℕ) :
    Real.exp (∑ k ∈ range n, φ k) - 1 =
      ∑ k ∈ range n, (Real.exp (φ k) - 1) * Real.exp (∑ j ∈ range k, φ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add, ← ih]
    ring

lemma a1_geo_exp_sub_one_le (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h := Real.add_one_le_exp (-t)
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos t).le
  nlinarith

/-- `Σ_{k<N} (k+1) q^k ≤ (1−q)^{−2}` for `0 ≤ q < 1`. -/
lemma a1_geo_series {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ range N, ((k : ℝ) + 1) * q ^ k ≤ 1 / (1 - q) ^ 2 := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
  have h2 : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0 hq1
  have h3 := h1.add h2
  have hne : (1 - q) ≠ 0 := by linarith
  have heq : q / (1 - q) ^ 2 + (1 - q)⁻¹ = 1 / (1 - q) ^ 2 := by
    field_simp
    ring
  rw [heq] at h3
  have h4 := sum_le_hasSum (range N) (fun i _ => by positivity) h3
  calc ∑ k ∈ range N, ((k : ℝ) + 1) * q ^ k
      = ∑ k ∈ range N, ((k : ℝ) * q ^ k + q ^ k) := by
        apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ 1 / (1 - q) ^ 2 := h4

/-- `d^{3l} d^{−k} = e^{(log d)(3l − k)}`. -/
lemma a1_geo_dpow {d : ℕ} (hd : 1 ≤ d) (k l : ℕ) :
    (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k = Real.exp (Real.log d * (3 * l - k)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (d : ℝ) = Real.exp (Real.log d) := (Real.exp_log hdpos).symm
  have h2 : (d : ℝ)⁻¹ = Real.exp (-Real.log d) := by rw [Real.exp_neg, ← h1]
  rw [h2]
  conv_lhs => rw [h1]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [Real.log_exp]
  push_cast
  ring

/-- Case `k ≤ 6l`: `e^{−cl} e^{2ρk} ≤ e^{−(γ/2)(k+l)}` for `ρ = γ/4`, `12γ ≤ c`. -/
lemma a1_geo_E1 {c γ : ℝ} (hγ : 0 ≤ γ) (hγc : 12 * γ ≤ c) {k l : ℕ} (hkl : k ≤ 6 * l) :
    Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) ≤
      Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hkl' : (k : ℝ) ≤ 6 * l := by exact_mod_cast hkl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hkl' hγ, mul_le_mul_of_nonneg_right hγc hl0]

/-- Case `6l < k`: `e^{−cl} e^{2ρk} e^{(log d)(3l−k)} ≤ e^{−(γ/2)(k+l)}` for `ρ = γ/4`,
`γ ≤ (log d)/2`, `12γ ≤ c`. -/
lemma a1_geo_E2 {c γ ld : ℝ} (hγ : 0 ≤ γ) (hγc : 12 * γ ≤ c) (hγd : γ ≤ ld / 2) (hld : 0 ≤ ld)
    {k l : ℕ} (hkl : 6 * l < k) :
    Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) * Real.exp (ld * (3 * l - k)) ≤
      Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hkl' : 6 * (l : ℝ) ≤ k := by
    have : 6 * l ≤ k := le_of_lt hkl
    exact_mod_cast this
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hkl' hld, mul_le_mul_of_nonneg_right hγc hl0,
    mul_le_mul_of_nonneg_right hγd hk0]

/-! ## 6. The pointwise bound at one incidence -/

section a1_geo_pt_sec

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- **The summand of `a1Sum` at one incidence** `(x, y)`, regrouped by the offset `k` and the
distance `l = m_k` to the other chord endpoints (`N` bounds all depths and finite distances). -/
lemma a1_geo_pt {d : ℕ} {A δ β ρ Cρ K₀ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hρ : 0 ≤ ρ) (hCρ : 0 ≤ Cρ) {L : ℕ} (hK₀ : K₀ = A + ρ * Real.exp (β * ((L : ℝ) + 1)))
    {x y : V} (he : s(x, y) ∈ chords H X par)
    (hsuf : ∀ k, k ≤ depth H X x →
      ∑ j ∈ range k, (A * expDistWt H δ (armAt H X par x j) (ncEnds H X par L \ {x, y}) +
        ρ * expDistWt H β (armAt H X par x j) (crowdSet H X par L)) ≤ Cρ + 2 * ρ * k)
    {N : ℕ} (hN1 : depth H X x + 1 ≤ N)
    (hN2 : ∀ k, k ≤ depth H X x → ∀ l : ℕ,
      setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) = l → l < N) :
    ((d : ℝ)⁻¹) ^ (2 * depth H X x) *
        (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) x y +
          ρ * ∑ v ∈ armSet H X par x, expDistWt H β v (crowdSet H X par L)) - 1) ≤
      ∑ k ∈ range N, ∑ l ∈ range N,
        K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ β) * l) * Real.exp (2 * ρ * k) *
          (if k ≤ depth H X x ∧
              setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) = (l : ℕ∞)
            then ((d : ℝ)⁻¹) ^ (2 * depth H X x) else 0) := by
  set r := depth H X x with hr
  set φ : ℕ → ℝ := fun j => A * expDistWt H δ (armAt H X par x j) (ncEnds H X par L \ {x, y}) +
    ρ * expDistWt H β (armAt H X par x j) (crowdSet H X par L) with hφ
  have hw0 : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (2 * r) := by positivity
  have hφ0 : ∀ j, 0 ≤ φ j := fun j => by
    simp only [hφ]
    have := a1_geo_ew_nonneg (H := H) δ (armAt H X par x j) (ncEnds H X par L \ {x, y})
    have := a1_geo_ew_nonneg (H := H) β (armAt H X par x j) (crowdSet H X par L)
    positivity
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  -- Step 1: the exponent is at most `Σ_{k ≤ r} φ_k`.
  have hexp : A * alphaArm H X par δ (ncEnds H X par L) x y +
      ρ * ∑ v ∈ armSet H X par x, expDistWt H β v (crowdSet H X par L) ≤
      ∑ k ∈ range (r + 1), φ k := by
    have h1 : alphaArm H X par δ (ncEnds H X par L) x y ≤
        ∑ k ∈ range (r + 1), expDistWt H δ (armAt H X par x k) (ncEnds H X par L \ {x, y}) := by
      unfold alphaArm armSet
      exact Finset.sum_image_le_of_nonneg (fun v _ => a1_geo_ew_nonneg _ _ _)
    have h2 : ∑ v ∈ armSet H X par x, expDistWt H β v (crowdSet H X par L) ≤
        ∑ k ∈ range (r + 1), expDistWt H β (armAt H X par x k) (crowdSet H X par L) := by
      unfold armSet
      exact Finset.sum_image_le_of_nonneg (fun v _ => a1_geo_ew_nonneg _ _ _)
    calc A * alphaArm H X par δ (ncEnds H X par L) x y +
          ρ * ∑ v ∈ armSet H X par x, expDistWt H β v (crowdSet H X par L)
        ≤ A * ∑ k ∈ range (r + 1), expDistWt H δ (armAt H X par x k) (ncEnds H X par L \ {x, y}) +
          ρ * ∑ k ∈ range (r + 1), expDistWt H β (armAt H X par x k) (crowdSet H X par L) := by
          gcongr
      _ = ∑ k ∈ range (r + 1), φ k := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  -- Step 2: telescoping.
  have htel := a1_geo_telescope φ (r + 1)
  -- Step 3: the pointwise bound of each telescoped term.
  have hterm : ∀ k ∈ range (r + 1),
      ((d : ℝ)⁻¹) ^ (2 * r) * ((Real.exp (φ k) - 1) * Real.exp (∑ j ∈ range k, φ j)) ≤
        ∑ l ∈ range N,
          K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ β) * l) * Real.exp (2 * ρ * k) *
            (if k ≤ r ∧ setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) = (l : ℕ∞)
              then ((d : ℝ)⁻¹) ^ (2 * r) else 0) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hnn : ∀ l ∈ range N, 0 ≤
        K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ β) * l) * Real.exp (2 * ρ * k) *
          (if k ≤ r ∧ setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) = (l : ℕ∞)
            then ((d : ℝ)⁻¹) ^ (2 * r) else 0) := by
      intro l _
      have : 0 ≤ (if k ≤ r ∧ setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) =
          (l : ℕ∞) then ((d : ℝ)⁻¹) ^ (2 * r) else 0) := by split_ifs <;> positivity
      positivity
    by_cases htop : setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) = ⊤
    · have h0 : φ k = 0 := a1_geo_phi_top he L htop
      rw [h0, Real.exp_zero, sub_self, zero_mul, mul_zero]
      exact Finset.sum_nonneg hnn
    · obtain ⟨l₀, hl₀⟩ := ENat.ne_top_iff_exists.1 htop
      have hl₀N : l₀ ∈ range N := Finset.mem_range.2 (hN2 k hkr l₀ hl₀.symm)
      refine le_trans ?_ (Finset.single_le_sum hnn hl₀N)
      rw [if_pos ⟨hkr, hl₀.symm⟩]
      have hφk : φ k ≤ K₀ * Real.exp (-(min δ β) * l₀) := by
        rw [hK₀]
        exact a1_geo_phi_fin hA hρ hδ hβ he L hl₀.symm
      have hq1 : Real.exp (-(min δ β) * l₀) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := le_min hδ hβ
        have : (0 : ℝ) ≤ l₀ := Nat.cast_nonneg l₀
        nlinarith
      have hφK : φ k ≤ K₀ := hφk.trans (by nlinarith [Real.exp_pos (-(min δ β) * l₀)])
      have hA1 : Real.exp (φ k) - 1 ≤ K₀ * Real.exp (-(min δ β) * l₀) * Real.exp K₀ :=
        (a1_geo_exp_sub_one_le (φ k)).trans
          (mul_le_mul hφk (Real.exp_le_exp.2 hφK) (Real.exp_pos _).le (by positivity))
      have hA0 : 0 ≤ Real.exp (φ k) - 1 := by
        have := Real.one_le_exp (hφ0 k)
        linarith
      have hS : Real.exp (∑ j ∈ range k, φ j) ≤ Real.exp Cρ * Real.exp (2 * ρ * k) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (hsuf k hkr)
      calc ((d : ℝ)⁻¹) ^ (2 * r) * ((Real.exp (φ k) - 1) * Real.exp (∑ j ∈ range k, φ j))
          ≤ ((d : ℝ)⁻¹) ^ (2 * r) * ((K₀ * Real.exp (-(min δ β) * l₀) * Real.exp K₀) *
              (Real.exp Cρ * Real.exp (2 * ρ * k))) := by
            gcongr
          _ = K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ β) * l₀) *
              Real.exp (2 * ρ * k) * ((d : ℝ)⁻¹) ^ (2 * r) := by ring
  -- Assemble.
  have hnn2 : ∀ k ∈ range N, 0 ≤ ∑ l ∈ range N,
      K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ β) * l) * Real.exp (2 * ρ * k) *
        (if k ≤ r ∧ setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) = (l : ℕ∞)
          then ((d : ℝ)⁻¹) ^ (2 * r) else 0) := by
    intro k _
    apply Finset.sum_nonneg
    intro l _
    have : 0 ≤ (if k ≤ r ∧ setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) =
        (l : ℕ∞) then ((d : ℝ)⁻¹) ^ (2 * r) else 0) := by split_ifs <;> positivity
    positivity
  calc ((d : ℝ)⁻¹) ^ (2 * r) *
        (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) x y +
          ρ * ∑ v ∈ armSet H X par x, expDistWt H β v (crowdSet H X par L)) - 1)
      ≤ ((d : ℝ)⁻¹) ^ (2 * r) * (Real.exp (∑ k ∈ range (r + 1), φ k) - 1) := by
        gcongr
    _ = ∑ k ∈ range (r + 1),
          ((d : ℝ)⁻¹) ^ (2 * r) * ((Real.exp (φ k) - 1) * Real.exp (∑ j ∈ range k, φ j)) := by
        rw [htel, Finset.mul_sum]
    _ ≤ ∑ k ∈ range (r + 1), ∑ l ∈ range N,
          K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ β) * l) * Real.exp (2 * ρ * k) *
            (if k ≤ r ∧ setEDist H (armAt H X par x k) (a1_geo_oth H X par s(x, y)) = (l : ℕ∞)
              then ((d : ℝ)⁻¹) ^ (2 * r) else 0) := Finset.sum_le_sum hterm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hN1)
          (fun k hk _ => hnn2 k hk)

end a1_geo_pt_sec

/-! ## 7. The bound at fixed `(k, l)` -/

/-- **The incidences at `(k, l)`** weigh at most `2 W_{k+l+1}` and at most
`(d+1) C_G d^{3l} d^{−k} W_{k+l+1}` (the latter by `H_geo_cnt`, `C_G = H_geo_cnt.choose`). -/
lemma a1_geo_kl_bounds {d : ℕ} (hd : 2 ≤ d) (H_geo_cnt : GeoCntStmt d)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (par : V → Option V) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (k l : ℕ) :
    ∑ xy ∈ (chordPairs H X par).filter (fun xy => k ≤ depth H X xy.1 ∧
        setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2)) = (l : ℕ∞)),
        ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤ 2 * crowdW H X d par (k + l + 1) ∧
    ∑ xy ∈ (chordPairs H X par).filter (fun xy => k ≤ depth H X xy.1 ∧
        setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2)) = (l : ℕ∞)),
        ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
      ((d : ℝ) + 1) * (H_geo_cnt.choose * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k *
        crowdW H X d par (k + l + 1)) := by
  classical
  obtain ⟨hCG, hcnt⟩ := H_geo_cnt.choose_spec
  refine ⟨?_, ?_⟩
  · apply a1_geo_sum_crowd (by omega)
    intro xy hxy
    have h1 := Finset.mem_filter.1 hxy
    have hch : s(xy.1, xy.2) ∈ chords H X par := by
      have := h1.1
      unfold chordPairs at this
      simpa using this
    exact ⟨hch, (a1_geo_near hpar hch h1.2.1 h1.2.2).1⟩
  · set F := (chords H X par).filter (fun f => Crowded H X par (k + l + 1) f) with hF
    have hFsub : F ⊆ chords H X par := Finset.filter_subset _ _
    obtain ⟨G0, hG0mem, hG0⟩ : ∃ G0 : Finset V,
        (∀ v, v ∈ G0 ↔ Rooted H X v ∧ k ≤ depth H X v ∧
          ∃ f ∈ F, ∃ z ∈ f, H.edist (armAt H X par v k) z ≤ (l : ℕ∞)) ∧
        ∑ v ∈ G0, ((d : ℝ)⁻¹) ^ (2 * depth H X v) ≤
          H_geo_cnt.choose * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k *
            ∑ f ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f) :=
      ⟨_, fun v => by simp, hcnt V H X par hdeg hpar F hFsub k l⟩
    have hFW : ∑ f ∈ F, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X f) ≤ crowdW H X d par (k + l + 1) :=
      a1_geo_sum_F_le d _ F (fun f hf => by
        rw [hF, Finset.mem_filter] at hf
        exact hf)
    have hstep : ∑ xy ∈ (chordPairs H X par).filter (fun xy => k ≤ depth H X xy.1 ∧
          setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2)) = (l : ℕ∞)),
          ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
        ((d : ℝ) + 1) * ∑ v ∈ G0, ((d : ℝ)⁻¹) ^ (2 * depth H X v) := by
      apply a1_geo_sum_fst hdeg _ G0 _ (fun v => ((d : ℝ)⁻¹) ^ (2 * depth H X v))
        (fun v => by positivity)
      intro xy hxy
      have h1 := Finset.mem_filter.1 hxy
      have hch : s(xy.1, xy.2) ∈ chords H X par := by
        have := h1.1
        unfold chordPairs at this
        simpa using this
      have hadj : H.Adj xy.1 xy.2 := by
        have := (a1_geo_mem_chords.1 hch).1
        rwa [SimpleGraph.mem_edgeSet] at this
      refine ⟨hadj, ?_⟩
      rw [hG0mem]
      obtain ⟨-, f, hf, hfc, z, hz, hzl⟩ := a1_geo_near hpar hch h1.2.1 h1.2.2
      exact ⟨(a1_geo_mem_chords.1 hch).2.1 xy.1 (Sym2.mem_mk_left _ _), h1.2.1, f,
        by rw [hF, Finset.mem_filter]; exact ⟨hf, hfc⟩, z, hz, hzl⟩
    refine hstep.trans ?_
    gcongr
    refine hG0.trans ?_
    have hd0 : (0 : ℝ) ≤ H_geo_cnt.choose * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k := by
      have := hCG
      positivity
    exact mul_le_mul_of_nonneg_left hFW hd0


/-! ## 8. The `(k, l)` term and the main theorem -/

lemma a1_geo_crowdW_nonneg {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (X : Finset V) (d : ℕ) (par : V → Option V) (h : ℕ) : 0 ≤ crowdW H X d par h := by
  unfold crowdW
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> positivity

/-- **The `(k, l)` term** (arms.md:20 "Split according as `l≥s/6` or not"): from the two counting
bounds `Sk ≤ 2W`, `Sk ≤ (d+1) C_G d^{3l} d^{−k} W` and `W ≤ (k+1)(l+1)M`,
`K₁ e^{−cl} e^{2ρk} Sk ≤ K₁ (2+(d+1)C_G) M (k+1)q^k (l+1)q^l`, `ρ = γ/4`, `q = e^{−γ/2}`. -/
lemma a1_geo_kl_term {d : ℕ} (hd : 2 ≤ d) {c γ K₁ CG M Sk W : ℝ} (hγ0 : 0 ≤ γ)
    (hγc : 12 * γ ≤ c) (hγd : γ ≤ Real.log d / 2) (hK₁0 : 0 ≤ K₁) (hCG : 0 ≤ CG) (hM0 : 0 ≤ M)
    {k l : ℕ} (hb1 : Sk ≤ 2 * W)
    (hb2 : Sk ≤ ((d : ℝ) + 1) * (CG * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k * W))
    (hW0 : 0 ≤ W) (hWM : W ≤ ((k : ℝ) + 1) * ((l : ℝ) + 1) * M) :
    K₁ * Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) * Sk ≤
      K₁ * (2 + ((d : ℝ) + 1) * CG) * M * (((k : ℝ) + 1) * Real.exp (-(γ / 2)) ^ k) *
        (((l : ℝ) + 1) * Real.exp (-(γ / 2)) ^ l) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hld : 0 < Real.log d := Real.log_pos hd1
  have hEpos : 0 ≤ Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) := by positivity
  have hQ : 0 ≤ Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l := by positivity
  have hkl1 : 0 ≤ ((k : ℝ) + 1) * ((l : ℝ) + 1) := by positivity
  have hdCG : 0 ≤ ((d : ℝ) + 1) * CG := by positivity
  have hP : 0 ≤ (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) *
      (((k : ℝ) + 1) * ((l : ℝ) + 1) * M) := by positivity
  have hmain : Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) * Sk ≤
      (2 + ((d : ℝ) + 1) * CG) * (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) *
        (((k : ℝ) + 1) * ((l : ℝ) + 1) * M) := by
    rcases le_or_gt k (6 * l) with hkl | hkl
    · have hE := a1_geo_E1 hγ0 hγc hkl
      calc Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) * Sk
          ≤ Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) * (2 * W) :=
            mul_le_mul_of_nonneg_left hb1 hEpos
        _ ≤ (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) * (2 * W) :=
            mul_le_mul_of_nonneg_right hE (by positivity)
        _ ≤ (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) *
              (2 * (((k : ℝ) + 1) * ((l : ℝ) + 1) * M)) := by gcongr
        _ ≤ (2 + ((d : ℝ) + 1) * CG) * (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) *
              (((k : ℝ) + 1) * ((l : ℝ) + 1) * M) := by nlinarith
    · have hE := a1_geo_E2 hγ0 hγc hγd hld.le hkl
      rw [← a1_geo_dpow (by omega : 1 ≤ d) k l] at hE
      calc Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) * Sk
          ≤ Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) *
              (((d : ℝ) + 1) * (CG * (d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k * W)) :=
            mul_le_mul_of_nonneg_left hb2 hEpos
        _ = (((d : ℝ) + 1) * CG) * (Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) *
              ((d : ℝ) ^ (3 * l) * ((d : ℝ)⁻¹) ^ k)) * W := by ring
        _ ≤ (((d : ℝ) + 1) * CG) * (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) * W := by
            gcongr
        _ ≤ (((d : ℝ) + 1) * CG) * (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) *
              (((k : ℝ) + 1) * ((l : ℝ) + 1) * M) := by gcongr
        _ ≤ (2 + ((d : ℝ) + 1) * CG) * (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) *
              (((k : ℝ) + 1) * ((l : ℝ) + 1) * M) := by nlinarith
  calc K₁ * Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) * Sk
      = K₁ * (Real.exp (-c * l) * Real.exp (2 * (γ / 4) * k) * Sk) := by ring
    _ ≤ K₁ * ((2 + ((d : ℝ) + 1) * CG) * (Real.exp (-(γ / 2)) ^ k * Real.exp (-(γ / 2)) ^ l) *
          (((k : ℝ) + 1) * ((l : ℝ) + 1) * M)) := mul_le_mul_of_nonneg_left hmain hK₁0
    _ = K₁ * (2 + ((d : ℝ) + 1) * CG) * M * (((k : ℝ) + 1) * Real.exp (-(γ / 2)) ^ k) *
          (((l : ℝ) + 1) * Real.exp (-(γ / 2)) ^ l) := by ring

/-- **[A1] `a1_geo`** (arms.md:10–20), from `H_geo_space` and `H_geo_cnt` (plan signature;
`H_geo_desc` unused). -/
theorem a1_geo_proof {d : ℕ} (hd : 2 ≤ d)
    (H_geo_space : GeoSpaceStmt) (H_geo_cnt : GeoCntStmt d) (H_geo_desc : GeoDescStmt d) :
    A1Stmt d := by
  intro A b δ hA hb hδ
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hld : 0 < Real.log d := Real.log_pos hd1
  have hβ : 0 < b * Real.log d := mul_pos hb hld
  have hc0 : 0 < min δ (b * Real.log d) := lt_min hδ hβ
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min (min δ (b * Real.log d) / 12) (Real.log d / 2) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; exact lt_min (by linarith) (by linarith)
  have hγc : 12 * γ ≤ min δ (b * Real.log d) := by
    have := min_le_left (min δ (b * Real.log d) / 12) (Real.log d / 2)
    rw [← hγ] at this
    linarith
  have hγd : γ ≤ Real.log d / 2 := by
    have := min_le_right (min δ (b * Real.log d) / 12) (Real.log d / 2)
    rwa [← hγ] at this
  have hρ0 : 0 < γ / 4 := by linarith
  obtain ⟨Cρ, hCρ, L₀, hsp⟩ := H_geo_space.2 A δ (γ / 4) hA hδ hρ0
  refine ⟨γ / 4, hρ0, L₀, fun L hL => ?_⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = A + γ / 4 * Real.exp (b * Real.log d * ((L : ℝ) + 1)) :=
    ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  obtain ⟨CG, hCGe⟩ : ∃ CG : ℝ, CG = H_geo_cnt.choose := ⟨_, rfl⟩
  have hCG : 0 ≤ CG := by rw [hCGe]; exact H_geo_cnt.choose_spec.1
  have hq0 : 0 ≤ Real.exp (-(γ / 2)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(γ / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hSq0 : 0 ≤ 1 / (1 - Real.exp (-(γ / 2))) ^ 2 := by
    have : 0 < 1 - Real.exp (-(γ / 2)) := by linarith
    positivity
  have hK₁0 : 0 ≤ K₀ * Real.exp K₀ * Real.exp Cρ := by positivity
  have hK'0 : 0 ≤ K₀ * Real.exp K₀ * Real.exp Cρ * (2 + ((d : ℝ) + 1) * CG) := by positivity
  refine ⟨K₀ * Real.exp K₀ * Real.exp Cρ * (2 + ((d : ℝ) + 1) * CG) *
    (1 / (1 - Real.exp (-(γ / 2))) ^ 2 * (1 / (1 - Real.exp (-(γ / 2))) ^ 2)), by positivity, ?_⟩
  intro V _ _ H _ X par hdeg hpar M hM
  have hM0 : 0 ≤ M := by
    have h1 := hM 1 le_rfl
    have h2 := a1_geo_crowdW_nonneg H X d par 1
    simp only [Nat.cast_one, one_mul] at h1
    linarith
  have hchord : ∀ xy ∈ chordPairs H X par, s(xy.1, xy.2) ∈ chords H X par := by
    intro xy hxy
    unfold chordPairs at hxy
    simpa using hxy
  -- the regrouping range `N`: it bounds every depth and every finite distance `m_k`
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ xy ∈ chordPairs H X par, depth H X xy.1 + 1 ≤ N₁ := by
    refine ⟨(chordPairs H X par).sup (fun xy => depth H X xy.1) + 1, fun xy hxy => ?_⟩
    have h1 : depth H X xy.1 ≤ (chordPairs H X par).sup (fun xy => depth H X xy.1) :=
      Finset.le_sup (f := fun xy : V × V => depth H X xy.1) (b := xy) hxy
    omega
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, (∀ xy ∈ chordPairs H X par, depth H X xy.1 + 1 ≤ N) ∧
      ∀ xy ∈ chordPairs H X par, ∀ k, k ≤ depth H X xy.1 → ∀ l : ℕ,
        setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2)) = l → l < N := by
    refine ⟨N₁ + ((chordPairs H X par ×ˢ range N₁).sup (fun p : (V × V) × ℕ =>
      (setEDist H (armAt H X par p.1.1 p.2) (a1_geo_oth H X par s(p.1.1, p.1.2))).toNat) + 1),
      fun xy hxy => ?_, fun xy hxy k hk l hl => ?_⟩
    · have := hN₁ xy hxy
      omega
    · have hmem : (xy, k) ∈ chordPairs H X par ×ˢ range N₁ := by
        rw [Finset.mem_product, Finset.mem_range]
        exact ⟨hxy, by have := hN₁ xy hxy; omega⟩
      have h1 : (setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2))).toNat ≤
          (chordPairs H X par ×ˢ range N₁).sup (fun p : (V × V) × ℕ =>
            (setEDist H (armAt H X par p.1.1 p.2) (a1_geo_oth H X par s(p.1.1, p.1.2))).toNat) :=
        Finset.le_sup (f := fun p : (V × V) × ℕ =>
            (setEDist H (armAt H X par p.1.1 p.2) (a1_geo_oth H X par s(p.1.1, p.1.2))).toNat)
          (b := (xy, k)) hmem
      have h2 : (setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2))).toNat = l := by
        rw [hl, ENat.toNat_natCast]
      omega
  -- the suffix bound (from `H_geo_space` (ii))
  have hsuf : ∀ xy ∈ chordPairs H X par, ∀ k, k ≤ depth H X xy.1 →
      ∑ j ∈ range k, (A * expDistWt H δ (armAt H X par xy.1 j) (ncEnds H X par L \ {xy.1, xy.2}) +
        γ / 4 * expDistWt H (b * Real.log d) (armAt H X par xy.1 j) (crowdSet H X par L)) ≤
        Cρ + 2 * (γ / 4) * k := by
    intro xy _ k hk
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ range k, A * expDistWt H δ (armAt H X par xy.1 j)
        (ncEnds H X par L \ {xy.1, xy.2}) ≤ Cρ + γ / 4 * k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, add_zero]
        exact hCρ
      · have hrange : range k = Icc 0 (k - 1) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_Icc]
          omega
        rw [hrange]
        have h2 := hsp L hL V H X par hpar (ncEnds H X par L \ {xy.1, xy.2})
          Finset.sdiff_subset xy.1 0 (k - 1) (Nat.zero_le _) (by omega)
        refine h2.trans ?_
        have : (((k - 1 - 0 : ℕ)) : ℝ) ≤ k := by
          have : k - 1 - 0 ≤ k := by omega
          exact_mod_cast this
        nlinarith
    have h3 : ∑ j ∈ range k, γ / 4 * expDistWt H (b * Real.log d) (armAt H X par xy.1 j)
        (crowdSet H X par L) ≤ γ / 4 * k := by
      calc ∑ j ∈ range k, γ / 4 * expDistWt H (b * Real.log d) (armAt H X par xy.1 j)
            (crowdSet H X par L) ≤ ∑ j ∈ range k, γ / 4 * 1 := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (a1_geo_ew_le_one hβ.le _ _) hρ0.le
        _ = γ / 4 * k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  -- Step A: the pointwise bound at every incidence
  have hA_step : a1Sum H X d par L A b δ (γ / 4) ≤
      ∑ xy ∈ chordPairs H X par, ∑ k ∈ range N, ∑ l ∈ range N,
        K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ (b * Real.log d)) * l) *
          Real.exp (2 * (γ / 4) * k) *
          (if k ≤ depth H X xy.1 ∧
              setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2)) = (l : ℕ∞)
            then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) := by
    unfold a1Sum
    apply Finset.sum_le_sum
    intro xy hxy
    exact a1_geo_pt hA.le hδ.le hβ.le hρ0.le hCρ hK₀ (hchord xy hxy) (hsuf xy hxy) (hN1 xy hxy)
      (hN2 xy hxy)
  -- Step B: the bound at fixed `(k, l)`
  have hB_step : ∀ k l : ℕ,
      ∑ xy ∈ chordPairs H X par,
        K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ (b * Real.log d)) * l) *
          Real.exp (2 * (γ / 4) * k) *
          (if k ≤ depth H X xy.1 ∧
              setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2)) = (l : ℕ∞)
            then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) ≤
        K₀ * Real.exp K₀ * Real.exp Cρ * (2 + ((d : ℝ) + 1) * CG) * M *
          (((k : ℝ) + 1) * Real.exp (-(γ / 2)) ^ k) *
          (((l : ℝ) + 1) * Real.exp (-(γ / 2)) ^ l) := by
    intro k l
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    obtain ⟨hb1, hb2⟩ := a1_geo_kl_bounds hd H_geo_cnt H X par hdeg hpar k l
    rw [← hCGe] at hb2
    have hW0 := a1_geo_crowdW_nonneg H X d par (k + l + 1)
    have hWM : crowdW H X d par (k + l + 1) ≤ ((k : ℝ) + 1) * ((l : ℝ) + 1) * M := by
      have h1 := hM (k + l + 1) (by omega)
      have h2 : (((k + l + 1 : ℕ) : ℝ)) ≤ ((k : ℝ) + 1) * ((l : ℝ) + 1) := by
        push_cast
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hM0)
    exact a1_geo_kl_term hd hγ0.le hγc hγd hK₁0 hCG hM0 hb1 hb2 hW0 hWM
  -- Step C: the double sum over `(k, l)`
  have hs1 := a1_geo_series hq0 hq1 N
  have hs0 : 0 ≤ ∑ k ∈ range N, ((k : ℝ) + 1) * Real.exp (-(γ / 2)) ^ k :=
    Finset.sum_nonneg (fun k _ => by positivity)
  calc a1Sum H X d par L A b δ (γ / 4)
      ≤ _ := hA_step
    _ = ∑ k ∈ range N, ∑ l ∈ range N, ∑ xy ∈ chordPairs H X par,
          K₀ * Real.exp K₀ * Real.exp Cρ * Real.exp (-(min δ (b * Real.log d)) * l) *
            Real.exp (2 * (γ / 4) * k) *
            (if k ≤ depth H X xy.1 ∧
                setEDist H (armAt H X par xy.1 k) (a1_geo_oth H X par s(xy.1, xy.2)) = (l : ℕ∞)
              then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) := by
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ ≤ ∑ k ∈ range N, ∑ l ∈ range N,
          K₀ * Real.exp K₀ * Real.exp Cρ * (2 + ((d : ℝ) + 1) * CG) * M *
            (((k : ℝ) + 1) * Real.exp (-(γ / 2)) ^ k) *
            (((l : ℝ) + 1) * Real.exp (-(γ / 2)) ^ l) :=
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => hB_step k l))
    _ = K₀ * Real.exp K₀ * Real.exp Cρ * (2 + ((d : ℝ) + 1) * CG) * M *
          ((∑ k ∈ range N, ((k : ℝ) + 1) * Real.exp (-(γ / 2)) ^ k) *
            (∑ l ∈ range N, ((l : ℝ) + 1) * Real.exp (-(γ / 2)) ^ l)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
    _ ≤ K₀ * Real.exp K₀ * Real.exp Cρ * (2 + ((d : ℝ) + 1) * CG) * M *
          (1 / (1 - Real.exp (-(γ / 2))) ^ 2 * (1 / (1 - Real.exp (-(γ / 2))) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hs1 hs1 hs0 hSq0) (mul_nonneg hK'0 hM0)
    _ = K₀ * Real.exp K₀ * Real.exp Cρ * (2 + ((d : ℝ) + 1) * CG) *
          (1 / (1 - Real.exp (-(γ / 2))) ^ 2 * (1 / (1 - Real.exp (-(γ / 2))) ^ 2)) * M := by
        ring

/-- The plan name (`scratch/scarms/plan/PlanSigs.lean`). -/
theorem a1_geo {d : ℕ} (hd : 2 ≤ d)
    (H_geo_space : GeoSpaceStmt) (H_geo_cnt : GeoCntStmt d) (H_geo_desc : GeoDescStmt d) :
    A1Stmt d :=
  a1_geo_proof hd H_geo_space H_geo_cnt H_geo_desc

end N

end SCArms
end CritFPTAS
